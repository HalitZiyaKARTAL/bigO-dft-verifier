/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.PruneCount

noncomputable section
open scoped Classical
open Finset
namespace Boost.Prune

variable {I : Type} {n d t : I → ℕ} {e : I → Val}

def flag (P : Prop) := Val.num (if P then 1 else 0)

theorem scan (P : ∀ i, Fin (n i) → Prop) (cost : Idx n → ℕ)
    (body : Can (n ∘ Sigma.fst) (ext e n) cost (fun a => flag (P a.1 a.2))) :
    Can n e (fun i => ∑ a : Fin (n i), (cost ⟨i,a⟩ + 1)) (fun i => flag (∃ a, P i a)) := by
  let weight (i : I) (a : Fin (n i)) : ℤ := if P i a then 1 else 0
  let c (i : I) := (univ.filter (P i)).card
  have h := Can.hist (e := e) (Poly.self n) (fun _ _ => 0) weight cost (.const 0)
    ((Can.pair (Can.const 0) body).le (by simp))
  have result : Can n e (fun i => ∑ a : Fin (n i), (cost ⟨i,a⟩ + 1)) (fun i => .nat (c i)) := by
    have r := Can.read (n := n) (fun i k => Val.num (∑ a, if (0 : ℕ) = k then weight i a else 0))
      (fun _ => 0) (.const 0)
    have hsum := Can.comp (Can.pair (Can.comp (Fast.pair Can.id Can.size) h) (Can.const 0)) r
    simpa only [if_true, zero_add, add_zero, weight, sum_boole, Val.nat, c] using hsum
  have pc : Poly n c := (Poly.self n).mono fun i => by simpa [c] using card_le_univ (univ.filter (P i))
  have pos := FastN.lt (e := fun i => .nat (c i)) (.const 0) (b := c) Can.id (.const 0) pc
  apply (Can.comp result pos |>.le (by simp)).congr
  intro i
  simp [flag, c, card_pos, filter_nonempty_iff]

theorem scan_mask (A : ∀ i, Finset (Fin (n i))) (P : ∀ i, Fin (n i) → Fin (n i) → Prop)
    (hm : FastP (n ∘ Sigma.fst) (ext e n) (fun a => a.2 ∈ A a.1))
    (body : FastP (n ∘ Sigma.fst ∘ Sigma.fst) (ext (ext e n) (n ∘ Sigma.fst))
      (fun z => P z.1.1 z.1.2 z.2)) :
    Can n e (fun i => (A i).card * n i + n i) (fun i => flag (∃ a ∈ A i, ∃ b, P i a b)) := by
  let cost (a : Idx n) := if a.2 ∈ A a.1 then n a.1 else 0
  have inner : Can (n ∘ Sigma.fst) (ext e n) (n ∘ Sigma.fst)
      (fun a => flag (∃ b, P a.1 a.2 b)) := by
    exact (scan (n := n ∘ (Sigma.fst : Idx n → I)) (e := ext e n) (fun a => P a.1 a.2) 0 body).le (by simp)
  have test : Can (n ∘ Sigma.fst) (ext e n) cost (fun a => flag (a.2 ∈ A a.1 ∧ ∃ b, P a.1 a.2 b)) := by
    apply Can.cond hm
    · apply (Can.weaken Subtype.val inner |>.le ?_).congr
      · intro a
        simp [a.property]
      · intro a
        simp [cost, a.property]
    · apply (Fast.any (Can.const 0) _).congr
      intro a
      simp [flag, a.property]
  apply (scan (fun i a => a ∈ A i ∧ ∃ b, P i a b) cost test).le
  intro i
  simp [cost, sum_add_distrib]

theorem signed_poly {x : I → ℤ} (px : Poly n (fun i => (x i).natAbs)) :
    Poly n (fun i => signed (x i)) := by
  apply (((Poly.const 2).mul px).add (.const 1)).mono
  intro i
  unfold signed
  split <;> omega

theorem signed_fast {x : I → ℤ} (fx : FastZ n e x) (px : Poly n (fun i => (x i).natAbs)) :
    FastN n e (fun i => signed (x i)) :=
  ((FastN.const 2).mul (fx.natAbs px)).add ((fx.lt_zero px).iteN (.const 1) (.const 0))

variable {A B U : ∀ i, Finset (Fin (n i))} {x y u : ∀ i, Fin (n i) → ℤ}
  {X Y W : ∀ i, Fin (n i) → Fin (d i) → ℤ}

def targets {m : ℕ} (S : Finset (Fin m)) (v : Fin m → ℤ) := table S (fun c => signed (v c))

theorem targets_can (hf : Feed n d e U W u) : Can n e n (fun i => targets (U i) (u i)) :=
  table_can _ hf.mask (signed_fast hf.mode hf.poly) (signed_poly hf.poly)

theorem lookup {q : I → ℤ} (ht : Fast n e (fun i => targets (U i) (u i)))
    (fq : FastZ n e q) (pq : Poly n (fun i => (q i).natAbs)) :
    FastP n e (fun i => ∃ c ∈ U i, q i = u i c) := by
  let count (i : I) := freq (U i) (fun c => signed (u i c)) (signed (q i))
  have fc : FastN n e count := Fast.read
    (arr := fun i k => .nat (freq (U i) (fun c => signed (u i c)) k)) ht
    (signed_fast fq pq) (signed_poly pq)
  apply ((FastN.const 0).lt fc (.const 0) ((Poly.self n).mono fun _ => freq_le _ _ _)).congr
  intro i
  simp [count, freq_pos, signed_inj.eq_iff, eq_comm]

theorem hit_can {S : ∀ i, Finset (Fin (n i))}
    (hm : FastP (n ∘ Sigma.fst) (ext e n) (fun a => a.2 ∈ A a.1))
    (fx : Feed n d e S X x) (fy : Feed n d e B Y y)
    (ht : Fast n e (fun i => targets (U i) (u i))) :
    Can n e (fun i => (A i).card * n i + n i) (fun i => flag (hit (A i) (B i) (U i) (x i) (y i) (u i))) := by
  let f := (Sigma.fst : Idx n → I)
  let r := (Sigma.fst : Idx (n ∘ f) → Idx n)
  let env := ext (ext e n) (n ∘ f)
  have fy' := fy.pull f (env := ext e n) (Can.fst _ _)
  have fq : FastZ (n ∘ f ∘ r) env (fun z => x (f (r z)) (r z).2 + y (f (r z)) z.2) :=
    FastZ.add (Fast.extend fx.mode (n ∘ f)) fy'.mode
  have pq : Poly (n ∘ f ∘ r) (fun z => (x (f (r z)) (r z).2 + y (f (r z)) z.2).natAbs) :=
    ((fx.poly.comp r).add fy'.poly).mono fun _ => Int.natAbs_add_le ..
  have htg : Fast (n ∘ f ∘ r) env (fun z => targets (U (f (r z))) (u (f (r z)))) :=
    Fast.extend (Fast.extend ht n) (n ∘ f)
  exact scan_mask A (fun i a b => b ∈ B i ∧ ∃ c ∈ U i, x i a + y i b = u i c) hm
    (fy'.mask.and (lookup (n := n ∘ f ∘ r) (U := fun z => U (f (r z))) (u := fun z => u (f (r z))) htg fq pq))

end Boost.Prune
