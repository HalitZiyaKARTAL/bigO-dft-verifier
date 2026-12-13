/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.TensorStore

noncomputable section
open scoped Classical
namespace Boost
namespace Tensor

variable {I : Type} {n s J len cap cost : I → ℕ} {e : I → Val}

theorem sum_columns (pl : Poly n len) (fl : FastN n e len) (pj : Poly n J) (fj : FastN n e J)
    (pca : ∀ i, 0 < cap i) (pco : ∀ i, 0 < cost i)
    (hl : ∀ i, len i ≤ cap i) (hj : ∀ i, J i ≤ cost i)
    (a : ∀ i, Fin (len i) → Fin (J i) → ℤ)
    (body : Can (n ∘ Sigma.fst) (ext e len) (cost ∘ Sigma.fst)
      (fun r => .tab (fun q => .num (a r.1 r.2 q)))) :
    Can n e (fun i => cap i * cost i)
      (fun i => .tab (fun q => .num (∑ k, a i k q))) := by
  let table (i : I) := Val.tab (fun k => .tab (fun q => .num (a i k q)))
  let env (i : I) := Val.pair (e i) (table i)
  have build : Can n e (fun i => cap i * cost i) env :=
    keep ((Can.tabBound pl fl (fun i k => .tab (fun q => .num (a i k q))) pco body).le
      (fun i => Nat.mul_le_mul_right _ (hl i)))
  apply serial build
  let lengths := fun r : Idx J => len r.1
  let query := ext (ext env J) lengths
  let proj := fun r : Idx lengths => r.1.1
  have ht : Fast (n ∘ proj) query (table ∘ proj) :=
    Fast.snd (Fast.fst (Fast.fst (Can.id (e := query))))
  have fq : FastN (n ∘ proj) query (fun r => r.1.2.val) :=
    Fast.snd (Fast.fst (Can.id (e := query)))
  have fk : FastN (n ∘ proj) query (fun r => r.2.val) := Can.snd _ _
  have rowRead := Fast.get (len := len ∘ proj)
    (f := fun r k => .tab (fun q => .num (a (proj r) k q))) ht (fun r => r.2) fk (pl.comp proj)
  have valRead := Fast.get (len := J ∘ proj)
    (f := fun r q => .num (a (proj r) r.2 q)) rowRead (fun r => r.1.2) fq (pj.comp proj)
  have fl' : FastN n env len := Fast.comp (Can.fst _ _) fl
  have fj' : FastN n env J := Fast.comp (Can.fst _ _) fj
  have totals := Can.sum (pl.comp (Sigma.fst : Idx J → I)) (Fast.extend fl' J)
    (fun r k => a r.1 k r.2) valRead
  apply (Can.tabBound pj fj' (fun i q => .num (∑ k, a i k q)) pca
    (totals.le (fun r => hl r.1))).le
  intro i
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (hj i)

variable {l : ℕ} {D : Domain} {K : Kernel l D} {z : ∀ i, Fin (J i) → Fin (s i) → D.W}
  {f g : ∀ i, (Fin (s i) → D.W) → ℤ}

theorem Ready.transport (ev : Ready K n e z f) {R : Type} (p : R → I) {d : R → Val}
    (he : Fast (n ∘ p) d (e ∘ p)) :
    Ready K (n ∘ p) d (fun u => z (p u)) (fun u => f (p u)) where
  global := ev.global.transport p he
  localEval := ev.localEval.transport (fun r : Idx (J ∘ p) => ⟨p r.1, r.2⟩)
    (Fast.pair (Fast.extend he (J ∘ p)) (Can.snd _ _))

theorem compute (t : Task n e z) (ef : Ready K n e z f) (eg : Ready K n e z g) :
    Can n e (fun i => (2^l)^s i * meter l (s i) (J i))
      (fun i => .tab (fun q => .num (∑ v : Fin (s i) → Fin K.terms,
        oneTerm K v (f i) (g i) (z i q)))) := by
  let M := Fintype.card (Fin K.terms)
  let L (i : I) := M ^ s i
  let terms (r : Idx L) : Fin (s r.1) → Fin K.terms := Radix.all (s r.1) r.2
  have hl : ∀ i, L i ≤ (2^l)^s i := by
    intro i
    exact Nat.pow_le_pow_left (show M ≤ 2^l by simpa [M] using K.small) _
  have pl : Poly n L := t.ss.pow M
  have fl : FastN n e L := FastN.pow (.const M) t.fs t.ss.slow
  have he : Fast (n ∘ Sigma.fst) (ext e L) (e ∘ Sigma.fst) := Can.fst _ _
  have te := t.transport Sigma.fst he
  have ft : FastV (n ∘ Sigma.fst) (ext e L) terms :=
    Radix.all_fast te.ss te.fs (A := Fin K.terms) (k := fun r => r.2) FastN.idx
  have body := (tape K).term te (ef.transport Sigma.fst he) (eg.transport Sigma.fst he) terms ft
  apply (sum_columns (cap := fun i => (2^l)^s i) (cost := fun i => meter l (s i) (J i))
    pl fl t.pj t.fj (fun _ => by positivity) (fun _ => meter_pos ..) hl (fun _ => meter_ge ..)
    (fun i k q => oneTerm K (Radix.all (s i) k) (f i) (g i) (z i q)) body).congr
  intro i
  congr 1
  funext q
  exact congrArg Val.num (Equiv.sum_comp (Radix.all (s i))
    (fun v => oneTerm K v (f i) (g i) (z i q)))

end Tensor

open Tensor in
theorem tensor_ok {l : ℕ} {D : Domain} (K : Kernel l D) : TensorOK K := by
  intro I n s J e f g z hl ss fs pj fj hf hg hz ff fg fz
  have t : Tensor.Task n e z := ⟨ss,fs,pj,fj,hz,fz⟩
  have calcTerms := compute (K := K) t (Ready.fromAll ff) (Ready.fromAll fg)
  apply (calcTerms.le (s := fun i => 2^((2106642*l)*s i) + J i * 2^((189757*l)*s i))
    (fun i => meter_bound (s i) (J i) hl)).congr
  intro i
  congr 1
  funext q
  exact congrArg Val.num (contract K (f i) (g i) (z i q) (hf i) (hg i) (hz i q))

#print axioms tensor_ok

end Boost
