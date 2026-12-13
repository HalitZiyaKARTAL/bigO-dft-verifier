/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.PruneMath
import Submission.Boost.Hash
import Submission.Boost.TensorTime

noncomputable section
open scoped Classical
open Finset
namespace Boost
namespace Prune

variable {I : Type} {n d j : I → ℕ} {e : I → Val}
  {S : ∀ i, Finset (Fin (n i))} {V : ∀ i, Fin (n i) → Fin (d i) → ℤ}
  {w : ∀ i, Fin (n i) → ℤ} {p : ℕ} [NeZero p] {G : ∀ i, Rows p (j i) (d i)}

def table {m : ℕ} (A : Finset (Fin m)) (key : Fin m → ℕ) :=
  Val.arr fun q => .nat (freq A key q)

theorem table_can (key : ∀ i, Fin (n i) → ℕ)
    (hm : FastP (n ∘ Sigma.fst) (ext e n) (fun a => a.2 ∈ S a.1))
    (hk : FastN (n ∘ Sigma.fst) (ext e n) (fun a => key a.1 a.2))
    (pk : Poly (n ∘ Sigma.fst) (fun a : Idx n => key a.1 a.2)) :
    Can n e n (fun i => table (S i) (key i)) := by
  apply (Can.histFast (Poly.self n) Can.size key (fun i a => if a ∈ S i then 1 else 0) pk
    (Fast.pair hk (hm.iteZ (.const 1) (.const 0)))).congr
  intro i
  simp only [table, Val.hist, Val.nat, freq_sum]

omit [NeZero p] in
theorem get_degree {t : I → ℕ} {G' : ∀ i, Rows p (t i) (d i)}
    (h : Fast n e (fun i => .tab fun a => .nat (degree (G' i) (S i) (V i) a))) :
    FastN (n ∘ Sigma.fst) (ext e n) (fun a => degree (G' a.1) (S a.1) (V a.1) a.2) :=
  Fast.get (len := n ∘ Sigma.fst) (f := fun i a => .nat (degree (G' i.1) (S i.1) (V i.1) a))
    (Fast.extend h n) (fun a => a.2) FastN.idx ((Poly.self n).comp Sigma.fst)

omit [NeZero p] in
theorem degree_can_aux (kh kv : ∀ i, Fin (n i) → ℕ)
    (hm : FastP (n ∘ Sigma.fst) (ext e n) (fun a => a.2 ∈ S a.1))
    (fh : FastN (n ∘ Sigma.fst) (ext e n) (fun a => kh a.1 a.2))
    (fv : FastN (n ∘ Sigma.fst) (ext e n) (fun a => kv a.1 a.2))
    (ph : Poly (n ∘ Sigma.fst) (fun a : Idx n => kh a.1 a.2))
    (pv : Poly (n ∘ Sigma.fst) (fun a : Idx n => kv a.1 a.2))
    (hh : ∀ i a b, kh i a = kh i b ↔ hash (G i) (V i a) = hash (G i) (V i b))
    (hv : ∀ i a b, kv i a = kv i b ↔ V i a = V i b) :
    Can n e n (fun i => .tab fun a => .nat (degree (G i) (S i) (V i) a)) := by
  have ht := Tensor.keep (Tensor.parallel (table_can kh hm fh ph) (table_can kv hm fv pv))
  let env (i : I) := Val.pair (e i) (.pair (table (S i) (kh i)) (table (S i) (kv i)))
  have he : Fast (n ∘ Sigma.fst) (ext env n) (ext e n) :=
    Fast.pair (Fast.extend (Can.fst _ _) n) FastN.idx
  have get (key : ∀ i, Fin (n i) → ℕ)
      (ht' : Fast n env (fun i => table (S i) (key i)))
      (fk : FastN (n ∘ Sigma.fst) (ext e n) (fun a => key a.1 a.2))
      (pk : Poly (n ∘ Sigma.fst) (fun a : Idx n => key a.1 a.2)) :
      FastN (n ∘ Sigma.fst) (ext env n) (fun a => freq (S a.1) (key a.1) (key a.1 a.2)) :=
    Fast.read (arr := fun a q => .nat (freq (S a.1) (key a.1) q))
      (Fast.extend ht' n) (Fast.comp he fk) pk
  have gh := get kh (Fast.fst (Can.snd _ _)) fh ph
  have gv := get kv (Fast.snd (Can.snd _ _)) fv pv
  have mask : FastP (n ∘ Sigma.fst) (ext env n) (fun a => a.2 ∈ S a.1) := Fast.comp he hm
  have body : FastN (n ∘ Sigma.fst) (ext env n) (fun a => degree (G a.1) (S a.1) (V a.1) a.2) := by
    apply (mask.iteZ (gh.cast.sub gv.cast) (.const 0)).congr
    intro a
    exact congrArg Val.num (degree_eq _ _ _ _ _ (hh a.1) (hv a.1) a.2).symm
  refine Tensor.serial ht ?_
  exact (Can.tabBound (b := fun _ => 1) (Poly.self n) Can.size
    (fun i a => .nat (degree (G i) (S i) (V i) a)) (fun _ => Nat.one_pos)
    (Fast.any body _)).le (by simp)

theorem degree_can (hf : Feed n d e S V w) (sd : Short n d) (fd : FastN n e d)
    (hg : MatrixOK n d e j G) :
    Can n e n (fun i => .tab fun a => .nat (degree (G i) (S i) (V i) a)) := by
  obtain ⟨g,hb⟩ := hf.small
  let v (i : I) (a : Fin (n i)) (k : Fin (d i)) : {z : ℤ // z.natAbs ≤ g} := ⟨V i a k,hb i a k⟩
  have fv : FastV (n ∘ Sigma.fst) (ext e n) (fun a => v a.1 a.2) :=
    FastV.tab (Fast.extend fd n) (sd.slow.comp Sigma.fst) _
      (FastF.bounded hf.digit (fun _ => hb _ _ _))
  refine degree_can_aux (fun i a => Radix.code (hash (G i) (V i a))) (fun i a => Radix.code (v i a))
    hf.mask (Radix.code_fast (hg.short.comp Sigma.fst) (Fast.extend hg.len n) (hf.hash_fast sd fd hg))
    (Radix.code_fast (sd.comp Sigma.fst) (Fast.extend fd n) fv)
    (Radix.code_poly (hg.short.comp Sigma.fst) _) (Radix.code_poly (sd.comp Sigma.fst) _)
    (fun _ _ _ => Radix.code_injective.eq_iff) ?_
  intro i a b
  rw [Radix.code_injective.eq_iff]
  constructor
  · intro h
    exact funext fun k => congrArg Subtype.val (congrFun h k)
  · intro h
    exact funext fun k => Subtype.ext (congrFun h k)

theorem side_count (hf : Feed n d e S V w) (sd : Short n d) (fd : FastN n e d)
    (hg : MatrixOK n d e j G) : Can n e n (fun i => .nat (clashes (G i) (S i) (V i)).card) := by
  refine Tensor.serial (degree_can hf sd fd hg) ?_
  apply (Can.sum (Poly.self n) Can.size (fun i a => (degree (G i) (S i) (V i) a : ℤ))
    (get_degree (G' := G) (S := S) (V := V) Can.id)).congr
  intro i
  simp only [Val.nat, ← sum_degree, Nat.cast_sum]

end Prune

theorem count_ok (p : ℕ) : CountOK p := by
  intro I n d j e T G _ ht hg
  have ha := Prune.side_count ht.left ht.short ht.width hg
  have hb := Prune.side_count ht.right ht.short ht.width hg
  refine Tensor.serial (Tensor.parallel ha hb) ?_
  exact Fast.any (FastN.add (Can.fst _ _) (Can.snd _ _)) _

#print axioms count_ok
end Boost
