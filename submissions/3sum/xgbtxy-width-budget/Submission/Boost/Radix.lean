/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.RadixMath
import Submission.Boost.Tables
import Submission.Boost.Digits

noncomputable section
open scoped Classical
namespace Boost.Radix

open Finset

variable {I A : Type} [Fintype A] {n s t : I → ℕ} {e : I → Val}
  {a : ∀ i, Fin (s i) → Finset A} {x : ∀ i, Fin (s i) → A}

theorem length_poly (hs : Short n s) (a : ∀ i, Fin (s i) → Finset A) :
    Poly n (fun i => ∏ j, (a i j).card) := by
  apply (hs.pow (Fintype.card A)).mono
  intro i
  simpa using prod_le_pow_card univ (fun j => (a i j).card) (Fintype.card A)
    (fun j _ => card_le_univ _)

theorem place_poly (hs : Short n s) (a : ∀ i, Fin (s i) → Finset A) (t : I → ℕ) :
    Poly n (fun i => place (a i) (t i)) := by
  apply (hs.pow (Fintype.card A + 1)).mono
  intro i
  apply le_trans (prod_le_pow_card _ _ (Fintype.card A + 1)
    (fun j _ => (card_le_univ _).trans (Nat.le_succ _)))
  apply Nat.pow_le_pow_right (by omega)
  simpa using card_le_univ (initial (s i) (t i))

theorem code_poly (hs : Short n s) (x : ∀ i, Fin (s i) → A) :
    Poly n (fun i => code (x i)) :=
  (hs.pow (Fintype.card A)).mono fun i => ((all (s i)).symm (x i)).isLt.le

theorem place_fast (hs : Short n s) (fa : FastV n e a) (ft : FastN n e t)
    (ht : ∀ i, t i ≤ s i) : FastN n e (fun i => place (a i) (t i)) := by
  refine Fast.iter (fun i r => .nat (place (a i) r)) ft (hs.mono ht).slow ?_ ?_
  · simpa only [place, initial_zero, prod_empty] using (FastN.const (n := n) (e := e) 1)
  let j (z : Idx t) : Fin (s z.1) := ⟨z.2.val, z.2.isLt.trans_le (ht z.1)⟩
  have fav : FastV (n ∘ Sigma.fst) (ext e t) (s := s ∘ Sigma.fst)
      (fun z => a z.1) := Fast.extend fa t
  have fc := (fav.get j FastN.idx (hs.poly.comp Sigma.fst)).toNat Finset.card
  have he (z : Idx t) : place (a z.1) (z.2.val + 1) =
      place (a z.1) z.2.val * (a z.1 (j z)).card := place_succ _ (j z)
  simp_rw [he]
  exact FastN.mul (Can.snd _ _) (Fast.comp (Can.fst _ _) fc)

theorem length_fast (hs : Short n s) (fs : FastN n e s) (fa : FastV n e a) :
    FastN n e (fun i => ∏ j, (a i j).card) := by
  simpa only [place, initial_full] using place_fast hs fa fs (fun _ => le_rfl)

theorem select_fast {u : I → Finset A} (fu : FastF n e u)
    (k : ∀ i, Fin (u i).card) (fk : FastN n e (fun i => (k i).val)) :
    FastF n e (fun i => ((u i).equivFin.symm (k i)).val) := by
  let get (v : Finset A) (j : ℕ) : ℕ :=
    if h : j < v.card then enc (v.equivFin.symm ⟨j,h⟩).val else 0
  have hb (i : I) : (k i).val < Fintype.card A := (k i).isLt.trans_le (card_le_univ _)
  apply (fk.table hb (fun i j => .nat (get (u i) j))
    (fun j => fu.toNat (fun v => get v j))).congr
  intro i
  simp [get, item]

theorem enum_fast (hs : Short n s) (fs : FastN n e s) (fa : FastV n e a)
    {k : ∀ i, Fin (∏ j, (a i j).card)} (fk : FastN n e (fun i => (k i).val)) :
    FastV n e (fun i => (enum (a i) (k i)).val) := by
  apply FastV.tab fs hs.slow
  have fav : FastV (n ∘ Sigma.fst) (ext e s) (s := s ∘ Sigma.fst)
      (fun z => a z.1) := Fast.extend fa s
  have fset := fav.get (fun z => z.2) FastN.idx (hs.poly.comp Sigma.fst)
  refine select_fast fset (fun z => index (a z.1) (k z.1) z.2) ?_
  have fp := place_fast (hs.comp Sigma.fst) fav FastN.idx (fun z => z.2.isLt.le)
  have pp := place_poly (hs.comp (Sigma.fst : Idx s → I)) (fun z => a z.1) (fun z => z.2.val)
  have pk : Poly n (fun i => (k i).val) := (length_poly hs a).mono fun i => (k i).isLt.le
  have pk' := pk.comp (Sigma.fst : Idx s → I)
  have fd := FastN.div (Fast.extend fk s) fp pk' pp
  exact fd.mod (fset.toNat Finset.card) (pk'.mono fun _ => Nat.div_le_self ..)
    ((Poly.const (Fintype.card A)).mono fun _ => card_le_univ _)

theorem univ_fast (hs : Short n s) (fs : FastN n e s) :
    FastV n e (fun i (_ : Fin (s i)) => (univ : Finset A)) :=
  FastV.tab fs hs.slow _ (FastF.const _)

theorem all_fast (hs : Short n s) (fs : FastN n e s)
    {k : ∀ i, Fin (Fintype.card A ^ s i)} (fk : FastN n e (fun i => (k i).val)) :
    FastV n e (fun i => all (s i) (k i)) := by
  exact enum_fast hs fs (univ_fast (A := A) hs fs)
    (k := fun i => ⟨(k i).val, by simp⟩) fk

theorem code_fast (hs : Short n s) (fs : FastN n e s) (fx : FastV n e x) :
    FastN n e (fun i => code (x i)) := by
  simp_rw [code_eq]
  refine Fast.iter (fun i r => .nat (partialRank (fun _ => univ) (x i) r)) fs hs.slow ?_ ?_
  · simpa only [partialRank, initial_zero, sum_empty] using (FastN.const (n := n) (e := e) 0)
  have fxv : FastV (n ∘ Sigma.fst) (ext e s) (s := s ∘ Sigma.fst)
      (fun z => x z.1) := Fast.extend fx s
  have fd := (fxv.get (fun z => z.2) FastN.idx (hs.poly.comp Sigma.fst)).toNat (digit univ)
  have fa : FastV (n ∘ Sigma.fst) (ext e s) (s := s ∘ Sigma.fst)
      (fun _ _ => (univ : Finset A)) := Fast.extend (univ_fast (A := A) hs fs) s
  have fp := place_fast (hs.comp Sigma.fst) fa FastN.idx (fun z => z.2.isLt.le)
  simp_rw [partialRank_succ]
  exact FastN.add (Can.snd _ _) (Fast.comp (Can.fst _ _) (fp.mul fd))

theorem rank_fast (hs : Short n s) (fs : FastN n e s) (fx : FastV n e x) :
    FastN n e (fun i => ((all (s i)).symm (x i)).val) := code_fast hs fs fx

#print axioms enum_fast
#print axioms all_fast
#print axioms code_fast

end Boost.Radix
