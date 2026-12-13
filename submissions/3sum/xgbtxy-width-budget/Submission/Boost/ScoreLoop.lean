/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Fast
import Submission.Boost.TensorLoop

noncomputable section
open scoped Classical
open Finset
namespace Boost.Score

variable {I A : Type} {n d : I → ℕ} {e : I → Val}

theorem sum_fixed [Fintype A] (f : I → A → ℤ)
    (h : ∀ a, FastZ n e (fun i => f i a)) : FastZ n e (fun i => ∑ a, f i a) := by
  suffices ∀ S : Finset A, FastZ n e (fun i => ∑ a ∈ S, f i a) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using (FastZ.const (n := n) (e := e) 0)
  | @insert a S ha ih => simpa only [sum_insert ha] using (h a).add ih

theorem prod_fixed [Fintype A] (f : I → A → ℤ)
    (h : ∀ a, FastZ n e (fun i => f i a)) : FastZ n e (fun i => ∏ a, f i a) := by
  suffices ∀ S : Finset A, FastZ n e (fun i => ∏ a ∈ S, f i a) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using (FastZ.const (n := n) (e := e) 1)
  | @insert a S ha ih => simpa only [prod_insert ha] using (h a).mul ih

def Body (n d : I → ℕ) (e : I → Val) (f : ∀ i, (A → Fin (d i)) → ℤ) : Prop :=
  ∀ {J : Type} (p : J → I) (u : J → Val), Fast (n ∘ p) u (e ∘ p) →
    ∀ x : ∀ j, A → Fin (d (p j)), (∀ a, FastN (n ∘ p) u (fun j => (x j a).val)) →
    FastZ (n ∘ p) u (fun j => f (p j) (x j))

theorem sum_fin_tuples (k : ℕ) : ∀ {I : Type} {n d : I → ℕ} {e : I → Val},
    Slow n d → FastN n e d → ∀ f : ∀ i, (Fin k → Fin (d i)) → ℤ,
    Body n d e f → FastZ n e (fun i => ∑ x, f i x) := by
  induction k with
  | zero =>
    intro I n d e _ _ f h
    have hf := h id e Can.id (fun _ => Fin.elim0) (fun a => Fin.elim0 a)
    apply hf.congr
    intro i
    dsimp only [id]
    rw [Fintype.sum_unique]
    exact congrArg (fun x => Val.num (f i x)) (Subsingleton.elim _ _)
  | succ k ih =>
    intro I n d e hd fd f h
    let aux (i : I) (a : Fin (d i)) (x : Fin k → Fin (d i)) := f i (Fin.cons a x)
    have inner : FastZ (n ∘ Sigma.fst) (ext e d) (fun j => ∑ x, aux j.1 j.2 x) := by
      apply ih (hd.comp Sigma.fst) (Fast.extend fd d) (fun j => aux j.1 j.2)
      intro J p u hu x hx
      apply h (Sigma.fst ∘ p) u (Fast.fst hu) (fun j => Fin.cons (p j).2 (x j))
      intro a
      refine Fin.cases ?_ (fun b => ?_) a
      · simp only [Fin.cons_zero]
        exact Fast.snd hu
      · simp only [Fin.cons_succ]
        exact hx b
    apply ((Can.sum hd.poly fd (fun i a => ∑ x, aux i a x) inner).fast hd).congr
    intro i
    have he := (Fin.consEquiv (n := k) (fun _ => Fin (d i))).sum_comp (f i)
    rw [Fintype.sum_prod_type] at he
    exact congrArg Val.num he

theorem sum_tuples [Fintype A] [DecidableEq A] (hd : Slow n d) (fd : FastN n e d)
    (f : ∀ i, (A → Fin (d i)) → ℤ) (h : Body n d e f) :
    FastZ n e (fun i => ∑ x, f i x) := by
  let E (i : I) := Equiv.arrowCongr (Fintype.equivFin A).symm (Equiv.refl (Fin (d i)))
  have hf : Body n d e (fun i x => f i (E i x)) := by
    intro J p u hu x hx
    exact h p u hu (fun j => E (p j) (x j)) (fun a => hx ((Fintype.equivFin A) a))
  exact (sum_fin_tuples (Fintype.card A) hd fd _ hf).congr
    (fun i => congrArg Val.num ((E i).sum_comp (f i)))

end Boost.Score
