import Submission.Sharp.CPaid
import Submission.Sharp.CRational

set_option autoImplicit false

namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
open scoped Kronecker
variable {X I : Type} {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
set_option synthInstance.maxSize 1024

section
namespace Taylor
open Sharp.Abel.Schedule
variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] {f : Flag I} {M : Sq (I × X)}
    {A : Sq X} {k h : ℕ}

theorem recover (h : ∀ i j, f.change M i j = 0) : M = 0 := by
  let U := f.U ⊗ₖ (1:Sq X)
  let V := f.V ⊗ₖ (1:Sq X)
  have left : V * U = 1 := by
    rw [show V * U = (f.V*f.U) ⊗ₖ ((1:Sq X)*1) from (Matrix.mul_kronecker_mul ..).symm,
      f.vu,mul_one,Matrix.one_kronecker_one]
  have z : U * (M * V) = 0 := by
    ext ⟨i,x⟩ ⟨j,y⟩
    have e := h i j
    rw [Flag.change_eq] at e
    exact congrArg (fun A : Sq X => A x y) e
  calc
    M = V*(U*(M*V))*U := by rw [← mul_assoc V,left,one_mul,mul_assoc,left,mul_one]
    _ = 0 := by rw [z,mul_zero,zero_mul]

theorem height (h : f.Spec M 0) (n : ℕ) (i j : I)
    (lt : f.rank i < f.rank j + n) : f.change (M^n) i j = 0 := by
  induction n generalizing i j with
  | zero =>
    rw [add_zero] at lt
    rw [pow_zero,← Matrix.one_kronecker_one,f.change_copy]
    exact ite_eq_right (fun e => (Nat.ne_of_lt lt) (congrArg f.rank e))
  | succ n ih =>
    rw [pow_succ,Flag.change_mul]
    apply sum_eq_zero
    intro k _
    by_cases a : f.rank k ≤ f.rank j
    · rw [h k j a]
      simp
    · rw [ih i k (by omega),zero_mul]

theorem nilpotent (h : f.Spec M 0) : M^f.len = 0 :=
  recover (f:=f) fun i j => height h _ _ _ (by have := f.lt i;omega)

theorem error (h : f.Spec M A) : ((1:Sq I) ⊗ₖ A - M)^f.len = 0 := by
  apply nilpotent (f:=f)
  have g := (Flag.Spec.copy f A).add (h.smul (-1))
  simpa [sub_eq_add_neg] using g
end Taylor
end
end
end Sharp.Abel
