import Submission.Sharp.CSpectrum

set_option autoImplicit false

/-! # Finite symmetric character pairings -/
namespace Sharp.Abel
set_option synthInstance.maxSize 2048
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
variable {I : Type} {k m : ℕ}

structure Tone (G : Type) [AddCommGroup G] [Fintype G] [DecidableEq G] where
  χ : G → G → ℂ
  zero : ∀ x, χ 0 x = 1
  add : ∀ x y z, χ (x+y) z = χ x z * χ y z
  swap : ∀ x y, χ x y = χ y x
  orth : ∀ x, (∑ y, χ x y) = if x = 0 then (Fintype.card G : ℂ) else 0

namespace Tone
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (T : Tone G)

def matrix : Sq G := Matrix.of T.χ

def Valid (ζ : ℂ) (m : ℕ) :=
  (∀ x y, T.χ x y ^ m = 1) ∧ (∀ x y, CWeak ζ m (T.χ x y))

def power (I : Type) [Fintype I] [DecidableEq I] : Tone (I → G) where
  χ x y := ∏ i, T.χ (x i) (y i)
  zero _ := by simp [T.zero]
  add x y z := by simp [T.add,prod_mul_distrib]
  swap x y := prod_congr rfl fun _ _ => T.swap _ _
  orth x := by
    rw [← Fintype.prod_sum (κ:=fun _ : I => G) (f:=fun i y => T.χ (x i) y)]
    simp [T.orth,prod_ite_zero,funext_iff]

@[simp] theorem power_χ [Fintype I] [DecidableEq I] (x y : I → G) :
    (T.power I).χ x y = ∏ i, T.χ (x i) (y i) := rfl

theorem power_matrix (I : Type) [Fintype I] [DecidableEq I] :
    (T.power I).matrix = tensor (fun _ : I => T.matrix) := rfl
end Tone
end
end Sharp.Abel
