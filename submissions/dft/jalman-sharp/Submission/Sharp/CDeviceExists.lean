import Submission.Sharp.CDevice
import Mathlib.LinearAlgebra.Matrix.Notation

set_option autoImplicit false

/-! # Constructing an oriented digit of arbitrarily small relative rank

The two columns of the base factorization reproduce the directed
three-cycle difference. Each pair of tensor copies reduces the ratio
of intermediate dimension to digit dimension by at least a half.
-/
namespace Sharp.Abel.Digit
open Finset
open scoped Kronecker Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

structure Factor (Y R : Type) [Fintype R] where
  U : Matrix Y R ℂ
  V : Matrix R Y ℂ
  u : ∀ ζ, CBound ζ U 0
  v : ∀ ζ, CBound ζ V 0
  diag : ∀ i, (U * V) i i = 1
  directed : ∀ i j, (U*V) i j ≠ 0 → (U*V) j i ≠ 0 → i = j
  edge : ∃ i j, i ≠ j ∧ (U*V) i j ≠ 0

namespace Factor
variable {Y R Z T : Type} [Fintype R] [Fintype T]

def small : Factor (Fin 3) (Fin 2) where
  U := !![1, 0; 0, 1; -1, -1]
  V := !![1, -1, 0; 0, 1, -1]
  u := by
    intro ζ i j
    fin_cases i <;> fin_cases j <;> first | exact CWeak.one | exact CWeak.one.neg | exact CWeak.zero
  v := by
    intro ζ i j
    fin_cases i <;> fin_cases j <;> first | exact CWeak.one | exact CWeak.one.neg | exact CWeak.zero
  diag := by
    intro i
    fin_cases i <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  directed := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Fin.sum_univ_two]
  edge := ⟨0,1,by decide,by norm_num [Matrix.mul_apply,Fin.sum_univ_two]⟩

def prod (u : Factor Y R) (v : Factor Z T) : Factor (Y × Z) (R × T) where
  U := u.U ⊗ₖ v.U
  V := u.V ⊗ₖ v.V
  u := fun ζ => (u.u ζ).kron (v.u ζ)
  v := fun ζ => (u.v ζ).kron (v.v ζ)
  diag := by
    intro i
    rw [← Matrix.mul_kronecker_mul,Matrix.kronecker_apply,u.diag,v.diag,one_mul]
  directed := by
    intro i j
    simp only [← Matrix.mul_kronecker_mul,Matrix.kroneckerMap_apply,mul_ne_zero_iff]
    intro h k
    exact Prod.ext (u.directed _ _ h.1 k.1) (v.directed _ _ h.2 k.2)
  edge := by
    obtain ⟨i,j,e,h⟩ := u.edge
    obtain ⟨l,_,_,_⟩ := v.edge
    refine ⟨(i,l),(j,l),by simp [e],?_⟩
    rw [← Matrix.mul_kronecker_mul,Matrix.kronecker_apply,v.diag,mul_one]
    exact h

def device [Fintype Y] [DecidableEq Y] [DecidableEq R] (u : Factor Y R) : Device Y R where
  U := u.U
  V := u.V
  u := fun ζ => (u.u ζ).grow (by decide)
  v := fun ζ => (u.v ζ).grow (by decide)
  diag := u.diag
  edge := u.edge
  A := Matrix.of fun i j =>
    (if (u.U*u.V) i j = 0 then 0 else 1) - (if (u.U*u.V) j i = 0 then 0 else 1)
  skew := by intro i j; rw [Matrix.of_apply,Matrix.of_apply,neg_sub]
  orient := by
    intro i j ne e
    have w : (u.U*u.V) j i = 0 := by
      by_contra n
      exact ne (u.directed _ _ e n)
    simp [w,e]

theorem exists_factor (N : ℕ) :
    ∃ (Y R : Type) (_ : Fintype Y) (_ : Fintype R) (_ : Factor Y R),
      0 < Fintype.card Y ∧ 0 < Fintype.card R ∧ 2^N * Fintype.card R ≤ Fintype.card Y := by
  induction N with
  | zero =>
    exact ⟨Fin 3,Fin 2,inferInstance,inferInstance,small,by simp,by simp,by simp⟩
  | succ N ih =>
    obtain ⟨Y,R,fy,fr,u,hy,hr,h⟩ := ih
    refine ⟨Y × Fin 3 × Fin 3,R × Fin 2 × Fin 2,inferInstance,inferInstance,
      u.prod (small.prod small),?_,?_,?_⟩
    · simp [hy]
    · simp [hr]
    simp only [Fintype.card_prod,Fintype.card_fin,pow_succ]
    calc
      _ = 2^N * Fintype.card R * 8 := by ring
      _ ≤ Fintype.card Y * 9 := Nat.mul_le_mul h (by decide)
      _ = _ := by ring
end Factor

theorem devices (N : ℕ) :
    ∃ (Y R : Type) (_ : Fintype Y) (_ : DecidableEq Y)
      (_ : Fintype R) (_ : DecidableEq R) (_ : Device Y R),
      0 < Fintype.card Y ∧ 0 < Fintype.card R ∧ 2^N * Fintype.card R ≤ Fintype.card Y := by
  obtain ⟨Y,R,fy,fr,u,hy,hr,h⟩ := Factor.exists_factor N
  exact ⟨Y,R,fy,inferInstance,fr,inferInstance,u.device,hy,hr,h⟩
end
end Sharp.Abel.Digit
