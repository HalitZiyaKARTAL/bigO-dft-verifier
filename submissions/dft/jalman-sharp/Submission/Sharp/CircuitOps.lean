import Submission.Sharp.Sizes

set_option autoImplicit false

/-! # Gate counts for familiar linear operations -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {X Y Z : Type}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable [Fintype X]

theorem act_mul [Fintype Y] (A : Matrix Z Y ℚ) (B : Matrix Y X ℚ) (v : X → V) :
    act (A * B) v = act A (act B v) := by
  funext i
  simp only [act,Matrix.mul_apply,sum_smul,smul_sum,smul_smul]
  rw [sum_comm]

theorem act_smul (a : ℚ) (A : Matrix Y X ℚ) (v : X → V) :
    act (a • A) v = a • act A v := by
  funext i
  simp only [act,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,smul_sum,smul_smul]

theorem act_add (A B : Matrix Y X ℚ) (v : X → V) (i : Y) :
    act (A + B) v i = act A v i + act B v i := by
  simp [act,add_smul,sum_add_distrib]
end
end Sharp
