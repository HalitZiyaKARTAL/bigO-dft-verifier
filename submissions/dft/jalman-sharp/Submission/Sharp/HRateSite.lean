import Submission.Sharp.HRate
import Submission.Sharp.RowSubset

set_option autoImplicit false

namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {X I : Type} {n : ℕ}
variable {τ : ℕ}

set_option synthInstance.maxSize 1024
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

theorem HRate.put {K : Type} [Fintype K] [DecidableEq K] {f : Flag K} {A : Matrix X X ℚ}
    (h : HRate f A n τ) (i : I) : HRate f (Sites.put i A) n τ := by
  let e := Equiv.piSplitAt i (fun _ => X)
  apply ((h.copyRight ({j // j ≠ i} → X)).reindex e.symm e.symm).of_eq
  ext x y
  have eq : (e x).2 = (e y).2 ↔ Function.update x i (y i) = y := by
    rw [Function.update_eq_iff]
    constructor
    · exact fun t => ⟨rfl, fun _ ne => congrFun t ⟨_,ne⟩⟩
    · exact fun h => funext fun a => h.2 _ a.2
  rw [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm,
      Matrix.kronecker_apply,Matrix.one_apply,Sites.put_apply]
  change A (x i) (y i) * _ = _
  simp [eq,mul_ite]
end
end Sharp
