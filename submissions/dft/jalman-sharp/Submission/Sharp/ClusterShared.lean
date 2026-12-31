import Submission.Sharp.ActionWeight
import Submission.Sharp.SparseOps

set_option autoImplicit false

/-! # Private pairs and weighted sums of chirps -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

namespace Cluster

abbrev Pair (p : ℕ) := Cube p × Cube p
abbrev Registers (R p : ℕ) := Fin R → Pair p

def chirp (p : ℕ) : Matrix (Pair p) (Pair p) ℚ :=
  Matrix.of fun u v =>
    (-1:ℚ)^((Binary.mask (u.1+v.1) ∩ Binary.mask (u.2+v.2)).card)

def onRegister {R p : ℕ} (i : Fin R) (M : Matrix (Pair p) (Pair p) ℚ) :
    Matrix (Registers R p) (Registers R p) ℚ :=
  Matrix.of fun x y => if ∀ j, j ≠ i → x j = y j then M (x i) (y i) else 0

def signed {C : Type} [DecidableEq C] (P : Equiv.Perm C) (w : C → ℚ) :
    Matrix C C ℚ := Matrix.of fun x y => if x = P y then w y else 0
open scoped Kronecker

def mix {C : Type} [DecidableEq C] {R : ℕ} (p : ℕ)
    (P : Fin R → Equiv.Perm C) (w : Fin R → C → ℚ) :
    Matrix (C × Registers R p) (C × Registers R p) ℚ :=
  ∑ i, (signed (P i) (w i)) ⊗ₖ (onRegister i (chirp p))
end Cluster
end
end Sharp
