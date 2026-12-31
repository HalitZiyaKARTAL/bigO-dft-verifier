import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

/-! # Rational linear circuits
The free operations are scaled readouts of inputs and available wires,
and zero. A gate adds two such readouts. The two composition rules
concatenate finite computations, adding their costs. -/
namespace Sharp
open Finset
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℚ V] {S T : Set V} {m : ℕ}

variable {X Y : Type} {m : ℕ}

def act [Fintype X] (A : Matrix Y X ℚ) (v : X → V) (i : Y) := ∑ j, A i j • v j

def walsh (m : ℕ) : Matrix (Finset (Fin m)) (Finset (Fin m)) ℚ :=
  Matrix.of fun S T => (-1:ℚ)^(S ∩ T).card
end
end Sharp

-- Sharp.Sizes
namespace Sharp
open Finset
noncomputable section

def tower : ℕ → ℕ → ℕ
  | 0, m => m
  | h+1, m => 2 ^ tower h m

@[simp] theorem tower_zero (m : ℕ) : tower 0 m = m := rfl
theorem tower_succ (h m : ℕ) : tower (h+1) m = 2 ^ tower h m := rfl

def Sparse {Y X : Type} [Fintype X] [Fintype Y] (A : Matrix Y X ℚ) (t : ℕ) : Prop :=
  (∀ i, (univ.filter fun j => A i j ≠ 0).card ≤ t) ∧
  (∀ j, (univ.filter fun i => A i j ≠ 0).card ≤ t)
end
end Sharp
