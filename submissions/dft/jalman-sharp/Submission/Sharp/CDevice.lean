import Submission.Sharp.CBound

set_option autoImplicit false

/-! # An oriented low-rank digit over complex scalars -/
namespace Sharp.Abel.Digit
open Finset

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

structure Device (Y R : Type) [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R] where
  A : Matrix Y Y ℤ
  skew : ∀ i j, A i j = -A j i
  U : Matrix Y R ℂ
  V : Matrix R Y ℂ
  u : ∀ ζ, CBound ζ U 1
  v : ∀ ζ, CBound ζ V 1
  diag : ∀ i, (U * V) i i = 1
  orient : ∀ i j, i ≠ j → (U*V) i j ≠ 0 → A i j = 1
  edge : ∃ i j, i ≠ j ∧ (U*V) i j ≠ 0
end
end Sharp.Abel.Digit
