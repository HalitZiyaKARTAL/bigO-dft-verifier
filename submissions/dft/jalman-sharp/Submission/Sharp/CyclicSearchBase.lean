import Submission.Sharp.CyclicShapeCode
import Submission.Sharp.FourierLeaf

set_option autoImplicit false

/-! # Uniform search interface for small Fourier circuits -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
open Sharp.Uniform
open Finset

/-- A common polynomial-time generator for all small-order Fourier leaves
whose finite search space fits the setup budget. -/
def Search (j N₀ : ℕ) : Prop :=
  ∃ k B : ℕ, ∀ {ι : Type} {mode : Bool} {b : Bench mode ι} {s : ι → Shape}
      (g : Shape.Info b s) (M : ι → ℕ),
    b.PolyWord M →
    (b.PolyWord fun i => (2*M i).factorial) →
    (b.Computes sc fun i => knot (2*M i).factorial) →
    (∀ i, 2 ≤ M i) →
    (∀ i a, a < (s i).l → (s i).r a ≤ M i) →
    (∀ i, N₀ ≤ (s i).N) →
    (∀ i, M i ≤ logs j (s i).N.log2) →
    (Small b.size fun i => tower k ((s i).N + M i + 2)) →
    Does (Space.fin g.total) (Space.fin g.total) (fun _ => 0)
      (fun i => (s i).matrix.mulVec) (fun i => (s i).N * ((s i).N.log2.sqrt + 1) * B)
end
end Sharp.Cyclic
