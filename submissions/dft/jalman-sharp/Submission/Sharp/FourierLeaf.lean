import Submission.Sharp.CyclicShape
import Submission.Sharp.CCircuit
import Submission.Sharp.HTower

set_option autoImplicit false

/-! # Small-order Fourier circuits with bounded coefficients -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral
open Sharp.Abel

noncomputable section

def Shape.matrix (s : Shape) : Matrix (Fin s.N) (Fin s.N) ℂ :=
  Matrix.of fun x y => s.fourier (s.decode x) (s.decode y)

def Leaf (A h j N₀ : ℕ) : Prop :=
  ∀ (s : Shape) (M : ℕ), 2 ≤ M →
    (∀ i < s.l, s.r i ≤ M) → N₀ ≤ s.N →
    M ≤ logs j s.N.log2 →
    CCircuit (knot (2*M).factorial) s.matrix (s.N * (s.N.log2.sqrt+1) * A)
      (tower h (s.N.log2+2))
end
end Sharp.Cyclic
