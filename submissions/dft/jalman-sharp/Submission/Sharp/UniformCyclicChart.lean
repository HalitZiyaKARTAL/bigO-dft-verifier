import Submission.Sharp.CyclicSearchBase
import Submission.Sharp.UniformLayout

set_option autoImplicit false

/-! # The reusable program for products of small-order Fourier transforms -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench
open Sharp.Uniform (Space Does)
noncomputable section

def columns (s : Shape) (J : ℕ) (x : Fin (s.N * J) → ℂ) (p : Fin (s.N * J)) : ℂ :=
  let a := finProdFinEquiv.symm p
  s.matrix.mulVec (fun t => x (finProdFinEquiv (t,a.2))) a.1

def Chart (j N₀ : ℕ) : Prop :=
  ∃ L : ℕ, ∀ {ι : Type} {b : Bench false ι} {s : ι → Shape}
      (g : Shape.Info b s) (M : ι → ℕ),
    b.PolyWord M →
    (b.PolyWord fun i => (2*M i).factorial) →
    (b.Computes sc fun i => knot (2*M i).factorial) →
    (∀ i, 2 ≤ M i) →
    (∀ i a, a < (s i).l → (s i).r a ≤ M i) →
    (∀ i, N₀ ≤ (s i).N) →
    (∀ i, M i ≤ logs j (s i).N.log2) →
    ∃ (J : ι → ℕ) (w : b.PolyWord J), (∀ i, 0 < J i) ∧
      Does (Space.fin (g.total.mul w)) (Space.fin (g.total.mul w)) (fun _ => 0)
        (fun i => columns (s i) (J i))
        (fun i => (s i).N * ((s i).N.log2.sqrt + 1) * L * J i)
end
end Sharp.Cyclic
