import Submission.Sharp.CyclicEndpoint
import Submission.Sharp.CMakeLeaf
import Submission.Sharp.CyclicAmortize

set_option autoImplicit false

/-! # Uniform exact DFT from the shared erasure and grouping constructions -/
namespace Sharp
open OAI.PowerSaving Filter Asymptotics

theorem exact_target (shared : Abel.Shared.Sharing)
    (makeChart : ∀ {j N₀ : ℕ}, Cyclic.Search j N₀ → ∃ j' N', Cyclic.Chart j' N') :
    ∃ order solve W, DFTProgram order solve W ∧
    (fun n : ℕ => (W n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - (1 : ℝ) / 2)) := by
  obtain ⟨j,N₀,p⟩ := Abel.Product.small_program shared
  obtain ⟨_,_,a⟩ := makeChart p
  exact Cyclic.endpoint (Cyclic.amortize a)
end Sharp
