import Submission.Sharp.CPlanStep
import Submission.Sharp.CSeed
import Submission.Sharp.CClosure
import Submission.Sharp.CyclicSearch

set_option autoImplicit false

/-! # Synthesize the small-order Fourier transform uniformly -/
namespace Sharp.Abel.Product

theorem small_circuit (sharing : Shared.Sharing) : ∃ A h j N₀, Cyclic.Leaf A h j N₀ :=
  Plan.closure Plan.initial (Plan.step sharing)

theorem small_program (sharing : Shared.Sharing) : ∃ j N₀, Cyclic.Search j N₀ := by
  obtain ⟨_,_,j,N₀,h⟩ := small_circuit sharing
  exact ⟨j,N₀,Cyclic.search h⟩
end Sharp.Abel.Product
