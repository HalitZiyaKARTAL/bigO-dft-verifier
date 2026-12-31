import Submission.Sharp.UniformSharedFinish
import Submission.Sharp.UniformShareFinish
import Submission.Sharp.PFinish
import Submission.Sharp.CyclicProfTop

set_option autoImplicit false

section
/-! # Uniform processing of repeated factors in the cyclic reduction -/
namespace Sharp.Uniform.Zed
theorem sharedTop : ∃ c, 1 ≤ c ∧ SharedTop c := shared_of_solve Share.solve
end Sharp.Uniform.Zed

namespace Sharp.Cyclic
open Sharp.Uniform.Zed

theorem chart {j N₀ : ℕ} (h : Search j N₀) : ∃ j' N', Chart j' N' :=
  chartOfPanel (panel_of_shared sharedTop) h
end Sharp.Cyclic
end
