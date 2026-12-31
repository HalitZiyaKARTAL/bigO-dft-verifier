import Submission.Sharp.CyclicTransfer

set_option autoImplicit false

/-! # Express the square root bound in the exact DFT challenge format -/
namespace Sharp.Cyclic
open OAI.PowerSaving Filter Asymptotics

theorem endpoint (h : ∃ j N₀, Runs j N₀) :
    ∃ order solve W, DFTProgram order solve W ∧
    (fun n : ℕ => (W n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - (1 : ℝ) / 2)) := by
  obtain ⟨o,s,W,p,w⟩ := transfer h
  refine ⟨o,s,W,p,?_⟩
  unfold RealWork at w
  rw [show 1 - (1:ℝ) / 2 = 1/2 by norm_num]
  simpa only [Real.sqrt_eq_rpow, Nat.cast_one, mul_one] using w
end Sharp.Cyclic
