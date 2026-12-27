import Submission.NativeGate
import Submission.ComplexBridge

/- Verifier-owned application to the official complex target. -/
open OAI.PowerSaving Filter Asymptotics

theorem Race.bound :
    ∃ order solve W, DFTProgram order solve W ∧
      ∀ e : ℝ, 0 < e →
        (fun n : ℕ => (W n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
            Real.log (Real.log (n : ℝ)) ^ ((1 : ℝ) / 1 + e)) := by
  exact CheckedTransfer.nativeGoal VerifierDFT.bound

#print axioms Race.bound
