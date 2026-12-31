/-
Exact DFT in O(n sqrt(log n)) for every positive length.

Josh Alman (jalman) supplied the Walsh construction and the extension to
finite abelian Fourier transforms. The uniform RAM formalization and
supporting arguments were prepared with OpenAI Codex.

The author explains the algorithm in "Optimal-Size Linear Circuits for
the Walsh-Hadamard Transform and all Finite Abelian Fourier Transforms".
We will also post the paper at https://hexagonmath.org/ very soon.

The exact RAM model is due to OpenAI. This proof reuses and adapts the
Lean work of Halit Ziya KARTAL in Logception3, verifier PR 450, revision
226a6fe96cf2a5bc57a755bbc03f206f80422ecc, under Apache-2.0.
His source credit appears in Submission/texts/credits.lean. The construction
also draws on Lixi Ye's short paths and the reductions of Good and Bluestein.
-/
import Submission.Sharp.ExactTarget
import Submission.Sharp.CShareProof
import Submission.Sharp.UniformCyclicFinish

open OAI.PowerSaving Filter Asymptotics
set_option autoImplicit false

/-- A fixed pair of exact programs works at all positive transform lengths. -/
theorem Race.bound : ∃ order solve W, DFTProgram order solve W ∧
    (fun n : ℕ => (W n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) * (Real.log (n : ℝ)) ^ (1 - (1 : ℝ) / 2)) := by
  exact Sharp.exact_target Sharp.Abel.Shared.sharing Sharp.Cyclic.chart

