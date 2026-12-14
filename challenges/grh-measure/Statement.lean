import Mathlib

/-!
# GRH measuring run: the statement

This file is NOT a Big O Speedrun race statement and no record rests on it. It exists for one
closed, test-only maintainer run (profiles/direct.json, key `grh-measure`, submissions.CLOSED)
that measures what the Generalized Riemann Hypothesis proof costs in our own jobs: the proof that
a deterministic-factoring submission would import (verifier #327).

`DirichletLZerosOnLine` below is a byte copy of the definition in `src/Statements.lean` of
leanprover-community/riemann-hypothesis at commit 2d39be8e0f21c2e58b067f6e70e6d21dc63a4c99
(Apache-2.0; the proof is Levent Alpöge's, with Claude). The theorem below is the statement of
`LFunction_eq_zero_re` of that repository's `src/Main.lean`, with `sorry` in place of its proof,
as the repository's own `Challenge.lean` states it for Comparator.
-/

def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

theorem LFunction_eq_zero_re : DirichletLZerosOnLine := by
  sorry
