import Mathlib

def RiemannZetaZerosOnLine : Prop :=
  ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 → s.re = 1 / 2

def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

def PrimitiveDirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-!
# GRH measuring run: the statement

This file is NOT a Big O Speedrun race statement and no record rests on it. It exists for one
closed, test-only maintainer run (profiles/direct.json, key `grh-measure`, submissions.CLOSED)
that measures what the Generalized Riemann Hypothesis proof costs in our own jobs: the proof that
a deterministic-factoring submission would import (verifier #327).

Everything above this comment is a byte copy of the WHOLE file `src/Statements.lean` of
leanprover-community/riemann-hypothesis at commit 2d39be8e0f21c2e58b067f6e70e6d21dc63a4c99
(Apache-2.0; the proof is Levent Alpöge's, with Claude): all four definitions, in the same order,
with nothing declared before them. A copy of `DirichletLZerosOnLine` alone is refused by Comparator:
Lean moves a proof subterm of a definition into an auxiliary constant `<decl>._proof_1` and reuses
an identical one of an EARLIER definition in the same module, so the definition's value names
another constant when the definitions before it differ (GRH smokes #373 and #382; task 49290141).
The theorem below is the statement of `LFunction_eq_zero_re` of that repository's `src/Main.lean`,
with `sorry` in place of its proof, as the repository's own `Challenge.lean` states it for Comparator.
-/

theorem LFunction_eq_zero_re : DirichletLZerosOnLine := by
  sorry
