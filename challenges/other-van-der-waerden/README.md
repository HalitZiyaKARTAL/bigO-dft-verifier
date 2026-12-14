# Van der Waerden numbers: trusted statement

Board: https://bigospeedrun.com/other/van-der-waerden

`Statement.lean` is the trusted statement of the `van-der-waerden` profile. It is not a proof of a
bound. For a reduced fraction `p / q` of whole numbers, the race target is:

```lean
theorem Race.bound : BigOSpeedrun.VanDerWaerden.Bound ((p : ℚ) / q) := by
  -- proof supplied by a contributor
```

A larger `p / q` is better. The verifier supplies the statement and puts the submitted coefficient in
place of `p / q`. The contributor does not choose the board or the definitions.

## What `Bound c` says

```lean
def Bound (c : ℚ) : Prop :=
  ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,
    (k : ℝ) ^ ((c : ℝ) * k * (Nat.log 2 r : ℝ)) < (W r k : ℝ)
```

`W r k` is the least positive `N` such that every coloring of `ℕ` with `r` colors has a monochromatic
`k`-term arithmetic progression below `N`, and `Nat.log 2 r` is `⌊log₂ r⌋`. So `Bound c` is
`W_r(k) > k^{c k ⌊log₂ r⌋}` for every `k ≥ K` and every `r ≥ 2`, with ONE threshold `K` for all `r`:
the uniform form, which is the form of the board and of OpenAI's theorem. A proof of
`∀ r, ∃ K, ...` does not satisfy it.

The board records the coefficient `c`; higher is better. `Bound` is monotone: a proof at `c` gives
every smaller coefficient (`bound_mono` in `Validation.lean`).

`c = 0` makes the left side `k ^ 0 = 1`, so `Bound 0` is `1 < W r k`, which is true for every `k ≥ 2`
and needs no work; a negative `c` is weaker still. The form refuses `c ≤ 0` (`submissions.ZERO_REFUSED`
and the digit grammar, which has no minus sign). There is no upper gate: an unprovable coefficient has
no Lean proof and fails the build.

A proof of `Bound c` also forces `W r k` to be finite for every `k ≥ max K 1` and `r ≥ 2`: the left side
is then at least `1`, and `W r k = 0` (the value of `sInf` on the empty set) would make the inequality
false. So the target is not satisfied by an empty-set reading of `W`.

## Source

The definitions `MonoAP`, `HasMonoAP`, `IsRamsey` and `W`, and the `open Filter` after them, are the
definitions of `lean/ComparatorChallenges/QuantitativeVanDerWaerden.lean` of
https://github.com/openai/math at commit `1581d4cbdd69a0faf34b2089614fe2a814316a6a` (Apache-2.0),
copied byte for byte. The whole upstream file is also in this repository, unchanged, as
`challenges/van-der-waerden/Challenge.lean` (OpenAI's maintainer-only row), so
`tests/test_van_der_waerden.py` compares our copy with it on every run.

OpenAI's one theorem, `uniform_lower_bound` at the coefficient `1/100000`, is NOT copied: its proof
there is `sorry`, and a `sorry` in the trusted file would put `sorryAx` in the axiom audit of every
submission. `Validation.lean` instead states that right-hand side as the control
`bound_iff_challenge`, and the same test compares the control with the pinned upstream theorem.

`namespace BigOSpeedrun.VanDerWaerden` with `Bound` is ours (prepared with assistance from Claude
(Anthropic)). It changes no OpenAI definition, and OpenAI did not author the parameterization. See
`provenance.json` and `NOTICE`. The review is in verifier issue #259.

## Review points

- The parameter sits exactly where OpenAI's literal sits, with the same association
  (`(c : ℝ) * k * (Nat.log 2 r : ℝ)`), so `Bound (1/100000)` is their theorem and `Bound c` is the
  honest generalization. Both sides of the exponent and the base are real, so `^` is `Real.rpow`.
- The statement imports only Mathlib. It has no proof, no `sorry` and no `set_option`.
- `Validation.lean` (not trusted) proves `bound_iff_challenge` and `bound_mono`.
- No control rules out a coefficient between the board's record and the truth: that needs an upper
  bound for `W r k`. A wrong upper gate would be worse than none (Reviewer, 2026-12-06).

## Pins

Lean `leanprover/lean4:v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`
(`profiles/lake-manifest.json`, the DFT pin), with `autoImplicit = false`, the default of this
repository and of OpenAI's lakefile at the pinned commit.
