# Matroid prophet: trusted statement

Board: https://bigospeedrun.com/other/matroid-prophet

`Statement.lean` is the trusted statement of the `matroid-prophet` profile. It is not a proof of a
bound. For a reduced fraction `p / q` of whole numbers, the race target is:

```lean
theorem Race.bound : OAI.MatroidProphet.Bound ((p : ℚ) / q) := by
  -- proof supplied by a contributor
```

A larger `p / q` is better. The verifier supplies the statement and puts the submitted fraction in place of
`p / q`. The contributor does not choose the board or the definitions.

## What `Bound c` says

`Bound c` is `OneSampleAtAnySeed.{0} (c : ℝ)`. It is OpenAI's one-sample matroid selection challenge
(`OneSampleChallenge`, in the same file, with the constant `(2^310)⁻¹`) with the constant `c`. For every finite
matroid `M` on `Fin n` with ground set `univ`, there are a seed length `bits`, a probability law `ν` on the seeds
and an online rule `A` that is feasible for `M`, such that for every probability space with:

- measurable nonnegative sample weights `S` and value weights `V`, all `2n` coordinates independent, each
  sample `S e` with the same law as `V e`;
- a random seed `R` with law `ν`, independent of `(S, V)`;
- `optimum M (V ω)` integrable;

and for every measurable arrival order `π` (it may depend on all samples, values and seed bits), the reward of
the rule is integrable and `c * E[optimum M V] ≤ E[reward A R S V π]`.

The score is the largest `c` for which that holds. The board's 5.1153·10⁻¹⁰ is a rational number, so the target
takes an exact reduced fraction (up to 1,300 digits in each integer). `Bound` is monotone: a proof at `c` gives
every smaller `c`. For `c ≤ 0` it holds with a trivial rule, so the form refuses `c ≤ 0`.

## Source

The file is a copy of `TrustedStatement.lean` at commit `01e3b98c1278d04fc6d9bc0b2b9fa7c7c2633fcf` of
https://github.com/mvp593/math (Max Petersen, with Codex assistance; branch `matroid-prophet-verifier`), blob
`95c50479`, byte for byte. The same blob is in the reviewed commit `95f799b1`. The definitions up to
`OneSampleChallenge` are OpenAI's (https://github.com/openai/math at
`4eaee87548250b2682affda7d05d947c05554bae`, `lean/ComparatorChallenges/MatroidProphet.lean` without its theorem);
`OneSampleAtAnySeed` and `Bound` are the two additions. A submission copies this file, not the file of the
source repository. It has no `private` declaration. See `provenance.json` and `NOTICE`. The review is in verifier
issue #249.

## Review points

- The hypotheses are exactly OpenAI's published challenge: only the constant is a parameter. No added
  hypothesis, no method selection, no seed-length condition. The author's package proves the stronger
  statement with exactly `47 n + 27` fair seed bits and derives `Bound c` from it.
- The statement imports only Mathlib. It has no proof, no `sorry` and no `set_option`.
- Control of the author (in his package, not trusted): `not_bound_of_one_lt : 1 < c → ¬ Bound c`
  (`SubmissionControls.lean`). With the free matroid on one element and deterministic values, the reward cannot
  exceed the optimum, so a target above 1 is false.
- No control rules out a value between the board's record and 1.

## Pins

Lean `leanprover/lean4:v4.34.1` and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`
(`profiles/lake-manifest.json`, the DFT pin).
