# Contingency tables: trusted statement

Board: https://bigospeedrun.com/other/contingency-tables

`Statement.lean` is the trusted statement of the `contingency-tables` profile. It is not a proof of a
bound. For a whole number `e` and a reduced fraction `a / b` of whole numbers, the race target is:

```lean
theorem Race.bound : BigOSpeedrun.ContingencyTables.Bound e ((a : ℚ) / b) := by
  -- proof supplied by a contributor
```

The form takes the bound as `A*d^e` (such as `150000*d^5`), or as `A` alone for `e = 17` (the meaning it had before
verifier #371). A smaller exponent is better, then a smaller constant. The verifier supplies the statement and puts
the submitted exponent and constant in place of `e` and `a / b`. The contributor does not choose the board or the
definitions.

## What `Bound p A` says

```lean
def Bound (p : ℕ) (A : ℚ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [LinearOrder I] [LinearOrder J]
    (r : I → ℕ) (c : J → ℕ) (htotal : ∑ i, r i = ∑ j, c j) (H : IdealStates r c → ℝ),
    (feasibleChain r c htotal).variance H ≤
      ((A : ℝ) * (dimensionAllowance (I := I) (J := J) : ℝ) ^ p) * (feasibleChain r c htotal).energy H
```

For all finite, linearly ordered row and column index types, all natural row margins `r` and column margins `c`
with equal totals, and every real function `H` on the states of the chain, the variance of `H` is at most
`A d^p` times its energy (its Dirichlet form). So the inverse spectral gap of the chain is at most `A d^p`,
with `d = dimensionAllowance = 10 + (m+1)(n+1)` for `m` rows and `n` columns. The board ranks a smaller `p` first,
then a smaller `A` (verifier #371; until then the exponent was fixed at 17). `Bound` is monotone in both: a proof at
`(p, A)` gives every larger constant at `p` (`bound_mono`) and every larger exponent at `A`
(`bound_mono_exp`, which uses `d ≥ 10`), both in `Validation.lean`. A smaller exponent ranks first whatever its
constant: that is the board's rule for the growth in `d`. For a small `d`, a large constant can still make `A d^p`
the larger number.

The chain is EcoDataLab's feasible ideal auxiliary chain `Math115.IdealOracleScales.feasibleChain`: their
completion chain on the physical states at the scales `U = 5d^3` and `L = 3d`, built from OpenAI's #115 proof
code (the Metropolis completion chain, the small-cell proposal and the physical repair graph). No upstream
challenge file states this chain: OpenAI's comparator challenge for #115 states the sampler and the counting
results, not the chain. So the trusted statement is EcoDataLab's chain, built from OpenAI's proof code, as Nil
decided on 2026-12-12 (verifier #321).

`A = 0` is false at every exponent (`not_bound_zero p` in `Validation.lean`: on two rows and two columns with all
margins `1` the chain has two states, and the indicator of one has positive variance). The form refuses `A ≤ 0`
(`submissions.ZERO_REFUSED`, and the digit grammar has no minus sign). The exponent is a whole number from `0` to
`17`, and the weakest bound the form takes is `80000 d^17`, EcoDataLab's own Lean bound: `bound_17_80000_iff` in
`Validation.lean` shows that `Bound 17 80000` is the type of their theorem
`Math115.IdealRepairRefinement.feasibleChain_poincare_d17_refined` (`128 * 5^4 = 80000`), term for term.

## Source

Everything before `namespace BigOSpeedrun.ContingencyTables` is copied byte for byte from two pinned
repositories (both Apache-2.0):

- https://github.com/openai/math at `fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb` (`lean/OAI/...`), and
- https://github.com/EcoDataLab/contingency-tables at `d851f00508840e5182fe5e9328446e65626f6e6b`
  (`formal/Math115/...`).

The copied part is the definition closure of `feasibleChain`, `IdealStates`, `dimensionAllowance` and
`FiniteChain.variance`/`energy`: every definition they use, and every lemma those definitions use, with its
proof (384 declarations, 2,006 source lines, 423 of them in definitions). It is in 53 blocks, one per upstream
file, in import order. Each block starts with a marker `-- source: <repository> <commit> <path>, lines ...` that
names the upstream lines it keeps, and each is wrapped in its own `section ... end`, so the `open` and `variable`
lines of one file do not reach the next. The only changed lines are scope lines: 19 `open` lines lost
namespaces that hold no copied declaration, and 3 such lines are removed (Lean rejects an `open` of an unknown
namespace). Two theorems lose the word `private` (`sum_decrease_one` in `Model.lean`, `accept_mass` in
`MetropolisChain.lean`): Comparator matches constants by name, and a private name carries its module, so a copy
could never match it. No other line inside a declaration is changed. The file imports `Mathlib` (the upstream files import parts of
the same Mathlib).

To check the copy against the pinned sources, clone both repositories and run
`python3 -I check_copy.py Statement.lean <EcoDataLab clone> <openai/math clone>`: it reads the pinned commits from
the clones' git objects and compares every kept line with the upstream line its marker names. `provenance.json` lists the 53 files with their sha256.

`namespace BigOSpeedrun.ContingencyTables` with `Bound` is ours (prepared with assistance from Claude
(Anthropic)). It changes no copied declaration, and neither OpenAI nor EcoDataLab authored the
parameterization. See `provenance.json` and `NOTICE`. The review is in verifier issue #321.

## Submitting

Copy `Statement.lean` byte for byte into your sources (for example `Submission/ContingencyTablesStatement.lean`),
and import it where you state `Race.bound`. Your proof may not define the copied names again: import them from
the copy. Put every other source under `Submission/`, with imports renamed to `Submission.*`. The `Submission`
root builds with `autoImplicit = false`, Lean `leanprover/lean4:v4.34.1` and the Mathlib pin in
`profiles/lake-manifest.json`. The Lean source must be under 150 MB in total.

## Validation

`Validation.lean` (not trusted) builds with the statement on the profile's Lean and Mathlib:
`bound_mono`, `bound_80000_iff` and `not_bound_zero`, each with the axioms `propext`, `Classical.choice` and
`Quot.sound` only.
