# Integer factoring: the scored subexponential target

This is the direct-submission statement of the
[Integer Factoring board](https://bigospeedrun.com/integer-factoring) in the regime
`2 ^ (b ^ (θ + o(1)))`, where `b` is the bit length of `N`. The board scores that regime
`101 - θ`, and a larger score is better.

## The frozen part

The first 81 lines of [Statement.lean](Statement.lean), without lines 6 and 7, are
[challenges/integer-factoring/Challenge.lean](../integer-factoring/Challenge.lean), byte for byte. Lines 6
and 7 are the two added imports, `Mathlib.Analysis.SpecialFunctions.Pow.Real` and
`Mathlib.Order.Filter.AtTopBot.Basic`, which the scored target needs; Lean takes imports only at the top of
the file. Nothing else above the target is changed, and a test in `tests/` checks exactly this.
The frozen file is Isaac Rudich and Louis-Martin Rousseau's `Challenge.lean` from
[IsaacRudich/SubexponentialDeterministicFactoring](https://github.com/IsaacRudich/SubexponentialDeterministicFactoring)
at commit `c91cc3f4947caca8977e81a5d14244f73b5ae2b1`, byte for byte. The Apache-2.0 licence is kept
next to the statement. See [provenance.json](provenance.json) for the SHA-256 values.

The model therefore does not change between the routes of this board: factoring is Mathlib's
`Nat.minFac`, the machine is Mathlib's `TM2ComputableInTime encodeNat encodeNat`, every stack
alphabet is finite, and the time is the machine's own step count on inputs of `b` bits.

## The scored target

```lean
def Bound (s : ℚ) : Prop :=
  100 < s ∧ s ≤ 101 ∧
    ∃ M : FactoringMachine, M.FiniteAlphabets ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
        (M.time b : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) ^ ((101 - (s : ℝ)) + ε))
```

The verifier substitutes the submitted exact rational into `s` and checks a theorem named
`Race.bound` of that type.

**The parameter is the board score, not the exponent.** `θ = 101 - s`. A submission at score
`301/3` claims `θ = 2/3`. The parameter is the score because the verifier compares the literal in
the submitted theorem with the value on the submission form.

**The range `100 < s ≤ 101` is part of the claim.** It is `0 ≤ θ < 1`, the regime this statement
describes. At `s = 100` the inequality reads `2 ^ (b ^ (1 + ε))`, which a brute-force machine already
satisfies. Because this board ranks a larger score first, such a proof would otherwise take the
record. [Validation.lean](Validation.lean) proves both halves of that: the range refuses `s = 100`
(`not_bound_hundred`), and any machine that factors in exponential time satisfies the claim without
the range at that score (`body_hundred_of_factoringInTime`).

## Validation

[Validation.lean](Validation.lean) is not part of the trusted target and proves no bound. It checks
the shape of the claim (`bound_iff`, `bound_range`), the regime gate (`not_bound_of_le_hundred`,
`not_bound_hundred`), the direction (`bound_mono`: a result at a score gives every smaller score in
range), the exponent at the first claimed score (`bound_two_thirds`: `301/3` is `θ = 2/3`), and the
non-vacuity control above.

## What a submission may carry

A proof on this route may rest on a Lean proof of the Generalized Riemann Hypothesis. Such a proof is
then inside the closure that our kernel replay and axiom audit check, and the profile records the
repository and commit of every dependency. Where a submission carries one, the record note on the
board names that repository and commit, so a reader sees what was checked.

Lean `v4.37.0-rc1`, Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
