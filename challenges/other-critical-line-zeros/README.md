# Zeta zeros on the critical line: trusted statement

Board: https://bigospeedrun.com/other/critical-line-zeros

`Statement.lean` is the trusted statement of the `critical-line-zeros` direct profile. It is not a proof
of a bound. For a reduced fraction `p / q` of whole numbers, the race target is:

```lean
theorem Race.bound : BigOSpeedrun.CriticalLineZeros.Bound ((p : ℚ) / q) := by
  -- proof supplied by a contributor
```

A larger `p / q` is better. The verifier supplies the statement and puts the submitted fraction in place of
`p / q`. The contributor does not choose the board or the definitions.

## What `Bound c` says

```lean
def Bound (c : ℚ) : Prop :=
  ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ((c : ℝ) - ε) * (Ncount 0 T : ℝ) ≤ N0simple 0 T
```

`Ncount 0 T` is `N(T)`, the number of nontrivial zeros `ρ` of `riemannZeta` (`0 < Re ρ < 1`) with
`0 < Im ρ ≤ T`, counted with multiplicity. `N0simple 0 T` is `N₀ˢ(T)`, the number of those that are simple
and lie on the critical line `Re ρ = 1/2`. So `Bound c` is `liminf_{T → ∞} N₀ˢ(T) / N(T) ≥ c` in the
ε-form of Anthropic's statements: the share of the zeros that are simple and on the critical line, over the
windows `(0, T]`. This is the board's quantity `κ*`.

`Bound c` is Anthropic's theorem `montgomery_taylor_simple_on_critical_line_mult_cumulative` with its
constant `2 - 1 / cMT` replaced by `c`, in the same position. That constant is `H = 3/2 - cot(1/√2)/√2 ≈ 0.6725`.
`H` is irrational: the cotangent of a nonzero algebraic number is transcendental (Lindemann–Weierstrass),
so no rational `c` equals `H`. The control below does not depend on this fact:
`Validation.lean` proves that Anthropic's theorem holds exactly when `Bound c` holds for every
rational `c` below it (`challenge_iff_bound_below`).

`Bound` is monotone: a proof at `c` gives every smaller fraction (`bound_mono`). `c = 0` needs no work
(`bound_zero`: the left side is at most `0`), and a negative `c` is weaker still, so the form refuses
`c ≤ 0`. `c` is at most `1` on this board: `N₀ˢ(T) ≤ N(T)` and `N(T) → ∞`, so `Bound c` is false for every
`c > 1`. `Bound 1` is open.

The form takes `c > H`, checked as `c ≥ 0.672500703679412`, and `c ≤ 1`. Anthropic's row at `H` is Lean Verified on
the site, and the record gate runs only a bound that matches or beats the best Lean Verified row (Lead, 2026-12-09). No
rational equals `H`, so the rule is `c > H`. The floor `0.672500703679412` is `H` rounded up to 15 decimals (`H` is
`0.6725007036794116457…`), so every accepted `c` is above `H`.

## Source

The definitions (`IsNontrivialZero`, `zeroMult`, `zerosIn`, `Ncount`, `Ndist`, `N0star`, `N0simple`, the
Dirichlet versions, and `cMT`), with Anthropic's header and the anonymous sections around them, are the
first 7,294 bytes (6,749 characters) of `zeta23/Challenge.lean` of https://github.com/anthropics/formal-math at commit
`16a5ce41304fcdaea4e0be7c132e1c361dc26da5` (Apache-2.0), copied byte for byte. The whole upstream file is
in this repository, unchanged, as `challenges/critical-line-zeros/Challenge.lean` (Anthropic's
maintainer-only row), so `tests/test_critical_line_zeros.py` compares our copy with it on every run. The
whole definition layer is kept, not only the constants `Bound` uses, so that the auxiliary declarations it
generates keep the same names on both sides of the comparison.

Anthropic's seventeen theorems are NOT copied: their proofs there are `sorry`, and a `sorry` in the trusted
file would put `sorryAx` in the axiom audit of every submission. The header comment at the top of the file
is Anthropic's and describes their file.

`namespace BigOSpeedrun.CriticalLineZeros` with `Bound` is ours (prepared with assistance from Claude
(Anthropic)). It changes no Anthropic definition, and Anthropic did not author the parameterization. The
review is in verifier issue #264.

## Review points

- The parameter sits exactly where Anthropic's constant sits: `((c : ℝ) - ε)` in place of
  `(2 - 1 / cMT - ε)`, with no other change (`ε : ℝ`, `T₀ : ℝ`, `Ncount 0 T`, `N0simple 0 T`).
- The statement imports only Mathlib. It has no proof, no `sorry`, no `set_option` and no `private`
  declaration.
- `Validation.lean` (not trusted) proves `challenge_iff_bound_below`, `bound_mono` and `bound_zero`; each uses
  only `propext`, `Classical.choice` and `Quot.sound`.
- No Lean control shows that `c > 1` fails: that needs `N(T) → ∞`. The form refuses `c > 1`.

## Pins

Lean `leanprover/lean4:v4.33.0-rc2` and Mathlib `51e6992efd06126df61a496bebf8f49482a4e129`
(`profiles/zeta23-lake-manifest.json`, the pins of Anthropic's zeta23 package), with the tools of
`profiles/tools-v4.33.0-rc2.json`. The statement builds with `autoImplicit = false`; the `Submission` root
builds with Lean's default `autoImplicit = true`, as Anthropic's lakefile does.
