import Statement

/-!
# Validation of `Statement.lean` (not part of the trusted target)

Released under Apache 2.0. Prepared with assistance from Claude (Anthropic).

No bound has a proof here. These checks show that the target has the intended shape:

* `challenge_iff_bound_below`: Anthropic's published theorem
  `montgomery_taylor_simple_on_critical_line_mult_cumulative` (its statement copied below, term for
  term) holds exactly when `Bound c` holds for every rational `c` below its constant
  `H = 2 - 1 / cMT = 3/2 - cot(1/√2)/√2`. `H` is irrational (the cotangent of a nonzero algebraic
  number is transcendental, by Lindemann–Weierstrass), so no rational `c` equals it: this is the
  control to the published theorem. The iff itself does not use this fact. The left side does not mention `Bound`, and
  `tests/test_critical_line_zeros.py` compares it with the pinned upstream file.
* `bound_mono`: a larger coefficient implies every smaller one, so the board ranks by `c`.
* `bound_zero`: `Bound 0` holds with no work (the left side is at most `0`), so the form refuses
  `c ≤ 0`.

There is no Lean control that a coefficient above `1` fails: that needs `N(T) → ∞`, which Mathlib
does not have. A coefficient with no proof simply fails the build.
-/

namespace BigOSpeedrun.CriticalLineZeros

/-- Anthropic's theorem is `Bound c` for every rational `c` below its constant. -/
theorem challenge_iff_bound_below :
    (∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, (2 - 1 / cMT - ε) * (Ncount 0 T : ℝ) ≤ N0simple 0 T) ↔
      ∀ c : ℚ, (c : ℝ) < 2 - 1 / cMT → Bound c := by
  unfold Bound
  constructor
  · intro h c hc ε hε
    obtain ⟨T₀, hT₀⟩ := h ε hε
    refine ⟨T₀, fun T hT => le_trans ?_ (hT₀ T hT)⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · intro h ε hε
    obtain ⟨c, hc₁, hc₂⟩ :=
      exists_rat_btwn (show 2 - 1 / cMT - ε / 2 < 2 - 1 / cMT by linarith)
    obtain ⟨T₀, hT₀⟩ := h c hc₂ (ε / 2) (by linarith)
    refine ⟨T₀, fun T hT => le_trans ?_ (hT₀ T hT)⟩
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- A larger coefficient implies every smaller one. -/
theorem bound_mono {c c' : ℚ} (h : Bound c) (hle : c' ≤ c) : Bound c' := by
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := h ε hε
  refine ⟨T₀, fun T hT => le_trans ?_ (hT₀ T hT)⟩
  have hc : (c' : ℝ) ≤ c := by exact_mod_cast hle
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- `Bound 0` needs no work: the left side is at most `0`. -/
theorem bound_zero : Bound 0 := by
  intro ε hε
  refine ⟨0, fun T _ => le_trans ?_ (Nat.cast_nonneg _)⟩
  exact mul_nonpos_of_nonpos_of_nonneg (by push_cast; linarith) (Nat.cast_nonneg _)

#print axioms BigOSpeedrun.CriticalLineZeros.challenge_iff_bound_below
#print axioms BigOSpeedrun.CriticalLineZeros.bound_mono
#print axioms BigOSpeedrun.CriticalLineZeros.bound_zero

end BigOSpeedrun.CriticalLineZeros
