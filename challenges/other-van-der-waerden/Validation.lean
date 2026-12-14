import Statement

/-!
# Validation of `Statement.lean` (not part of the trusted target)

Released under Apache 2.0. Prepared with assistance from Claude (Anthropic).

No bound has a proof here. These checks show that the target has the intended shape:

* `bound_iff_challenge`: at `c = 1/100000` the target is the statement of OpenAI's
  `uniform_lower_bound`, term for term (the control to the published theorem). Its content is that
  the rational literal casts to the real literal: the right-hand side below is a copy of the
  published statement, which `tests/test_van_der_waerden.py` compares with the pinned upstream file.
* `bound_mono`: a larger coefficient implies every smaller one, so the board ranks by `c`.

There is no cheap control that a large coefficient fails: that needs an upper bound for `W r k`,
which we do not have. A coefficient with no proof simply fails the build.
-/

namespace BigOSpeedrun.VanDerWaerden

open OAI.QuantitativeVanDerWaerden

/-- At `c = 1/100000` the target is the statement of OpenAI's `uniform_lower_bound`. -/
theorem bound_iff_challenge :
    Bound (1 / 100000) ↔ ∃ K : ℕ, ∀ k ≥ K, ∀ r ≥ 2,
      (k : ℝ) ^ ((1 / 100000 : ℝ) * k * (Nat.log 2 r : ℝ)) < (W r k : ℝ) := by
  unfold Bound
  norm_num

/-- A larger coefficient implies every smaller one. -/
theorem bound_mono {c c' : ℚ} (h : Bound c) (hle : c' ≤ c) : Bound c' := by
  obtain ⟨K, hK⟩ := h
  refine ⟨max K 1, fun k hk r hr => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast le_of_max_le_right hk
  have hlt := hK k (le_of_max_le_left hk) r hr
  refine lt_of_le_of_lt ?_ hlt
  apply Real.rpow_le_rpow_of_exponent_le hk1
  have hc : (c' : ℝ) ≤ c := by exact_mod_cast hle
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg k))
    (Nat.cast_nonneg _)

#print axioms BigOSpeedrun.VanDerWaerden.bound_iff_challenge
#print axioms BigOSpeedrun.VanDerWaerden.bound_mono

end BigOSpeedrun.VanDerWaerden
