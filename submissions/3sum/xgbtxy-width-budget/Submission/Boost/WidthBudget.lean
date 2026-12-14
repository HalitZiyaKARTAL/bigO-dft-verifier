/- SPDX-License-Identifier: Apache-2.0
This module refines Tao He's 14-letter 3SUM schedule from Big O Speedrun
submission 357. The cover, kernel, safety proof and compiler are unchanged.
The final assembly follows Boost.bound in Submission.Boost.Result.
See the credits, NOTICE and license in Submission.lean.
-/
import Submission.Boost.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Filter
namespace Boost.WidthBudget

variable {κ b : ℕ}

/-- The cost in binary digits per bit of input. The second term is tunable:
the compiler fixes κ before we select the radix, and neither depends on n. -/
def rate (κ b : ℕ) : ℝ := 2106643 / 1097334 + (κ : ℝ) / b

theorem rate_nonneg (κ b : ℕ) : 0 ≤ rate κ b := by
  unfold rate
  positivity

/-- Keep the division by the chosen bit width, charging only its rounding
and the two guard bits to the constant term. -/
theorem digit_budget (hb : 1097334 * κ + 10 ≤ b) (n : ℕ) :
    (Lift.dim κ b n : ℝ) ≤ (κ : ℝ) / b * n.log2 + 4 := by
  have bp : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hn : Lift.dim κ b n * b ≤ κ * n.log2 + 4 * b := by
    unfold Lift.dim Lift.width
    have hd := Nat.div_mul_le_self (κ * (n.log2 + 2) + 2) b
    have hx : 2 * κ + 2 ≤ b := by omega
    linarith only [hd, hx]
  have h : (Lift.dim κ b n : ℝ) * b ≤ (κ : ℝ) * n.log2 + 4 * b := by
    exact_mod_cast hn
  apply (mul_le_mul_iff_left₀ bp).mp
  rw [add_mul, mul_right_comm (_ / _) _ (b : ℝ), div_mul_cancel₀ _ bp.ne']
  exact h

theorem step_budget (l n : ℕ) :
    ((2106643 * l * Schedule.steps l n : ℕ) : ℝ) ≤
      (2106643 / 1097334 : ℝ) * n.log2 + 2106643 * l := by
  have h : (1097334 : ℝ) * l * (Schedule.steps l n : ℝ) ≤
      (n.log2 : ℝ) + 1097334 * l := by
    exact_mod_cast (show 1097334 * l * Schedule.steps l n ≤ n.log2 + 1097334 * l by
      unfold Schedule.steps
      rw [mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le ..) _)
  push_cast
  linarith only [h]

theorem work (hb : 1097334 * κ + 10 ≤ b) (l n : ℕ) :
    ((2^(Lift.dim κ b n) * meter l (Schedule.steps l n) : ℕ) : ℝ) ≤
      ((2^(2106643 * l + 4) : ℕ) : ℝ) * ((n : ℝ) + 2)^(rate κ b) := by
  have he : ((Lift.dim κ b n + 2106643 * l * Schedule.steps l n : ℕ) : ℝ) ≤
      ((2106643 * l + 4 : ℕ) : ℝ) + (n.log2 : ℝ) * rate κ b := by
    unfold rate
    have hs := step_budget l n
    push_cast at hs ⊢
    linarith only [digit_budget hb n, hs]
  have hlog : (2 : ℝ)^n.log2 ≤ (n : ℝ) + 2 := by
    have h : 2^n.log2 ≤ n + 2 := by
      by_cases hn : n = 0
      · subst n
        decide
      exact (Nat.log2_self_le hn).trans (Nat.le_add_right ..)
    exact_mod_cast h
  unfold meter
  rw [← pow_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hlog (rate_nonneg κ b)) (by positivity))
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he

/-- Any strictly positive excess over the meter rate suffices, even after
imposing the minimum radix required by the safety argument. -/
theorem choose_width {r : ℝ} (hr : 2106643 / 1097334 < r) (κ : ℕ) :
    ∃ b : ℕ, 1097334 * κ + 10 ≤ b ∧ rate κ b < r := by
  have hδ := sub_pos.mpr hr
  obtain ⟨t, ht⟩ := exists_nat_gt ((κ : ℝ) / (r - 2106643 / 1097334))
  let b := max t (1097334 * κ + 10)
  have hb : 1097334 * κ + 10 ≤ b := le_max_right ..
  have hp : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hh := (div_lt_iff₀ hδ).mp (ht.trans_le
    (show (t : ℝ) ≤ b by exact_mod_cast (show t ≤ b from le_max_left ..)))
  refine ⟨b, hb, ?_⟩
  unfold rate
  rw [add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hp, mul_comm _ (b : ℝ)]
  exact hh

/-- Every rational exponent strictly above the meter rate is attainable.
The order of choices is essential: the bit width is fixed before selecting
the cover and its prime, so increasing the radix preserves uniformity in n. -/
theorem above_meter {r : ℚ} (hr : 2106643 / 1097334 < r) :
    EndStatement.ThreeSum.SolvedInTime r := by
  apply Boost.compile ((by norm_num : (0 : ℚ) < 2106643 / 1097334).trans hr)
  intro κ
  have hr' : (2106643 / 1097334 : ℝ) < r := by
    have h : ((2106643 / 1097334 : ℚ) : ℝ) < (r : ℝ) := Rat.cast_lt.mpr hr
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  obtain ⟨b, hb, hrate⟩ := choose_width hr' κ
  obtain ⟨t, ht⟩ := eventually_atTop.1
    (Schedule.choose (κ := κ) (b := b) (m := 4000000) hb le_rfl)
  obtain ⟨u, hu, v, w⟩ := ((eventually_gt_atTop t).and
    (Cone.cover_exists.and Cone.kernel_exists)).exists
  obtain ⟨C⟩ := v
  obtain ⟨K⟩ := w
  have hl : t < 120 * u := by omega
  obtain ⟨hb', hm, hp, hdet, ss, fs, safe, _⟩ := ht _ hl.le _ C
  have h : TrialOK C 4000000 (2^b) :=
    solve C K (by omega) 4000000 (2^b) hm hp hdet
  exact ⟨_, lift_ok C κ b 4000000 (Schedule.steps (120 * u)) hb' hp h ss fs safe,
    rate κ b, rate_nonneg κ b, hrate, 2^(2106643 * (120 * u) + 4),
    fun i => work hb (120 * u) i.n⟩

end Boost.WidthBudget
