import Statement
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Validation of `Statement.lean` (not part of the trusted target)

The scored target `Bound` has no proof here, and none is claimed. These checks show what it means:

* `bound_iff`, `bound_range`: the shape of the claim and its range.
* `not_bound_of_le_hundred`, `not_bound_hundred`: the regime gate. No score of 100 or less is a result.
* `body_hundred_of_factoringInTime`: the reason the gate is needed. Any machine that factors in
  exponential time `C * 2 ^ b` satisfies the claim WITHOUT its range at score 100. The board's own
  score-0 result gives such a machine (take `k = 1`), and that result is Lean Verified on the board.
  So only the range refuses the trivial reading, and the quantifiers of `Body` are not vacuous.
* `bound_mono`: larger is better, in the direction this board ranks.
* `bound_two_thirds`: at the claimed score `301/3` the exponent is exactly `2/3`.
-/

namespace BigOSpeedrun.IntegerFactoring

open Factoring Filter

/-- The claim of `Bound` without its range. Used only in this file, to show what the range refuses. -/
def Body (s : ℚ) : Prop :=
  ∃ M : FactoringMachine, M.FiniteAlphabets ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
      (M.time b : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) ^ ((101 - (s : ℝ)) + ε))

theorem bound_iff (s : ℚ) : Bound s ↔ 100 < s ∧ s ≤ 101 ∧ Body s := Iff.rfl

theorem bound_range {s : ℚ} (h : Bound s) : 100 < s ∧ s ≤ 101 := ⟨h.1, h.2.1⟩

/-- The regime gate. -/
theorem not_bound_of_le_hundred {s : ℚ} (h : s ≤ 100) : ¬ Bound s := fun hb => absurd hb.1 (not_lt.2 h)

theorem not_bound_hundred : ¬ Bound 100 := not_bound_of_le_hundred le_rfl

/-- Larger is better: a result at score `s` gives every smaller score still in the range. -/
theorem bound_mono {s t : ℚ} (hts : t ≤ s) (ht : 100 < t) (h : Bound s) : Bound t := by
  obtain ⟨-, hs101, M, hfin, hM⟩ := h
  refine ⟨ht, le_trans hts hs101, M, hfin, fun ε hε => ?_⟩
  have hexp : (101 - (s : ℝ)) + ε ≤ (101 - (t : ℝ)) + ε := by
    have : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast hts
    linarith
  filter_upwards [hM ε hε, eventually_ge_atTop 1] with b hb hb1
  have hb1' : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
  refine le_trans hb ?_
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (Real.rpow_le_rpow_of_exponent_le hb1' hexp)

/-- At the claimed score `301/3` the exponent is exactly `2/3`. -/
theorem bound_two_thirds :
    Bound (301 / 3) ↔
      ∃ M : FactoringMachine, M.FiniteAlphabets ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
          (M.time b : ℝ) ≤ (2 : ℝ) ^ ((b : ℝ) ^ ((2 : ℝ) / 3 + ε)) := by
  have hcast : (101 : ℝ) - ((301 / 3 : ℚ) : ℝ) = (2 : ℝ) / 3 := by norm_num
  unfold Bound
  rw [hcast]
  constructor
  · rintro ⟨-, -, hM⟩
    exact hM
  · intro hM
    exact ⟨by norm_num, by norm_num, hM⟩

/-- Why the range is needed. A machine that factors in exponential time satisfies the claim without
its range at score 100: `101 - 100 + ε = 1 + ε`, and `C * 2 ^ b ≤ 2 ^ (b ^ (1 + ε))` for all large `b`. -/
theorem body_hundred_of_factoringInTime {C : ℕ} (h : FactoringInTime fun n => C * 2 ^ n) :
    Body 100 := by
  have hcast : (101 : ℝ) - ((100 : ℚ) : ℝ) = 1 := by norm_num
  obtain ⟨M, hfin, hM⟩ := h
  unfold Body
  rw [hcast]
  refine ⟨M, hfin, fun ε hε => ?_⟩
  have hgrow : Tendsto (fun b : ℕ => (b : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [hgrow.eventually_ge_atTop (2 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (C : ℝ)] with b h2 h1 hC
  have hb0 : (0 : ℝ) ≤ (b : ℝ) := le_trans zero_le_one h1
  have hstep : (M.time b : ℝ) ≤ (C : ℝ) * 2 ^ b := by exact_mod_cast hM b
  have hCle : (C : ℝ) ≤ 2 ^ C := by
    have := Nat.lt_two_pow_self (n := C)
    exact_mod_cast this.le
  have hsum : (C : ℝ) * 2 ^ b ≤ (2 : ℝ) ^ (C + b) := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right hCle (by positivity)
  have hexp : ((C : ℝ) + (b : ℝ)) ≤ (b : ℝ) ^ (1 + ε) :=
    calc (C : ℝ) + (b : ℝ) ≤ 2 * (b : ℝ) := by linarith
      _ ≤ (b : ℝ) ^ ε * (b : ℝ) := mul_le_mul_of_nonneg_right h2 hb0
      _ = (b : ℝ) ^ (1 + ε) := by
            rw [Real.rpow_add' hb0 (ne_of_gt (by linarith)), Real.rpow_one]
            ring
  calc (M.time b : ℝ) ≤ (C : ℝ) * 2 ^ b := hstep
    _ ≤ (2 : ℝ) ^ (C + b) := hsum
    _ = (2 : ℝ) ^ ((C : ℝ) + (b : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ) (C + b)]
          push_cast
          ring_nf
    _ ≤ (2 : ℝ) ^ ((b : ℝ) ^ (1 + ε)) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp

end BigOSpeedrun.IntegerFactoring
