/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.DeformData
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Positivity

namespace Boost.Cone.Deform

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def rnd (x : ℚ) : ℚ := (⌊x * (10^24 : ℚ)⌋ : ℚ) / (10^24 : ℚ)

theorem rnd_le (x : ℚ) : rnd x ≤ x :=
  (div_le_iff₀ (by norm_num : (0 : ℚ) < 10^24)).mpr (Int.floor_le _)

theorem rnd_nonneg {x : ℚ} (hx : 0 ≤ x) : 0 ≤ rnd x := by
  apply div_nonneg _ (by norm_num)
  exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hx (by norm_num : (0 : ℚ) ≤ 10^24))

def lower : ℕ → ℚ → ℚ
  | 0, x => max 0 (x+1)
  | n+1, x => rnd ((lower n (x/2)) ^ 2)

theorem lower_spec (n : ℕ) (x : ℚ) :
    0 ≤ lower n x ∧ (lower n x : ℝ) ≤ Real.exp x := by
  induction n generalizing x with
  | zero =>
    rw [lower]
    refine ⟨le_max_left _ _, ?_⟩
    push_cast
    exact max_le (Real.exp_pos _).le (Real.add_one_le_exp _)
  | succ n ih =>
    rw [lower]
    refine ⟨rnd_nonneg (sq_nonneg _), ?_⟩
    have hs := ih (x/2)
    have hl : (0 : ℝ) ≤ lower n (x/2) := by exact_mod_cast hs.1
    calc
      _ ≤ (lower n (x/2) : ℝ)^2 := by exact_mod_cast rnd_le (lower n (x/2) ^ (2 : ℕ))
      _ ≤ Real.exp ((x/2 : ℚ) : ℝ)^2 := pow_le_pow_left₀ hl hs.2 2
      _ = Real.exp x := by
        push_cast
        rw [sq, ← Real.exp_add, add_halves]

def lo := lower 32

theorem exp_le_inv (x : ℚ) (h : 0 < lo (-x)) : Real.exp (x : ℝ) ≤ ((lo (-x))⁻¹ : ℚ) := by
  have hpos : (0 : ℝ) < lo (-x) := by exact_mod_cast h
  have hle : (lo (-x) : ℝ) ≤ Real.exp (-(x : ℝ)) := by
    simpa only [Rat.cast_neg, lo] using (lower_spec 32 (-x)).2
  rw [Rat.cast_inv, ← neg_neg (x : ℝ), Real.exp_neg]
  simpa only [one_div] using one_div_le_one_div_of_le hpos hle

def digitTest (p : Letter → Prop) [DecidablePred p] (f : Letter → ℚ) (cap : ℚ) : Prop :=
  (∀ i, 0 < lo (-f i)) ∧
    sum14 (fun i => if p i then (lo (-f i))⁻¹ else 0) ≤ lo cap

instance (p : Letter → Prop) [DecidablePred p] (f : Letter → ℚ) (cap : ℚ) :
    Decidable (digitTest p f cap) := by unfold digitTest; infer_instance

theorem digit_bound (p : Letter → Prop) [DecidablePred p] (f : Letter → ℚ) (cap : ℚ)
    (h : digitTest p f cap) :
    (∑ i, if p i then Real.exp (f i : ℝ) else 0) ≤ Real.exp cap := by
  obtain ⟨hp, hsum⟩ := h
  rw [sum14_eq] at hsum
  have hs : (∑ i, (↑(if p i then (lo (-f i))⁻¹ else 0) : ℝ)) ≤ (lo cap : ℝ) := by
    exact_mod_cast hsum
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hs.trans (lower_spec 32 cap).2)
  by_cases hi : p i
  · simp only [if_pos hi]
    exact exp_le_inv _ (hp i)
  · simp [hi]

end Boost.Cone.Deform
