/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CompWidth
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Boost.RAM
open EndStatement

noncomputable section

theorem log_power {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    (n.log2 : ℝ) + 2 ≤ (1/δ/Real.log 2 + 2) * ((n:ℝ)+2)^δ := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : (1:ℝ) ≤ (n:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 := Real.one_le_rpow h1 hδ.le
  have h3 := Real.rpow_le_rpow (Nat.cast_nonneg n) (show (n:ℝ) ≤ (n:ℝ)+2 by linarith) hδ.le
  calc
    _ ≤ Real.log n / Real.log 2 + 2 := add_le_add_left (Real.log2_le_logb n) _
    _ ≤ ((n:ℝ)+2)^δ / δ / Real.log 2 + 2 := by
      exact add_le_add_left (div_le_div_of_nonneg_right ((Real.log_natCast_le_rpow_div n hδ).trans
        (div_le_div_of_nonneg_right h3 hδ.le)) hlog.le) _
    _ ≤ _ := by simp only [div_eq_mul_inv]; linarith only [h2]

theorem time_power {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (d k C : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n t : ℕ, (t:ℝ) ≤ C * ((n:ℝ)+2)^a →
      (duration d k n t : ℝ) ≤ M * ((n:ℝ)+2)^b := by
  let δ := (b-a)/((k:ℝ)+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) (by positivity)
  have heq : a + δ * ((k:ℝ)+1) = b := by
    dsimp only [δ]
    rw [div_mul_cancel₀ _ (by positivity : (k:ℝ)+1 ≠ 0)]
    ring
  have he : a + δ * (k:ℝ) ≤ b := by linarith
  let L := 1/δ/Real.log 2 + 2
  have hL : 0 < L := by
    have := Real.log_pos (by norm_num : (1:ℝ) < 2)
    dsimp [L]; positivity
  refine ⟨(C+1:ℝ)*L^k + (d+10:ℝ),by positivity,?_⟩
  intro n t ht
  let x := (n:ℝ)+2
  have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hx' : 0 < x := by linarith
  have hm : (t:ℝ)+1 ≤ ((C:ℝ)+1)*x^a := by
    rw [add_mul,one_mul]; exact add_le_add ht (Real.one_le_rpow hx ha)
  have hp : ((n.log2:ℝ)+2)^k ≤ (L*x^δ)^k :=
    pow_le_pow_left₀ (by positivity) (log_power hδ n) k
  have hu : ((t:ℝ)+1)*((n.log2:ℝ)+2)^k ≤ ((C:ℝ)+1)*L^k*x^b := by
    calc
      _ ≤ (((C:ℝ)+1)*x^a)*(L*x^δ)^k := mul_le_mul hm hp (by positivity) (by positivity)
      _ = ((C:ℝ)+1)*L^k*x^(a+δ*(k:ℝ)) := by
        rw [Real.rpow_add hx',Real.rpow_mul_natCast hx'.le,mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx he) (by positivity)
  have hd : (d:ℝ)+10 ≤ ((d:ℝ)+10)*x^b :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx (ha.trans hab.le))
  change _ ≤ _ * x^b
  unfold duration fuel
  push_cast
  rw [add_mul]
  linarith only [hu,hd]

theorem rational_power {r : ℚ} (hr : 0 ≤ r) (n : ℕ) :
    ((n:ℝ)^(r:ℝ))^r.den = (n:ℝ)^r.num.toNat := by
  have heq : (r:ℝ) * (r.den : ℝ) = (r.num.toNat:ℝ) := by
    rw [Rat.cast_def,div_mul_cancel₀ _ (by exact_mod_cast r.den_nz : (r.den:ℝ) ≠ 0)]
    exact_mod_cast (Int.toNat_of_nonneg (Rat.num_nonneg.mpr hr)).symm
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n),heq,Real.rpow_natCast]

theorem floor_bigO {r : ℚ} (hr : 0 ≤ r) {M : ℝ} (hM : 0 ≤ M) :
    BigO (fun n : ℕ => ⌊M * ((n:ℝ)+2)^(r:ℝ)⌋₊) r := by
  let D := M * (2:ℝ)^(r:ℝ)
  refine ⟨⌈D^r.den⌉₊,fun n hn => ?_⟩
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hr' : (0:ℝ) ≤ r := by exact_mod_cast hr
  have hT : (⌊M * ((n:ℝ)+2)^(r:ℝ)⌋₊:ℝ) ≤ D * (n:ℝ)^(r:ℝ) := by
    apply le_trans (Nat.floor_le (by positivity))
    dsimp only [D]
    rw [mul_assoc,← Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) hr') hM
  have hu := pow_le_pow_left₀ (by positivity) hT r.den
  rw [mul_pow,rational_power hr] at hu
  have hc := hu.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  exact_mod_cast hc

theorem time_bound {r : ℚ} (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) (har : a < (r:ℝ))
    (d k C : ℕ) : ∃ T : ℕ → ℕ, BigO T r ∧ ∀ n t : ℕ, (t:ℝ) ≤ C * ((n:ℝ)+2)^a →
      duration d k n t ≤ T n := by
  obtain ⟨M,hM,hm⟩ := time_power ha har d k C
  exact ⟨_,floor_bigO hr.le hM,fun n t h => Nat.le_floor (hm n t h)⟩

end
end Boost.RAM
