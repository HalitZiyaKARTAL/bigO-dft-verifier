/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CoverBuild
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open Filter
namespace Boost.Cone

set_option maxHeartbeats 1000000

private theorem scaled_power (c k : ℕ) : ∀ᶠ m : ℕ in atTop, (c*m+1)^k ≤ 2^m := by
  have hc : (0 : ℝ) < 1 / ((c : ℝ)+1)^k := by positivity
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1 : ℝ) < 2))
    |>.eventually_lt_const hc
  filter_upwards [h, eventually_gt_atTop (0 : ℕ)] with m hm hm'
  have h' := (div_lt_div_iff₀ (by positivity : (0 : ℝ) < 2^m)
    (by positivity : (0 : ℝ) < ((c : ℝ)+1)^k)).mp hm
  rw [one_mul, ← mul_pow] at h'
  have hb : (m * (c+1))^k ≤ (2:ℕ)^m := by exact_mod_cast h'.le
  exact le_trans (Nat.pow_le_pow_left (by rw [mul_add, mul_one, mul_comm m c]; omega) _) hb

private theorem edge_scale {m : ℕ} (hm : 0 < m) (h : (length m+1)^62 ≤ 2^m) :
    2^(2750254*(120*m)+2) ≤ Fintype.card (Edge m) := by
  apply Nat.le_of_mul_le_mul_left (c := (length m+1)^62) _ (by positivity)
  apply le_trans _ (edge_lower hm)
  apply le_trans (Nat.mul_le_mul_right _ h)
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cover_exists : ∀ᶠ m in Filter.atTop, Nonempty (Boost.Cover (120*m) (Boost.Cone.domain m)) := by
  filter_upwards [eventually_gt_atTop (0 : ℕ), scaled_power 120000000 62,
    scaled_power 2000000000 1] with m hm he hs
  obtain ⟨p,hprime,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul
    (2^(1375127*(120*m))) (by positivity)
  let _ : Fact p.Prime := ⟨hprime⟩
  have hu' : p ≤ 2^(1375127*(120*m)+1) := by rw [pow_succ']; exact hu
  have hp : 110 < p := lt_trans (show 110 < 2^(1375127*(120*m)) from
    lt_of_lt_of_le (by decide : 110 < 2^7) (Nat.pow_le_pow_right (by decide) (by omega))) hl
  have he' := edge_scale hm he
  have hsq := Nat.pow_le_pow_left hu' 2
  rw [← pow_mul] at hsq
  apply cover_build hp
  · exact (Nat.pow_le_pow_right (by decide) (by omega)).trans hl.le
  · exact hu'.trans (Nat.pow_le_pow_right (by decide) (by omega))
  · exact hsq.trans ((Nat.pow_le_pow_right (by decide) (by omega)).trans he')
  · apply le_trans _ he'
    have hconst : 62^2 ≤ 2^12 := by decide
    apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ hconst) hu')
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · apply le_trans _ (Nat.mul_le_mul_right _ hl.le)
    apply le_trans (Nat.mul_le_mul (by decide : 6 ≤ 2^3) (output_bound m))
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have hlog : (p^2).log2 ≤ (1375127*(120*m)+1)*2 := by
      rw [Nat.log2_eq_log_two]
      exact (Nat.log_mono_right hsq).trans_eq (Nat.log_pow (by decide) _)
    rw [pow_one] at hs
    exact le_trans (by omega : 6 * ((p^2).log2 + 1) ≤ 2000000000*m+1)
      (hs.trans (Nat.pow_le_pow_right (by decide) (by omega)))

end Boost.Cone

#print axioms Boost.Cone.cover_exists
