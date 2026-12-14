/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.DeformLocal
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Boost.Cone.Deform

open Finset

set_option maxHeartbeats 1000000

def sample (n k : ℕ) : ℤ := (-1) ^ (n-k) * n.choose k

theorem sample_pow (n j : ℕ) (hj : j ≤ n) :
    (∑ k : Fin (n+1), sample n k.val * (k.val : ℤ) ^ j) =
      if j = n then (n.factorial : ℤ) else 0 := by
  have h := fwdDiff_iter_eq_sum_shift (1 : ℤ) (fun r : ℤ => r ^ j) n 0
  rw [← Fin.sum_univ_eq_sum_range] at h
  simp only [nsmul_eq_mul, mul_one, zero_add, zsmul_eq_mul, Int.cast_id] at h
  unfold sample
  rw [← h]
  rcases hj.eq_or_lt with he|hl
  · subst j
    rw [fwdDiff_iter_eq_factorial, if_pos rfl]
    simp
  · rw [fwdDiff_iter_pow_eq_zero_of_lt hl, if_neg hl.ne]
    rfl

theorem extract_monomial {n : ℕ} (a : Fin n → ℤ) (g : Fin n → ℕ)
    (hg : ∀ i, g i ≤ 30) :
    (∑ k : Fin (n*30+1), sample (n*30) k.val *
      ∏ i, (a i * (k.val : ℤ) ^ g i)) =
    ((n*30).factorial : ℤ) * ∏ i, if g i = 30 then a i else 0 := by
  have hc : (∑ _ : Fin n, 30 : ℕ) = n*30 := by simp
  have hle : (∑ i, g i) ≤ n*30 := hc ▸ (sum_le_sum fun i _ => hg i)
  have he : (∑ i, g i) = n*30 ↔ ∀ i, g i = 30 := by
    rw [← hc, sum_eq_sum_iff_of_le (fun i _ => hg i)]
    simp
  simp_rw [prod_mul_distrib, prod_pow_eq_pow_sum]
  simp_rw [mul_left_comm (sample _ _) (∏ i, a i)]
  rw [← mul_sum, sample_pow _ _ hle, Fintype.prod_ite_zero]
  by_cases ht : ∀ i, g i = 30
  · rw [if_pos ht, if_pos (he.mpr ht), mul_comm]
  · rw [if_neg ht, if_neg (mt he.mp ht), mul_zero, mul_zero]

theorem extract_product {n : ℕ} (a : Fin n → Fin 4 → ℤ) (g : Fin n → Fin 4 → ℕ)
    (hg : ∀ i d, g i d ≤ 30) :
    (∑ k : Fin (n*30+1), sample (n*30) k.val *
      ∏ i, ∑ d, a i d * (k.val : ℤ) ^ g i d) =
    ((n*30).factorial : ℤ) * ∏ i, ∑ d, if g i d = 30 then a i d else 0 := by
  simp_rw [Fintype.prod_sum, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun choices _ => extract_monomial
    (fun i => a i (choices i)) (fun i => g i (choices i)) (fun i => hg i (choices i))

end Boost.Cone.Deform
