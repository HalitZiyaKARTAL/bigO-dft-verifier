/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.DeformWord
import Submission.Boost.DeformRates
import Mathlib.Tactic.Linarith

noncomputable section
open scoped Classical
namespace Boost.Cone.Deform

open Finset

set_option maxHeartbeats 1000000

variable {m : ℕ}

def cost (x : Word m) : ℕ := ∑ i, charge (x i)

def cutoff (m : ℕ) : ℕ := length m * quota

theorem cost_mono (x y : Word m) (h : rel x y) : cost x ≤ cost y :=
  sum_le_sum fun i _ => Nat.mul_le_mul_left 100 (below_mono _ _ (h i))

theorem budget_bound (hm : 1 ≤ m) : 2^47 * (m+1) ≤ 2^(120*m) := by
  calc
    _ ≤ 2^47 * 2^m := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
    _ = 2^(47+m) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

theorem max_cost (hm : 1 ≤ m) (x : Word m) : cost x ≤ 2^(120*m) := by
  calc
    _ ≤ ∑ _ : Fin (length m), 541300 := sum_le_sum fun _ _ => charge_bound _
    _ = length m * 541300 := by simp
    _ ≤ 2^47 * (m+1) := by unfold length; omega
    _ ≤ _ := budget_bound hm

theorem terms_le (hm : 1 ≤ m) : terms m ≤ 2^(120*m) := by
  apply le_trans _ (budget_bound hm)
  unfold terms length
  omega

theorem bank_word (x : Word m) :
    Real.exp ((bankRate : ℝ) * ((cutoff m : ℝ) - cost x)) =
      ∏ i, Real.exp ((bankRate : ℝ) * ((quota : ℝ) - charge (x i))) := by
  rw [← Real.exp_sum, ← mul_sum, sum_sub_distrib]
  simp [cost, cutoff]

theorem near_word (x z : Word m) :
    (if rel x z then Real.exp ((nearRate : ℝ) * ((cost x : ℝ) - cutoff m)) else 0) =
      ∏ i, if below (x i) (z i) then
        Real.exp ((nearRate : ℝ) * ((charge (x i) : ℝ) - quota)) else 0 := by
  rw [Fintype.prod_ite_zero, ← Real.exp_sum, ← mul_sum, sum_sub_distrib]
  simp [cost, cutoff, rel]

theorem exp_bits {a : ℝ} {n : ℕ} (h : a ≤ (n : ℝ) * logLB) : Real.exp a ≤ 2^n := by
  calc
    _ ≤ Real.exp ((n : ℝ) * Real.log 2) := Real.exp_le_exp.mpr
      (h.trans (mul_le_mul_of_nonneg_left logLB_le (Nat.cast_nonneg n)))
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)]

theorem bank_sum (m : ℕ) :
    (∑ x : Word m, Real.exp ((bankRate : ℝ) * ((cutoff m : ℝ) - cost x))) ≤
      2^(2106639*(120*m)) := by
  simp_rw [bank_word]
  rw [← Fintype.prod_sum (fun (_ : Fin (length m)) (x : Letter) =>
    Real.exp ((bankRate : ℝ) * ((quota : ℝ) - charge x)))]
  calc
    _ ≤ ∏ _ : Fin (length m), Real.exp bankCap :=
      prod_le_prod (fun _ _ => sum_nonneg fun _ _ => (Real.exp_pos _).le)
        (fun _ _ => bank_digit)
    _ = Real.exp ((length m : ℝ) * bankCap) := by rw [Real.exp_nat_mul]; simp
    _ ≤ _ := by
      apply exp_bits
      have hc : (120000000 : ℝ) * bankCap ≤ 2106639 * 120 * logLB := by
        exact_mod_cast bank_cap_check
      unfold length
      push_cast
      linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) m)]

theorem cap_typed (z : Word m) (hz : z ∈ typed m counts) :
    (∑ i, (nearCap (z i) : ℝ)) ≤ ((189754 * (120*m) : ℕ) : ℝ) * logLB := by
  have hfreq := (mem_filter.mp hz).2
  have hsum : (∑ i, (nearCap (z i) : ℝ)) =
      (∑ j, (counts j : ℝ) * nearCap j) * m := by
    rw [← sum_fiberwise' univ z (fun j => (nearCap j : ℝ)), sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_const, hfreq j, nsmul_eq_mul, Nat.cast_mul]
    ring
  have hc : (∑ j, (counts j : ℝ) * nearCap j) ≤ 189754 * 120 * logLB := by
    have h := near_cap_check
    rw [sum14_eq] at h
    exact_mod_cast h
  rw [hsum]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) m)]

theorem near_sum (z : Word m) (hz : z ∈ typed m counts) :
    (∑ x : Word m, if rel x z then
      Real.exp ((nearRate : ℝ) * ((cost x : ℝ) - cutoff m)) else 0) ≤
      2^(189754*(120*m)) := by
  simp_rw [near_word]
  rw [← Fintype.prod_sum (fun (i : Fin (length m)) (x : Letter) =>
    if below x (z i) then Real.exp ((nearRate : ℝ) * ((charge x : ℝ) - quota)) else 0)]
  calc
    _ ≤ ∏ i, Real.exp (nearCap (z i)) := by
      refine prod_le_prod (fun i _ => sum_nonneg fun x _ => ?_) (fun i _ => near_digit (z i))
      split
      · exact (Real.exp_pos _).le
      · exact le_rfl
    _ ≤ _ := by rw [← Real.exp_sum]; exact exp_bits (cap_typed z hz)

end Boost.Cone.Deform
