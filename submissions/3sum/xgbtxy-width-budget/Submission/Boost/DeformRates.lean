/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.DeformExp

namespace Boost.Cone.Deform

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

def charge (x : Letter) := 100 * weight x
def quota : ℕ := 92638
def bankRate : ℚ := 1/100000
def nearRate : ℚ := 1520/100000000

def bankArg (x : Letter) : ℚ := bankRate * (quota - (charge x : ℚ))
def nearArg (x : Letter) : ℚ := nearRate * ((charge x : ℚ) - quota)

def bankCap : ℚ := 14602102/10000000
def nearCap (z : Letter) : ℚ :=
  (![-14080975,12996378,12939644,12996378,39827040,40149477,41402801,40149477,39827040,67907514,68591068,68472695,68591068,67907514] : Letter → ℚ) z / 10000000

def logLB : ℚ := 6931471803/10000000000

theorem logLB_le : (logLB : ℝ) ≤ Real.log 2 := by
  exact le_trans (by norm_num [logLB] : (logLB : ℝ) ≤ 0.6931471803) Real.log_two_gt_d9.le

theorem bank_check : digitTest (fun _ => True) bankArg bankCap := by decide +kernel

theorem near_check : ∀ z, digitTest (fun x => below x z) nearArg (nearCap z) := by
  decide +kernel

theorem bank_cap_check : (120000000 : ℚ) * bankCap ≤ 2106639 * 120 * logLB := by
  decide +kernel

theorem near_cap_check : sum14 (fun z => (counts z : ℚ) * nearCap z) ≤
    189754 * 120 * logLB := by decide +kernel

theorem charge_bound : ∀ x, charge x ≤ 541300 := by decide +kernel

theorem bank_digit : (∑ x, Real.exp ((bankRate : ℝ) * ((quota : ℝ) - charge x))) ≤
    Real.exp bankCap := by
  simpa [bankArg] using digit_bound _ _ _ bank_check

theorem near_digit (z : Letter) :
    (∑ x, if below x z then Real.exp ((nearRate : ℝ) * ((charge x : ℝ) - quota)) else 0) ≤
    Real.exp (nearCap z) := by
  simpa [nearArg] using digit_bound _ _ _ (near_check z)

end Boost.Cone.Deform
