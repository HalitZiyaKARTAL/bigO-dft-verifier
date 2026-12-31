import Submission.Sharp.SchedulePack

set_option autoImplicit false

set_option maxHeartbeats 1100000
set_option maxRecDepth 6500

/-! # Allowances for six recursive passes
The next layer has at most 1/1024 of the bits at this level.
Its total number of bits, including hosts, is at most 9/16 as large. -/
namespace Sharp.Schedule
open Finset

open scoped Matrix Kronecker
noncomputable section

variable {d n m h j : ℕ}

def span (d n : ℕ) : ℝ := ((d:ℝ)+8)*√(n:ℝ)
def stock (j : ℕ) := 1024^(j+1)
def fee (d : ℕ) := 4*rent d

theorem span_nn (d n : ℕ) : 0 ≤ span d n := by unfold span; positivity

theorem span_large (d : ℕ) (p : 1 ≤ n) : 1 ≤ span d n := by
  have u : (1:ℝ) ≤ √(n:ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ n from by exact_mod_cast p)
  unfold span
  exact one_le_mul_of_one_le_of_one_le (by linarith [(Nat.cast_nonneg (α:=ℝ) d)]) u

theorem span_mono (d : ℕ) (u : n ≤ m) : span d n ≤ span d m := by
  unfold span
  gcongr

theorem span_next (d n : ℕ) : 8*span (d+1) n ≤ 9*span d n := by
  unfold span
  rw [Nat.cast_add,Nat.cast_one,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  linarith

theorem span_window (d : ℕ) (u : n ≤ m) : 512 * window d n ≤ 8192 * span d m := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (span_mono d u) (by norm_num))
  unfold span window
  rw [← mul_assoc,← mul_assoc (8192:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  linarith

theorem span_ratio (d : ℕ) {a b : ℕ} (u : a^2*n ≤ b^2*m) :
    (a:ℝ) * span d n ≤ b * span d m := by
  have v := Real.sqrt_le_sqrt (show (a:ℝ)^2*n ≤ (b:ℝ)^2*m from by exact_mod_cast u)
  rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity),Real.sqrt_sq (by positivity)] at v
  unfold span
  rw [mul_left_comm,mul_left_comm (b:ℝ)]
  exact mul_le_mul_of_nonneg_left v (by positivity)

theorem span_host (d h : ℕ) : 16*span d (h+1) ≤ span d (512*(h+1)+1) := by
  simpa using span_ratio (n:=h+1) (m:=512*(h+1)+1) (a:=16) (b:=1) d (by omega)

theorem span_layer (d n : ℕ) : 32*span d n ≤ span d (1024*n) := by
  simpa using span_ratio (n:=n) (m:=1024*n) (a:=32) (b:=1) d (by omega)

theorem span_total (d n h : ℕ) :
    4*span d (n*(512*(h+1)+1)) ≤ 3*span d (1024*n*(h+1)) := by
  simpa using span_ratio (n:=n*(512*(h+1)+1)) (m:=1024*n*(h+1)) (a:=4) (b:=3) d
    (by nlinarith)

theorem fee_nn (d : ℕ) : 0 ≤ fee d := by
  unfold fee
  exact mul_nonneg (by norm_num) (rent_pos d).le

theorem fee_room (d : ℕ) : 512*fee (d+1) + 2*rent d ≤ fee d := by
  rw [fee,fee,rent_step]
  linarith

theorem stock_pos (j : ℕ) : 0 < stock j := by unfold stock; positivity

theorem stock_room (j : ℕ) : 512*stock j + 2 ≤ stock (j+1) := by
  have p := stock_pos j
  rw [stock,stock,pow_succ 1024 (j+1)]
  unfold stock at p
  omega
end
end Sharp.Schedule

/-! # Closing the bounds for a layer -/
namespace Sharp.Schedule
open Finset

open scoped Matrix Kronecker
noncomputable section

variable {d n h j t : ℕ}

def innerCost (d h : ℕ) := 10000 * span d (h+1)
def innerExtra (d h : ℕ) := 100000000 * span d (h+1)
def passMeter (d n : ℕ) := 20000 * span d n
def passCost (d n h : ℕ) := 40000 * span d (n*(h+1))
def passExtra (d n h : ℕ) := 1000000000 * span d (n*(h+1))

theorem inner_large (d h : ℕ) : 1 ≤ innerCost d h := by
  unfold innerCost
  linarith [span_large d (Nat.le_add_left 1 h)]

theorem inner_nn (d h : ℕ) : 0 ≤ innerExtra d h :=
  mul_nonneg (by norm_num) (span_nn _ _)

theorem meter_nn (d n : ℕ) : 0 ≤ passMeter d n :=
  mul_nonneg (by norm_num) (span_nn _ _)

theorem inner_abs (d h : ℕ) : 512 + 512 * window d h ≤ innerCost d h := by
  unfold innerCost
  linarith only [span_large d (Nat.le_add_left 1 h),span_window d (Nat.le_succ h)]

theorem inner_room (d h : ℕ) :
    innerExtra (d+1) h + 512*(1+innerCost (d+1) h) ≤ innerExtra d (512*(h+1)) := by
  unfold innerExtra innerCost
  linarith only [span_next d (h+1),span_host d h,span_large d (Nat.le_add_left 1 h)]

theorem pass_abs (d n h : ℕ) {p : ℝ} (v : p ≤ passMeter d n) :
    p + 512*window d (n*h) ≤ passCost d n h := by
  have g : n ≤ n*(h+1) := by rw [mul_add,mul_one]; omega
  have u : n*h ≤ n*(h+1) := by rw [mul_add]; omega
  unfold passMeter at v
  unfold passCost
  linarith only [v,span_mono d g,span_window d u,span_nn d (n*(h+1))]

theorem base_meter (d : ℕ) : 1+512*window d 1 ≤ passMeter d 1 := by
  unfold passMeter
  linarith only [span_window d (le_refl 1),span_large d (le_refl 1)]

theorem base_room (d h : ℕ) :
    innerExtra (d+1) h + (1+innerCost (d+1) h) ≤ passExtra d 1 h := by
  unfold innerExtra innerCost passExtra
  rw [one_mul]
  linarith only [span_next d (h+1),span_large d (Nat.le_add_left 1 h)]

theorem next_meter (d n : ℕ) :
    3*passMeter (d+1) n + 3*passMeter (d+1) n + 512*window d (1024*n) ≤ passMeter d (1024*n) := by
  unfold passMeter
  linarith only [span_layer d n,span_next d n,span_window d (le_refl (1024*n)),span_nn d (1024*n)]

theorem next_room (d n h : ℕ) :
    passExtra (d+1) n (512*(h+1)) +
      (3*passCost (d+1) n (512*(h+1)) + 3*passCost (d+1) n (512*(h+1))) ≤
      passExtra d (1024*n) h := by
  unfold passExtra passCost
  linarith only [span_total d n h,span_next d (n*(512*(h+1)+1)),span_nn d (1024*n*(h+1))]

theorem next_fee (d : ℕ) :
    3*fee (d+1)+3*fee (d+1)+2*rent d ≤ fee d := by
  linarith only [fee_room d,fee_nn (d+1)]

theorem next_stock (j t : ℕ) :
    3*stock (j+1+2*t+1)+3*stock (j+1+2*t+1)+2 ≤ stock (j+2*(t+1)+1) := by
  have e : j+2*(t+1)+1 = j+1+2*t+1+1 := by omega
  rw [e]
  exact (show _ ≤ 512*stock (j+1+2*t+1)+2 from by omega).trans (stock_room _)
end
end Sharp.Schedule
