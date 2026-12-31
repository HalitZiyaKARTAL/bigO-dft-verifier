import Submission.Sharp.Growth

set_option autoImplicit false

/-! # Choosing an integral power scale without rounding losses -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {n m : ℕ}

open Filter
variable {p b a e u v c : ℕ}

namespace Dyadic
variable {M : ℕ}

def index (M m : ℕ) := m.log2 / M
def scale (M m : ℕ) := 2^(index M m)
def roof (M m : ℕ) := 2*scale M m

theorem hscale (M m : ℕ) : 1 ≤ scale M m := Nat.one_le_pow _ _ (by decide)
theorem hroof (M m : ℕ) : 1 ≤ roof M m := Nat.mul_pos (by decide) (hscale ..)
theorem index_top (h : 1 ≤ M) : Tendsto (index M) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [logTop.eventually (eventually_ge_atTop (b*M))] with m v
  exact (Nat.le_div_iff_mul_le h).mpr v

theorem scale_top (h : 1 ≤ M) : Tendsto (scale M) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.lt_two_pow_self.le) (index_top h)

theorem low (h : 1 ≤ m) (M : ℕ) : (scale M m)^M ≤ m := by
  unfold scale index
  rw [← pow_mul,mul_comm]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_div_le _ _)).trans
    (Nat.log2_self_le (by omega))

theorem log_lt (h : 1 ≤ M) (m : ℕ) : m.log2 < (index M m+1)*M := by
  rw [mul_comm]
  exact Nat.lt_mul_div_succ _ h

theorem high (h : 1 ≤ M) (m : ℕ) : m ≤ (roof M m)^M := by
  unfold roof scale
  rw [←pow_succ',←pow_mul]
  exact Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (log_lt h _))

theorem squeeze (h : 1 ≤ M) (c : ℕ) :
    ∀ᶠ m in atTop, c * (roof M m)^(M-1) ≤ m := by
  filter_upwards [eventually_ge_atTop 1,(scale_top h).eventually
    (eventually_ge_atTop (c*2^(M-1)))] with m pm v
  apply le_trans _ (low pm M)
  unfold roof
  rw [mul_pow,←mul_assoc]
  apply (Nat.mul_le_mul_right _ v).trans
  rw [←pow_succ',Nat.sub_add_cancel h]

theorem droot (h : 1 ≤ M) (hm : 1 ≤ m)
    (v : n ≤ p * (scale M m)^(M-1)) (e : p^(2*M) ≤ scale M m) :
    n^(2*M) ≤ m^(2*M-1) := by
  apply (Nat.pow_le_pow_left v _).trans
  rw [mul_pow]
  apply (Nat.mul_le_mul_right _ e).trans
  apply le_trans _ (Nat.pow_le_pow_left (low hm M) _)
  rw [←pow_mul,←pow_mul,←pow_succ']
  apply Nat.pow_le_pow_right (hscale ..)
  have a : 1 ≤ 2*M := by omega
  have u : M * ((2*M-1)+1) = M*(2*M) := by rw [Nat.sub_add_cancel a]
  have w : (M-1+1)*(2*M) = M*(2*M) := by rw [Nat.sub_add_cancel h]
  linarith only [u,w,h]
end Dyadic
end
end Sharp
