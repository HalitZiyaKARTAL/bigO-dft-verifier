import Submission.Sharp.CircuitOps
import Submission.Sharp.RamFormat
import Mathlib.Data.Nat.Log

set_option autoImplicit false

/-! # Numerator and denominator height for rational arithmetic -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {I : Type} {n : ℕ}

set_option synthInstance.maxSize 1024
variable {t s u v e h : ℕ}

def Weak (t : ℕ) (q : ℚ) : Prop := Ram.bounded (2^t) q

def bits (q : ℚ) := Nat.clog 2 (max q.num.natAbs q.den)

namespace Weak
variable {x y : ℚ}

theorem iff : Weak t x ↔ bits x ≤ t := by
  unfold Weak Ram.bounded bits
  rw [←max_le_iff]
  exact ⟨Nat.clog_le_of_le_pow,fun e => (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) e)⟩

theorem mono (hx : Weak t x) (h : t ≤ u) : Weak u x := iff.mpr ((iff.mp hx).trans h)

theorem zero : Weak t 0 := by
  exact (show Weak 0 0 by unfold Weak Ram.bounded;decide).mono (Nat.zero_le _)
theorem one : Weak t 1 := by
  exact (show Weak 0 1 by unfold Weak Ram.bounded;decide).mono (Nat.zero_le _)
theorem neg (h : Weak t x) : Weak t (-x) := by
  simpa [Weak,Ram.bounded] using h

theorem sign (h : x=1 ∨ x= -1) : Weak t x := by
  rcases h with rfl|rfl
  · exact one
  · exact one.neg

theorem mul (hx : Weak t x) (hy : Weak s y) : Weak (t+s) (x*y) := by
  unfold Weak Ram.bounded at *
  rw [Rat.num_mul,Rat.den_mul,pow_add]
  constructor
  · apply (Int.natAbs_ediv_le_natAbs ..).trans
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul hx.1 hy.1
  · exact (Nat.div_le_self ..).trans (Nat.mul_le_mul hx.2 hy.2)

theorem inv (hx : Weak t x) : Weak t (x⁻¹) := by
  unfold Weak Ram.bounded at *
  rw [Rat.num_inv,Rat.den_inv,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_sign]
  split
  · exact ⟨by simp,Nat.one_le_pow _ _ (by decide)⟩
  · exact ⟨by simpa using hx.2,hx.1⟩

theorem div (hx : Weak t x) (hy : Weak s y) : Weak (t+s) (x/y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem add (hx : Weak t x) (hy : Weak s y) : Weak (t+s+1) (x+y) := by
  unfold Weak Ram.bounded at *
  rw [Rat.num_add,Rat.den_add,pow_succ,pow_add,mul_two]
  constructor
  · apply (Int.natAbs_ediv_le_natAbs ..).trans
    apply (Int.natAbs_add_le ..).trans
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul hx.1 hy.2) (by rw [mul_comm];exact Nat.mul_le_mul hx.2 hy.1)
  · exact (Nat.div_le_self ..).trans ((Nat.mul_le_mul hx.2 hy.2).trans (Nat.le_add_right ..))

theorem sub (hx : Weak t x) (hy : Weak s y) : Weak (t+s+1) (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem pow (hx : Weak t x) (n : ℕ) : Weak (n*t) (x^n) := by
  induction n with
  | zero => rw [pow_zero];exact one
  | succ n ih => rw [pow_succ,Nat.succ_mul];exact ih.mul hx

theorem nat (h : n ≤ 2^t) : Weak t (n:ℚ) := by
  simpa only [Weak,Ram.bounded,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast]
    using And.intro h (Nat.one_le_pow t 2 (by decide))

theorem cast (n : ℕ) : Weak n (n:ℚ) := nat Nat.lt_two_pow_self.le

theorem two : Weak 1 2 := by unfold Weak Ram.bounded;decide
theorem two_pow (n : ℕ) : Weak n ((2:ℚ)^n) := by simpa using two.pow n

theorem sum (z : Finset I) {v : I → ℚ} (hv : ∀ i ∈ z, Weak t (v i)) :
    Weak (z.card*(t+1)) (∑ i ∈ z, v i) := by
  classical
  induction z using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i z ne ih =>
    rw [sum_insert ne,card_insert_of_notMem ne]
    exact ((hv i (mem_insert_self ..)).add (ih (fun j h => hv j (mem_insert_of_mem h)))).mono
      (le_of_eq (by ring))

theorem prod (z : Finset I) {v : I → ℚ} (hv : ∀ i ∈ z, Weak t (v i)) :
    Weak (z.card*t) (∏ i ∈ z, v i) := by
  classical
  induction z using Finset.induction_on with
  | empty => rw [prod_empty]; exact one
  | @insert i z ne ih =>
    rw [prod_insert ne,card_insert_of_notMem ne]
    exact ((hv i (mem_insert_self ..)).mul (ih (fun j h => hv j (mem_insert_of_mem h)))).mono
      (le_of_eq (by ring))
end Weak
end
end Sharp
