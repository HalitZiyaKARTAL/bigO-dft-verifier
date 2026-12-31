import Submission.Sharp.Sizes

set_option autoImplicit false

/-! # Elementary size estimates for auxiliary registers -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
namespace tower
variable {h k m n a b : ℕ}

theorem mono (h : ℕ) (e : m ≤ n) : tower h m ≤ tower h n := by
  induction h with
  | zero => exact e
  | succ h ih => exact Nat.pow_le_pow_right (by decide) ih

theorem strict (h : ℕ) (e : m < n) : tower h m < tower h n := by
  induction h with
  | zero => exact e
  | succ h ih => exact Nat.pow_lt_pow_right (by decide) ih

theorem depth (n : ℕ) (e : h ≤ k) : tower h n ≤ tower k n := by
  induction e with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans Nat.lt_two_pow_self.le

theorem both (e : h ≤ k) (u : m ≤ n) : tower h m ≤ tower k n :=
  (depth _ e).trans (mono _ u)

theorem comp (h k n : ℕ) : tower h (tower k n) = tower (k+h) n := by
  induction h with
  | zero => rfl
  | succ h ih => rw [tower_succ,ih,← tower_succ,Nat.add_assoc]

theorem input (h n : ℕ) : n ≤ tower h n := depth n (Nat.zero_le h)

theorem const (h n : ℕ) : h ≤ tower h n := by
  induction h with
  | zero => exact Nat.zero_le _
  | succ h ih => exact lt_of_le_of_lt ih Nat.lt_two_pow_self

theorem twice (n : ℕ) : n+n ≤ 2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : n = 0
    · subst n; decide
    rw [pow_succ]; omega

theorem add (ha : a ≤ tower h n) (hb : b ≤ tower h n) :
    a+b ≤ tower (h+1) n := (Nat.add_le_add ha hb).trans (twice _)

theorem mul (ha : a ≤ tower h n) (hb : b ≤ tower h n) :
    a*b ≤ tower (h+2) n := by
  apply (Nat.mul_le_mul (@Nat.lt_two_pow_self a).le (@Nat.lt_two_pow_self b).le).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (add ha hb)

theorem pow (ha : a ≤ tower h n) (hb : b ≤ tower h n) :
    a^b ≤ tower (h+3) n := by
  apply (Nat.pow_le_pow_left (@Nat.lt_two_pow_self a).le b).trans
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (mul ha hb)

theorem add' (ha : a ≤ tower h n) (hb : b ≤ tower k n) :
    a+b ≤ tower (max h k+1) n :=
  add (ha.trans (depth _ (le_max_left ..))) (hb.trans (depth _ (le_max_right ..)))

theorem mul' (ha : a ≤ tower h n) (hb : b ≤ tower k n) :
    a*b ≤ tower (max h k+2) n :=
  mul (ha.trans (depth _ (le_max_left ..))) (hb.trans (depth _ (le_max_right ..)))

theorem pow' (ha : a ≤ tower h n) (hb : b ≤ tower k n) :
    a^b ≤ tower (max h k+3) n :=
  pow (ha.trans (depth _ (le_max_left ..))) (hb.trans (depth _ (le_max_right ..)))

theorem apply (ha : a ≤ tower h n) (k : ℕ) : tower k a ≤ tower (h+k) n := by
  rw [← comp]; exact mono _ ha
end tower
end
end Sharp
