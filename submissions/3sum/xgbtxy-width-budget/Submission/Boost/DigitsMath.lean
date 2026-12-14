/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Algebra

noncomputable section
namespace Boost

variable {I : Type} {n f : I → ℕ}

theorem Short.logSize (n : I → ℕ) : Short n (fun i => (n i).log2) :=
  ⟨1, fun i => by simp⟩

namespace Digits

def cap (n k : ℕ) := (k+1)*(n.log2 + 2)

theorem cap_short (n : I → ℕ) (k : ℕ) : Short n (fun i => cap (n i) k) :=
  ⟨k+1, fun _ => le_rfl⟩

theorem lt_cap_pow {a n k : ℕ} (h : a ≤ (n+2)^k) : a < 2^cap n k := by
  have hs : n < 2^(n.log2+1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two _
  have hn : n+2 ≤ 2^(n.log2+2) := by
    rw [show n.log2+2 = n.log2+1+1 from rfl, pow_succ]
    omega
  rw [cap, mul_comm, pow_mul]
  exact h.trans_lt ((Nat.pow_le_pow_left hn k).trans_lt
    (Nat.pow_lt_pow_right (Nat.one_lt_pow (by omega) Nat.one_lt_two) (Nat.lt_succ_self _)))

def trunc (a j : ℕ) : ℕ := (a / 2^j) * 2^j

theorem trunc_le (a j : ℕ) : trunc a j ≤ a := Nat.div_mul_le_self _ _

theorem lt_trunc_add (a j : ℕ) : a < trunc a j + 2^j := by
  have hm := Nat.mod_lt a (show 0 < 2^j by positivity)
  have he := Nat.div_add_mod a (2^j)
  rw [trunc, Nat.mul_comm]
  omega

theorem trunc_step (a j : ℕ) :
    trunc a j = if trunc a (j+1) + 2^j ≤ a then trunc a (j+1) + 2^j else trunc a (j+1) := by
  have heq : trunc a j = trunc a (j+1) + (a / 2^j % 2)*2^j := by
    unfold trunc
    rw [pow_succ, ← Nat.div_div_eq_div_mul]
    calc
      _ = (2*(a/2^j/2) + a/2^j%2)*2^j := by rw [Nat.div_add_mod]
      _ = _ := by ring
  have h := trunc_le a j
  have h' := lt_trunc_add a j
  have hm := Nat.mod_lt (a/2^j) (by decide : 0 < 2)
  rcases show a / 2^j % 2 = 0 ∨ a / 2^j % 2 = 1 by omega with hz|hz
  · rw [hz, zero_mul, add_zero] at heq
    rw [heq, if_neg (by omega)]
  · rw [hz, one_mul] at heq
    rw [heq, if_pos (by omega)]

theorem div_step (a b j : ℕ) :
    trunc (a/b) j = if 0 < b ∧ (trunc (a/b) (j+1) + 2^j) * b ≤ a then
      trunc (a/b) (j+1) + 2^j else trunc (a/b) (j+1) := by
  by_cases hb : 0 < b
  · rw [trunc_step]
    simp only [Nat.le_div_iff_mul_le hb, and_iff_right hb]
  · simp [show b = 0 by omega, trunc]

theorem log_step (b : ℕ) (hb : 1 < b) (a j : ℕ) :
    min (j+1) (Nat.log b a) = if b^(j+1) ≤ a then j+1 else min j (Nat.log b a) := by
  by_cases ha : a = 0
  · simp [ha, show b ≠ 0 by omega]
  · simp only [← Nat.le_log_iff_pow_le hb ha]
    split <;> omega

theorem clog_step (b : ℕ) (hb : 1 < b) (a j : ℕ) :
    min (j+1) (Nat.clog b a) = if b^j < a then j+1 else min j (Nat.clog b a) := by
  simp only [← Nat.lt_clog_iff_pow_lt hb]
  split <;> omega

theorem abs_eq (a : ℤ) : (a.natAbs : ℤ) = if a < 0 then 0 - a else a := by
  split <;> omega

def divAbs (a : ℤ) (b : ℕ) : ℤ :=
  if b = 0 then 0 else if a < 0 then 0 - (↑((a.natAbs - 1) / b) + 1) else ↑(a.natAbs / b)

theorem divAbs_eq (a : ℤ) (b : ℕ) : divAbs a b = a / b := by
  by_cases hb : b = 0
  · simp [divAbs, hb]
  cases a with
  | ofNat x => simp [divAbs, hb, Int.natCast_ediv]
  | negSucc x =>
    rw [Int.negSucc_ediv _ (by omega)]
    simp [divAbs, hb, Int.natCast_ediv]
    rfl

theorem ediv_eq (a b : ℤ) : a / b =
    if b < 0 then 0 - divAbs a b.natAbs else divAbs a b.natAbs := by
  rw [divAbs_eq, abs_eq]
  split <;> simp

end Digits

theorem Poly.clog (hf : Poly n f) (b : ℕ) (hb : 1 < b) :
    Short n (fun i => Nat.clog b (f i)) := by
  obtain ⟨k, hk⟩ := hf
  exact (Digits.cap_short n k).mono fun i => Nat.clog_le_of_le_pow <|
    (Digits.lt_cap_pow (hk i)).le.trans (Nat.pow_le_pow_left hb _)

theorem Poly.log (hf : Poly n f) (b : ℕ) (hb : 1 < b) :
    Short n (fun i => Nat.log b (f i)) :=
  (hf.clog b hb).mono fun _ => Nat.log_le_clog _ _

theorem Poly.log2 (hf : Poly n f) : Short n (fun i => (f i).log2) := by
  simp only [Nat.log2_eq_log_two]
  exact hf.log 2 Nat.one_lt_two

end Boost
