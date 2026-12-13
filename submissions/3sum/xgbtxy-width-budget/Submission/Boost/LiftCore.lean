/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.PairBasic
import Submission.Boost.Digits
import Submission.ThreeSum.TernaryCarryCode
import Submission.ThreeSum.TernarySignedLayout

noncomputable section
open scoped Classical
namespace Boost.Lift
open Finset ThreeSum TernarySignedDigits TernarySignedReduction TernarySignedModes
open TernarySignedLayout TernaryCarryCode

variable {κ n b d g J : ℕ}

def width (κ b n : ℕ) := (κ * (n.log2 + 2) + 2) / b + 1
def dim (κ b n : ℕ) := width κ b n + 2
def colors (n : ℕ) := 2 * (n.log2 + 1)

theorem capacity (κ n : ℕ) (hb : 0 < b) : 4*n^κ < (2^b)^width κ b n := by
  have hn : n < 2^(n.log2+1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have hm : n ≤ 2^(n.log2+2) := hn.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [← pow_mul]
  refine lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hm κ)) ?_
  rw [← pow_mul, mul_comm (n.log2+2), mul_comm 4,
    show 4 = (2 : ℕ)^2 by decide, ← pow_add]
  exact Nat.pow_lt_pow_right Nat.one_lt_two <|
    (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _) |>.trans_eq (Nat.mul_comm ..)

def side (s i : ℕ) : Prop := digit 2 i (s/2) = s%2

theorem separate {i j : Fin n} (h : i ≠ j) :
    ∃ s : Fin (colors n), side s.val i.val ∧ ¬side s.val j.val := by
  have hn : n < 2^(n.log2+1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self Nat.one_lt_two n
  have ne : ∃ k < n.log2 + 1, digit 2 i.val k ≠ digit 2 j.val k := by
    by_contra! he
    apply h
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [← evaluate_digits_of_lt (i.isLt.trans hn), ← evaluate_digits_of_lt (j.isLt.trans hn)]
    exact sum_congr rfl fun k hk => by simp only [he k (mem_range.mp hk)]
  obtain ⟨k, hk, hne⟩ := ne
  have hbit := digit_lt (by decide : 0 < 2) i.val k
  refine ⟨⟨2*k + digit 2 i.val k, by unfold colors; omega⟩, ?_⟩
  simp only [side, show (2*k + digit 2 i.val k)/2 = k by omega]
  omega

def mode (g : ℕ) (v : Fin d → ℤ) : ℤ := ∑ j, v j * ((4*g+1 : ℕ) : ℤ)^j.val

theorem mode_add (g : ℕ) (v w : Fin d → ℤ) : mode g (v+w) = mode g v + mode g w := by
  simp [mode, add_mul, sum_add_distrib]

theorem mode_succ (g : ℕ) (v : Fin (d+1) → ℤ) :
    mode g v = v 0 + ((4*g+1 : ℕ) : ℤ) * mode g (fun j : Fin d => v j.succ) := by
  rw [mode, Fin.sum_univ_succ, mode, mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

theorem mode_inj {v w : Fin d → ℤ} (hv : ∀ j, (v j).natAbs ≤ 2*g)
    (hw : ∀ j, (w j).natAbs ≤ 2*g) (he : mode g v = mode g w) : v = w := by
  induction d with
  | zero => exact funext fun j => Fin.elim0 j
  | succ d ih =>
    rw [mode_succ, mode_succ] at he
    have hd : ((4*g+1 : ℕ) : ℤ) ∣ v 0 - w 0 := by
      refine ⟨mode g (fun j : Fin d => w j.succ) - mode g (fun j : Fin d => v j.succ), ?_⟩
      rw [mul_sub]
      linarith
    have hz : v 0 = w 0 := by
      apply sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd _)
      rw [Int.natAbs_natCast]
      exact (Int.natAbs_sub_le ..).trans_lt ((Nat.add_le_add (hv _) (hw _)).trans_lt (by omega))
    rw [hz] at he
    have hh := ih (v := fun j => v j.succ) (w := fun j => w j.succ)
      (fun _ => hv _) (fun _ => hw _) (mul_left_cancel₀ (by positivity) (add_left_cancel he))
    funext j
    exact Fin.cases hz (fun i => congrFun hh i) j

theorem mode_bound {v : Fin d → ℤ} (hv : ∀ j, (v j).natAbs ≤ g) :
    (mode g v).natAbs ≤ d * (g * (4*g+1)^d) := by
  unfold mode
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, g * (4*g+1)^d := by
      apply sum_le_sum
      intro j _
      rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      exact Nat.mul_le_mul (hv j) (Nat.pow_le_pow_right (by omega) j.isLt.le)
    _ = _ := by simp

def flatten (f : Coordinate J → ℤ) (i : Fin (J+2)) := feature f i.val

theorem flatten_bounded {f : Coordinate J → ℤ} (hf : ∀ k, |f k| ≤ (g : ℤ))
    (j : Fin (J+2)) : (flatten f j).natAbs ≤ g := by
  have h := feature_abs hf j.val
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

theorem flatten_sum {f h v : Coordinate J → ℤ} :
    flatten f + flatten h = flatten v ↔ ∀ k, f k + h k = v k := by
  constructor
  · intro he k
    cases k with
    | inl j =>
      simpa [flatten, feature, j.isLt] using congrFun he ⟨j.val, by omega⟩
    | inr tag =>
      cases tag
      · simpa [flatten, feature] using congrFun he ⟨J, by omega⟩
      · simpa [flatten, feature] using congrFun he ⟨J+1, by omega⟩
  · intro hsum
    funext j
    simp only [Pi.add_apply, flatten, feature]
    split_ifs <;> exact hsum _

def left (b : ℕ) (u : Input κ) (i : Fin u.n) : Fin (dim κ b u.n) → ℤ :=
  flatten (leftRaw (u.n^κ) (2^b) (width κ b u.n) (u.x i))

def right (b : ℕ) (u : Input κ) (i : Fin u.n) : Fin (dim κ b u.n) → ℤ :=
  flatten (rightRaw (u.n^κ) (2^b) (width κ b u.n) (-u.x i))

def target (b : ℕ) (u : Input κ) (q : ℕ) (i : Fin u.n) : Fin (dim κ b u.n) → ℤ :=
  flatten (requesterRaw (u.n^κ) (2^b) (width κ b u.n) (u.x i) (carryFromCode (width κ b u.n) q))

theorem base_gt (hb : 0 < b) : 1 < (2:ℕ)^b := Nat.one_lt_pow hb.ne' Nat.one_lt_two

theorem left_bound (hb : 0 < b) (u : Input κ) (i : Fin u.n) (j : Fin (dim κ b u.n)) :
    (left b u i j).natAbs ≤ 2^b := flatten_bounded (leftRaw_abs (base_gt hb) _) j

theorem right_bound (hb : 0 < b) (u : Input κ) (i : Fin u.n) (j : Fin (dim κ b u.n)) :
    (right b u i j).natAbs ≤ 2^b := flatten_bounded (rightRaw_abs (base_gt hb) _) j

theorem target_bound (hb : 0 < b) (u : Input κ) (q : ℕ) (i : Fin u.n) (j : Fin (dim κ b u.n)) :
    (target b u q i j).natAbs ≤ 2^b := flatten_bounded (requesterRaw_abs (base_gt hb) _ _) j

def trial (b : ℕ) (u : Input κ) (s t w q : ℕ) : Trial u.n (dim κ b u.n) where
  L := left b u
  R := right b u
  U := target b u q
  Ls := univ.filter (fun i => side s i.val ∧ side t i.val)
  Rs := univ.filter (fun i => ¬side s i.val ∧ side w i.val)
  Us := univ.filter (fun i => ¬side t i.val ∧ ¬side w i.val ∧ digit 2 q 0 = 0)
  l i := mode (2^b) (left b u i)
  r i := mode (2^b) (right b u i)
  u i := mode (2^b) (target b u q i)

end Boost.Lift
