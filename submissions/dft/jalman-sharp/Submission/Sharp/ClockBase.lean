import Submission.Sharp.BoundarySelector
import Submission.Sharp.ScheduleClock
import Submission.Sharp.ScheduleShort
import Submission.Sharp.ClusterResult

set_option autoImplicit false

/-! # Choice of short-clock length using only integers -/
namespace Sharp.Clock
open Finset
noncomputable section
set_option maxHeartbeats 800000
variable {h m : ℕ}
variable {a b p C t : ℕ}

theorem square_two (p : ℕ) (hp : 4 ≤ p) : p*p ≤ 2^p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p hp ih =>
    rw [pow_succ]
    nlinarith

theorem choose_power (a C : ℕ) : ∃ p : ℕ, 2*a*C*(2*C+(2*p+2)) ≤ 2^p := by
  let p := 4 + 2*a*C*(2*C+4)
  have hp : 4 ≤ p := by dsimp only [p]; omega
  have lb : 2*a*C*(2*C+4) ≤ p := by dsimp only [p]; omega
  refine ⟨p,?_⟩
  calc
    2*a*C*(2*C+(2*p+2)) ≤ 2*a*C*((2*C+4)*p) :=
      Nat.mul_le_mul_left _ (by nlinarith)
    _ = 2*a*C*(2*C+4)*p := (mul_assoc ..).symm
    _ ≤ p*p := Nat.mul_le_mul_right _ lb
    _ ≤ 2^p := square_two p hp

theorem choose_clock (large : 2^p ≤ m.sqrt) :
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ m ∧ h*2^p ≤ m.sqrt ∧
      m ≤ h*h*2^(2*p+2) ∧ m ≤ h*m.sqrt*(4*2^p) := by
  have z : 0 < 2^p := by positivity
  let h := m.sqrt / 2^p
  have ph : 1 ≤ h := Nat.div_pos large z
  have zh : 1 ≤ m.sqrt := z.trans_le large
  have u : m.sqrt + 1 ≤ (2^p) * (h+1) := Nat.lt_mul_div_succ _ z
  have v : m.sqrt + 1 ≤ (2^p) * (2*h) :=
    u.trans (Nat.mul_le_mul_left _ (by omega))
  refine ⟨h,ph,(Nat.div_le_self _ _).trans (Nat.sqrt_le_self _),Nat.div_mul_le_self _ _,?_,?_⟩
  · apply (Nat.lt_succ_sqrt m).le.trans ((Nat.mul_le_mul v v).trans ?_)
    rw [pow_add,two_mul p,pow_add]
    exact le_of_eq (by ring)
  · apply (Nat.lt_succ_sqrt m).le.trans
      ((Nat.mul_le_mul v (show m.sqrt+1 ≤ 2*m.sqrt by omega)).trans ?_)
    exact le_of_eq (by ring)

theorem choice_width (ha : 1 ≤ a) (hc : 1 ≤ C)
    (small : 2*a*C*(2*C+(2*p+2)) ≤ 2^p) (le : h*2^p ≤ m.sqrt) :
    C*((2*C+(2*p+2))*h)^2 ≤ m := by
  let d := (2*C+(2*p+2))*h
  have s : C*(2*C+(2*p+2)) ≤ 2^p := by
    refine le_trans ?_ small
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
  have u : C*d ≤ m.sqrt := by
    dsimp only [d]
    rw [← mul_assoc]
    exact (Nat.mul_le_mul_right _ s).trans ((mul_comm ..).le.trans le)
  have v : d ≤ m.sqrt := (Nat.le_mul_of_pos_left _ hc).trans u
  rw [pow_two,← mul_assoc]
  exact (Nat.mul_le_mul u v).trans (Nat.sqrt_le m)

theorem choice_price (small : 2*a*C*(2*C+(2*p+2)) ≤ 2^p)
    (le : h*2^p ≤ m.sqrt) (vol : m ≤ h*m.sqrt*(4*2^p)) (t b : ℕ) :
    a*(2*((b+2)*m+h*(C*((2*C+(2*p+2))*h)*t))) ≤
      h*m.sqrt*(a*((b+2)*8*2^p)+t) := by
  have f := Nat.mul_le_mul_left (2*a*(b+2)) vol
  have u : (2*a*C*(2*C+(2*p+2)))*h ≤ m.sqrt :=
    (Nat.mul_le_mul_right _ small).trans ((mul_comm ..).le.trans le)
  have g := Nat.mul_le_mul_left (h*t) u
  linarith only [f,g]
end
end Sharp.Clock
