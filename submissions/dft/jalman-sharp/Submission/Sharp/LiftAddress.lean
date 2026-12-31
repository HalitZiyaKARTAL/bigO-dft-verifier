import Submission.Sharp.LiftPublic

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Erasing all cyclic coordinates on a single batch -/
namespace Sharp
open Finset
noncomputable section

variable {I : Type} {k : ℕ}

namespace Lift
open Sharp.Cycle
variable [NeZero k]
variable [LinearOrder I] [Fintype I]

theorem window_size (I : Type) [Fintype I] [DecidableEq I] :
    Fintype.card (Window k I) = k ^ Fintype.card I := by
  classical
  simp [Window,ZMod.card]
end Lift
end
end Sharp

/-! # A power-of-two batch and cycle length sufficing for all corrections -/
namespace Sharp
open Finset
noncomputable section

variable {b c n p : ℕ}

namespace Lift

def exponent (n b p : ℕ) := n+b+p+1
def side (n b p : ℕ) := 2^(64*exponent n b p)
def period (n b p : ℕ) := side n b p * side n b p
def batch (n b p : ℕ) := 2^(65*exponent n b p)

instance period_neZero : NeZero (period n b p) := by
  constructor
  unfold period side
  positivity

theorem side_pos : 0 < side n b p := pow_pos (by decide) _

theorem period_even : 2 ∣ period n b p := by
  have u : 2 ∣ side n b p := dvd_pow_self _ (by unfold exponent; omega)
  exact dvd_mul_of_dvd_left u _

theorem reserve (u : ℕ) (le : u ≤ exponent n b p) :
    u * side n b p ≤ batch n b p := by
  have v : u ≤ 2^(exponent n b p) := le.trans Nat.lt_two_pow_self.le
  refine (Nat.mul_le_mul_right _ v).trans_eq ?_
  rw [side,batch,← pow_add]
  congr 1
  omega

private theorem feeCore {e : ℕ} (pos : 0 < e) (le : n ≤ e) :
    n * (20*7^(65*e)+(2^(65*e))^2) ≤ ((2^64)^3)^e := by
  have c : (2^(65*e))^2 ≤ 7^(65*e) := by
    rw [← pow_mul,mul_comm (65*e),pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  have g : 20*7^(65*e)+(2^(65*e))^2 ≤ 21*7^(65*e) := by omega
  calc
    _ ≤ 2^e * (21*7^(65*e)) := Nat.mul_le_mul (le.trans Nat.lt_two_pow_self.le) g
    _ ≤ 2^e * (21^e * (7^65)^e) := by
      rw [pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow pos.ne' _))
    _ = (2*(21*7^65))^e := by rw [mul_pow,mul_pow]
    _ ≤ _ := Nat.pow_le_pow_left (by decide) _

theorem fee :
    n * (20*7^(65*exponent n b p)+(2^(65*exponent n b p))^2) ≤
      period n b p * side n b p := by
  refine (feeCore (e:=exponent n b p) (by unfold exponent; omega)
    (by unfold exponent; omega)).trans_eq ?_
  rw [period,side,pow_mul 2 64 _,← pow_mul (2^64),Nat.mul_comm 3,pow_mul]
  ring
end Lift
end
end Sharp

/-! # Recovering cube adjacency from addressed transports -/
namespace Sharp
open Finset
noncomputable section

variable {b d k L m n p : ℕ}

namespace Lift
variable {D : Type}
open Cluster

structure Fits (n b q k L m : ℕ) : Prop where
  eq : k=L*L
  pos : 0 < L
  even : 2 ∣ k
  fee : n * (20*7^m+(2^m)^2) ≤ k*L
  extent : b*L ≤ 2^m
  save : q*L ≤ 2^m

theorem fits (n b q : ℕ) :
    Fits n b q (period n b q) (side n b q) (65*exponent n b q) :=
  ⟨rfl,side_pos,period_even,fee,reserve b (by unfold exponent; omega),
    reserve q (by unfold exponent; omega)⟩

theorem flip_sum (n : ℕ) : (∑ j : Fin n, perm (flip j)) = adj n := by
  ext x y
  rw [Matrix.sum_apply]
  rfl
variable {C u : ℕ} {G : Type} [Group G] [DecidableEq G] [Fintype D] [LinearOrder D] [NeZero k]

theorem reads_bank (hn : 1 ≤ n) (A : Action n d C G) (w : Fin p → G)
    (chance : n*u ≤ Fintype.card (Tape k p)) (small : ∀ j, (errors A w k j).card ≤ u)
    (y : D) (P : Equiv.Perm (Bank k D p)) (j : Fin n)
    (placed : ∀ z, project y (P z) = program A w k j (project y z)) :
    (univ.filter (fun z : Bank k D p =>
      observe A w (project y (P z)) ≠ observe A w (project y z) + bit j)).card ≤
        Fintype.card (Bank k D p)/n := by
  apply (Nat.le_div_iff_mul_le hn).mpr
  rw [mul_comm]
  have h := project_bound y ((Nat.mul_le_mul_left n (small j)).trans chance)
  simpa only [errors,mem_filter,mem_univ,true_and,placed] using h
end Lift
end
end Sharp
