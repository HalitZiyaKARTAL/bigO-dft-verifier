import Submission.Sharp.ClusterCoarseCircuit
import Submission.Sharp.LiftAddress
import Submission.Sharp.Thin

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Smaller adjacency from a subset of active toggles -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster
open scoped Kronecker

namespace Coarse
open Walsh Lift Sites
variable {m a : ℕ}

namespace Projection

def split (m k : ℕ) : Cube k × Cube m ≃ Bits (Fin m ⊕ Fin k) × Unit where
  toFun z := (Sum.elim z.2 z.1,())
  invFun z := ((fun i => z.1 (.inr i)),(fun i => z.1 (.inl i)))
  left_inv _ := rfl
  right_inv z := by
    refine Prod.ext ?_ rfl
    funext i
    cases i <;> rfl

theorem split_apply (m k : ℕ) (x : Cube k × Cube m) :
    split m k x = (Sum.elim x.2 x.1,()) := rfl

def changes (m k : ℕ) : Toggle (Fin m ⊕ Fin k) (Cube k × Cube m) Unit where
  view := split m k
  step := Sum.elim (fun i => (Equiv.refl _).prodCongr (Lift.flip i))
    (fun i => (Lift.flip i).prodCongr (Equiv.refl _))
  flips i x := by
    refine Prod.ext ?_ rfl
    funext j
    cases i <;> cases j <;>
      simp [split_apply,Lift.flip,bit]

def selected (m k : ℕ) : Fin m ↪ Fin m ⊕ Fin k := ⟨Sum.inl,Sum.inl_injective⟩

theorem weighted (m k : ℕ) :
    (changes m k).weighted (selected m k) (fun _ _ => 1) =
      (1 : Op (Cube k)) ⊗ₖ adj m := by
  ext ⟨a,x⟩ ⟨b,y⟩
  rw [Toggle.weighted,Matrix.sum_apply,Matrix.kroneckerMap_apply,adj_apply,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : a=b <;> simp [Matrix.one_apply,e,selected,changes,perm_apply,
    Lift.flip]
end Projection
end Coarse
end Cluster
end
end Sharp

/-! # All recursive calls have width at most a constant times the eighth power -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {X : Type} {d : ℕ}

namespace Coarse
open Walsh Lift Sites
variable {q a h : ℕ}
open Stars
set_option synthInstance.maxSize 1024
variable {k : ℕ}

def span (q : ℕ) := 2^24*q^8

theorem square_bound (hq : 1≤q) (sk : k ≤ 1024*q^3) : k*k ≤ 2^20*q^8 := by
  calc
    _ ≤ 1024*q^3*(1024*q^3) := Nat.mul_le_mul sk sk
    _ = 2^20*q^6 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq (by decide))

theorem marks (sk : k ≤ 1024*q^3) :
    Fintype.card (Mark (Fin k) q) ≤ 1024*q^8 := by
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ sk).trans (le_of_eq (by ring))

theorem pins (sk : k ≤ 1024*q^3) :
    Fintype.card (Pin (Fin k) q) ≤ 5120*q^8 := by
  simp only [Pin,Column,Fintype.card_prod,Fintype.card_fin]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ sk)).trans (le_of_eq (by ring))

theorem all_small (hk : 1≤k) (hq : 1≤q) (sk : k ≤ 1024*q^3) :
    k*k ≤ span q ∧ Fintype.card (Mark (Fin k) q) ≤ span q ∧
      Fintype.card (Pin (Fin k) q) ≤ span q ∧
      extra k 0 + (Fintype.card (Pin (Fin k) q) + Fintype.card (Mark (Fin k) q)) ≤ span q := by
  have a := square_bound hq sk
  have z := marks sk
  have y := pins sk
  have e : extra k 0 ≤ 5*(k*k) := by
    rw [extra,← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold span
  omega

theorem added (L : Stars.Alphabet k d) (hi : 2^d ≤ 8*k) (hk : 1≤k)
    (hq : 1≤q) (sk : k ≤ 1024*q^3) :
    Fintype.card (L.Label Unit) * Fintype.card (Aux (Fin k) q) ≤ 2^span q := by
  have size := label_cap (X:=Unit) (u:=0) L hi (by simp)
  rw [Fintype.card_prod,Walsh.card,Walsh.card,← pow_add]
  apply (Nat.mul_le_mul_right _ size).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (all_small hk hq sk).2.2.2

theorem label_exists (L : Stars.Alphabet k d) (lo : 4*k ≤ 2^d) (hi : 2^d ≤ 8*k)
    (hk : 1≤k) : 0 < Fintype.card (L.Label Unit) := by
  have h := L.ratio Unit hk lo hi
  rw [Fintype.card_unit,mul_one] at h
  have x : 0 < Fintype.card (Fin k → Symbol k d Unit) := Fintype.card_pos
  omega
end Coarse
end Cluster
end
end Sharp

/-! # Parameters for the exact width recurrence -/
namespace Sharp
open Finset
noncomputable section
set_option exponentiation.threshold 4096
namespace Cluster

namespace Coarse
open Walsh Lift Sites
variable {a h : ℕ}
open Stars
set_option synthInstance.maxSize 1024

def order (l : ℕ) := (2^l)^9

def store (l : ℕ) := 2^(12*l+5)

def fee (l : ℕ) := (l+2)^1152

def child (l : ℕ) := (8*l+32)/9

theorem fit (l : ℕ) : span (2^l) ≤ order (child l) := by
  rw [span,order,← pow_mul,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by unfold child; omega)

theorem drop {l : ℕ} (large : 128≤l) : child l < l := by unfold child; omega

theorem store_child {l : ℕ} (large : 128≤l) :
    store (child l) + order (child l) + span (2^l) ≤ store l := by
  have c := drop large
  have v : store (child l) ≤ 2^(12*l+3) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have w : order (child l) ≤ 2^(12*l+3) := by
    rw [order,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have u := (fit l).trans w
  conv_rhs => rw [store,show 12*l+5=12*l+3+2 by omega,pow_add]
  omega

theorem gain {x y : ℕ} (e : x*24 ≤ y*23) : 2^48 * x^1152 ≤ y^1152 := by
  have a : 2*23^24 ≤ (24:ℕ)^24 := by decide
  have b : 2*x^24 ≤ y^24 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 23^24 by positivity)
    calc
      _ = x^24*(2*23^24) := by ring
      _ ≤ x^24*24^24 := Nat.mul_le_mul_left _ a
      _ = (x*24)^24 := by rw [mul_pow]
      _ ≤ (y*23)^24 := Nat.pow_le_pow_left e 24
      _ = y^24*23^24 := by rw [mul_pow]
  have h := Nat.pow_le_pow_left b 48
  rw [mul_pow,← pow_mul,← pow_mul] at h
  exact h

theorem fee_child {l : ℕ} (large : 128≤l) :
    120000*(2*(4*fee (child l)+3)) ≤ fee l := by
  have e : (child l+2)*24 ≤ (l+2)*23 := by unfold child; omega
  have v : 1≤fee (child l) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  apply le_trans _ (gain e)
  change 120000*(2*(4*fee (child l)+3)) ≤ 2^48 * fee (child l)
  omega

theorem fee_base {l : ℕ} (small : l<128) : order l ≤ fee l := by
  rw [order,fee,← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (show l*9≤1152 by omega)).trans
    (Nat.pow_le_pow_left (by omega) _)
end Coarse
end Cluster
end
end Sharp

/-! # Exact adjacency at a polynomial price in the logarithm of the width -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

namespace Coarse
open Walsh Lift Sites
variable {q a h : ℕ}
open Stars
set_option synthInstance.maxSize 8192

variable {u c : ℕ}
set_option exponentiation.threshold 4096

theorem enough (hq : 1≤q) : (2*2^q+1)*(2*2^q+1) ≤ order q := by
  have h : 2≤2^q := Nat.le_self_pow (by omega) _
  have a : 2*2^q+1 ≤ (2^q)^3 := by
    calc
      _ ≤ 4*2^q := by omega
      _ ≤ (2^q)^2*2^q := Nat.mul_le_mul_right _ (by nlinarith)
      _ = (2^q)^3 := by ring
  refine (Nat.mul_le_mul a a).trans ?_
  rw [← pow_add,order]
  exact Nat.pow_le_pow_right (Nat.two_pow_pos _) (by decide)

theorem small_fee (hq : 1≤q) (hc : 2318≤c) :
    2*(1120*(4*fee q+3)) ≤ (q+1)^c := by
  have h : 1≤fee q := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have up : fee q ≤ (q+1)^2304 := by
    rw [fee,show 2304 = 2*1152 by decide,pow_mul]
    exact Nat.pow_le_pow_left (by nlinarith) _
  calc
    _ ≤ 2^14*fee q := by omega
    _ ≤ (q+1)^14*(q+1)^2304 := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) up
    _ = (q+1)^2318 := (pow_add _ 14 2304).symm
    _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos _) hc

theorem store_cap (q u : ℕ) (hc : 19≤c) :
    store q+order q+extra (2*2^q+1) u ≤ (2^q+u+2)^c := by
  let w := 2^q+u+2
  have base : 2^q ≤ w := by unfold w; omega
  have big : 2 ≤ w := by unfold w; exact Nat.le_add_left _ _
  have pos : 1≤w := by omega
  have s : store q ≤ w^17 := by
    rw [store,pow_add,mul_comm 12,pow_mul,show 17=12+5 by decide,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left base _) (Nat.pow_le_pow_left big _)
  have y : order q ≤ w^17 :=
    (Nat.pow_le_pow_left base 9).trans (Nat.pow_le_pow_right pos (by decide))
  have z : extra (2*2^q+1) u ≤ w^17 := by
    have lo : (2*2^q+1+3+(2*2^q+1+u)) ≤ 8*w := by unfold w; omega
    have hi : 2*2^q+1 ≤ 4*w := by unfold w; omega
    apply (Nat.mul_le_mul lo hi).trans
    calc
      _ = 2^5*w^2 := by ring
      _ ≤ w^5*w^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left big _)
      _ = w^(5+2) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right pos (by decide)
  calc
    _ ≤ 4*w^17 := by omega
    _ ≤ w^2*w^17 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left big 2)
    _ = w^19 := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right pos hc
end Coarse
end Cluster
end
end Sharp
