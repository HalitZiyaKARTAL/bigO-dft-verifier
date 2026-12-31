import Submission.Sharp.HWeak
import Submission.Sharp.RatePad
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

/-! # Pointwise height rules for matrix operations -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y Z I J : Type} {m : ℕ}

variable {t s v k e r h a : ℕ}

def HBound (A : Matrix Y X ℚ) (t : ℕ) := ∀ i j, Weak t (A i j)

namespace HBound
variable {A A' : Matrix Y X ℚ} {B : Matrix Z Y ℚ} {F : Matrix I J ℚ}

theorem grow (h : HBound A t) (le : t ≤ s) : HBound A s := fun i j => (h i j).mono le

theorem zero : HBound (0 : Matrix Y X ℚ) t := fun _ _ => Weak.zero

theorem diagonal [DecidableEq X] {v : X → ℚ} (h : ∀ i, Weak t (v i)) :
    HBound (Matrix.diagonal v) t := by
  intro i j
  rw [Matrix.diagonal_apply]
  split
  · exact h _
  · exact Weak.zero

theorem one [DecidableEq X] : HBound (1 : Matrix X X ℚ) t := diagonal fun _ => Weak.one

theorem smul {c : ℚ} (h : HBound A t) (hc : Weak s c) : HBound (c • A) (s+t) :=
  fun i j => hc.mul (h i j)

theorem add (h : HBound A t) (h' : HBound A' s) : HBound (A+A') (t+s+1) :=
  fun i j => (h i j).add (h' i j)

theorem sub (h : HBound A t) (h' : HBound A' s) : HBound (A-A') (t+s+1) :=
  fun i j => (h i j).sub (h' i j)

theorem kron (h : HBound A t) (h' : HBound F s) : HBound (A ⊗ₖ F) (t+s) :=
  fun i j => (h i.1 j.1).mul (h' i.2 j.2)

theorem tensor [Fintype I] {D : I → Matrix Y X ℚ} (h : ∀ i, HBound (D i) t) :
    HBound (Sharp.tensor D) (Fintype.card I*t) := by
  intro i j
  rw [tensor_apply,←card_univ]
  exact Weak.prod _ fun a _ => h a _ _

theorem put [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    {A : Matrix X X ℚ} (h : HBound A t) (i : I) : HBound (Sites.put i A) t := by
  intro x y
  rw [Sites.put_apply]
  split
  · exact h _ _
  · exact Weak.zero

theorem transpose (h : HBound A t) : HBound A.transpose t := fun i j => h j i

theorem submatrix (h : HBound A t) (r : I → Y) (c : J → X) :
    HBound (A.submatrix r c) t := fun i j => h (r i) (c j)

theorem sum (z : Finset I) {D : I → Matrix Y X ℚ} (h : ∀ i ∈ z, HBound (D i) t) :
    HBound (∑ i ∈ z, D i) (z.card*(t+1)) := by
  intro i j
  rw [Matrix.sum_apply]
  exact Weak.sum _ fun k e => h k e _ _

theorem all [Fintype I] {D : I → Matrix Y X ℚ} (h : ∀ i, HBound (D i) t) :
    HBound (∑ i, D i) (Fintype.card I*(t+1)) := by
  rw [←card_univ]
  exact sum _ fun i _ => h i

theorem mul [Fintype Y] (h : HBound B s) (h' : HBound A t) :
    HBound (B * A) (Fintype.card Y*(s+t+1)) := by
  intro i j
  rw [Matrix.mul_apply,←card_univ]
  exact Weak.sum _ fun k _ => (h i k).mul (h' k j)

theorem walsh (m : ℕ) : HBound (Sharp.walsh m) t := by
  intro i j
  exact (((Weak.one (t:=0)).neg.pow (i ∩ j).card)).mono (by simp)
end HBound
end
end Sharp

/-! # Elementary height bounds for powers and inverses -/
namespace Sharp
open Finset
noncomputable section

variable {X : Type} {n : ℕ}

variable {τ σ : ℕ}

def detHeight (n τ : ℕ) := n^n * (n*τ+1)
def invHeight (n τ : ℕ) := detHeight n τ + detHeight n τ
def powHeight (n r τ : ℕ) := (n+n+1)^r * (τ+1)

namespace HBound
variable [Fintype X] [DecidableEq X] {A : Matrix X X ℚ}

theorem det (h : HBound A τ) : Weak (detHeight (Fintype.card X) τ) A.det := by
  rw [Matrix.det_apply']
  have P (σ : Equiv.Perm X) :
      Weak (Fintype.card X*τ) ((↑(Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ i, A (σ i) i) := by
    have p : Weak 0 ((↑(Equiv.Perm.sign σ : ℤ) : ℚ)) := by
      apply Weak.sign
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]
    simpa only [card_univ,zero_add] using p.mul
      (Weak.prod univ (v:=fun i => A (σ i) i) (fun i _ => h _ _))
  apply (Weak.sum univ (fun σ _ => P σ)).mono
  rw [card_univ,Fintype.card_perm]
  exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow _)

theorem inv (h : HBound A τ) : HBound A⁻¹ (invHeight (Fintype.card X) τ) := by
  rw [Matrix.inv_def,Ring.inverse_eq_inv]
  refine HBound.smul ?_ h.det.inv
  intro i j
  rw [Matrix.adjugate_apply]
  apply HBound.det
  intro x y
  rw [Matrix.updateRow_apply,Pi.single_apply]
  split_ifs
  · exact Weak.one
  · exact Weak.zero
  · exact h _ _

theorem pow (h : HBound A τ) (r : ℕ) : HBound (A^r) (powHeight (Fintype.card X) r τ) := by
  induction r with
  | zero => rw [pow_zero]; exact one
  | succ r ih =>
    rw [pow_succ]
    apply (ih.mul h).grow
    unfold powHeight
    rw [pow_succ]
    have e : 1 ≤ (Fintype.card X+Fintype.card X+1)^r := Nat.one_le_pow _ _ (by omega)
    -- Use a doubled base to absorb the further factor.
    generalize (Fintype.card X+Fintype.card X+1)^r = b at *
    nlinarith [Nat.mul_le_mul_left (Fintype.card X*(τ+1)) e]
end HBound
end
end Sharp
