import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.CharP.Two

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Binary cube and its adjacency matrix -/
namespace Sharp
open Finset
noncomputable section

abbrev Cube (n : ℕ) := Fin n → ZMod 2

def bit {n : ℕ} (i : Fin n) : Cube n := fun j => if j = i then 1 else 0

def adj (n : ℕ) : Matrix (Cube n) (Cube n) ℚ :=
  Matrix.of fun x y => ∑ i : Fin n, if x = y + bit i then 1 else 0

theorem adj_apply {n : ℕ} (x y : Cube n) :
    adj n x y = ∑ i : Fin n, if x = y + bit i then 1 else 0 := rfl
end
end Sharp

/-! # Weight and two-element field identities -/
namespace Sharp
open Finset
noncomputable section
namespace Binary
variable {n : ℕ}

def mask (x : Cube n) := univ.filter (fun i => x i ≠ 0)

def wt (x : Cube n) := (mask x).card

@[simp] theorem mem_mask {x : Cube n} {i : Fin n} : i ∈ mask x ↔ x i ≠ 0 := by
  simp [mask]

theorem card (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  simp [Cube,ZMod.card]

theorem dichotomy (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  revert x
  decide

theorem cancel (x : Cube n) : x+x = 0 := by
  ext i
  exact CharTwo.add_self_eq_zero _

theorem cancel_left (x y : Cube n) : x+(x+y) = y := by rw [← add_assoc,cancel,zero_add]

theorem cancel_right (x y : Cube n) : x+y+y = x := by rw [add_assoc,cancel,add_zero]

theorem cancel_iff {x y : Cube n} : x+y=0 ↔ x=y := by
  constructor
  · intro h
    have e := cancel_left x y
    rwa [h,add_zero] at e
  · rintro rfl
    exact cancel _

theorem zero_wt (n : ℕ) : wt (0 : Cube n) = 0 := by simp [wt,mask]

theorem eq_zero {x : Cube n} (h : wt x = 0) : x = 0 := by
  funext i
  by_contra neq
  have e : i ∈ mask x := mem_mask.mpr neq
  rw [card_eq_zero.mp h] at e
  exact notMem_empty _ e

theorem bit_mask (i : Fin n) : mask (bit i) = {i} := by
  ext j
  by_cases hj : j=i <;> simp [bit,hj]

theorem bit_wt (i : Fin n) : wt (bit i) = 1 := by simp [wt,bit_mask]

theorem mask_add (x y : Cube n) : mask (x+y) ⊆ mask x ∪ mask y := by
  intro i hi
  simp only [mem_union,mem_mask,Pi.add_apply] at *
  by_contra! h
  exact hi (by simp [h.1,h.2])

theorem triangle (x y : Cube n) : wt (x+y) ≤ wt x + wt y :=
  (card_le_card (mask_add x y)).trans (card_union_le ..)

theorem bit_sum (x : Cube n) : ∑ i ∈ mask x, bit i = x := by
  classical
  funext i
  by_cases h : x i = 0
  · simp [sum_apply,bit,h]
  · simp [sum_apply,bit,dichotomy (x i) h]
end Binary
end
end Sharp
