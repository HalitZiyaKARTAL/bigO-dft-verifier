import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Diagonal

set_option autoImplicit false

set_option maxHeartbeats 800000

/-! # Binomial sums when a monotone clock is cut
All the clock matrices use normalized Boolean rises. This avoids formal
power series and represents the exponential itself entry by entry. -/

namespace Sharp.Clock
open Finset
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] {h m : ℕ}

def cutSum (U : Finset X) (b : ℕ) : ℚ :=
  ∑ T ∈ U.powerset, if T.card ≤ b then (-1:ℚ)^T.card else 0
omit [DecidableEq X] [Fintype X] in
theorem cutSum_eq (U : Finset X) (b : ℕ) :
    cutSum U b = ∑ j ∈ range (b+1), (-1:ℚ)^j * U.card.choose j := by
  have h := sum_powerset_apply_card (x:=U) (fun j => if j ≤ b then (-1:ℚ)^j else 0)
  unfold cutSum
  rw [h]
  have eq (j : ℕ) : U.card.choose j • (if j ≤ b then (-1:ℚ)^j else 0) =
      if j ≤ b then (-1:ℚ)^j * U.card.choose j else 0 := by
    by_cases p : j ≤ b <;> simp [p,nsmul_eq_mul,mul_comm]
  simp_rw [eq]
  rw [← sum_filter]
  apply sum_subset
  · exact fun j hj => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hj).2)
  intro j hj no
  have above : U.card < j := by
    simp only [mem_filter,mem_range] at hj no
    omega
  simp [Nat.choose_eq_zero_of_lt above]
omit [DecidableEq X] [Fintype X] in
theorem cutSum_zero (U : Finset X) (b : ℕ) (h : U.card = 0) : cutSum U b = 1 := by
  rw [card_eq_zero.mp h]
  simp [cutSum]
omit [DecidableEq X] [Fintype X] in
theorem cutSum_succ (U : Finset X) (b n : ℕ) (h : U.card = n+1) :
    cutSum U b = (-1:ℚ)^b * n.choose b := by
  rw [cutSum_eq,h]
  exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n:=n) (m:=b))
omit [DecidableEq X] [Fintype X] in
theorem cutSum_full (U : Finset X) (b : ℕ) (h : U.card ≤ b) :
    cutSum U b = if U.card = 0 then 1 else 0 := by
  cases e : U.card with
  | zero => exact cutSum_zero U b e
  | succ n =>
    rw [cutSum_succ U b n e]
    simp [Nat.choose_eq_zero_of_lt (by omega : n < b)]
omit [DecidableEq X] [Fintype X] in
theorem cutSum_cross (U : Finset X) (a b : ℕ) (h : U.card = a+b+1) :
    cutSum U b = ((a.factorial:ℚ)⁻¹ * ((a+b).factorial : ℚ)) *
        ((-1:ℚ)^b * (b.factorial:ℚ)⁻¹) := by
  rw [cutSum_succ U b (a+b) h]
  have u : ((a+b).choose b:ℚ) * b.factorial * a.factorial = (a+b).factorial := by
    have z := Nat.choose_mul_factorial_mul_factorial (show b ≤ a+b by omega)
    rw [Nat.add_sub_cancel] at z
    exact_mod_cast z
  have na : (a.factorial:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have nb : (b.factorial:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [← u]
  field_simp

theorem interval_sum {x y : Finset X} (sub : y ⊆ x) (f : Finset X → ℚ) :
    (∑ z : Finset X with y ⊆ z ∧ z ⊆ x, f (z \ y)) =
      ∑ u ∈ (x \ y).powerset, f u := by
  refine sum_bij' (fun z _ => z \ y) (fun u _ => y ∪ u) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_filter.mp hz).2.2 Subset.rfl)
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ _,subset_union_left,
      union_subset sub ((mem_powerset.mp hu).trans sdiff_subset)⟩
  · exact fun z hz => union_sdiff_of_subset (mem_filter.mp hz).2.1
  · intro u hu
    have d := (subset_sdiff.mp (mem_powerset.mp hu)).2
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_left h.2,fun h =>
      ⟨Or.inr h,fun r => disjoint_left.mp d h r⟩⟩
end
end Sharp.Clock

/-! # The open and cyclic clocks, entrywise
The input and output times advance by the number of raised coordinates.
In the cyclic version the equality is taken modulo the clock length. -/

namespace Sharp.Clock
open Finset
noncomputable section
variable {X : Type} [DecidableEq X] [Fintype X] {h k : ℕ}

abbrev Space (X : Type) (h : ℕ) := Fin h × Finset X
abbrev Mat (X : Type) := Matrix X X ℚ

def zeta (X : Type) [DecidableEq X] : Mat (Finset X) :=
  Matrix.of fun S B => if B ⊆ S then 1 else 0

def rise (X : Type) [DecidableEq X] (h : ℕ) (φ : ℕ → ℕ) : Mat (Space X h) :=
  Matrix.of fun p q =>
    if q.2 ⊆ p.2 ∧ p.1.val = φ (q.1.val + (p.2 \ q.2).card) then 1 else 0

def openClock (X : Type) [DecidableEq X] (h : ℕ) := rise X h id
def cyclic (X : Type) [DecidableEq X] (h : ℕ) := rise X h (· % h)

def undo (X : Type) [DecidableEq X] (h : ℕ) : Mat (Space X h) :=
  Matrix.of fun p q =>
    if q.2 ⊆ p.2 ∧ p.1.val = q.1.val + (p.2 \ q.2).card then (-1:ℚ)^(p.2 \ q.2).card else 0

def before (X : Type) [DecidableEq X] (h k : ℕ) : Mat (Space X h) :=
  Matrix.diagonal fun p => if p.1.val < k then 1 else 0
omit [Fintype X] in
theorem count {x y z : Finset X} (h₁ : y ⊆ z) (h₂ : z ⊆ x) :
    (z \ y).card + (x \ z).card = (x \ y).card := by
  rw [card_sdiff_of_subset h₁,card_sdiff_of_subset h₂,card_sdiff_of_subset (h₁.trans h₂)]
  have := card_le_card h₁
  have := card_le_card h₂
  omega

private theorem sum_time (φ : ℕ → ℕ) (p q : Space X h) (z : Finset X)
    (hk : k ≤ h) :
    (∑ j : Fin h, (rise X h φ * before X h k) p (j,z) * undo X h (j,z) q) =
      if (q.2 ⊆ z ∧ z ⊆ p.2) ∧ p.1.val = φ (q.1.val + (p.2 \ q.2).card) ∧
          q.1.val + (z \ q.2).card < k then (-1:ℚ)^(z \ q.2).card else 0 := by
  by_cases u : q.1.val + (z \ q.2).card < h
  · let j : Fin h := ⟨_,u⟩
    rw [sum_eq_single j]
    · rw [before,Matrix.mul_diagonal]
      simp only [rise,Matrix.of_apply,undo,j,and_true]
      by_cases yz : q.2 ⊆ z
      · by_cases zx : z ⊆ p.2
        · simp only [yz,zx,true_and,add_assoc,count yz zx]
          split_ifs <;> simp_all
        · simp [zx]
      · simp [yz]
    · intro r _ ne
      have bad : r.val ≠ q.1.val + (z \ q.2).card := fun v => ne (Fin.ext v)
      simp [undo,bad]
    · simp
  · rw [ite_eq_right (fun a => u (a.2.2.trans_le hk))]
    exact sum_eq_zero fun j _ => by
      have ne : j.val ≠ q.1.val + (z \ q.2).card := by omega
      simp [undo,ne]

theorem through (φ : ℕ → ℕ) (p q : Space X h) (hk : k ≤ h) (start : q.1.val < k) :
    (rise X h φ * before X h k * undo X h) p q =
      if q.2 ⊆ p.2 ∧ p.1.val = φ (q.1.val + (p.2 \ q.2).card) then
        cutSum (p.2 \ q.2) (k-1-q.1.val) else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_comm]
  simp_rw [sum_time φ p q _ hk]
  by_cases h₀ : q.2 ⊆ p.2 ∧ p.1.val = φ (q.1.val + (p.2 \ q.2).card)
  · rw [ite_eq_left h₀,cutSum,← interval_sum h₀.1
      (fun z => if z.card ≤ k-1-q.1.val then (-1:ℚ)^z.card else 0),sum_filter]
    refine sum_congr rfl fun z _ => ?_
    rw [h₀.2]
    split_ifs <;> first | rfl | omega | grind
  · rw [ite_eq_right h₀]
    refine sum_eq_zero fun z _ => ite_eq_right fun e => h₀ ⟨e.1.1.trans e.1.2,e.2.1⟩

theorem through_all (φ : ℕ → ℕ) (p q : Space X h) :
    (rise X h φ * undo X h) p q =
      if q.2 ⊆ p.2 ∧ p.1.val = φ (q.1.val + (p.2 \ q.2).card) then
        cutSum (p.2 \ q.2) (h-1-q.1.val) else 0 := by
  have b : before X h h = 1 := by
    ext p q
    simp [before,Matrix.diagonal_apply,Matrix.one_apply]
  simpa only [b,Matrix.mul_one] using through φ p q (le_refl h) q.1.isLt

theorem cancel (X : Type) [Fintype X] [DecidableEq X] (h : ℕ) :
    openClock X h * undo X h = 1 := by
  ext p q
  rw [openClock,through_all,Matrix.one_apply]
  by_cases eq : p = q
  · subst q
    simp [cutSum]
  rw [ite_eq_right eq]
  split
  · rename_i e
    have a := e.2
    change p.1.val = q.1.val + (p.2 \ q.2).card at a
    rw [cutSum_full _ _ (by omega)]
    exact ite_eq_right fun z => eq (Prod.ext (Fin.ext (by omega))
      (Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp z)) e.1))
  · rfl
end
end Sharp.Clock
