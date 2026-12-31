import Submission.Sharp.MomentMean

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200

/-! # From small Walsh characters to monomial moments -/
namespace Sharp.Abel.Moment
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {q : ℕ}

/-- The evaluation vector at zero on the low degree characters. -/
def Matches (w : BitSet q → ℚ) : Prop :=
  ∀ S : BitSet q, S.card ≤ cutoff q → ∑ z, w z * sign S z = 1

/-- The same evaluation vector in the square-free monomial basis. -/
def Moments (w : BitSet q → ℚ) : Prop :=
  ∀ S : BitSet q, S.card ≤ cutoff q →
    (∑ z, if S ⊆ z then w z else 0) = if S = ∅ then 1 else 0

theorem monomial (S z : BitSet q) :
    ∑ T ∈ S.powerset, (-1:ℚ)^T.card * sign T z =
      if S ⊆ z then (2:ℚ)^S.card else 0 := by
  have a := prod_one_add (f:=fun i => (-1:ℚ)*spin z i) S
  simp only [prod_mul_distrib,prod_const] at a
  simp_rw [sign_comm _ z]
  unfold sign
  rw [← a]
  have e (i : Fin q) : 1 + (-1:ℚ)*spin z i = if i ∈ z then 2 else 0 := by
    unfold spin;split <;> norm_num
  have f : (∀ i ∈ S, i ∈ z) ↔ S ⊆ z := ⟨fun h _ u => h _ u,fun h _ u => h u⟩
  simp only [e,prod_ite_zero,f,prod_const]

theorem Matches.moments {w : BitSet q → ℚ} (h : Matches w) : Moments w := by
  intro S size
  apply mul_left_cancel₀ (show (2:ℚ)^S.card ≠ 0 by positivity)
  have split (z : BitSet q) :
      (2:ℚ)^S.card * (if S ⊆ z then w z else 0) =
        ∑ T ∈ S.powerset, (-1:ℚ)^T.card * (w z * sign T z) := by
    rw [show (2:ℚ)^S.card * (if S ⊆ z then w z else 0) =
      w z * (if S ⊆ z then 2^S.card else 0) by split <;> ring]
    rw [← monomial,mul_sum]
    exact sum_congr rfl fun T _ => mul_left_comm _ _ _
  rw [mul_sum]
  simp_rw [split]
  rw [sum_comm]
  have u (T : BitSet q) (hT : T ∈ S.powerset) :
      ∑ z, (-1:ℚ)^T.card * (w z * sign T z) = (-1:ℚ)^T.card * sign T ∅ := by
    rw [← mul_sum,h T ((card_le_card (mem_powerset.mp hT)).trans size)]
    simp [sign]
  rw [sum_congr rfl u,monomial]
  by_cases z : S=∅ <;> simp [z]
end
end Sharp.Abel.Moment

/-! # Rational interpolation at the forbidden binary input -/
namespace Sharp.Abel.Moment
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {q d m : ℕ}

def lift (a : Seed q m) : Matrix (BitSet q) (Row q) ℚ :=
  selected a * (gram a)⁻¹

def coeff (a : Seed q m) (z : BitSet q) : ℚ := ∑ i, lift a z i

theorem coeff_support {a : Seed q m} {z : BitSet q} (h : coeff a z ≠ 0) :
    allowed a z := by
  by_contra e
  exact h (by simp [coeff,lift,Matrix.mul_apply,selected,e])

theorem coeff_matches {a : Seed q m} (unit : IsUnit (gram a)) :
    Matches (coeff a) := by
  have e : test q * lift a = (1 : Mat (Row q)) := by
    rw [lift,←Matrix.mul_assoc]
    exact (gram a).mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp unit)
  intro S small
  let i : Row q := ⟨S,row_mem small⟩
  have c : ∑ j, (test q * lift a) i j = 1 := by
    rw [e]
    simp [Matrix.one_apply]
  simp only [Matrix.mul_apply] at c
  rw [sum_comm] at c
  simpa only [sum_mul,test,Matrix.of_apply,coeff,i,mul_comm (sign _ _)] using c

theorem coeff_height (a : Seed q m) (z : BitSet q) : Weak (tower 32 (q+2)) (coeff a z) := by
  have t : HBound (test q) 0 := fun _ _ => sign_height _ _
  have s : HBound (selected a) 0 := by
    intro x y
    rw [selected,Matrix.of_apply]
    split
    · exact sign_height _ _
    · exact Weak.zero
  have u : HBound (gram a) (Fintype.card (BitSet q)) := by simpa [gram] using t.mul s
  have w := s.mul u.inv
  have d : Fintype.card (BitSet q) ≤ tower 1 (q+2) := by
    rw [Fintype.card_finset,Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide) (by omega : q ≤ q+2)
  have l : Fintype.card (Row q) ≤ tower 1 (q+2) :=
    (row_full q).trans (Nat.pow_le_pow_right (by decide) (by omega : q ≤ q+2))
  have one := tower.const 1 (q+2)
  have c := tower.mul' (tower.pow l l) (tower.add' (tower.mul l d) one)
  have inv := tower.add c c
  have y := tower.mul' l (tower.add' inv one)
  have f := tower.mul' l (tower.add' y one)
  apply (Weak.sum univ (fun i _ => w z i)).mono
  rw [card_univ,zero_add]
  exact f.trans (tower.depth _ (by decide))

/-- Each surviving binary string has the prescribed residue. -/
def Supports (m : ℕ) (a : Fin q → ℕ) (w : BitSet q → ℚ) :=
  ∀ z, w z ≠ 0 → (∑ i ∈ z, a i) % m = 1

theorem weights (hq : 128 ≤ q) (pos : 2 ≤ m) (small : m ≤ 2^(q/4)) :
    ∃ (a : Fin q → ℕ) (w : BitSet q → ℚ),
      (∀ i, a i < m) ∧ Supports m a w ∧ Moments w ∧
      ∀ z, Weak (tower 32 (q+2)) (w z) := by
  let _ : NeZero m := ⟨by omega⟩
  let _ : Fact (1<m) := ⟨pos⟩
  obtain ⟨a,u⟩ := gram_exists hq small
  refine ⟨fun i => (a i).val,coeff a,fun i => ZMod.val_lt _,?_,
    (coeff_matches u).moments,coeff_height _⟩
  intro z hz
  have e : ∑ i ∈ z, a i = 1 := coeff_support hz
  rw [← ZMod.val_natCast,Nat.cast_sum]
  simp only [ZMod.natCast_zmod_val,e,ZMod.val_one]
end
end Sharp.Abel.Moment

/-! # The final scalar identity with noncommuting slot errors -/
namespace Sharp.Abel.Moment
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
variable {q : ℕ}

attribute [local irreducible] tower

def total (w : BitSet q → ℚ) (S : BitSet q) :=
  ∑ z, if S ⊆ z then w z else 0

def correction (w : BitSet q → ℚ) (S : BitSet q) :=
  total w S * (-1 : ℚ)^S.card

def heavy (q : ℕ) := univ.filter fun S : BitSet q => cutoff q < S.card

theorem Moments.light {w : BitSet q → ℚ} (h : Moments w) {S : BitSet q}
    (s : S.card ≤ cutoff q) : correction w S = if S = ∅ then 1 else 0 := by
  rw [correction,total,h S s]
  by_cases e : S=∅ <;> simp [e]

theorem correction_height {w : BitSet q → ℚ} (h : ∀ z, Weak (tower 32 (q+2)) (w z))
    (S : BitSet q) : Weak (tower 36 (q+2)) (correction w S) := by
  have r : Weak 0 ((-1:ℚ)^S.card) :=
    by simpa only [mul_zero] using (Weak.neg (Weak.one (t:=0))).pow S.card
  have u : ∀ z : BitSet q, Weak (tower 32 (q+2)) (if S ⊆ z then w z else 0) := by
    intro z
    split
    · exact h z
    · exact Weak.zero
  have v : Fintype.card (BitSet q) ≤ tower 1 (q+2) := by
    rw [Fintype.card_finset,Fintype.card_fin,tower_succ,tower_zero]
    exact Nat.pow_le_pow_right (by decide) (by omega : q ≤ q+2)
  apply ((Weak.sum univ (fun z _ => u z)).mul r).mono
  rw [card_univ]
  exact (tower.mul' v (tower.add' (le_refl (tower 32 (q+2))) (tower.const 1 _))).trans
    (tower.depth _ (by decide))
end
end Sharp.Abel.Moment
