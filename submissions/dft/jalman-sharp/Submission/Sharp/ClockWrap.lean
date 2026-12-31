import Submission.Sharp.ClockCut
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

set_option autoImplicit false

/-! # Joining the two ends of the short clock
The middle factor acts on m labels. The two end maps have at most
one nonzero per column. All matrix equalities are over ℚ. -/
namespace Sharp.Clock
open Finset
noncomputable section
set_option maxHeartbeats 800000
variable {X : Type} [DecidableEq X] [Fintype X] {h m : ℕ}

def leftWeight (a : ℕ) : ℚ := (a.factorial:ℚ)⁻¹
def rightWeight (b : ℕ) : ℚ := (-1:ℚ)^b * (b.factorial:ℚ)⁻¹

theorem left_ne (a : ℕ) : leftWeight a ≠ 0 :=
  inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem right_ne (b : ℕ) : rightWeight b ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (left_ne b)

def bridge (X : Type) [DecidableEq X] (m : ℕ) : Mat (Space X m) :=
  Matrix.of fun x y => if y.2 ⊆ x.2 ∧ (x.2 \ y.2).card = x.1.val + y.1.val + 1 then
    ((x.1.val + y.1.val).factorial:ℚ) else 0

def enter (X : Type) [DecidableEq X] (m h : ℕ) : Matrix (Space X m) (Space X h) ℚ :=
  Matrix.of fun z q => if z.1.val = h-1-q.1.val ∧ z.2 = q.2 then rightWeight z.1.val else 0

def leave (X : Type) [DecidableEq X] (m h : ℕ) : Matrix (Space X h) (Space X m) ℚ :=
  Matrix.of fun p z => if p.1.val = z.1.val % h ∧ p.2 = z.2 then leftWeight z.1.val else 0

theorem enter_entry (p : Space X h) (q : Space X h) (b : Fin m) (e : b.val = h-1-q.1.val)
    (W : Matrix (Space X h) (Space X m) ℚ) :
    (W * enter X m h) p q = W p (b,q.2) * rightWeight b.val := by
  rw [Matrix.mul_apply,sum_eq_single_of_mem (b,q.2) (mem_univ _)]
  · simp [enter,e]
  intro z _ ne
  have bad : ¬(z.1.val = h-1-q.1.val ∧ z.2 = q.2) :=
    fun u => ne (Prod.ext (Fin.ext (u.1.trans e.symm)) u.2)
  rw [enter,Matrix.of_apply,ite_eq_right bad,mul_zero]

theorem leave_entry (p : Space X h) (q : Space X m) :
    (leave X m h * bridge X m) p q =
      ∑ a : Fin m, if p.1.val = a.val % h ∧ q.2 ⊆ p.2 ∧
        (p.2 \ q.2).card = a.val+q.1.val+1 then
        leftWeight a.val * ((a.val+q.1.val).factorial:ℚ) else 0 := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single_of_mem p.2 (mem_univ _)]
  · simp only [leave,bridge,Matrix.of_apply,and_true]
    split_ifs <;> first | rfl | simp_all
  intro z _ ne
  simp [leave,ne.symm]

theorem leave_short (p : Space X h) (q : Space X m) (lo : (p.2 \ q.2).card ≤ q.1.val) :
    (leave X m h * bridge X m) p q = 0 := by
  rw [leave_entry]
  exact sum_eq_zero fun a _ => ite_eq_right (fun e => by omega)

theorem leave_long (p : Space X h) (q : Space X m) (a : Fin m)
    (e : (p.2 \ q.2).card = a.val+q.1.val+1) :
    (leave X m h * bridge X m) p q =
      if q.2 ⊆ p.2 ∧ p.1.val = a.val % h then
        leftWeight a.val * ((a.val+q.1.val).factorial:ℚ) else 0 := by
  rw [leave_entry,sum_eq_single_of_mem a (mem_univ _)]
  · simp [e,and_comm]
  intro z _ ne
  exact ite_eq_right fun u => ne (Fin.ext (by omega))

theorem undo_left (X : Type) [Fintype X] [DecidableEq X] (h : ℕ) :
    undo X h * openClock X h = 1 := mul_eq_one_comm.mp (cancel X h)

theorem wrap_entry (fit : h ≤ m) (card : Fintype.card X = m) (p q : Space X h) :
    (cyclic X h * undo X h) p q =
      ((1 : Mat (Space X h)) + leave X m h * bridge X m * enter X m h) p q := by
  let b : Fin m := ⟨h-1-q.1.val,by omega⟩
  have bv : b.val = h-1-q.1.val := rfl
  rw [cyclic,through_all,Matrix.add_apply,Matrix.one_apply,enter_entry p q b bv]
  by_cases lo : (p.2 \ q.2).card ≤ b.val
  · rw [leave_short p (b,q.2) lo,← bv,cutSum_full _ _ lo,zero_mul,add_zero]
    by_cases eq : p = q
    · subst p
      simp [Nat.mod_eq_of_lt q.1.isLt]
    rw [ite_eq_right eq]
    split
    · rename_i u
      by_cases z : (p.2 \ q.2).card = 0
      · have conj := u.2
        rw [z,add_zero,Nat.mod_eq_of_lt q.1.isLt] at conj
        exact (eq (Prod.ext (Fin.ext conj)
          (Subset.antisymm (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp z)) u.1))).elim
      · exact ite_eq_right z
    · rfl
  have up := (card_le_univ (p.2 \ q.2)).trans_eq card
  let a : Fin m := ⟨(p.2 \ q.2).card-(b.val+1),by omega⟩
  have av : (p.2 \ q.2).card = a.val+b.val+1 := by dsimp only [a]; omega
  have ne : p ≠ q := by
    rintro rfl
    simp at lo
  have modEq : (q.1.val + (p.2 \ q.2).card) % h = a.val % h := by
    rw [show q.1.val + (p.2 \ q.2).card = a.val+h by omega,Nat.add_mod_right]
  rw [ite_eq_right ne,zero_add,modEq,leave_long p (b,q.2) a av,← bv,cutSum_cross _ _ _ av]
  simp only [leftWeight,rightWeight]
  split <;> simp

theorem wrap (fit : h ≤ m) (card : Fintype.card X = m) :
    cyclic X h = (1 + leave X m h * bridge X m * enter X m h) * openClock X h := by
  have eq : cyclic X h * undo X h = 1 + leave X m h * bridge X m * enter X m h :=
    Matrix.ext (wrap_entry fit card)
  rw [← eq,Matrix.mul_assoc,undo_left,Matrix.mul_one]
end
end Sharp.Clock
