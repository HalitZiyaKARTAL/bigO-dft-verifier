import Submission.Sharp.SchedulePack

set_option autoImplicit false

/-! # A universal family of commuting involutions
Testing the regular representation suffices. The universal generator
flips one bit, so every word acts by a translation. -/
namespace Sharp.Schedule
open Finset
open Clock (Mat word)
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {X : Type} [Fintype X] [DecidableEq X] {k : ℕ} {V : Fin k → Mat X}

namespace Regular
abbrev Bits (k : ℕ) := Finset (Fin k)

def flip (k : ℕ) (i : Fin k) : Mat (Bits k) := Bit.op i Kind.invertBit

structure Valid (V : Fin k → Mat X) : Prop where
  sq : ∀ i, V i * V i = 1
  together : Together V

theorem regular (k : ℕ) : Valid (flip k) := by
  constructor
  · intro i
    ext x y
    rw [flip,Bit.action]
    simp [Bit.op,Bit.wt,Bit.prev,Bit.twice,Matrix.one_apply]
  intro i j
  by_cases e : i=j
  · subst i; exact Commute.refl _
  exact Bit.commute e Kind.invertBit Kind.invertBit

def parity : List (Fin k) → Bits k
  | [] => ∅
  | i::w => Bit.toggle i (parity w)

theorem parity_length (w : List (Fin k)) : (parity w).card ≤ w.length := by
  induction w with
  | nil => simp [parity]
  | cons i w ih =>
    rw [parity,Bit.toggle,List.length_cons]
    split
    · exact (card_erase_le ..).trans (ih.trans (Nat.le_succ _))
    exact (card_insert_le ..).trans (Nat.succ_le_succ ih)

theorem Valid.toggle (h : Valid V) (i : Fin k) (s : Bits k) :
    pack V (Bit.toggle i s) = V i * pack V s := by
  rw [Bit.toggle]
  split
  · rename_i u
    have e := h.together.adding (notMem_erase i s)
    rw [insert_erase u] at e
    rw [e,← mul_assoc,h.sq,one_mul]
  exact h.together.adding ‹_›

theorem Valid.parity_word (h : Valid V) (w : List (Fin k)) :
    pack V (parity w) = word V w := by
  induction w with
  | nil => simp [parity,word]
  | cons i w ih => rw [parity,h.toggle,ih]; rfl

theorem Valid.action (h : Valid V) (w : List (Fin k)) (s : Bits k) :
    ∑ t, word (flip k) w s t • pack V t = pack V s * word V w := by
  induction w generalizing s with
  | nil =>
    simp [word,Matrix.one_apply,ite_smul]
  | cons i w ih =>
    have e (t : Bits k) :
        word (flip k) (i::w) s t = word (flip k) w (Bit.toggle i s) t := by
      change (Bit.op i Kind.invertBit * word (flip k) w) s t = _
      rw [Bit.action]
      exact one_mul _
    simp_rw [e]
    rw [ih,h.toggle,(pack_commutes (s:=s) (fun j _ => h.together i j)).eq,mul_assoc]
    rfl
end Regular
end
end Sharp.Schedule
