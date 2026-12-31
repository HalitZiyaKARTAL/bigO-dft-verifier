import Submission.Sharp.SchedulePack

set_option autoImplicit false

/-! # A controlled involution
A signed stay branch and a negative insertion branch give an involution.
Composing it with a bit complement three times releases the operator. -/
namespace Sharp.Schedule
open Finset
open Clock (Mat)
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6500
variable {L X : Type} [Fintype L] [DecidableEq L] [Fintype X] [DecidableEq X]

variable {I : Type} [Fintype I] [DecidableEq I]

def control (X : Type) [Fintype X] [DecidableEq X] : Mat L →+* Mat (L × X) where
  toFun A := A ⊗ₖ 1
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  map_zero' := by simp
  map_add' _ _ := Matrix.add_kronecker _ _ _

def datum (L : Type) [Fintype L] [DecidableEq L] : Mat X →+* Mat (L × X) where
  toFun A := 1 ⊗ₖ A
  map_one' := Matrix.one_kronecker_one
  map_mul' A B := by rw [← Matrix.mul_kronecker_mul,Matrix.one_mul]
  map_zero' := by simp
  map_add' _ _ := Matrix.kronecker_add _ _ _

theorem across (A : Mat L) (B : Mat X) : Commute (control X A) (datum L B) := by
  change (A ⊗ₖ (1 : Mat X)) * ((1 : Mat L) ⊗ₖ B) = ((1 : Mat L) ⊗ₖ B) * (A ⊗ₖ (1 : Mat X))
  simp [← Matrix.mul_kronecker_mul]

theorem hom_pack {J R S : Type} [Ring R] [Ring S] (φ : R →+* S) (f : J → R) (s : Finset J) :
    φ (pack f s) = pack (fun i => φ (f i)) s := by
  simp [pack,map_list_prod,Function.comp_def]

abbrev Data (I X : Type) := Mat (Finset I × X)
open Kind

def bit (X : Type) [Fintype X] [DecidableEq X] (i : I) (a : Kind) : Data I X :=
  control X (Bit.op i a)

def Idle (W : Data I X) (i : I) := ∀ a, Commute W (bit X i a)

def gate (i : I) (W : Data I X) := bit X i stay + bit X i rise * W
variable {i j : I} {W Z : Data I X}

theorem bit_commute (ne : i ≠ j) (a b : Kind) : Commute (bit X i a) (bit X j b) :=
  Commute.map (show Commute (Bit.op i a) (Bit.op j b) from Bit.commute ne _ _) (control X)

theorem Idle.gate_square (u : Idle W i) : gate i W * gate i W = 1 := by
  refine optional_square ?_ ?_ ?_ (u stay) (u rise)
  · rw [bit,← map_mul,Bit.station_sq,map_one]
  · rw [bit,← map_mul,Bit.rise_sq,map_zero]
  · rw [bit,bit,← map_mul,← map_mul,← map_add,Bit.opposite,map_zero]

theorem Idle.gate_cube (u : Idle W i) (sq : W*W=1) :
    (bit X i invertBit * gate i W)^3 = W := by
  rw [gate,mul_add,← mul_assoc]
  refine triple_product ?_ ?_ ?_ ((u invertBit).mul_right (u stay))
    ((u invertBit).mul_right (u rise)) sq
  · simpa only [bit,map_mul,Bit.turn,map_neg,map_one] using congrArg (control X) (Bit.turn_sq i)
  · simpa only [bit,map_mul,Bit.floor,map_neg] using congrArg (control X) (Bit.floor_sq i)
  · simpa only [bit,map_mul,map_add,Bit.turn,Bit.floor,map_neg] using
      congrArg (control X) (Bit.cross i)

theorem Idle.gate_idle (u : Idle W j) (ne : i ≠ j) : Idle (gate i W) j :=
  fun a => (bit_commute ne stay a).add_left ((bit_commute ne rise a).mul_left (u a))

theorem Idle.gates (u : Idle W j) (v : Idle Z i) (ne : i ≠ j) (c : Commute W Z) :
    Commute (gate i W) (gate j Z) :=
  (u.gate_idle ne stay).add_right
    ((u.gate_idle ne rise).mul_right ((v stay).symm.add_left ((v rise).symm.mul_left c)))
end
end Sharp.Schedule
