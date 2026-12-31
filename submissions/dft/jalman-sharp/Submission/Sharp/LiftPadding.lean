import Submission.Sharp.SparseOps
import Mathlib.Data.Fintype.EquivFin

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Wiring one block product in Strassen's identity -/
namespace Sharp
open Finset
noncomputable section
namespace Batch
open scoped Kronecker
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Grid (I : Type) := (Bool × I) × (Bool × I)
abbrev Coeff := Bool × Bool → ℚ

def coords (x : Grid I) := (x.1.2,x.2.2)
def quadrant (x : Grid I) := (x.1.1,x.2.1)

def pack (I : Type) [DecidableEq I] (v : Coeff) : Matrix (I × I) (Grid I) ℚ :=
  Matrix.of fun i y => if i = coords y then v (quadrant y) else 0

def unpack (I : Type) [DecidableEq I] (u : Coeff) : Matrix (Grid I) (I × I) ℚ :=
  Matrix.of fun x i => if i = coords x then u (quadrant x) else 0

def piece (u v : Coeff) (A : Matrix I I ℚ) : Matrix (Grid I) (Grid I) ℚ :=
  Matrix.of fun x y =>
    u (quadrant x) * (A ⊗ₖ (1 : Matrix I I ℚ)) (coords x) (coords y) * v (quadrant y)

theorem factorization (u v : Coeff) (A : Matrix I I ℚ) :
    unpack I u * (A ⊗ₖ (1 : Matrix I I ℚ)) * pack I v = piece u v A := by
  ext x y
  simp [Matrix.mul_apply,unpack,pack,piece,mul_ite,ite_mul]
end Batch
end
end Sharp

/-! # Seven fixed linear block products -/
namespace Sharp
open Finset
noncomputable section
namespace Batch
open scoped Kronecker
variable {I : Type} [Fintype I] [DecidableEq I]

def coeff (a b c d : ℚ) : Coeff :=
  fun p => if p.1 then (if p.2 then d else c) else (if p.2 then b else a)

def part (A : Matrix (Bool × I) (Bool × I) ℚ) (i j : Bool) :=
  A.submatrix (Prod.mk i) (Prod.mk j)

def seven (a b c d : Matrix I I ℚ) :=
  piece (coeff 1 0 0 1) (coeff 1 0 0 1) (a+d) +
  piece (coeff 0 0 1 (-1)) (coeff 1 0 0 0) (c+d) +
  piece (coeff 0 1 0 1) (coeff 0 1 0 (-1)) a +
  piece (coeff 1 0 1 0) (coeff (-1) 0 1 0) d +
  piece (coeff (-1) 1 0 0) (coeff 0 0 0 1) (a+b) +
  piece (coeff 0 0 0 1) (coeff 1 1 0 0) (c-a) +
  piece (coeff 1 0 0 0) (coeff 0 0 1 1) (b-d)
omit [Fintype I] in
theorem seven_eq (A : Matrix (Bool × I) (Bool × I) ℚ) :
    seven (part A false false) (part A false true) (part A true false) (part A true true) =
      A ⊗ₖ (1 : Matrix (Bool × I) (Bool × I) ℚ) := by
  ext ⟨⟨i,x⟩,⟨j,y⟩⟩ ⟨⟨p,z⟩,⟨q,w⟩⟩
  cases i <;> cases j <;> cases p <;> cases q <;>
    simp [seven,part,piece,coeff,quadrant,coords,Matrix.one_apply] <;> split_ifs <;> ring
end Batch
end
end Sharp

/-! # Multiplying a fixed square matrix against a square batch -/
namespace Sharp
open Finset
noncomputable section
namespace Batch

variable {m : ℕ}

def cost (m : ℕ) := 20*7^m - 20*4^m

theorem recurrence (m : ℕ) : 7 * cost m + 52 * (2^m)^2 ≤ cost (m+1) := by
  have b : 4^m ≤ 7^m := Nat.pow_le_pow_left (by decide) _
  unfold cost
  rw [pow_succ 7,pow_succ 4,← pow_mul,Nat.mul_comm m 2,pow_mul]
  norm_num
  omega
end Batch
end
end Sharp
