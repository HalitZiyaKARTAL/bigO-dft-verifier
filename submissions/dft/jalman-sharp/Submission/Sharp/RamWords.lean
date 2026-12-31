import Submission.Transfer

/-! # Signed coefficient arithmetic using RAM words

A signed numerator is a pair of natural numbers whose difference gives its value.
For a fraction the program checks positivity of the denominator before division.
-/
namespace Sharp.Ram
open OAI.PowerSaving RAM Bench Ty
set_option autoImplicit false

abbrev Fraction := (ℕ × ℕ) × ℕ

def Fraction.val (x : Fraction) : ℚ := (x.1.1 - (x.1.2 : ℚ)) / x.2

abbrev Signed := ℕ × ℕ
def plus (x y : Signed) : Signed := (x.1 + y.1, x.2 + y.2)
def times (x y : Signed) : Signed :=
  (x.1 * y.1 + x.2 * y.2, x.2 * y.1 + x.1 * y.2)
def scale (d : ℕ) (x : Signed) : Signed := (d * x.1, d * x.2)

section
variable [Scalar] {mode : Bool} {ι : Type} {b : Bench mode ι} {i : ι → ℕ}

structure PairWords (b : Bench mode ι) (x : ι → Signed) : Prop where
  pos : b.PolyWord fun k => (x k).1
  neg : b.PolyWord fun k => (x k).2

structure FractionWords (b : Bench mode ι) (x : ι → Fraction) : Prop where
  pair : PairWords b fun k => (x k).1
  den : b.PolyWord fun k => (x k).2

namespace PairWords
variable {x y : ι → Signed}

theorem add (p : PairWords b x) (q : PairWords b y) :
    PairWords b (fun k => plus (x k) (y k)) :=
  ⟨p.pos.add q.pos, p.neg.add q.neg⟩

theorem mul (p : PairWords b x) (q : PairWords b y) :
    PairWords b (fun k => times (x k) (y k)) :=
  ⟨(p.pos.mul q.pos).add (p.neg.mul q.neg), (p.neg.mul q.pos).add (p.pos.mul q.neg)⟩

theorem smul (p : PairWords b x) (q : b.PolyWord i) :
    PairWords b (fun k => scale (i k) (x k)) :=
  ⟨q.mul p.pos, q.mul p.neg⟩

end PairWords
end

variable {mode : Bool} {ι : Type} {b : Bench mode ι}

/-- Recover the scalar represented by a signed numerator and a positive denominator. -/
theorem polyFraction {x : ι → Fraction} (p : FractionWords b x)
    (pos : ∀ k, 0 < (x k).2) :
    b.Computes sc fun k => ((x k).val : ℂ) := by
  have a := Computes.cast p.pair.pos
  have y := Computes.cast p.pair.neg
  have z := Computes.cast p.den
  have nz (k : ι) : ((x k).2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pos k).ne'
  refine ((a.sub y).mul (z.inv nz)).congr ?_
  intro k
  change ((x k).1.1 - ((x k).1.2 : ℂ)) * ((x k).2 : ℂ)⁻¹ = ((x k).val : ℂ)
  unfold Fraction.val
  push_cast
  rw [div_eq_mul_inv]

end Sharp.Ram
