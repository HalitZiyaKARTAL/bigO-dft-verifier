import Mathlib.Data.Rat.Defs

/-! # Joint bound on the numerator and denominator of a rational coefficient -/
namespace Sharp.Ram

def bounded (B : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ B ∧ q.den ≤ B

end Sharp.Ram
