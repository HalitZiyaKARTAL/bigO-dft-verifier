import Submission.Sharp.HCap

set_option autoImplicit false

namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

variable {n m : ℕ}

set_option synthInstance.maxSize 1024
variable {τ : ℕ}

namespace tower
attribute [local irreducible] Sharp.tower
variable {e h u : ℕ}

theorem detBound (a : n ≤ tower e m) (b : τ ≤ tower e m) :
    detHeight n τ ≤ tower (e+5) m := by
  have c := add' (mul a b) (const 1 _)
  exact (mul' (pow a a) c).trans (depth _ (by omega))

theorem invBound (a : n ≤ tower e m) (b : τ ≤ tower e m) :
    invHeight n τ ≤ tower (e+6) m := add (detBound a b) (detBound a b)

theorem invBound' (a : n ≤ tower e m) (b : τ ≤ tower h m) :
    invHeight n τ ≤ tower (max e h+6) m :=
  invBound (a.trans (depth _ (le_max_left ..))) (b.trans (depth _ (le_max_right ..)))

theorem fct (a : n ≤ tower e m) : n.factorial ≤ tower (e+3) m :=
  (Nat.factorial_le_pow _).trans (pow a a)

theorem twicePow (a : n ≤ tower e m) : 2^n ≤ tower (e+1) m := by
  rw [tower_succ]
  exact Nat.pow_le_pow_right (by decide) a

theorem elevate (a : u ≤ tower e m) (i : e ≤ h) : u ≤ tower h m := a.trans (depth _ i)

theorem zero (m : ℕ) : 0 ≤ tower 0 m := Nat.zero_le _
theorem one (m : ℕ) : 1 ≤ tower 1 m := const 1 _
theorem dim (m : ℕ) : m ≤ tower 0 (m+2) := by rw [tower_zero];omega
end tower
end
end Sharp
