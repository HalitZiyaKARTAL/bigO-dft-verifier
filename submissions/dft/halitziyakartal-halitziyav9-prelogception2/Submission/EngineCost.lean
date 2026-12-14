import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Data.Nat.Log
set_option linter.all false

section
namespace OAI.PowerSaving
namespace EngineCost
open Finset Filter


structure Rule where
  W : ℕ
  m : ℕ
  ranks : List ℕ
  W_pos : 1 ≤ W
  m_two : 2 ≤ m
  rank_valid : ∀ r ∈ ranks, 1 ≤ r ∧ r < m
namespace Rule


variable (R : Rule)






end Rule
end EngineCost
end OAI.PowerSaving
end


namespace OAI.PowerSaving.EngineCost.LocalWork
open Finset Filter
noncomputable section
variable (R : Rule)





end
end OAI.PowerSaving.EngineCost.LocalWork

