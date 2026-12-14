/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Block
import Mathlib.Data.Fin.VecNotation

noncomputable section
open scoped Classical
namespace Boost.Cone

abbrev Letter := Fin 14
def label : Letter → ℕ := ![0,16,17,18,32,33,34,35,36,49,50,51,52,53]
def weight : Letter → ℕ := ![0,1736,1732,1736,3500,3478,3530,3478,3500,5311,5317,5309,5317,5311]
def mult : Letter → ℕ := ![56422,10695,10733,10695,1863,2015,1997,2015,1863,329,347,350,347,329]
def counts (v : Letter) := mult v * 1200
def ends : Letter → ℕ := ![90447080,8468380,8416280,8468380,863050,774850,635880,774850,863050,65800,52050,52500,52050,65800]
def splits : Letter → ℕ := ![1,2,2,2,3,4,5,4,3,6,8,8,8,6]
def length (m : ℕ) := 120000000 * m
abbrev Word (m : ℕ) := Fin (length m) → Letter
def typed (m : ℕ) (freq : Letter → ℕ) : Finset (Word m) :=
  Finset.univ.filter (fun w => ∀ i, (Finset.univ.filter (fun j => w j = i)).card = freq i * m)
def domain (m : ℕ) : Domain where
  W := Word m
  src := typed m ends
  tgt := typed m counts
  add x y z := ∀ i, label (x i) + label (y i) = label (z i)

end Boost.Cone
