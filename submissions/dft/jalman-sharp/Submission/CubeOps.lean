/-
Adapted from BareRadial.lean and Hinge.lean by Halit Ziya KARTAL, Logception3 (PR 450), Apache-2.0.
This file retains the definitions and lemmas used in the exact DFT proof.
-/
prelude
import Submission.JointRate

open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty SumRing
open Venue hiding cat start
noncomputable section
namespace Pro8
open JointSelector Bare
variable [σ : Venue]

namespace PathPaid
universe u
variable {ι : Type u} {mode : Bool} {cl : Paint} {N : ι → Nat}

theorem Turn.pull {b:Bench mode ι} {pos:ι→Nat→Nat}
    (p:(b.scan N).FreeWord (fun d=>pos d.i d.j)) (inside:∀i t,t<N i → pos i t<N i) :
    Turn b N cl (fun i x=>Bare.pull (pos i) x) := by
  have t:=Turn.route (cl:=cl) (pos:=pos) (gain:=fun _ _=>1) (p.toMoves.pair Can.one) inside
  simp only [one_mul] at t
  exact t

end PathPaid

namespace JointSelector.Op
theorem zero_smul (A:Op) : (0:σ.K) • A=0:=point fun _ _=>zero_mul _
theorem add_smul (a b:σ.K) (A:Op) : (a+b) • A=a • A+b • A:=point fun _ _=>right_distrib ..
end JointSelector.Op

namespace Match
def flip (j : Nat) : Op := pull (fun x=>WeightedAdjacency.flip x j)
end Match
end Pro8
end
