/-
Adapted from Logception3.lean by Halit Ziya KARTAL, Logception3 (PR 450), Apache-2.0.
This file retains the definitions and lemmas used in the exact DFT proof.
-/
prelude
import Submission.GroupPrefix

namespace NativeTarget
open OAI.PowerSaving RAM Ty ReelKit
section
variable [F : Venue] [Quarter] [PhaseLaw]
abbrev Vec (n : Nat) := Fin n → F.K
def atIndex {n : Nat} (x : Vec n) (j : Nat) : F.K :=
  if hj : j < n then x ⟨j,hj⟩ else 0
def sum (n : Nat) (f : Nat → F.K) : F.K :=
  Nat.rec (motive := fun _ => F.K) 0 (fun i acc => acc + f i) n
def dft (n : Nat) (x : Vec n) : Vec n := fun j =>
  sum n fun k => (knot n)^(j.val*k) * atIndex x k

def DFTProgram (o : Prog false w w)
    (s : Prog false (p w (p (c .scalar) (a (c .left)))) (a (c .left)))
    (W : Nat → Nat) : Prop :=
  ∃ d : Nat, ∀ n : Nat, 0 < n →
    let cap := (n+2)^d
    let m := o.eval () n
    W n + 10*(n+2) ≤ cap ∧ m.peak ≤ cap ∧ m.valid ∧
    0 < m.val ∧ m.val < 1024*n^3 ∧ m.val ≤ cap ∧
    ∀ x : Vec n,
      let r := s.eval () (n, knot m.val, (⟨n,x⟩ : Tape F.K))
      r.valid ∧ r.peak ≤ cap ∧ m.work + 1 + r.work ≤ W n ∧
      r.val = (⟨n,dft n x⟩ : Tape F.K)
end
end NativeTarget
