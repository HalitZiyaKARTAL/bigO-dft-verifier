prelude
import Submission.GroupPrefix

/- Native DFT contract for the loglogpow 1+ endpoint. Halit Ziya KARTAL, with AI assistance.
   This statement imports the scalar laws and RAM model but neither the solver nor Mathlib.
   For reuse, the verifier would own the entire dependency closure of this contract. -/
namespace NativeTarget
open OAI.PowerSaving RAM Ty ReelKit

def OnePlus (W : Nat → Nat) : Prop :=
  ∀ q : Nat, 0 < q → ∃ B T : Nat, ∀ n : Nat, T ≤ n →
    W n ^ (2*q) ≤ B * (n^2 * n.log2)^q * n.log2.log2^(2*q+2)

section
variable [F : Venue] [Quarter] [PhaseLaw]
abbrev Vec (n : Nat) := Fin n → F.K
def atIndex {n : Nat} (x : Vec n) (j : Nat) : F.K :=
  if hj : j < n then x ⟨j,hj⟩ else 0
def sum (n : Nat) (f : Nat → F.K) : F.K :=
  Nat.rec (motive := fun _ => F.K) 0 (fun i acc => acc + f i) n
def dft (n : Nat) (x : Vec n) : Vec n := fun j =>
  sum n fun k => (knot n)^(j.val*k) * atIndex x k
def conv (n : Nat) (x y : Vec n) : Vec (2*n-1) := fun j =>
  sum n fun k => sum n fun l =>
    if k+l = j.val then atIndex x k * atIndex y l else 0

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

def ConvProgram (o : Prog false w w)
    (s : Prog true (p w (p (c .scalar) (p (a (c .left)) (a (c .right))))) (a (c .both)))
    (W : Nat → Nat) : Prop :=
  ∃ d : Nat, ∀ n : Nat, 0 < n →
    let cap := (n+2)^d
    let m := o.eval () n
    W n + 10*(n+2) ≤ cap ∧ m.peak ≤ cap ∧ m.valid ∧
    0 < m.val ∧ m.val < 1024*(2*n-1)^3 ∧ m.val ≤ cap ∧
    ∀ x y : Vec n,
      let r := s.eval () (n, knot m.val, (⟨n,x⟩ : Tape F.K), (⟨n,y⟩ : Tape F.K))
      r.valid ∧ r.peak ≤ cap ∧ m.work + 1 + r.work ≤ W n ∧
      r.val = (⟨2*n-1,conv n x y⟩ : Tape F.K)
end

/-- One fixed program pair and one work function for every positive integer q. -/
def Claim : Prop :=
  ∀ [F : Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect],
    ∃ o s W, DFTProgram (F:=F) o s W ∧ OnePlus W

/- Optional certificate for the explicit Logception2 series. -/
def allowance (n : Nat) : Nat :=
  n.log2.log2^2 * n.log2.log2.log2^(2 * Pro9.B10.Q64.stopped n.log2.log2.log2.log2)

def Stopped (W : Nat → Nat) : Prop :=
  ∃ B T : Nat, ∀ n : Nat, T ≤ n → W n ^ 2 ≤ B * n^2 * n.log2 * allowance n

def SeriesPair : Prop :=
  ∀ [F : Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect],
    (∃ o s W, DFTProgram (F:=F) o s W ∧ Stopped W ∧ OnePlus W) ∧
    (∃ o s W, ConvProgram (F:=F) o s W ∧ Stopped W ∧ OnePlus W)

end NativeTarget
