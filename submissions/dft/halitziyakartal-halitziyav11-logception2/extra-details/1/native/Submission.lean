/- Logception2 • Halit Ziya KARTAL, with AI assistance. See ../../../Submission/texts/ for credits. -/
/-when mentioning me in papers etc use my full name "Halit Ziya KARTAL"   using just surname feels ambiguous and hard to see where i was mentioned since its a relatively common surname-/
prelude
import Submission.Q64Install

namespace Submission
open OAI.PowerSaving RAM Bench Ty ReelKit Spectral Modulus
open Pro9.B10 LineWalsh

variable [F:Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]

private theorem engine (mode:Bool) : FourierKernel.{0} (method price) mode :=
  kernel (rate:=price) (fun cl m=>Q64.solver m cl false) positive increasing

theorem pair :
    (method price).Fixed false id (p w (p sc (a (c .left)))) .left
      (fun n (x:Nat→F.K)=>(n,knot ((method price).modulus n),Tape.tab n x))
      (fun n x=>freq n (signedRoot false n) x) ∧
    (method price).Fixed true convLen (p w (p sc (p (a (c .left)) (a (c .right))))) .both
      (fun n (x:(Nat→F.K)×(Nat→F.K))=>
        (n,knot ((method price).modulus (convLen n)),Tape.tab n x.1,Tape.tab n x.2))
      (fun n x=>linearCoeff n x.1 x.2) := by
  have prep:=(preparation (rate:=price) increasing words)
  exact ⟨(engine false).deliver prep,(engine true).paired prep⟩

end Submission

namespace NativeBoard
open OAI.PowerSaving RAM Bench Ty ReelKit Spectral Pro9.B10.LineWalsh
variable [F:Venue] [Quarter] [PhaseLaw]

abbrev Vec (n:Nat) := Fin n → F.K
def extend {n:Nat} (x:Vec n) (i:Nat) := if h:i<n then x ⟨i,h⟩ else 0
def dft (n:Nat) (x:Vec n) := front n (freq n (knot n) (extend x))
def conv (n:Nat) (x y:Vec n) := front (2*n-1) (linearCoeff n (extend x) (extend y))

omit [Quarter] [PhaseLaw] in
private theorem input {n:Nat} (x:Vec n) : Tape.tab n (extend x) = ⟨n,x⟩ :=
  congrArg (Tape.mk n) (funext fun i => dite_eq_left i.isLt)

abbrev dftInKind := p w (p sc (a (c Paint.left)))
abbrev dftOutKind := a (c Paint.left)

def DFTProgram (order : Prog false w w) (solve : Prog false dftInKind dftOutKind)
    (W : Nat → Nat) : Prop :=
  ∃ cBound : Nat, ∀ n : Nat, 0<n →
    let cap := (n+2)^cBound
    let d := exec order n
    W n + 10*(n+2) ≤ cap ∧ d.peak ≤ cap ∧ d.valid ∧
    0 < d.val ∧ d.val < 1024*n^3 ∧ d.val ≤ cap ∧
    ∀ x : Vec n,
      let result := exec solve (n, knot d.val, (⟨n,x⟩ : Tape F.K))
      result.valid ∧ result.peak ≤ cap ∧ d.work+1+result.work ≤ W n ∧
      result.val = (⟨n, dft n x⟩ : Tape F.K)

abbrev convInKind := p w (p sc (p (a (c Paint.left)) (a (c Paint.right))))
abbrev convOutKind := a (c Paint.both)

def ConvProgram (order : Prog false w w) (solve : Prog true convInKind convOutKind)
    (W : Nat → Nat) : Prop :=
  ∃ cBound : Nat, ∀ n : Nat, 0<n →
    let cap := (n+2)^cBound
    let d := exec order n
    W n + 10*(n+2) ≤ cap ∧ d.peak ≤ cap ∧ d.valid ∧
    0 < d.val ∧ d.val < 1024*(2*n-1)^3 ∧ d.val ≤ cap ∧
    ∀ x y : Vec n,
      let result := exec solve (n, knot d.val, (⟨n,x⟩ : Tape F.K),(⟨n,y⟩ : Tape F.K))
      result.valid ∧ result.peak ≤ cap ∧ d.work+1+result.work ≤ W n ∧
      result.val = (⟨2*n-1, conv n x y⟩ : Tape F.K)

variable [Venue.Char0] [Dual] [Reflect]

theorem programs :
    (∃ o s a b, DFTProgram o s ((method price).total a b id)) ∧
    (∃ o s a b, ConvProgram o s ((method price).total a b convLen)) := by
  refine And.imp ?_ ?_ Submission.pair <;> rintro ⟨o,s,a,b,c,hc⟩
  all_goals
    refine ⟨o,s,a,b,c,fun n hn => ?_⟩
    obtain ⟨he,h1,h2,h3,h4,h5,h6,h7⟩ := hc n hn
    dsimp only
    rw [he]
    refine ⟨h1,h2,h3,h4,Nat.lt_of_lt_of_le h5 (Nat.mul_le_mul_right _ (by decide : (8:Nat) ≤ 1024)),h6,?_⟩
  · intro x
    rw [← input x]
    exact h7 (extend x)
  · intro x y
    rw [← input x,← input y]
    exact h7 (extend x,extend y)

end NativeBoard

namespace NativeBoard
open OAI.PowerSaving RAM Bench ReelKit Pro9.B10.LineWalsh Pro9.B10.Q64

def OnePlus (W : Nat → Nat) : Prop :=
  ∀ q:Nat, 0<q → ∃ B T:Nat, ∀ n:Nat, T≤n →
    W n^(2*q) ≤ B*(n^2*n.log2)^q*n.log2.log2^(2*q+2)

/-- Integer form of the stopped Logception2 estimate before any epsilon loss. -/
def allowance (n : Nat) : Nat :=
  n.log2.log2^2 * n.log2.log2.log2^(2 * Pro9.B10.Q64.stopped n.log2.log2.log2.log2)

def Stopped (W : Nat → Nat) : Prop :=
  ∃ B T : Nat, ∀ n : Nat, T ≤ n → W n ^ 2 ≤ B * n^2 * n.log2 * allowance n

private theorem estimate {f : Nat → Nat} (hf : ∀ n, n ≤ f n ∧ f n ≤ 2*n) (a b : CostWitness) :
    Stopped ((method price).total a b f) := by
  obtain ⟨N,large⟩ := ladder 8
  exact invoiceFast (R:=allowance) positive increasing
    ⟨4,N,fun _ _ hn h => sizeAt h (large hn) (Nat.le_refl _)⟩ hf a b

theorem Stopped.onePlus {W : Nat → Nat} (bound : Stopped W) : OnePlus W := by
  intro q hq
  let R (n:Nat) := (n.log2.log2*2^(n.log2.log2.log2/q))^2
  obtain ⟨N,g⟩ := (ladder 8).and (ladder.lift (exponential (2*q) 2))
  have size (n : Nat) (hn : N ≤ n) : allowance n ≤ R n := by
    obtain ⟨p,z⟩ := g hn
    unfold allowance
    let u := n.log2.log2.log2
    let v := u.log2
    have hu : u≠0 := by intro j; change 8 ≤ u.log2 at p; rw [j] at p; contradiction
    have w : (v+1)*stopped v ≤ u/q := by
      apply (Nat.le_div_iff_mul_le hq).mpr
      apply Nat.le_trans _ (Nat.le_trans z (Nat.log2_self_le hu))
      have t := (stopped_upper v).via (Nat.mul_le_mul_left 2 (Nat.le_succ _))
      apply (Nat.mul_le_mul_right q (Nat.mul_le_mul_left (v+1) t)).via
      rw [Nat.pow_two]
      exact Nat.le_of_eq (by change (v+1)*(2*(v+1))*q = 2*q*((v+1)*(v+1)); ac0)
    unfold R
    rw [Nat.mul_pow,Nat.mul_comm 2, Nat.pow_mul]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    apply (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=u))) (stopped v)).via
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) w
  obtain ⟨B,T,h⟩ := bound
  refine ⟨B^q,T+N,fun n hn => ?_⟩
  have p := (g (k:=n) (by omega)).1
  have hp : n.log2.log2≠0 := by intro j; unfold fourth at p; rw [j] at p; contradiction
  rw [Nat.pow_mul]
  apply (Nat.pow_le_pow_left ((h n (by omega)).via (Nat.mul_le_mul_left _ (size n (by omega)))) q).via
  unfold R
  rw [Nat.mul_pow,Nat.mul_assoc B,Nat.mul_pow B,← Nat.pow_mul,
    Nat.mul_comm 2 q,Nat.pow_mul,Nat.mul_pow n.log2.log2 _ q]
  have l : (2^(n.log2.log2.log2/q))^q ≤ n.log2.log2 := by
    rw [← Nat.pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self ..)).via (Nat.log2_self_le hp)
  rw [show q*2+2 = (q+1)*2 by omega,Nat.pow_mul,Nat.pow_succ]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ l) 2)

variable [F:Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]

theorem series_pair :
    (∃ o s W, DFTProgram o s W ∧ Stopped W ∧ OnePlus W) ∧
    (∃ o s W, ConvProgram o s W ∧ Stopped W ∧ OnePlus W) := by
  obtain ⟨⟨o,s,a,b,h⟩,⟨p,t,c,d,k⟩⟩ := programs
  have x := estimate (f:=id) (by simp [id,Nat.two_mul]) a b
  have y := estimate (f:=convLen) (fun n => by unfold convLen; omega) c d
  exact ⟨⟨o,s,_,h,x,x.onePlus⟩,⟨p,t,_,k,y,y.onePlus⟩⟩

theorem one_pair :
    (∃ o s W, DFTProgram o s W ∧ OnePlus W) ∧
    (∃ o s W, ConvProgram o s W ∧ OnePlus W) := by
  obtain ⟨⟨o,s,W,h,_,x⟩,⟨p,t,V,k,_,y⟩⟩ := series_pair
  exact ⟨⟨o,s,W,h,x⟩,⟨p,t,V,k,y⟩⟩

theorem bound : ∃ o s W, DFTProgram o s W ∧ OnePlus W := one_pair.1
end NativeBoard
