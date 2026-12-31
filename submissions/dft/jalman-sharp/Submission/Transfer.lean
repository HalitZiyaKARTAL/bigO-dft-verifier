/-
Adapted from Halit Ziya KARTAL, Logception3 (PR 450), Apache-2.0.
The exact RAM model is due to OpenAI. This file connects the general
RAM interpreter to the challenge's complex DFT and its work bound.
-/
import Submission.NativeTarget
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace OAI.PowerSaving.RAM
open Ty
@[reducible] def Ty.T : Ty → Type
  | w => ℕ
  | c _ => ℂ
  | p s b => s.T × b.T
  | a b => Tape b.T

noncomputable def Ty.blank : (t : Ty) → t.T
  | w => 0
  | c _ => 0
  | p s t => (s.blank, t.blank)
  | a b => Tape.empty b.T

noncomputable def Atom.run {allow a b} : Atom allow a b → a.T → Bill b.T
  | .lit n, _ => Bill.word n
  | .int f, x => f.run x
  | .cz _, _ => Bill.one 0
  | .cone, _ => Bill.one 1
  | .add _, (x,y) => Bill.one (x+y)
  | .sub _, (x,y) => Bill.one (x-y)
  | .scale _, (x,y) => Bill.one (x*y)
  | .inv, x => ⟨x⁻¹,1,0,x ≠ 0⟩
  | .cross _, (x,y) => Bill.one (x*y)
  | .id, x => Bill.one x
  | .fst, x => Bill.one x.1
  | .snd, x => Bill.one x.2
  | .len, x => Bill.word x.len
  | @Atom.look _ s, (x,i) => Bill.one (x.look i s.blank)

@[reducible] def Handler : Port → Type
  | none => Unit
  | some (s,t) => s.T → Bill t.T

noncomputable def Code.run {allow r s t} : Code allow r s t → Handler r → s.T → Bill t.T
  | .atom op, _, x => op.run x
  | .comp f g, h, x => ((f.run h x).pass (g.run h)).pay 1 0
  | .fork f g, h, x => (f.run h x).pass (fun y => (g.run h x).pass (fun z => Bill.one (y,z)))
  | .ifz q f g, h, x => ((q.run h x).pass (fun y =>
      if (y : ℕ) = 0 then f.run h x else g.run h x)).pay 1 0
  | .loop n init body, h, x =>
      ((n.run h x).pass (fun l => (init.run h x).pass (fun y =>
        Bill.steps y (fun i z => body.run h (x,(i,z))) l))).pay 1 0
  | @Code.tab _ _ _ t n body, h, x =>
      ((n.run h x).pass (fun l =>
        Bill.tab l t.blank (fun i => body.run h (x,i)))).pay 1 0
  | @Code.sow _ _ _ t n count body, h, x =>
      ((n.run h x).pass (fun l => (count.run h x).pass (fun k =>
        Bill.sow l k t.blank (fun i => body.run h (x,i))))).pay 1 0
  | .importClosed f, _, x => (f.run () x).pay 1 0
  | .call, h, x => (h x).pay 1 0
  | .descend base step, _, (k,x) =>
      (depthRun (base.run ()) (step.run) k x).pay 1 k

noncomputable abbrev run {allow s t} (f : Prog allow s t) (x : s.T) : Bill t.T :=
  f.run () x

end OAI.PowerSaving.RAM

namespace OAI

namespace ExactFourier
noncomputable def zeta (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
end ExactFourier

namespace PowerSaving
noncomputable section
open RAM RAM.Ty

abbrev root := ExactFourier.zeta

abbrev Vec (n : ℕ) := Fin n → ℂ

end
end PowerSaving
end OAI

namespace OAI.PowerSaving
noncomputable section
open RAM RAM.Ty

def dft (n : ℕ) (x : Vec n) : Vec n :=
  fun j => ∑ k, (root n) ^ (j.val*k.val) * x k

abbrev dftInKind := p w (p sc (a (c Paint.left)))
abbrev dftOutKind := a (c Paint.left)

def DFTProgram (order : Prog false w w) (solve : Prog false dftInKind dftOutKind)
    (W : ℕ → ℕ) : Prop :=
  ∃ cBound : ℕ, ∀ n : ℕ, 0<n →
    let cap := (n+2)^cBound
    let d := run order n
    W n + 10*(n+2) ≤ cap ∧ d.peak ≤ cap ∧ d.valid ∧
    0 < d.val ∧ d.val < 1024*n^3 ∧ d.val ≤ cap ∧
    ∀ x : Vec n,
      let result := run solve (n, root d.val, (⟨n,x⟩ : Tape ℂ))
      result.valid ∧ result.peak ≤ cap ∧ d.work+1+result.work ≤ W n ∧
      result.val = (⟨n, dft n x⟩ : Tape ℂ)

end
end OAI.PowerSaving

namespace OAI.PowerSaving.RAM
@[reducible] noncomputable instance complexVenue : Venue := ⟨ℂ,inferInstance⟩
@[reducible] noncomputable instance complexScalar : Scalar := ⟨ℂ,0,1,(·+·),(·-·),(·*·),Inv.inv⟩
instance : Venue.Char0 := ⟨fun {_ _} h=>Nat.cast_inj (R:=ℂ) |>.mp h⟩
end OAI.PowerSaving.RAM
namespace OAI.PowerSaving.RAM
theorem range_sum (f:ℕ→ℂ) (n:ℕ) : Venue.S f n=∑ j∈Finset.range n,f j := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Venue.next,ih,Finset.sum_range_succ]
end OAI.PowerSaving.RAM
namespace OAI.PowerSaving
@[reducible] noncomputable instance : Quarter := ⟨Complex.I,Complex.I_mul_I⟩
end OAI.PowerSaving

namespace OAI.PowerSaving.RAM
open Finset Ty
noncomputable section
set_option linter.auxLemma false in
theorem Code.eval_eq {m r s t} (f : Code m r s t) : HEq f.eval f.run := by
  delta Code.eval Code.run
  delta Code.eval._f Code.run._f
  delta Code.eval.match_1 Code.run.match_1
  delta Atom.eval Atom.run
  delta Atom.eval.match_1 Atom.run.match_1
  delta Ty.pad Ty.blank
  delta Ty.pad._f Ty.blank._f
  delta HandlerV Handler
  delta Ty.Cell Ty.T
  rfl
end
end OAI.PowerSaving.RAM

namespace OAI.PowerSaving.Spectral
noncomputable section
open Finset Complex
lemma root_eq (n : ℕ) : root n = Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) := rfl

lemma root_primitive (n : ℕ) (hn : 0<n) : PrimRoot (root n) n := by
  have nz : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  intro k
  change (root n)^k=1 ↔ n∣k
  refine ⟨fun h=>?_,fun ⟨q,h⟩=>by
    rw [h,_root_.pow_mul,root_eq,←exp_nat_mul,mul_div_cancel₀ _ nz,exp_two_pi_mul_I,one_pow]⟩
  rw [root_eq n,←exp_nat_mul,exp_eq_one_iff] at h
  obtain ⟨j,hj⟩:=h
  apply Int.natCast_dvd_natCast.mp
  refine ⟨j,Int.cast_injective (α:=ℂ) ?_⟩
  push_cast
  apply mul_right_cancel₀ (show (2:ℂ)*Real.pi*I≠0 from
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero)
  rw [←mul_div_assoc] at hj
  rw [(div_eq_iff nz).mp hj]
  ring

lemma root_four : root 4 = I := by
  have e : 2 * (Real.pi : ℂ) * I / ((4 : ℕ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * I := by push_cast; ring
  rw [root_eq, e, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

lemma root_factor {n m : ℕ} (hn : 0<n) (hm : m ∣ n) :
    (root n)^(n/m)=root m := by
  obtain ⟨q, rfl⟩ := hm
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun e => by simp [e] at hn
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 fun e => by simp [e] at hn
  rw [Nat.mul_div_cancel_left _ hm0, root_eq, root_eq, ← Complex.exp_nat_mul, Nat.cast_mul,
    mul_div_assoc', mul_comm (q : ℂ), mul_div_mul_right _ _ hq0]

@[reducible] instance : PhaseLaw := ⟨root,root_primitive,root_four,@root_factor⟩
end
end OAI.PowerSaving.Spectral

namespace CheckedTransfer
open OAI.PowerSaving RAM

theorem outputDFT (n : ℕ) (x : Vec n) : NativeTarget.dft n x = dft n x := by
  funext j
  change RAM.Venue.S (fun k => root n ^ (j.val*k) * NativeTarget.atIndex x k) n = _
  rw [RAM.range_sum, Finset.sum_range]
  have atIndex (i : Fin n) : NativeTarget.atIndex x i.val = x i := dite_eq_left i.isLt
  simp only [atIndex, dft]

theorem dft_iff (o : Prog false Ty.w Ty.w) (s : Prog false dftInKind dftOutKind)
    (W : ℕ → ℕ) : NativeTarget.DFTProgram o s W ↔ DFTProgram o s W := by
  unfold NativeTarget.DFTProgram DFTProgram
  simp only [eq_of_heq o.eval_eq, eq_of_heq s.eval_eq, outputDFT]
  rfl

end CheckedTransfer
