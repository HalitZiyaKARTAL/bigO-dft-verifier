/-for comments(credits etc) check texts/ subfolder and credits.lean in it
update: i cleaned stale ones so check #440 or #398 etc for older versions,  i might add some  extra in the pull request comments i am gonna make so checking there could be nice idea
( last edited at logception3 which is O(n·√(∏ₘ₌₁log∘ᵐn)·2^(69·log* n)) puns intended, earlier trees also have lots of easter eggs too)-/



import Submission.HalitZiyaKARTAL_42_ProgramAssemblyAndDFTBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real


namespace NativeTarget
open OAI.PowerSaving RAM ReelKit
open HalitZiyaKARTALNative71.Emit



theorem logception4 [F : Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect] :
    ∃ order solve W, DFTProgram (F:=F) order solve W ∧ SqrtLog69 W := by
  obtain ⟨V,proof,C,hV⟩ := coherentDFT69Clean (F:=F)
  obtain ⟨o,s,W,h,_,paid⟩ := program_of_cost proof
  refine ⟨o,s,W,h,C,fun n hn => ?_⟩
  have hw : W n ≤ V n := paid n (by omega)
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.pow_le_pow_left hw 2)) (hV n hn)

end NativeTarget

namespace NativeTarget
open Pro9.B10.Q64 HalitZiyaKARTALNative71 HalitZiyaKARTALNative71.Emit



def ZeroPlus (W : Nat → Nat) : Prop :=
  ∀ q : Nat, 0 < q → ∃ B T : Nat, ∀ n : Nat, T ≤ n →
    W n ^ (2*q) ≤ B * (n^2 * n.log2)^q * n.log2.log2^2

theorem zeroPlus_of_logception4 {W : Nat → Nat} (hw : SqrtLog69 W) : ZeroPlus W := by
  obtain ⟨C,c⟩ := hw
  intro q _
  obtain ⟨T,s⟩ := Flat.slowLogLog (69*(2*q))
  refine ⟨(C^2*2)^q, T+2, fun n hn => ?_⟩
  have n2 : 2 ≤ n := by omega
  have lg : 1 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr n2
  have l : n ≤ 2^(n.log2+1) := Nat.le_of_lt Nat.lt_log2_self
  have sq : W n^2 ≤ (n.log2+1)*(C*n*2^(69*Rate.star n))^2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [Nat.pow_mul]
    exact Nat.le_trans (c n n2) (Nat.pow_le_pow_left l _)
  have k : W n^2 ≤ (C^2*2*(n^2*n.log2))*(2^(69*Iterated.star n))^2 := by
    rw [starEq] at sq
    apply Nat.le_trans sq
    apply Nat.le_trans (Nat.mul_le_mul_right _ (show n.log2+1 ≤ 2*n.log2 by omega))
    rw [Nat.mul_pow, Nat.mul_pow]
    exact Nat.le_of_eq (by ac_rfl)
  have y : 2^(69*(2*q)*Iterated.star n) ≤ n.log2.log2 := s (show T ≤ n by omega)
  rw [Nat.pow_mul]
  apply Nat.le_trans (Nat.pow_le_pow_left k q)
  rw [Nat.mul_pow, Nat.mul_pow (C^2 * 2), ← Nat.pow_mul, ← Nat.pow_mul,
    Nat.mul_right_comm 69]
  exact Nat.mul_le_mul_left _ (Nat.le_trans y (Nat.le_self_pow (by decide) _))

open OAI.PowerSaving RAM ReelKit

theorem logception4_with_zeroPlus [F : Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect] :
    ∃ order solve W, DFTProgram (F:=F) order solve W ∧ SqrtLog69 W ∧ ZeroPlus W := by
  obtain ⟨o,s,W,h,bound⟩ := logception4 (F:=F)
  exact ⟨o,s,W,h,bound,zeroPlus_of_logception4 bound⟩

end NativeTarget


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
@[simp] theorem quarter_I : Quarter.I = Complex.I := rfl
namespace ShearWitness
open Complex
noncomputable section
def shearT (z : ℂ) := 1 + z * starRingEnd ℂ z
def shearB (z : ℂ) := I * shearT z + z
theorem shear_factors_ne (z:ℂ) :
    let b:=shearB z; let t:=shearT z; let x:=b*t
    x*(b+I*t)≠0 ∧ x*((b+t)*(b-t))≠0 := by
  have t : (shearT z).re=1+normSq z := by simp [shearT,mul_conj]
  have ti : (shearT z).im=0 := by simp [shearT,mul_conj]
  have u : 0<(shearT z).re := by rw [t]; linarith [normSq_nonneg z]
  have h : 0<(shearB z).im := by
    simp [shearB,t,normSq_apply]
    nlinarith [sq_nonneg z.re,sq_nonneg (z.im+1/2)]
  have nz : ∀ x:ℂ,0<x.im→x≠0:=fun x e p=>by simp [p] at e
  have a:=mul_ne_zero (nz _ h) (show shearT z≠0 from fun e=>by simp [e] at u)
  exact ⟨mul_ne_zero a (nz _ (by simp;linarith)),mul_ne_zero a
    (mul_ne_zero (nz _ (by simpa [ti] using h)) (nz _ (by simpa [ti] using h)))⟩

@[reducible] instance : ReelKit.Dual := ⟨starRingEnd ℂ,by
    intro n u hn hu
    refine eq_inv_of_mul_eq_one_right ?_
    have e : Complex.normSq u=1 := (pow_left_inj₀ (Complex.normSq_nonneg _) zero_le_one hn.ne').mp
      (by rw [←map_pow,hu,map_one,one_pow])
    rw [Complex.mul_conj,e,Complex.ofReal_one],shear_factors_ne⟩
end
end ShearWitness
end OAI.PowerSaving
namespace OAI.PowerSaving.ReelKit
instance : Reflect := ⟨map_add (starRingEnd ℂ),map_mul (starRingEnd ℂ)⟩
end OAI.PowerSaving.ReelKit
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
open OAI.PowerSaving RAM Bench Spectral Pro9.B10.LineWalsh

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

namespace NativeTarget
open Filter Asymptotics Real
noncomputable section

private abbrev logN (n : ℕ) : ℝ := Real.log (n : ℝ)
private abbrev logLogN (n : ℕ) : ℝ := Real.log (logN n)
private lemma logN_tendsto : Tendsto logN atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
private lemma logLogN_tendsto : Tendsto logLogN atTop atTop :=
  Real.tendsto_log_atTop.comp logN_tendsto
private lemma log2_min : 2/3 ≤ Real.log (2:ℝ) := by
  have hh := le_log_one_add_of_nonneg (show (0:ℝ)≤1 by norm_num)
  norm_num at *
  exact hh

private theorem lg_bound {n : ℕ} (h : 0 < n) : (n.log2 : ℝ) ≤ 2 * Real.log n := by
  have z : (2 : ℝ)^n.log2 ≤ n := by exact_mod_cast Nat.log2_self_le h.ne'
  have h' := Real.log_le_log (by positivity) z
  rw [Real.log_pow] at h'
  linarith [mul_le_mul_of_nonneg_left log2_min (Nat.cast_nonneg (α:=ℝ) n.log2)]

set_option maxHeartbeats 800000 in


theorem toBoard {W : ℕ → ℕ} (hW : ZeroPlus W) :
    ∀ e : ℝ, 0 < e →
      (fun n : ℕ => (W n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
          Real.log (Real.log (n : ℝ)) ^ e) := by
  intro ε hε
  change (fun n : ℕ => (W n : ℝ)) =O[atTop]
    (fun n : ℕ => (n : ℝ) * √(logN n) * logLogN n ^ ε)
  obtain ⟨q,hq⟩ := exists_nat_gt (1/ε)
  have hq' : 0 < q := by exact_mod_cast (lt_trans (show (0:ℝ)<1/ε by positivity) hq)
  have hqε : 1 < (q:ℝ)*ε := (div_lt_iff₀ hε).mp hq
  obtain ⟨B,T,h⟩ := hW q hq'
  let C := (B:ℝ) + 1
  have hC : 1 ≤ C := by unfold C; simp
  apply IsBigO.of_bound (C * √2 * (4:ℝ)^ε)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop 2,
    logN_tendsto.eventually_gt_atTop 0,logLogN_tendsto.eventually_ge_atTop 1,
    logLogN_tendsto.eventually_ge_atTop (Real.log 2)] with n hn hn2 h1 h2 hh
  have h2' : 0 < logLogN n := lt_of_lt_of_le zero_lt_one h2
  have x : (n.log2:ℝ) ≤ 2 * logN n := lg_bound (by omega)
  have p : 0 < n.log2 := (Nat.le_log2 (by omega)).mpr hn2
  have y : (n.log2.log2:ℝ) ≤ 4 * logLogN n := by
    apply (lg_bound p).trans
    have k := Real.log_le_log (by positivity) x
    rw [Real.log_mul (by norm_num) h1.ne'] at k
    change _ ≤ _ + logLogN n at k
    linarith
  have z : (n.log2.log2:ℝ)^(2 : ℕ) ≤ ((4*logLogN n)^ε)^(2*q) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) y _).trans
    rw [← Real.rpow_natCast,← Real.rpow_mul_natCast (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    push_cast
    linarith only [hqε]
  have bc : (B:ℝ) ≤ C^(2*q) := by
    calc
      _ ≤ C := by unfold C; linarith
      _ = C^1 := by rw [pow_one]
      _ ≤ _ := pow_le_pow_right₀ hC (by omega)
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  apply le_of_pow_le_pow_left₀ (n:=2*q) (by omega) (by unfold C; positivity)
  have hn' : (W n:ℝ)^(2*q) ≤ (B:ℝ)*((n:ℝ)^2*n.log2)^q*n.log2.log2^(2 : ℕ) := by
    exact_mod_cast h n hn
  calc
    _ ≤ _ := hn'
    _ ≤ C^(2*q)*((n:ℝ)^2*(2*logN n))^q*((4*logLogN n)^ε)^(2*q) := by
      gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) h2'.le]
      have eq : (n:ℝ)^2*(2*logN n) = ((n:ℝ)*√2*√(logN n))^2 := by
        rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt h1.le]
        ring
      rw [eq, ← pow_mul, ← mul_pow, ← mul_pow]
      congr 1
      ring

end
end NativeTarget

open OAI.PowerSaving Filter Asymptotics




theorem Race.logception4 :
    ∃ order solve W, DFTProgram order solve W ∧
      ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n →
        2 ^ (W n ^ 2) ≤ n ^ ((C * n * 2^(69 * Rate.star n)) ^ 2) := by
  obtain ⟨o,s,W,h,price⟩ := NativeTarget.logception4 (F := RAM.complexVenue)
  exact ⟨o,s,W,(CheckedTransfer.dft_iff o s W).mp h,price⟩


theorem Race.bound :
    ∃ order solve W, DFTProgram order solve W ∧
      ∀ e : ℝ, 0 < e →
        (fun n : ℕ => (W n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
            Real.log (Real.log (n : ℝ)) ^ ((0 : ℝ) / 1 + e)) := by
  obtain ⟨o,s,W,h,price⟩ := Race.logception4
  refine ⟨o,s,W,h,?_⟩
  simpa only [zero_div, zero_add] using
    NativeTarget.toBoard (NativeTarget.zeroPlus_of_logception4 (W:=W) price)

#print axioms Race.logception4
#print axioms Race.bound





theorem Race.loglogpow :
    ∃ order solve W, DFTProgram order solve W ∧
      ∀ K : ℝ, 0 < K →
        (fun n : ℕ => (W n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
            Real.log (Real.log (n : ℝ)) ^ K) := by
  simpa only [zero_div, zero_add] using Race.bound


theorem Race.loglogpowPlus :
    ∃ order solve W, DFTProgram order solve W ∧
      ∀ K : ℝ, 0 ≤ K → ∀ e : ℝ, 0 < e →
        (fun n : ℕ => (W n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
            Real.log (Real.log (n : ℝ)) ^ (K + e)) := by
  obtain ⟨o,s,W,h,price⟩ := Race.loglogpow
  exact ⟨o,s,W,h,fun K hK e he => price (K+e) (add_pos_of_nonneg_of_pos hK he)⟩


theorem Race.sqrtloglog :
    ∃ order solve W, DFTProgram order solve W ∧
      ∀ C : ℝ, 0 < C →
        (fun n : ℕ => (W n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
            Real.exp (C * Real.sqrt (Real.log (Real.log (n : ℝ))))) := by
  obtain ⟨o,s,W,h,price⟩ := Race.loglogpow
  refine ⟨o,s,W,h,fun C hC => (price (1/2) (by norm_num)).trans ?_⟩
  apply IsBigO.of_bound (1/C)
  filter_upwards with n
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity), mul_left_comm (1/C)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hC, mul_comm]
  exact le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _)


theorem Race.powerSaving :
    ∃ order solve W, DFTProgram order solve W ∧
      ∀ d : ℝ, d < 1/2 →
        (fun n : ℕ => (W n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ) ^ (1 - d)) := by
  obtain ⟨o,s,W,h,price⟩ := Race.loglogpow
  refine ⟨o,s,W,h,fun d hd => (price (1/2-d) (sub_pos.mpr hd)).trans ?_⟩
  apply IsBigO.of_bound 1
  filter_upwards [NativeTarget.logN_tendsto.eventually_gt_atTop 0,
    NativeTarget.logLogN_tendsto.eventually_ge_atTop 0] with n hn hhn
  change 0 < Real.log (n : ℝ) at hn
  change 0 ≤ Real.log (Real.log (n : ℝ)) at hhn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    one_mul, mul_assoc, Real.sqrt_eq_rpow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hlog : Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
    (Real.log_le_sub_one_of_pos hn).trans (sub_le_self _ zero_le_one)
  apply (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hhn hlog (sub_pos.mpr hd).le) (by positivity)).trans
  rw [← Real.rpow_add hn, show (1:ℝ)/2 + (1/2 - d) = 1 - d by ring]

#print axioms Race.loglogpow
#print axioms Race.loglogpowPlus
#print axioms Race.sqrtloglog
#print axioms Race.powerSaving
