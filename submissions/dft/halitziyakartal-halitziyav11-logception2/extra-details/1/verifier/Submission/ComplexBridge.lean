import Submission.NativeTarget
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/- Native Logception2 transfer for Big O Speedrun #441.
   Halit Ziya KARTAL, with AI assistance. Adapted from the Logception2 review kit and
   OpenAI's UniformFourier233. See ../../../../Submission/texts/ for credits and the Apache 2.0 license.

   This module depends on the native contract and its model, without importing
   Submission. The transfer theorems accept any proof of the corresponding
   contract. Equality of the two scored predicates below is at the complex instance.
   The implication from the universally quantified native theorem goes one way. -/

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

def conv (n : ℕ) (x y : Vec n) : Vec (2*n-1) :=
  fun k => ∑ r : Fin n, ∑ s : Fin n, if r.val+s.val=k.val then x r*y s else 0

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

abbrev convInKind := p w (p sc (p (a (c Paint.left)) (a (c Paint.right))))
abbrev convOutKind := a (c Paint.both)

def ConvProgram (order : Prog false w w) (solve : Prog true convInKind convOutKind)
    (W : ℕ → ℕ) : Prop :=
  ∃ cBound : ℕ, ∀ n : ℕ, 0<n →
    let cap := (n+2)^cBound
    let d := run order n
    W n + 10*(n+2) ≤ cap ∧ d.peak ≤ cap ∧ d.valid ∧
    0 < d.val ∧ d.val < 1024*(2*n-1)^3 ∧ d.val ≤ cap ∧
    ∀ x y : Vec n,
      let result := run solve (n, root d.val, (⟨n,x⟩ : Tape ℂ),(⟨n,y⟩ : Tape ℂ))
      result.valid ∧ result.peak ≤ cap ∧ d.work+1+result.work ≤ W n ∧
      result.val = (⟨2*n-1, conv n x y⟩ : Tape ℂ)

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
def extendLine {n : ℕ} (x : Vec n) : Line := fun i => if h : i<n then x ⟨i,h⟩ else 0

lemma front_exact {n : ℕ} (x : Vec n) : front n (extendLine x) = x :=
  funext fun i => dite_eq_left i.isLt

lemma dft_front (n : ℕ) (x : Line) :
    dft n (front n x) = front n (freq n (signedRoot false n) x) :=
  funext fun j => (Fin.sum_univ_eq_sum_range (fun k => root n ^ (j.val * k) * x k) n).trans (RAM.range_sum ..).symm


end
end OAI.PowerSaving.Spectral

namespace OAI.PowerSaving
open RAM Bench Modulus ReelKit Filter Asymptotics Real
noncomputable section
namespace Timing
abbrev logN (n : ℕ) : ℝ := log (n:ℝ)
abbrev logLogN (n : ℕ) : ℝ := log (logN n)
lemma logN_tendsto : Tendsto logN atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
lemma logLogN_tendsto : Tendsto logLogN atTop atTop := Real.tendsto_log_atTop.comp logN_tendsto
lemma log2_min : 2/3 ≤ log (2:ℝ) := by
  have hh := le_log_one_add_of_nonneg (show (0:ℝ)≤1 by norm_num)
  norm_num at *
  exact hh
end Timing
end
end OAI.PowerSaving

namespace Pro9.B10.LineWalsh
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Timing Filter Asymptotics Real
noncomputable section
set_option maxHeartbeats 800000

def OnePlus (W:ℕ→ℕ) : Prop :=
  ∀ ε:ℝ, 0<ε → (fun n => (W n:ℝ)) =O[atTop]
    (fun n:ℕ => (n:ℝ)*√(logN n)*(logLogN n)^((1:ℝ)/1+ε))

end
end Pro9.B10.LineWalsh

namespace CheckedTransfer
open OAI.PowerSaving RAM Bench Spectral Pro9.B10.LineWalsh

theorem outputDFT (n : ℕ) (x : Vec n) : NativeTarget.dft n x = dft n x := by
  have e := (dft_front n (extendLine x)).symm
  rw [front_exact] at e
  exact e

theorem outputConv (n : ℕ) (x y : Vec n) : NativeTarget.conv n x y = conv n x y := by
  funext j
  change RAM.Venue.S (fun k => RAM.Venue.S (fun l =>
    if k+l = j.val then extendLine x k * extendLine y l else 0) n) n = _
  have atIndex (z : Vec n) (i : Fin n) : extendLine z i.val = z i :=
    congrFun (front_exact z) i
  simp only [conv, RAM.range_sum, Finset.sum_range, atIndex]

theorem dft_iff (o : Prog false Ty.w Ty.w) (s : Prog false dftInKind dftOutKind)
    (W : ℕ → ℕ) : NativeTarget.DFTProgram o s W ↔ DFTProgram o s W := by
  unfold NativeTarget.DFTProgram DFTProgram
  simp only [eq_of_heq o.eval_eq, eq_of_heq s.eval_eq, outputDFT]
  rfl

theorem conv_iff (o : Prog false Ty.w Ty.w) (s : Prog true convInKind convOutKind)
    (W : ℕ → ℕ) : NativeTarget.ConvProgram o s W ↔ ConvProgram o s W := by
  unfold NativeTarget.ConvProgram ConvProgram
  simp only [eq_of_heq o.eval_eq, eq_of_heq s.eval_eq, outputConv]
  rfl

end CheckedTransfer

namespace NativeTarget
open Filter Asymptotics Real OAI.PowerSaving.Timing

private theorem lg_bound {n : ℕ} (h : 0 < n) : (n.log2 : ℝ) ≤ 2 * Real.log n := by
  have z : (2 : ℝ)^n.log2 ≤ n := by exact_mod_cast Nat.log2_self_le h.ne'
  have h' := Real.log_le_log (by positivity) z
  rw [Real.log_pow] at h'
  linarith [mul_le_mul_of_nonneg_left log2_min (Nat.cast_nonneg (α:=ℝ) n.log2)]

set_option maxHeartbeats 800000 in
/-- The rational integer-power family yields the verifier's full epsilon family
    for the very same work function. -/
theorem toBoard {W : ℕ → ℕ} (hW : OnePlus W) : Pro9.B10.LineWalsh.OnePlus W := by
  intro ε hε
  obtain ⟨q,hq⟩ := exists_nat_gt (1/ε)
  have hq' : 0 < q := by exact_mod_cast (lt_trans (show (0:ℝ)<1/ε by positivity) hq)
  have hqε : 1 < (q:ℝ)*ε := (div_lt_iff₀ hε).mp hq
  obtain ⟨B,T,h⟩ := hW q hq'
  let C := (B:ℝ) + 1
  have hC : 1 ≤ C := by unfold C; simp
  apply IsBigO.of_bound (C * √2 * (4:ℝ)^(1+ε))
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
  have z : (n.log2.log2:ℝ)^(2*q+2) ≤ ((4*logLogN n)^(1+ε))^(2*q) := by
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
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),div_one]
  apply le_of_pow_le_pow_left₀ (n:=2*q) (by omega) (by unfold C; positivity)
  have hn' : (W n:ℝ)^(2*q) ≤ (B:ℝ)*((n:ℝ)^2*n.log2)^q*n.log2.log2^(2*q+2) := by
    exact_mod_cast h n hn
  calc
    _ ≤ _ := hn'
    _ ≤ C^(2*q)*((n:ℝ)^2*(2*logN n))^q*((4*logLogN n)^(1+ε))^(2*q) := by
      gcongr
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) h2'.le]
      have eq : (n:ℝ)^2*(2*logN n) = ((n:ℝ)*√2*√(logN n))^2 := by
        rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt h1.le]
        ring
      rw [eq, ← pow_mul, ← mul_pow, ← mul_pow]
      congr 1
      ring
end NativeTarget

namespace NativeTarget
open Filter Asymptotics Real OAI.PowerSaving.Timing

private theorem log_upper {m : ℕ} (hm : 2 ≤ m) :
    Real.log (m:ℝ) ≤ 2 * (m.log2:ℝ) := by
  have a : (m:ℝ) < 2^(m.log2+1) := by exact_mod_cast Nat.lt_log2_self
  have b := Real.log_le_log (by positivity) a.le
  rw [Real.log_pow] at b
  push_cast at b
  have c : (1:ℝ) ≤ m.log2 := by
    exact_mod_cast (show 1 ≤ m.log2 from (Nat.le_log2 (by omega)).mpr hm)
  have d : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith [mul_le_mul_of_nonneg_left d (show 0 ≤ (m.log2:ℝ)+1 by positivity)]

set_option maxHeartbeats 800000 in
/-- Specializing the real family to epsilon = 1/q gives the integer-power
    bound for every positive q without changing the work function. -/
theorem ofBoard {W : ℕ → ℕ} (hW : Pro9.B10.LineWalsh.OnePlus W) : OnePlus W := by
  intro q hq
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  obtain ⟨C,hC,h⟩ := (hW (1/q) (by positivity)).exists_pos
  obtain ⟨B,hB⟩ := exists_nat_gt (C^(2*q) * 2^q * 3^(2*q+2))
  obtain ⟨T,hT⟩ := eventually_atTop.1 (h.bound.and ((eventually_ge_atTop 4).and
    ((logN_tendsto.eventually_gt_atTop 0).and (logLogN_tendsto.eventually_gt_atTop 0))))
  refine ⟨B,T,fun n hn => ?_⟩
  obtain ⟨g,h4,h1,h2⟩ := hT n hn
  have x : logN n ≤ 2 * (n.log2:ℝ) := log_upper (by omega)
  have j : 2 ≤ n.log2 := (Nat.le_log2 (by omega)).mpr h4
  have y : logLogN n ≤ 3 * (n.log2.log2:ℝ) := by
    have k := Real.log_le_log h1 x
    rw [Real.log_mul (by norm_num) (by positivity)] at k
    have p : (1:ℝ) ≤ n.log2.log2 := by
      exact_mod_cast (show 1 ≤ n.log2.log2 from (Nat.le_log2 (by omega)).mpr j)
    unfold logLogN
    linarith [log_upper j, Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),div_one] at g
  have z : (logLogN n ^ ((1:ℝ)+1/q))^(2*q) = (logLogN n)^(2*q+2) := by
    rw [← Real.rpow_mul_natCast h2.le, ← Real.rpow_natCast (logLogN n) (2*q+2)]
    congr 1
    push_cast
    field_simp
  have u := pow_le_pow_left₀ (by positivity) g (2*q)
  rw [mul_pow,mul_pow,z,pow_mul ((n:ℝ)*√(logN n)) 2 q,mul_pow _,Real.sq_sqrt h1.le] at u
  have v : (W n:ℝ)^(2*q) ≤ (B:ℝ)*((n:ℝ)^2*n.log2)^q*n.log2.log2^(2*q+2) := by
    calc
      _ ≤ _ := u
      _ ≤ C^(2*q) * (((n:ℝ)^2 * (2*n.log2))^q * (3*n.log2.log2)^(2*q+2)) := by gcongr
      _ = (C^(2*q) * 2^q * 3^(2*q+2))*((n:ℝ)^2*n.log2)^q*n.log2.log2^(2*q+2) := by
        simp only [mul_pow]
        ring
      _ ≤ _ := by gcongr
  exact_mod_cast v

theorem onePlus_iff (W : ℕ → ℕ) : OnePlus W ↔ Pro9.B10.LineWalsh.OnePlus W :=
  ⟨toBoard,ofBoard⟩
end NativeTarget

namespace CheckedTransfer
open OAI.PowerSaving Pro9.B10.LineWalsh Filter Asymptotics

/-- At the concrete complex instance, the same programs and price satisfy both targets. -/
theorem dft_target_eq :
    (∃ order solve W, NativeTarget.DFTProgram order solve W ∧ NativeTarget.OnePlus W) =
    (∃ order solve W, DFTProgram order solve W ∧
      ∀ e : ℝ, 0 < e →
        (fun n : ℕ => (W n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
            Real.log (Real.log (n : ℝ)) ^ ((1 : ℝ) / 1 + e))) := by
  apply propext
  exact exists_congr fun o => exists_congr fun s => exists_congr fun W =>
    and_congr (dft_iff o s W) (NativeTarget.onePlus_iff W)

/-- Instantiate the abstract laws at the official complex roots. All three
    witnesses pass through unchanged. No particular solution is used here. -/
theorem nativeGoal (h : NativeTarget.Claim) :
    ∃ order solve W, DFTProgram order solve W ∧
      ∀ e : ℝ, 0 < e →
        (fun n : ℕ => (W n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
            Real.log (Real.log (n : ℝ)) ^ ((1 : ℝ) / 1 + e)) := by
  exact dft_target_eq.mp (h (F := RAM.complexVenue))

end CheckedTransfer

/- The board score above uses only Claim. For an explicit Logception2
   certificate, transfer the stopped integer estimate for any work function. -/
namespace Pro9.B10.LineWalsh
open Filter Asymptotics Real Pro9.B10.Q64 OAI.PowerSaving.RAM.Bench
noncomputable section
set_option maxHeartbeats 850000
namespace Receipt
private def fourth (n:Nat) := n.log2.log2.log2.log2
private theorem ladder : Grows fourth :=
  ((log_growth.next log_growth).next log_growth).next log_growth
def logTwo (x:ℝ):=log x/log 2
def tower : ℕ→ℕ→ℝ
| 0,n=>n
| k+1,n=>logTwo (tower k n)
def Paid (W:ℕ→ℕ) (r:ℕ→ℝ) :=
 (fun n=>(W n:ℝ)) =O[atTop] (fun n:ℕ=>(n:ℝ)*√(tower 1 n)*tower 2 n*r n)

def step (x : ℝ) : ℝ := if 1 < x then logTwo x else 0

def series (x : ℝ) : ℝ := ∑' i : ℕ, step^[i] x

private theorem step_nonneg (x : ℝ) : 0 ≤ step x := by
  unfold step logTwo
  split
  · next h => exact div_nonneg (Real.log_nonneg h.le) (Real.log_nonneg (by norm_num))
  · exact le_rfl

private theorem step_bound {x : ℝ} (hx : 0 ≤ x) : x + 8 * step x ≤ 8 * x := by
  by_cases h : 1 < x
  · have d : 4 ≤ 7 * Real.log 2 := by
      linarith only [OAI.PowerSaving.Timing.log2_min]
    have a := Real.log_le_sub_one_of_pos (show 0 < x/2 by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at a
    have b := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    suffices step x ≤ 7*x/8 by linarith
    rw [step, ite_eq_left h, logTwo, div_le_iff₀ (Real.log_pos (by norm_num))]
    linarith only [a, b, mul_le_mul_of_nonneg_left d hx]
  · rw [step, ite_eq_right h]
    linarith

private theorem terms {x : ℝ} (hx : 0 ≤ x) (i : ℕ) : 0 ≤ step^[i] x := by
  cases i with
  | zero => exact hx
  | succ i => rw [Function.iterate_succ_apply']; exact step_nonneg _

private theorem seriesSummable {x : ℝ} (hx : 0 ≤ x) : Summable fun i : ℕ => step^[i] x := by
  have partialSum (k : ℕ) : (∑ i ∈ Finset.range k, step^[i] x) ≤ 8*x := by
    induction k generalizing x with
    | zero => simp [hx]
    | succ k ih =>
      rw [Finset.sum_range_succ', Function.iterate_zero_apply]
      simp only [Function.iterate_succ_apply]
      linarith only [ih (step_nonneg x), step_bound hx]
  exact summable_of_sum_range_le (terms hx) partialSum

theorem le_series {x : ℝ} (hx : 0 ≤ x) : x ≤ series x :=
  (seriesSummable hx).le_tsum 0 (fun i _ => terms hx i)

theorem series_step {x : ℝ} (hx : 1 ≤ x) : series x = x + series (logTwo x) := by
  have e : step x = logTwo x := by
    rcases hx.eq_or_lt with rfl | h
    · simp [step, logTwo]
    · exact ite_eq_left h
  simpa only [series, Function.iterate_succ_apply, Function.iterate_zero_apply, e] using
    (seriesSummable (zero_le_one.trans hx)).tsum_eq_zero_add

def seriesFactor (n:ℕ) : ℝ := (tower 3 n) ^ (series (tower 4 n))
private structure Grid (n:ℕ) : Prop where
 j:(n.log2:ℝ)≤tower 1 n
 k:(n.log2.log2:ℝ)≤tower 2 n
 z:(n.log2.log2.log2:ℝ)≤tower 3 n
 v:(fourth n:ℝ)≤tower 4 n
 p:1≤tower 3 n
private theorem rise {k:ℕ} {x:ℝ} (p:0<k) (h:(k:ℝ)≤x) :
    (k.log2:ℝ)≤logTwo x:=by
 have z:(2:ℝ)^k.log2≤(k:ℝ):=by exact_mod_cast Nat.log2_self_le p.ne'
 have u:=Real.log_le_log (by positivity) (z.trans h)
 rw [Real.log_pow] at u
 exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr u

/-- Include the first term at most one in both stopping conventions. -/
theorem stopped_le_series (v : ℕ) {x : ℝ} (h : (v:ℝ) ≤ x) :
    (stopped v:ℝ) ≤ series x := by
  induction v using Nat.strong_induction_on generalizing x with
  | h v ih =>
    rw [stopped]
    split
    · exact h.trans (le_series ((Nat.cast_nonneg _).trans h))
    · next hv =>
      have p : 0 < v := by omega
      have hx : 1 ≤ x := le_trans (by exact_mod_cast p) h
      rw [Nat.cast_add, series_step hx]
      exact add_le_add h (ih v.log2 ((Nat.log2_lt p.ne').mpr Nat.lt_two_pow_self) (rise p h))

private theorem enough : ∀ᶠ n in atTop, Grid n:=by
 obtain ⟨B,h⟩:=ladder 1
 filter_upwards [eventually_ge_atTop B] with n hn
 have drop (k:ℕ) (h:0<k.log2):0<k:=Nat.pos_of_ne_zero (by rintro rfl; contradiction)
 have p:0<fourth n:=h hn
 have u:=drop _ p
 have v:=drop _ u
 have w:=drop _ v
 have j:(n.log2:ℝ)≤tower 1 n:=rise (drop _ w) le_rfl
 have k:(n.log2.log2:ℝ)≤tower 2 n:=rise w j
 have z:(n.log2.log2.log2:ℝ)≤tower 3 n:=rise v k
 have x:(fourth n:ℝ)≤tower 4 n:=rise u z
 exact ⟨j,k,z,x,le_trans (by exact_mod_cast u) z⟩

theorem ceiling {W : ℕ → ℕ} (hw : NativeTarget.Stopped W) : Paid W seriesFactor := by
 obtain ⟨B,U,h⟩ := hw
 refine IsBigO.of_bound (Real.sqrt (B:ℝ)) ?_
 filter_upwards [eventually_ge_atTop U,enough] with n hn g
 have h1:=le_trans (Nat.cast_nonneg _) g.j
 have h2:0≤tower 2 n:=le_trans (Nat.cast_nonneg _) g.k
 have hs:0≤seriesFactor n:=Real.rpow_nonneg (le_trans zero_le_one g.p) _
 have ht:0≤(n:ℝ)*√(tower 1 n)*tower 2 n*seriesFactor n :=
   mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) h2) hs
 have r : (NativeTarget.allowance n:ℝ) ≤ (tower 2 n)^2 * (seriesFactor n)^2 := by
   unfold NativeTarget.allowance
   push_cast
   apply mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) g.k 2) _ (by positivity) (sq_nonneg _)
   unfold seriesFactor
   apply (pow_le_pow_left₀ (Nat.cast_nonneg _) g.z _).trans
   rw [← Real.rpow_mul_natCast (zero_le_one.trans g.p), ← Real.rpow_natCast]
   apply Real.rpow_le_rpow_of_exponent_le g.p
   push_cast
   rw [mul_comm (2:ℝ)]
   exact mul_le_mul_of_nonneg_right (stopped_le_series _ g.v) (by norm_num)
 rw [Real.norm_of_nonneg (Nat.cast_nonneg _),Real.norm_of_nonneg ht]
 apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) ht)
 rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,mul_pow,mul_pow,Real.sq_sqrt h1]
 rw [← Nat.cast_pow]
 apply (Nat.cast_le.mpr (h n hn)).trans
 push_cast
 calc
   _ ≤ (B:ℝ)*(n:ℝ)^2*tower 1 n*((tower 2 n)^2*(seriesFactor n)^2):=by
     have:=g.j
     gcongr
   _ = _:=by ring

end Receipt
open Receipt
def SeriesBound (W : ℕ → ℕ) : Prop :=
  let b := fun x : ℝ => Real.log x / Real.log 2
  let step := fun x : ℝ => if 1 < x then b x else 0
  let rate := fun n : ℕ =>
    (n : ℝ) * Real.sqrt (b (n:ℝ)) * b^[2] (n:ℝ) *
      (b^[3] (n:ℝ)) ^ (∑' i : ℕ, step^[i] (b^[4] (n:ℝ)))
  (fun n : ℕ => (W n:ℝ)) =O[atTop] rate

theorem toSeries {W : ℕ → ℕ} (hw : NativeTarget.Stopped W) : SeriesBound W :=
  Receipt.ceiling hw
end
end Pro9.B10.LineWalsh

namespace CheckedTransfer
open OAI.PowerSaving Pro9.B10.LineWalsh

theorem seriesGoal (h : NativeTarget.SeriesPair) :
    (∃ order solve W, DFTProgram order solve W ∧ SeriesBound W ∧ OnePlus W) ∧
    (∃ order solve W, ConvProgram order solve W ∧ SeriesBound W ∧ OnePlus W) := by
  obtain ⟨⟨o,s,W,d,u,v⟩,⟨p,t,V,c,x,y⟩⟩ := h (F := RAM.complexVenue)
  exact ⟨⟨o,s,W,(dft_iff o s W).mp d,toSeries u,NativeTarget.toBoard v⟩,
         ⟨p,t,V,(conv_iff p t V).mp c,toSeries x,NativeTarget.toBoard y⟩⟩

end CheckedTransfer
