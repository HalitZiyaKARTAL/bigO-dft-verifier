/-for comments(credits etc) check texts/ folder and for Submission.lean comments check submission_comments.lean-/
/-when mentioning me in papers etc use my full name "Halit Ziya KARTAL"   using just surname feels ambiguous and hard to see where i was mentioned since its a relatively common surname-/
import Submission.Q64Install
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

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
namespace OAI.PowerSaving.RAM.Bench
noncomputable section
open RAM Ty ReelKit AxisTensor Spectral Modulus
open Finset
lemma freq_pad_conv {n : ℕ} (x y : Line) :
    Tape.tab (2*n-1) (linearCoeff n x y) = ⟨2*n-1,conv n (front n x) (front n y)⟩ := by
  refine congrArg (Tape.mk _) (funext fun k => ?_)
  simp only [linearCoeff,range_sum,Finset.sum_range]
  rfl
end
end OAI.PowerSaving.RAM.Bench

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

lemma log_pow_le_rpow {v : ℕ→ℝ} (h : Tendsto v atTop atTop) (d : ℕ) {p c : ℝ} (hp : 0<p) (hc : 0<c) :
    ∀ᶠ n in atTop, log (v n)^d ≤ c*v n^p := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop (d:ℝ) hp).comp_tendsto h).def hc,
    h.eventually_ge_atTop 1] with n hn he
  rwa [Function.comp_apply, Function.comp_apply, rpow_natCast, Real.norm_of_nonneg (pow_nonneg
    (Real.log_nonneg he) _), Real.norm_of_nonneg (rpow_nonneg (by linarith) _)] at hn
end Timing
end
end OAI.PowerSaving

namespace Pro9.B10.LineWalsh
open Filter Asymptotics Real Pro9.B10.Q64 OAI.PowerSaving.RAM.Bench
noncomputable section
set_option maxHeartbeats 850000
namespace Receipt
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

theorem series_tail {x : ℝ} {i : ℕ} (h : 8*x ≤ (i:ℝ)) : step^[i+1] x = 0 := by
  induction i generalizing x with
  | zero =>
    rw [Function.iterate_one, step, ite_eq_right (by push_cast at h; linarith)]
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    by_cases hx : 1 < x
    · push_cast at h
      linarith only [h, hx, step_bound (x:=x) (by linarith)]
    · rw [step, ite_eq_right hx, mul_zero]
      exact Nat.cast_nonneg _

theorem series_eq {x : ℝ} {N : ℕ} (h : 8*x ≤ (N:ℝ)) :
    series x = ∑ i ∈ Finset.range (N+1), step^[i] x := by
  apply tsum_eq_sum
  intro i hi
  have p : N+1 ≤ i := le_of_not_gt (fun e => hi (Finset.mem_range.mpr e))
  cases i with
  | zero => omega
  | succ i => exact series_tail (h.trans (by exact_mod_cast Nat.le_of_succ_le_succ p))

theorem le_series {x : ℝ} (hx : 0 ≤ x) : x ≤ series x := by
  obtain ⟨N,hN⟩ := exists_nat_gt (8*x)
  rw [series_eq hN.le]
  refine Finset.single_le_sum (f:=fun i : ℕ => step^[i] x) ?_
    (Finset.mem_range.mpr (Nat.zero_lt_succ N))
  rintro (_|i) _
  · exact hx
  · rw [Function.iterate_succ_apply']
    exact step_nonneg _

theorem series_step {x : ℝ} (hx : 1 ≤ x) :
    series x = x + series (logTwo x) := by
  have e : step x = logTwo x := by
    rcases hx.eq_or_lt with rfl | h
    · simp [step, logTwo]
    · exact ite_eq_left h
  obtain ⟨N,hN⟩ := exists_nat_gt (8*x)
  have ha : 8*x ≤ ((N+1:ℕ):ℝ) := by push_cast; linarith
  have hb : 8*step x ≤ (N:ℝ) := by linarith [step_bound (x:=x) (by linarith)]
  rw [← e, series_eq ha, series_eq hb, Finset.sum_range_succ', add_comm]
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]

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

private def allowance (n : ℕ) : ℕ := ⌊(tower 2 n)^2 * (seriesFactor n)^2⌋₊

private theorem ceiling {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n ∧ f n ≤ 2*n) (a b : CostWitness) :
    Paid ((method price).total a b f) seriesFactor := by
 obtain ⟨T,hT⟩ := eventually_atTop.1 enough
 obtain ⟨N,hN⟩ := ladder 8
 have size (k n : ℕ) (hn : T+N ≤ n) (h : k.log2+1 ≤ n.log2.log2) :
     price k^2*(n.log2.log2.log2+1)^2 ≤ 4*((k+1)*allowance n) := by
   have g := hT n (by omega)
   apply sizeAt h (hN (by omega : N ≤ n))
   apply Nat.le_floor
   push_cast
   apply mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) g.k 2) _ (by positivity) (sq_nonneg _)
   unfold seriesFactor
   apply (pow_le_pow_left₀ (Nat.cast_nonneg _) g.z _).trans
   rw [← Real.rpow_mul_natCast (zero_le_one.trans g.p), ← Real.rpow_natCast]
   apply Real.rpow_le_rpow_of_exponent_le g.p
   push_cast
   rw [mul_comm (2:ℝ)]
   exact mul_le_mul_of_nonneg_right (stopped_le_series _ g.v) (by norm_num)
 obtain ⟨B,U,h⟩ := invoiceFast (R:=allowance) positive increasing ⟨4,T+N,size⟩ hf a b
 refine IsBigO.of_bound (Real.sqrt (B:ℝ)) ?_
 filter_upwards [eventually_ge_atTop U,enough] with n hn g
 have h1:=le_trans (Nat.cast_nonneg _) g.j
 have h2:0≤tower 2 n:=le_trans (Nat.cast_nonneg _) g.k
 have hs:0≤seriesFactor n:=Real.rpow_nonneg (le_trans zero_le_one g.p) _
 have ht:0≤(n:ℝ)*√(tower 1 n)*tower 2 n*seriesFactor n :=
   mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) h2) hs
 have r : (allowance n:ℝ) ≤ (tower 2 n)^2 * (seriesFactor n)^2 :=
   Nat.floor_le (mul_nonneg (sq_nonneg _) (sq_nonneg _))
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
end
end Pro9.B10.LineWalsh

namespace Pro9.B10.LineWalsh
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Bench Timing Filter Asymptotics Real
noncomputable section
set_option maxHeartbeats 800000

def OnePlus (W:ℕ→ℕ) : Prop :=
  ∀ ε:ℝ, 0<ε → (fun n => (W n:ℝ)) =O[atTop]
    (fun n:ℕ => (n:ℝ)*√(logN n)*(logLogN n)^((1:ℝ)/1+ε))

open Receipt
namespace Receipt
theorem series_le {x : ℝ} (hx : 0 ≤ x) : series x ≤ 8*x := by
  have partialSum (k : ℕ) : (∑ i ∈ Finset.range k, step^[i] x) ≤ 8*x := by
    induction k generalizing x with
    | zero => simp [hx]
    | succ k ih =>
      rw [Finset.sum_range_succ', Function.iterate_zero_apply]
      simp only [Function.iterate_succ_apply]
      linarith only [ih (step_nonneg x), step_bound hx]
  obtain ⟨N,hN⟩ := exists_nat_gt (8*x)
  rw [series_eq hN.le]
  exact partialSum (N+1)

end Receipt

theorem toOnePlus {W : ℕ → ℕ} (H : SeriesBound W) : OnePlus W := by
  intro ε he
  apply IsBigO.trans (show Paid W seriesFactor from H)
  apply IsBigO.of_bound (√2 * (3:ℝ)^(1+ε))
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have grow (k : ℕ) : Tendsto (tower k) atTop atTop := by
    induction k with
    | zero => exact tendsto_natCast_atTop_atTop
    | succ k ih => exact Tendsto.atTop_div_const h2 (Real.tendsto_log_atTop.comp ih)
  have small := log_pow_le_rpow (grow 3) 2 (p:=1) (c:=ε*(log 2)^2/8) one_pos (by positivity)
  filter_upwards [small, (grow 3).eventually_ge_atTop 1, (grow 2).eventually_gt_atTop 0,
    logN_tendsto.eventually_gt_atTop 0, logLogN_tendsto.eventually_gt_atTop 0,
    logLogN_tendsto.eventually_ge_atTop (-log (log 2))] with n h hx hy hp hq hh
  have hx' : 0 < tower 3 n := zero_lt_one.trans_le hx
  have h4 : 0 ≤ tower 4 n := div_nonneg (Real.log_nonneg hx) h2.le
  have factor : seriesFactor n ≤ tower 2 n ^ ε := by
    unfold seriesFactor
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_rpow hx', Real.log_rpow hy]
    apply (mul_le_mul_of_nonneg_right (series_le h4) (Real.log_nonneg hx)).trans
    change 8 * (log (tower 3 n) / log 2) * log (tower 3 n) ≤ _
    have e : tower 3 n * log 2 = log (tower 2 n) := div_mul_cancel₀ _ h2.ne'
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ h2, ← e]
    rw [Real.rpow_one] at h
    linarith only [h]
  have a : tower 1 n ≤ 2 * logN n := by
    change logN n / log 2 ≤ _
    rw [div_le_iff₀ h2]
    linarith only [hp, mul_le_mul_of_nonneg_right log2_min hp.le]
  have b : tower 2 n ≤ 3 * logLogN n := by
    change log (logN n / log 2) / log 2 ≤ _
    rw [div_le_iff₀ h2, Real.log_div hp.ne' h2.ne']
    change logLogN n - _ ≤ _
    linarith only [hh, mul_le_mul_of_nonneg_right log2_min hq.le]
  have hs : 0 ≤ seriesFactor n := Real.rpow_nonneg hx'.le _
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), div_one]
  calc
    _ ≤ (n:ℝ) * √(2 * logN n) * (3 * logLogN n) ^ (1+ε) := by
      rw [Real.rpow_add (by positivity : 0 < 3 * logLogN n), Real.rpow_one, ← mul_assoc]
      gcongr
      exact factor.trans (Real.rpow_le_rpow hy.le b he.le)
    _ = _ := by
      rw [Real.sqrt_mul (by norm_num), Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hq.le]
      ring

end
end Pro9.B10.LineWalsh

open OAI.PowerSaving RAM Bench ReelKit Spectral Pro9.B10.LineWalsh Filter Asymptotics

set_option maxHeartbeats 900000 in

theorem Race.series_pair :
    (∃ order solve W, DFTProgram order solve W ∧ SeriesBound W ∧ OnePlus W) ∧
    (∃ order solve W, ConvProgram order solve W ∧ SeriesBound W ∧ OnePlus W) := by
  obtain ⟨d,p⟩ := Submission.pair
  constructor
  · obtain ⟨o,s,a,b,c,hc⟩ := d
    simp only [exec,eq_of_heq o.eval_eq,eq_of_heq s.eval_eq] at hc
    have h : ∀ n:ℕ, n ≤ id n ∧ id n ≤ 2*n := fun n => ⟨le_rfl, by change n ≤ 2*n; omega⟩
    have rate := Receipt.ceiling h a b
    refine ⟨o,s,(method price).total a b id,⟨c,fun n hn => ?_⟩,rate,toOnePlus rate⟩
    obtain ⟨he,h1,h2,h3,h4,h5,h6,h7⟩ := hc n hn
    dsimp only
    rw [he]
    refine ⟨h1,h2,h3,h4,h5.trans_le (Nat.mul_le_mul_right _ (by decide)),h6,fun x=>?_⟩
    rw [←front_exact x,dft_front]
    exact h7 (extendLine x)
  · obtain ⟨o,s,a,b,c,hc⟩ := p
    simp only [exec,eq_of_heq o.eval_eq,eq_of_heq s.eval_eq] at hc
    have h : ∀ n:ℕ, n ≤ convLen n ∧ convLen n ≤ 2*n := fun n => by unfold convLen; omega
    have rate := Receipt.ceiling h a b
    refine ⟨o,s,(method price).total a b convLen,⟨c,fun n hn => ?_⟩,rate,toOnePlus rate⟩
    obtain ⟨he,h1,h2,h3,h4,h5,h6,h7⟩ := hc n hn
    dsimp only
    rw [he]
    refine ⟨h1,h2,h3,h4,h5.trans_le (Nat.mul_le_mul_right _ (by decide)),h6,fun x y=>?_⟩
    rw [←front_exact x,←front_exact y,←freq_pad_conv]
    exact h7 (extendLine x,extendLine y)

theorem Race.one_pair :
    (∃ order solve W, DFTProgram order solve W ∧ OnePlus W) ∧
    (∃ order solve W, ConvProgram order solve W ∧ OnePlus W) := by
  obtain ⟨⟨o,s,W,d,_,h⟩,⟨p,t,V,c,_,k⟩⟩ := Race.series_pair
  exact ⟨⟨o,s,W,d,h⟩,⟨p,t,V,c,k⟩⟩

theorem Race.bound :
    ∃ order solve W, DFTProgram order solve W ∧
      ∀ e : ℝ, 0 < e →
        (fun n : ℕ => (W n : ℝ)) =O[atTop]
          (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) *
            Real.log (Real.log (n : ℝ)) ^ ((1 : ℝ) / 1 + e)) := by
  exact Race.one_pair.1
