prelude
import Submission.HalitZiyaKARTAL_18_ForestAssemblyAndRecursiveCost
import Submission.HalitZiyaKARTAL_22_NativeTemplatesAndCoherentLift




section
namespace EntryClock.Ascent.Global
open Lean.Grind Instance.Copies PhaseClock Shared
variable {K : Type} [CommRing K] (v : Instance K)
set_option maxHeartbeats 700000

theorem activeRank {u : Nat} (lo : 2^(8*v.m)≤v.b) (eq : v.b=Rate.lg u)
    (q : PhaseClock.Plan) (qb : q.b=v.b) (clock : q.D≤2*Meter.size v.m v.b) :
    rankBits v q (Meter.height u v.m v.b) (Meter.r v.b 10000) ≤ active u := by
  have big := v.large
  have fit := (Meter.geometry v.large lo eq).1
  have hb : 20≤v.b := by omega
  have wide := fullWidth u (by omega)
  let h := Meter.height u v.m v.b
  let j := 2*v.b+64*v.m
  let t := u-2*v.b
  have z : 0 < Meter.size v.m v.b := by rw [gridExponent]; exact Nat.two_pow_pos _
  have count : Shared.count q ≤ 2^(11+j) := by
    have e : Shared.count q ≤ 2048 * Meter.size v.m v.b := by
      have := Nat.div_le_self (256*q.D-1) (64*q.b)
      unfold Shared.count Shared.ticks PhaseClock.Plan.B; omega
    rw [gridExponent] at e
    rw [Nat.pow_add]; exact e
  have len : Rate.lg (Shared.count q) ≤ Shared.count q :=
    (Rate.above _ _).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  have est (n : Nat) (a : n+3≤t) : 8*2^n ≤ active u := by
    rw [active,show 8=2^3 by decide,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold t at a;omega)
  have tiny (n p : Nat) (hn:n≤2^p) (a:p+3≤t) : 8*n≤active u :=
    Nat.le_trans (Nat.mul_le_mul_left _ hn) (est p a)
  have hx : h=u-(j+v.b*10000) := rfl
  have jx : j=2*v.b+64*v.m := rfl
  have tx : t=u-2*v.b := rfl
  have h₁ := tiny _ _ (Nat.le_trans len count) (by omega)
  have short : q.B ≤ 2^(11+j) := Nat.le_trans (Nat.le_add_left _ (ticks q)) count
  have tk : ticks q ≤ 2^(11+j) := Nat.le_trans (Nat.le_add_right ..) count
  have h₂ : 8*(256*q.b*q.B)≤active u := by
    apply tiny _ (8+v.b+(11+j)) _ (by omega)
    rw [qb,Nat.pow_add,Nat.pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)) short
  have h₃ : 8*(2*Meter.r v.b 10000*17*ticks q)≤active u := by
    apply tiny _ (1+v.b*10000+5+(11+j)) _ (by omega)
    rw [Nat.pow_add,Nat.pow_add,Nat.pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) (by decide)) tk
  have h₄ : 8*(pool q*2^h)≤active u := by
    apply tiny _ (11+j+1+1024*v.b+h) _ (by omega)
    unfold pool Shared.P
    rw [qb,Nat.pow_add,Nat.pow_add,Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by
      have := Nat.two_pow_pos (11+j);omega))
  have h₅ := est h (by omega)
  have h₆ : 8*(4*Raw.width v.bits*2^h)≤active u := by
    apply tiny _ (3+j+h) _ (by omega)
    have raw := privateBits v
    rw [gridExponent] at raw
    rw [Nat.pow_add,Nat.pow_add]
    exact Nat.mul_le_mul_right _ (by unfold j;omega)
  unfold rankBits
  change Rate.lg _ + (256*q.b*q.B+(2*Meter.r v.b 10000*17*ticks q+
    (pool q*2^h+(2^h+4*Raw.width v.bits*2^h)))) ≤ active u
  omega
#print axioms activeRank
end EntryClock.Ascent.Global
end


section
namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue SumRing
open Pro8.Shear
variable [F : Venue]



def division [Char0] : PaperCompact.Division F.K where
  inv k := (Nat.cast (k+1) : F.K)⁻¹
  ok k := mul_inv_cancel (Venue.cast_nz.mpr (Nat.succ_ne_zero k))

theorem half [Char0] : (division (F:=F)).inv 1 = (2 : F.K)⁻¹ := by
  rw [ofNat_eq_natCast 2]
  rfl

theorem signEq (g u v : Nat) : (Window.sign g u v : F.K) = chi g u v := by
  induction g generalizing u v with
  | zero => rfl
  | succ g ih =>
    rw [Window.sign,ih,Nat.add_comm g 1,Pro8.Slab.chi_div 1 g]
    have e : chi 1 u v = if u%2 = 1 ∧ v%2 = 1 then (-1 : F.K) else 1 := by
      rw [chi,times,unit,one_mul,Nat.testBit_zero,Nat.testBit_zero]
      simp
    rw [e,Nat.pow_one]
    split <;> simp only [neg_mul,one_mul]

omit [Venue] in
theorem offsetEq (g u v t : Nat) (hu : u < 2^g) :
    update (0+g) v (update 0 u t) = t ^^^ (v*2^g+u) := by
  rw [update,update,Nat.zero_add,Nat.pow_zero,Nat.mul_one,Nat.xor_assoc]
  have e := Nat.div_add_mod' (u ^^^ (v*2^g)) (2^g)
  rw [Nat.xor_div_two_pow,Nat.div_eq_of_lt hu,Nat.mul_div_cancel _ (Nat.two_pow_pos _),
    Nat.zero_xor,Nat.xor_mod_two_pow,Nat.mod_eq_of_lt hu,Nat.mul_mod_left,Nat.xor_zero] at e
  rw [e]

theorem sumEq (f : Nat → F.K) (n : Nat) : Window.sum f n = S f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Window.sum,Venue.next,ih]

theorem formula [Char0] (g : Nat) (x : Nat → F.K) (t : Nat) :
    Window.kernel ((division (F:=F)).inv 1) g x t =
    ((2 : F.K)^g)⁻¹ * S (fun u=>S (fun v=>
      chi g u v * x (update (0+g) v (update 0 u t))) (2^g)) (2^g) := by
  rw [Window.kernel,half,Spectral.invPower,sumEq]
  refine congrArg _ (S_congr fun u hu => ?_)
  rw [sumEq]
  refine S_congr fun v _ => ?_
  rw [signEq,offsetEq g u v t hu]

#print axioms division
#print axioms formula
end HalitZiyaKARTALNative71
end


section
namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue SumRing
open Pro9.B10.Q64
open Pro8.JointSelector (Line)
variable [F : Venue] [Char0]

theorem kernelEq (g : Nat) (x : Line) (t : Nat) :
    Window.kernel ((division (F:=F)).inv 1) g x t = Pro8.Bare.K g 0 x t := by
  rw [formula,Pro8.Bare.K_apply]

omit F [Char0] in
theorem starEq (n : Nat) : Rate.star n = Iterated.star n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Rate.star,Iterated.star]
    split
    · rfl
    · have a : 1 < n := by omega
      exact congrArg (·+1) (ih (Rate.lg n) (Rate.smaller a))



def reference (w : Nat) (t : Rows.Tape F.K) : Rows.Tape F.K :=
  Rows.tab (2^(4*w)) (Pro8.Bare.K w 0 (fun j => Rows.get t j 0))

theorem referenceReady (g : Nat) :
    Rows.Ready g ((division (F:=F)).inv 1) reference := by
  intro w _ _ t _ i hi
  rw [reference,Rows.get_tab _ _ hi,kernelEq]

def raw (f : Nat → Rows.Recipe F.K) (g k : Nat) (x : Line) : Line :=
  fun i => Rows.get (Rows.eval (f g) g reference (Rows.tab (2^k) x)) i 0

theorem agreement {f : Nat → Rows.Recipe F.K} {g k : Nat} (fit : 4*g ≤ k)
    (ok : Rows.Correct ((division (F:=F)).inv 1) g (f g))
    (x : Line) (i : Nat) (hi : i < 2^k) :
    raw f g k x i = Pro8.Bare.K g 0 x i := by
  have size : (Rows.tab (2^k) x).size = 2^k := by simp [Rows.tab]
  have h := Rows.compiled ok reference (referenceReady g) (Rows.tab (2^k) x)
    (by rw [size]; exact Nat.pow_dvd_pow 2 fit)
  apply (h.2 i (by rwa [size])).trans
  rw [← kernelEq]
  exact Window.window _ (by omega : 2*g ≤ k) hi (fun _ hj => Rows.get_tab _ _ hj)

theorem tapeEq {f : Nat → Rows.Recipe F.K} {g k : Nat} (fit : 4*g ≤ k)
    (ok : Rows.Correct ((division (F:=F)).inv 1) g (f g)) (x : Line) :
    Tape.tab (2^k) (raw f g k x) = Tape.tab (2^k) (Pro8.Bare.K g 0 x) := by
  unfold Tape.tab
  congr 1
  funext i
  exact agreement fit ok x _ i.isLt

#print axioms kernelEq
#print axioms starEq
#print axioms tapeEq
end HalitZiyaKARTALNative71
end


section


open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty Bench Venue
open Pro8.JointSelector (Line Op)
open Pro8.JordanTape Pro8.MixedLifts
open Pro9.B10.Q64.Flat
open Nat (le_trans le_refl le_of_lt two_pow_pos pow_le_pow_left
    pow_le_pow_right le_max_left le_max_right)
namespace HalitZiyaKARTALNative71
noncomputable section

structure Job where
  k : Nat
  g : Nat
  dyadic : ∃ j : Nat, g = 2^j
  space : 4*g ≤ k

def price (u : Job) : Nat :=
  2^u.k * (u.g.sqrt * 2^(56 * Scalar66.level 10000 u.g))

theorem pricePos (u : Job) : 0 < price u := by
  have hg : 0 < u.g := by
    obtain ⟨j,h⟩ := u.dyadic
    rw [h]
    exact two_pow_pos _
  have sq := Nat.lt_succ_sqrt u.g
  apply Nat.mul_pos (two_pow_pos _)
  apply Nat.mul_pos _ (two_pow_pos _)
  apply Nat.lt_of_not_ge
  intro bad
  rw [show u.g.sqrt = 0 by omega] at sq
  omega

theorem priceBound (u : Job) : price u ≤ 2^u.k * invoice 56 u.g := by
  unfold price invoice root
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Pro9.B10.Q64.sqrt_mono (Nat.le_succ _))
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Scalar66.below _ _))))

variable [σ : Venue]
abbrev keyTy := p w w
def key (u : Job) : keyTy.Cell := (u.k,u.g)
abbrev arg (cl : Paint) := p keyTy (TapeTy cl)
abbrev port (cl : Paint) := some (arg cl,TapeTy cl)
structure Frame (cl : Paint) (A : Job → Op) (P : Job → Nat) where
  job : Job
  handle : HandlerV (port cl)
  scalar : Nat
  room : Nat
  ok : ∀ v : Job, v.g < job.g → v.k ≤ job.k → ∀ x : Line,
    (handle (key v,Tape.tab (2^v.k) x)).OK
      (Tape.tab (2^v.k) (A v x)) (scalar * P v) room

def bank (cl : Paint) (A : Job → Op) (P : Job → Nat) :
    Bank (port cl) (Frame cl A P) :=
  ⟨fun t => 2^t.job.k, Frame.room, Frame.handle⟩

def Body (mode : Bool) (cl : Paint) (A : Job → Op) (P : Job → Nat) :=
  Executes mode cl (bank cl A P) (fun t => 2^t.job.k)
    (hdr:=keyTy) (fun t => key t.job) (fun t => A t.job)
    (fun t => P t.job) (fun t => t.scalar * (3*P t.job/4))

theorem close {mode : Bool} {cl : Paint} {A : Job → Op} {P : Job → Nat}
    (pay : Body mode cl A P) (positive : ∀ v, 0 < P v) :
    Can mode (fun i : Job × Line => 2^i.1.k) (p w (arg cl)) (TapeTy cl)
      (fun i => (i.1.g+1,key i.1,Tape.tab (2^i.1.k) i.2))
      (fun i => Tape.tab (2^i.1.k) (A i.1 i.2)) (fun i => P i.1) := by
  obtain ⟨code,C,d,ok⟩ := pay
  let idle := Code.inert (r:=none) (m:=mode) (arg cl) (TapeTy cl)
  let tree := depthRun (idle.eval ()) code.eval
  let a := 8*(C+1)
  have deep : ∀ N (u : Job), u.g<N → ∀ x : Line,
      (tree N (key u,Tape.tab (2^u.k) x)).OK (Tape.tab (2^u.k) (A u x))
        (a*P u) (max ((2^u.k+2)^d) N) := by
    intro N
    induction N with
    | zero => intro u h; exact absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro u h x
      let f : Frame cl A P := ⟨u,tree N,a,max ((2^u.k+2)^d) N,fun v hv vk y =>
        (ih v (by omega) y).mono (le_refl _) (Nat.max_le_of_le_of_le (le_trans (pow_le_pow_left
          (Nat.add_le_add_right (pow_le_pow_right (by decide) vk) _) _) (le_max_left ..))
            (le_max_right ..))⟩
      refine (((ok (f,x)).mono (le_refl _) ?_).pay (t:=1) (le_max_right _ _)).mono
        (Dot.Weave.Stem.reserve (positive u) C) (le_refl _)
      show max ((2^u.k+2)^d) (max ((2^u.k+2)^d) N) ≤ max ((2^u.k+2)^d) (N+1)
      omega
  refine ⟨Code.descend idle code,a+1,d+1,fun i => ?_⟩
  obtain ⟨u,x⟩ := i
  have h := deep (u.g+1) u (Nat.lt_succ_self _) x
  refine ((h.mono (le_refl _) (le_refl _)).pay (t:=1) (le_max_right _ _)).mono ?_ ?_
  · show a*P u+1 ≤ (a+1)*(P u+1)+0
    rw [Nat.succ_mul,Nat.mul_succ]; omega
  · have sm : u.g ≤ u.k := by have := u.space; omega
    have fit : u.g+1 ≤ 2^u.k+2 := by have := Nat.lt_two_pow_self (n:=u.k); omega
    show max ((2^u.k+2)^d) (u.g+1) ≤ max ((2^u.k+2)^(d+1)) 0
    exact le_trans (Nat.max_le_of_le_of_le (pow_le_pow_right (by omega) (by omega))
      (le_trans fit (by simpa only [Nat.pow_one] using
        (pow_le_pow_right (n:=2^u.k+2) (by omega) (by omega : 1 ≤ d+1))))) (le_max_left ..)


def action (u : Job) : Op := ChirpKernel.K u.g



def NativeBody (mode : Bool) (cl : Paint) := Body mode cl action price

variable {ι : Type} {k g : ι → Nat} {mode : Bool} {cl : Paint}
theorem paired (body : NativeBody mode cl)
    (dyad : ∀ i, ∃ h, g i = 2^h) (space : ∀ i, 4*g i ≤ k i) :
    Can mode (fun i : ι × Line => 2^k i.1) (p (p w w) (TapeTy cl)) (TapeTy cl)
      (fun i => ((k i.1,g i.1),Tape.tab (2^k i.1) i.2))
      (fun i => Tape.tab (2^k i.1) (ChirpKernel.K (g i.1) i.2))
      (fun i => 2^k i.1 * invoice 56 (g i.1)) := by
  let I := ι × Line
  let B (i : I) := 2^k i.1
  let W (i : I) := B i * invoice 56 (g i.1)
  let input (i : I) := ((k i.1,g i.1),Tape.tab (B i) i.2)
  let src := p keyTy (TapeTy cl)
  let job (i : I) : Job := ⟨k i.1,g i.1,dyad i.1,space i.1⟩
  have fuel : Small B (fun i => g i.1+1) := (Small.self B).mono fun i => by
    have h := space i.1
    have e : k i.1 < B i := Nat.lt_two_pow_self
    omega
  have header : Can mode B src (p w (arg cl)) input
      (fun i => (g i.1+1,key (job i),Tape.tab (B i) i.2)) W :=
    (Can.first.snd.wadd (Can.wc 1) fuel).pair Can.id
  exact header.then_do (((close body pricePos).reindex (fun i : I => (job i,i.2))).mono
    (fun i => priceBound (job i)))

#print axioms close
#print axioms paired
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape Pro8.MixedLifts

namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint} {b : Bench mode ι}
    {z : ι → Nat} {x : ι → F.K}

omit F in
theorem xorLast (j t : Nat) :
    j ^^^ t = 2*(j/2 ^^^ t/2) + (if t%2=0 then j%2 else 1-j%2) := by
  have h := Nat.div_add_mod (j ^^^ t) (2^1)
  rw [Nat.xor_div_two_pow,Nat.xor_mod_two_pow,Nat.pow_one] at h
  rw [←h]
  rcases (show t%2=0 ∨ t%2=1 by omega) with a|a
  · rw [a,Nat.xor_zero,ite_eq_left rfl]
  · rcases (show j%2=0 ∨ j%2=1 by omega) with j|j <;> rw [a,j] <;> rfl



theorem xorFixed (read : b.FreeWord z) (t : Nat) :
    b.FreeWord (fun i => z i ^^^ t) := by
  induction t using Nat.strongRecOn generalizing z with
  | ind t ih =>
    by_cases small : t=0
    · subst t
      exact read.congr (fun i => (Nat.xor_zero _).symm)
    have upper := (WordIn.wc 2).mul (ih (t/2) (by omega) (read.div (.wc 2)))
    have low := read.residue (.wc 2)
    by_cases even : t%2=0
    · exact (upper.add low).congr fun i => by rw [xorLast (z i) t,ite_eq_left even]
    · exact (upper.add ((WordIn.wc 1).sub low)).congr fun i => by
        rw [xorLast (z i) t,ite_eq_right even]

theorem signedRead (read : b.Now (c cl) x) (g u v : Nat) :
    b.Now (c cl) (fun i => Window.sign g u v * x i) := by
  induction g generalizing u v with
  | zero => exact read.congr fun _=>by rw [Window.sign,one_mul]
  | succ g ih =>
    have z := ih (u/2) (v/2)
    by_cases h : u%2=1 ∧ v%2=1
    · exact (Can.neg z).congr fun _=>by rw [Window.sign,ite_eq_left h,neg_mul]
    · exact z.congr fun _=>by rw [Window.sign,ite_eq_right h]

theorem finiteSum (f : ι → Nat → F.K) (n : Nat)
    (read : ∀ j, j<n → b.Now (c cl) (fun i => f i j)) :
    b.Now (c cl) (fun i => Window.sum (f i) n) := by
  induction n with
  | zero => exact Can.zero
  | succ n ih =>
    exact Can.add (ih (fun j hj => read j (by omega))) (read n (Nat.lt_succ_self _))

theorem powerHalf [Char0] (g : Nat) :
    b.Now sc (fun _ => ((division (F:=F)).inv 1)^g) := by
  induction g with
  | zero => simp only [pow_zero]; exact Can.one
  | succ g ih =>
    have two : b.Now sc (fun _ => (2 : F.K)) := by
      rw [ofNat_eq_natCast 2,show (2:Nat)=1+1 by rfl,natCast_succ,natCast_one]
      exact Can.add Can.one Can.one
    simp only [pow_succ,half] at ih ⊢
    exact Can.mul ih (Can.inv two (fun _ => two_ne_zero))



theorem fixedKernel [Char0] (g : Nat) {k : ι → Nat}
    (fit : ∀ i, 2*g ≤ k i) (x : ι → Line) :
    Can mode (fun i=>2^k i) (TapeTy cl) (TapeTy cl)
      (fun i=>Tape.tab (2^k i) (x i))
      (fun i=>Tape.tab (2^k i) (ChirpKernel.K g (x i)))
      (fun i=>2^k i) := by
  let N (i:ι):=2^k i
  let b : Bench mode ι := ⟨N,TapeTy cl,fun i=>Tape.tab (N i) (x i)⟩
  have input:b.Now (TapeTy cl) (fun i=>Tape.tab (N i) (x i)):=Can.id
  have n:b.FreeWord N:=⟨(input.len (Small.self N)).toPoly _,Small.self N⟩
  refine arrayNow (t:=c cl) n (fun i=>ChirpKernel.K g (x i)) ?_
  have j:=scanIndex n
  have t:=input.transfer (FreeReads.scan b N)
  simp only [ChirpKernel.K,← kernelEq,Window.kernel]
  refine Can.mul (powerHalf g) (finiteSum _ _ ?_)
  intro u hu
  refine finiteSum _ _ ?_
  intro v hv
  refine signedRead ?_ _ _ _
  refine Can.pick (t:=c cl) (n:=fun d:During N=>N d.i)
    (fun d=>x d.i) t (xorFixed j (v*2^g+u)).toMoves (fun d=>?_)
  have ub : v*2^g+u < 2^(2*g) := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hu _)
      (by rw [←Nat.succ_mul]; exact Nat.mul_le_mul_right _ hv)
  exact Nat.xor_lt_two_pow d.hj
    (Nat.lt_of_lt_of_le ub (Nat.pow_le_pow_right (by decide) (fit d.i)))

#print axioms fixedKernel
end HalitZiyaKARTALNative71
end


section



open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty Bench Venue
open Pro8.JointSelector (Line Op)
open Pro8.JordanTape Pro8.MixedLifts Pro8.Slab Pro8.CliffordCNOT Pro8.Shear
open Pro9.B10.Q64.Flat
open Nat (le_trans le_refl le_of_lt pow_le_pow_right two_pow_pos
    mul_le_mul_left mul_le_mul_right mod_lt)

namespace HalitZiyaKARTALNative71
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

open ChunkPrice
open Pro9.B10.Q64.Iterated (star)
open TopChunks (findBlock widthWord allSteps left after finished within oneBit swapPaid swapped permute hZero)
open Pro9.B10.LineWalsh

section
variable [σ : Venue] {ι : Type} {cl : Paint} {mode : Bool} {k g : ι → Nat}
open ChirpKernel
theorem chirp [Char0]
    (kernel : Can mode (fun i : ι × Line => 2^k i.1) (p (p w w) (TapeTy cl)) (TapeTy cl)
      (fun i => ((k i.1,g i.1),Tape.tab (2^k i.1) i.2))
      (fun i => Tape.tab (2^k i.1) (K (g i.1) i.2))
      (fun i => 2^k i.1 * invoice 56 (g i.1)))
    (fit : ∀ i, 2*g i ≤ k i) :
    Can mode (fun i : ι × Line => 2^k i.1) (p (p w w) (TapeTy cl)) (TapeTy cl)
      (fun i => ((k i.1,g i.1),Tape.tab (2^k i.1) i.2))
      (fun i => Tape.tab (2^k i.1) (Pro8.Slab.H (2*g i.1) 0 i.2))
      (fun i => 2^k i.1 * invoice 56 (g i.1)) := by
  let I := ι × Line
  let x (i : I) := pre (g i.1) i.2
  let y (i : I) := K (g i.1) (x i)
  have f (i : I) : 2*g i.1 ≤ k i.1 := fit i.1
  have cover (i : I) : 2^k i.1 ≤ 2^k i.1 * invoice 56 (g i.1) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (root_pos _) (Nat.two_pow_pos _))
  have start := (ChirpKernel.programs mode cl (fun i : I => i.2) f).1.mono cover
  have finish := (ChirpKernel.programs mode cl y f).2.mono cover
  have middle := (Can.first.pair start).then_do (kernel.reindex (fun i : I => (i.1, x i)))
  refine ((Can.first.pair middle).then_do finish).congr fun i => ?_
  rw [← ChirpKernel.restore]
  rfl

end

variable {ι : Type} {mode : Bool} {cl : Paint} {s : Ty} {k j : ι → Nat}
def charge (k j : Nat) := 2^k * (step j * 2^(56*star k))

theorem cover {k j : Nat} (hj : 0<j) : 2^k ≤ charge k j :=
  Nat.le_mul_of_pos_right _ (Nat.mul_pos (step_pos hj) (two_pow_pos _))

theorem smaller {k j : Nat} (lo : 8≤j) (le : j≤k) :
    2^k * invoice 56 (g j) ≤ charge k j := by
  have e := space lo
  unfold charge step invoice
  rw [ite_eq_right (by omega : ¬j=0),large lo]
  exact mul_le_mul_left _ (Nat.mul_le_mul
    (Pro9.B10.Q64.sqrt_mono (Nat.succ_le_succ (by omega)))
    (pow_le_pow_right (by decide) (mul_le_mul_left _ (star_mono (by omega)))))

variable [σ : Venue] {input : ι → s.Cell} {data : ι → Line}
variable [Char0]
theorem lowMove (body : NativeBody mode cl)
    (fit:∀i,j i≤k i) (live:∀i,0<j i)
    (readK:Can mode (fun i=>2^k i) s w input k (fun i=>charge (k i) (j i)))
    (readJ:Can mode (fun i=>2^k i) s w input j (fun i=>charge (k i) (j i)))
    (tape:Can mode (fun i=>2^k i) s (TapeTy cl) input
      (fun i=>Tape.tab (2^k i) (data i)) (fun i=>charge (k i) (j i))) :
    Can mode (fun i=>2^k i) s (TapeTy cl) input
      (fun i=>Tape.tab (2^k i) (H (takeBits (j i)) 0 (data i))) (fun i=>charge (k i) (j i)) := by
  have wide (i:ι) : 2^k i ≤ charge (k i) (j i) := cover (live i)
  refine Can.testz (readJ.wlt (Can.wc 8)) ?_ ?_
  · let D := {i : ι // (if j i < 8 then 1 else 0) = 0}
    have high (i:D) : 8≤j i.val := by have := i.property; split at this <;> omega
    have room (i:D) := le_trans (ChunkPrice.space (high i)) (fit i.val)
    have ker := paired (k:=fun i:D=>k i.val) (g:=fun i:D=>g (j i.val))
      body (fun _=>ChunkPrice.dyadic _) (fun i=>by have := room i; omega)
    have run := chirp (k:=fun i:D=>k i.val) (g:=fun i:D=>g (j i.val)) ker (fun i=>by have := room i; omega)
    have inp := ((readK.pair (findBlock fit wide readJ)).pair tape).reindex (fun i:D=>i.val)
    have paid := (run.reindex (fun i:D=>(i,data i.val))).mono
      (fun i=>smaller (high i) (fit i.val))
    exact (inp.then_do paid).congr fun i=>by rw [large (high i)]
  · let D := {i : ι // (if j i < 8 then 1 else 0) ≠ 0}
    have low (i:D) : j i.val < 8 := by have := i.property; split at this <;> omega
    have start := tape.reindex (fun i:D=>i.val)
    have bit := oneBit (mode:=mode) (cl:=cl) (k:=fun i:D=>k i.val)
      (fun i=>le_trans (live i.val) (fit i.val)) (fun i=>data i.val)
    exact (start.then_do (bit.mono (fun i=>wide i.val))).congr fun i=>by
      rw [small (low i),Nat.min_eq_left (live i.val)]


theorem active (body : NativeBody mode cl)
    (fit:∀i,j i≤k i) (live:∀i,0<j i)
    (readK:Can mode (fun i=>2^k i) s w input k (fun i=>charge (k i) (j i)))
    (readJ:Can mode (fun i=>2^k i) s w input j (fun i=>charge (k i) (j i)))
    (tape:Can mode (fun i=>2^k i) s (TapeTy cl) input
      (fun i=>Tape.tab (2^k i) (data i)) (fun i=>charge (k i) (j i))) :
    Can mode (fun i=>2^k i) s (p w (TapeTy cl)) input
      (fun i=>(j i-takeBits (j i),Tape.tab (2^k i)
        (H (takeBits (j i)) (j i-takeBits (j i)) (data i)))) (fun i=>charge (k i) (j i)) := by
  let n i := takeBits (j i)
  let a i := j i - n i
  have wide (i:ι) : 2^k i ≤ charge (k i) (j i) := cover (live i)
  have f (i:ι) : a i+n i≤k i := by
    unfold a n
    rw [Nat.sub_add_cancel (take_le _)]
    exact fit i
  have fn (i:ι) : n i+a i≤k i := by rw [Nat.add_comm]; exact f i
  have wn := widthWord fit live wide readJ
  have wa := readJ.wsub wn ((Small.self _).mono fun i=>
    le_trans (Nat.sub_le ..) (le_trans (fit i) (le_of_lt Nat.lt_two_pow_self)))
  have beg := swapPaid fn wide wn wa tape
  have mid := lowMove (k:=k) (j:=j) (data:=fun i=>permute (n i) (a i) (data i))
    body fit live readK readJ beg
  have fin := swapPaid (v:=fun i=>H (n i) 0 (permute (n i) (a i) (data i))) f wide wa wn mid
  exact wa.pair (fin.congr fun i=>by rw [swapped])

theorem advance (body : NativeBody mode cl)
    (fit:∀i,j i≤k i)
    (readK:Can mode (fun i=>2^k i) s w input k (fun i=>charge (k i) (j i)))
    (readJ:Can mode (fun i=>2^k i) s w input j (fun i=>charge (k i) (j i)))
    (tape:Can mode (fun i=>2^k i) s (TapeTy cl) input
      (fun i=>Tape.tab (2^k i) (data i)) (fun i=>charge (k i) (j i))) :
    Can mode (fun i=>2^k i) s (p w (TapeTy cl)) input
      (fun i=>(j i-takeBits (j i),Tape.tab (2^k i)
        (H (takeBits (j i)) (j i-takeBits (j i)) (data i)))) (fun i=>charge (k i) (j i)) := by
  refine Can.testz readJ ?_ ?_
  · let D := {i : ι // j i = 0}
    exact ((readJ.pair tape).reindex (fun i:D=>i.val)).congr fun i=>by
      change (j i.val,_) = _
      rw [i.property, show takeBits 0=0 from rfl, Nat.sub_zero,hZero]
  · let D := {i : ι // j i ≠ 0}
    exact active (k:=fun i:D=>k i.val) (j:=fun i:D=>j i.val) (data:=fun i:D=>data i.val)
      body (fun i=>fit i.val) (fun i=>Nat.pos_of_ne_zero i.property)
      (readK.reindex Subtype.val) (readJ.reindex Subtype.val) (tape.reindex Subtype.val)

omit σ [Char0] in
theorem factorCost (k n : Nat) :
    Bill.total (fun i=>charge k (left k i)) n =
    2^k*(Bill.total (fun i=>step (left k i)) n*2^(56*star k)) := by
  induction n with
  | zero => simp only [Bill.Prefix.start,Nat.zero_mul,Nat.mul_zero]
  | succ n ih =>
    rw [Bill.Prefix.step,Bill.Prefix.step (fun i=>step (left k i)),ih,
       Nat.add_mul,Nat.mul_add]
    rfl

omit σ [Char0] in
theorem fullCost (k : Nat) :
    k + Bill.total (fun i=>charge k (left k i)) k ≤ 33*(2^k*invoice 56 k) := by
  rw [factorCost]
  have h : 2^k*(Bill.total (fun i=>step (left k i)) k*2^(56*star k)) ≤
      32 * (2^k*invoice 56 k) := by
    refine le_trans (mul_le_mul_left _ (mul_le_mul_right _ (allSteps k).2)) ?_
    unfold invoice
    apply Nat.le_of_eq
    ac0
  have g := le_trans (le_of_lt (Nat.lt_two_pow_self (n:=k)))
    (Nat.le_mul_of_pos_right _ (positive 56 k))
  omega

theorem fromBody
    (body : ∀ (cl:Paint) (mode:Bool), NativeBody mode cl) :
    Runs (fun k=>2^k*invoice 56 k) := by
  intro cl mode
  let I := Nat × Line
  let k (i:I) := i.1
  let N (i:I) := 2^(k i)
  let src := p w (TapeTy cl)
  let init (i:I) : src.Cell := (k i,Tape.tab (N i) i.2)
  let state (i:I) (d:Nat) : src.Cell :=
    (left (k i) d,Tape.tab (N i) (after (k i) i.2 d))
  let bill (i:I) (d:Nat) := charge (k i) (left (k i) d)
  let D := During k
  have n : Can mode N src w init k (fun _=>0) := Can.first
  have h : Can mode N src src init (fun i=>state i 0) (fun _=>0) := Can.id
  have smallK : Small N k := (Small.self N).mono fun _=>le_of_lt Nat.lt_two_pow_self
  have next : Can mode (fun d:D=>N d.i) (p src (p w src)) src
      (fun d=>(init d.i,d.j,state d.i d.j)) (fun d=>state d.i (d.j+1))
      (fun d=>bill d.i d.j) := by
    exact advance (k:=fun d:D=>k d.i) (j:=fun d:D=>left (k d.i) d.j)
      (data:=fun d:D=>after (k d.i) d.i.2 d.j) (body cl mode)
      (fun _=>within ..) Can.first.fst Can.second.snd.fst Can.second.snd.snd
  have whole := (Can.loop (uB:=bill) (v:=state) n h next smallK).snd
  refine (whole.weaken ?_).congr ?_
  · exact ⟨34,fun i=>by
      change 0+0+k i+Bill.total (fun u=>charge (k i) (left (k i) u)) (k i)+1 ≤
        34 * (2^k i*invoice 56 (k i)+1)
      have := fullCost (k i)
      omega⟩
  · intro i
    change Tape.tab (2^k i) (after (k i) i.2 (k i)) = _
    rw [finished]
    exact Pro9.B10.Q64.walsh_image (k i) i.2


open OAI.PowerSaving AxisTensor Modulus Parcel DigitArith ReelKit Spectral SumRing Festival PlainAxis Dual


theorem unmarkedDFT [Quarter] [PhaseLaw] [Dual] [Reflect]
    (body : ∀ (cl : Paint) (mode : Bool), NativeBody mode cl) :
    ∃ o s W, NativeTarget.DFTProgram (F:=σ) o s W ∧
      ∃ c : Nat, ∀ n : Nat, 0<n →
        W n ≤ c*(n*(n.log2+1).sqrt*2^(69*star n)) :=
  Pro9.B10.Q64.Flat.dft (E:=56) (fromBody body)

#print axioms chirp
#print axioms fromBody
#print axioms unmarkedDFT
end
end HalitZiyaKARTALNative71
end


section
namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open Pro8.JointSelector (Line)
open Pro8.MixedLifts
open Pro9.B10.Q64
variable [F : Venue] [Char0]

omit F [Char0] in
theorem priceEq (u : Job) : price u = 2^u.k * Meter.cost 10000 u.g := by
  unfold price Meter.cost Rate.rate Rate.factor Rate.level Flat.Scalar66.level
  rw [starEq]

def ordinary (f : Nat → Rows.Recipe F.K) (prep : Nat → Nat) (u : Job) :=
  Rows.localFee (f u.g) u.g (2^u.k) (prep u.g)
def childBill (f : Nat → Rows.Recipe F.K) (u : Job) :=
  Rows.tree (f u.g).rows (Rows.lanes (f u.g) u.g (2^u.k))
    (fun w => 2^(4*w)*Meter.cost 10000 w)





def Realizes (mode : Bool) (cl : Paint) (f : Nat → Rows.Recipe F.K) (prep : Nat → Nat) :=
  Carries mode cl (bank cl (action (σ:=F)) price) (fun t => 2^t.job.k)
    (hdr:=keyTy) (fun t => key t.job)
    (fun t => raw f t.job.g t.job.k)
    (fun t => ordinary f prep t.job)
    (fun t => t.scalar * childBill f t.job)

variable {mode : Bool} {cl : Paint} {f : Nat → Rows.Recipe F.K}
    {prep : Nat → Nat} {c : Nat}

def Certified (f : Nat → Rows.Recipe F.K) (prep : Nat → Nat) (c : Nat) :=
  ∀ w, Rows.dyadic w →
    Rows.Correct ((division (F:=F)).inv 1) w (f w) ∧
    Rows.Budget w c (prep w) (Meter.cost 10000) (f w)

theorem ordinaryBound (ok : Certified f prep c) (u : Job) :
    ordinary f prep u ≤ Rows.overhead c * price u := by
  rw [priceEq]
  obtain ⟨a,b⟩ := ok u.g u.dyadic
  exact Rows.ordinary a b (Nat.two_pow_pos _) (Nat.pow_dvd_pow 2 u.space)

theorem childBound (ok : Certified f prep c) (u : Job) :
    childBill f u ≤ 3*price u/4 := by
  obtain ⟨a,b⟩ := ok u.g u.dyadic
  let j := Rows.lanes (f u.g) u.g (2^u.k)
  have h := Rows.children (rate:=Meter.cost 10000) (c:=1) (j:=j)
    (expense:=fun w=>2^(4*w)*Meter.cost 10000 w) a.fit.valid
    (fun _ _ _ => by rw [Nat.one_mul]; exact Nat.le_refl _)
  rw [Nat.one_mul] at h
  have r := Nat.mul_le_mul_left j b.calls
  rw [Nat.mul_left_comm _ 4, Nat.mul_left_comm _ 3, ← Nat.mul_assoc _ (f u.g).B,
    show j*(f u.g).B = 2^u.k from Rows.partition a (Nat.pow_dvd_pow 2 u.space)] at r
  rw [priceEq]
  apply Nat.le_div_iff_mul_le (by decide:0<4) |>.mpr
  rw [Nat.mul_comm]
  exact Nat.le_trans (Nat.mul_le_mul_left _ h) r

theorem nativeBody (ok : Certified f prep c) (code : Realizes mode cl f prep) :
    NativeBody (σ:=F) mode cl := by
  unfold Realizes Carries at code
  unfold NativeBody Body Executes Carries
  refine Able.weaken (Able.cong code (fun _=>rfl) (fun i => ?_)) ?_ ?_
  · exact tapeEq i.1.job.space (ok i.1.job.g i.1.job.dyadic).1 i.2
  · refine ⟨Rows.overhead c + 1,fun i => ?_⟩
    change ordinary f prep i.1.job + 1 ≤ (Rows.overhead c+1)*(price i.1.job+1)
    have := ordinaryBound ok i.1.job
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul]
    omega
  · intro i
    exact Nat.mul_le_mul_left _ (childBound ok i.1.job)

open OAI.PowerSaving AxisTensor Modulus Parcel DigitArith ReelKit Spectral SumRing Festival PlainAxis Dual

theorem exactDFT [Quarter] [PhaseLaw] [Dual] [Reflect]
    (ok : Certified f prep c) (code : ∀ cl mode, Realizes mode cl f prep) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) := by
  have h := Flat.exactDft (E:=56) (fromBody (fun cl mode => nativeBody ok (code cl mode)))
  simp only [starEq]
  exact h

theorem nativeDFT [Quarter] [PhaseLaw] [Dual] [Reflect]
    (ok : Certified f prep c) (code : ∀ cl mode, Realizes mode cl f prep) :
    ∃ o s W, NativeTarget.DFTProgram (F:=F) o s W ∧
      ∃ C : Nat, ∀ n : Nat, 0<n →
        W n ≤ C*(n*(n.log2+1).sqrt*2^(69*Rate.star n)) :=
  NativeTarget.program_of_cost (exactDFT ok code)

#print axioms childBound
#print axioms nativeBody
#print axioms exactDFT
#print axioms nativeDFT
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape Pro8.MixedLifts

namespace HalitZiyaKARTALNative71
variable [F : Venue] [Char0] {mode : Bool} {cl : Paint}
set_option maxHeartbeats 900000



theorem below (G : Nat) {ι : Type} (u : ι → Job) (x : ι → Line) (h : ∀ i, (u i).g<G) :
    Can mode (fun i=>2^(u i).k) (arg cl) (TapeTy cl)
      (fun i=>(key (u i),Tape.tab (2^(u i).k) (x i)))
      (fun i=>Tape.tab (2^(u i).k) (action (u i) (x i)))
      (fun i=>2^(u i).k) := by
  induction G generalizing ι with
  | zero => exact Can.second.congr fun i=> by have := h i; omega
  | succ G ih =>
    refine Can.testz (Can.first.snd.wlt (Can.wc G)) ?_ ?_
    · let D := {i:ι // (if (u i).g < G then 1 else 0) = 0}
      have eq (i:D) : (u i.val).g = G := by
        have := h i.val
        have e := i.property
        split at e <;> omega
      have fit (i:D) : 2*G ≤ (u i.val).k := by
        have := (u i.val).space
        have hEq := eq i
        omega
      exact (Can.second.then_do (fixedKernel G fit (fun i:D=>x i.val))).congr
        fun i=>by rw [action,eq i]
    · let D := {i:ι // (if (u i).g < G then 1 else 0) ≠ 0}
      exact ih (fun i:D=>u i.val) (fun i:D=>x i.val) (fun i=>by
        have := i.property
        split at this <;> omega)

abbrev Context (cl : Paint) := Frame cl (action (σ:=F)) price
abbrev High (cl : Paint) (G : Nat) := {t : Context (F:=F) cl // G ≤ t.job.g}




def LargeCode (mode : Bool) (cl : Paint) (G : Nat)
    (f : Nat → Rows.Recipe F.K) (prep : Nat → Nat) :=
  Carries mode cl ((bank cl (action (σ:=F)) price).comap
    (fun t : High (F:=F) cl G => t.val)) (fun t => 2^t.val.job.k)
    (hdr:=keyTy) (fun t => key t.val.job)
    (fun t => raw f t.val.job.g t.val.job.k)
    (fun t => ordinary f prep t.val.job)
    (fun t => t.val.scalar * childBill f t.val.job)

variable {G : Nat} {f : Nat → Rows.Recipe F.K} {prep : Nat → Nat} {c : Nat}

theorem dispatch (ok : Certified f prep c) (code : LargeCode mode cl G f prep) :
    Realizes mode cl f prep := by
  let I := Context (F:=F) cl × Line
  let N (i:I) := 2^i.1.job.k
  let B := (bank cl (action (σ:=F)) price).comap (fun i:I=>i.1)
  let inp (i:I) : (arg cl).Cell := (key i.1.job,Tape.tab (N i) i.2)
  let out (i:I) := Tape.tab (N i) (raw f i.1.job.g i.1.job.k i.2)
  let W (i:I) := ordinary f prep i.1.job
  let Z (i:I) := i.1.scalar*childBill f i.1.job
  let t (i:I) := if i.1.job.g < G then 1 else 0
  have read : Can mode N (arg cl) w inp t (fun _=>0) := Can.first.snd.wlt (Can.wc G)
  have sel : Able mode B (arg cl) w inp t (fun _=>0) (fun _=>0) := Able.of_can read
  change Able mode B (arg cl) (TapeTy cl) inp out W Z
  refine Able.weaken (Able.ifz (W:=W) (Z:=Z) sel ?_ ?_) (Dom.of_le (fun _=>by omega))
    (fun _=>by omega)
  · let D := {i:I // t i=0}
    let send (i:D) : High (F:=F) cl G × Line :=
      (⟨i.val.1,by have := i.property; unfold t at this; split at this <;> omega⟩, i.val.2)
    exact Able.reindex code send
  · let D := {i:I // t i≠0}
    have low (i:D) : i.val.1.job.g < G := by
      have := i.property
      unfold t at this
      split at this <;> omega
    have p : Can mode (fun i:D=>N i.val) (arg cl) (TapeTy cl)
        (fun i=>inp i.val) (fun i=>out i.val) (fun i=>N i.val) :=
      (below (cl:=cl) G (fun i:D=>i.val.1.job) (fun i:D=>i.val.2) low).congr
        (fun i => (tapeEq i.val.1.job.space
          (ok i.val.1.job.g i.val.1.job.dyadic).1 i.val.2).symm)
    refine Able.weaken (W:=fun i:D=>N i.val) (Z:=fun _=>0) (Able.of_can p)
      (Dom.of_le (fun i=>?_)) (fun _=>Nat.zero_le _)
    unfold W ordinary Rows.localFee N
    omega

#print axioms below
#print axioms dispatch
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


def vec {A C : Type} (f : A → C) (v : Array A) : Tape C :=
  ⟨v.size,fun i=>f v[i]⟩
omit F in
theorem vecEmpty {A C : Type} (f : A → C) : vec f #[] = Tape.empty C := by
  unfold vec Tape.empty
  congr 1
  funext i; exact Fin.elim0 i

omit F in
theorem vecLook {A C : Type} (f : A → C) (v : Array A) (i : Nat) (z : A) :
    (vec f v).look i (f z) = f (Rows.get v i z) := by
  unfold vec Tape.look Rows.get
  dsimp only
  by_cases h : i < v.size
  · rw [dite_eq_left h,Array.getElem?_eq_getElem h];rfl
  · rw [dite_eq_right h,Array.getElem?_eq_none (by omega)];rfl

omit F in
theorem vecTab {A C : Type} (f : A → C) (n : Nat) (g : Nat → A) :
    vec f (Rows.tab n g) = Tape.tab n (fun i=>f (g i)) := by
  refine Tape.ext_look (by simp [vec,Rows.tab,Tape.tab]) (f (g 0)) ?_
  intro i hi
  have lt : i < n := by simpa [vec,Rows.tab] using hi
  rw [vecLook,Rows.get_tab _ _ lt,Tape.look_tab,ite_eq_left lt]

theorem lookDefault {A : Type} {f : A → t.Cell} {v : ι → Array A} {i : ι → Nat}
    (z : A) (pad : f z = t.pad)
    (a : Can mode B s (.a t) x (fun j=>vec f (v j)) (fun _=>0))
    (k : Can mode B s w x i (fun _=>0)) :
    Can mode B s t x (fun j=>f (Rows.get (v j) (i j) z)) (fun _=>0) :=
  (a.look k).congr fun j=>by rw [←pad,vecLook]

abbrev dataTy (cl : Paint) := a (a (a (TapeTy cl)))
abbrev valueTy (cl : Paint) := p w (dataTy cl)
abbrev storeTy (cl : Paint) := a (valueTy cl)
abbrev xorTy := a (a w)
abbrev edgeTy := p (p w w) (p w sc)
abbrev edgesTy := a edgeTy
def tape (v : Array F.K) := vec id v
def volume (v : Rows.Volume F.K) := vec (vec (vec tape)) v
def value (v : Nat × Rows.Volume F.K) := (v.1,volume v.2)
def store (v : Rows.Saved F.K) := vec value v
def table (g : Nat) := vec (vec Prod.fst) (Table.make (K:=F.K) g)
def edge (e : Port.Edge F.K) : edgeTy.Cell := ((e.src,e.rank),e.mask,e.coeff)
def edges (l : List (Port.Edge F.K)) : edgesTy.Cell := vec edge l.toArray

theorem tableRead (g i j : Nat) :
    ((table (F:=F) g).look i (Tape.empty Nat)).look j 0 =
      (Table.read (Table.make (K:=F.K) g) i j).1 := by
  unfold table
  rw [←vecEmpty (Prod.fst (α:=Nat) (β:=F.K)),vecLook]
  exact vecLook Prod.fst (Rows.get (Table.make g) i #[]) j (0,0)

theorem valueRead (v : Rows.Saved F.K) (i h d j : Nat) :
    let q := (store v).look i (valueTy cl).pad
    (((q.2.look h (a (a (TapeTy cl))).pad).look d (a (TapeTy cl)).pad).look
      (j/q.1) (TapeTy cl).pad).look (j%q.1) (0 : F.K) = Rows.fetch v i h d j := by
  have e : (valueTy cl).pad = value (F:=F) (0,#[]) := by
    change (0,Tape.empty _) = (0,vec _ #[])
    rw [vecEmpty]
  dsimp only
  rw [store,e,vecLook]
  simp only [value,volume,Rows.fetch]
  have eq : (a (a (TapeTy cl))).pad = vec (vec (tape (F:=F))) #[] := (vecEmpty _).symm
  have eq' : (a (TapeTy cl)).pad = vec (tape (F:=F)) #[] := (vecEmpty _).symm
  have eq'' : (TapeTy cl).pad = tape (F:=F) #[] := (vecEmpty _).symm
  rw [eq,vecLook,eq',vecLook,eq'',vecLook,tape]
  erw [vecLook id _ _ (0:F.K)]
  unfold Rows.get
  cases v[i]? <;> simp

#print axioms tableRead
#print axioms valueRead
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


abbrev At (mode : Bool) (B : ι→Nat) (s t : Ty) (x : ι→s.Cell) (y : ι→t.Cell) :=
  Can mode B s t x y (fun _=>0)

theorem firstBound (g i j : Nat) :
    (Table.read (Table.make (K:=F.K) g) i j).1 < 2^g := by
  by_cases h : i<2^g ∧ j<2^g
  · rw [Table.paired _ _ _ h.1 h.2]
    exact Nat.xor_lt_two_pow h.1 h.2
  have fail : ∀ (f : Nat → Nat → Nat × F.K),
      (Table.read (Table.square (2^g) f) i j).1 = 0 := by
    intro f
    by_cases u : i<2^g
    · have v : ¬ j<2^g := fun e => h ⟨u,e⟩
      simp [Table.read,Table.square,u,v]
    · simp [Table.read,Table.square,u]
  have z : (Table.read (Table.make (K:=F.K) g) i j).1=0 := by
    cases g <;> exact fail _
  rw [z];exact Nat.two_pow_pos _

variable {g r h d j : ι → Nat} {v : ι → Rows.Saved F.K}

theorem readXor (T : At mode B s xorTy x (fun i=>table (F:=F) (g i)))
    (a : At mode B s w x d) (b : At mode B s w x j) :
    At mode B s w x (fun i=>(Table.read (Table.make (K:=F.K) (g i)) (d i) (j i)).1) :=
  ((T.look a).look b).congr fun _=>tableRead _ _ _

theorem shiftCode (T : At mode B s xorTy x (fun i=>table (F:=F) (g i)))
    (S : At mode B s w x (fun i=>2^g i)) (sg : Small B (fun i=>2^g i))
    (a : At mode B s w x d) (sa : Small B d)
    (b : At mode B s w x j) (sb : Small B j) :
    At mode B s w x (fun i=>Table.shift (Table.make (K:=F.K) (g i)) (2^g i) (d i) (j i)) := by
  have hi := readXor T (a.wdiv S sa.div) (b.wdiv S sb.div)
  have lo := readXor T (a.wmod S sa.mod) (b.wmod S sb.mod)
  have lt (u v : ι→Nat) :
      Small B (fun i=>(Table.read (Table.make (K:=F.K) (g i)) (u i) (v i)).1) :=
    sg.mono (fun i=>Nat.le_of_lt (firstBound _ _ _))
  exact (S.wmul hi (sg.mul (lt _ _))).wadd lo ((sg.mul (lt _ _)).add (lt _ _))

theorem fetchCode (V : At mode B s (storeTy cl) x (fun i=>store (v i)))
    (R : At mode B s w x r) (H : At mode B s w x h)
    (D : At mode B s w x d) (J : At mode B s w x j) (sj : Small B j) :
    At mode B s (c cl) x (fun i=>Rows.fetch (v i) (r i) (h i) (d i) (j i)) := by
  have q := V.look R
  have ln := (((q.snd.look H).look D).look (J.wdiv q.fst sj.div)).look (J.wmod q.fst sj.mod)
  exact ln.congr fun i=>valueRead (cl:=cl) _ _ _ _ _

variable {e : ι→Port.Edge F.K}
theorem termCode (V : At mode B s (storeTy cl) x (fun i=>store (v i)))
    (T : At mode B s xorTy x (fun i=>table (F:=F) (g i)))
    (S : At mode B s w x (fun i=>2^g i)) (sg : Small B (fun i=>2^g i))
    (H : At mode B s w x h) (D : At mode B s w x d) (sd : Small B d)
    (E : At mode B s edgeTy x (fun i=>edge (e i)))
    (sm : Small B (fun i=>(e i).mask)) (sj : Small B (fun i=>(e i).rank)) :
    At mode B s (c cl) x (fun i=>(e i).coeff * Rows.fetch (v i) (e i).src (h i)
      (Table.shift (Table.make (K:=F.K) (g i)) (2^g i) (d i) (e i).mask) (e i).rank) :=
  Can.mul E.snd.snd (fetchCode V E.fst.fst H (shiftCode T S sg D sd E.snd.fst sm) E.fst.snd sj)

#print axioms termCode
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


variable {A C : Type}
omit F in
theorem listPick (f : A→C) (l : List A) (i : Nat) (z : C) (h : i < l.length) :
    (vec f l.toArray).look i z = f l[i] := by
  unfold vec Tape.look
  dsimp only
  rw [dite_eq_left (by simpa using h)]
  exact congrArg f (List.getElem_toArray (xs:=l) (i:=i) (by simpa using h))

omit F in
theorem vecLen (f : A→C) (l : List A) :
    (vec f l.toArray).len = l.length := List.size_toArray

variable {g h d : ι→Nat} {v : ι→Rows.Saved F.K} {l : ι→List (Port.Edge F.K)}

def dotTail (g : Nat) (v : Rows.Saved F.K) (h d : Nat) (l : List (Port.Edge F.K)) (j : Nat) :=
  Rows.sum (Table.make g) (2^g) v h d (l.drop (l.length-j))

theorem dotStep (g : Nat) (v : Rows.Saved F.K) (h d : Nat) (l : List (Port.Edge F.K))
    (j : Nat) (hj : j<l.length) :
    let e := l[l.length-(j+1)]'(by omega)
    dotTail g v h d l (j+1) = e.coeff*Rows.fetch v e.src h
      (Table.shift (Table.make (K:=F.K) g) (2^g) d e.mask) e.rank + dotTail g v h d l j := by
  dsimp only [dotTail]
  rw [List.drop_eq_getElem_cons (by omega : l.length-(j+1)<l.length),
    show l.length-(j+1)+1=l.length-j by omega,Rows.sum]

theorem move {u : Ty} {y : ι→t.Cell} (q : At mode B s t x y) (n : ι→Nat)
    (state : ι→Nat→u.Cell) :
    At mode (fun a:During n=>B a.i) (p s (p w u)) t
      (fun a=>(x a.i,a.j,state a.i a.j)) (fun a=>y a.i) :=
  Can.first.then_do (q.reindex During.i)

theorem sumCode (V : At mode B s (storeTy cl) x (fun i=>store (v i)))
    (T : At mode B s xorTy x (fun i=>table (F:=F) (g i)))
    (S : At mode B s w x (fun i=>2^g i)) (sg : Small B (fun i=>2^g i))
    (H : At mode B s w x h) (D : At mode B s w x d) (sd : Small B d)
    (E : At mode B s edgesTy x (fun i=>edges (l i)))
    (sn : Small B (fun i=>(l i).length))
    (M : ι→Nat) (sm : Small B M)
    (bounds : ∀ i e, e ∈ l i → e.mask ≤ M i ∧ e.rank ≤ M i) :
    Can mode B s (c cl) x (fun i=>Rows.sum (Table.make (g i)) (2^g i) (v i) (h i) (d i) (l i))
      (fun i=>(l i).length) := by
  let n i := (l i).length
  let y i := dotTail (g i) (v i) (h i) (d i) (l i)
  have read : At mode B s w x n := by
    have tmp : Small B (fun i=>(edges (l i)).len) := by simpa only [edges,vecLen] using sn
    exact (E.len tmp).congr fun _=>vecLen _ _
  have init : At mode B s (c cl) x (fun i=>y i 0) :=
    Can.zero.congr fun i=>by simp [y,dotTail,Rows.sum]
  let J := During n
  let k (a:J) := n a.i - (a.j+1)
  have hk (a:J) : k a < (l a.i).length := by
    have := a.hj
    change k a < n a.i
    unfold k; omega
  let e (a:J) := (l a.i)[k a]'(hk a)
  let input (a:J) := (x a.i,a.j,y a.i a.j)
  let B' (a:J) := B a.i
  let src := p s (p w (c cl))
  have len := move (u:=c cl) read n y
  have off : At mode B' src w input k :=
    len.wsub (Can.second.fst.wadd (Can.wc 1)
      ((sn.reindex During.i).mono fun a => a.hj))
      ((sn.reindex During.i).mono fun _=>Nat.sub_le ..)
  have step : At mode B' src edgeTy input (fun a=>edge (e a)) :=
    ((move (u:=c cl) E n y).look off).congr fun a=>listPick _ _ _ _ (hk a)
  have lim (a:J) := bounds a.i (e a) (List.getElem_mem (hk a))
  have prod := termCode (move (u:=c cl) V n y) (move (u:=c cl) T n y) (move (u:=c cl) S n y)
    (sg.reindex During.i) (move (u:=c cl) H n y) (move (u:=c cl) D n y) (sd.reindex During.i) step
    ((sm.reindex During.i).mono fun a=>(lim a).1) ((sm.reindex During.i).mono fun a=>(lim a).2)
  have next : At mode B' src (c cl) input (fun a=>y a.i (a.j+1)) :=
    (Can.add prod Can.second.snd).congr fun a=>(dotStep _ _ _ _ _ _ a.hj).symm
  have full := Can.loop (t:=c cl) (v:=y) (uB:=fun _ _=>0) read init next sn
  exact (full.mono (W':=n) (fun _=>by simp [Bill.empty])).congr fun i=>by simp [y,n,dotTail]

#print axioms sumCode
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


theorem pass {y : ι→t.Cell} (q : At mode B s t x y) (n : ι→Nat) :
    At mode (fun a:During n=>B a.i) (p s w) t
      (fun a=>(x a.i,a.j)) (fun a=>y a.i) :=
  Can.first.then_do (q.reindex During.i)

abbrev Row := Port.Row F.K
abbrev edgeNet := a edgesTy
def net (r : Row) : edgeNet.Cell := Tape.tab r.size (fun i=>edges (r.edges i))

structure Bounded (M : Nat) (r : Row) : Prop where
  size : r.size ≤ M
  length : ∀ j, j<r.size → (r.edges j).length ≤ M
  words : ∀ j, j<r.size → ∀ e, e∈r.edges j → e.mask ≤ M ∧ e.rank ≤ M

def lineCost (r : Row) (q : Nat) :=
  r.block + Bill.total (fun j=>(r.edges (q*r.block+j)).length) r.block

theorem blockFit (r : Row) {q j : Nat} (hq : q < r.size / r.block) (hj : j < r.block) :
    q*r.block+j < r.size := by
  have hi := Port.below hq hj
  rw [Nat.div_mul_cancel (show r.block ∣ r.size from r.aligned)] at hi
  exact hi

variable {g h d q M : ι→Nat} {v : ι→Rows.Saved F.K} {r : ι→Row}
theorem lineCode (V : At mode B s (storeTy cl) x (fun i=>store (v i)))
    (T : At mode B s xorTy x (fun i=>table (F:=F) (g i)))
    (S : At mode B s w x (fun i=>2^g i)) (sg : Small B (fun i=>2^g i))
    (H : At mode B s w x h) (D : At mode B s w x d) (sd : Small B d)
    (Q : At mode B s w x q) (E : At mode B s edgeNet x (fun i=>net (r i)))
    (N : At mode B s w x (fun i=>(r i).block))
    (hq : ∀ i, q i<(r i).size/(r i).block) (small : Small B M) (bnd : ∀ i, Bounded (M i) (r i)) :
    Can mode B s (TapeTy cl) x
      (fun i=>tape (Rows.line (Table.make (g i)) (2^g i) (v i) (h i) (d i)
        (Rows.encode (r i)) (r i).block (q i)))
      (fun i=>lineCost (r i) (q i)) := by
  let n i := (r i).block
  let J := During n
  let ix (a:J) := q a.i*n a.i+a.j
  let B' (a:J) := B a.i
  let input (a:J) := (x a.i,a.j)
  have inRange (a:J) : ix a < (r a.i).size := blockFit _ (hq a.i) a.hj
  have sn : Small B n := small.mono fun i=>Nat.le_trans
    (Nat.le_of_dvd (r i).positive (r i).aligned) (bnd i).size
  have sq : Small B q := small.mono fun i=>Nat.le_trans (Nat.le_of_lt (hq i))
    (Nat.le_trans (Nat.div_le_self ..) (bnd i).size)
  have pos : At mode B' (p s w) w input ix :=
    (pass (Q.wmul N (sq.mul sn)) n).wadd Can.second
      ((small.reindex During.i).mono fun a=>Nat.le_trans (Nat.le_of_lt (inRange a)) (bnd a.i).size)
  have es : At mode B' (p s w) edgesTy input (fun a=>edges ((r a.i).edges (ix a))) :=
    Can.pick (t:=edgesTy) (n:=fun a:J=>(r a.i).size) (fun a j=>edges ((r a.i).edges j))
      (pass E n) pos inRange
  have calcSum := sumCode (pass V n) (pass T n) (pass S n) (sg.reindex During.i) (pass H n)
    (pass D n) (sd.reindex During.i) es
    ((small.reindex During.i).mono (fun a=>(bnd a.i).length _ (inRange a)))
    (fun a=>M a.i) (small.reindex During.i) (fun a=>(bnd a.i).words _ (inRange a))
  let y (i:ι) (j:Nat) := Rows.sum (Table.make (g i)) (2^g i) (v i) (h i) (d i)
       ((r i).edges (q i*n i+j))
  have line := Can.tab (t:=c cl) (v:=y)
    (uB:=fun i j=>((r i).edges (q i*n i+j)).length) N calcSum sn
  refine (line.mono (W':=fun i=>lineCost (r i) (q i))
    (fun i=>by rw [Nat.zero_add];exact Nat.le_refl _)).congr fun i=>?_
  rw [tape,Rows.line,vecTab]
  unfold Tape.tab
  congr 1
  funext j
  unfold y
  dsimp only
  rw [Rows.encode,Rows.get_tab _ _ (blockFit _ (hq i) j.isLt)]
  rfl

#print axioms lineCode
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


abbrev ctxBank (a : ι→Context (F:=F) cl) :=
  (bank cl (action (σ:=F)) price).comap a
abbrev sizeOfFrame (a : ι→Context (F:=F) cl) := fun i=>2^(a i).job.k

def request (a : Context (F:=F) cl) (l : Nat) :=
  if l=0 then 0 else a.scalar * (2^(4*l)*Meter.cost 10000 l)

def answer (l : Nat) (z : Array F.K) := if l=0 then z else reference l z

def allowed (a : Context (F:=F) cl) (l : Nat) :=
  l=0 ∨ l<a.job.g ∧ Rows.dyadic l

variable {a : ι→Context (F:=F) cl} {l : ι→Nat} {z : ι→Array F.K}

theorem requestCode (ok : ∀ i, l i < (a i).job.g ∧ Rows.dyadic (l i))
    (sz : ∀ i, (z i).size = 2^(4*l i)) :
    Able mode (ctxBank a) (arg cl) (TapeTy cl)
      (fun i=>((4*l i,l i),tape (z i))) (fun i=>tape (reference (l i) (z i)))
      (fun _=>0) (fun i=>(a i).scalar*(2^(4*l i)*Meter.cost 10000 (l i))) := by
  refine ⟨.call,1,0,fun i=>?_⟩
  let v : Job := ⟨4*l i,l i,(ok i).2,Nat.le_refl _⟩
  let f := fun j=>Rows.get (z i) j 0
  have fit : v.k ≤ (a i).job.k :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt (ok i).1)) (a i).job.space
  have resp := (a i).ok v (ok i).1 fit f
  rw [priceEq] at resp
  have inp : tape (z i) = Tape.tab (2^(4*l i)) f := by
    refine Tape.ext_look (sz i) 0 fun j hj=>?_
    rw [Tape.look_tab,ite_eq_left (show j<2^(4*l i) by rwa [←sz])]
    exact vecLook id (z i) j 0
  have out : tape (reference (l i) (z i)) = Tape.tab (2^v.k) (action v f) := by
    rw [reference,tape,vecTab]
    rfl
  rw [inp,out]
  refine (resp.tick ?_).mono (Nat.le_refl _) (Nat.le_max_right ..)
  change (a i).scalar * (2^(4*l i) * Meter.cost 10000 (l i))+1 ≤
    1*(0+1)+(a i).scalar * (2^(4*l i) * Meter.cost 10000 (l i))
  omega

theorem chooseCode (ok : ∀ i, allowed (a i) (l i))
    (sz : ∀ i, (z i).size = 2^(4*l i)) :
    Able mode (ctxBank a) (arg cl) (TapeTy cl)
      (fun i=>((4*l i,l i),tape (z i))) (fun i=>tape (answer (l i) (z i)))
      (fun _=>0) (fun i=>request (a i) (l i)) := by
  let input (i:ι) : (arg cl).Cell := ((4*l i,l i),tape (z i))
  have test : Able mode (ctxBank a) (arg cl) w input l (fun _=>0) (fun _=>0) := Able.first.snd
  refine Able.mono (Able.ifz (W:=fun _=>0) (Z:=fun i=>request (a i) (l i)) test ?_ ?_)
    (fun _=>Nat.le_refl _) (fun _=>by omega)
  · exact Able.cong Able.second (fun _=>rfl)
      (fun i=>by dsimp only [input];rw [answer,ite_eq_left i.property])
  · let I := {i : ι // l i≠0}
    have use := requestCode (mode:=mode) (a:=fun i:I=>a i.val) (l:=fun i:I=>l i.val)
      (z:=fun i:I=>z i.val) (fun i=>(ok i.val).resolve_left i.property) (fun i=>sz i.val)
    refine Able.cong (use.mono (fun _=>Nat.le_refl _) (fun i=>?_)) (fun _=>rfl) ?_
    · rw [request,ite_eq_right i.property];exact Nat.le_refl _
    · intro i;rw [answer,ite_eq_right i.property]

theorem serveCode {W : ι→Nat} (read : At mode (sizeOfFrame a) s w x l)
    (line : Can mode (sizeOfFrame a) s (TapeTy cl) x (fun i=>tape (z i)) W)
    (ok : ∀ i, allowed (a i) (l i))
    (sz : ∀ i, (z i).size = 2^(4*l i)) :
    Able mode (ctxBank a) s (TapeTy cl) x (fun i=>tape (answer (l i) (z i)))
      W (fun i=>request (a i) (l i)) := by
  have lim : Small (sizeOfFrame a) (fun i=>4*l i) := (Small.self _).mono fun i=>by
    have space := (a i).job.space
    have high : (a i).job.k < sizeOfFrame a i := Nat.lt_two_pow_self
    rcases ok i with h|⟨h,_⟩ <;> omega
  have inp : Can mode (sizeOfFrame a) s (arg cl) x (fun i=>((4*l i,l i),tape (z i))) W :=
    (((Can.wc 4).wmul read lim).pair read).anyCost.pair line
  exact ((Able.of_can inp).comp (chooseCode ok sz)).mono (fun _=>Nat.le_refl _)
    (fun _=>by omega)

#print axioms serveCode
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


omit F in
theorem nativeTotal (f : Nat→Nat) (n : Nat) : Bill.total f n = Port.total n f := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Bill.Prefix.step,ih,Port.total]

omit F in
theorem mergeTotal (f g : Nat→Nat) (n : Nat) :
    Bill.total (fun i=>f i+g i) n = Bill.total f n+Bill.total g n := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Bill.Prefix.step,ih,Bill.Prefix.step f,Bill.Prefix.step g];omega

theorem lineTotal (r : Row) :
    Bill.total (lineCost r) (r.size/r.block) = r.size+r.count := by
  unfold lineCost
  rw [mergeTotal (fun _=>r.block),Bill.constant,
    Nat.div_mul_cancel (show r.block ∣ r.size from r.aligned)]
  simp only [nativeTotal]
  rw [←Port.split_total _ _ (fun i=>(r.edges i).length),
    Nat.div_mul_cancel (show r.block ∣ r.size from r.aligned)]
  rfl

variable {a : ι→Context (F:=F) cl} {n W Z : ι→Nat} {A : Type}

theorem assemble (f : A→t.Cell) (y : ι→Nat→A) (cost : ι→Nat→Nat)
    (count : At mode (sizeOfFrame a) s w x n) (small : Small (sizeOfFrame a) n)
    (rows : Able mode (ctxBank (fun d:During n=>a d.i)) (p s w) t
      (fun d=>(x d.i,d.j)) (fun d=>f (y d.i d.j))
      (fun d=>cost d.i d.j) (fun d=>Z d.i))
    (price : ∀ i, n i ≤ W i ∧ Bill.total (cost i) (n i) ≤ W i) :
    Able mode (ctxBank a) s (.a t) x (fun i=>vec f (Rows.tab (n i) (y i)))
      W (fun i=>n i*Z i) := by
  have b : Able mode (ctxBank a) s w x n (fun _=>0) (fun _=>0) := Able.of_can count
  have q := Able.tab (t:=t) (v:=fun i j=>f (y i j)) (Wb:=cost) (Zb:=fun i _=>Z i) b rows small
  refine Able.cong (q.weaken (W':=W) (Z':=fun i=>n i*Z i) ?_ ?_) (fun _=>rfl) ?_
  · refine ⟨2,fun i=>?_⟩
    dsimp only
    obtain ⟨u,v⟩ := price i
    omega
  · intro i;rw [Bill.constant,Nat.zero_add];exact Nat.le_refl _
  · intro i;rw [vecTab]

theorem repeatTab (f : A→t.Cell) (y : ι→Nat→A)
    (count : At mode (sizeOfFrame a) s w x n) (small : Small (sizeOfFrame a) n)
    (rows : Able mode (ctxBank (fun d:During n=>a d.i)) (p s w) t
      (fun d=>(x d.i,d.j)) (fun d=>f (y d.i d.j))
      (fun d=>W d.i) (fun d=>Z d.i))
    (positive : ∀ i, 0 < W i) :
    Able mode (ctxBank a) s (.a t) x (fun i=>vec f (Rows.tab (n i) (y i)))
      (fun i=>n i*W i) (fun i=>n i*Z i) :=
  assemble f y (fun i _=>W i) count small rows fun i=>
    ⟨Nat.le_mul_of_pos_right _ (positive i),Nat.le_of_eq (Bill.constant _ _)⟩

theorem repeatPure (f : A→t.Cell) (y : ι→Nat→A)
    (count : At mode B s w x n) (small : Small B n)
    (rows : Can mode (fun d:During n=>B d.i) (p s w) t
      (fun d=>(x d.i,d.j)) (fun d=>f (y d.i d.j)) (fun d=>W d.i))
    (positive : ∀ i, 0 < W i) :
    Can mode B s (.a t) x (fun i=>vec f (Rows.tab (n i) (y i))) (fun i=>n i*W i) := by
  have q := Can.tab (t:=t) (v:=fun i j=>f (y i j)) (uB:=fun i _=>W i) count rows small
  refine Can.congr (q.weaken (W':=fun i=>n i*W i) ?_) ?_
  · refine ⟨2,fun i=>?_⟩
    dsimp only
    rw [Bill.constant]
    have := Nat.le_mul_of_pos_right (n i) (positive i)
    omega
  · intro i;rw [vecTab]

#print axioms lineTotal
#print axioms repeatTab
#print axioms repeatPure
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


abbrev rowTy := p (p w w) (p w edgeNet)
def opcode (r : Row) : rowTy.Cell := ((r.width,r.block),r.size/r.block,net r)

structure Station (mode : Bool) (a : ι→Context (F:=F) cl) (s : Ty) (x : ι→s.Cell)
    (v : ι→Rows.Saved F.K) (r : ι→Row) (M : ι→Nat) : Prop where
  V : At mode (sizeOfFrame a) s (storeTy cl) x (fun i=>store (v i))
  T : At mode (sizeOfFrame a) s xorTy x (fun i=>table (F:=F) (a i).job.g)
  S : At mode (sizeOfFrame a) s w x (fun i=>2^(a i).job.g)
  R : At mode (sizeOfFrame a) s rowTy x (fun i=>opcode (r i))
  small : Small (sizeOfFrame a) M
  bnd : ∀ i, Bounded (M i) (r i)
  ok : ∀ i, allowed (a i) (r i).width

variable {a : ι→Context (F:=F) cl} {v : ι→Rows.Saved F.K} {r : ι→Row} {M h d n : ι→Nat}
theorem Station.extend (q : Station mode a s x v r M) (n : ι→Nat) :
    Station mode (fun j:During n=>a j.i) (p s w) (fun j=>(x j.i,j.j))
       (fun j=>v j.i) (fun j=>r j.i) (fun j=>M j.i) :=
  ⟨pass q.V n,pass q.T n,pass q.S n,pass q.R n,q.small.reindex During.i,
    fun i=>q.bnd i.i,fun i=>q.ok i.i⟩

def oneLine (g : Nat) (v : Rows.Saved F.K) (r : Row) (h d j : Nat) :=
  Rows.line (Table.make g) (2^g) v h d (Rows.encode r) r.block j
def columns (g : Nat) (v : Rows.Saved F.K) (r : Row) (h d : Nat) :=
  Rows.tab (r.size/r.block) (fun j=>answer r.width (oneLine g v r h d j))
def single (r : Row) := r.size + r.count
def toll (a : Context (F:=F) cl) (r : Row) := (r.size/r.block)*request a r.width

theorem smallS (a : ι→Context (F:=F) cl) :
    Small (sizeOfFrame a) (fun i=>2^(a i).job.g) :=
  (Small.self _).mono fun i=>Nat.pow_le_pow_right (by decide) (by have := (a i).job.space;omega)
theorem smallD (a : ι→Context (F:=F) cl) :
    Small (sizeOfFrame a) (fun i=>2^(2*(a i).job.g)) :=
  (Small.self _).mono fun i=>Nat.pow_le_pow_right (by decide) (by have := (a i).job.space;omega)

theorem columnsCode (q : Station mode a s x v r M)
    (H : At mode (sizeOfFrame a) s w x h) (D : At mode (sizeOfFrame a) s w x d)
    (sd : Small (sizeOfFrame a) d) :
    Able mode (ctxBank a) s (.a (TapeTy cl)) x
      (fun i=>vec tape (columns (a i).job.g (v i) (r i) (h i) (d i)))
      (fun i=>single (r i)) (fun i=>toll (a i) (r i)) := by
  let n i := (r i).size/(r i).block
  let y i j := answer (r i).width (oneLine (a i).job.g (v i) (r i) (h i) (d i) j)
  have sz : Small (sizeOfFrame a) n := q.small.mono fun i=>Nat.le_trans
    (Nat.div_le_self ..) (q.bnd i).size
  refine assemble (n:=n) (t:=TapeTy cl) (Z:=fun i=>request (a i) (r i).width)
    tape y (fun i=>lineCost (r i)) q.R.snd.fst sz ?_ ?_
  · have z := q.extend n
    have calcLine := lineCode z.V z.T z.S (smallS _) (pass H n) (pass D n)
      (sd.reindex During.i) (q:=fun j:During n=>j.j) Can.second
      (r:=fun j:During n=>r j.i) z.R.snd.snd z.R.fst.snd (fun j=>j.hj) z.small z.bnd
    exact serveCode (a:=fun j:During n=>a j.i) (l:=fun j:During n=>(r j.i).width)
      (z:=fun j:During n=>oneLine (a j.i).job.g (v j.i) (r j.i) (h j.i) (d j.i) j.j)
      z.R.fst.fst calcLine z.ok
      (fun _=>by simp [oneLine,Rows.line,Rows.tab,Port.Row.block])
  · intro i
    exact ⟨Nat.le_trans (Nat.div_le_self ..) (Nat.le_add_right ..),Nat.le_of_eq (lineTotal _)⟩

#print axioms columnsCode
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


variable {a : ι→Context (F:=F) cl} {v : ι→Rows.Saved F.K} {r : ι→Row} {M h : ι→Nat}
def layer (g : Nat) (v : Rows.Saved F.K) (r : Row) (h : Nat) :=
  Rows.tab (2^(2*g)) (fun d=>columns g v r h d)

theorem layerCode (q : Station mode a s x v r M)
    (H : At mode (sizeOfFrame a) s w x h)
    (D : At mode (sizeOfFrame a) s w x (fun i=>2^(2*(a i).job.g))) :
    Able mode (ctxBank a) s (.a (.a (TapeTy cl))) x
      (fun i=>vec (vec tape) (layer (a i).job.g (v i) (r i) (h i)))
      (fun i=>2^(2*(a i).job.g)*single (r i))
      (fun i=>2^(2*(a i).job.g)*toll (a i) (r i)) := by
  let n i := 2^(2*(a i).job.g)
  refine repeatTab (t:=.a (TapeTy cl)) (W:=fun i=>single (r i))
    (Z:=fun i=>toll (a i) (r i)) (vec tape)
    (fun i=>columns (a i).job.g (v i) (r i) (h i)) D (smallD a) ?_ ?_
  · exact columnsCode (q.extend n) (pass H n) (d:=fun j:During n=>j.j) Can.second
      (((smallD a).reindex During.i).mono fun j=>Nat.le_of_lt j.hj)
  · exact fun i=>Nat.lt_of_lt_of_le (r i).positive (Nat.le_add_right ..)

def saved (g H : Nat) (v : Rows.Saved F.K) (r : Row) :=
  Rows.save reference (Table.make g) (2^g) H (2^(2*g)) v (Rows.record r)

theorem savedEq (g H : Nat) (v : Rows.Saved F.K) (r : Row) :
    value (saved g H v r) = (r.block,vec (vec (vec tape)) (Rows.tab H (layer g v r))) := by
  unfold saved Rows.save Rows.record
  simp only [Rows.size_encode]
  rfl

theorem saveCode (q : Station mode a s x v r M)
    (H : At mode (sizeOfFrame a) s w x h) (sh : Small (sizeOfFrame a) h)
    (D : At mode (sizeOfFrame a) s w x (fun i=>2^(2*(a i).job.g))) :
    Able mode (ctxBank a) s (valueTy cl) x
      (fun i=>value (saved (a i).job.g (h i) (v i) (r i)))
      (fun i=>h i*(2^(2*(a i).job.g)*single (r i)))
      (fun i=>h i*(2^(2*(a i).job.g)*toll (a i) (r i))) := by
  let n i := 2^(2*(a i).job.g)
  have l := repeatTab (a:=a) (t:=.a (.a (TapeTy cl)))
    (W:=fun i=>n i*single (r i)) (Z:=fun i=>n i*toll (a i) (r i))
    (vec (vec tape)) (fun i=>layer (a i).job.g (v i) (r i)) H sh
    (layerCode (q.extend h) (h:=fun j:During h=>j.j) Can.second (pass D h))
    (fun i=>Nat.mul_pos (Nat.two_pow_pos _) (Nat.lt_of_lt_of_le (r i).positive (Nat.le_add_right ..)))
  refine Able.cong (Able.mono (Able.fork (Able.of_can q.R.fst.snd) l)
    (fun _=>Nat.le_of_eq (Nat.zero_add _)) (fun _=>Nat.le_of_eq (Nat.zero_add _))) (fun _=>rfl) ?_
  exact fun _=>(savedEq ..).symm

#print axioms saveCode
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


omit F in
theorem vecPush {A C : Type} (f : A→C) (v : Array A) (y : A) (z : C) :
    vec f (v.push y) = Tape.tab (v.size+1) (fun j=>
      if (if j<v.size then 1 else 0)=0 then f y else (vec f v).look j z) := by
  refine Tape.ext_look (by simp [vec,Tape.tab]) z ?_
  intro i hi
  have h : i<v.size+1 := by simpa [vec] using hi
  rw [Tape.look_tab,ite_eq_left h]
  unfold vec Tape.look
  dsimp only
  rw [dite_eq_left (by simpa using h)]
  by_cases lt : i<v.size
  · rw [ite_eq_left lt,ite_eq_right (by decide : ¬(1:Nat)=0),dite_eq_left lt]
    exact congrArg f (Array.getElem_push_lt lt)
  · have e : i=v.size := by omega
    rw [ite_eq_right lt,ite_eq_left rfl]
    subst i
    exact congrArg f (Array.getElem_push_eq ..)

variable {a : ι→Context (F:=F) cl} {v : ι→Rows.Saved F.K} {r : ι→Row} {M h : ι→Nat}
theorem appendCode {y : ι→Nat × Rows.Volume F.K}
    (V : At mode B s (storeTy cl) x (fun i=>store (v i)))
    (Y : At mode B s (valueTy cl) x (fun i=>value (y i)))
    (small : Small B (fun i=>(v i).size)) :
    Can mode B s (storeTy cl) x (fun i=>store ((v i).push (y i))) (fun i=>(v i).size+1) := by
  let b : Bench mode ι := ⟨B,s,x⟩
  let n i := (v i).size+1
  have len : At mode B s w x (fun i=>(v i).size) := V.len small
  have lim := small.add (Small.const _ 1)
  have rd : b.FreeWord n := ⟨(len.wadd (Can.wc 1) lim).toPoly _,lim⟩
  let out i j := if (if j<(v i).size then 1 else 0) = 0 then value (y i)
    else (store (v i)).look j (valueTy cl).pad
  have run : b.Moves n (storeTy cl) (fun i=>Tape.tab (n i) (out i)) :=
    arrayNow (t:=valueTy cl) rd out
      (Can.branch (Can.second.wlt (pass len n)) (pass Y n) ((pass V n).look Can.second))
  exact run.congr fun _=>(vecPush ..).symm

theorem stepCode (q : Station mode a s x v r M)
    (H : At mode (sizeOfFrame a) s w x h) (sh : Small (sizeOfFrame a) h)
    (D : At mode (sizeOfFrame a) s w x (fun i=>2^(2*(a i).job.g)))
    (sm : Small (sizeOfFrame a) (fun i=>(v i).size)) :
    Able mode (ctxBank a) s (storeTy cl) x
      (fun i=>store ((v i).push (saved (a i).job.g (h i) (v i) (r i))))
      (fun i=>h i*(2^(2*(a i).job.g)*single (r i))+((v i).size+1))
      (fun i=>h i*(2^(2*(a i).job.g)*toll (a i) (r i))) := by
  have run := saveCode q H sh D
  refine Able.mono (run.save (Able.of_can (appendCode
    (Can.first.then_do q.V) Can.second sm))) (fun _=>Nat.le_refl _) (fun _=>Nat.le_refl _)

#print axioms stepCode
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


def memory (g H : Nat) (v : Rows.Saved F.K) (rs : List Row) :=
  Rows.run reference (Table.make g) (2^g) H (2^(2*g)) (rs.map Rows.record) v
def state (g H : Nat) (v : Rows.Saved F.K) (rs : List Row) (j : Nat) :=
  memory g H v (rs.take j)

theorem memSize (g H : Nat) (v : Rows.Saved F.K) (rs : List Row) :
    (memory g H v rs).size = v.size + rs.length := by
  induction rs generalizing v with
  | nil=>rfl
  | cons r rs ih=>
    change (memory g H (v.push (saved g H v r)) rs).size = _
    rw [ih,Array.size_push,List.length_cons]
    omega

theorem memPush (g H : Nat) (v : Rows.Saved F.K) (rs : List Row) (r : Row) :
    memory g H v (rs++[r]) = (memory g H v rs).push (saved g H (memory g H v rs) r) := by
  induction rs generalizing v with
  | nil=>rfl
  | cons x rs ih=>exact ih (v.push (saved g H v x))

theorem stateStep (g H : Nat) (v : Rows.Saved F.K) (rs : List Row) {j : Nat} (hj : j<rs.length) :
    state g H v rs (j+1) = (state g H v rs j).push (saved g H (state g H v rs j) rs[j]) := by
  unfold state
  rw [List.take_succ_eq_append_getElem hj,memPush]

def chargeAt (rs : List Row) (f : Row→Nat) (j : Nat) := (rs[j]?.map f).getD 0

theorem chargeRead (rs : List Row) (f : Row→Nat) {j : Nat} (hj : j<rs.length) :
    chargeAt rs f j = f rs[j] := by
  rw [chargeAt,List.getElem?_eq_getElem hj];rfl

theorem chargeTotal (rs : List Row) (f : Row→Nat) :
    Bill.total (chargeAt rs f) rs.length = Port.bill f rs := by
  have plus (a : List Row) (r : Row) : Port.bill f (a++[r]) = Port.bill f a + f r := by
    induction a with
    | nil=>simp [Port.bill]
    | cons x a ih=>rw [List.cons_append,Port.bill,ih,Port.bill,Nat.add_assoc]
  have eq (n : Nat) (hn : n≤rs.length) :
      Bill.total (chargeAt rs f) n = Port.bill f (rs.take n) := by
    induction n with
    | zero=>rfl
    | succ n ih=>rw [Bill.Prefix.step,ih (by omega),chargeRead rs f hn,
        List.take_succ_eq_append_getElem hn,plus]
  simpa only [List.take_length] using eq rs.length (Nat.le_refl _)

#print axioms chargeTotal
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


def rowToll (a : Context (F:=F) cl) (H : Nat) (r : Row) :=
  H*(2^(2*a.job.g)*toll a r)
theorem totalToll (a : Context (F:=F) cl) (H : Nat) (rs : List Row) :
    Port.bill (rowToll a H) rs =
      a.scalar*Rows.tree rs (H*2^(2*a.job.g)) (fun w=>2^(4*w)*Meter.cost 10000 w) := by
  unfold Rows.tree
  induction rs with
  | nil=>simp [Port.bill]
  | cons r rs ih=>
    rw [Port.bill,Port.bill,ih,Nat.mul_add]
    congr 1
    unfold rowToll toll request
    by_cases h:r.width=0
    · simp [h]
    · rw [ite_eq_right h,ite_eq_right h]
      ac0
theorem allowedAt (a : Context (F:=F) cl) (rs : List Row) {D n : Nat} {sh : Port.Shape}
    (good : Port.Good a.job.g D rs n sh) (r : Row) (hr : r∈rs) : allowed a r.width := by
  induction rs generalizing n sh with
  | nil=>simp at hr
  | cons x rs ih=>
    rcases List.mem_cons.mp hr with eq|h
    · subst x; exact good.1.1
    · exact ih good.2 h
def sequence (rs : List Row) := vec opcode rs.toArray
def budget (g H : Nat) (rs : List Row) (j : Nat) :=
  chargeAt rs (Port.scans (H*2^(2*g))) j + (rs.length+2)
theorem fullBudget (g H : Nat) (rs : List Row) :
    Bill.total (budget g H rs) rs.length =
    Port.bill (Port.scans (H*2^(2*g))) rs + rs.length*(rs.length+2) := by
  unfold budget
  rw [mergeTotal (chargeAt _ _),chargeTotal,Bill.constant]
theorem stepBudget (g H : Nat) (v : Rows.Saved F.K) (rs : List Row)
    (first : v.size=1) {j : Nat} (hj : j<rs.length) :
    H*(2^(2*g)*single rs[j])+((state g H v rs j).size+1) ≤ budget g H rs j := by
  rw [budget,chargeRead _ _ hj,Port.scans,single,Nat.mul_assoc H _ (_+_),state,memSize,first,
    List.length_take]
  omega
#print axioms totalToll
#print axioms fullBudget
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


variable {a : ι→Context (F:=F) cl} {v : ι→Rows.Saved F.K} {rs : ι→List Row} {M h : ι→Nat}
def loopWork (g H : Nat) (xs : List Row) :=
  xs.length + Port.bill (Port.scans (H*2^(2*g))) xs + xs.length*(xs.length+2)
def loopFee (a : Context (F:=F) cl) (H : Nat) (xs : List Row) :=
  a.scalar*Rows.tree xs (H*2^(2*a.job.g)) (fun w=>2^(4*w)*Meter.cost 10000 w)

theorem executeCode
    (V : At mode (sizeOfFrame a) s (storeTy cl) x (fun i=>store (v i)))
    (T : At mode (sizeOfFrame a) s xorTy x (fun i=>table (F:=F) (a i).job.g))
    (S : At mode (sizeOfFrame a) s w x (fun i=>2^(a i).job.g))
    (R : At mode (sizeOfFrame a) s (.a rowTy) x (fun i=>sequence (rs i)))
    (H : At mode (sizeOfFrame a) s w x h) (sh : Small (sizeOfFrame a) h)
    (D : At mode (sizeOfFrame a) s w x (fun i=>2^(2*(a i).job.g)))
    (small : Small (sizeOfFrame a) M) (sn : Small (sizeOfFrame a) (fun i=>(rs i).length))
    (first : ∀ i, (v i).size=1)
    (bnd : ∀ i r, r∈rs i → Bounded (M i) r)
    (ok : ∀ i r, r∈rs i → allowed (a i) r.width) :
    Able mode (ctxBank a) s (storeTy cl) x
      (fun i=>store (memory (a i).job.g (h i) (v i) (rs i)))
      (fun i=>loopWork (a i).job.g (h i) (rs i))
      (fun i=>loopFee (a i) (h i) (rs i)) := by
  let n i := (rs i).length
  let J := During n
  let g i := (a i).job.g
  let data i j := state (g i) (h i) (v i) (rs i) j
  let y i j := store (data i j)
  let r (z:J) := (rs z.i)[z.j]'z.hj
  let input (z:J) := (x z.i,z.j,y z.i z.j)
  let src := p s (p w (storeTy cl))

  have read : At mode (sizeOfFrame a) s w x n := by
    have lim : Small (sizeOfFrame a) (fun i=>(sequence (rs i)).len) := by
      simpa only [sequence,vecLen] using sn
    exact (R.len lim).congr fun _=>vecLen _ _
  have row (z:J) : r z ∈ rs z.i := List.getElem_mem z.hj
  have st : Station mode (fun z:J=>a z.i) src input (fun z=>data z.i z.j)
      r (fun z=>M z.i) :=
    ⟨Can.second.snd,move (u:=storeTy cl) T n y,move (u:=storeTy cl) S n y,
      ((move (u:=storeTy cl) R n y).look Can.second.fst).congr
        (fun z=>listPick _ _ _ _ z.hj),small.reindex During.i,
      fun z=>bnd z.i _ (row z),fun z=>ok z.i _ (row z)⟩
  have mem : Small (sizeOfFrame (fun z:J=>a z.i)) (fun z:J=>(data z.i z.j).size) :=
    ((Small.const _ 1).add (sn.reindex During.i)).mono fun z=>by
      simp only [data,state,memSize,first,List.length_take]
      omega
  have one := stepCode st (move (u:=storeTy cl) H n y) (sh.reindex During.i)
    (move (u:=storeTy cl) D n y) mem
  let wc i := budget (g i) (h i) (rs i)
  let zc i := chargeAt (rs i) (rowToll (a i) (h i))
  have step : Able mode (ctxBank (fun z:J=>a z.i)) src (storeTy cl) input
      (fun z=>y z.i (z.j+1)) (fun z=>wc z.i z.j) (fun z=>zc z.i z.j) := by
    refine Able.cong (one.mono (W':=fun z:J=>wc z.i z.j) (Z':=fun z:J=>zc z.i z.j)
      (fun z=>stepBudget _ _ _ _ (first z.i) z.hj)
      (fun z=>Nat.le_of_eq (chargeRead (rs z.i) (rowToll (a z.i) (h z.i)) z.hj).symm))
      (fun _=>rfl) ?_
    intro z
    exact congrArg store (stateStep _ _ _ _ z.hj).symm

  have run := Able.loop (b:=ctxBank a) (t:=storeTy cl) (v:=y) (Wb:=wc) (Zb:=zc)
    (Able.of_can read) (Able.of_can V) step sn
  refine Able.mono (Able.cong run (fun _=>rfl) ?_) ?_ ?_
  · intro i; simp only [y,data,n,state,List.take_length,g]
  · intro i; simp only [wc,g,n,fullBudget,loopWork,Nat.zero_add,Nat.add_assoc,Nat.le_refl]
  · intro i; simp only [zc,n,chargeTotal,totalToll,loopFee,Nat.zero_add,Nat.le_refl]

#print axioms executeCode
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


omit F in
theorem entryBound (u : Nat→Nat) {i n : Nat} (h : i<n) : u i ≤ Port.total n u := by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [Port.total]
    by_cases done : i=n
    · subst i;exact Nat.le_add_left ..
    · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

theorem legalBounds {g D n M : Nat} {sh : Port.Shape} {rs : List Row}
    (good : Port.Good g D rs n sh) (room : D≤M) (old : ∀ a, a≤n → sh a≤M)
    (price : Port.bill (Port.scans 1) rs≤M) :
    ∀ r, r∈rs → Bounded M r := by
  induction rs generalizing n sh with
  | nil=>simp
  | cons x rs ih=>
    rw [Port.bill,Port.scans,Nat.one_mul] at price
    intro r hr
    rcases List.mem_cons.mp hr with eq|h
    · subst r
      refine ⟨by omega,fun j hj=>?_,fun j hj e he=>?_⟩
      · exact Nat.le_trans (entryBound (fun j=>(x.edges j).length) hj) (show x.count≤M by omega)
      · obtain ⟨p,q,z⟩ := good.1.2 j hj e he
        exact ⟨Nat.le_trans (Nat.le_of_lt z) room,Nat.le_trans (Nat.le_of_lt q) (old _ p)⟩
    · refine ih good.2 (fun a ha=>?_) (by omega) r h
      unfold Port.put
      split
      · omega
      · exact old _ (by omega)

abbrev scriptTy := p (p w w) (a rowTy)
def script (p : Rows.Recipe F.K) : scriptTy.Cell := ((p.B,p.out),sequence p.rows)

abbrev Sized (u : Job) (p : Rows.Recipe F.K) (c : Nat) :=
  Port.bill (Port.scans 1) p.rows ≤ c*2^(2*u.g)
def room (u : Job) (c : Nat) := (c+1)*2^(2*u.g)
theorem bounds (u : Job) (p : Rows.Recipe F.K) (c : Nat)
    {half : F.K} (good : Rows.Correct half u.g p) (h : Sized u p c) :
    ∀ r∈p.rows, Bounded (room u c) r := by
  have space : 2^(2*u.g) ≤ room u c := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact legalBounds good.fit.valid space
    (fun _ _=>Nat.le_trans (Nat.le_of_dvd (Nat.two_pow_pos _) good.divisor) space)
    (Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.le_succ _)))

abbrev LargeJob (G : Nat) := {u : Job // G ≤ u.g}
def Generated (mode : Bool) (G : Nat) (f : Nat→Rows.Recipe F.K) (prep : Nat→Nat) : Prop :=
  Can mode (fun i:LargeJob G=>2^i.val.k) keyTy scriptTy (fun i=>key i.val)
    (fun i=>script (f i.val.g)) (fun i=>prep i.val.g)

#print axioms bounds
#print axioms Generated
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Offset
def bump (n : Nat) (e : Port.Edge F.K) : Port.Edge F.K := {e with src:=n+e.src}

def shift (n : Nat) (r : Row) : Row :=
  {r with edges:=fun j=>(r.edges j).map (bump n)}

def stream (n : Nat) (rs : List Row) : List rowTy.Cell :=
  rs.map (fun r=>opcode (shift n r))



theorem opcodeCopy (r : Row) (n a : Nat) (sh : Port.Shape) :
    opcode (shift n (r.copy a a 1 sh Nat.zero_lt_one)) = opcode (shift (n+a) r) := by
  have h : net (shift n (r.copy a a 1 sh Nat.zero_lt_one)) = net (shift (n+a) r) := by
    refine Tape.ext_look (by simp [net,shift,Port.Row.copy,Tape.tab]) edgesTy.pad ?_
    intro j hj
    have lt : j<r.size := by simpa [net,Tape.tab,shift,Port.Row.copy] using hj
    simp only [net,shift,Port.Row.copy,Nat.one_mul,Tape.look_tab,ite_eq_left lt,
      Nat.div_eq_of_lt lt,Nat.mod_eq_of_lt lt,List.map_map]
    apply congrArg edges
    apply List.map_congr_left
    intro e _
    simp only [Function.comp_apply,bump,Port.Edge.copy,Nat.zero_mul,Nat.zero_add,Port.tau]
    by_cases z : e.src=0
    · simp [z]
    · simp [z,Nat.add_assoc]
  rw [opcode,opcode,h]
  simp [shift,Port.Row.copy,Port.Row.block]

theorem splice (rs : List Row) (n a j : Nat) (sh : Port.Shape) :
    stream n (Port.splice a a 1 Nat.zero_lt_one rs j sh) = stream (n+a) rs := by
  induction rs generalizing j sh with
  | nil=>rfl
  | cons r rs ih=>
    rw [Port.splice,stream,stream,List.map_cons,List.map_cons,opcodeCopy]
    exact congrArg (List.cons _) (ih _ _)

variable {k m g : Nat} (a b : Port.Box F.K k m g)
theorem serial (n : Nat) :
    stream n (a.serial b).rows =
      stream n a.rows ++ stream (n+a.rows.length) b.rows := by
  change stream n (a.rows ++ b.place a.rows.length a.rows.length) = _
  rw [stream,List.map_append]
  exact congrArg (List.append _) (splice ..)

def flatten : List (Port.Box F.K k m g) → Nat → List rowTy.Cell
  | [],_=>[]
  | bx::ps,n=>stream n bx.rows ++ flatten ps (n+bx.rows.length)

theorem chain (ps : List (Port.Box F.K k m g)) (n : Nat) :
    stream n (Port.Box.chain ps).rows = flatten ps n := by
  induction ps generalizing n with
  | nil=>rfl
  | cons p ps ih=>rw [Port.Box.chain,serial,flatten,ih]

@[simp] theorem zero (r : Row) : shift 0 r = r := by
  have e : bump (F:=F) 0 = id := by funext t; simp [bump]
  simp [shift,e]

theorem base (rs : List Row) :
    sequence rs = vec id (stream 0 rs).toArray := by
  simp only [stream,zero]
  refine Tape.ext_look (by simp [sequence,vec]) rowTy.pad ?_
  intro i hi
  have lt : i<rs.length := by simpa [sequence,vec] using hi
  rw [sequence,listPick _ _ _ _ lt,listPick _ _ _ _ (by simpa using lt),List.getElem_map]
  rfl

theorem plain {bits : Nat} (prog : Port.Box F.K (2*g) (2^bits) g) :
    script (Meter.emit prog) = ((2^bits,prog.rows.length),sequence prog.rows) := by
  have eq : sequence (prog.place 0 0) = sequence prog.rows := by
    rw [base,base,Port.Box.place,splice,Nat.zero_add]
  have dest : prog.dest 0 0 = prog.rows.length := by
    rw [Port.Box.atTail,Port.Box.place_length,Nat.zero_add]
  rw [script,Meter.emit]
  dsimp only
  rw [eq,dest]

theorem pack {bits : Nat} (ps : List (Port.Box F.K (2*g) (2^bits) g)) :
    script (Meter.emit (Port.Box.chain ps)) =
      ((2^bits,(flatten ps 0).length),vec id (flatten ps 0).toArray) := by
  rw [plain,base,← chain]
  simp [stream]

#print axioms opcodeCopy
#print axioms chain
#print axioms plain
#print axioms pack
end Offset
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Offset

variable {n M W : ι→Nat}
theorem materialize (y : ι→Tape t.Cell) (fee : ι→Nat→Nat)
    (N : At mode B s w x n) (sn : Small B n)
    (sz : ∀ i, (y i).len=n i)
    (rows : Can mode (fun j:During n=>B j.i) (p s w) t (fun j=>(x j.i,j.j))
      (fun j=>(y j.i).look j.j t.pad) (fun j=>fee j.i j.j))
    (cost : ∀ i,n i+Bill.total (fee i) (n i) ≤ W i) :
    Can mode B s (a t) x y W := by
  have r := Can.tab (t:=t) (v:=fun i j=>(y i).look j t.pad) (uB:=fee) N rows sn
  refine (r.mono (W':=W) (fun i=>by rw [Nat.zero_add];exact cost i)).congr ?_
  intro i
  refine Tape.ext_look (sz i).symm t.pad ?_
  intro j hj
  have lt : j<n i := hj
  rw [Tape.look_tab,ite_eq_left lt]

variable {es : ι→List (Port.Edge F.K)}
theorem edgeCode (N : At mode B s w x n) (sn : Small B n) (sm : Small B M)
    (E : At mode B s edgesTy x (fun i=>edges (es i)))
    (size : ∀ i, (es i).length ≤ M i)
    (bound : ∀ i e,e∈es i → e.src ≤ M i) :
    Can mode B s edgesTy x (fun i=>edges ((es i).map (bump (n i)))) (fun i=>(es i).length) := by
  let len i := (es i).length
  have sl : Small B len := sm.mono size
  have L : At mode B s w x len := by
    have z : Small B (fun i=>(edges (es i)).len) := by
      simpa only [edges,vecLen] using sl
    exact (E.len z).congr (fun _=>vecLen _ _)
  refine materialize (t:=edgeTy) _ (fun _ _=>0) L sl
    (fun i=>by simp only [edges,vecLen,List.length_map];rfl) ?_
    (fun i=>by simp [len])
  let e (j:During len) := (es j.i)[j.j]'j.hj
  have read : At mode (fun j:During len=>B j.i) (p s w) edgeTy
      (fun j=>(x j.i,j.j)) (fun j=>edge (e j)) :=
    ((pass E len).look Can.second).congr (fun j=>listPick _ _ _ _ j.hj)
  have srcBound : Small (fun j:During len=>B j.i) (fun j=>(e j).src) :=
    (sm.reindex During.i).mono (fun j=>bound j.i _ (List.getElem_mem j.hj))
  have src := (pass N len).wadd read.fst.fst ((sn.reindex During.i).add srcBound)
  refine ((src.pair read.fst.snd).pair read.snd).congr ?_
  intro j
  rw [edges,listPick _ _ _ _ (by simpa only [List.length_map] using j.hj),List.getElem_map]
  rfl

variable {r : ι→Row}
theorem rowCode (N : At mode B s w x n) (sn : Small B n) (sm : Small B M)
    (R : At mode B s rowTy x (fun i=>opcode (r i)))
    (size : ∀ i, (r i).size ≤ M i)
    (len : ∀ i j,j<(r i).size → ((r i).edges j).length ≤ M i)
    (bound : ∀ i j,j<(r i).size → ∀ e,e∈(r i).edges j → e.src ≤ M i) :
    Can mode B s rowTy x (fun i=>opcode (shift (n i) (r i))) (fun i=>single (r i)) := by
  let width i := (r i).size
  have sw : Small B width := sm.mono size
  have L : At mode B s w x width := R.snd.snd.len sw
  have E : At mode (fun j:During width=>B j.i) (p s w) edgesTy
      (fun j=>(x j.i,j.j)) (fun j=>edges ((r j.i).edges j.j)) := by
    refine ((pass R.snd.snd width).look Can.second).congr ?_
    intro j
    change (net (r j.i)).look j.j edgesTy.pad = _
    rw [net,Tape.look_tab,ite_eq_left j.hj]
  have out := edgeCode (pass N width) (sn.reindex During.i) (sm.reindex During.i) E
    (fun j=>len j.i j.j j.hj) (fun j=>bound j.i j.j j.hj)
  have nets : Can mode B s edgeNet x (fun i=>net (shift (n i) (r i)))
      (fun i=>single (r i)) := by
    refine materialize (t:=edgesTy) _ (fun i j=>((r i).edges j).length) L sw
      (fun _=>rfl) (out.congr ?_) (fun i=>?_)
    · intro j
      erw [net,Tape.look_tab,ite_eq_left j.hj]
      rfl
    · rw [nativeTotal];exact Nat.le_refl _
  exact (R.fst.weaken (Dom.const _ 0)).pair ((R.snd.fst.weaken (Dom.const _ 0)).pair nets)

variable {rs : ι→List Row}
theorem streamCode (N : At mode B s w x n) (sn : Small B n) (sm : Small B M)
    (R : At mode B s (.a rowTy) x (fun i=>sequence (rs i)))
    (price : ∀ i, Port.bill (Port.scans 1) (rs i) ≤ M i)
    (bound : ∀ i r,r∈rs i → ∀ j,j<r.size → ∀ e,e∈r.edges j → e.src ≤ M i) :
    Can mode B s (.a rowTy) x (fun i=>vec id (stream (n i) (rs i)).toArray)
      (fun i=>(rs i).length+Port.bill (Port.scans 1) (rs i)) := by
  let len i := (rs i).length
  have sl : Small B len := sm.mono (fun i=>Nat.le_trans (Rows.Raw.listSize _) (price i))
  have L : At mode B s w x len := by
    have z : Small B (fun i=>(sequence (rs i)).len) := by simpa only [sequence,vecLen] using sl
    exact (R.len z).congr (fun _=>vecLen _ _)
  let r (j:During len) := (rs j.i)[j.j]'j.hj
  have read : At mode (fun j:During len=>B j.i) (p s w) rowTy
      (fun j=>(x j.i,j.j)) (fun j=>opcode (r j)) :=
    ((pass R len).look Can.second).congr (fun j=>listPick _ _ _ _ j.hj)
  have mx (j:During len) : (r j).size+(r j).count ≤ M j.i := by
    have eq := chargeRead (rs j.i) (Port.scans 1) j.hj
    have le := entryBound (chargeAt (rs j.i) (Port.scans 1)) j.hj
    rw [eq,←nativeTotal,chargeTotal,Port.scans,Nat.one_mul] at le
    exact Nat.le_trans le (price _)
  have out := rowCode (pass N len) (sn.reindex During.i) (sm.reindex During.i) read
    (fun j=>Nat.le_trans (Nat.le_add_right ..) (mx j))
    (fun j _ lt=>Nat.le_trans (entryBound (fun k=>((r j).edges k).length) lt)
      (Nat.le_trans (Nat.le_add_left ..) (mx j)))
    (fun j=>bound j.i _ (List.getElem_mem j.hj))
  refine materialize (t:=rowTy) _ (fun i=>chargeAt (rs i) (Port.scans 1)) L sl
    (fun i=>by simp only [stream,vecLen,List.length_map];rfl) ?_
    (fun i=>by unfold len;rw [chargeTotal];exact Nat.le_refl _)
  refine Can.congr (out.mono (fun j=>?_)) ?_
  · rw [chargeRead _ _ j.hj,Port.scans,Nat.one_mul]
    exact Nat.le_refl _
  · intro j
    rw [stream,listPick _ _ _ _ (by simpa only [List.length_map] using j.hj),List.getElem_map]
    rfl

#print axioms edgeCode
#print axioms rowCode
#print axioms streamCode
end Offset
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Offset

theorem lenCode {xs : ι→List t.Cell} (A : At mode B s (.a t) x (fun i=>vec id (xs i).toArray))
    (small : Small B (fun i=>(xs i).length)) :
    At mode B s w x (fun i=>(xs i).length) := by
  have lim : Small B (fun i=>(vec id (xs i).toArray).len) := by simpa only [vecLen] using small
  exact (A.len lim).congr (fun _=>vecLen _ _)

theorem concatCode {xs ys : ι→List t.Cell}
    (A : At mode B s (.a t) x (fun i=>vec id (xs i).toArray))
    (C : At mode B s (.a t) x (fun i=>vec id (ys i).toArray))
    (sa : Small B (fun i=>(xs i).length)) (sc : Small B (fun i=>(ys i).length)) :
    Can mode B s (.a t) x (fun i=>vec id (xs i++ys i).toArray)
      (fun i=>(xs i).length+(ys i).length) := by
  let n i := (xs i).length+(ys i).length
  have L := lenCode A sa
  have sn : Small B n := sa.add sc
  have N := L.wadd (lenCode C sc) sn
  have sk : Small (fun k:During n=>B k.i) (fun k=>k.j) :=
    (sn.reindex During.i).mono fun k=>Nat.le_of_lt k.hj
  have I : At mode (fun k:During n=>B k.i) (p s w) w
      (fun k=>(x k.i,k.j)) (fun k=>k.j) := Can.second
  have Z := I.wsub (pass L n) (sk.mono fun _=>Nat.sub_le _ _)
  have R := Can.branch (I.wlt (pass L n)) ((pass C n).look Z) ((pass A n).look I)
  refine materialize (t:=t) _ (fun _ _=>0) N sn (fun i=>by simp only [vecLen,List.length_append])
    (R.congr ?_) (fun i=>by simp)
  intro k
  have lt : k.j < (xs k.i ++ ys k.i).length := by simpa only [List.length_append] using k.hj
  rw [listPick _ _ _ _ lt]
  by_cases left : k.j < (xs k.i).length
  · rw [ite_eq_left left,ite_eq_right (by decide : ¬(1:Nat)=0),List.getElem_append_left left,
      listPick _ _ _ _ left]
  · have right : k.j-(xs k.i).length < (ys k.i).length := by
      rw [List.length_append] at lt
      omega
    rw [ite_eq_right left,ite_eq_left rfl,List.getElem_append_right (Nat.le_of_not_gt left),
      listPick _ _ _ _ right]

theorem srcBound (rs : List Row) {g D n : Nat} {sh : Port.Shape}
    (good : Port.Good g D rs n sh) :
    ∀ r, r∈rs → ∀ j,j<r.size → ∀ e,e∈r.edges j → e.src ≤ n+rs.length := by
  induction rs generalizing n sh with
  | nil=>simp
  | cons z zs ih=>
    intro r hr j hj e he
    rw [List.length_cons]
    rcases List.mem_cons.mp hr with eq|mem
    · subst r
      exact Nat.le_trans (good.1.2 j hj e he).1 (Nat.le_add_right ..)
    · have h := ih good.2 r mem j hj e he
      omega

variable {k m g : ι→Nat}
    {u v : ∀ i, Port.Box F.K (k i) (m i) (g i)}

theorem serialCode
    (A : At mode B s (.a rowTy) x (fun i=>sequence (u i).rows))
    (C : At mode B s (.a rowTy) x (fun i=>sequence (v i).rows))
    (sa : Small B (fun i=>(u i).fee)) (sc : Small B (fun i=>(v i).fee)) :
    Can mode B s (.a rowTy) x (fun i=>sequence ((u i).serial (v i)).rows)
      (fun i=>((u i).serial (v i)).fee) := by
  let n i := (u i).rows.length
  let M i := (v i).fee
  have sn : Small B n := sa.mono fun _=>Rows.Raw.listSize _
  have N : At mode B s w x n := by
    have b : Small B (fun i=>(sequence (u i).rows).len) := by simpa only [sequence,vecLen] using sn
    exact (A.len b).congr (fun _=>vecLen _ _)
  have raw := streamCode N sn sc C (fun _=>Nat.le_refl _)
    (fun i r hr j hj e he=>Nat.le_trans (srcBound _ (v i).good r hr j hj e he)
      (by rw [Nat.zero_add];exact Rows.Raw.listSize _))
  let front i := stream 0 (u i).rows
  let back i := stream (n i) (v i).rows
  have sf : Small B (fun i=>(front i).length) := by simpa only [front,stream,List.length_map] using sn
  have sb : Small B (fun i=>(back i).length) := by
    simp only [back,stream,List.length_map]
    exact sc.mono fun _=>Rows.Raw.listSize _
  have first : At mode B s (.a rowTy) x (fun i=>vec id (front i).toArray) :=
    A.congr fun _=>base _
  have app := concatCode (s:=p s (.a rowTy))
    (x:=fun i=>(x i,vec id (back i).toArray))
    (Can.first.then_do first) Can.second sf sb
  refine Can.congr ((raw.save app).weaken (W':=fun i=>((u i).serial (v i)).fee) ?_) ?_
  · refine ⟨3,fun i=>?_⟩
    dsimp only
    rw [Port.Box.serial_fee]
    simp only [front,back,stream,List.length_map,Port.Box.fee]
    have a := Rows.Raw.listSize (u i).rows
    have b := Rows.Raw.listSize (v i).rows
    omega
  · intro i
    rw [base,serial,Nat.zero_add]

#print axioms srcBound
#print axioms concatCode
#print axioms serialCode
end Offset
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Copy
open Offset

def prior (rs : List Row) (j : Nat) :=
  (((sequence rs).look (j-1) rowTy.pad).2.2).len
def shape (m : Nat) (rs : List Row) (j : Nat) :=
  if j=0 then m else prior rs j

theorem priorHit (rs : List Row) (j : Nat) (hj : j<rs.length) :
    prior rs (j+1) = rs[j].size := by
  unfold prior sequence
  rw [Nat.add_sub_cancel,listPick _ _ _ _ hj]
  rfl

theorem priorBound (rs : List Row) (j : Nat) :
    prior rs j ≤ Port.bill (Port.scans 1) rs := by
  by_cases h : j-1 < rs.length
  · have eq := chargeRead rs (Port.scans 1) h
    have le := entryBound (chargeAt rs (Port.scans 1)) h
    rw [eq,←nativeTotal,chargeTotal,Port.scans,Nat.one_mul] at le
    rw [prior,sequence,listPick _ _ _ _ h]
    exact Nat.le_trans (Nat.le_add_right ..) le
  · have ge : ¬j-1 < (sequence rs).len := by simpa [sequence,vecLen] using h
    rw [prior,Tape.look,dite_eq_right ge]
    exact Nat.zero_le _

theorem shapeBound (rs : List Row) (j m : Nat) :
    shape m rs j ≤ m + Port.bill (Port.scans 1) rs := by
  unfold shape
  split
  · exact Nat.le_add_right ..
  · exact Nat.le_trans (priorBound _ _) (Nat.le_add_left ..)

theorem rebase {g D L : Nat} (hL : 0<L) (sh : Port.Shape)
    (xs : List Row) {p : Nat} {a : Port.Shape} (good : Port.Good g D xs p a)
    (live : ∀ i, i≤p → a i=sh i) (later : ∀ j (hj:j<xs.length), sh (p+j+1)=xs[j].size) :
    Port.splice 0 0 L hL xs p a = xs.map (fun r=>r.copy 0 0 L sh hL) ∧
    ∀ r ∈ xs, ∀ j, j<r.size → ∀ e ∈ r.edges j, e.rank<sh e.src := by
  induction xs generalizing p a with
  | nil => simp [Port.splice]
  | cons r rs ih =>
    have ok (j : Nat) (hj : j<r.size) (e : Port.Edge F.K) (he : e∈r.edges j) :
        e.src≤p ∧ e.rank<sh e.src := by
      have z := good.1.2 j hj e he
      rw [←live _ z.1]
      exact ⟨z.1,z.2.1⟩
    have eq : r.copy 0 0 L a hL = r.copy 0 0 L sh hL := by
      unfold Port.Row.copy
      congr 1
      funext j
      apply List.map_congr_left
      intro e he
      unfold Port.Edge.copy
      rw [live e.src (ok _ (Nat.mod_lt j r.positive) e he).1]

    have next := ih good.2 (fun i hi=>by
      unfold Port.put
      split
      · subst i;exact (later 0 (by simp)).symm
      · exact live i (by omega)) (fun j hj=>by
        rw [show p+1+j+1=p+(j+1)+1 by omega]
        exact later (j+1) (by simpa using hj))
    constructor
    · rw [Port.splice,List.map_cons,eq,next.1]
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | h
      · exact fun j hj e he=>(ok j hj e he).2
      · exact next.2 _ h

theorem allRows {g k m L : Nat} (v : Port.Box F.K k m g) (pos : 0<L) :
    (v.across pos).rows = v.rows.map (fun r=>r.copy 0 0 L (shape m v.rows) pos) ∧
    ∀ r ∈ v.rows, ∀ j, j<r.size → ∀ e ∈ r.edges j, e.rank<shape m v.rows e.src :=
  rebase pos _ _ v.good (fun j hj=>by rw [show j=0 by omega]; rfl)
    (fun j hj=>by rw [Nat.zero_add,shape,ite_eq_right (by omega),priorHit _ _ hj])
#print axioms allRows

end Copy
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Copy
open Offset

variable {m u : ι→Nat} {rs : ι→List Row} {es : ι→List (Port.Edge F.K)}
abbrev price (rs : List Row) := Port.bill (Port.scans 1) rs

theorem edgeCode (M : At mode B s w x m) (U : At mode B s w x u)
    (Y : At mode B s (.a rowTy) x (fun i=>sequence (rs i)))
    (E : At mode B s edgesTy x (fun i=>edges (es i)))
    (sm : Small B m) (su : Small B u) (sf : Small B (fun i=>price (rs i)))
    (size : ∀ i,(es i).length ≤ price (rs i))
    (ok : ∀ i e, e∈es i → e.src ≤ price (rs i) ∧ e.rank < shape (m i) (rs i) e.src) :
    Can mode B s edgesTy x
      (fun i=>edges ((es i).map (fun e=>e.copy 0 0 (u i) (shape (m i) (rs i)))))
      (fun i=>(es i).length) := by
  let len i := (es i).length
  have sl : Small B len := sf.mono size
  have L : At mode B s w x len := by
    have z : Small B (fun i=>(edges (es i)).len) := by
      simpa only [edges,vecLen] using sl
    exact (E.len z).congr (fun _=>vecLen _ _)
  refine materialize (t:=edgeTy) _ (fun _ _=>0) L sl
    (fun i=>by simp only [edges,vecLen,List.length_map];rfl) ?_
    (fun i=>by simp [len])
  let e (j:During len) := (es j.i)[j.j]'j.hj
  have read : At mode (fun j:During len=>B j.i) (p s w) edgeTy
      (fun j=>(x j.i,j.j)) (fun j=>edge (e j)) :=
    ((pass E len).look Can.second).congr (fun j=>listPick _ _ _ _ j.hj)
  have valid (j:During len) := ok j.i (e j) (List.getElem_mem j.hj)
  have src : Small (fun j:During len=>B j.i) (fun j=>(e j).src) :=
    (sf.reindex During.i).mono (fun j=>(valid j).1)
  have idx := read.fst.fst.wsub (Can.wc 1) src.sub
  have sz := ((pass Y len).look idx).snd.snd.len
    ((sf.reindex During.i).mono (fun j=>priorBound (rs j.i) (e j).src))
  have stride := Can.branch read.fst.fst (pass M len) sz
  have ss : Small (fun j:During len=>B j.i)
      (fun j=>shape (m j.i) (rs j.i) (e j).src) :=
    ((sm.add sf).reindex During.i).mono fun j=>shapeBound _ _ _
  have base := (pass U len).wmul stride ((su.reindex During.i).mul ss)
  have rank := base.wadd read.fst.snd (((su.reindex During.i).mul ss).add
    (ss.mono fun j=>Nat.le_of_lt (valid j).2))
  refine ((read.fst.fst.pair rank).pair read.snd).congr ?_
  intro j
  rw [edges,listPick _ _ _ _ (by simpa only [List.length_map] using j.hj),List.getElem_map]
  have same : Port.tau 0 0 (e j).src = (e j).src := by unfold Port.tau;split<;>omega
  change ((_,_),_) = ((Port.tau 0 0 (e j).src,_),_)
  rw [same]
  rfl
#print axioms edgeCode

end Copy
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Copy
open Offset

variable {m L : ι→Nat} {rs : ι→List Row} {r : ι→Row}
theorem rowCode (pos : ∀ i, 0<L i)
    (M : At mode B s w x m) (C : At mode B s w x L)
    (Y : At mode B s (.a rowTy) x (fun i=>sequence (rs i)))
    (R : At mode B s rowTy x (fun i=>opcode (r i)))
    (sm : Small B m) (sl : Small B L) (sf : Small B (fun i=>price (rs i)))
    (size : ∀ i, single (r i) ≤ price (rs i))
    (ok : ∀ i j, j<(r i).size → ∀ e ∈ (r i).edges j, e.src ≤ price (rs i) ∧
        e.rank < shape (m i) (rs i) e.src) :
    Can mode B s rowTy x
      (fun i=>opcode ((r i).copy 0 0 (L i) (shape (m i) (rs i)) (pos i)))
      (fun i=>single ((r i).copy 0 0 (L i) (shape (m i) (rs i)) (pos i))) := by
  let v i := (r i).copy 0 0 (L i) (shape (m i) (rs i)) (pos i)
  let n i := (v i).size
  have sr : Small B (fun i=>(r i).size) :=
    sf.mono (fun i=>Nat.le_trans (Nat.le_add_right ..) (size i))
  have A : At mode B s w x (fun i=>(r i).size) := R.snd.snd.len sr
  have sn : Small B n := sl.mul sr
  have N : At mode B s w x n := C.wmul A sn
  have sj : Small (fun j:During n=>B j.i) (fun j=>j.j) :=
    (sn.reindex During.i).mono (fun j=>Nat.le_of_lt j.hj)
  have J : At mode (fun j:During n=>B j.i) (p s w) w
      (fun j=>(x j.i,j.j)) (fun j=>j.j) := Can.second
  let d (j:During n) := j.j % (r j.i).size
  have lt (j:During n) : d j<(r j.i).size := Nat.mod_lt _ (r j.i).positive
  have E : At mode (fun j:During n=>B j.i) (p s w) edgesTy
      (fun j=>(x j.i,j.j)) (fun j=>edges ((r j.i).edges (d j))) := by
    refine ((pass R.snd.snd n).look (J.wmod (pass A n) sj.mod)).congr ?_
    intro j
    change (net (r j.i)).look (d j) edgesTy.pad = _
    rw [net,Tape.look_tab,ite_eq_left (lt j)]
  have Z := edgeCode (pass M n) (J.wdiv (pass A n) sj.div) (pass Y n) E
    (sm.reindex During.i) sj.div (sf.reindex During.i)
    (fun j=>Nat.le_trans (entryBound (fun k=>((r j.i).edges k).length) (lt j))
      (Nat.le_trans (Nat.le_add_left ..) (size j.i))) (fun j=>ok j.i _ (lt j))
  have nets : Can mode B s edgeNet x (fun i=>net (v i))
      (fun i=>single (v i)) := by
    refine materialize (t:=edgesTy) _ (fun i j=>((v i).edges j).length) N sn
      (fun _=>rfl) ?_ (fun i=>?_)
    · refine Can.congr (Z.mono (fun j=>?_)) ?_
      · simp only [v,Port.Row.copy,List.length_map,d,Nat.le_refl]
      · intro j
        rw [net,Tape.look_tab,ite_eq_left j.hj]
        rfl
    · rw [nativeTotal];exact Nat.le_refl _
  exact R.fst.anyCost.pair ((N.wdiv R.fst.snd sn.div).anyCost.pair nets)
#print axioms rowCode

end Copy
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Copy
open Offset

theorem acrossCode {k m g L : ι→Nat}
    (v : ∀ i, Port.Box F.K (k i) (m i) (g i)) (pos : ∀ i, 0<L i)
    (M : At mode B s w x m) (C : At mode B s w x L)
    (Y : At mode B s (.a rowTy) x (fun i=>sequence (v i).rows))
    (sm : Small B m) (sl : Small B L) (sf : Small B (fun i=>(v i).fee)) :
    Can mode B s (.a rowTy) x (fun i=>sequence ((v i).across (pos i)).rows)
      (fun i=>L i*(v i).fee) := by
  let len i := (v i).rows.length
  let res i := (v i).across (pos i)
  have slen : Small B len := sf.mono (fun i=>Rows.Raw.listSize _)
  have A : At mode B s w x len := by
    have z : Small B (fun i=>(sequence (v i).rows).len) := by
      simpa only [sequence,vecLen] using slen
    exact (Y.len z).congr (fun _=>vecLen _ _)
  let r (j:During len) := (v j.i).rows[j.j]'j.hj
  have read : At mode (fun j:During len=>B j.i) (p s w) rowTy
      (fun j=>(x j.i,j.j)) (fun j=>opcode (r j)) :=
    ((pass Y len).look Can.second).congr (fun j=>listPick _ _ _ _ j.hj)
  have mx (j:During len) : single (r j) ≤ price (v j.i).rows := by
    have eq := chargeRead (v j.i).rows (Port.scans 1) j.hj
    have le := entryBound (chargeAt (v j.i).rows (Port.scans 1)) j.hj
    rw [eq,←nativeTotal,chargeTotal,Port.scans,Nat.one_mul] at le
    exact le
  have out := rowCode (fun j=>pos j.i) (pass M len) (pass C len) (pass Y len) read
    (sm.reindex During.i) (sl.reindex During.i) (sf.reindex During.i) mx
    (fun j d hd e he=>by
      have a := srcBound _ (v j.i).good _ (List.getElem_mem j.hj) d hd e he
      rw [Nat.zero_add] at a
      exact ⟨Nat.le_trans a (Rows.Raw.listSize _),
        (allRows (v j.i) (pos j.i)).2 _ (List.getElem_mem j.hj) d hd e he⟩)
  have eq (i : ι) : (res i).rows.length = len i := by
    rw [show (res i).rows = _ from (allRows (v i) (pos i)).1,List.length_map]
  have cost : Dom (fun i=>L i*(v i).fee) (fun i=>len i+(res i).fee) :=
    (Dom.of_le (fun i=>Nat.le_trans (Rows.Raw.listSize _)
      (Nat.le_mul_of_pos_left _ (pos i)))).add (Dom.of_le fun i=>Nat.le_of_eq
        ((v i).acrossFee (pos i) 1 id).1)
  refine Can.weaken (W:=fun i=>len i+(res i).fee) ?_ cost
  refine materialize (t:=rowTy) _ (fun i=>chargeAt (res i).rows (Port.scans 1)) A slen
    (fun i=>by rw [sequence,vecLen];exact eq i) ?_
    (fun i=>by rw [←eq i,chargeTotal]; exact Nat.le_refl _)
  have hit (j:During len) : j.j<(res j.i).rows.length := by rw [eq];exact j.hj
  refine Can.congr (out.mono (fun j=>?_)) ?_
  · rw [chargeRead _ _ (hit j),Port.scans,Nat.one_mul]
    simp only [res,(allRows (v j.i) (pos j.i)).1,List.getElem_map]
    exact Nat.le_refl _
  · intro j
    rw [sequence,listPick _ _ _ _ (hit j)]
    simp only [res,(allRows (v j.i) (pos j.i)).1,List.getElem_map]
    rfl
#print axioms acrossCode

end Copy
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

theorem oneCell {A : Type} {W : ι→Nat} (f : A→t.Cell) (y : ι→A)
    (Y : Can mode B s t x (fun i=>f (y i)) W) :
    Can mode B s (.a t) x (fun i=>vec f #[y i]) W := by
  have cnt : At mode B s w x (fun _=>1) := Can.wc 1
  have a := Can.tab (t:=t) (v:=fun i _=>f (y i)) (uB:=fun i _=>W i) cnt
    (Can.first.then_do (Y.reindex During.i)) (Small.const B 1)
  refine Can.congr (a.weaken (W':=W) ?_) ?_
  · refine ⟨2,fun i=>?_⟩
    dsimp only
    rw [Bill.constant]
    omega
  · intro i
    simpa using (vecPush f #[] (y i) t.pad).symm

variable {h d j out : ι→Nat} {v : ι→Rows.Saved F.K} {z : ι→Rows.Tape F.K}

theorem drainCode (H : At mode B s w x h) (D : At mode B s w x d)
    (J : At mode B s w x j) (sh : Small B h) (sd : Small B d) (sj : Small B j)
    (O : At mode B s w x out) (V : At mode B s (storeTy cl) x (fun i=>store (v i))) :
    Can mode B s (TapeTy cl) x
      (fun i=>tape (Rows.drain (h i) (j i) (d i) (out i) (v i))) (fun i=>h i*d i*j i) := by
  let n i := h i*j i*d i
  have sn : Small B n := (sh.mul sj).mul sd
  have N : At mode B s w x n := (H.wmul J (sh.mul sj)).wmul D sn
  have si : Small (fun k:During n=>B k.i) (fun k=>k.j) :=
    (sn.reindex During.i).mono fun k=>Nat.le_of_lt k.hj
  have I : At mode (fun k:During n=>B k.i) (p s w) w
      (fun k=>(x k.i,k.j)) (fun k=>k.j) := Can.second
  have a := fetchCode (pass V n) (pass O n)
    (I.wdiv (pass (D.wmul J (sd.mul sj)) n) si.div)
    (I.wmod (pass D n) si.mod)
    ((I.wdiv (pass D n) si.div).wmod (pass J n) si.div.mod) si.div.mod
  have b := repeatPure (t:=c cl) (W:=fun _=>1) id
    (fun i k=>Rows.fetch (v i) (out i) (k/(d i*j i)) (k%d i) ((k/d i)%j i))
    N sn (a.weaken (Dom.const _ 0)) (fun _=>Nat.zero_lt_one)
  rw [show (fun i=>n i*1)=(fun i=>h i*d i*j i) by
      funext i;unfold n;rw [Nat.mul_one,Nat.mul_right_comm]] at b
  exact b

theorem loadLine {u : ι→Nat} (H : At mode B s w x h) (D : At mode B s w x d)
    (J : At mode B s w x j) (U : At mode B s w x u)
    (sh : Small B h) (sd : Small B d) (sj : Small B j) (su : Small B u)
    (X : At mode B s (TapeTy cl) x (fun i=>tape (z i))) :
    Can mode B s (a (TapeTy cl)) x
      (fun i=>vec tape (Rows.tab (j i) fun k=>
        #[Rows.get (z i) ((h i*j i+k)*d i+u i) 0])) j := by
  have sk : Small (fun k:During j=>B k.i) (fun k=>k.j) :=
    (sj.reindex During.i).mono fun k=>Nat.le_of_lt k.hj
  have s1 := ((sh.mul sj).reindex During.i).add sk
  have s2 := s1.mul (sd.reindex During.i)
  have ix := (((pass (H.wmul J (sh.mul sj)) j).wadd Can.second s1).wmul
    (pass D j) s2).wadd (pass U j) (s2.add (su.reindex During.i))
  let read (k:During j) := Rows.get (z k.i) ((h k.i*j k.i+k.j)*d k.i+u k.i) 0
  have elt := lookDefault (t:=c cl) (f:=id) 0 rfl (pass X j) ix
  have row := oneCell (t:=c cl) id read elt
  have line := repeatPure (t:=TapeTy cl) (W:=fun _=>1) tape
    (fun i k=>#[Rows.get (z i) ((h i*j i+k)*d i+u i) 0]) J sj
    (row.weaken (Dom.const _ 0)) (fun _=>Nat.zero_lt_one)
  simpa only [Nat.mul_one] using line

theorem loadPlane (H : At mode B s w x h) (D : At mode B s w x d)
    (J : At mode B s w x j) (sh : Small B h) (sd : Small B d) (sj : Small B j)
    (pj : ∀ i, 0<j i) (X : At mode B s (TapeTy cl) x (fun i=>tape (z i))) :
    Can mode B s (a (a (TapeTy cl))) x
      (fun i=>vec (vec tape) (Rows.tab (d i) fun u=>Rows.tab (j i) fun k=>
        #[Rows.get (z i) ((h i*j i+k)*d i+u) 0])) (fun i=>d i*j i) := by
  have su : Small (fun k:During d=>B k.i) (fun k=>k.j) :=
    (sd.reindex During.i).mono fun k=>Nat.le_of_lt k.hj
  have line := loadLine (pass H d) (pass D d) (pass J d) Can.second
    (sh.reindex During.i) (sd.reindex During.i) (sj.reindex During.i) su (pass X d)
  exact repeatPure (t:=a (TapeTy cl)) (W:=j) (vec tape)
    (fun i u=>Rows.tab (j i) fun k=>#[Rows.get (z i) ((h i*j i+k)*d i+u) 0]) D sd line pj

theorem loadCode (H : At mode B s w x h) (D : At mode B s w x d)
    (J : At mode B s w x j) (sh : Small B h) (sd : Small B d) (sj : Small B j)
    (pd : ∀ i, 0<d i) (pj : ∀ i, 0<j i)
    (X : At mode B s (TapeTy cl) x (fun i=>tape (z i))) :
    Can mode B s (storeTy cl) x
      (fun i=>store (Rows.load (h i) (d i) (j i) (z i))) (fun i=>h i*d i*j i) := by
  have su : Small (fun k:During h=>B k.i) (fun k=>k.j) :=
    (sh.reindex During.i).mono fun k=>Nat.le_of_lt k.hj
  have plane := loadPlane Can.second (pass D h) (pass J h)
    su (sd.reindex During.i) (sj.reindex During.i) (fun k=>pj k.i) (pass X h)
  let block i r := Rows.tab (d i) fun u=>Rows.tab (j i) fun k=>
    #[Rows.get (z i) ((r*j i+k)*d i+u) 0]
  have vol := repeatPure (t:=a (a (TapeTy cl))) (W:=fun i=>d i*j i)
    (vec (vec tape)) block H sh plane (fun i=>Nat.mul_pos (pd i) (pj i))
  have width : At mode B s w x (fun _=>1) := Can.wc 1
  have result := oneCell (t:=valueTy cl) value
    (fun i=>(1,Rows.tab (h i) (block i))) (width.fork vol)
  rw [show (fun i=>0+h i*(d i*j i))=(fun i=>h i*d i*j i) by
      funext i;rw [Nat.zero_add,Nat.mul_assoc]] at result
  exact result

#print axioms oneCell
#print axioms drainCode
#print axioms loadPlane
#print axioms loadCode
end
end HalitZiyaKARTALNative71
end


section
namespace EntryClock.Instance.Ribbon
open Lean.Grind Port Port.Box PaperCompact



abbrev Profile := List (Nat × Nat)
variable {K : Type} {k m g : Nat}
def profile (rs : List (Row K)) : Profile := rs.map fun r=>(r.width,r.size)
def shapeOf (A : Box K k m g) := profile A.rows

theorem profileLength (rs : List (Row K)) : (profile rs).length = rs.length :=
  List.length_map _
theorem profileSplice (rs : List (Row K)) (p a n : Nat) (s : Shape) :
    profile (Port.splice p a 1 (by decide) rs n s) = profile rs := by
  induction rs generalizing n s with
  | nil => rfl
  | cons r rs ih =>
    rw [Port.splice,show profile (r.copy p a 1 s (by decide) :: _) =
      (r.width,1*r.size)::profile (Port.splice p a 1 (by decide) rs (n+1) (put s (n+1) r.size)) from rfl,
      Nat.one_mul,ih]
    rfl

theorem serialShape (A B : Box K k m g) :
    shapeOf (A.serial B) = shapeOf A ++ shapeOf B := by
  have h : profile (B.place A.rows.length A.rows.length) = profile B.rows := profileSplice ..
  unfold shapeOf profile at *
  rw [serial,List.map_append,h]

variable [CommRing K]
theorem pairShape (A B : Box K k m g) (pos : 0<m) :
    shapeOf (together A B) = shapeOf A ++ shapeOf B ++ [(0,m)] := by
  unfold together
  rw [mix,dite_eq_left pos]
  have h (C : Box K k m g) (p : Nat) : profile (C.place p 0) = profile C.rows :=
    profileSplice ..
  unfold shapeOf profile at *
  simp only [liveMix,stage,List.map_append,h,List.map_nil,List.append_nil,
    List.map_cons,Port.Box.join]

omit [CommRing K] in
theorem oneShape (f : Feed K m) (A : Box K k m g) (pos : 0<m) :
    shapeOf (mix [(f,A)]) = shapeOf A ++ [(0,m)] := by
  rw [mix,dite_eq_left pos]
  have h : profile (A.place 0 0) = profile A.rows := profileSplice ..
  unfold shapeOf profile at *
  simp only [liveMix,stage,List.map_append,h,List.map_nil,List.append_nil,
    List.map_cons,Port.Box.join]



structure Pieces (K : Type) (k m g : Nat) where
  before : Box K k m g
  after : Box K k m g
  low : Box K k m g
  high : Box K k m g
  sink : Box K k m g
  rise : Box K k m g
  outer : Box K k m g

namespace Pieces
variable (a : Pieces K k m g)
def box := whole a.before a.after a.low a.high a.sink a.rise a.outer

def plan : Profile :=
  shapeOf a.before ++ shapeOf a.sink ++ shapeOf a.low ++
  shapeOf a.low ++ shapeOf a.rise ++ shapeOf a.after ++ shapeOf a.high ++
  [(0,m)] ++ shapeOf a.outer ++ [(0,m)]

theorem schedule (pos : 0<m) : profile a.box.rows = a.plan := by
  change shapeOf a.box = _
  unfold box whole plan
  simp only [pairShape _ _ pos,serialShape,List.append_assoc]

theorem size (pos : 0<m) :
    a.box.rows.length = a.before.rows.length + a.sink.rows.length + 2*a.low.rows.length +
      a.rise.rows.length + a.after.rows.length + a.high.rows.length + a.outer.rows.length + 2 := by
  rw [←profileLength,a.schedule pos,plan]
  simp only [shapeOf,List.length_append,profileLength,List.length_cons,List.length_nil]
  omega

#print axioms schedule
#print axioms size
end Pieces
end EntryClock.Instance.Ribbon
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Active
open EntryClock.Instance.Ribbon
variable {U n m k g : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

abbrev Code (mode : Bool) (B U : ι→Nat) (s : Ty) (x : ι→s.Cell)
    (A : ∀ i, Port.Box F.K (k i) (m i) (g i)) :=
  PolyCan mode B U s (.a rowTy) x (fun i=>sequence (A i).rows)

theorem serial (limit : Small B U)
    (left : Code mode B U s x A) (right : Code mode B U s x C)
    (sum : Small U (fun i=>((A i).serial (C i)).fee)) :
    Code mode B U s x (fun i=>(A i).serial (C i)) := by
  have sa : Small U (fun i=>(A i).fee) := sum.mono fun i=>by
    rw [Port.Box.serial_fee]; exact Nat.le_add_right ..
  have sc : Small U (fun i=>(C i).fee) := sum.mono fun i=>by
    rw [Port.Box.serial_fee]; exact Nat.le_add_left ..
  exact Can.pipe (Can.pair left right) (PolyCan.of_can
    (Offset.serialCode (u:=A) (v:=C) Can.first Can.second (sa.trans limit) (sc.trans limit)) sum)


theorem expand {α : Type} (f : α→t.Cell) (ys : List α) :
    vec f ys.toArray = vec id (ys.map f).toArray := by
  refine Tape.ext_look (by simp [vec]) t.pad ?_
  intro i hi
  have lt : i<ys.length := by simpa [vec] using hi
  rw [listPick _ _ _ _ lt,listPick _ _ _ _ (by simpa using lt),List.getElem_map]
  rfl

theorem append {α : Type} (f : α→t.Cell) {ys zs : ι→List α}
    (limit : Small B U)
    (left : PolyCan mode B U s (.a t) x (fun i=>vec f (ys i).toArray))
    (right : PolyCan mode B U s (.a t) x (fun i=>vec f (zs i).toArray))
    (ly : Small U (fun i=>(ys i).length)) (lz : Small U (fun i=>(zs i).length)) :
    PolyCan mode B U s (.a t) x (fun i=>vec f ((ys i)++(zs i)).toArray) := by
  have s₁ : Small U (fun i=>((ys i).map f).length) := by simpa only [List.length_map] using ly
  have s₂ : Small U (fun i=>((zs i).map f).length) := by simpa only [List.length_map] using lz
  have p := Can.pair (left.congr (fun i=>expand f (ys i))) (right.congr (fun i=>expand f (zs i)))
  refine Can.pipe p ?_
  refine (PolyCan.of_can (Offset.concatCode (t:=t) Can.first Can.second
    (s₁.trans limit) (s₂.trans limit)) (s₁.add s₂)).congr ?_
  intro i
  rw [expand f,List.map_append]

theorem singleton {α : Type} (f : α→t.Cell) (y : ι→α)
    (Y : PolyCan mode B U s t x (fun i=>f (y i))) :
    PolyCan mode B U s (.a t) x (fun i=>vec f [y i].toArray) := by
  obtain ⟨d,h⟩ := Y
  exact ⟨d,oneCell f y h⟩

theorem listing {α : Type} (f : α→t.Cell) (ys : ι→List α)
    (limit : Small B U)
    (N : PolyCan mode B U s w x n) (sn : Small U n)
    (len : ∀ i, (ys i).length = n i)
    (out : PolyCan mode (fun j:During n=>B j.i) (fun j=>U j.i) (p s w) t
      (fun j=>(x j.i,j.j)) (fun j=>f ((ys j.i)[j.j]'(by rw [len]; exact j.hj)))) :
    PolyCan mode B U s (.a t) x (fun i=>vec f (ys i).toArray) := by
  let e i k := (vec f (ys i).toArray).look k t.pad
  have v := PolyCan.tab (t:=t) (v:=e) N
    (out.congr (fun j=>(listPick f (ys j.i) j.j t.pad (by rw [len];exact j.hj)).symm))
    (sn.trans limit) sn
  refine v.congr ?_
  intro i
  refine Tape.ext_look (by rw [vecLen,len];rfl) t.pad ?_
  intro j hj
  change j<n i at hj
  rw [Tape.look_tab,ite_eq_left hj]

theorem lift {y : ι→t.Cell} (Y : PolyCan mode B U s t x y) (n : ι→Nat) :
    PolyCan mode (fun j:During n=>B j.i) (fun j=>U j.i) (p s w) t
      (fun j=>(x j.i,j.j)) (fun j=>y j.i) :=
  Can.pipe Can.first (Y.reindex During.i)

theorem length {α : Type} {f : α→t.Cell} {ys : ι→List α}
    (Y : PolyCan mode B U s (.a t) x (fun i=>vec f (ys i).toArray))
    (sy : Small B (fun i=>(ys i).length)) :
    PolyCan mode B U s w x (fun i=>(ys i).length) :=
  (Y.len (by simpa only [vecLen] using sy)).congr (fun _=>vecLen _ _)

#print axioms serial
#print axioms append
#print axioms listing

end Active
end
end HalitZiyaKARTALNative71
end


section
namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open AxisTensor Modulus Parcel DigitArith ReelKit Spectral SumRing Festival PlainAxis Dual
open Pro9.B10.Q64

noncomputable section
variable [F : Venue] [Char0]
variable (G A : Nat) (bits generate : Nat → Nat)
    (program : ∀ w, Port.Box F.K (2*w) (2^(bits w)) w)
local notation "Half" => PaperCompact.Division.inv (division (F:=F)) 1
local notation "Make" => fun w => Meter.emit (program w)
local notation "Chosen" => Rows.Raw.choose (Half) G (Make)
local notation "Setup" => Rows.Raw.setup G (Make) generate




theorem supplyDFT [Quarter] [PhaseLaw] [Dual] [Reflect]
    (large : ∀ j, G ≤ 2^j →
      Meter.Supply (Half) j (bits (2^j)) A (generate (2^j)) (program (2^j)))
    (code : ∀ cl mode, Realizes mode cl (Chosen) (Setup)) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) :=
  exactDFT (Meter.supplyFamily (Half) G A bits generate program large) code


local notation "Full" => fun w => generate w + Port.bill (Port.scans 1) (Rows.Recipe.rows (Meter.emit (program w)))

theorem largeTransfer {cl : Paint} {mode : Bool}
    (code : LargeCode mode cl G (Make) (Full)) :
    LargeCode mode cl G (Chosen) (Setup) := by
  unfold LargeCode Pro8.MixedLifts.Carries at code ⊢
  refine Able.weaken (Able.cong code (fun _=>rfl) (fun i => ?_))
    (Dom.of_le (fun i=>?_)) (fun i=>?_)
  · unfold raw
    simp only [Rows.Raw.choose,ite_eq_right (Nat.not_lt.mpr i.1.property)]
  · simp only [ordinary,Rows.Raw.choose,Rows.Raw.setup,
      ite_eq_right (Nat.not_lt.mpr i.1.property),Nat.le_refl]
  · simp only [childBill,Rows.Raw.choose,ite_eq_right (Nat.not_lt.mpr i.1.property),Nat.le_refl]



theorem largeDFT [Quarter] [PhaseLaw] [Dual] [Reflect]
    (large : ∀ j, G ≤ 2^j →
      Meter.Supply (Half) j (bits (2^j)) A (generate (2^j)) (program (2^j)))
    (code : ∀ cl mode, LargeCode mode cl G (Make) (Full)) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) := by
  have ok := Meter.supplyFamily (Half) G A bits generate program large
  exact exactDFT ok (fun cl mode=>dispatch ok (largeTransfer G bits generate program (code cl mode)))

#print axioms supplyDFT
#print axioms largeDFT
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Offset
open Port.Box
abbrev blockTy := a (a rowTy)
variable {k m g : Nat}
def parts (ps : List (Port.Box F.K k m g)) : blockTy.Cell :=
  vec (fun b=>sequence b.rows) ps.toArray
def back (ps : List (Port.Box F.K k m g)) (j : Nat) :=
  Port.Box.chain (ps.drop (ps.length-j))

theorem backFee (ps : List (Port.Box F.K k m g)) (j : Nat) :
    (back ps j).fee ≤ (Port.Box.chain ps).fee := by
  unfold back
  generalize ps.length-j = n
  induction n generalizing ps with
  | zero=>simp
  | succ n ih=>
    cases ps with
    | nil=>simp
    | cons z zs=>
      rw [List.drop_succ_cons,Port.Box.chain,serial_fee]
      exact Nat.le_trans (ih zs) (Nat.le_add_left ..)

theorem backStep (ps : List (Port.Box F.K k m g)) {j : Nat} (hj : j<ps.length) :
    back ps (j+1) = (ps[ps.length-(j+1)]'(by omega)).serial (back ps j) := by
  unfold back
  rw [List.drop_eq_getElem_cons (by omega : ps.length-(j+1)<ps.length),
    show ps.length-(j+1)+1=ps.length-j by omega,Port.Box.chain]

theorem start (ps : List (Port.Box F.K k m g)) :
    (parts ps).look ps.length (a rowTy).pad = sequence (back ps 0).rows := by
  rw [back,Nat.sub_zero,List.drop_length,Port.Box.chain]
  unfold parts Tape.look
  dsimp only [vec]
  erw [dite_eq_right (by simp : ¬ps.length < ps.toArray.size)]
  exact (vecEmpty opcode).symm

variable {k' m' g' : ι→Nat} {ps : ∀ i, List (Port.Box F.K (k' i) (m' i) (g' i))}
theorem chainCode
    (A : At mode B s blockTy x (fun i=>parts (ps i)))
    (sn : Small B (fun i=>(ps i).length)) (sf : Small B (fun i=>(Port.Box.chain (ps i)).fee)) :
    Can mode B s (.a rowTy) x (fun i=>sequence (Port.Box.chain (ps i)).rows)
      (fun i=>(ps i).length*((Port.Box.chain (ps i)).fee+1)) := by
  let n i := (ps i).length
  let J := During n
  let st i j := sequence (back (ps i) j).rows
  let fee i := (Port.Box.chain (ps i)).fee
  let input (z:J) := (x z.i,z.j,st z.i z.j)
  let ty := p s (p w (a rowTy))
  let B' (z:J) := B z.i
  have N : At mode B s w x n := by
    have z : Small B (fun i=>(parts (ps i)).len) := by simpa only [parts,vecLen] using sn
    exact (A.len z).congr fun _=>vecLen _ _
  have initial : At mode B s (.a rowTy) x (fun i=>st i 0) :=
    (A.look N).congr fun _=>start _
  let pos (z:J) := n z.i - (z.j+1)
  have idx (z:J) : pos z < (ps z.i).length := by
    have h : z.j<n z.i := z.hj
    change n z.i-(z.j+1)<n z.i
    omega
  let head (z:J) := (ps z.i)[pos z]'(idx z)
  let tail (z:J) := back (ps z.i) z.j
  have L : At mode B' ty w input (fun z=>n z.i) := move (u:=a rowTy) N n st
  have P : At mode B' ty w input pos := by
    have S : Small B' (fun z=>z.j+1) := (sn.reindex During.i).mono fun z=>z.hj
    exact L.wsub (Can.second.fst.wadd (Can.wc 1) S)
      ((sn.reindex During.i).mono fun _=>Nat.sub_le _ _)
  have H : At mode B' ty (.a rowTy) input (fun z=>sequence (head z).rows) :=
    ((move (u:=a rowTy) A n st).look P).congr fun z=>listPick _ _ _ _ (idx z)
  have T : At mode B' ty (.a rowTy) input (fun z=>sequence (tail z).rows) := Can.second.snd
  have lim (z:J) : ((head z).serial (tail z)).fee ≤ fee z.i := by
    have b := backFee (ps z.i) (z.j+1)
    rw [backStep _ z.hj] at b
    exact b
  have hf : Small B' (fun z=>(head z).fee) :=
    (sf.reindex During.i).mono fun z=>by
      have h := lim z
      rw [serial_fee] at h
      exact Nat.le_trans (Nat.le_add_right ..) h
  have tf : Small B' (fun z=>(tail z).fee) :=
    (sf.reindex During.i).mono fun z=>backFee _ _
  have body : Can mode B' ty (.a rowTy) input (fun z=>st z.i (z.j+1)) (fun z=>fee z.i) := by
    refine ((serialCode H T hf tf).mono lim).congr ?_
    intro z
    unfold st
    rw [backStep _ z.hj]
  have run := Can.loop (t:=.a rowTy) (v:=st) (uB:=fun i _=>fee i) N initial body sn
  refine Can.congr (run.mono (W':=fun i=>(ps i).length*((Port.Box.chain (ps i)).fee+1)) ?_) ?_
  · intro i
    simp only [Bill.constant,n,fee,Nat.mul_add,Nat.mul_one,Nat.zero_add]
    omega
  · intro i
    simp [st,back,n]

#print axioms backStep
#print axioms chainCode
end Offset
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


namespace Query
variable {A C : Type} {Q n : ι→Nat}
def item (l : ι→List A) (d : During (fun i=>(l i).length)) :=
  (l d.i)[d.j]'d.hj
theorem materialize (f : A→t.Cell) (l : ι→List A)
    (read : Can mode B s w x (fun i=>(l i).length) Q)
    (small : Small B (fun i=>(l i).length)) (pos : ∀ i, 0<Q i)
    (get : Can mode (fun d:During (fun i=>(l i).length)=>B d.i) (p s w) t
      (fun d=>(x d.i,d.j)) (fun d=>f (item l d)) (fun d=>Q d.i)) :
    Can mode B s (.a t) x (fun i=>vec f (l i).toArray)
      (fun i=>(1+(l i).length)*Q i) := by
  let out (i:ι) (j:Nat) : t.Cell := if h:j<(l i).length then f (l i)[j] else t.pad
  have a := Can.tab (v:=out) (t:=t) (uB:=fun i _=>Q i) read
    (get.congr (fun d=>by simp only [out,dite_eq_left d.hj,item])) small
  refine Can.congr (a.weaken (W':=fun i=>(1+(l i).length)*Q i) ?_) ?_
  · refine ⟨2,fun i=>?_⟩
    dsimp only
    rw [Bill.constant,Nat.add_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_right (l i).length (pos i)
    omega
  · intro i
    refine Tape.ext_look (vecLen f (l i)).symm t.pad fun j hj=>?_
    have h : j<(l i).length := hj
    rw [Tape.look_tab,ite_eq_left h,listPick _ _ _ _ h];simp only [out,dite_eq_left h]

omit F in
theorem chargeFactored (r : Port.Row A) (Q : Nat) :
    Bill.total (fun j=>(1+(r.edges j).length)*Q) r.size = (r.size+r.count)*Q := by
  rw [Bill.total_mul (fun j=>1+(r.edges j).length),mergeTotal (fun _=>1),
    Bill.constant,Nat.mul_one,nativeTotal]
  rfl

abbrev infoTy := p (p w w) (p w w)
def info (r : Row) : infoTy.Cell := ((r.width,r.block),r.size/r.block,r.size)
def weight (r : Row) := 1+single r

#print axioms materialize
#print axioms chargeFactored
end Query
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


namespace Query
variable {Q M : ι→Nat} {r : ι→Row}
abbrev Rank (r : ι→Row) := During (fun i=>(r i).size)
def listAt (r : ι→Row) (j : Rank r) := (r j.i).edges j.j
abbrev Index (r : ι→Row) := During (fun j:Rank r=>(listAt r j).length)
structure Lookup (mode : Bool) (B : ι→Nat) (s : Ty) (x : ι→s.Cell)
    (r : ι→Row) (Q : ι→Nat) : Prop where
  dimensions : Can mode B s infoTy x (fun i=>info (r i)) Q
  length : Can mode (fun j:Rank r=>B j.i) (p s w) w
    (fun j=>(x j.i,j.j)) (fun j=>(listAt r j).length) (fun j=>Q j.i)
  record : Can mode (fun j:Index r=>B j.i.i) (p (p s w) w) edgeTy
    (fun j=>((x j.i.i,j.i.j),j.j)) (fun j=>edge (item (listAt r) j)) (fun j=>Q j.i.i)

theorem readRow (lookup : Lookup mode B s x r Q)
    (pos : ∀ i, 0<Q i) (cap : Small B M) (lim : ∀ i, Bounded (M i) (r i)) :
    Can mode B s rowTy x (fun i=>opcode (r i)) (fun i=>weight (r i)*Q i) := by
  have es := materialize (t:=edgeTy) edge (listAt r) lookup.length
    ((cap.reindex During.i).mono fun j=>(lim j.i).length _ j.hj)
    (fun j=>pos j.i) lookup.record
  have tab := Can.tab (t:=edgesTy) (v:=fun i j=>edges ((r i).edges j))
    (uB:=fun i j=>(1+((r i).edges j).length)*Q i) lookup.dimensions.snd.snd es
    (cap.mono fun i=>(lim i).size)

  have u : Can mode B s edgeNet x (fun i=>net (r i)) (fun i=>weight (r i)*Q i) := by
    refine tab.weaken ⟨2,fun i=>?_⟩
    dsimp only [info]
    rw [chargeFactored,weight,single,Nat.add_mul 1,Nat.one_mul]
    have h := Nat.le_mul_of_pos_right ((r i).size+(r i).count) (pos i)
    omega
  have fit : Can mode B s infoTy x (fun i=>info (r i)) (fun i=>weight (r i)*Q i) :=
    lookup.dimensions.mono fun _=>Nat.le_mul_of_pos_left _ (by unfold weight;omega)
  exact fit.fst.pair (fit.snd.fst.pair u)
#print axioms readRow
end Query
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section


namespace Query
abbrev headerTy := p (p w w) w
def header (v : Rows.Recipe F.K) : headerTy.Cell := ((v.B,v.out),v.rows.length)
abbrev Slot (v : ι→Rows.Recipe F.K) := During (fun i=>(v i).rows.length)
def select (v : ι→Rows.Recipe F.K) (j : Slot v) := item (fun i=>(v i).rows) j
structure Full (mode : Bool) (B : ι→Nat) (s : Ty) (x : ι→s.Cell)
    (v : ι→Rows.Recipe F.K) (Q : ι→Nat) : Prop where
  read : Can mode B s headerTy x (fun i=>header (v i)) Q
  rows : Lookup mode (fun j:Slot v=>B j.i) (p s w)
    (fun j=>(x j.i,j.j)) (select v) (fun j=>Q j.i)

theorem weightEq (rs : List Row) :
    Port.bill weight rs = rs.length + Port.bill (Port.scans 1) rs := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    rw [Port.bill,ih,Port.bill,Port.scans,weight,single,List.length_cons,Nat.one_mul]
    omega

def amount (v : Rows.Recipe F.K) (Q : Nat) :=
  (1+2*Port.bill (Port.scans 1) v.rows)*Q

variable {v : ι→Rows.Recipe F.K} {Q M : ι→Nat}
theorem build (q : Full mode B s x v Q)
    (pos : ∀ i, 0<Q i) (cap : Small B M)
    (sn : Small B (fun i=>(v i).rows.length))
    (lim : ∀ i r, r∈(v i).rows → Bounded (M i) r) :
    Can mode B s scriptTy x (fun i=>script (v i)) (fun i=>amount (v i) (Q i)) := by
  let l i := (v i).rows
  let n i := (l i).length
  let out (i:ι) (j:Nat) : rowTy.Cell := if h:j<n i then opcode (l i)[j] else rowTy.pad
  have row := readRow q.rows (fun j=>pos j.i) (cap.reindex During.i)
    (fun j=>lim j.i _ (List.getElem_mem j.hj))

  have tab := Can.tab (n:=n) (t:=rowTy) (v:=out)
    (uB:=fun i j=>chargeAt (l i) weight j * Q i) q.read.snd
    (Can.congr (row.mono (W':=fun d:Slot v=>chargeAt (l d.i) weight d.j * Q d.i)
      (fun d=>by rw [chargeRead _ _ d.hj];exact Nat.le_refl _))
      (fun d=>by simp only [out,dite_eq_left d.hj];rfl)) sn
  refine Can.pair (q.read.fst.mono fun _=>Nat.le_mul_of_pos_left _ (by omega)) ?_
  refine Can.congr (tab.weaken (W':=fun i=>amount (v i) (Q i)) ?_) ?_
  · refine ⟨2,fun i=>?_⟩
    dsimp only [n,l]
    rw [Bill.total_mul (chargeAt _ _),chargeTotal,weightEq,amount,Nat.add_mul 1,Nat.one_mul]
    have sm := Rows.Raw.listSize (v i).rows
    have lm := Nat.mul_le_mul_right (Q i) (show (v i).rows.length+
      Port.bill (Port.scans 1) (v i).rows≤2*Port.bill (Port.scans 1) (v i).rows by omega)
    have big := Nat.le_mul_of_pos_right ((v i).rows.length+
      Port.bill (Port.scans 1) (v i).rows) (pos i)
    omega
  · intro i
    refine Tape.ext_look (vecLen opcode (l i)).symm rowTy.pad fun j hj=>?_
    have h : j<n i := hj
    rw [sequence,Tape.look_tab,ite_eq_left h,listPick _ _ _ _ h]
    simp only [out,dite_eq_left h]
#print axioms build
end Query
end
end HalitZiyaKARTALNative71
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K X : Type} [CommRing K]

set_option exponentiation.threshold 4660
set_option maxHeartbeats 1300000
set_option maxRecDepth 3200

omit [CommRing K] in
theorem resizedRows {k m n g : Nat} (v:Port.Box K k m g) (eq:m=n) :
    (Sheet.resize v eq).rows=v.rows := by subst n;rfl
theorem multiplyRows {g bits m b R D w : Nat} (c : K) (op : Op K X)
    (view : Ribbon.View K X m) (stable : Ribbon.stable view)
    (size : m = 2^bits) (room : bits≤g)
    (prog : Port.Box K (2*g) (2^bits) g)
    (act : ∀ x src, view.rep src x → view.rep (prog.eval c src) (fun l => op.app (x l)))
    (fee : prog.fee ≤ 192*R*(2^bits*(2^b)^4660))
    (cost : prog.cost 1 (Meter.cost 10000) ≤ 192*R*Meter.one (2^bits) D 304 (Meter.cost 10000 w)) :
    (buildMultiply c op view stable size room prog act fee cost).val.rows =
      (prog.across (Nat.two_pow_pos (g-bits))).rows := by
  subst m
  unfold buildMultiply
  exact resizedRows _ _

variable (v : Instance K) (q : Plan) (low : Nat → Bool) (n u : Nat)
    (hp : 0<v.b) (lo : 2^(8*v.m)≤v.b) (eq : v.b=Rate.lg u)
    (origin : Nat → Space (Fin (labels q) × Aux (Meter.r v.b 10000)
      (Wiring.horizon v.m v.b low) (Wiring.extra v.m v.b low)))
    (mem : q ∈ Forest.plans v.m v.b low v.large hp)
local notation "H" => Meter.height u v.m v.b
local notation "W" => Meter.r v.b 10000
local notation "G" => Meter.g u
local notation "Fit" => And.left (Meter.homeRoom v.large lo eq (Nat.le_refl (H)))
local notation "F" => v.bandNet low (Fit) (labels q)
local notation "R0" => Meter.window (Meter.homes u v.m v.b) (Series.density n)
local notation "Bits" => rankBits v q (H) (W)

theorem paddedRows (qb : q.b = v.b) (clock : q.D ≤ 2*Meter.size v.m v.b)
    (actual : BuiltWindow v q low n u hp lo eq origin mem) :
    (buildPadded v q low n u hp lo eq origin mem qb clock actual).val.rows =
      (actual.val.across (Nat.two_pow_pos ((G)-(Bits)))).rows := by
  obtain ⟨prog,act,fee,cost⟩ := actual
  unfold buildPadded
  dsimp only
  apply multiplyRows
  exact v.labelStable q low (H) n _ _ origin
#print axioms multiplyRows
#print axioms paddedRows
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Graph.Signed Graph.Signed.Stationary
open Graph.Signed.Stationary.Grid.Wire Shared Ascent
set_option synthInstance.maxSize 512
set_option maxHeartbeats 250000
set_option maxRecDepth 2800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat)
    (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "W" => Meter.r (B) 10000
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "V" => actualInstance inv u large low
local notation "QS" => plans u large low
variable (i : Fin (plans u large low).length)
local notation "Q" => (QS)[i.val]'i.isLt
local notation "Inner" => buildWindow (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl
    (fun _=>anchor (baseHome u low (Q))) (rowSource inv u large low i)
def innerBits := rankBits (V) (Q) (H) (W)
local notation "Bits" => innerBits inv u large low i

#print axioms innerBits
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact Shared Ascent
set_option maxHeartbeats 750000
set_option maxRecDepth 3600
variable {K : Type} [CommRing K] {a : K} (e : a+a=1) (low : Nat → Bool)

theorem dblBits {s t k : Nat} (r : Forest K t s (k+1)) :
    r.double.pack.bits = 2*r.pack.bits :=
  (Nat.two_mul _).symm

theorem treeSpan (m : Nat) :
    255*(Forest.tree e low m).pack.bits+1 = 256*2^(8*m) := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    have eq := congrArg (fun x:Ascent.Atom K=>x.pack.bits) (succ_eq e low m)
    change (Forest.tree e low (m+1)).pack.bits = 1+(eight (Forest.tree e low m)).pack.bits at eq
    rw [eq,Nat.mul_succ,Nat.pow_add]
    unfold eight
    simp only [dblBits]
    rw [show 2^8=256 by decide]
    omega

def treeWord (m : Nat) := (256*2^(8*m)-1)/255
theorem treeBits (m : Nat) :
    (Forest.tree e low m).pack.bits = treeWord m := by
  unfold treeWord
  have := treeSpan e low m
  omega

def privateWord (m b : Nat) := 2^(2*b)*(1+2^(56*m)*(1+treeWord m))

theorem privateField (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u) :
    (actualInstance inv u large low).bits = privateWord (heightIndex u) (Rate.lg u) := by
  rw [Instance.bits,Wiring.width,privateWord,←treeBits (halfLaw inv) low]
  rfl

#print axioms privateField
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
    (low : Nat → Bool) (n u : Nat) (hp : 0<v.b) (lo : 2^(8*v.m)≤v.b)
    (eq : v.b=Rate.lg u)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (inv : Division K)
    (origin : Nat → Space (Fin (labels q) × Aux (Meter.r v.b 10000)
      (Wiring.horizon v.m v.b low) (Wiring.extra v.m v.b low)))

set_option maxHeartbeats 600000
theorem sourceRows (raw : HeightData v q low n u hp lo eq index actual origin) :
    (buildWindow v q low n u hp lo eq index actual origin raw).val.rows = raw.val.rows := by
  obtain ⟨prog,act,fee,cost⟩ := raw
  unfold buildWindow
  exact resizedRows _ _
#print axioms sourceRows
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Graph.Signed Graph.Signed.Stationary
open Graph.Signed.Stationary.Grid.Wire Shared Ascent
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat)
    (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "W" => Meter.r (B) 10000
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "V" => actualInstance inv u large low
local notation "QS" => plans u large low
variable (i : Fin (plans u large low).length)
local notation "Q" => (QS)[i.val]'i.isLt
local notation "Inner" => buildWindow (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl
    (fun _=>anchor (baseHome u low (Q))) (rowSource inv u large low i)

local notation "Bits" => innerBits inv u large low i
def innerBox : Port.Box K (2*(G)) (2^(Bits)) (G) := (Inner).val
local notation "Box" => innerBox inv u large low i


theorem innerSource :
    (Box).rows = (rowSource inv u large low i).val.rows :=
  sourceRows (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl
    (fun _=>anchor (baseHome u low (Q))) (rowSource inv u large low i)
#print axioms innerSource
end EntryClock.Instance.Copies
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Graph.Signed Graph.Signed.Stationary
open Graph.Signed.Stationary.Grid.Wire Shared Ascent
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
set_option maxRecDepth 2800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat)
    (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "W" => Meter.r (B) 10000
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "V" => actualInstance inv u large low
local notation "QS" => plans u large low
variable (i : Fin (plans u large low).length)
local notation "Q" => (QS)[i.val]'i.isLt
local notation "Inner" => buildWindow (V) (Q) low i.val u (Pos) (Fit) rfl i.isLt rfl
    (fun _=>anchor (baseHome u low (Q))) (rowSource inv u large low i)

local notation "Bits" => innerBits inv u large low i

local notation "Box" => innerBox inv u large low i


theorem innerFits : (Bits) ≤ Global.active u := by
  have len := Meter.planLengths (M) (B) low (Base) (Pos) i.val i.isLt (labels (Q)) (labelBounds _).2
  exact Global.activeRank (V) (Fit) rfl (Q) len.1 len.2.1

theorem innerRoom : (Bits) ≤ G :=
  Nat.le_trans (innerFits inv u large low i)
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))

theorem innerFee :
    (Box).fee ≤ 192*(G)*((2^Global.active u)*(G)^4660) := by
  have e := (Inner).property.2.1
  refine Nat.le_trans e (Nat.mul_le_mul (Nat.mul_le_mul_left _ ?_)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (innerFits inv u large low i))
      (Nat.pow_le_pow_left ?_ _)))
  · let q := Meter.homes u (M) (B)
    let c := Series.density i.val
    have w : (q/c).sqrt ≤ q := by
      by_cases h : (q/c).sqrt=0
      · omega
      exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero h))
        (Nat.le_trans (Nat.sqrt_le _) (Nat.div_le_self _ _))
    exact Nat.le_trans w (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
  · exact Nat.pow_le_pow_right (by decide) ((Rate.above _ _).mpr (Nat.le_of_lt Nat.lt_two_pow_self))

theorem innerPadded :
    (explicitOne inv u large low (rowSource inv u large low) i).val.rows =
    ((Box).across (Nat.two_pow_pos ((G)-(Bits)))).rows := by
  have len := Meter.planLengths (M) (B) low (Base) (Pos) i.val i.isLt (labels (Q)) (labelBounds _).2
  let h := buildPadded (V) (Q) low i.val u (Pos) (Fit) rfl
    (fun _=>anchor (baseHome u low (Q))) (List.getElem_mem i.isLt) len.1 len.2.1 (Inner)
  have e : h.val.rows = ((Box).across (Nat.two_pow_pos ((G)-(Bits)))).rows :=
    paddedRows (V) (Q) low i.val u (Pos) (Fit) rfl _ (List.getElem_mem i.isLt) len.1 len.2.1 (Inner)
  rw [←e]
  unfold explicitOne
  dsimp only
  unfold h
  generalize buildPadded (V) (Q) low i.val u (Pos) (Fit) rfl
    (fun _=>anchor (baseHome u low (Q))) (List.getElem_mem i.isLt) len.1 len.2.1 (Inner) = full
  obtain ⟨box,room,act,fees,calls⟩ := full
  rfl

#print axioms innerFits
#print axioms innerFee
#print axioms innerPadded
end EntryClock.Instance.Copies
end
