/-
Adapted from ShortMark.lean by Halit Ziya KARTAL, Logception3 (PR 450), Apache-2.0.
This file retains the definitions and lemmas used in the exact DFT proof.
-/
prelude
import Submission.MarkClock

open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts
universe u
open Nat (two_pow_pos)
set_option maxHeartbeats 3200000
section
open Venue hiding cat
namespace Pro8.CubeReturn
section
open JointSelector ChargedChart Bare
open WeightedAdjacency (flip)
noncomputable section
variable [σ:Venue] {q n i j k:Nat}
def Z (j:Nat):Op:=diag (fun x=>if x.testBit j then -1 else 1)
end
end

section
open JointSelector
open Path (ad)
noncomputable section
variable [σ:Venue] {q n i j k L p:Nat}

theorem adL (M:Nat→Op) (n:Nat) (A:Op):ad (S M n) A=S (fun i=>ad (M i) A) n:=by
  rw [ad,S_mul,S_lmul,←S_sub];rfl

theorem adR (A:Op) (M:Nat→Op) (n:Nat):ad A (S M n)=S (fun i=>ad A (M i)) n:=
  Path.jaw_sum A A M n

theorem scaleL (r:σ.K) (A B:Op):ad (r • A) B=r • ad A B:=by
  rw [ad,Op.smul_mul,Op.mul_smul]
  exact Op.point fun f x=>(mminus _ _ _).symm

theorem scaleR (A:Op) (r:σ.K) (B:Op):ad A (r • B)=r • ad A B:=
  Path.jaw_smul A A r B

theorem scaleSum (c:Nat→σ.K) (n:Nat) (A:Op):S (fun a=>c a • A) n=(S c n) • A:=by
  exact (Ranges.push (fun z:σ.K=>z • A) (Op.zero_smul _) (fun _ _=>Op.add_smul ..) c n).symm

def marker (q:Nat) (b:Nat→Nat→σ.K) (R:Nat→Op) (a:Nat):Op:=
 S (fun i=>b i a • R i) q
def g (L:Nat) (b:Nat→Nat→σ.K) (w:Nat→Nat→σ.K) (h i:Nat):σ.K:=
 S (fun a=>w h a*b i a) L
def middle (n:Nat) (w:Nat→Nat→σ.K) (h:Nat→Nat) (T:Nat→Op) (a b:Nat):Op:=
 S (fun j=>(w (h j) a*w (h j) b) • T j) n
def raw (L:Nat) (M:Nat→Op) (T:Nat→Nat→Op):Op:=
 S (fun a=>S (fun b=>ad (M a) (ad (M b) (T a b))) L) L

theorem regroup (q L:Nat) (b:Nat→Nat→σ.K) (w:Nat→Nat→σ.K) (h:Nat) (R:Nat→Op):
    S (fun a=>w h a • marker q b R a) L=S (fun i=>g L b w h i • R i) q:=by
  simp only [marker,←Op.sum_smul,←Op.smul_mul_smul]
  rw [S_comm]
  simp only [scaleSum,g]

theorem bilinear (L:Nat) (c:Nat→σ.K) (M:Nat→Op) (T:Op):
    S (fun a=>S (fun b=>ad (M a) (ad (M b) ((c a*c b) • T))) L) L=
    ad (S (fun a=>c a • M a) L) (ad (S (fun b=>c b • M b) L) T):=by
  rw [adL,adL]
  refine S_congr fun a _=>?_
  rw [adR]
  exact S_congr fun b _=>by rw [scaleL,scaleL,scaleR,scaleR,scaleR,←Op.smul_mul_smul]

theorem separate (q L n:Nat) (b:Nat→Nat→σ.K) (w:Nat→Nat→σ.K) (h:Nat→Nat)
    (R:Nat→Op) (T:Nat→Op):
    raw L (marker q b R) (middle n w h T)=
    S (fun j=>
       let G:=S (fun i=>g L b w (h j) i • R i) q
       ad G (ad G (T j))) n:=by
  rw [raw]
  dsimp only
  simp only [middle,adR]
  have swap (f:Nat→Nat→Nat→Op):
      S (fun a=>S (fun u=>S (f a u) n) L) L=
        S (fun j=>S (fun a=>S (fun u=>f a u j) L) L) n:=by
    rw [S_comm (fun j a=>S (fun u=>f a u j) L) n L]
    exact S_congr fun a _=>S_comm (f a) L n
  rw [swap]
  exact S_congr fun j _=>by rw [bilinear,regroup]

theorem isolate {G:Nat→σ.K} {R:Nat→Op} {h:Nat} {T:Op}
    (hi:h<q) (comm:∀i<q,Commute (R i) (R h))
    (away:∀i<q,i≠h→G i=0 ∨ Commute (R i) T):
    let M:=S (fun i=>G i • R i) q
    ad M (ad M T)=(G h*G h) • ad (R h) (ad (R h) T):=by
  dsimp only
  have cut (B:Op) (e:∀i<q,i≠h→G i=0 ∨ Commute (R i) B):
      ad (S (fun i=>G i • R i) q) B=G h • ad (R h) B:=by
    rw [adL,S_pick hi,scaleL]
    intro i hx ne
    rcases e i hx ne with z|c
    · rw [z,Op.zero_smul,ad,zero_mul,mul_zero,diagonal]
    rw [scaleL,ad,c.eq,diagonal]
    exact Op.point fun _ _=>mul_zero _
  rw [cut _ away,scaleR,cut (ad (R h) T) (fun i hx ne=>(away i hx ne).imp_right fun e=>
    ((comm i hx).mul_right e).sub_right (e.mul_right (comm i hx))),Op.smul_mul_smul]

theorem twice {R:Op} (h:R*R=1) (T:Op):ad R (ad R T)=(2:σ.K) • (T - R*T*R):=by
  rw [ad,ad,Op.mul_sub,Op.sub_mul,←mul_assoc,h,one_mul,mul_assoc T,h,mul_one,←mul_assoc,
      Op.dbl,sub_eq_add_neg _ (_-_),oppminus]
section

def gain (p:Nat):σ.K:=2*Nat.cast p
def mass (p:Nat):σ.K:=(gain p*gain p)*2
theorem constant (a:σ.K) (n:Nat):S (fun _=>a) n=Nat.cast n*a:=by
  induction n with
  | zero=>rw [start,natCast_zero,zero_mul]
  | succ n ih=>rw [next,ih,natCast_succ,right_distrib,one_mul]

structure Selection (p q L n:Nat) (b:Nat→Nat→σ.K) (w:Nat→Nat→σ.K) (h:Nat→Nat)
    (R:Nat→Op) (T P:Nat→Op):Prop where
  valid : ∀j<n,h j<q
  hit : ∀j<n,g L b w (h j) (h j)=gain p
  unit : ∀i<q,R i*R i=1
  comm : ∀i<q,∀a<q,Commute (R i) (R a)
  away : ∀j<n,∀i<q,i≠h j→g L b w (h j) i=0 ∨ Commute (R i) (T j)
  matched : ∀j<n,R (h j)*T j*R (h j)=P j*T j
variable {b:Nat→Nat→σ.K} {w:Nat→Nat→σ.K} {h:Nat→Nat} {R:Nat→Op} {T P:Nat→Op}

theorem nested (a:Selection p q L n b w h R T P):
    raw L (marker q b R) (middle n w h T)=
      mass p • S (fun j=>T j-P j*T j) n:=by
  rw [separate,←Op.sum_smul]
  refine S_congr fun j hj=>?_
  have u:=a.valid j hj
  dsimp only
  rw [isolate u (fun i hi=>a.comm i hi _ u) (a.away j hj),
       a.hit j hj,twice (a.unit _ u),a.matched j hj,←Op.smul_mul_smul,mass]
end
end
end

noncomputable section
variable {q n i j k L p m Q:Nat} {v:Nat→Bool}

def word (v:Nat→Bool) (n:Nat):=Hinge.pack 1 n (fun i=>if v i then 1 else 0)
private theorem digit (v:Nat→Bool) (i:Nat):(if v i then 1 else 0)<2^1:=by split<;>decide
theorem word_bound (v:Nat→Bool) (n:Nat):word v n<2^n:=by
  simpa only [word,Nat.one_mul] using Hinge.bound (digit v) n
theorem bit_word (v:Nat→Bool) (n i:Nat):
    (word v n).testBit i=(if i<n then v i else false):=by
  by_cases h:i<n
  · have t:=Hinge.take (digit v) h
    simp only [Hinge.chunk,Shear.field,Nat.one_mul,Nat.pow_one] at t
    cases e:v i <;>simp [word,Nat.testBit_eq_decide_div_mod_eq,h,t,e]
  rw [ite_eq_right h]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (word_bound v n)
    (Nat.pow_le_pow_right (by decide) (by omega)))

def distance (m:Nat) (code:Nat→Nat→Nat) (h i:Nat):Nat:=
 Bill.total (fun r=>if code i r=code h r then 0 else 1) m

def count (m Q:Nat):=m*Q+1
variable [σ:Venue]

def choose (miss:σ.K) (m Q:Nat) (code:Nat→Nat→Nat) (h a:Nat):σ.K:=
 if a<m*Q then if a%Q=code h (a/Q) then 1 else miss else 1

theorem blocks (m Q:Nat) (f:Nat→σ.K):S f (m*Q)=S (fun r=>S (fun a=>f (r*Q+a)) Q) m:=by
  induction m with
  | zero=>simp [start]
  | succ m ih=>rw [Nat.succ_mul,Venue.cat,ih,next]
variable {code:Nat→Nat→Nat} {h:Nat}

theorem lane (inside:∀a<q,∀r<m,code a r<Q) (hh:h<q) {r:Nat} (hr:r<m):
    S (fun a=>choose 0 m Q code h (r*Q+a)*choose (-1) m Q code i (r*Q+a)) Q=
      (if code i r=code h r then 1 else -1):=by
  have ok:=inside h hh r hr
  have hQ:0<Q:=Nat.lt_of_le_of_lt (Nat.zero_le _) ok
  have l (a:Nat) (ha:a<Q):r*Q+a<m*Q:=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha _)
      (by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right Q hr)
  have d (a:Nat) (ha:a<Q):(r*Q+a)/Q=r:=by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hQ,Nat.div_eq_of_lt ha,Nat.zero_add]
  have e (a:Nat) (ha:a<Q):(r*Q+a)%Q=a:=by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha]
  rw [S_pick ok]
  · rw [choose,ite_eq_left (l _ ok),d _ ok,e _ ok,ite_eq_left rfl,one_mul,
        choose,ite_eq_left (l _ ok),d _ ok,e _ ok]
    by_cases z:code i r=code h r <;>simp [z,Ne.symm]
  intro a ha ne
  rw [choose,ite_eq_left (l _ ha),d _ ha,e _ ha,ite_eq_right ne,zero_mul]

theorem signs_eq (inside:∀a<q,∀r<m,code a r<Q) (hh:h<q):
    g (count m Q) (choose (-1) m Q code) (choose 0 m Q code) h i=
      Nat.cast (m+1)-2*Nat.cast (distance m code h i):=by
  have u:choose 0 m Q code h (m*Q)=1:=by simp [choose]
  have v:choose (-1) m Q code i (m*Q)=1:=by simp [choose]
  rw [g,count,next,u,one_mul,v,blocks]
  rw [S_congr (fun _ hr=>lane inside hh hr),distance,Hinge.liftS,S_lmul,
    natCast_succ,←mul_one (Nat.cast m:σ.K),←constant]
  have d (a b:σ.K):a-b+1=a+1-b:=by rw [sub_eq_add_neg,sub_eq_add_neg,add_assoc,add_comm (-b),add_assoc]
  rw [←d,←S_sub]
  refine congrArg (·+1) (S_congr fun r _=>?_)
  by_cases z:code i r=code h r
  · simp [z,natCast_zero,mul_zero,sub_eq_add_neg,add_zero,Lean.Grind.AddCommGroup.neg_zero]
  simp [z,natCast_one,mul_one,two_add,sub_eq_add_neg,neg_plus,←add_assoc,
    Lean.Grind.AddCommGroup.add_neg_cancel,plus_zero]

theorem labels (hp:1<p) (width:m=2*p-1)
    (inside:∀a<q,∀r<m,code a r<Q) (hh:h<q):
    g (count m Q) (choose (-1) m Q code) (choose 0 m Q code) h i=
      gain p-2*Nat.cast (distance m code h i):=by
  rw [signs_eq inside hh,show m+1=p+p by omega,natCast_add,gain,twomul (Nat.cast p:σ.K)]
omit σ in
theorem self_distance (m:Nat) (code:Nat→Nat→Nat) (h:Nat):distance m code h h=0:=by
  simp [distance]
end

section
open JointSelector ChargedChart Bare Shear
open MarkerBits (move)
noncomputable section
variable [σ:Venue] {q n i j k L p:Nat} {v u:Nat→Nat}
omit σ in
theorem fits (q:Nat) {a:Nat} (h:a<2^n):2^q*a<2^(q+n):=by
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_left h (two_pow_pos _)
end
end

noncomputable section
variable {p i j k n a b:Nat}

structure Layout where
  q : Nat
  n : Nat
  p : Nat
  Q : Nat
  code : Nat→Nat→Nat
  home : Nat→Nat
  residue : Nat→Nat→Nat
  large : 1<p
  inside : ∀a<q,∀r<2*p-1,code a r<Q
  valid : ∀j<n,home j<q

namespace Layout
variable (l:Layout)
def m:=2*l.p-1
def L:=count l.m l.Q
def dist:=distance l.m l.code
def masks (i c:Nat):Nat:=
 word (fun j=>decide (l.home j=i) && decide (l.residue c j%2=1)) l.n

theorem capacity (i c:Nat):l.masks i c<2^l.n:=word_bound ..
variable {l} {t u:Nat→Nat→Nat}

structure RowLaw (l:Layout) (t:Nat→Nat→Nat) (i c:Nat):Prop where
  off : ∀j<l.n,j≠i→l.dist (l.home i) (l.home j)≠l.p→l.residue (t i c) j=l.residue c j
  onBit : l.residue (t i c) i=(l.residue c i+1)%2
variable {c:Nat}

theorem RowLaw.unchanged (r:l.RowLaw t i c) (_hi:i<l.n) (ne:j≠l.home i)
    (d:l.dist (l.home i) j≠l.p) :l.masks j (t i c)=l.masks j c:=by
  apply Nat.eq_of_testBit_eq
  intro a
  rw [masks,masks,bit_word,bit_word]
  by_cases ha:a<l.n
  · by_cases h:l.home a=j
    · have z:a≠i:=by intro e;subst a;exact ne h.symm
      rw [r.off a ha z (by rw [h];exact d)]
    simp [h]
  simp [ha]

theorem RowLaw.toggle (r:l.RowLaw t i c) (hi:i<l.n):
    (l.masks (l.home i) c ^^^ l.masks (l.home i) (t i c))=2^i:=by
  have e:(decide (l.residue c i%2=1) ^^ decide (l.residue (t i c) i%2=1))=true:=by
    simp only [r.onBit]
    by_cases a:l.residue c i%2=1 <;>simp [a] <;>omega
  apply Nat.eq_of_testBit_eq
  intro a
  rw [Nat.testBit_xor,masks,masks,bit_word,bit_word]
  by_cases z:a=i
  · subst a
    simp only [ite_eq_left hi,decide_true,Bool.true_and,e]
    simp
  rw [Nat.testBit_two_pow,decide_eq_false (Ne.symm z)]
  by_cases ha:a<l.n
  · by_cases h:l.home a=l.home i
    · have d:l.dist (l.home i) (l.home a)≠l.p:=by
        rw [h,dist,self_distance];exact Nat.ne_of_lt (Nat.lt_trans (by decide) l.large)
      rw [r.off a ha z d,Bool.xor_self]
    simp [h]
  simp [ha]
end Layout
end
end Pro8.CubeReturn

namespace Pro8.CubeReturn.Layout
open JointSelector
noncomputable section
variable [σ:Venue] (l:Layout)
def weights:=choose 0 l.m l.Q l.code
def selector:=choose (-1) l.m l.Q l.code
end
end Pro8.CubeReturn.Layout
end

namespace Pro8.CubeReturn
open JointSelector Bare MixedLifts Bench Ty
open Path (ad)
noncomputable section
variable [σ:Venue] {mode:Bool} {cl:Paint} {ι:Type u} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {N U F V₀ G H J p L:ι→Nat} {A B:ι→Op}
  {M D:ι→Nat→Nat→Op}

theorem adPaid (hw:Small bank.B N) (x:Executes mode cl bank N head A U F)
    (y:Executes mode cl bank N head B V₀ G):
    Executes mode cl bank N head (fun i=>ad (A i) (B i))
      (fun i=>2*U i+2*V₀ i+N i) (fun i=>2*F i+2*G i):=by
  exact (PathPaid.diff hw (Bare.chain x y) (Bare.chain y x)).mono
    (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)
end
end Pro8.CubeReturn

namespace Pro8.GrayMask
def bit (a:Bool):Nat := if a then 1 else 0

def count (f:Nat→Bool) (n:Nat):=Bill.total (fun j=>bit (f j)) n
theorem step (f:Nat→Bool) (k:Nat):count f (k+1)=count f k+bit (f k):=rfl

theorem same {f g:Nat→Bool} {k:Nat} (h:∀ j<k,f j=g j) :
    count f k=count g k:=Bill.congr_total fun j hj=>congrArg bit (h j hj)
end Pro8.GrayMask

namespace Pro8.GrayBank
open WeightedAdjacency (flip)
set_option maxHeartbeats 900000
open Bench Ty GrayMask
variable [σ:Venue] {mode:Bool} {ι:Type u} {B:Bench mode ι}
    {k x y b d p e r j:ι→Nat} {f g:ι→Bool}

theorem sameM (hx:B.WordIn k x) (hy:B.WordIn k y) :
    B.WordIn k (fun i=>bit (decide (x i=y i))) := by
  refine ((WordIn.wc 1).sub ((hx.sub hy).add (hy.sub hx))).congr fun i=>?_
  simp only [bit,decide_eq_true_eq]
  split <;> omega
theorem bothM (hf:B.WordIn k (fun i=>bit (f i))) (hg:B.WordIn k (fun i=>bit (g i))) :
    B.WordIn k (fun i=>bit (f i && g i)) := by
  exact (hf.mul hg).congr fun i=>by cases f i <;> cases g i <;> rfl
end Pro8.GrayBank

namespace Pro8.CounterSupport
open Bench Ty GrayMask
def digit (a h i:Nat):Nat:=h/2^(a*i)%2^a

def packed (a h r:Nat):Nat→Nat
 | 0=>0
 | i+1=>if r.testBit i then packed a h r i * 2^a + digit a h i else packed a h r i

def slots (p m a q n:Nat):Nat:=((n/q+1)*2^m)*2^(a*(p-1))
def site (p m a q j r:Nat):Nat:=
 if count r.testBit m < p then
   (j/q*2^m+r)*2^(a*(p-1)) + packed a (j%q) r m
 else 0

theorem digit_lt (a h i:Nat):digit a h i<2^a := Nat.mod_lt _ (Nat.two_pow_pos _)
private theorem append_lt {x v k z:Nat} (hx:x<k) (hv:v<z) : x*z+v<k*z:=by
  apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left hv _)
  rw [←Nat.succ_mul]
  exact Nat.mul_le_mul_right z hx

theorem packed_lt (a h r m:Nat):packed a h r m < 2^(a*count r.testBit m):=by
  induction m with
  | zero=>simp [packed,count,Bill.Prefix.start]
  | succ i ih=>
    rw [packed,GrayMask.step]
    cases z:r.testBit i with
    | false=>simpa [bit] using ih
    | true=>
      simp only [bit,ite_true,Nat.mul_succ,Nat.pow_add]
      exact append_lt ih (digit_lt ..)

theorem count_le (r m:Nat):count r.testBit m ≤ m := by
  induction m with
  | zero=>exact Nat.le_refl _
  | succ i ih=>rw [GrayMask.step,bit];split <;>omega

theorem slots_pos (p m a q n:Nat) : 0<slots p m a q n :=
  Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)

theorem site_lt {p m a q j r n:Nat} (hj:j<n) (hr:r<2^m):site p m a q j r < slots p m a q n:=by
  rw [site]
  split
  next e=>
    have h:j/q<n/q+1:=Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hj))
    refine append_lt (append_lt h hr) (Nat.lt_of_lt_of_le (packed_lt ..) ?_)
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  exact slots_pos ..
variable [σ:Venue] {mode:Bool} {ι:Type u} {B:Bench mode ι}
    {k p m a q n j r h t A D:ι→Nat}

noncomputable def weight (m a q A D j:Nat):σ.K:=
 CubeReturn.choose 0 m (2^a) (digit a) (j%q) A *
 CubeReturn.choose 0 m (2^a) (digit a) (j%q) D

theorem digitM (ready:SpinBlock.Ready B k) (ha:B.WordIn k a) (hh:B.WordIn k h)
    (ht:B.WordIn k t) (ca:∀i,a i≤k i) (cat:∀i,a i*t i≤k i) :
    B.WordIn k (fun i=>digit (a i) (h i) (t i)) :=
  (hh.div (ready.power (ha.mul ht) cat)).residue (ready.power ha ca)

theorem countM (ready:SpinBlock.Ready B k) (hm:B.WordIn k m) (hr:B.WordIn k r)
    (cm:∀i,m i≤k i) : B.WordIn k (fun i=>count (r i).testBit (m i)):=by
  let E:=FreeReads.scan B m
  have z:=bitValue ((hr.transfer E).div ((ready.transfer E).power (scanIndex hm)
    fun i=>Nat.le_trans (Nat.le_of_lt i.hj) (cm _)))
  exact sumWord hm ((Small.self k).mono cm) _ z

theorem packedM (ready:SpinBlock.Ready B k) (hm:B.WordIn k m) (ha:B.WordIn k a)
    (hh:B.WordIn k h) (hr:B.WordIn k r) (cm:∀i,m i≤k i) (ca:∀i,a i≤k i)
    (cam:∀i,a i*m i≤k i) : B.WordIn k (fun i=>packed (a i) (h i) (r i) (m i)):=by
  let v (i:ι) (s:Nat):=packed (a i) (h i) (r i) s
  have bound (i:ι) (s:Nat) (hs:s≤m i) : v i s ≤ 2^k i :=
    Nat.le_trans (Nat.le_of_lt (packed_lt ..)) (Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (count_le ..) hs)) (cam i)))
  refine ⟨loopPoly (t:=w) hm ((Small.self _).mono cm) v (Can.wc 0) ?_,
    ready.hw.mono (fun _=>bound _ _ (Nat.le_refl _))⟩
  let E:=FreeReads.climbs (t:=w) B m v
  have z:(B.climbs m w v).WordIn (fun i=>k i.i) (fun i=>v i.i i.j) :=
    ⟨PolyMoves.token (t:=w) B m k v, (ready.hw.reindex During.i).mono fun i=>bound _ _ (Nat.le_of_lt i.hj)⟩
  have idx:=climbIndex (t:=w) hm v
  have e:=bitValue ((hr.transfer E).div ((ready.transfer E).power idx fun i=>
    Nat.le_trans (Nat.le_of_lt i.hj) (cm _)))
  have d:=digitM (ready.transfer E) (ha.transfer E) (hh.transfer E) idx (fun _=>ca _)
    (fun i=>Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt i.hj)) (cam _))
  refine (e.dry.branch z.dry ((z.mul ((ready.power ha ca).transfer E)).add d).dry).congr fun i=>?_
  cases c:(r i.i).testBit i.j <;>simp [v,packed,c]

theorem siteM (ready:SpinBlock.Ready B k) (hp:B.WordIn k p) (hm:B.WordIn k m) (ha:B.WordIn k a)
    (hq:B.WordIn k q) (hj:B.WordIn k j) (hr:B.WordIn k r) (cm:∀i,m i≤k i) (ca:∀i,a i≤k i)
    (cam:∀i,a i*m i≤k i) (cap:∀i,a i*(p i-1)≤k i) :
    B.WordIn k (fun i=>site (p i) (m i) (a i) (q i) (j i) (r i)):=by
  have live:=(countM ready hm hr cm).cmp hp
  have z:=packedM ready hm ha (hj.residue hq) hr cm ca cam
  have address:=((((hj.div hq).mul (ready.power hm cm)).add hr).mul
    (ready.power (ha.mul (hp.sub (.wc 1))) cap)).add z
  exact (live.mul address).congr fun i=>by simp only [site];split <;>simp

theorem chooseM {miss:σ.K} (outside:B.PolyMoves k sc (fun _=>miss))
    (ready:SpinBlock.Ready B k) (hm:B.WordIn k m) (ha:B.WordIn k a)
    (hh:B.WordIn k h) (hA:B.WordIn k A) (ca:∀i,a i≤k i) (cam:∀i,a i*m i≤k i) :
    B.PolyMoves k sc (fun i=>CubeReturn.choose miss (m i) (2^a i) (digit (a i)) (h i) (A i)):=by
  have Q:=ready.power ha ca
  have z:=digitM ready ha hh ((hA.div Q).minimum hm) ca (fun i=>
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right ..)) (cam i))
  have e:=GrayBank.sameM (hA.residue Q) z
  have one:B.PolyMoves k sc (fun _=>1):=Can.one
  refine ((hA.cmp (hm.mul Q)).dry.branch one (e.dry.branch outside one)).congr fun i=>?_
  by_cases hit:A i < m i * 2^a i
  · have u:=Nat.min_eq_left (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hit))
    by_cases y:A i%2^a i=digit (a i) (h i) (A i/2^a i) <;>
      simp [CubeReturn.choose,bit,hit,u,y]
  simp [CubeReturn.choose,hit]

theorem weightM (ready:SpinBlock.Ready B k) (hm:B.WordIn k m) (ha:B.WordIn k a)
    (hq:B.WordIn k q) (hA:B.WordIn k A) (hD:B.WordIn k D) (hj:B.WordIn k j)
    (ca:∀i,a i≤k i) (cam:∀i,a i*m i≤k i) :
    B.PolyMoves k sc (fun i=>weight (m i) (a i) (q i) (A i) (D i) (j i)) :=
  (chooseM Can.zero ready hm ha (hj.residue hq) hA ca cam).mul
    (chooseM Can.zero ready hm ha (hj.residue hq) hD ca cam)
end Pro8.CounterSupport

section
open OAI.PowerSaving.Modulus
namespace Pro8.CounterSupport
open GrayMask

def ways : Nat→Nat→Nat
 | _,0=>0
 | 0,t+1=>if t=0 then 1 else 0
 | d+1,t+1=>ways d (t+1)+ways d t

theorem dyadic_shift (s d t:Nat) :
    ways (d+2^s) t%2=(ways d t+ways d (t-2^s))%2:=by
  induction s generalizing d t with
  | zero=>cases t <;>simp [ways]
  | succ s ih=>
    rw [Nat.pow_succ,Nat.mul_two,←Nat.add_assoc,ih,Nat.add_mod,
      ih,ih,Nat.sub_sub]
    omega

theorem edge {d t:Nat} (h:d<t):ways d t=if d+1=t then 1 else 0:=by
  induction d generalizing t with
  | zero=>cases t <;> simp [ways] at * <;>omega
  | succ d ih=>
    cases t with
    | zero=>omega
    | succ t=>
      rw [ways,ih (by omega),ih (by omega),ite_eq_right (show d+1≠t+1 by omega)]
      simp

theorem parity {p d:Nat} (hp:∃s:Nat,p=2^s) (cap:d≤2*p-1) :
    ways d p%2=if d+1=p ∨ d+1=2*p then 1 else 0:=by
  by_cases h:d<p
  · rw [edge h]
    split <;>split <;>omega
  obtain ⟨s,rfl⟩:=hp
  conv => lhs; arg 1; arg 1; rw [←Nat.sub_add_cancel (show 2^s≤d by omega)]
  have:=Nat.two_pow_pos s
  have small:d-2^s<2^s:=by omega
  rw [dyadic_shift,Nat.sub_self,ways,Nat.add_zero,edge small]
  split <;>split <;>omega

def tap (a i h m t r:Nat):Nat:=
 if count r.testBit m+1=t ∧ packed a i r m=packed a h r m then 1 else 0
private theorem lower {r m j:Nat} (hr:r<2^m) (hj:j<m):
    (2^m+r).testBit j = r.testBit j:=by
  have e:(2^m+r)%2^m=r:=by rw [Nat.add_mod_left,Nat.mod_eq_of_lt hr]
  have u:=congrArg (fun x:Nat=>x.testBit j) e
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and] using u

private theorem top {r m:Nat} (hr:r<2^m) : (2^m+r).testBit m=true:=by
  simp [Nat.testBit_eq_decide_div_mod_eq,Nat.add_div_left _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hr]

theorem pull {k y:Nat} (x:Nat) (h:y<k) :
    (x*k+y)/k=x ∧ (x*k+y)%k=y:=by
  apply (Nat.div_mod_unique (Nat.lt_of_le_of_lt (Nat.zero_le _) h)).mpr
  exact ⟨by rw [Nat.mul_comm k x,Nat.add_comm],h⟩

private theorem packed_same {r u:Nat} (a i m:Nat)
    (eq:∀j<m,r.testBit j=u.testBit j):packed a i r m=packed a i u m:=by
  induction m with
  | zero=>rfl
  | succ m ih=>rw [packed,packed,ih (fun j hj=>eq j (by omega)),eq m (by omega)]

theorem tap_top {r m:Nat} (hr:r<2^m) (a i h t:Nat):
    tap a i h (m+1) t (2^m+r)=if digit a i m=digit a h m then tap a i h m (t-1) r else 0:=by
  have c:=GrayMask.same (f:=(2^m+r).testBit) (g:=r.testBit) (fun _ hj=>lower hr hj)
  have e (j:Nat):=packed_same (r:=2^m+r) (u:=r) a j m (fun _ hj=>lower hr hj)
  have z : packed a i r m*2^a+digit a i m = packed a h r m*2^a+digit a h m ↔
      packed a i r m=packed a h r m ∧ digit a i m=digit a h m:=by
    refine ⟨fun v=>?_,fun g=>by rw [g.1,g.2]⟩
    have x:=pull (packed a i r m) (digit_lt a i m)
    have y:=pull (packed a h r m) (digit_lt a h m)
    rw [v] at x
    exact ⟨x.1.symm.trans y.1,x.2.symm.trans y.2⟩
  simp only [tap,GrayMask.step,bit,top hr,ite_true,packed,c,e,z]
  by_cases d:digit a i m=digit a h m <;>simp [d,show count r.testBit m+1+1=t ↔ count r.testBit m+1=t-1 by omega]

def sameCount (m a i h:Nat):=Bill.total (fun j=>if digit a i j=digit a h j then 1 else 0) m

theorem mask_sum (a i h m t:Nat) :
    Bill.total (tap a i h m t) (2^m)=ways (sameCount m a i h) t:=by
  induction m generalizing t with
  | zero=>cases t <;>simp [sameCount,ways,Bill.Prefix.step,Bill.Prefix.start,tap,count,packed]
  | succ m ih=>
    have lo:Bill.total (tap a i h (m+1) t) (2^m)=Bill.total (tap a i h m t) (2^m):=by
      refine Bill.congr_total fun r hr=>?_
      simp [tap,packed,GrayMask.step,bit,Nat.testBit_lt_two_pow hr]
    have cut:∀(f:Nat→Nat) (n:Nat),Bill.total f (n+n)=Bill.total f n+Bill.total (fun j=>f (n+j)) n:=
      fun f n=>Ranges.cat (e:=(0:Nat)) (m:=(·+·)) f n n
    rw [Nat.pow_succ,Nat.mul_two,cut,lo,ih,Bill.congr_total (fun _ hr=>tap_top hr a i h t)]
    unfold sameCount at *
    rw [Bill.Prefix.step]
    by_cases e:digit a i m=digit a h m
    · simp only [e,ite_true,ih]
      cases t <;>simp [ways]
    simp [e,Bill.empty]
end Pro8.CounterSupport
end

section
open OAI.PowerSaving OAI.PowerSaving.RAM
namespace Pro8.CounterSupport
def observe (p m a q j s:Nat):Nat:=
 let v:=s/2^(a*(p-1))
 let r:=v%2^m
 if v/2^m=j/q ∧ GrayMask.count r.testBit m+1=p ∧ packed a (j%q) r m=s%2^(a*(p-1)) then 1 else 0

def mass (p m a q n c j:Nat):Nat:=
  Bill.total (fun s=>observe p m a q j s * GrayMask.bit (c.testBit s)) (slots p m a q n)

def layout {p q:Nat} (a n:Nat) (hp:1<p) (hq:0<q):CubeReturn.Layout where
  q:=q
  n:=n
  p:=p
  Q:=2^a
  code:=digit a
  home j:=j%q
  residue c j:=mass p (2*p-1) a q n c j%2
  large:=hp
  inside _ _ _ _:=digit_lt ..
  valid j _:=Nat.mod_lt j hq

def toggle (p m a q j:Nat):Nat→Nat
 | 0=>0
 | r+1=>toggle p m a q j r ^^^ (if GrayMask.count r.testBit m+1=p then 2^site p m a q j r else 0)
end Pro8.CounterSupport
end

section
open OAI.PowerSaving.Modulus
namespace Pro8.CounterSupport
open GrayMask

theorem observe_site {p m r:Nat} (a q i j:Nat) (hr:r<2^m):
    (if count r.testBit m+1=p then observe p m a q j (site p m a q i r) else 0)=
      if i/q=j/q then tap a (j%q) (i%q) m p r else 0:=by
  by_cases e:count r.testBit m+1=p
  · have y:=pull (i/q*2^m+r) (Nat.lt_of_lt_of_le (packed_lt a (i%q) r m)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left a (show count r.testBit m≤p-1 by omega))))
    have z:=pull (i/q) hr
    simp [site,e,show count r.testBit m<p by omega,observe,y.1,y.2,z.1,z.2,tap]
    by_cases c:i/q=j/q <;>simp [c]
  simp [e,tap]

def response (p m a q i j:Nat):Nat:=
  Bill.total (fun r=>if count r.testBit m+1=p then observe p m a q j (site p m a q i r) else 0) (2^m)

theorem observed (p m a q i j:Nat):
    response p m a q i j=
      if i/q=j/q then ways (sameCount m a (j%q) (i%q)) p else 0:=by
  rw [response,Bill.congr_total (b:=fun r=>if i/q=j/q then tap a (j%q) (i%q) m p r else 0)
    (fun _ hr=>observe_site _ _ _ _ hr)]
  by_cases e:i/q=j/q
  · simp only [e,ite_true];exact mask_sum ..
  simp only [ite_eq_right e,Bill.empty]

theorem digits_inj {m a h i:Nat} (ht:CubeReturn.distance m (digit a) h i=0):
    h%2^(a*m)=i%2^(a*m):=by
  induction m with
  | zero=>simp [Nat.mod_one]
  | succ m ih=>
    unfold CubeReturn.distance at ht
    rw [Bill.Prefix.step] at ht
    have d:digit a i m=digit a h m:=by split at ht <;>omega
    have r:=ih (Nat.eq_zero_of_add_eq_zero_right ht)
    unfold digit at d
    rw [Nat.mul_succ,Nat.pow_add,Nat.mod_mul,Nat.mod_mul (x:=i),r,d]

theorem distance_same (m a i j:Nat):sameCount m a j i+CubeReturn.distance m (digit a) i j=m:=by
  induction m with
  | zero=>rfl
  | succ m ih=>
    unfold sameCount CubeReturn.distance at *
    rw [Bill.Prefix.step,Bill.Prefix.step]
    split <;>omega

theorem on_response {p:Nat} (a q i:Nat) (hp:∃s:Nat,p=2^s) : response p (2*p-1) a q i i%2=1:=by
  have h:=distance_same (2*p-1) a (i%q) (i%q)
  rw [CubeReturn.self_distance,Nat.add_zero] at h
  rw [observed,ite_eq_left rfl,h,parity hp (Nat.le_refl _)]
  obtain ⟨s,rfl⟩:=hp
  have:=Nat.two_pow_pos s
  split <;>omega

theorem off_response {p m a q:Nat} (hp:∃s:Nat,p=2^s) (hm:m=2*p-1)
    (fit:q≤2^(a*m)) (hq:0<q) {i j:Nat} (ne:j≠i)
    (ok:CubeReturn.distance m (digit a) (i%q) (j%q)≠p) : response p m a q i j%2=0:=by
  rw [observed]
  split
  next e=>
    have h:=distance_same m a (i%q) (j%q)
    rw [parity hp (by omega)]
    split
    · have d:CubeReturn.distance m (digit a) (i%q) (j%q)=0:=by omega
      have v:=digits_inj d
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt i hq) fit),
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt j hq) fit)] at v
      have y:=Nat.mod_add_div i q
      rw [v,e,Nat.mod_add_div] at y
      exact False.elim (ne y)
    rfl
  rfl
end Pro8.CounterSupport
end
