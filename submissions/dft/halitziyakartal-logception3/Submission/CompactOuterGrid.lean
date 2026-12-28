prelude
import Submission.FivePrograms

section
open Nat (le_of_eq le_of_lt le_refl le_trans lt_of_le_of_lt lt_of_lt_of_le mul_le_mul_left
  mul_le_mul_right mul_pos mul_two ne_of_gt pow_le_pow_left two_pow_pos)
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor
noncomputable section
universe u
open DigitArith ReelKit Ty Spectral SumRing Festival Venue PlainAxis Dual
open Modulus Notch
open Lean.Grind Semiring CommSemiring Field
variable [F:Venue] {m:Bool}{ι:Type u}{b:Bench m ι}{l t n d a B s g:ι→Nat}{r o:ι→Axes}
variable [Quarter] [PhaseLaw] [Dual] [Reflect] [Venue.Char0]
set_option maxHeartbeats 1800000

structure Grid (b:Bench m ι) (t g K:ι→Nat) (o:ι→Axes) : Prop where
  alphabet:b.Alphabet o g t
  level:b.FreeWord t
  cap:Small b.size fun i=>2^K i
  roots:b.Computes (Ty.a sc) fun i=>Tape.tab (K i+1) wheel
  quarter:b.HasIConst

namespace Grid
variable {K:ι→Nat} {κ:Type u} {c:Bench m κ} {f:κ→ι}
omit [Dual] [Reflect] [Venue.Char0] in
theorem move (j:b.Grid t g K o)(e:c.FreeReads b f):
    c.Grid (fun i=>t (f i)) (fun i=>g (f i)) (fun i=>K (f i)) (fun i=>o (f i)):=by
  have p:c.PolyReads b f:=⟨e.1.toPoly _,e.2⟩
  exact ⟨j.alphabet.move p,j.level.transfer e,(j.cap.reindex f).trans e.2,pull p j.roots,j.quarter.on p⟩
omit [Dual] [Reflect] [Venue.Char0] in
theorem fetch (j:b.Grid t g K o)(q:b.PolyWord d)(z:∀i,d i≤K i):
    b.Computes sc (fun i=>knot (2^d i)):=
  Can.pick (t:=sc) (n:=fun i=>K i+1) (fun _=>wheel) j.roots q.dry (fun _=>Nat.lt_succ_of_le (z _))

end Grid

def Plates (b:Bench m ι) (t n B d a:ι→Nat):Prop:=
  ∀ {z:ι→F.K→F.K},b.Tone t z → (∀i v,PrimRoot v (t i)→PrimRoot (z i v^2) (n i)) →
  b.Staged t (fun i=>B i*n i) d a (fun i v=>Hall.allLanes (n i) (z i v^2))

namespace Grid
variable {K:ι→Nat}

theorem base (j:b.Grid t g K o)(m0:b.PolyWord n) (p:∀i,0<n i)
    (D:b.PolyWord d) (bound:∀i,axisBudget (n i)≤d i) (low:∀i,d i≤K i):
    b.Plates t n (fun _=>4) (fun i=>groupDepth (d i)) (fun _=>1):=by
  let U i:=axisBudget (n i)
  have w:b.PolyWord U:=(((WordIn.wc 2).mul m0).logarithm ((WordIn.wc 2).mul m0).small).add (.wc 1)
  have q:=j.fetch w fun i=>le_trans (bound i) (low i)
  have pm i:=knot_primitive (2^U i) (two_pow_pos _)
  have nz i:=(pm i).ne_zero (ne_of_gt (two_pow_pos _))
  have v:=w.sub (.wc 1)
  have R:b.RootData (fun i=>U i-1) (fun i=>knot (2^U i)):=
    ⟨v,v.pow2 (j.cap.mono fun i=>Nat.pow_le_pow_right (by decide)
      ((Nat.sub_le ..).via ((bound i).via (low i)))),computePowers q,nz⟩
  have c:=Tone.base j.alphabet.degree j.alphabet.pos q
    (fun i=>Dual.norm (two_pow_pos _) (pm i).pow_eq_one) nz
  intro z Z r
  refine Script.plate j.alphabet j.quarter m0 D R c Z p (fun _=>Nat.succ_pos _) bound ?_
  intro i v e
  exact ⟨le_refl _,le_of_lt (axisBudget_above _),axisBudget_pow _ (p i),pm i,
    fun a=>(r _ _ e).ne_zero (ne_of_gt (p i)) (by rw [a,pow_two,zero_mul]),r _ _ e⟩

end Grid

namespace Parcel.Cargo
variable {P:ι→Cargo}
structure Provision (b:Bench m ι)(n:ι→Nat)(P:ι→Cargo) (condition:Prop):Prop where
  fits:condition
  alphabet:b.Grid (fun i=>(P i).t) (fun i=>(P i).g) (fun i=>batchOrder (n i)) (fun i=>(P i).q)
  jobs:b.PolyWord fun i=>(P i).J
  time:b.PolyWord fun i=>(P i).d
  chips:b.PolyWord (fun i=>Notch.count (P i).q (P i).g)
  collar:∀i,Pro9.B10.Sparse.height (P i).t+4≤batchOrder (n i)
  plates:(b.scan (fun i=>od (n i))).FreeWord (fun j=>radix (n j.i) j.j) →
    (∀j:During (fun i=>od (n i)),0<radix (n j.i) j.j) →
    (b.scan (fun i=>od (n i))).Plates (fun j=>(P j.i).t) (fun j=>radix (n j.i) j.j)
    (fun j=>(P j.i).J) (fun j=>(P j.i).d) (fun j=>(P j.i).a)

abbrev Resources (b:Bench m ι)(n:ι→Nat)(P:ι→Cargo):=Provision b n P (∀i,(P i).Fits (n i))

omit [Reflect] [Venue.Char0] in
theorem issue {c:Prop}
    (p:∀i,0<n i)(a:Provision b n P c)
    (m0:Small b.size fun i=>depth (n i))
    (given:b.Now axisDataTy fun i=>axisData (n i)):
    ∃f:ι→Nat→Festival,(∀i,(P i).Master (n i) (f i)) ∧ b.Computes (Ty.a rollTy) (fun i=>(P i).rolls (n i) (f i)):=by
  let Q i:=od (n i)
  let V i:=depth (n i)
  obtain ⟨v,_,w⟩:=axisData_words given m0 a.alphabet.cap p
  have q:b.FreeWord Q:=(v.sub (.wc 1)).congr fun _=>Nat.add_sub_cancel ..
  let I (j:During Q):During V:=⟨j.i,j.j,Nat.lt_succ_of_lt j.hj⟩
  have E:=FreeReads.scan b Q
  have U:=E.select (f:=I) (scanIndex q).toMoves
  let X (j:During Q):=batchChirps (n j.i) false j.j
  have givenX:(b.scan Q).Computes sc X:=((scanNow (t:=sc)
    (x:=fun i=>batchChirps (n i) false) given.snd.snd.snd.snd).transfer U).toPoly _
  have pos (i:During Q):0<radix (n i.i) i.j:=lt_of_lt_of_le (by decide)
    ((largeAxes_logSpec _ (p i.i)).square.isles.good _ (I i).hj)
  have hz (i:During Q):PrimRoot (X i^2) (radix (n i.i) i.j):=batchChirps_primitive _ (p i.i) false (I i).hj
  have xnz i:X i≠0:=fun e=>(hz i).ne_zero (ne_of_gt (pos i)) (by rw [pow_succ,e,mul_zero])
  have G:=(a.alphabet.move E).alphabet
  have Y:=Tone.base G.degree G.pos givenX (fun i=>norm (mul_pos (by decide:0<2) (pos i))
    (by rw [powStride];exact (hz i).pow_eq_one)) xnz
  obtain ⟨z,S,F,D,R⟩:=a.plates (w.transfer U) pos Y (fun i _ _=>hz i)
  let f (i:ι) (j:Nat):=if e:j<Q i then z ⟨i,j,e⟩ else Festival.tick Phase.idle
  have eq (i:ι)(j:Nat)(e:j<od (n i)):f i j=z ⟨i,j,e⟩:=dite_eq_left e
  refine ⟨f,?_,tab (t:=rollTy) (q.grain _) _ (S.rows.congr fun i=>by rw [eq _ _ i.hj])⟩
  intro i;constructor
  · intro j hj;rw [eq _ _ hj];exact ⟨F ⟨i,j,hj⟩,D ⟨i,j,hj⟩⟩
  intro j hj v hv x k hk
  rw [eq _ _ hj]
  refine (R ⟨i,j,hj⟩ v hv x x (fun _ _=>rfl) k hk).trans ?_
  dsimp only [X,key]
  rw [batchChirps_sq _ (p i),show orders (n i)=(largeModulusAxes (n i)).vol from
    (largeAxes_logSpec _ (p i)).square.agrees.symm]

end Parcel.Cargo
namespace Parcel.Cargo
variable {L:Nat} {P:Nat→Cargo}

def traffic (L:Nat)(P:Nat→Cargo)(rate:Nat→Nat)(n:Nat):=
  if L≤axisBudget n then (P n).fare rate n else 0
abbrev storage:=(p (Ty.a rollTy) (p sc (p w (p w (p w (p w (p w (Ty.a (Ty.a (p w sc))))))))))
def store (u:Cargo)(n:Nat)(f:Nat→Festival):Cell storage:=
  (u.rolls n f,Pro9.B10.Sparse.wheel u.t,u.J,u.d,u.t,Notch.count u.q u.g,2^u.g,taps u.t u.q u.g)

def Produce (L:Nat)(P:Nat→Cargo)(m:Bool):Prop:=
  ∀{ι:Type u}{b:Bench m ι}{n:ι→Nat}, Board b n → (∀i,L≤axisBudget (n i)) →
    (∀i,Open (n i)) ∧ ∃(τ:Ty)(state:ι→Cell τ),(tiny m n).Computes τ state ∧
      Resources ((tiny m n).extend τ state) n (fun i=>P (n i))

omit [Reflect] [Venue.Char0] in
theorem produceTicket {cond:Prop} (h:Board b n) (ok:cond→Gate P n)
    (made:∃(τ:Ty)(state:ι→Cell τ),(tiny m n).Computes τ state ∧
      Provision ((tiny m n).extend τ state) n (fun i=>P (n i)) cond):
    Ticket P b n:=by
  let T:=tiny m n
  have src:T.Now axisDataTy (fun i=>axisData (n i)):=Can.second
  have H:=h.dims.largeModulusAxes_in
  obtain ⟨τ,state,save,a⟩:=made
  let T':=T.extend τ state
  have enter:=FreeReads.extend T (t:=τ) state
  have bridge:T.Computes (p T.tray τ) (fun i=>(T.env i,state i)):=(Can.id.toPoly _).pair save
  obtain ⟨f,s,paid⟩:=issue h.dims.pos a H.countS (src.transfer enter)
  have G:=a.alphabet.alphabet
  have I:=((G.degree.logarithm G.degree.small).sub (.wc 2)).add (.wc 4)
  have collar:=a.alphabet.fetch I a.collar
  let y i:=store (P (n i)) (n i) (f i)
  have all:T'.Computes storage y:=(paid.pair (collar.pair (a.jobs.dry.pair (a.time.dry.pair
    (G.degree.dry.pair (a.chips.dry.pair (G.mask.dry.pair G.taps)))))))
  refine ⟨ok a.fits,f,storage,y,bridge.pipe all,?_⟩
  intro q e V
  have W:=V.snd.snd
  have hq:Small q.size (budget n):=h.dims.budgetFree.small.trans e.2
  exact ⟨s,V.fst,V.snd.fst,
    ⟨W.fst.toPoly _,a.jobs.small.trans hq⟩,
    ⟨W.snd.fst.toPoly _,a.time.small.trans hq⟩,
    ⟨W.snd.snd.fst.toPoly _,G.degree.small.trans hq⟩,
    ⟨W.snd.snd.snd.fst.toPoly _,a.chips.small.trans hq⟩,
    ⟨W.snd.snd.snd.snd.fst.toPoly _,G.mask.small.trans hq⟩,
    W.snd.snd.snd.snd.snd⟩

open Pro9.B10.LineWalsh
def method (L:Nat)(P:Nat→Cargo)(rate:Nat→Nat):FourierMethod:=batchPlan (traffic L P rate)
omit [Reflect] in
theorem kernel {rate:Nat→Nat} (made:Produce.{u} L P m)
    (run:Runs (fun k=>2^k*rate k)) (pos:∀k,0<rate k)
    (mono:Increasing rate):FourierKernel.{u} (method L P rate) m:=by
  refine supplyAt (P:=P) (policy:=traffic L P) L (fun _ h=>ite_eq_left h)
    ?_ mono (tables run pos mono)
  intro ι b n h big
  obtain ⟨o,r⟩:=made h big
  exact produceTicket h (fun good=>⟨o,good⟩) r
end Parcel.Cargo
end
end OAI.PowerSaving.RAM.Bench
end

section
/- Shrink a balanced CRT deck until its binary budget reaches the cutoff. -/

open Nat (le_of_eq le_of_lt le_refl le_trans lt_of_le_of_lt lt_of_lt_of_le mul_le_mul
  mul_le_mul_left mul_le_mul_right mul_pos pow_le_pow_left pow_le_pow_right two_pow_pos)
open OAI.PowerSaving AxisTensor Modulus RAM Bench Parcel
open DigitArith ReelKit Ty Spectral SumRing Festival Venue PlainAxis Dual
set_option maxHeartbeats 1800000

/- Two fixed decks and a movable cut. Parameters depend only on the
   binary budget P. Geometric part of a balanced outer grid. -/
namespace Pro9.B10.Q64.Grid63
section

def source (P:Nat):=2^(P-2)
def pool (P:Nat):=largeOddPart (source P)
def size (P:Nat):=(P-(Y P+12))/(Y P+2)
def pick (P j:Nat):Axes:=fun i=>
  if i<size P-j then (pool P).q i else (pool (16*P)).q (i-(size P-j))
def weight (P j:Nat):=extent (pick P j) (size P)
def Ready (P:Nat):Prop:=100≤P ∧ 64*(Y P+1)^2≤P

theorem ready:Tail Ready:=by
  refine ((far 100).and (log_growth.lift (exponential (64*4) 2))).mono ?_
  rintro P ⟨w,s⟩
  refine ⟨w,?_⟩
  have a:Y P+1≤2*(P.log2+1):=by unfold Y logK;omega
  apply le_trans (mul_le_mul_left _ (pow_le_pow_left a 2))
  rw [Nat.mul_pow,←Nat.mul_assoc]
  exact le_trans s (Nat.log2_self_le (by omega))

variable {P:Nat}
theorem source_positive (P:Nat):0<source P:=two_pow_pos _
theorem budget (h:100≤P):axisBudget (source P)=P:=by
  unfold source axisBudget
  rw [←Nat.pow_succ',Nat.log2_two_pow];omega
theorem heightE (h:100≤P):Modulus.height (source P)=2*P:=by
  unfold Modulus.height;rw [budget h,ite_eq_right (by omega)]
theorem deckAt (h:100≤P):DeckAt (source P) (2*P) (pool P):=by
  rw [←heightE h]
  exact deck_at (source_positive _) _
theorem oddPrime (h:100≤P) {i:Nat} (u:i<(pool P).l):
    Supply.Bare ((pool P).q i) ∧ P≤(pool P).q i ∧ (pool P).q i≤4*P:=by
  have t:=(deckAt h).vars i u
  rw [budget h] at t
  exact ⟨Notch.deck_prime _ i u,t.1,by omega⟩

theorem space (h:100≤P):2^(P-1)≤(pool P).vol*(16*P):=by
  let n:=source P
  have t:=largeAxes_logSpec _ (source_positive P)
  have a:2*n≤(pool P).vol*tailPower n:=by
    have z:=t.lower
    unfold largeModulusAxes at z
    rw [ite_eq_left (source_positive _)] at z
    exact z
  have b:tailPower n≤16*P:=by
    have u:=t.tight (pool P).l (Nat.lt_succ_self _)
    change (if (pool P).l=(pool P).l then (if 0<n then tailPower n else 1) else _)≤_ at u
    rw [ite_eq_left rfl,ite_eq_left (source_positive _),heightE h] at u
    omega
  have e:2^(P-1)=2*n:=by unfold n source;rw [←Nat.pow_succ',show (P-2).succ=P-1 by omega]
  rw [e]
  exact le_trans a (mul_le_mul_left _ b)

theorem sizes (h:Ready P):
    size P*(Y P+2)+Y P+12≤P ∧ P≤size P*(Y P+3) ∧ 0<size P:=by
  let v:=Y P
  let a:=size P
  have u:64*(v+1)^2≤P:=h.2
  have p:=Nat.le_self_pow (by decide:2≠0) (v+1)
  have w:a*(v+2)≤P-(v+12):=Nat.div_mul_le_self ..
  have z:P-(v+12)<(a+1)*(v+2):=(Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self _)
  have b:2*v+14≤a:=by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
    change (2*v+14)*(v+2)≤P-(v+12)
    rw [Nat.add_mul,Nat.mul_assoc,Nat.mul_add v]
    rw [Nat.pow_two,Nat.succ_mul v,Nat.mul_succ v v] at u
    omega
  rw [Nat.succ_mul] at z
  change a*(v+2)+v+12≤P ∧ P≤a*(v+3) ∧ 0<a
  rw [Nat.mul_succ a (v+2)]
  omega

private theorem cap (r:Axes) (B l:Nat) (h:∀i<l,r i≤B):extent r l≤B^l:=by
  induction l with
  | zero=>exact le_refl _
  | succ l ih=>
    rw [extent,Nat.pow_succ]
    exact mul_le_mul (ih (fun i z=>h i (by omega))) (h l (by omega))

private theorem supply {Q L:Nat} (p:100≤Q) (h:Q≤2^L)
    (a:size P*(L+2)+L+12≤Q):
    size P≤(pool Q).l:=by
  apply Nat.le_of_not_lt; intro n
  have v:4*Q≤2^(L+2):=by
    rw [show L+2=2+L by omega,Nat.pow_add]
    exact mul_le_mul_left _ h
  have b:(pool Q).vol≤(2^(L+2))^(size P):=by
    rw [(deckAt p).square.agrees]
    exact le_trans (cap _ _ _ (fun _ x=>le_trans (oddPrime p x).2.2 v))
      (pow_le_pow_right (two_pow_pos _) (le_of_lt n))
  have u:=le_trans (space p) (mul_le_mul b (mul_le_mul_left 16 h))
  rw [←Nat.pow_mul,show 16=2^4 by rfl,←Nat.pow_add,←Nat.pow_add,Nat.mul_comm (L+2)] at u
  have:=(Nat.pow_le_pow_iff_right (by decide:1<2)).mp u;omega

theorem enough (h:Ready P):size P≤(pool P).l ∧ size P≤(pool (16*P)).l:=by
  have p:=h.1
  have a:=sizes h
  have q:P≤2^Y P:=le_of_lt Nat.lt_log2_self
  refine ⟨supply p q a.1,supply (L:=Y P+4) (by omega) ?_ ?_⟩
  · rw [Nat.pow_add,Nat.mul_comm];exact mul_le_mul_right _ q
  have r:size P≤P:=le_trans (Nat.div_le_self ..) (Nat.sub_le ..)
  rw [show Y P+4+2=Y P+2+4 by omega,Nat.mul_add]
  omega
end

section
theorem picked {P:Nat} (h:Ready P) {i:Nat} (u:i<size P) (j:Nat):
    Supply.Bare (pick P j i) ∧ P≤pick P j i ∧ pick P j i≤64*P:=by
  have z:=h.1
  rw [pick]
  split
  · have a:=oddPrime z (lt_of_lt_of_le u (enough h).1)
    exact ⟨a.1,a.2.1,by omega⟩
  have b:=oddPrime (by omega:100≤16*P)
    (lt_of_lt_of_le (by omega:i-(size P-j)<size P) (enough h).2)
  exact ⟨b.1,by omega,by omega⟩

def seek (P n:Nat) : Nat→Nat
  | 0=>0
  | j+1=>if weight P (j+1)*P≤2*n then j+1 else seek P n j
def choice (n:Nat):=seek (axisBudget n) n (size (axisBudget n))
def odd (n:Nat):PrimeList:=⟨size (axisBudget n),pick (axisBudget n) (choice n),
  weight (axisBudget n) (choice n)⟩
def exponent (n:Nat):=((2*n-1)/(odd n).vol).log2+1
def axes (n:Nat):=(odd n).pushQ (2^exponent n)

end

section
def glue (x y:PrimeList):Axes:=fun i=>if i<x.l then x.q i else y.q (i-x.l)
end

section
open Notch
variable {x y:PrimeList} {l:Nat}

theorem glued_first (h:l≤x.l):extent (glue x y) l=extent x.q l:=by
  apply PrimeList.extent_congr
  intro i u;rw [glue,ite_eq_left (by omega)]
theorem glued_both (x y:PrimeList) (l:Nat):
    extent (glue x y) (x.l+l)=extent x.q x.l*extent y.q l:=by
  rw [extent_append,glued_first (le_refl _)]
  apply congrArg (Nat.mul _)
  apply PrimeList.extent_congr
  intro a _
  rw [shiftedAxes,glue,ite_eq_right (by omega),Nat.add_sub_cancel_left]

end

section
variable {P j n:Nat}
theorem start (h:Ready P) (p:P=axisBudget n):weight P 0*P≤2*n:=by
  have z:=h.1
  have q:P≤2^Y P:=le_of_lt Nat.lt_log2_self
  have x:4*P≤2^(Y P+2):=by rw [Nat.pow_add,Nat.mul_comm];exact mul_le_mul_right _ q
  have a:weight P 0≤(2^(Y P+2))^(size P):=by
    unfold weight
    have v:∀i<size P,pick P 0 i≤2^(Y P+2):=by
      intro i u
      rw [pick,ite_eq_left (show i<size P-0 from u)]
      exact le_trans (oddPrime z (Nat.lt_of_lt_of_le u (enough h).1)).2.2 x
    exact cap _ _ _ v
  apply le_trans (mul_le_mul a q)
  rw [←Nat.pow_mul,←Nat.pow_add,Nat.mul_comm (Y P+2)]
  have u:=sizes h
  unfold axisBudget at p
  exact le_trans (pow_le_pow_right (by decide) (by omega:_≤(2*n).log2))
    (Nat.log2_self_le (by rintro e;rw [e] at p;change P=0+1 at p;omega))

theorem finish (h:Ready P) (p:P=axisBudget n):2*n<weight P (size P)*P:=by
  have z:=h.1
  have q:2^(Y P+3)≤16*P:=by
    change 2^(P.log2+1+3)≤16*P
    rw [show P.log2+1+3=4+P.log2 by omega,Nat.pow_add]
    exact mul_le_mul_left _ (Nat.log2_self_le (by omega))
  have v:∀i<size P,2^(Y P+3)≤pick P (size P) i:=by
    intro i u
    simp only [pick,Nat.sub_self,Nat.not_lt_zero,ite_false,Nat.sub_zero]
    exact le_trans q (oddPrime (by omega:100≤16*P) (lt_of_lt_of_le u (enough h).2)).2.1
  have b:=extent_lower_pow _ _ _ v
  rw [←Nat.pow_mul,Nat.mul_comm (Y P+3)] at b
  have a:=axisBudget_above n
  rw [←p] at a
  exact lt_of_lt_of_le a <| le_trans (pow_le_pow_right (by decide) (sizes h).2.1)
    <| le_trans b <| Nat.le_mul_of_pos_right _ (by omega)

theorem both (P j i:Nat):extent (pick P j) (size P-j+i)=
    extent (pool P).q (size P-j)*extent (pool (16*P)).q i:=
  glued_both ⟨size P-j,(pool P).q,0⟩ (pool (16*P)) i

theorem pieces (s:j≤size P):weight P j=
    extent (pool P).q (size P-j)*extent (pool (16*P)).q j:=by
  rw [←both, Nat.sub_add_cancel s];rfl

theorem step (h:Ready P) (s:j<size P):weight P (j+1)≤64*weight P j:=by
  have z:=h.1
  have a:=(oddPrime z (lt_of_lt_of_le (by omega:size P-(j+1)<size P) (enough h).1)).2.1
  have b:=(oddPrime (by omega:100≤16*P) (lt_of_lt_of_le s (enough h).2)).2.2
  have u:(pool (16*P)).q j≤64*(pool P).q (size P-(j+1)):=by omega
  rw [pieces s,pieces (le_of_lt s),show size P-j=size P-(j+1)+1 by omega,
    extent,extent]
  exact le_trans (mul_le_mul_left _ (mul_le_mul_left _ u)) (le_of_eq (by ac0))

theorem seek_spec (h:Ready P) (p:P=axisBudget n) (k:Nat):
    seek P n k ≤ k ∧ weight P (seek P n k)*P≤2*n ∧
    (seek P n k<k → 2*n < weight P (seek P n k+1)*P):=by
  induction k with
  | zero=>exact ⟨le_refl _,start h p,fun u=>False.elim (Nat.lt_irrefl 0 u)⟩
  | succ k ih=>
    rw [seek]
    split
    · rename_i u
      exact ⟨le_refl _,u,by omega⟩
    · refine ⟨by omega,ih.2.1,fun _=>?_⟩
      by_cases g:seek P n k<k
      · exact ih.2.2 g
      rw [show seek P n k=k by omega];omega

end

/- RAM construction of the two prime pools and a selected radix. -/
section
universe u
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {P j i:ι→Nat}
theorem poolRead (p:b.PolyWord P) (cap:Small b.size fun i=>2^P i) (big:∀i,100≤P i)
    (q:b.PolyWord j) (fit:∀i,j i<(pool (P i)).l):
    b.PolyWord fun i=>(pool (P i)).q (j i):=by
  let N i:=source (P i)
  have s:b.PolyWord N:=(p.sub (.wc 2)).pow2
    (cap.mono fun _=>pow_le_pow_right (by decide) (Nat.sub_le ..))
  let e:=b.extend (Ty.p w w) fun i=>(N i,P i)
  have h:e.LenCtx P N:=⟨⟨Can.second.fst,s.small⟩,⟨Can.second.snd,p.small⟩,
    fun i=>budget (big i),fun _=>source_positive _⟩
  have pack:b.Computes primeListTy (fun i=>primeListT (largeModulusAxes (N i))):=
    (Can.id.pair (s.dry.pair p.dry)).pipe
      (PolyCan.weaken h.largeModulusAxes_in.tape (.self _) p.small)
  refine ⟨(Can.pick (t:=w) (n:=fun i=>depth (N i)) (fun i=>radix (N i)) pack.snd
    q.dry (fun i=>Nat.lt_succ_of_lt (fit i))).congr ?_,((Small.const _ 4).mul p.small).mono fun i=>
      (oddPrime (big i) (fit i)).2.2⟩
  intro i
  exact ite_eq_right (Nat.ne_of_lt (fit i))

theorem lengthRead (p:b.PolyWord P):b.PolyWord fun i=>size (P i):=by
  have v:=(p.logarithm p.small).add (.wc 1)
  exact (p.sub (v.add (.wc 12))).div (v.add (.wc 2))

theorem pickRead (p:b.PolyWord P) (cap:Small b.size fun i=>2^(16*P i))
    (good:∀i,Ready (P i)) (sel:b.PolyWord j) (idx:b.PolyWord i)
    (fit:∀v,i v<size (P v)):
    b.PolyWord fun v=>pick (P v) (j v) (i v):=by
  have w:=lengthRead p
  have left:=poolRead p (cap.mono fun _=>pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by decide:0<16)))
    (fun v=>(good v).1) idx (fun v=>lt_of_lt_of_le (fit v) (enough (good v)).1)
  have right:=poolRead ((WordIn.wc 16).mul p) cap (fun v=>by have:=(good v).1;omega)
    (idx.sub (w.sub sel)) (fun v=>lt_of_le_of_lt (Nat.sub_le ..) (lt_of_lt_of_le (fit v) (enough (good v)).2))
  exact iteN (Decides.lt idx (w.sub sel)) left right

omit F in
theorem pickHeight {P j k:Nat} (h:Ready P) (hk:k≤size P):
    extent (pick P j) k≤2^(16*P):=by
  have u:P≤2^Y P:=le_of_lt Nat.lt_log2_self
  have b:64*P≤2^(Y P+6):=by rw [Nat.pow_add,Nat.mul_comm];exact mul_le_mul_right _ u
  apply le_trans (cap _ _ _ fun i z=>le_trans (picked h (lt_of_lt_of_le z hk) j).2.2 b)
  rw [←Nat.pow_mul,Nat.mul_comm]
  apply pow_le_pow_right (by decide)
  apply le_trans (mul_le_mul_right _ hk)
  have a:=sizes h
  have t:size P≤P:=le_trans (Nat.div_le_self ..) (Nat.sub_le ..)
  rw [show Y P+6=Y P+2+4 by omega,Nat.mul_add]
  omega

theorem weightRead (p:b.PolyWord P) (cap:Small b.size fun i=>2^(16*P i))
    (good:∀i,Ready (P i)) (sel:b.PolyWord j):
    b.PolyWord fun v=>weight (P v) (j v):=by
  let f i:=extent (pick (P i) (j i))
  let l i:=size (P i)
  have w:=lengthRead p
  refine ⟨loop w (t:=Ty.w) f (.wc 1) ?_,cap.mono fun i=>pickHeight (good i) (le_refl _)⟩
  let E:=PolyReads.climbs (t:=Ty.w) b l f
  have old:(b.climbs l Ty.w f).PolyWord (fun i=>f i.i i.j):=
    ⟨PolyMoves.token (t:=Ty.w) b l b.size f,(cap.reindex During.i).mono fun i=>pickHeight (good _) (le_of_lt i.hj)⟩
  have u:=pickRead (draw E p) (cap.reindex During.i) (fun i=>good _) (draw E sel)
    (climbIndex (t:=Ty.w) w f) (fun i=>i.hj)
  exact (old.mul u).dry

variable {n:ι→Nat}
theorem evalChoice (d:b.PolyWord (fun i=>2*n i))
    (p:b.PolyWord fun i=>axisBudget (n i)) (u:Small b.size fun i=>2^(16*axisBudget (n i))) (good:∀i,Ready (axisBudget (n i))):
    b.PolyWord fun i=>choice (n i):=by
  let P i:=axisBudget (n i)
  let f i:=seek (P i) (n i)
  let l i:=size (P i)
  have w:=lengthRead p
  refine ⟨loop w (t:=Ty.w) f (.wc 0) ?_,w.small.mono fun i=>(seek_spec (good i) rfl _).1⟩
  let E:=PolyReads.climbs (t:=Ty.w) b l f
  have old:(b.climbs l Ty.w f).PolyWord (fun i=>f i.i i.j):=
    ⟨PolyMoves.token (t:=Ty.w) b l b.size f,w.small.during.mono fun i=>(seek_spec (good i.i) rfl _).1⟩
  have idx:=(climbIndex (t:=Ty.w) w f).add (.wc 1)
  have y:=weightRead (draw E p) (u.reindex During.i) (fun i=>good _) idx
  exact (iteN (Decides.lt (draw E d) (y.mul (draw E p))) old idx).dry.congr fun i=>by
    unfold f P;rw [seek];split <;> split <;> first | rfl | omega

theorem evalOdd (r:b.PolyWord n) (good:∀i,Ready (axisBudget (n i))):
    b.PrimeListIn b.size (fun i=>odd (n i)):=by
  have d:=(WordIn.wc 2).mul r
  have p:b.PolyWord (fun i=>axisBudget (n i)):=(d.logarithm d.small).add (.wc 1)
  have cap:Small b.size fun i=>2^(16*axisBudget (n i)):=
    (((Small.const _ 4).mul r.small).pow 16).mono fun i=>by
      rw [Nat.mul_comm 16,Nat.pow_mul]
      exact pow_le_pow_left (axisBudget_pow _ (by
        have a:=(good i).1;apply Nat.pos_of_ne_zero;intro h
        rw [h] at a;exact (by decide:¬100≤axisBudget 0) a)) _
  have w:=lengthRead p
  have q:=evalChoice d p cap good
  have z:=weightRead p cap good q
  refine ⟨(w.dry.pair z.dry).pair (tab (t:=Ty.w) w _ ?_),w.small,z.small,w.small⟩
  let E:=PolyReads.scan b (fun i=>size (axisBudget (n i)))
  exact (pickRead (draw E p) (cap.reindex During.i) (fun i=>good _) (draw E q)
    (scanIndex w) (fun i=>i.hj)).dry

theorem axesRead {x:ι→PrimeList} (A:b.PrimeListIn b.size x)
    (Z:b.Now primeListTy fun i=>primeListT (x i)) (sq:∀i,(x i).Square):
    b.AxisCtx (fun i=>(x i).l) (fun i=>(x i).q) ∧ b.FreeWord (fun i=>(x i).vol):=by
  have d:Small b.size (fun i=>extent (x i).q (x i).l):=
    A.volume.mono fun i=>le_of_eq (sq i).agrees.symm
  refine ⟨⟨⟨Z.fst.fst.toPoly _,A.countB⟩,fun i=>(sq i).isles.good,d,
    ⟨(scanNow (t:=Ty.w) (x:=fun i=>(x i).q) Z.snd).toPoly _,(d.reindex During.i).mono ?_⟩⟩,
    ⟨Z.fst.snd.toPoly _,A.volume⟩⟩
  intro i
  exact Nat.le_of_dvd (sq i.i).isles.good.extent_pos (split_axis (sq i.i).isles i.j i.hj).1

end

section
variable {P j n:Nat}
theorem window (h:Ready (axisBudget n)):
    (odd n).vol*axisBudget n≤2*n ∧ 2*n<64*((odd n).vol*axisBudget n):=by
  have a:=seek_spec h (n:=n) rfl (size (axisBudget n))
  have t:choice n<size (axisBudget n):=by
    apply Nat.lt_of_le_of_ne a.1
    intro e
    have u:=a.2.1
    rw [e] at u
    exact Nat.not_le_of_gt (finish h rfl) u
  refine ⟨a.2.1,lt_of_lt_of_le (a.2.2 t) ?_⟩
  rw [←Nat.mul_assoc]
  exact mul_le_mul_right _ (step h t)

open Notch
/- The two deck prefixes and the successive grid layers both use
   disjoint prime bands, in opposite orders. -/
theorem glued_safe {x y:PrimeList} (hx:Safe x.q x.l) (hy:Safe y.q y.l)
    (s:∀i<x.l,∀j<y.l,(x.q i).R118Apart (y.q j)):
    Safe (glue x y) (x.l+y.l):=by
  have bounds (i:Nat) (h:i<x.l+y.l):4≤glue x y i ∧ Supply.Bare (glue x y i):=by
    rw [glue];split
    · exact ⟨hx.large _ (by omega),hx.prime _ (by omega)⟩
    exact ⟨hy.large _ (by omega),hy.prime _ (by omega)⟩
  refine ⟨⟨fun i t=>le_trans (by decide) (bounds i t).1,?_⟩,
    fun i t=>(bounds i t).1,fun i t=>(bounds i t).2⟩
  intro i h
  by_cases u:i<x.l
  · rw [glued_first (le_of_lt u),glue,ite_eq_left u];exact hx.split.apart i u
  have e:extent (glue x y) i=extent x.q x.l*extent y.q (i-x.l):=by
    rw [←glued_both,Nat.add_sub_of_le (by omega)]
  rw [e,glue,ite_eq_right u]
  refine Nat.R118Apart.mul_right ?_ (hy.split.apart _ (by omega))
  suffices ∀l≤x.l,(y.q (i-x.l)).R118Apart (extent x.q l) from this _ (le_refl _)
  intro l hl
  induction l with
  | zero=>exact Nat.gcd_one_right _
  | succ l ih=>exact (ih (by omega)).mul_right (s _ hl _ (by omega)).symm

theorem prefixSafe (p:100≤P) {l:Nat} (e:l≤(pool P).l):Safe (pool P).q l:=
  ⟨(deckAt p).square.isles.cut e,fun _ h=>le_trans (by omega) (oddPrime p (lt_of_lt_of_le h e)).2.1,
    fun _ h=>(oddPrime p (lt_of_lt_of_le h e)).1⟩

theorem safe (h:Ready P) (j:Nat):Safe (pick P j) (size P):=by
  let x:PrimeList:=⟨size P-j,(pool P).q,0⟩
  let y:PrimeList:=⟨size P-x.l,(pool (16*P)).q,0⟩
  have a:=h.1
  have b:100≤16*P:=by omega
  have u:x.l≤(pool P).l:=le_trans (Nat.sub_le ..) (enough h).1
  have v:y.l≤(pool (16*P)).l:=le_trans (Nat.sub_le ..) (enough h).2
  rw [←show x.l+y.l=size P from Nat.add_sub_of_le (Nat.sub_le ..)]
  refine glued_safe (x:=x) (y:=y) (prefixSafe a u) (prefixSafe b v) ?_
  intro i hi k hk
  have s:=oddPrime a (lt_of_lt_of_le hi u)
  have t:=oddPrime b (lt_of_lt_of_le hk v)
  exact (Supply.cop t.1 fun d=>by have:=Nat.le_of_dvd (by omega:0<(pool P).q i) d;omega).symm

theorem volume_odd (h:Ready (axisBudget n)):(odd n).vol%2=1:=by
  have t:=safe h (choice n)
  suffices ∀l≤(odd n).l,extent (odd n).q l%2=1 from this _ (le_refl _)
  intro l s
  induction l with
  | zero=>rfl
  | succ i ih=>
    have a:=t.large i s
    have b:=t.prime i s
    have q:(odd n).q i%2≠0:=fun e=>b.2 ⟨⟨2,by omega⟩,Nat.lt_succ_self 1,e⟩
    rw [extent,Nat.mul_mod,ih (by omega),show (odd n).q i%2=1 by omega]

structure Spec (n:Nat):Prop where
  pos:0<n
  core:Notch.Safe (odd n).q (odd n).l
  oddSquare:(odd n).Square
  parity:(odd n).vol%2=1
  oddBounds:∀ i<(odd n).l, axisBudget n≤(odd n).q i ∧ (odd n).q i≤64*axisBudget n
  tailBounds:axisBudget n≤2^exponent n ∧ 2^exponent n≤128*axisBudget n
  square:(axes n).Square
  lower:2*n≤(axes n).vol
  upper:(axes n).vol<4*n

theorem spec (h:Ready (axisBudget n)):Spec n:=by
  let x:=odd n
  let P:=axisBudget n
  have z:100≤P:=h.1
  have hn:0<n:=by
    apply Nat.pos_of_ne_zero;intro t
    unfold P at z;rw [t] at z;exact (by decide:¬100≤axisBudget 0) z
  have u:=safe h (choice n)
  have v:x.Square:=⟨rfl,u.split⟩
  have w:=window h
  have lo:x.vol<2*n:=lt_of_lt_of_le
    (by have a:=mul_le_mul_left x.vol (by omega:2≤P);have b:=v.pos;omega:x.vol<x.vol*P) w.1
  obtain ⟨sq,done,top,last⟩:=v.complete (volume_odd h) hn lo (bound:=64*P)
    (by rw [Nat.mul_left_comm];exact w.2)
  exact ⟨hn,u,v,volume_odd h,fun _ e=>(picked h e (choice n)).2,
    ⟨Nat.le_of_mul_le_mul_left (le_trans w.1 done) v.pos,
      le_trans last (by omega)⟩,sq,done,top⟩

end

section
def stepN (n:Nat):=64*axisBudget n
def over (d:Nat):=256*(18*(d+2)+49)
variable {n:Nat}

theorem band (h:Ready (axisBudget n)) (i:Nat) (u:i<(axes n).l):
    axisBudget n≤(axes n).q i ∧ (axes n).q i≤128*axisBudget n:=by
  have a:=spec h
  change i<(odd n).l+1 at u
  unfold axes PrimeList.pushQ
  dsimp only
  split
  · exact a.tailBounds
  have b:=a.oddBounds i (by omega);omega

theorem step_budget (n:Nat):axisBudget (stepN n)=Y (axisBudget n)+7:=by
  let P:=axisBudget n
  have plus (i:Nat):(2^i*P).log2=P.log2+i:=by
    induction i with
    | zero=>rw [Nat.pow_zero,Nat.one_mul];rfl
    | succ i ih=>
      rw [Nat.pow_succ',Nat.mul_assoc,Nat.log2_two_mul (Nat.ne_of_gt (mul_pos
        (two_pow_pos _) (show 0<P from Nat.succ_pos _))),ih,Nat.add_assoc]
  change (2*(64*P)).log2+1=P.log2+1+7
  rw [←Nat.mul_assoc,show 2*64=2^7 by decide,plus]

end

section
open Notch
theorem glued_count (x y:PrimeList):
    count (glue x y) (x.l+y.l)=count x.q x.l*count y.q y.l:=by
  unfold Notch.count
  rw [extent_append]
  congr 1
  · apply PrimeList.extent_congr
    intro i u
    change glue x y i-1=x.q i-1;rw [glue,ite_eq_left u]
  · apply PrimeList.extent_congr
    intro i _
    change glue x y (x.l+i)-1=y.q i-1
    rw [glue,ite_eq_right (by omega),Nat.add_sub_cancel_left]


end
end Pro9.B10.Q64.Grid63

namespace Pro9.B10.Q64.Grid63.Chain
section
def level (n:Nat):=axisBudget (stepN n)
def span (n:Nat):=(axes (stepN n)).l
def width (n:Nat):Nat→Nat
  | 0=>1
  | j+1=>span n*width (stepN n) j
def bits (n:Nat):Nat→Nat
  | 0=>2
  | j+1=>8+bits (stepN n) j*span n
def time (n:Nat):Nat→Nat
  | 0=>groupDepth (level n+1)
  | j+1=>over (time (stepN n) j)
def last (n:Nat):Nat→Nat
  | 0=>level n
  | j+1=>last (stepN n) j
def Valid (n:Nat):Nat→Prop
  | 0=>1024≤level n
  | j+1=>Ready (level n) ∧ Valid (stepN n) j

variable {n r:Nat}
theorem slide (n:Nat):level (stepN n)=Y (level n)+7:=step_budget (stepN n)

theorem telescope (h:Ready (level n)):
    span n*(level (stepN n)-5)+10≤level n:=by
  rw [slide,show Y (level n)+7-5=Y (level n)+2 by omega]
  change (size (level n)+1)*(Y (level n)+2)+10≤_
  rw [Nat.succ_mul]
  have u:=sizes h;omega

theorem span_two (h:Ready (level n)):2≤span n:=Nat.succ_le_succ (sizes h).2.2

theorem fit_bits (h:Valid n r):64*bits n r+640≤level n:=by
  induction r generalizing n with
  | zero=>rw [Valid] at h;rw [bits];omega
  | succ r ih=>
    rw [Valid] at h
    have t:=telescope h.1
    have a:=le_trans (mul_le_mul_left (span n)
      (show 64*bits (stepN n) r+635≤level (stepN n)-5 by have:=ih h.2;omega)) (by omega:_≤level n-10)
    rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_comm (span n) (bits ..)] at a
    rw [bits]
    have:=span_two h.1;omega

theorem bound (n r:Nat):time n r≤2^(13*r)*groupDepth (last n r+1):=by
  induction r generalizing n with
  | zero=>rw [time,last,Nat.mul_zero,Nat.pow_zero,Nat.one_mul];exact le_refl _
  | succ r ih=>
    rw [time,last,Nat.mul_succ,Nat.pow_add,Nat.mul_right_comm]
    have a:=ih (stepN n)
    have b:=Nat.le_mul_of_pos_left (groupDepth (last (stepN n) r+1)) (two_pow_pos (13*r))
    unfold groupDepth at *
    unfold over
    omega

end

section
def merge (x y:PrimeList):PrimeList:=⟨x.l+y.l,glue x y,x.vol*y.vol⟩
def deck (n:Nat):Nat→PrimeList
  | 0=>PrimeList.empty
  | j+1=>merge (odd (stepN n)) (deck (stepN n) j)
def cargo (n r:Nat):Cargo:=
  ⟨2^(bits n r),(deck n r).vol,time n r,width n r,(deck n r).l,(deck n r).q⟩

variable {n r:Nat}
def layer (n:Nat):Nat→Nat
  | 0=>n
  | j+1=>layer (stepN n) j
variable {i:Nat}
theorem layer_succ (n i:Nat):layer n (i+1)=stepN (layer n i):=by
  induction i generalizing n with
  | zero=>rfl
  | succ i ih=>exact ih (stepN n)
theorem layer_last (n r:Nat):level (layer n r)=last n r:=by
  induction r generalizing n with
  | zero=>rfl
  | succ i ih=>exact ih (stepN n)
theorem start_level (h:Valid n r):1024≤level n:=by
  induction r generalizing n with
  | zero=>exact h
  | succ r ih=>
    rw [Valid] at h
    have a:=mul_le_mul (span_two h.1) (show 1018≤level (stepN n)-5 by have:=ih h.2;omega)
    have:=telescope h.1;omega

theorem separate (h:Valid n (r+1)):256*level (stepN n)<level n:=by
  rw [Valid] at h
  have a:=start_level h.2
  rw [slide] at a ⊢
  have b:=h.1.2
  rw [Nat.pow_two] at b
  have e:=mul_le_mul_left (Y (level n)+1) (by omega:16≤Y (level n)+1)
  omega

/-- Descending a layer preserves the remaining proof, its divisibility
    into the initial deck, and the common bound on the levels. -/
theorem descend (h:Valid n r) (u:i≤r) :
    Valid (layer n i) (r-i) ∧ (deck (layer n i) (r-i)).vol∣(deck n r).vol ∧
    level (layer n i)≤level n:=by
  induction i generalizing n r with
  | zero=>exact ⟨h,Nat.dvd_refl _,le_refl _⟩
  | succ i ih=>
    cases r with
    | zero=>omega
    | succ r=>
      have a:=separate h
      rw [Valid] at h
      obtain ⟨v,d,t⟩:=ih h.2 (by omega:i≤r)
      rw [layer,Nat.succ_sub_succ,deck]
      exact ⟨v,Nat.dvd_trans d (Nat.dvd_mul_left ..),by omega⟩

theorem agrees (h:Valid n r):(deck n r).vol=extent (deck n r).q (deck n r).l:=by
  induction r generalizing n with
  | zero=>rfl
  | succ r ih=>
    rw [Valid] at h
    rw [deck,merge];dsimp only
    rw [glued_both,ih h.2,(spec (n:=stepN n) h.1).oddSquare.agrees]

theorem radixRange (h:Valid n r) (i:Nat) (u:i<(deck n r).l):
    0<(deck n r).q i ∧ (deck n r).q i≤64*level n:=by
  induction r generalizing n i with
  | zero=>exact False.elim (Nat.not_lt_zero _ u)
  | succ r ih=>
    have a:=separate h
    rw [Valid] at h
    rw [deck,merge] at u ⊢
    dsimp only [glue] at u ⊢
    split
    · rename_i g
      have x:=(spec (n:=stepN n) h.1).oddBounds i g
      exact ⟨le_trans (Nat.succ_pos _) x.1,x.2⟩
    have b:=ih h.2 (i-(odd (stepN n)).l) (by omega)
    omega

theorem safe (h:Valid n r):Notch.Safe (deck n r).q (deck n r).l:=by
  induction r generalizing n with
  | zero=>exact ⟨⟨fun _ e=>False.elim (Nat.not_lt_zero _ e),fun _ e=>False.elim (Nat.not_lt_zero _ e)⟩,
      fun _ e=>False.elim (Nat.not_lt_zero _ e),fun _ e=>False.elim (Nat.not_lt_zero _ e)⟩
  | succ r ih=>
    have a:=separate h
    rw [Valid] at h
    have g:=spec (n:=stepN n) h.1
    refine glued_safe (x:=odd (stepN n)) (y:=deck (stepN n) r) g.core (ih h.2) ?_
    intro i p j q
    have v:=radixRange h.2 j q
    have u:level n≤(odd (stepN n)).q i:=(g.oddBounds i p).1
    exact Supply.cop (g.core.prime i p) fun d=>by have:=Nat.le_of_dvd v.1 d;omega

open Notch
theorem raise_level (h:Valid n r):1024*2^r≤level n:=by
  induction r generalizing n with
  | zero=>exact start_level h
  | succ r ih=>
    have s:=separate h
    rw [Valid] at h
    rw [Nat.pow_succ,←Nat.mul_assoc]
    have a:=ih h.2;omega

theorem oneLoss (h:Valid n (r+1)):
    (2^(r+1)+2)*(odd (stepN n)).vol ≤
      (2^(r+1)+2)*count (odd (stepN n)).q (odd (stepN n)).l+(odd (stepN n)).vol:=by
  rw [Valid] at h
  have a:=raise_level h.2
  have b:=telescope h.1
  have c:=two_pow_pos r
  have d:2^(r+1)+2≤level (stepN n)-5:=by rw [Nat.pow_succ];omega
  have w:=le_trans (mul_le_mul_left (span n) d) (Nat.le_of_add_right_le b)
  have v:=le_trans (mul_le_mul_right _ (Nat.le_succ (odd (stepN n)).l)) w
  let x:=odd (stepN n)
  have g:=spec (n:=stepN n) h.1
  have y:=g.core.density (fun i z=>(g.oddBounds i z).1)
  rw [←g.oddSquare.agrees] at y
  apply Nat.le_of_mul_le_mul_left _ (show 0<level n by have:=h.1.1;omega)
  rw [Nat.mul_add,Nat.mul_left_comm,Nat.mul_left_comm (level n)]
  apply le_trans (mul_le_mul_left _ y)
  rw [Nat.mul_add]
  apply Nat.add_le_add_left
  rw [←Nat.mul_assoc,Nat.mul_comm _ x.l]
  exact mul_le_mul_right _ v

theorem loss (h:Valid n r):(2^r+1)*(deck n r).vol≤2*2^r*count (deck n r).q (deck n r).l:=by
  induction r generalizing n with
  | zero=>exact le_refl _
  | succ r ih=>
    have a:=oneLoss h
    rw [Nat.add_mul,Nat.add_mul] at a
    let x:=odd (stepN n)
    have b:(2^(r+1)+1)*x.vol≤2*(2^r+1)*count x.q x.l:=by
      rw [Nat.pow_succ,Nat.mul_add,Nat.add_mul,Nat.add_mul,Nat.mul_one,Nat.one_mul,
        Nat.mul_comm (2^r) 2]
      rw [Nat.pow_succ,Nat.mul_comm (2^r) 2] at a
      unfold x;omega
    rw [Valid] at h
    rw [deck,merge];dsimp only
    rw [glued_count,←Nat.mul_assoc]
    apply le_trans (mul_le_mul_right _ b)
    apply le_trans _ (le_trans (mul_le_mul_left (2*count x.q x.l) (ih h.2)) ?_)
    · exact le_of_eq (by ac0)
    exact le_of_eq (by unfold x;rw [Nat.pow_succ];ac0)

theorem half (h:Valid n r):(deck n r).vol≤2*count (deck n r).q (deck n r).l:=by
  apply Nat.le_of_mul_le_mul_left _ (two_pow_pos r)
  rw [←Nat.mul_assoc,Nat.mul_comm _ 2]
  exact le_trans (mul_le_mul_right _ (Nat.le_succ _)) (loss h)

/-- Width is a product of (one plus each deck length), so it pays for
    the total number of odd axes as well as the radix mask. -/
theorem lengths (n r:Nat):(deck n r).l+1≤width n r ∧ width n r≤bits n r:=by
  induction r generalizing n with
  | zero=>exact ⟨le_refl _,Nat.le_succ _⟩
  | succ r ih=>
    rw [width,bits,Nat.mul_comm (bits ..)]
    have a:=ih (stepN n)
    refine ⟨?_,le_trans (mul_le_mul_left _ a.2) (Nat.le_add_left ..)⟩
    change (odd (stepN n)).l+(deck (stepN n) r).l+1≤((odd (stepN n)).l+1)*width (stepN n) r
    rw [Nat.succ_mul]
    have:=Nat.le_mul_of_pos_right (odd (stepN n)).l (show 0<width (stepN n) r by omega)
    omega

theorem count_bits (h:Valid n r) (z:1024≤(axisBudget n).log2):
    4*(cargo n r).g≤(axisBudget n).log2:=by
  have a:=lengths n r
  have v:=fit_bits h
  rw [level,step_budget] at v
  unfold Y logK at v
  change 4*(deck n r).l≤_;omega

theorem peak (h:Valid n r) (z:256*level n≤axisBudget n):
    (deck n r).vol≤(axisBudget n)^2:=by
  induction r generalizing n with
  | zero=>exact Nat.pow_pos (Nat.succ_pos _)
  | succ r ih=>
    have a:=separate h
    rw [Valid] at h
    have v:=(window (n:=stepN n) h.1).1
    have w:=ih h.2 (le_of_lt a)
    change (odd (stepN n)).vol*(deck (stepN n) r).vol≤_
    apply le_trans (mul_le_mul_left _ w)
    rw [Nat.pow_two,←Nat.mul_assoc,Nat.pow_two]
    apply le_trans (mul_le_mul_right _ v)
    rw [show 2*stepN n=128*axisBudget n by unfold stepN;omega, Nat.mul_right_comm]
    rw [Nat.mul_comm (128*axisBudget (stepN n))]
    exact mul_le_mul_left _ (by unfold level at z;omega)

theorem volume (h:Valid n r) (z:1024≤(axisBudget n).log2):
    (cargo n r).t≤(axisBudget n)^2:=by
  apply peak h
  rw [level,step_budget];unfold Y logK
  let g:=(axisBudget n).log2
  have H:4*(g+1)^2≤2^g:=power_volume (by unfold g;omega)
  have v:=mul_le_mul_left (g+1) (show 128≤g+1 by unfold g;omega)
  rw [Nat.pow_two] at H
  exact le_trans (by unfold g at *;omega:_≤2^g) (Nat.log2_self_le (Nat.ne_of_gt (Nat.succ_pos _)))

theorem odBits (p:0<n):od n*(axisBudget n).log2<axisBudget n:=by
  apply (Nat.pow_lt_pow_iff_right (by decide:1<2)).mp
  rw [Nat.mul_comm,Nat.pow_mul]
  have base:2^(axisBudget n).log2≤axisBudget n:=Nat.log2_self_le (Nat.ne_of_gt (Nat.succ_pos _))
  exact lt_of_le_of_lt ((pow_le_pow_left base _).via (largeAxes_logSpec _ p).seats) (axisBudget_above n)

theorem room {R:Nat} (h:Valid n R) (z0:1024≤(axisBudget n).log2) (p:0<n) {l:Nat} {r:Axes} (hl:l≤tail n)
    (j:∀i<l,r i≤4*axisBudget n):
    ((cargo n R).t*extent (lanes (2^(bits n R)) r) l)^3≤orders n^2:=by
  let L:=axisBudget n
  let g:=L.log2
  let u:=g+3
  let e:=bits n R
  have b:4*L≤2^u:=by
    have w:=logAbove L
    unfold u g;rw [show L.log2+3=L.log2+1+2 by omega,Nat.pow_add];omega
  have cap:extent (lanes (2^(bits n R)) r) l≤2^(l*(u+e)):=by
    rw [Nat.mul_comm,Nat.pow_mul,Nat.pow_add,Nat.mul_comm (2^u)]
    exact cap _ _ _ fun i z=>mul_le_mul_left _ (le_trans (j i z) b)
  have head:(cargo n R).t≤2^(2*(g+9)):=by
    apply le_trans (volume h z0)
    rw [Nat.mul_comm 2 (g+9),Nat.pow_mul]
    apply pow_le_pow_left
    have w:=logAbove L
    rw [show g+9=L.log2+1+8 by unfold g;omega,Nat.pow_add];exact le_trans (le_of_lt w) (Nat.le_mul_of_pos_right _ (two_pow_pos _))
  have lo:2^(L-1)≤2*n:=Nat.log2_self_le (Nat.ne_of_gt (mul_pos (by decide) p))
  have z:=pow_le_pow_left (le_trans lo (min_orders p)) 2
  rw [←Nat.pow_mul,Nat.mul_comm _ 2] at z
  have w:=pow_le_pow_left (mul_le_mul head cap) 3
  rw [←Nat.pow_add,←Nat.pow_mul,Nat.mul_comm _ 3] at w
  apply le_trans w
  apply le_trans _ z
  apply pow_le_pow_right (by decide)
  have base:2^g≤L:=Nat.log2_self_le (Nat.ne_of_gt (Nat.succ_pos _))
  have v:1024≤g:=z0
  have H:64*(g+1)^1≤2^g:=power_volume (by omega)
  rw [Nat.pow_one] at H
  have q:od n*g<L:=odBits p
  have b0:2*l≤od n+1:=by unfold tail lead at hl;omega
  have t:=mul_le_mul b0 (show 4*(u+e)≤5*g by
    have b1:=fit_bits h;rw [level,step_budget] at b1;unfold Y logK at b1; unfold e u g L;omega)
  have r0:8*(l*(u+e))≤5*(od n*g)+5*g:=by
    rw [show 8=2*4 from rfl,show 2*4*(l*(u+e))=2*l*(4*(u+e)) by ac0]
    exact t.via (by rw [Nat.succ_mul,Nat.mul_left_comm];exact le_refl _)
  omega

theorem fits (h:Valid n r) (z:1024≤(axisBudget n).log2) (p:0<n):(cargo n r).Fits n:=
  ⟨two_pow_pos _,agrees h,safe h,half h,le_trans (volume h z) (le_trans
    (pow_le_pow_left (Nat.le_add_right _ 2) 2)
    (pow_le_pow_right (by omega:0<axisBudget n+2) (by decide:2≤4))),room h z p⟩
end

section
variable {n r K:Nat}
def GoodCut (K:Nat):Prop:=∀p,K≤p→Ready p ∧ 1024≤Y p
def First (K n r:Nat):Prop:=last n r<K ∧ ∀j<r,K≤last n j
def scanK (K n:Nat):Nat→Nat
  | 0=>0
  | j+1=>let t:=scanK K n j
         if level (layer n t)<K then t else t+1
def fuel (K n:Nat):=scanK K n (axisBudget n)
theorem cutoff:∃K,GoodCut K:=by
  obtain ⟨K,z⟩:=ready.and ((log_growth 1024).mono
    (fun n e=>le_trans e (Nat.le_succ _):∀n,1024≤n.log2→1024≤Y n))
  exact ⟨K,fun _ e=>z e⟩

theorem prefix_valid (k:GoodCut K) (z:1024≤level n) (f:∀j<r,K≤last n j):
    Valid n r:=by
  induction r generalizing n with
  | zero=>exact z
  | succ r ih=>
    have a:=k (level n) (f 0 (Nat.succ_pos _))
    rw [Valid]
    exact ⟨a.1,ih (by rw [slide];omega) (fun j t=>f (j+1) (Nat.succ_lt_succ t))⟩

theorem scan_spec (K n j:Nat):
    scanK K n j≤j ∧ (∀i<scanK K n j,K≤last n i) ∧ (scanK K n j=j ∨ last n (scanK K n j)<K):=by
  induction j with
  | zero=>exact ⟨le_refl _,fun _ h=>False.elim (Nat.not_lt_zero _ h),Or.inl rfl⟩
  | succ j ih=>
    rw [scanK]
    rw [layer_last]
    split
    · exact ⟨by omega,ih.2.1,Or.inr (by assumption)⟩
    refine ⟨by omega,?_,Or.inl (by omega)⟩
    intro i u
    by_cases a:i=scanK K n j
    · rw [a];omega
    exact ih.2.1 i (by omega)
theorem firstFuel (k:GoodCut K) (z:1024≤level n):First K n (fuel K n):=by
  have t:=scan_spec K n (axisBudget n)
  refine ⟨?_,t.2.1⟩
  rcases t.2.2 with e|e
  · have a:=t.2.1
    rw [e] at a
    have d:=raise_level (prefix_valid k z a)
    have b:=Nat.lt_two_pow_self (n:=axisBudget n)
    rw [level,step_budget] at d
    unfold Y logK at d
    have v:=Nat.log2_le_self (axisBudget n);omega
  exact e
theorem valid (k:GoodCut K) (z:1024≤level n):Valid n (fuel K n):=
  prefix_valid k z (firstFuel k z).2
theorem positive (k:GoodCut K) (z:1024≤level n) (p:K≤level n):0<fuel K n:=by
  have a:=(firstFuel k z).1
  apply Nat.pos_of_ne_zero;intro u
  rw [u,last] at a;omega
end
end Pro9.B10.Q64.Grid63.Chain
end

section
/- Build root tables and run the plate loop at all selected levels. -/

open Nat (le_of_eq le_of_lt le_refl le_trans lt_of_le_of_lt lt_of_lt_of_le mul_le_mul
  mul_le_mul_left mul_le_mul_right mul_pos mul_two ne_of_gt pow_le_pow_left pow_le_pow_right
  two_pow_pos)
open OAI.PowerSaving AxisTensor Modulus RAM Bench Parcel
open DigitArith ReelKit Ty Spectral SumRing Festival Venue PlainAxis Dual
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

/- Root projections on the common alphabet for synchronized occupied grids. -/
namespace OAI.PowerSaving.RAM.Bench
noncomputable section
section
universe u
open Modulus Notch
open Lean.Grind Semiring CommSemiring Field
variable [F:Venue] {m:Bool}{ι:Type u}{b:Bench m ι}{l t n d a B s g:ι→Nat}{r o:ι→Axes}
variable [Quarter] [PhaseLaw] [Dual] [Reflect] [Venue.Char0]

namespace Grid
variable {K:ι→Nat} {κ:Type u} {c:Bench m κ} {f:κ→ι}

def root (t m d:Nat) (v:F.K):= v^(t/m)*knot (2^(d+1))

omit [Dual] [Reflect] [Venue.Char0] in
theorem rootPrim {t m d:Nat} {v:F.K} (pos:0<t) (odd:m%2=1) (sub:m∣t)
    (p:PrimRoot v t):PrimRoot (root t m d v) (m*2^d+m*2^d):=by
  have mp:0<m:=by omega
  have y:=p.pow_of_dvd (ne_of_gt (Nat.div_pos (Nat.le_of_dvd pos sub) mp)) (Nat.div_dvd_of_dvd sub)
  rw [Nat.div_div_self sub (ne_of_gt pos)] at y
  have b:Nat.R118Apart 2 m:=by unfold Nat.R118Apart;rw [Nat.gcd_rec,odd];rfl
  rw [←mul_two,Nat.mul_assoc,←Nat.pow_succ]
  exact coprime_mix y (knot_primitive _ (two_pow_pos _)) (b.pow_left _).symm

omit [Venue.Char0] in
theorem tone (j:b.Grid t g K o) (n0:b.PolyWord n) (d0:b.PolyWord d) (fit:∀i,d i+1≤K i):
    b.Tone t (fun i=>root (t i) (n i) (d i)):=by
  have y:=j.fetch (d0.add (.wc 1)) fit
  have G:=j.alphabet
  have z:=Tone.base G.degree G.pos y
    (fun _=>norm (two_pow_pos _) (knot_primitive _ (two_pow_pos _)).pow_eq_one)
    (fun _=>(knot_primitive _ (two_pow_pos _)).ne_zero (ne_of_gt (two_pow_pos _)))
  have x:=(Tone.letter G.degree G.pos).pow (G.degree.div n0)
  exact x.mul z
end Grid

end
end
end OAI.PowerSaving.RAM.Bench

/- A uniform loop for noncanonical proof witnesses. The RAM carries the
   encoded state only, while dependent types track its meaning. -/
namespace OAI.PowerSaving.RAM.Bench
section
universe u
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {n:ι→Nat}

theorem witnessLoop {u:Ty} (h:b.PolyWord n)
    (σ:ι→Nat→Type) (enc:∀i j,σ i j→Cell u)
    (start:∃x:∀i,σ i 0,b.Computes u fun i=>enc i 0 (x i))
    (next:∀{κ:Type u} {c:Bench m κ} {f:κ→ι} {j:κ→Nat},c.FreeReads b f→c.FreeWord j→
      (∀k,j k<n (f k))→∀(x:∀k,σ (f k) (j k)),c.Now u (fun k=>enc (f k) (j k) (x k))→
      ∃y:∀k,σ (f k) (j k+1),c.Computes u (fun k=>enc (f k) (j k+1) (y k))):
    ∃z:∀i,σ i (n i),b.Computes u (fun i=>enc i (n i) (z i)):=by
  let α:=Σ d:During n,σ d.i d.j
  let p:α→ι:=fun a=>a.1.i
  let j:α→Nat:=fun a=>a.1.j
  let C:Bench m α:=(b.along p).extend (Ty.p w u) fun a=>(j a,enc (p a) (j a) a.2)
  have g:C.FreeReads b p:=⟨Can.first,Small.self _⟩
  have k:C.FreeWord j:=⟨Can.second.fst.toPoly _,h.small.during.reindex Sigma.fst⟩
  obtain ⟨x,X⟩:=start
  obtain ⟨y,Y⟩:=next g k (fun a=>a.1.hj) (fun a=>a.2) Can.second.snd
  let z (i:ι):∀d,d≤n i→σ i d:=fun d=>Nat.rec (motive:=fun r=>r≤n i→σ i r)
    (fun _=>x i) (fun r a ht=>y ⟨⟨i,r,ht⟩,a (Nat.le_of_lt ht)⟩) d
  let state i d:=if q:d≤n i then enc i d (z i d q) else u.pad
  have T i d (q:d≤n i):state i d=enc i d (z i d q):=dite_eq_left q
  have steps:(b.climbs n u state).Computes u (fun d=>state d.i (d.j+1)):=by
    let v:During n→α:=fun d=>⟨d,z d.i d.j (le_of_lt d.hj)⟩
    have e:(b.climbs n u state).FreeReads C v:=by
      refine ⟨Can.id.congr ?_,Small.self _⟩
      intro i
      exact congrArg (fun r=>(b.env i.i,i.j,r)) (T i.i i.j (le_of_lt i.hj))
    exact (Y.transfer e).congr fun i=>(T _ _ i.hj).symm
  exact ⟨fun i=>z i (n i) (le_refl _),(loop h state
    (X.congr fun i=>(T i 0 (Nat.zero_le _)).symm) steps).congr fun i=>T i _ (le_refl _)⟩
end
end OAI.PowerSaving.RAM.Bench

/- Two additional scales for the original all-length CRT front end.
   The terminal primitive remains Native2's Script.plate. -/
namespace Pro9.B10.Q64.Grid63
section
universe u
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {n s d t K g:ι→Nat} {o:ι→Axes}
theorem budgetM (v:b.PolyWord n):b.PolyWord fun i=>axisBudget (n i):=by
  have w:=(WordIn.wc 2).mul v
  exact (w.logarithm w.small).add (.wc 1)
theorem overM (v:b.PolyWord n):b.PolyWord fun i=>over (n i):=
  (WordIn.wc 256).mul (((WordIn.wc 18).mul (v.add (.wc 2))).add (.wc 49))
theorem beatM (v:b.PolyWord n):b.PolyWord fun i=>groupDepth (n i):=
  (WordIn.wc 2).mul (((WordIn.wc 18).mul v).add (.wc 31))
theorem nextM (v:b.PolyWord n):b.PolyWord (fun i=>stepN (n i)):=(WordIn.wc 64).mul (budgetM v)
theorem widthM (v:b.PolyWord n):b.PolyWord (fun i=>(axes (n i)).l):=
  (lengthRead (budgetM v)).add (.wc 1)
omit F in
theorem slotFit {x s:Nat} (h:Ready (axisBudget (stepN x))) (p:axisBudget x≤s)
    (q:s≤128*axisBudget x):
    s≤(axes (stepN x)).vol ∧ (axes (stepN x)).vol≤256*s:=by
  have a:=(spec h).lower
  have b:=(spec h).upper
  unfold stepN at *
  omega

end
end Pro9.B10.Q64.Grid63

namespace Pro9.B10.Q64.Grid63.Chain
noncomputable section
section
universe u
variable [F:Venue] [Quarter] [PhaseLaw] {m:Bool} {ι:Type u} {b:Bench m ι} {n t r:ι→Nat}

/- Each level keeps its numerical parameters on the same tape as a
   single woven festival. Its parent may reuse them at every radix. -/
abbrev partsTy:=Ty.p primeListTy (Ty.p Ty.w Ty.w)
def parts (n:Nat):Cell partsTy:=(primeListT (axes n),(odd n).vol,exponent n)

abbrev headerTy:=Ty.p partsTy (Ty.p (Ty.p Ty.w Ty.w) (Ty.p Ty.w Ty.w))
def head (n r:Nat):Cell headerTy:=
  (parts n,(bits n r,time n r),2^bits n r,(2^bits n r)^(axes n).l)

def range (n r:Nat):=extent (lanes (2^bits n r) (axes n).q) (axes n).l
def lamp (t n:Nat):=Grid.root t (odd n).vol (exponent n)
def lamps (t n:Nat) (v:F.K):Line:=
  let Y:=axes n
  fun j=>axisRoot (lamp t n v^2) (extent Y.q Y.l) (Y.q j)

structure Row (t n r:Nat) where
  f:Festival
  sound:Festival.sound (range n r) ((axes n).l*width n r) f
  beats:f.beats=time n r
  act:∀v,PrimRoot v t→∀x y:Line,(∀i<range n r,x i=y i)→∀i<range n r,
    f.go t v x i=grid (2^bits n r) (axes n).q (axes n).l (lamps t n v) y i

abbrev stateTy:=Ty.p headerTy rollTy
def packed {t n r:Nat} (x:Row t n r):Cell stateTy:=(head n r,roll t (range n r) x.f)

def Stored (b:Bench m ι) (t n r:ι→Nat):Prop:=
  ∃x:∀i,Row (t i) (n i) (r i),b.Computes stateTy fun i=>packed (x i)

omit [Quarter] [PhaseLaw] in
theorem partsM (v:b.PolyWord n) (good:∀i,Ready (axisBudget (n i))):
    b.Computes partsTy fun i=>parts (n i):=by
  have O:=evalOdd v good
  let c:=b.extend primeListTy fun i=>primeListT (odd (n i))
  have P:c.Now primeListTy (fun i=>primeListT (odd (n i))):=Can.second
  have N:c.PolyWord n:=v.transfer (.extend ..)
  have V:c.PolyWord (fun i=>(odd (n i)).vol):=⟨P.fst.snd.toPoly _,O.volume⟩
  have z:=(((WordIn.wc 2).mul N).sub (.wc 1)).div V
  have d:c.PolyWord (fun i=>exponent (n i)):=(z.logarithm z.small).add (.wc 1)
  have u:=d.pow2 (((WordIn.wc 128).mul (budgetM N)).small.mono fun i=>(spec (good i)).tailBounds.2)
  have A:=pushQ_moves (P.toPoly _) ⟨P.fst.fst.toPoly _,O.countB⟩ O.countB V u
  exact (Can.id.pair O.tape).pipe (A.pair (V.dry.pair d.dry))

omit F [Quarter] [PhaseLaw] in
theorem capacity {n r:Nat} (h:Ready (axisBudget n)) (v:Valid n r):
    (2^bits n r)^(axes n).l≤4*n:=by
  rw [←Nat.pow_mul]
  apply le_trans _ (axisBudget_pow _ (spec h).pos)
  apply pow_le_pow_right (by decide)
  have a:=fit_bits v
  rw [level,step_budget] at a
  rw [Nat.mul_comm]
  apply le_trans (mul_le_mul_left _ (show bits n r≤Y (axisBudget n)+2 by omega))
  change (size (axisBudget n)+1)*_≤_
  rw [Nat.succ_mul]
  have:=sizes h;omega

omit [Quarter] [PhaseLaw] in
theorem headM (v:b.PolyWord n) (good:∀i,Ready (axisBudget (n i))) (ok:∀i,Valid (n i) (r i))
    (d:b.PolyWord fun i=>bits (n i) (r i)) (w:b.PolyWord fun i=>time (n i) (r i)):
    b.Computes headerTy fun i=>head (n i) (r i):=by
  have S:=((WordIn.wc 4).mul v).small.mono fun i=>capacity (good i) (ok i)
  have B:=d.pow2 (S.mono fun _=>Nat.le_self_pow (Nat.ne_of_gt (Nat.succ_pos _)) _)
  have C:=((d.mul (widthM v)).pow2 (S.mono fun i=>le_of_eq (Nat.pow_mul ..))).congr
    fun i=>Nat.pow_mul ..
  exact (partsM v good).pair ((d.dry.pair w.dry).pair (B.dry.pair C.dry))

end
end

section
structure Slot (t K n:Nat):Prop where
  ready:Ready (axisBudget n)
  div:(odd n).vol∣t
  power:exponent n+1≤K
end

section
universe u
variable {n r i:Nat}

theorem top_level (n:Nat):level n+1≤batchOrder n:=by
  rw [level,step_budget,batchOrder,largeAxisLogBound]
  have s:=lmono (le_trans (show axisBudget n≤axisBudget n+2 from Nat.le_add_right ..)
    (Nat.le_self_pow (by decide:(2:Nat)≠0) _))
  unfold Y logK;omega

theorem slot (h:Valid n r) (j:i<r):
    Slot (deck n r).vol (batchOrder n) (stepN (layer n i)):=by
  obtain ⟨v,d,_⟩:=descend h (le_of_lt j)
  rw [show r-i=r-i-1+1 by omega] at v d
  rw [Valid] at v
  rw [deck] at d
  have a:=v.1
  refine ⟨a,Nat.dvd_trans (Nat.dvd_mul_right ..) d,?_⟩
  have b:=le_trans (spec (n:=stepN (layer n i)) a).tailBounds.2
      (show 128*level (layer n i)≤2*stepN (stepN (layer n i)) by unfold level stepN;omega)
  have e:=lmono b
  rw [Nat.log2_two_pow] at e
  have w:exponent (stepN (layer n i))+1≤level (layer n (i+1)):=by
    rw [layer_succ]
    exact Nat.succ_le_succ e
  exact le_trans w (le_trans (descend h j).2.2 (le_trans (Nat.le_succ _) (top_level _)))

end
end Pro9.B10.Q64.Grid63.Chain

namespace Pro9.B10.Q64.Grid63.Chain
noncomputable section
section
universe u
variable [F:Venue] [Quarter] [PhaseLaw] {m:Bool} {ι:Type u} {b:Bench m ι}
  {n t r K s g:ι→Nat} {o:ι→Axes}

omit [Quarter] [PhaseLaw] in
theorem metadataBounds (v:b.PolyWord fun i=>axisBudget (n i)) (ok:∀i,Valid (n i) (r i)):
    Small b.size (fun i=>2^bits (n i) (r i)) ∧ Small b.size (fun i=>time (n i) (r i)):=by
  have s:b.PolyWord (fun i=>stepN (n i)):=(WordIn.wc 64).mul v
  have a:b.PolyWord (fun i=>level (n i)):=budgetM s
  refine ⟨((Small.const _ 4).mul s.small).mono fun i=>?_,
    ((a.small.pow 13).mul (beatM (a.add (.wc 1))).small).mono fun i=>?_⟩
  · have u:=fit_bits (ok i)
    have p:0<stepN (n i):=Nat.mul_pos (by decide) (Nat.succ_pos _)
    exact le_trans (pow_le_pow_right (by decide:0<2) (show bits (n i) (r i)≤level (n i) by omega))
      (axisBudget_pow _ p)
  · have w:=raise_level (ok i)
    have y:=(descend (ok i) (le_refl _)).2.2
    rw [layer_last] at y
    apply le_trans (bound _ _)
    rw [Nat.mul_comm 13,Nat.pow_mul]
    exact mul_le_mul (pow_le_pow_left (by omega) _) (by unfold groupDepth;omega)

variable [Dual] [Reflect]
theorem access (j:b.Grid t g K o) (v:b.PolyWord n)
    (q:∀i,Slot (t i) (K i) (n i)) (ok:∀i,Valid (n i) (r i))
    (x:b.Now headerTy fun i=>head (n i) (r i)):
    b.PolyWord (fun i=>bits (n i) (r i)) ∧ b.PolyWord (fun i=>time (n i) (r i)) ∧
    b.FreeWord (fun i=>2^bits (n i) (r i)) ∧
    b.FreeWord (fun i=>(2^bits (n i) (r i))^(axes (n i)).l) ∧
    b.AxisCtx (fun i=>(axes (n i)).l) (fun i=>(axes (n i)).q) ∧
    b.PolyWord (fun i=>extent (axes (n i)).q (axes (n i)).l) ∧
    b.Tone t (fun i=>lamp (t i) (n i)) ∧
    (∀i u,PrimRoot u (t i)→PrimRoot (lamp (t i) (n i) u) ((axes (n i)).vol+(axes (n i)).vol)):=by
  let g i:=(q i).ready
  have h:=metadataBounds (budgetM v) ok
  have c:=(widthM v).small
  have u:=((WordIn.wc 4).mul v).small
  have P:b.PrimeListIn b.size fun i=>axes (n i):=
    ⟨x.fst.fst.toPoly _,c,u.mono fun i=>le_of_lt (spec (g i)).upper,c⟩
  have O:b.PolyWord fun i=>(odd (n i)).vol:=
    ⟨x.fst.snd.fst.toPoly _,u.mono fun i=>le_trans
      (Nat.le_mul_of_pos_right _ (two_pow_pos _)) (le_of_lt (spec (g i)).upper)⟩
  have D:b.PolyWord fun i=>exponent (n i):=
    ⟨x.fst.snd.snd.toPoly _,j.cap.mono fun i=>le_trans (Nat.le_of_succ_le (q i).power)
      (le_of_lt Nat.lt_two_pow_self)⟩
  obtain ⟨A,V⟩:=axesRead P x.fst.fst fun i=>(spec (g i)).square
  exact ⟨⟨x.snd.fst.fst.toPoly _,h.1.mono fun _=>le_of_lt Nat.lt_two_pow_self⟩,
    ⟨x.snd.fst.snd.toPoly _,h.2⟩,⟨x.snd.snd.fst.toPoly _,h.1⟩,
    ⟨x.snd.snd.snd.toPoly _,u.mono fun i=>capacity (g i) (ok i)⟩,
    A,(V.grain _).congr fun i=>(spec (g i)).square.agrees,
    j.tone O D (fun i=>(q i).power),
    fun i _ p=>Grid.rootPrim (j.alphabet.pos i) (spec (g i)).parity (q i).div p⟩

variable [Venue.Char0]

/- One child program serves every admissible parent radix. Its tensor
   product has already been woven, so a lookup needs only the CRT maps. -/
theorem advance (j:b.Grid t g K o) (v:b.PolyWord fun i=>axisBudget (n i))
    (q:∀i,Slot (t i) (K i) (stepN (n i))) (ok:∀i,Valid (stepN (n i)) (r i))
    (x:∀i,Row (t i) (stepN (n i)) (r i))
    (st:b.Now stateTy fun i=>packed (x i)):
    b.PolyWord (fun i=>bits (n i) (r i+1)) ∧ b.PolyWord (fun i=>time (n i) (r i+1)) ∧
    b.PolyWord (fun i=>2^bits (n i) (r i+1)) ∧
    ∀{κ:Type u} {c:Bench m κ} {f:κ→ι} {s:κ→Nat},c.FreeReads b f→c.FreeWord s→
      (∀i,axisBudget (n (f i))≤s i ∧ s i≤128*axisBudget (n (f i)))→
      c.Plates (fun i=>t (f i)) s (fun i=>2^bits (n (f i)) (r (f i)+1))
        (fun i=>time (n (f i)) (r (f i)+1)) (fun i=>width (n (f i)) (r (f i)+1)):=by
  let a i:=stepN (n i)
  let X i:=axes (a i)
  let l i:=(X i).l
  let W i:=bits (a i) (r i)
  have u:b.PolyWord a:=(WordIn.wc 64).mul v
  obtain ⟨d,D,B,C,A,TapeVol,Z,g⟩:=access j u q ok st.fst
  have E i:(2^W i)^l i*256=2^bits (n i) (r i+1):=by
    rw [bits,Nat.pow_add,Nat.pow_mul,Nat.mul_comm];rfl
  refine ⟨(WordIn.wc 8).add (d.mul (A.high.grain _)),overM D,
    ((C.grain _).mul (.wc 256)).congr E,?_⟩
  intro κ c f s T w band
  have R:c.PolyReads b f:=⟨T.1.toPoly _,T.2⟩
  have F:=j.move T
  have fit i:=slotFit (q (f i)).ready (band i).1 (band i).2
  have H i:=spec (q (f i)).ready
  have p i:0<l (f i):=Nat.succ_pos _
  have lo i:0<width (a (f i)) (r (f i)):=le_trans (Nat.succ_pos _) (lengths ..).1
  have hi i:=(lengths (a (f i)) (r (f i))).2
  /- Restart Hall.plates over the common alphabet at this new radix. -/
  let N i:=(2^W (f i))^l (f i)
  let M i:=extent (X (f i)).q (l (f i))
  let y i:=lamp (t (f i)) (a (f i))
  let Q i:=N i/2
  have e i:M i≤256*s i:=by unfold M;rw [←(H i).square.agrees];exact (fit i).2
  have sp i:0<s i:=le_trans (Nat.succ_pos _) (band i).1
  have root i v (h:PrimRoot v (t (f i))):PrimRoot (y i v) (M i+M i):=by
    unfold M;rw [←(H i).square.agrees];exact g (f i) v h
  have L:c.PolyWord M:=draw R TapeVol
  have K:=C.transfer T
  have V:=(WordIn.wc 256).mul w
  have J:c.Staged (fun i=>t (f i)) (fun i=>range (a (f i)) (r (f i)))
      (fun i=>time (a (f i)) (r (f i))) (fun i=>width (n (f i)) (r (f i)+1))
      (fun i v=>grid (2^W (f i)) (X (f i)).q (l (f i)) (lamps (t (f i)) (a (f i)) v)):=by
    let P i:=(x (f i)).f
    have U:c.PolyWord (fun i=>(P i).beats):=(draw R D).congr fun i=>(x _).beats.symm
    refine ⟨P,⟨U,((K.grain _).mul L).congr (fun _=>(lanes_extent ..).symm),?_⟩,
      fun i=>(x _).sound,fun i=>(x _).beats,fun i=>(x _).act⟩
    exact (scanNow (t:=Ty.a columnTy) (n:=fun i=>(P i).beats)
      (x:=fun i k=>Tape.tab (range (a (f i)) (r (f i))) (header (t (f i)) ((P i).atBeat k)))
      (Moves.transfer st.snd T)).toPoly _
  have gap i:=pow_le_pow_right (by decide:0<2) (hi i)
  have G (neg:Bool):=Staged.gather neg (z:=fun i v=>y i v^2)
    (B.transfer T) (fun _=>two_pow_pos _) gap (A.transfer T) (fun i=>(H i).square.isles)
    F.level F.alphabet.pos K V e (fun i v h=>even_prim (root i v h)) J
  have Eq i:N i*(256*s i)=Q i*(2*(256*s i)):=by
    unfold Q
    have even:2∣N i:=by
      unfold N;rw [←Nat.pow_mul]
      have h:0<W (f i)*l (f i):=mul_pos (le_trans (lo i) (hi i)) (p i)
      rw [←Nat.sub_add_cancel h,Nat.pow_succ'];exact Nat.dvd_mul_right ..
    rw [←Nat.mul_assoc (N i/2),Nat.mul_comm _ 2,Nat.mul_div_cancel' even]
  have deck:c.Hall (fun i=>t (f i)) Q (fun i=>256*s i) M
      (fun i=>time (a (f i)) (r (f i))+2) (fun i=>width (n (f i)) (r (f i)+1))
      (fun i v=>y i v^2):=by
    refine ⟨(K.div (.wc 2)).grain _,V.grain _,L,fun i=>(A.good _).extent_pos,e,
      fun i=>mul_pos (p i) (lo i),?_,Staged.twins _ ((G false).reframe Eq) e,
      Staged.twins _ ((G true).reframe Eq) e⟩
    intro i
    rw [←Eq,width,Nat.mul_comm (span _),Nat.pow_mul]
    exact (pow_le_pow_left (gap i) _).via (Nat.le_mul_of_pos_right _ (mul_pos (by decide) (sp i)))
  intro z Y hz
  have P:=deck.plates 256 (by decide) F.alphabet F.quarter (w.grain _) sp
    (fun i=>by unfold M;rw [←(H i).square.agrees];exact (fit i).1)
    ⟨Z.up.move R,Z.down.move R,fun i=>Z.mirror (f i)⟩ Y root hz
  exact P.reframe fun i=>by rw [←Eq,←Nat.mul_assoc,E]

omit [Venue.Char0] in
theorem forge (j:b.Grid t g K o) (v:b.PolyWord n) (q:∀i,Slot (t i) (K i) (n i))
    (ok:∀i,Valid (n i) (r i))
    (d:b.PolyWord fun i=>bits (n i) (r i)) (w:b.PolyWord fun i=>time (n i) (r i))
    (leaf:∀{c:Bench m ι},c.FreeReads b id→
      let l i:=(axes (n i)).l
      let s (i:During l):=(axes (n i.i)).q i.j
      (c.scan l).FreeWord s→
      (c.scan l).Plates (fun i=>t i.i) s (fun i=>2^bits (n i.i) (r i.i))
        (fun i=>time (n i.i) (r i.i)) (fun i=>width (n i.i) (r i.i))):
    Stored b t n r:=by
  let S i:=head (n i) (r i)
  let c:=b.extend headerTy S
  let E:=FreeReads.extend b (t:=headerTy) S
  have H:=headM v (fun i=>(q i).ready) ok d w
  have F:=j.move E
  obtain ⟨_,D,B,C,A,TapeVol,Z,g⟩:=access F (v.transfer E) q ok Can.second
  let L i:=(axes (n i)).l
  have J:=PolyReads.scan c L
  have V:(c.scan L).Tone (fun i=>t i.i) (fun i=>lamp (t i.i) (n i.i)):=
    ⟨Z.up.move J,Z.down.move J,fun i=>Z.mirror i.i⟩
  have idx:=(draw J TapeVol).div (A.part.grain _)
  have R:=V.pow (idx.mul idx)
  have u:=leaf E A.part R (fun i v hv=>by
    have H:=spec (q i.i).ready
    have y:=g i.i v hv
    rw [H.square.agrees] at y
    rw [←powStride,Nat.mul_comm _ 2,powStride]
    exact axisRoot_primitive H.square.isles (even_prim y) i.j i.hj)
  have G:=Staged.placeAll (z:=fun i=>lamps (t i) (n i)) (a:=fun i=>width (n i) (r i))
    B (fun _=>two_pow_pos _) A F.level F.alphabet.pos C.small D
    (u.rewrite (fun _=>rfl) (fun i v _ x k _=>by
      simp only [lamps,axisRoot,←powStride,Nat.mul_comm _ 2]))
  obtain ⟨x,X,s,p,a⟩:=G
  exact ⟨fun i=>⟨x i,s i,p i,a i⟩,(Can.id.pair H).pipe (Can.second.pair X.rows)⟩

theorem base (j:b.Grid t g K o) (v:b.PolyWord n)
    (q:∀i,Slot (t i) (K i) (n i)) (endcap:∀i,level (n i)+1≤K i)
    (ok:∀i,Valid (n i) 0):
    Stored b t n (fun _=>0):=by
  refine forge j v q ok (.wc 2) (beatM ((budgetM (nextM v)).add (.wc 1))) ?_
  intro c E l s w
  have f:=(FreeReads.scan c l).next E
  have F0:(c.scan l).PolyReads b During.i:=⟨f.1.toPoly _,f.2⟩
  have D:=draw F0 ((budgetM (nextM v)).add (.wc 1))
  have Z:=j.move f
  intro z T p
  refine Z.base (w.grain _) (fun i=>le_trans (Nat.succ_pos _) (band (q i.i).ready _ i.hj).1)
    D ?_ (fun i=>endcap _) T p
  intro i
  have w:=lmono (show s i≤2*stepN (n i.i) by
    have:=(band (q i.i).ready i.j i.hj).2
    unfold s stepN;omega)
  rw [axisBudget,Nat.log2_two_mul (Nat.ne_of_gt (show 0<s i from le_trans (Nat.succ_pos _) (band (q i.i).ready _ i.hj).1))]
  exact Nat.succ_le_succ (Nat.succ_le_succ w)

end
end

section

/- In the backward pass k counts layers of work already finished.
   The remaining forward index therefore decreases with every step. -/
def stage (n r k:Nat):=stepN (layer n (r-k))
section
variable {n r k:Nat}
theorem stageSlot (h:Valid n (r+1)) (k:Nat):Slot (deck n (r+1)).vol (batchOrder n) (stage n r k):=
  slot h (by omega:r-k<r+1)
theorem stageEnd (h:Valid n (r+1)):level (stage n r 0)+1≤batchOrder n:=by
  rw [stage,Nat.sub_zero,←layer_succ]
  exact le_trans (Nat.succ_le_succ (descend h (le_refl _)).2.2) (top_level _)
theorem stageValid (h:Valid n (r+1)) (e:k≤r):Valid (stage n r k) k:=by
  have s:=(descend h (by omega:r-k+1≤r+1)).1
  rw [layer_succ,show r+1-(r-k+1)=k by omega] at s
  exact s
theorem stageNext (n:Nat) (e:k<r):stage n r k=stepN (stage n r (k+1)):=by
  unfold stage;rw [show r-k=r-(k+1)+1 by omega,layer_succ]
end

universe u
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {n r k:ι→Nat}

end
end Pro9.B10.Q64.Grid63.Chain

/- Construct and deliver the occupied grid on the compact Board. -/

namespace Pro9.B10.Q64.Grid63
section
universe u
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {n:ι→Nat}

theorem mergeRead {x y:ι→PrimeList}
    (U:b.Now primeListTy fun i=>primeListT (x i))
    (V:b.Now primeListTy fun i=>primeListT (y i))
    (X:Small b.size (fun i=>(x i).l))
    (Y:Small b.size (fun i=>(y i).l))
    (room:Small b.size (fun i=>(x i).vol*(y i).vol)):
    b.Computes primeListTy fun i=>primeListT (Chain.merge (x i) (y i)):=by
  have h:b.FreeWord (fun i=>(x i).l):=⟨U.fst.fst.toPoly _,X⟩
  have k:b.FreeWord (fun i=>(y i).l):=⟨V.fst.fst.toPoly _,Y⟩
  have w:=(h.add k).grain b.size
  refine (w.dry.pair (Can.wmul (U.fst.snd.toPoly _) (V.fst.snd.toPoly _) room)).pair
    (tab (t:=Ty.w) w (fun i=>glue (x i) (y i)) ?_)
  let E:=FreeReads.scan b (fun i=>(x i).l+(y i).l)
  have a:=h.transfer E
  have j:=scanIndex (h.add k)
  have u:=pick_all (t:=Ty.w) (n:=fun i=>(x i.i).l) (fun i=>(x i.i).q) (Moves.transfer U.snd E) j
  have w:=pick_all (t:=Ty.w) (n:=fun i=>(y i.i).l) (fun i=>(y i.i).q) (Moves.transfer V.snd E) (j.sub a)
  refine ((Can.branch (j.cmp a).toMoves w u).congr ?_).toPoly _
  intro i
  have v:i.j<(x i.i).l+(y i.i).l:=i.hj
  by_cases z:i.j<(x i.i).l
  · simp [glue,z]
  · simp [glue,z,show i.j-(x i.i).l<(y i.i).l by omega]

end
end Pro9.B10.Q64.Grid63

namespace Pro9.B10.Q64.Grid63.Chain
section
universe u
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι}
  {n r k:ι→Nat}

omit F in
theorem levelPlus (n j:Nat):axisBudget (layer n j)≤axisBudget n+9*j:=by
  induction j with
  | zero=>exact le_refl _
  | succ j ih=>
    rw [layer_succ,step_budget,Nat.mul_succ]
    have t:=Nat.log2_le_self (axisBudget (layer n j))
    unfold Y logK;omega

theorem layerRead (v:b.PolyWord fun i=>axisBudget (n i)) (p:b.PolyWord r):
    b.PolyWord fun i=>axisBudget (layer (n i) (r i)):=by
  let a i k:=axisBudget (layer (n i) k)
  have s:=v.small.add ((Small.const _ 9).mul p.small)
  refine ⟨loop (t:=Ty.w) p a v.dry ?_,s.mono fun i=>levelPlus _ _⟩
  let C:=b.climbs r Ty.w a
  have w:C.PolyWord (fun i=>a i.i i.j):=⟨Can.second.snd,(s.reindex During.i).mono fun i=>
    le_trans (levelPlus _ _) (Nat.add_le_add_left (mul_le_mul_left _ (le_of_lt i.hj)) _)⟩
  exact (budgetM ((WordIn.wc 64).mul w)).dry.congr fun i=>by
    unfold a;rw [layer_succ];rfl


/- Right fold whose endpoint and all intermediate subproblems can be
   reconstructed from only the original width and a RAM loop index. -/
theorem deckRead (v:b.PolyWord fun i=>axisBudget (n i)) (p:b.PolyWord r)
    (ok:∀i,Valid (n i) (r i)):b.Computes primeListTy (fun i=>primeListT (deck (n i) (r i))):=by
  let x n j:=primeListT (deck n j)
  let state i k:=x (layer (n i) (r i-k)) k
  have h i:state i (r i)=x (n i) (r i):=by unfold state;rw [Nat.sub_self];rfl
  refine (loop p (t:=primeListTy) state ?_ ?_).congr h
  · exact ((Can.wc 0).pair (Can.wc 1)).pair (tab (t:=Ty.w) (.wc 0) (fun _ _=>0) (Can.wc 0))
  let c:=b.climbs r primeListTy state
  let f:=PolyReads.climbs b r state
  let k (i:During r):=r i.i-(i.j+1)
  let a (i:During r):=layer (n i.i) (k i)
  have e (i:During r):r i.i-i.j=k i+1:=by have:=i.hj;unfold k;omega
  have U:c.PolyWord fun i=>axisBudget (a i):=
    layerRead (draw f v) ((draw f p).sub ((climbIndex p state).add (.wc 1)))
  have valid (i:During r):Valid (a i) (i.j+1):=by
    have b:=(descend (ok i.i) (Nat.sub_le (r i.i) (i.j+1))).1
    rw [Nat.sub_sub_self i.hj] at b
    exact b
  have q:c.Now primeListTy (fun i=>state i.i i.j):=Can.second.snd
  let d (i:During r):=i.j
  have B:c.Now primeListTy (fun i=>x (stepN (a i)) (d i)):=q.congr fun i=>by
    unfold state;rw [e,layer_succ]
  let x i:=odd (stepN (a i))
  let y i:=deck (stepN (a i)) (d i)
  have v0:c.PolyWord fun i=>stepN (a i):=(WordIn.wc 64).mul U
  have h i:Ready (level (a i)) ∧ Valid (stepN (a i)) (d i):=valid i
  have T:=evalOdd v0 (fun i=>(h i).1)
  have L:=budgetM v0
  have S:Small c.size fun i=>(y i).l:=L.small.mono fun i=>by
    have m:=lengths (stepN (a i)) (d i)
    have w:=fit_bits (h i).2
    have u:=separate (valid i)
    change (deck (stepN (a i)) (d i)).l≤level (a i)
    omega
  have V:Small c.size fun i=>(y i).vol:=(L.small.pow 2).mono fun i=>
    peak (h i).2 (le_of_lt (separate (valid i)))
  let state i:=primeListT (x i)
  let D:=c.extend primeListTy state
  let e:=FreeReads.extend c (t:=primeListTy) state
  have back:c.PolyReads D id:=⟨Can.id.pair T.tape,Small.self _⟩
  have A:D.Now primeListTy (fun i=>primeListT (x i)):=Can.second
  have Y:D.Now primeListTy (fun i=>primeListT (y i)):=Moves.transfer B e
  exact pull back (mergeRead A Y T.countB S (T.volume.mul V))

theorem fuelRead (K:Nat) (v:b.PolyWord fun i=>axisBudget (n i)):
    b.PolyWord fun i=>fuel K (n i):=by
  let p i:=axisBudget (n i)
  let a i j:=scanK K (n i) j
  refine ⟨loop (t:=Ty.w) v a (.wc 0) ?_,v.small.mono fun i=>(scan_spec ..).1⟩
  let C:=b.climbs p Ty.w a
  let f:=PolyReads.climbs (t:=Ty.w) b p a
  have w:C.PolyWord (fun i=>a i.i i.j):=⟨Can.second.snd,(v.small.reindex During.i).mono fun i=>
    le_trans (scan_spec ..).1 (le_of_lt i.hj)⟩
  have y:=budgetM ((WordIn.wc 64).mul (layerRead (draw f v) w))
  exact (iteN (Decides.lt y (.wc K)) w (w.add (.wc 1))).dry.congr fun i=>by
    unfold a;rw [scanK];rfl

theorem prepare (v:b.PolyWord fun i=>axisBudget (n i)) (len:b.PolyWord r)
    (good:∀i,Valid (n i) (r i+1)) (pos:∀i,0<n i)
    (lo:∀i,1024≤(axisBudget (n i)).log2):
    ∃ (τ:Ty) (state:ι→Cell τ), b.Computes τ state ∧
      (b.extend τ state).Alphabet (fun i=>(cargo (n i) (r i+1)).q) (fun i=>(cargo (n i) (r i+1)).g)
        (fun i=>(cargo (n i) (r i+1)).t) ∧
      (b.extend τ state).FreeWord (fun i=>(cargo (n i) (r i+1)).t) ∧
      (b.extend τ state).PolyWord (fun i=>Notch.count (cargo (n i) (r i+1)).q (cargo (n i) (r i+1)).g):=by
  let x i:=deck (n i) (r i+1)
  let state i:=primeListT (x i)
  let C:=b.extend primeListTy state
  have R:=deckRead v (len.add (.wc 1)) good
  have T:C.Now primeListTy fun i=>primeListT (x i):=Can.second
  have P i:=fits (good i) (lo i) (pos i)
  have d:= (v.small.pow 2).mono fun i=>volume (good i) (lo i)
  have H:C.FreeWord (fun i=>(x i).l):=
    ⟨T.fst.fst.toPoly _,v.small.mono fun i=>by
      have t:=count_bits (good i) (lo i)
      have a:=Nat.log2_le_self (axisBudget (n i))
      change 4*(x i).l≤_ at t;omega⟩
  have A:C.PrimeListIn C.size x:=⟨T.toPoly _,H.small,d,H.small⟩
  obtain ⟨G,V⟩:=axesRead A T (fun i=>⟨(P i).order,(P i).safe.split⟩)
  have W:=walk_paid (V.grain _) G (fun i=>(P i).safe)
  /- Keep the common mask and decoder through the whole backwards pass.
     No symbolic coefficient needs to reconstruct its own lookup table. -/
  have M:=(H.grain C.size).pow2 (G.span.mono fun i=>width_mask (P i).safe)
  let s:=Ty.p (Ty.p w w) walkTy
  let saved i:Cell s:=(((x i).vol,2^(x i).l),walk (x i).vol (x i).q (x i).l)
  let D:=b.extend s saved
  have Z:D.Now s saved:=Can.second
  have deg:D.FreeWord (fun i=>(x i).vol):=⟨Z.fst.fst.toPoly _,d⟩
  exact ⟨s,saved,(Can.id.pair R).pipe (((V.grain _).dry.pair M.dry).pair W),
    ⟨fun i=>(P i).safe,fun i=>(P i).order,deg.grain _,
      ⟨Z.fst.snd.toPoly _,M.small⟩,Z.snd.snd.snd.toPoly _⟩,
    deg,⟨Z.snd.snd.fst.toPoly _,G.span.mono fun i=>(P i).safe.count_le⟩⟩
end

noncomputable section
section
universe u
variable [F:Venue] [Quarter] [PhaseLaw] {m:Bool} {ι:Type u} {b:Bench m ι}
  {n t r K s g:ι→Nat} {o:ι→Axes}
variable [Dual] [Reflect] [Venue.Char0]

/- Compile rows from the smallest nonempty deck back to the first one.
   The input length sets the number of RAM iterations. -/
theorem rows
    (grid:b.Grid (fun i=>(deck (n i) (r i+1)).vol) (fun i=>(deck (n i) (r i+1)).l)
      (fun i=>batchOrder (n i)) (fun i=>(deck (n i) (r i+1)).q))
    (v:b.PolyWord fun i=>axisBudget (n i)) (len:b.PolyWord r)
    (ok:∀i,Valid (n i) (r i+1)):
    Stored b (fun i=>(deck (n i) (r i+1)).vol) (fun i=>stepN (n i)) r:=by
  let a i k:=stage (n i) (r i) k
  let T i:=(deck (n i) (r i+1)).vol
  have w:b.PolyWord (fun i=>a i 0):=(WordIn.wc 64).mul (layerRead v len)
  have start:=base grid w (fun i=>stageSlot (ok i) 0) (fun i=>stageEnd (ok i))
    (fun i=>stageValid (ok i) (Nat.zero_le _))
  have endEq:(fun i=>a i (r i))=(fun i=>stepN (n i)):=by
    funext i;unfold a;rw [stage,Nat.sub_self];rfl
  rw [←endEq]
  refine witnessLoop (u:=stateTy) len (fun i j=>Row (T i) (a i j) j) (fun _ _=>packed) start ?_
  intro κ c f j E w p x u
  have h i:=ok (f i)
  have R:c.PolyReads b f:=⟨E.1.toPoly _,E.2⟩
  have y:c.PolyWord (fun i=>a (f i) (j i+1)):=(WordIn.wc 64).mul
    (layerRead (draw R v) ((draw R len).sub ((w.grain _).add (.wc 1))))
  have eq:(fun i=>a (f i) (j i))=(fun i=>stepN (a (f i) (j i+1))):=
    funext fun i=>stageNext _ (p i)
  let State (d:κ→Nat):=∃x:∀i,Row (T (f i)) (d i) (j i),c.Now stateTy fun i=>packed (x i)
  have old:State (fun i=>a (f i) (j i)):=⟨x,u⟩
  rw [eq] at old
  obtain ⟨z,Z⟩:=old
  have J:=grid.move E
  obtain ⟨d,D,_,make⟩:=advance J (budgetM y)
    (fun i=>by rw [←stageNext _ (p i)];exact stageSlot (h i) _)
    (fun i=>by rw [←stageNext _ (p i)];exact stageValid (h i) (le_of_lt (p i))) z Z
  refine forge J y (fun i=>stageSlot (h i) _) (fun i=>stageValid (h i) (p i)) d D ?_
  intro C e l s u
  exact make ((FreeReads.scan C l).next e) u (fun i=>band (stageSlot (h i.i) _).ready _ i.hj)
end
end
end Pro9.B10.Q64.Grid63.Chain

namespace OAI.PowerSaving.RAM.Bench.Parcel.Cargo
theorem collar {n t:Nat}(h:t≤1024*(axisBudget n+2)^2):
    Pro9.B10.Sparse.height t+4≤batchOrder n:=by
  let y:=(axisBudget n+2)^2
  have a:y≤2^(y.log2+1):=le_of_lt Nat.lt_log2_self
  have u:t≤2^(10+(y.log2+1)):=by
    rw [Nat.pow_add]
    exact le_trans h (mul_le_mul_left _ a)
  have v:=Pro9.B10.Q64.lmono u
  rw [Nat.log2_two_pow] at v
  change t.log2-2+4≤y.log2+13+2
  omega
end OAI.PowerSaving.RAM.Bench.Parcel.Cargo

/- Installation of arbitrarily many precomputed levels on the original Board.
   All setup is charged to polynomial work in axisBudget. -/
namespace Pro9.B10.Q64.Grid63.Chain
section
universe u
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {n r:ι→Nat}
variable [Quarter] [PhaseLaw] [Dual] [Venue.Char0] [Reflect]
theorem deliver (h:Board b n)
    (len:(tiny m n).PolyWord r) (big:∀i,Valid (n i) (r i+1))
    (lo:∀i,1024≤(axisBudget (n i)).log2) (go:∀i,Open (n i)):
    ∃(τ:Ty)(state:ι→Cell τ),(tiny m n).Computes τ state ∧
      Cargo.Resources ((tiny m n).extend τ state) n (fun i=>cargo (n i) (r i+1)):=by
  let T:=tiny m n
  have w:T.PolyWord (Parcel.budget n):=⟨Can.first.toPoly _,Small.self _⟩
  obtain ⟨τ,state,save,A,level,chips⟩:=prepare w len big h.dims.pos lo
  let E:=FreeReads.extend T (t:=τ) state
  let C:=T.extend τ state
  have src:C.Now axisDataTy (fun i=>axisData (n i)):=Can.first.snd
  have cap:Small C.size (fun i=>2^batchOrder (n i)):=h.dims.batchPowOrderS
  have grid:C.Grid (fun i=>(cargo (n i) (r i+1)).t) (fun i=>(cargo (n i) (r i+1)).g)
      (fun i=>batchOrder (n i)) (fun i=>(cargo (n i) (r i+1)).q):=
    ⟨A,level,cap,src.snd.snd.snd.fst.toPoly _,LineComputes.const (src.snd.snd.fst.toPoly _)⟩

  have W:C.PolyWord (Parcel.budget n):=w.transfer E
  have a:C.PolyWord r:=len.transfer E
  obtain ⟨x,X⟩:=rows grid W a big
  let R i:=packed (x i)
  let B:=T.extend (Ty.p τ stateTy) fun i=>(state i,R i)
  have Q:B.FreeReads C id:=⟨Can.first.pair Can.second.fst,Small.self _⟩
  have src:B.Now stateTy R:=Can.second.snd
  have O:=grid.move Q
  obtain ⟨_,L,D,make⟩:=advance (b:=B) O (W.transfer Q)
    (fun i=>slot (big i) (Nat.succ_pos _)) (fun i=>by have y:=big i;rw [Valid] at y;exact y.2) x src
  have collar i:Pro9.B10.Sparse.height (cargo (n i) (r i+1)).t+4≤batchOrder (n i):=
    Cargo.collar (le_trans (volume (big i) (lo i)) (le_trans (pow_le_pow_left (Nat.le_add_right _ 2) 2)
      (Nat.le_mul_of_pos_left _ (by decide))))
  have load:T.Computes (Ty.p τ stateTy) (fun i=>(state i,R i)):=
    (Can.id.pair save).pipe (Can.second.pair X)
  refine ⟨Ty.p τ stateTy,_,load,fun i=>fits (big i) (lo i) (h.dims.pos i),
    O,D,L,chips.transfer Q,collar,?_⟩
  intro q _
  exact make (FreeReads.scan B (fun i=>od (n i))) q (fun i=>by
    have h:=Parcel.allowance (h.dims.pos i.i) (go i.i) i.hj
    exact ⟨h.1,le_trans h.2 (mul_le_mul_right _ (by decide))⟩)
end

section
universe u
variable [F:Venue] [Quarter] [PhaseLaw] [Dual] [Venue.Char0] [Reflect]
theorem production {K:Nat} (k:GoodCut K):
    ∃L:Nat,∀m:Bool,Cargo.Produce.{u} L (fun n=>cargo n (fuel K n)) m:=by
  obtain ⟨U,ok⟩:=Parcel.admitted
  refine ⟨4*U+2^(K+1024),?_⟩
  intro m ι b n board big
  have go i:=ok (Nat.le_of_mul_le_mul_left
    (le_trans (le_trans (Nat.le_add_right ..) (big i)) (axisBudget_le _ (board.dims.pos i))) (by decide:0<4))
  have v i:K+1024≤(axisBudget (n i)).log2:=
    (Nat.le_log2 (by exact Nat.ne_of_gt (Nat.succ_pos _):axisBudget (n i)≠0)).mpr
      (le_trans (Nat.le_add_left ..) (big i))
  have a i:K+1024≤level (n i):=by rw [level,step_budget];unfold Y logK;have:=v i;omega
  have h i:=valid k (by have:=a i;omega:1024≤level (n i))
  have e i:fuel K (n i)-1+1=fuel K (n i):=Nat.sub_add_cancel
    (positive k (by have:=a i;omega) (by have:=a i;omega))
  have w:(tiny m n).PolyWord (fun i=>axisBudget (n i)):=⟨Can.first.toPoly _,Small.self _⟩
  have len:=(fuelRead K w).sub (.wc 1)
  have y:=deliver board len (fun i=>by rw [e];exact h i)
    (fun i=>by have:=v i;omega) go
  refine ⟨go,?_⟩
  simpa only [e] using y
end
end Pro9.B10.Q64.Grid63.Chain
end
