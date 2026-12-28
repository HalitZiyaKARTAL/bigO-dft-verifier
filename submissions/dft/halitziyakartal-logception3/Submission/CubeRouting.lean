prelude
import Submission.WalshLocal

open OAI.PowerSaving hiding Line
universe u
open Nat (le_trans le_of_lt le_refl lt_of_lt_of_le pow_le_pow_right two_pow_pos)
open Nat (le_trans le_of_lt le_refl pow_le_pow_right two_pow_pos)

namespace Pro8.CounterSupport.Batch
open Nat (le_trans pow_le_pow_right two_pow_pos)
section
set_option maxHeartbeats 2200000
-- BatchCore
/- Static sizing for the five-sum schedule.
One large deck reserves widthCap (scale u) positions for controls. A partial last column needs
only the extra slot already present in the binary helper bound. -/

def scale (u:Nat):=u.log2/11
def rows (a:Nat):=2^(7*a)
def widthCap (a:Nat):=2^(27+9*a)
def statusBits (a:Nat):=2*a+8
def copies (a:Nat):=2^(2*a+7)
def branches (L:Nat):=L^2
def controls (v:Node):=copies v.a*(v.q+v.t+statusBits v.a+branches v.l.L)

theorem span {u:Nat} (large:44≤scale u):
    2^(11*scale u)≤u ∧ u<2^(11*scale u+11):=by
  have e:u≠0:=by intro h;subst u;contradiction
  constructor
  · exact le_trans (pow_le_pow_right (by decide) (by unfold scale;omega)) (Nat.log2_self_le e)
  · exact Nat.lt_of_lt_of_le Nat.lt_log2_self (pow_le_pow_right (by decide) (by unfold scale;omega))

variable {u a n:Nat}
theorem helpers (hi:n<2^(11*a+11)):
    slots 4 7 a (rows a) n≤2^(18+7*a):=by
  have c:n/rows a<2^(4*a+11):=by
    apply (Nat.div_lt_iff_lt_mul (show 0<rows a from two_pow_pos _)).mpr
    rw [rows,←Nat.pow_add,show 4*a+11+7*a=11*a+11 by omega];exact hi
  unfold slots
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ c))
  rw [←Nat.pow_add,←Nat.pow_add]
  exact pow_le_pow_right (by decide) (by omega)

theorem count (a:Nat):branches (7*2^a+1)+2≤copies a:=by
  have p:=two_pow_pos a
  have t:(7*2^a+1)^2≤(8*2^a)^2:=Nat.pow_le_pow_left (by omega) 2
  rw [Nat.mul_pow,←Nat.pow_mul, Nat.mul_comm a 2] at t
  unfold branches copies
  rw [Nat.pow_add]
  have:=two_pow_pos (2*a)
  omega

def node (ha:44≤scale u) (fit:n+widthCap (scale u)≤u):Node where
  k:=u
  p:=4
  a:=scale u
  q:=rows (scale u)
  n:=n
  large:=by decide
  dyadic:=⟨2,rfl⟩
  hq:=two_pow_pos _
  cap:=pow_le_pow_right (by decide) (by omega)
  digits:=by have:=(span ha).1;have:=Nat.lt_two_pow_self (n:=11*scale u);omega
  nk:=by omega
  tk:=le_trans (helpers (Nat.lt_of_le_of_lt (by omega:n≤u) (span ha).2))
    (le_trans (pow_le_pow_right (by decide) (by omega)) (span ha).1)

theorem controls_le (a n:Nat) (hh:slots 4 7 a (rows a) n≤2^(18+7*a)):
    copies a*(rows a+slots 4 7 a (rows a) n+statusBits a+branches (7*2^a+1))≤widthCap a:=by
  have q:rows a≤2^(18+7*a):=pow_le_pow_right (by decide) (by omega)
  have bits:statusBits a≤2^(18+7*a):=le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (pow_le_pow_right (by decide) (by unfold statusBits;omega))
  have spanW:copies a≤2^(18+7*a):=pow_le_pow_right (by decide) (by omega)
  have w:=count a
  apply le_trans (Nat.mul_le_mul_left (copies a) (show rows a+slots 4 7 a (rows a) n+
    statusBits a+branches (7*2^a+1)≤4*2^(18+7*a) by omega))
  change 2^(2*a+7)*(2^2*2^(18+7*a))≤2^(27+9*a)
  rw [←Nat.pow_add,←Nat.pow_add]
  exact pow_le_pow_right (by decide) (by omega)

theorem batch (ha:44≤scale u) (fit:n+widthCap (scale u)≤u):
    controls (node ha fit)≤widthCap (scale u):=
  controls_le _ _ (helpers (Nat.lt_of_le_of_lt (by omega:n≤u) (span ha).2))
end
end Pro8.CounterSupport.Batch

section
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing Ty Bench
open Venue hiding cat start
-- StatusEdges
/- Occupied branch tags and status fields.
   Index j = copy * W + branch.  Codes 0 and 1 mean start and finish,
   and the code for branch a is a+2.  No status is assumed clean. -/
namespace Pro8.CounterSupport.Batch
section
open JointSelector Bare ChargedChart MixedLifts GrayBank GrayMask MarkerBits
open WeightedAdjacency (flip)
set_option maxHeartbeats 800000

structure EdgeFrame where
  k : Nat
  p : Nat
  W : Nat
  positive : 0 < W
  codes : W + 2 ≤ 2^p
  large : 7 ≤ p
  room : (2^(p-1))*W + (2^(p-1))*p ≤ k-k/4

namespace EdgeFrame
variable (v:EdgeFrame)
/- One extra bit per status doubles the alphabet size while keeping
   the same number of copies. Six occupied batches now suffice. -/
def H:=2^(v.p-1)
def A:=2^v.p
def tags:=v.H*v.W
def bits:=v.H*v.p
def lane (j:Nat):=j/v.W
def choice (j:Nat):=j%v.W+2
def offset (i:Nat):=i*v.p
def shift (out:Bool) (j:Nat):=bit out ^^^ v.choice j
def displacement (out:Bool) (j:Nat):=2^v.offset (v.lane j)*v.shift out j
def shuffle (out:Bool) (x:Nat):=move v.tags (Hinge.comb x (v.displacement out) v.tags) x
def source (out:Bool) (j x:Nat):=move v.tags (v.displacement out j) (flip x j)
def status (x i:Nat):=x/2^(v.offset i)%v.A
def field (x:Nat):=Slab.col v.tags v.bits x
def atLane (x j:Nat):=v.status (v.field x) (v.lane j)
def entry (out:Bool) (x i:Nat):=bit (decide (v.status x i=bit out))
def tally (out:Bool) (x:Nat):=Bill.total (v.entry out x) v.H

theorem fit:v.tags+v.bits≤v.k:=le_trans v.room (Nat.sub_le ..)
theorem lane_lt {j:Nat} (hj:j<v.tags):v.lane j<v.H:=(Nat.div_lt_iff_lt_mul v.positive).mpr hj
theorem next {i:Nat} (hi:i<v.H):v.offset i+v.p≤v.bits:=by
  unfold offset bits;rw [←Nat.succ_mul];exact Nat.mul_le_mul_right _ hi
theorem shift_lt (out:Bool) (j:Nat):v.shift out j<v.A:=by
  have:=v.codes
  apply Nat.xor_lt_two_pow
  · have e:bit out≤1:=by cases out <;> decide
    omega
  · unfold choice;have:=Nat.mod_lt j v.positive;omega
theorem displacement_lt (out:Bool) {j:Nat} (hj:j<v.tags):v.displacement out j<2^v.bits:=
  lt_of_lt_of_le (CubeReturn.fits _ (v.shift_lt out j))
    (pow_le_pow_right (by decide) (v.next (v.lane_lt hj)))

theorem conjugate (out:Bool) (x:Nat) {j:Nat} (hj:j<v.tags):
    v.shuffle out (flip (v.shuffle out x) j)=v.source out j x:=by
  unfold shuffle source
  rw [crossed,MarkerBits.same,MarkerBits.toggle hj,MarkerBits.twice]

/- A packed update touches only its own lane, in either a status field
   or a helper block. -/
theorem stride {n y:Nat} (h:y<2^n) (a i j x:Nat):
    Slab.col (a+i*n) n (move (a+j*n) y x)=
    Slab.col (a+i*n) n x ^^^ (if i=j then y else 0):=by
  rw [move,Nat.mul_comm (2^_) y]
  by_cases e:i=j
  · subst i;rw [ite_eq_left rfl];exact Shear.change_here h _ _
  rw [ite_eq_right e,Nat.xor_zero]
  have ord (l r:Nat) (lt:l<r):a+l*n+n≤a+r*n:=by
    rw [Nat.add_assoc,←Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ lt) _
  exact Shear.change_other h ((Nat.lt_or_gt_of_ne e).elim
    (fun lt=>Or.inr (ord _ _ lt)) (fun gt=>Or.inl (ord _ _ gt))) x

theorem status_move {y:Nat} (h:y<v.A) (x i j:Nat):
    v.status (x ^^^ (2^v.offset j*y)) i=v.status x i ^^^ (if i=j then y else 0):=by
  have e:=stride (n:=v.p) h 0 i j x
  simp only [Nat.zero_add] at e
  exact e

theorem flip_update (x i:Nat):WeightedAdjacency.flip x i=Shear.update i 1 x:=by
  simp [WeightedAdjacency.flip,Shear.update]

theorem field_flip (x i:Nat) (h:v.tags+v.bits≤i):v.field (WeightedAdjacency.flip x i)=v.field x:=by
  rw [flip_update]
  exact Shear.change_other (show (1:Nat)<2^1 by decide) (Or.inr h) x

theorem status_source (out:Bool) (x i:Nat) {j:Nat} (hj:j<v.tags):
    v.status (v.field (v.source out j x)) i =
      v.status (v.field x) i ^^^ (if i=v.lane j then v.shift out j else 0):=by
  unfold source field Slab.col move
  rw [Nat.xor_div_two_pow,MarkerBits.top hj,Nat.mul_div_cancel_left _ (two_pow_pos _),
    Nat.xor_mod_two_pow,Nat.mod_eq_of_lt (v.displacement_lt out hj),displacement,v.status_move (v.shift_lt ..)]

theorem at_source (out:Bool) (x:Nat) {j:Nat} (hj:j<v.tags):
    v.atLane (v.source out j x) j=bit out ↔ v.atLane x j=v.choice j:=by
  unfold atLane
  rw [v.status_source out x _ hj,ite_eq_left rfl,shift]
  constructor
  · intro e
    have h:=congrArg (fun z=>z ^^^ (bit out ^^^ v.choice j)) e
    rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at h
    exact h
  intro e;rw [e,Nat.xor_comm (bit out),←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

/- true means the exit edge (finish code 1), false the entry edge (start code 0). -/
def accept (out:Bool) (x j:Nat):Prop:=v.atLane x j = if out then 1 else v.choice j
def residue (out:Bool) (x:Nat):=v.tally out (v.field x)%3
def step (out:Bool) (y:Nat):=(y+if out then 1 else 2)%3
theorem test (out:Bool) (x:Nat) {j:Nat} (hj:j<v.tags):
    v.residue out x=step out (v.residue out (v.source out j x)) ↔ v.accept out x j:=by
  have h:=Pro8.Mark204.replaceTotal (v.entry out (v.field x)) (v.entry out (v.field (v.source out j x)))
    (v.lane_lt hj) (by intro i hi; unfold entry;rw [v.status_source out x i hj,ite_eq_right hi,Nat.xor_zero])
  change v.tally out (v.field x)+bit (decide (v.atLane (v.source out j x) j=bit out))=
    v.tally out (v.field (v.source out j x))+bit (decide (v.atLane x j=bit out)) at h
  have b (x y:Nat):bit (decide (x=y))=(if x=y then 1 else 0):=by by_cases e:x=y <;>simp [bit,e]
  rw [b,b] at h
  have a:=v.at_source out x hj
  simp only [a] at h;unfold bit at h
  have l:2≤v.choice j:=by unfold choice;omega
  unfold residue step accept
  cases out <;> simp only [ite_true,Bool.false_eq_true,ite_false] at * <;> split at h <;> split at h <;> omega

theorem count_le:v.H≤v.k:=le_trans (Nat.le_mul_of_pos_right _ v.positive)
  (le_trans (Nat.le_add_right ..) v.fit)
theorem p_le:v.p≤v.k:=le_trans (Nat.le_mul_of_pos_left _ (two_pow_pos _))
  (le_trans (Nat.le_add_left ..) v.fit)
theorem tags_le:v.tags≤v.k:=le_trans (Nat.le_add_right ..) v.fit
theorem bits_le:v.bits≤v.k:=le_trans (Nat.le_add_left ..) v.fit
theorem off_le {i:Nat} (l:i<v.H):v.offset i≤v.k:=le_trans (Nat.le_add_right ..)
  (le_trans (v.next l) v.bits_le)
theorem comb_le (out:Bool) (x:Nat):
    Hinge.comb x (v.displacement out) v.tags < 2^v.bits :=
  Hinge.combL (fun _ h=>v.displacement_lt out h) _

noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u} {cl:Paint} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {U F:ι→Nat}
def turn (out:Bool):Op:=Bare.pull (v.shuffle out)
def lamp (out:Bool) (d:Nat):Op:=diag (fun x=>if v.residue out x=d then 1 else 0)

structure Plan (b:Bench mode ι) (V:ι→EdgeFrame):Prop where
  tools:SpinBlock.Ready b (fun i=>(V i).k)
  hp:b.FreeWord (fun i=>(V i).p)
  hw:b.FreeWord (fun i=>(V i).W)

namespace Plan
variable {V:ι→EdgeFrame} {b:Bench mode ι}
variable (g:Plan b V)
include g
theorem hH:b.FreeWord (fun i=>(V i).H):=g.tools.power (g.hp.sub (.wc 1))
  (fun i=>le_trans (Nat.sub_le ..) (V i).p_le)
theorem hA:b.FreeWord (fun i=>(V i).A):=g.tools.power g.hp (fun i=>(V i).p_le)
theorem ht:b.FreeWord (fun i=>(V i).tags):=g.hH.mul g.hw
theorem hb:b.FreeWord (fun i=>(V i).bits):=g.hH.mul g.hp
theorem kit:Shear.Ready b (fun i=>(V i).k) (fun _=>0):=⟨g.tools,fun _=>Nat.zero_le _,.wc 0⟩
theorem link {κ:Type u} {c:Bench mode κ} {φ:κ→ι} (e:c.FreeReads b φ):
    Plan c (V ∘ φ):=⟨g.tools.transfer e,g.hp.transfer e,g.hw.transfer e⟩

theorem sizeM:b.FreeWord (fun i=>2^(V i).bits):=g.tools.power g.hb (fun i=>(V i).bits_le)

theorem tallyM {x:ι→Nat} (out:Bool) (hx:b.FreeWord x) :
    b.WordIn (fun i=>(V i).k) (fun i=>(V i).tally out (x i)):=by
  let k i:=(V i).k
  let E:=FreeReads.scan b (fun i=>(V i).H)
  let G:=g.link E
  have j:=scanIndex g.hH
  have p:=G.tools.power (j.mul G.hp) (fun i=>(V i.i).off_le i.hj)
  have read:=((hx.transfer E).div p).residue G.hA
  exact sumWord (g.hH.grain k) ((Small.self k).mono (fun i=>(V i).count_le))
    _ ((sameM read (.wc (bit out))).grain _)

theorem maskM (out:Bool) {x:ι→Nat} (hx:b.FreeWord x):
    b.PolyMoves (fun i=>(V i).k) w
      (fun i=>Hinge.comb (x i) ((V i).displacement out) (V i).tags):=by
  let E:=FreeReads.scan b (fun i=>(V i).tags)
  let j:=scanIndex g.ht
  let P:=g.link E
  have d:=(j.residue P.hw).add (.wc 2)
  have low (a:During (fun i=>(V i).tags)): (V a.i).A≤2^(V a.i).k:=
    pow_le_pow_right (by decide) (V a.i).p_le
  have c:=P.kit.xor (.wc (bit out)) d (fun a=>by
    apply Nat.lt_of_lt_of_le _ (low a)
    have h:= (V a.i).codes
    have l:bit out≤1:=by cases out <;> decide
    unfold A;omega) (fun a=>by
      apply Nat.lt_of_lt_of_le _ (low a)
      have:=(V a.i).codes
      have:=Nat.mod_lt a.j (V a.i).positive
      simp only [Function.comp_apply,A];omega)
  have h:=P.tools.power ((j.div P.hw).mul P.hp) (fun a=>(V a.i).off_le ((V a.i).lane_lt a.hj))
  exact g.kit.comb g.ht hx (fun i=>(V i).tags_le)
    (fun i _ h=>lt_of_lt_of_le ((V i).displacement_lt out h) (pow_le_pow_right (by decide) (V i).bits_le))
    ((h.mul c).grain _).dry

end Plan

theorem tableShift {k t:ι→Nat} (kit:Shear.Ready (antimix mode bank head) k (fun _=>0))
    (M P:ι→Nat→Nat)
    (ht:(antimix mode bank head).FreeWord (fun i=>2^t i))
    (fit:∀i,t i≤k i-k i/4)
    (pay:((antimix mode bank head).scan (fun i=>2^t i)).PolyMoves
      (fun a=>k a.i) w (fun a=>M a.i a.j))
    (key:∀i x,M i (x%2^t i)=P i x)
    (cap:∀i x,2^t i*P i x<2^k i):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>Bare.pull (fun x=>move (t i) (P i x) x)) (fun i=>2^k i) 0:=by
  let b:=antimix mode bank head
  let N i:=2^k i
  let T i:=2^t i
  have prep:=Bare.table (t:=w) (ht.grain k) (fun i=>pow_le_pow_right (by decide) (fit i)) M pay
  let z (i:ι):(Ty.p hdr (Ty.a w)).Cell:=(head i,Tape.tab (T i) (M i))
  let c:=antimix mode bank z
  let G:=(FreeReads.scan c N).next (FreeReads.extend (t:=Ty.a w) b (fun i=>(z i).2))
  let R:=c.scan N
  have hw:=kit.tools.hw
  have j:R.FreeWord During.j:=⟨Can.second,hw.during⟩
  have word:=ht.transfer G
  have access:R.Now w (fun a=>P a.i a.j):=
    (Can.pick (t:=w) (n:=fun a:During N=>T a.i) (fun a=>M a.i)
      Can.first.snd (j.residue word).toMoves (fun _=>Nat.mod_lt _ (two_pow_pos _))).congr
      (fun a=>key _ _)
  have lookup:R.FreeWord (fun a=>P a.i a.j):=⟨access.toPoly _,(hw.reindex During.i).mono
    fun a=>le_trans (Nat.le_mul_of_pos_left _ (two_pow_pos _)) (le_of_lt (cap a.i a.j))⟩
  have bound (a:During N):T a.i*P a.i a.j<N a.i:=cap _ _
  have read:=(kit.link G).xor j (word.mul lookup) (fun a=>a.hj) bound
  have y:=PathPaid.Turn.route (b:=c) (N:=N) (cl:=cl)
    (pos:=fun i=>fun x=>move (t i) (P i x) x) (gain:=fun _ _=>1)
    (read.toMoves.pair Can.one) (fun i x hx=>Nat.xor_lt_two_pow hx (bound ⟨i,x,hx⟩))
  simp only [one_mul] at y
  exact ((PathPaid.Turn.toE (A:=fun i=>Bare.pull (fun x=>move (t i) (P i x) x)) (head:=z) (cl:=cl) (mode:=mode) hw y).header (head:=head) (Can.id.pair prep)).weaken (Dom.two _) (fun _=>le_refl _)

namespace Plan
variable {V:ι→EdgeFrame} (g:Plan (antimix mode bank head) V)
include g

theorem turnPaid (out:Bool):
    Executes mode cl bank (fun i=>2^(V i).k) head (fun i=>(V i).turn out)
      (fun i=>2^(V i).k) 0:=by
  let b:=antimix mode bank head
  let T i:=2^(V i).tags
  let M i x:=Hinge.comb x ((V i).displacement out) (V i).tags
  have ht:b.FreeWord T:=g.tools.power g.ht (fun i=>(V i).tags_le)
  exact tableShift (t:=fun i=>(V i).tags) g.kit M M ht
    (fun i=>le_trans (Nat.le_add_right ..) (V i).room)
    ((g.link (FreeReads.scan b T)).maskM out (scanIndex ht))
    (fun _ _=>MarkerBits.markerOnly ..) (fun i x=>lt_of_lt_of_le
      (CubeReturn.fits _ ((V i).comb_le out x)) (pow_le_pow_right (by decide) (V i).fit))

theorem lampPaid (out:Bool) (d:Nat):
    Executes mode cl bank (fun i=>2^(V i).k) head (fun i=>(V i).lamp out d)
      (fun i=>2^(V i).k) 0:=by
  let k i:=(V i).k
  let b:=antimix mode bank head
  let T i:=2^(V i).bits
  let E:=FreeReads.scan b T
  let s (i:During T):=k i.i
  have tally:=(g.link E).tallyM out (scanIndex g.sizeM)
  have check:=sameM (tally.residue (.wc 3)) (.wc d)
  have one:(b.scan T).PolyMoves s sc (fun _=>1):=Can.one
  have zero:(b.scan T).PolyMoves s sc (fun _=>0):=Can.zero
  refine table_paid g.tools g.ht g.hb (fun i=>(V i).fit)
    (fun i=>le_trans (Nat.le_add_left ..) (V i).room)
    (fun i x=>if (V i).tally out x%3=d then 1 else 0) ?_
  refine (check.dry.branch zero one).congr fun i=>?_
  change (if bit (decide ((V i.i).tally out i.j%3=d))=0 then (0:σ.K) else 1) = _
  by_cases e:(V i.i).tally out i.j%3=d <;>simp [bit,e]
end Plan

def pass (out:Bool):Op:=v.turn out * Binary.cube 0 v.tags * v.turn out
def band (out:Bool) (d:Nat):Op:=v.lamp out (step out d) * v.pass out * v.lamp out d
def edge (out:Bool):Op:=
  S (fun j=>diag (fun x=>if v.atLane x j=(if out then 1 else v.choice j) then 1 else 0) *
    Bare.pull (v.source out j)) v.tags

theorem pass_eq (out:Bool):v.pass out=S (fun j=>Bare.pull (v.source out j)) v.tags:=by
  simp only [pass,Binary.cube,S_lmul,S_mul]
  refine S_congr fun j hj=>Op.point fun f x=>?_
  simp only [turn,Op.mul_apply,Bare.pull,Match.flip,Nat.zero_add,v.conjugate out x hj]

private theorem three (out:Bool) (a b:Nat) (hb:b<3) (z:σ.K):
    (if a=step out 0 then (1:σ.K) else 0)*((if b=0 then 1 else 0)*z)+
    (if a=step out 1 then 1 else 0)*((if b=1 then 1 else 0)*z)+
    (if a=step out 2 then 1 else 0)*((if b=2 then 1 else 0)*z)=
    (if a=step out b then 1 else 0)*z:=by
  have h:b=0 ∨ b=1 ∨ b=2:=by omega
  rcases h with rfl|rfl|rfl <;> simp [zero_mul,mul_zero,one_mul,add_zero,plus_zero]

theorem project (out:Bool):v.band out 0 + v.band out 1 + v.band out 2 = v.edge out:=by
  simp only [band,v.pass_eq,S_lmul,S_mul,←S_add,edge]
  refine S_congr fun j hj=>Op.point fun f x=>?_
  simp only [lamp,Op.add_apply,Pi.add_apply,Op.mul_apply,diag_apply,Bare.pull]
  rw [three out _ (v.residue out (v.source out j x)) (Nat.mod_lt _ (by decide:0<3))]
  simp only [v.test out x hj,accept]

theorem Plan.edgePaid {V:ι→EdgeFrame} (g:Plan (antimix mode bank head) V) (out:Bool)
    (child:Child mode cl bank (fun i=>(V i).tags) U F):
    Executes mode cl bank (fun i=>2^(V i).k) head (fun i=>(V i).edge out)
      (fun i=>23*2^(V i).k+3*(Slab.rows (V i).k (V i).tags*U i))
      (fun i=>3*(Slab.rows (V i).k (V i).tags*F i)):=by
  have c:=Binary.cube_paid g.tools (.wc 0) g.ht (fun i=>by rw [Nat.zero_add];exact (V i).tags_le) child
  have a:=g.turnPaid (cl:=cl) out
  have run:=Bare.chain (Bare.chain a c) a
  have branch (d:Nat):=Bare.chain (Bare.chain (g.lampPaid (cl:=cl) out (step out d)) run)
    (g.lampPaid (cl:=cl) out d)
  have hw:=g.tools.hw
  have pay:=PathPaid.plus hw (PathPaid.plus hw (branch 0) (branch 1)) (branch 2)
  simp only [←project]
  exact pay.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)
end
end EdgeFrame
end

section
open JointSelector MixedLifts GrayBank

def edges (v:Node) (space:controls v≤v.k/2)
    (h:branches v.l.L+2≤copies v.a):EdgeFrame where
  k:=v.k
  p:=statusBits v.a
  W:=branches v.l.L
  positive:=Nat.pow_pos (Nat.succ_pos _)
  codes:=le_trans h (pow_le_pow_right (by decide) (by unfold statusBits;omega))
  large:=by unfold statusBits;omega
  room:=by
    change copies v.a * branches v.l.L + copies v.a*statusBits v.a ≤ _
    rw [← Nat.mul_add]
    apply le_trans (Nat.mul_le_mul_left (copies v.a)
      (show branches v.l.L+statusBits v.a≤v.q+v.t+statusBits v.a+branches v.l.L by omega))
    exact le_trans space (by omega)

variable [σ:Venue] {mode:Bool} {ι:Type u} {V:ι→Node} {b:Bench mode ι}
theorem plan (g:Ready b V) (space:∀i,controls (V i)≤(V i).k/2)
    (h:∀i,branches (V i).l.L+2≤copies (V i).a):
    EdgeFrame.Plan b (fun i=>edges (V i) (space i) (h i)):=by
  refine ⟨g.tools,((WordIn.wc 2).mul g.ha).add (.wc 8),?_⟩
  exact (g.hL.mul g.hL).congr
    (fun _=>by simp only [edges,branches,Nat.pow_two])
end
end Pro8.CounterSupport.Batch
end

namespace Pro8.CounterSupport.Batch
section
-- The same logarithmic contraction applies to the three recursive widths.
def len (n:Nat) := n.log2+1
/- Shifting the logarithm absorbs the additive width allowance:
   11*(28+9*a-150) ≤ 9*(11*a+1-150). -/
def grade (n:Nat):=max 1 (len n-150)
theorem grade_pos (n:Nat):0<grade n:=Nat.le_max_left ..

theorem shorter {a u r:Nat} (ha:44≤a) (lo:2^(11*a)≤u) (hr:r≤widthCap a):
    11*grade r≤9*grade u:=by
  have un:u≠0:=Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) lo)
  have large:11*a≤u.log2:=(Nat.le_log2 un).mpr lo
  have short:r.log2≤27+9*a:=by
    by_cases h:r=0
    · simp [h]
    exact (Nat.pow_le_pow_iff_right (by decide:1<2)).mp (le_trans (Nat.log2_self_le h) hr)
  unfold grade len;omega
end
end Pro8.CounterSupport.Batch

section
open Nat (le_refl le_trans le_of_lt mul_le_mul_left mul_le_mul_right two_pow_pos)
open Pro8 Pro8.CounterSupport.Batch
-- PolySign
/- Use the existing Native2 tree conjugation on a *closed* polylog-price
   ordinary cube. Only one power of the bit length is lost. -/
namespace Pro9.B10.Q64.CubePrice
def logBill (e k:Nat):=2^k*len k^e
theorem logCover (e k:Nat):
    64*Tree.depth k*logBill e k+(220*Tree.depth k+30)*2^k+6*Tree.depth k≤320*logBill (e+1) k:=by
  have wide:2^k≤logBill e k:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have l:Tree.depth k≤len k:=Nat.div_le_self ..
  have x:len k*logBill e k=logBill (e+1) k:=by
    rw [logBill,logBill,Nat.pow_succ,Nat.mul_comm (len k),Nat.mul_assoc]
  have y:Tree.depth k*logBill e k≤logBill (e+1) k:=
    le_trans (mul_le_mul_right _ l) (Nat.le_of_eq x)
  have z:Tree.depth k*2^k≤logBill (e+1) k:=le_trans (mul_le_mul_left _ wide) y
  have h:Tree.depth k≤logBill (e+1) k:=le_trans (Nat.le_mul_of_pos_right _ (two_pow_pos k)) z
  have u:2^k≤logBill (e+1) k:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc 220]
  omega
end Pro9.B10.Q64.CubePrice
section
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts
section
open Pro8
namespace Pro9.B10.Q64.CubePrice
open Bench Ty GrayBank Pro8.JordanTape
noncomputable section
variable [σ:Venue] [Venue.Char0] {mode:Bool} {cl:Paint}
/- Widths below eight are evaluated directly. Above this threshold use
   the tree conjugations of Lift, with all masks included in that price. -/
theorem liftPoly (e:Nat)
    (adj:Can mode (fun i:Nat×Line=>2^i.1) (Ty.p Ty.w (TapeTy cl)) (TapeTy cl)
      (fun i=>(i.1,Tape.tab (2^i.1) i.2))
      (fun i=>Tape.tab (2^i.1) (Match.Arc.cube i.1 i.2)) (fun i=>(logBill e) i.1)):
    Can mode (fun i:Nat×Line=>2^i.1) (Ty.p Ty.w (TapeTy cl)) (TapeTy cl)
      (fun i=>(i.1,Tape.tab (2^i.1) i.2))
      (fun i=>Tape.tab (2^i.1) (Orbit.standard i.1 i.2)) (fun i=>(logBill (e+1)) i.1):=by
  let B:=Bank.closed (fun i:Nat=>2^i)
  have test:Can mode B.B w w id (fun i=>8-i) (fun _=>0):=
    (Can.wc 8).wsub Can.id ((Small.const _ 8).mono fun _=>Nat.sub_le _ _)
  change Executes mode cl B (fun i=>2^i) (hdr:=w) id (fun i=>Orbit.standard i) (logBill (e+1)) 0
  refine Carries.test test.anyCost ?_ ?_
  · let I:={i:Nat//8-i=0}
    let bank:=B.comap (Subtype.val:I→Nat)
    let k (i:I):=i.val
    have hw:Small bank.B (fun i=>2^k i):=Small.self _
    have hk:(antimix mode bank (s:=w) k).FreeWord k:=
      ⟨Can.id,hw.mono fun _=>Nat.le_of_lt Nat.lt_two_pow_self⟩
    have child:Child mode cl bank k (fun i=>(logBill e) (k i)) 0:=
      Able.of_can (adj.reindex (Prod.map k id))
    have f:=Tree.ordinary_to_signed (fun i=>Nat.sub_eq_zero_iff_le.mp i.property) hk hw child
    refine Able.weaken f ⟨321,?_⟩ (fun _=>by simp)
    intro i
    have t:=logCover e (k i.1)
    change 64*Tree.depth (k i.1)*(logBill e) (k i.1)+(220*Tree.depth (k i.1)+30)*2^k i.1+6*Tree.depth (k i.1)+1≤321*((logBill (e+1)) (k i.1)+1)
    rw [Nat.mul_add]
    omega
  let I:={i:Nat//8-i≠0}
  let k (i:I):=i.val
  have low (i:I):k i<8:=by have:=i.property;unfold k;omega
  exact FiniteRows.orbit (L:=8) (k:=k) (fun i => Nat.le_of_lt (low i))
end
end Pro9.B10.Q64.CubePrice
end
end
end

section
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing Ty Bench
open Venue hiding cat start
namespace Pro8.CounterSupport.Batch
open JointSelector Bare ChargedChart MixedLifts GrayBank GrayMask MarkerBits
open WeightedAdjacency (flip)
set_option maxHeartbeats 800000
-- StatusRows
/- The weighted and unweighted occupancy diagonals select all row coefficients. -/
structure Deck where
  v : Node
  space : controls v≤v.k/2
  fit : controls v+v.n≤v.k
  margin : v.k≤(v.k-v.n)^2
  labels : branches v.l.L+2≤copies v.a

namespace Deck
variable (d:Deck)
def e:=edges d.v d.space d.labels
def low:=d.e.tags+d.e.bits
def rows:=d.e.H*d.v.q
def aux:=d.e.H*d.v.t
def middle:=d.low+d.rows
def width:=d.middle+d.aux
def code (x i:Nat):=d.e.status (d.e.field x) i
def lane (j:Nat):=j/d.v.q
def localRow (j:Nat):=j%d.v.q
theorem total:d.width=controls d.v:=by
    change copies d.v.a*branches d.v.l.L + copies d.v.a*statusBits d.v.a +
      copies d.v.a*d.v.q + copies d.v.a*d.v.t = _
    unfold controls;rw [Nat.mul_add,Nat.mul_add,Nat.mul_add];ac0
theorem span:d.width≤d.v.k/2:=le_trans (Nat.le_of_eq d.total) d.space
theorem bound:d.width≤d.v.k-d.v.k/4:=le_trans d.span (by omega)
theorem full:d.width+d.v.n≤d.v.k:=by rw [d.total];exact d.fit
theorem low_bound:d.low≤d.middle:=Nat.le_add_right ..
theorem middle_bound:d.middle≤d.width:=Nat.le_add_right ..
theorem mid:d.middle≤d.v.k-d.v.k/4:=le_trans d.middle_bound d.bound
theorem mid_k:d.middle≤d.v.k:=le_trans d.mid (Nat.sub_le ..)
theorem row_k:d.rows≤d.v.k:=le_trans (Nat.le_add_left ..) d.mid_k
theorem lane_lt {j:Nat} (hj:j<d.rows):d.lane j<d.e.H:=(Nat.div_lt_iff_lt_mul d.v.hq).mpr hj
theorem code_mod (x i:Nat):d.code (x%2^d.low) i=d.code x i:=by
  unfold code EdgeFrame.field Slab.col low
  rw [Nat.pow_add,Nat.mod_mul_right_div_self,Nat.mod_mod]
theorem code_short (x i:Nat):d.code (x%2^d.middle) i=d.code x i:=by
  rw [← d.code_mod (x%2^d.middle),Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 d.low_bound), d.code_mod]
theorem code_flip (x j i:Nat):d.code (flip x (d.low+j)) i=d.code x i:=by
  rw [code,d.e.field_flip x (d.low+j) (Nat.le_add_right d.low j)];rfl

noncomputable section
variable [σ:Venue]
def weight (f:Nat→Nat→σ.K) (x j:Nat):σ.K:=f (d.code x (d.lane j)) (d.localRow j)
def weighted (f:Nat→Nat→σ.K) (x:Nat):σ.K:=
  S (fun j=>if x.testBit (d.low+j) then d.weight f x j else 0) d.rows
def tagged (f:Nat→Nat→σ.K):Op:=S (fun j=>
  diag (fun x=>d.weight f x j) * Match.flip (d.low+j)) d.rows

theorem jump (f:Nat→Nat→σ.K) (x:Nat) {j:Nat} (hj:j<d.rows):
    d.weighted f x - d.weighted f (flip x (d.low+j))=
      if x.testBit (d.low+j) then d.weight f x j else -d.weight f x j:=by
  rw [weighted,weighted,←S_sub,S_pick hj]
  · simp only [weight,d.code_flip]
    simp only [WeightedAdjacency.flip,Nat.testBit_xor,Nat.testBit_two_pow,
      decide_true,Bool.xor_true]
    cases x.testBit (d.low+j) <;> simp [sub_eq_add_neg,Lean.Grind.AddCommGroup.neg_zero,plus_zero,add_zero]
  intro i _ ne
  rw [WeightedAdjacency.same_bit x (show d.low+j≠d.low+i by omega)]
  simp only [weight,d.code_flip,diagonal]

theorem bracket (a b:Line) (p:Nat→Nat):
    Path.ad (diag a) (diag b * Bare.pull p) =
      diag (fun x=>(a x-a (p x))*b x) * Bare.pull p:=by
  refine Op.point fun f x=>?_
  simp only [Path.ad,Op.sub_apply,Pi.sub_apply,Op.mul_apply,diag_apply,Bare.pull]
  rw [mul_comm (a (p x)),←mul_assoc (b x),mul_comm (a x),←mminus, mul_comm, mul_assoc]

theorem obtainRows [Venue.Char0] (f:Nat→Nat→σ.K):
    Path.ad (diag (d.weighted f)) (Binary.aim d.low d.rows)=d.tagged f:=by
  rw [Binary.pivots,Path.ad,S_lmul,S_mul,←S_sub,tagged]
  refine S_congr fun j hj=>?_
  have e:Binary.pivot (d.low+j)=diag (fun x=>if x.testBit (d.low+j) then 1 else -1) *
      Bare.pull (fun x=>flip x (d.low+j)):=by
    refine Op.point fun u x=>?_
    simp only [Binary.pivot,Match.flip,Op.mul_apply,diag_apply,Bare.pull,CubeReturn.Z,
      WeightedAdjacency.flip,Nat.testBit_xor,Nat.testBit_two_pow,decide_true,Bool.xor_true]
    cases x.testBit (d.low+j) <;>rfl
  rw [e,←Path.ad,bracket]
  refine Op.point fun u x=>?_
  simp only [Op.mul_apply,diag_apply,Match.flip,Bare.pull,d.jump f x hj]
  cases x.testBit (d.low+j) <;>simp [mul_neg,mul_one,opp]

variable {mode:Bool} {ι:Type u} {cl:Paint} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {U F:ι→Nat}
abbrev Setup (b:Bench mode ι) (D:ι→Deck):Prop:=Ready b (fun i=>(D i).v)
def Callable (b:Bench mode ι) (D:ι→Deck) (f:ι→Nat→Nat→σ.K):Prop:=
  ∀ {κ:Type u} {c:Bench mode κ} {φ:κ→ι},c.FreeReads b φ →
    ∀ {x j:κ→Nat}, c.FreeWord x → c.FreeWord j →
    c.PolyMoves (fun i=>(D (φ i)).v.k) sc (fun i=>f (φ i) (x i) (j i))
namespace Setup
variable {D:ι→Deck} {b:Bench mode ι}
variable (g:Setup b D)
include g
theorem ed:EdgeFrame.Plan b (fun i=>(D i).e):=plan g (fun i=>(D i).space)
  (fun i=>(D i).labels)
theorem lowM:b.FreeWord (fun i=>(D i).low):=(ed g).ht.add (ed g).hb
theorem rowsM:b.FreeWord (fun i=>(D i).rows):=(ed g).hH.mul g.hq
theorem midM:b.FreeWord (fun i=>(D i).middle):=(lowM g).add (rowsM g)
theorem auxM:b.FreeWord (fun i=>(D i).aux):=(ed g).hH.mul g.ht
theorem widthM:b.FreeWord (fun i=>(D i).width):=(midM g).add (auxM g)
theorem codeM {x i:ι→Nat} (hx:b.FreeWord x) (hi:b.FreeWord i) (fit:∀t,i t<(D t).e.H):
    b.FreeWord (fun t=>(D t).code (x t) (i t)):=by
  have y:=ed g
  have offset:=g.tools.power (hi.mul y.hp) (fun t=>(D t).e.off_le (fit t))
  exact (((hx.div (g.tools.power y.ht (fun t=>(D t).e.tags_le))).residue
    (g.tools.power y.hb (fun t=>(D t).e.bits_le))).div offset).residue y.hA
theorem weightedM {f:ι→Nat→Nat→σ.K} (a:Callable b D f) {x:ι→Nat} (hx:b.FreeWord x):
    b.PolyMoves (fun i=>(D i).v.k) sc (fun i=>(D i).weighted (f i) (x i)):=by
  let k i:=(D i).v.k
  let L i:=(D i).rows
  let E:=FreeReads.scan b L
  have j:=scanIndex (rowsM g)
  have P:Setup (b.scan L) (D ∘ During.i):=g.link E
  have z:=codeM P (hx.transfer E) (j.div P.hq) (fun i=>(D i.i).lane_lt i.hj)
  have w:=a E z (j.residue P.hq)
  have p:=(g.tools.transfer E).power (((lowM g).transfer E).add j)
    (fun i=>le_trans (Nat.add_le_add_left (le_of_lt i.hj) _) (D i.i).mid_k)
  have hit:=bitValue ((hx.transfer E).div p)
  have zero:(b.scan L).PolyMoves (fun i=>k i.i) sc (fun _=>0):=Can.zero
  refine sumScalar (cl:=.scalar) ((rowsM g).grain k) ((Small.self _).mono (fun i=>(D i).row_k)) _
    (((hit.grain (fun i=>k i.i)).dry.branch zero w).congr fun i=>?_)
  cases (x i.i).testBit ((D i.i).low+i.j) <;>simp <;>rfl
end Setup

theorem weighted_short (f:Nat→Nat→σ.K) (x:Nat):
    d.weighted f (Slab.col 0 d.middle x)=d.weighted f x:=by
  apply S_congr
  intro j hj
  have h:d.low+j<d.middle:=Nat.add_lt_add_left hj _
  simp only [weight,Slab.col,Nat.pow_zero,Nat.div_one,d.code_short,Nat.testBit_mod_two_pow,
    decide_eq_true h,Bool.true_and]

namespace Setup
variable {D:ι→Deck} {f:ι→Nat→Nat→σ.K} (g:Setup (antimix mode bank head) D)
include g
theorem weightedPaid (a:Callable (antimix mode bank head) D f):
    Executes mode cl bank (fun i=>2^(D i).v.k) head (fun i=>diag ((D i).weighted (f i)))
      (fun i=>2^(D i).v.k) 0:=by
  let E:=FreeReads.scan (antimix mode bank head) (fun i=>2^(D i).middle)
  have z:Callable _ (D ∘ During.i) (f ∘ During.i):=
    fun H=>a (H.next E)
  have w:=table_paid (cl:=cl) g.tools (.wc 0) (midM g)
    (fun i=>by rw [Nat.zero_add];exact (D i).mid_k) (fun i=>(D i).mid)
    (fun i=>(D i).weighted (f i))
    (weightedM (D:=D ∘ During.i) (g.link E) z
      (scanIndex (g.tools.power (midM g) (fun i=>(D i).mid_k))))
  simp only [weighted_short] at w
  exact w

theorem taggedPaid [Venue.Char0] (a:Callable (antimix mode bank head) D f)
    (child:Child mode cl bank (fun i=>(D i).rows) U F):
    Executes mode cl bank (fun i=>2^(D i).v.k) head (fun i=>(D i).tagged (f i))
      (fun i=>13*2^(D i).v.k+2*(Slab.rows (D i).v.k (D i).rows*U i))
      (fun i=>2*(Slab.rows (D i).v.k (D i).rows*F i)):=by
  have h:=g.tools.hw
  have m:=Binary.aimPaid g.tools (lowM g) (rowsM g) (fun i=>(D i).mid_k)
    (fun i=>le_trans (Nat.le_add_left ..) (D i).mid) child
  have w:=CubeReturn.adPaid h (weightedPaid g a) m
  simp only [obtainRows] at w
  exact w.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)
end Setup

def helper (x i:Nat):=Slab.col (d.middle+i*d.v.t) d.v.t x
def mask (x j:Nat):=d.v.l.masks (d.localRow j) (d.helper x (d.lane j))
def joint (x:Nat):=Hinge.comb (x/2^d.low) (d.mask x) d.rows
def steer (x:Nat):=move d.width (d.joint (x%2^d.width)) x
def input (x j:Nat):=move d.width (d.mask (x%2^d.width) j) (flip x (d.low+j))
def route:Op:=Bare.pull d.steer
def rowLetter (f:Nat→Nat→σ.K):Op:=S (fun j=>
  diag (fun x=>d.weight f x j) * Bare.pull (fun x=>d.input x j)) d.rows

omit σ in
theorem joint_lt (x:Nat):d.joint x<2^d.v.n:=Hinge.combL (fun _ _=>d.v.l.capacity ..) _
omit σ in
theorem offset {i:Nat} (h:i<d.e.H):d.middle+i*d.v.t≤d.v.k:=
  le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_of_lt h)) _)
    (le_trans d.bound (Nat.sub_le ..))

omit σ in
theorem steer_code (x i:Nat):d.code (d.steer x) i=d.code x i:=by
  have h:d.low≤d.width:=le_trans d.low_bound d.middle_bound
  rw [←d.code_mod,←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h),steer,MarkerBits.low,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h),d.code_mod]

omit σ in
theorem joint_toggle (x:Nat) {j:Nat} (hj:j<d.rows):
    d.joint (flip x (d.low+j))=d.joint x ^^^ d.mask x j:=by
  have h:d.mask (flip x (d.low+j))=d.mask x:=by
    funext i
    have z:d.low+j<d.middle+d.lane i*d.v.t:=Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left hj _) (Nat.le_add_right ..)
    unfold mask helper Slab.col
    rw [MarkerBits.top z]
  unfold joint
  rw [h,WeightedAdjacency.flip,Nat.xor_div_two_pow,Nat.pow_add,Nat.mul_div_cancel_left _ (two_pow_pos _)]
  exact MarkerBits.toggle hj _ _

omit σ in
theorem conjugate (x:Nat) {j:Nat} (hj:j<d.rows):
    d.steer (flip (d.steer x) (d.low+j))=d.input x j:=by
  have l:d.low+j<d.width:=Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) d.middle_bound
  have lowFlip (t:Nat):flip t (d.low+j)%2^d.width=flip (t%2^d.width) (d.low+j):=by
    rw [WeightedAdjacency.flip,Nat.xor_mod_two_pow,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) l)]
    rfl
  unfold steer input
  rw [lowFlip,MarkerBits.low,d.joint_toggle _ hj,crossed,MarkerBits.twice]

theorem attach (f:Nat→Nat→σ.K):d.route * d.tagged f * d.route=d.rowLetter f:=by
  rw [tagged,S_lmul,S_mul,rowLetter]
  refine S_congr fun j hj=>Op.point fun u x=>?_
  simp only [route,Op.mul_apply,Match.flip,diag_apply,Bare.pull,weight,d.steer_code,d.conjugate x hj]

namespace Setup
section
variable {D:ι→Deck} {b:Bench mode ι} (g:Setup b D)
include g
theorem jointM {x:ι→Nat} (hx:b.FreeWord x):
    b.PolyMoves (fun i=>(D i).v.k) w (fun i=>(D i).joint (x i)):=by
  let E:=FreeReads.scan b (fun i=>(D i).rows)
  have P:Setup _ (D ∘ During.i):=g.link E
  have j:=scanIndex (rowsM g)
  have lo:=g.tools.power (lowM g) (fun i=>le_trans (D i).low_bound (D i).mid_k)
  have span:=P.tools.power P.ht (fun i=>(D i.i).v.tk)
  have a:=P.tools.power ((midM P).add ((j.div P.hq).mul P.ht))
    (fun i=>(D i.i).offset ((D i.i).lane_lt i.hj))
  have q:=((hx.transfer E).div a).residue span
  have m:=masksM P.tools (P.hp.grain _) (P.ha.grain _) (P.hq.grain _) (P.hn.grain _)
    (q.grain _) ((j.residue P.hq).grain _)
    (fun i=>(D i.i).v.nk) (fun i=>(D i.i).v.mK) (fun i=>(D i.i).v.ak)
    (fun i=>(D i.i).v.digits) (fun i=>(D i.i).v.large)
    (fun i=>(D i.i).v.hq) (fun i=>(D i.i).v.tk)
  exact (ed g).kit.comb (W:=fun i=>(D i).mask (x i)) (rowsM g) (hx.div lo)
    (fun i=>(D i).row_k)
    (fun i _ _=>lt_of_lt_of_le ((D i).v.l.capacity ..) (pow_le_pow_right (by decide) (D i).v.nk))
    m.dry
end

section
variable {D:ι→Deck} (g:Setup (antimix mode bank head) D)
include g
theorem routePaid :
    Executes mode cl bank (fun i=>2^(D i).v.k) head (fun i=>(D i).route)
      (fun i=>2^(D i).v.k) 0:=by
  let b:=antimix mode bank head
  let T i:=2^(D i).width
  let M i:=(D i).joint
  have ht:b.FreeWord T:=g.tools.power (widthM g) (fun i=>le_trans (D i).bound (Nat.sub_le ..))
  exact EdgeFrame.tableShift (t:=fun i=>(D i).width) (ed g).kit M
    (fun i x=>M i (x%T i)) ht (fun i=>(D i).bound)
    (jointM (D:=D ∘ During.i) (g.link (FreeReads.scan b T)) (scanIndex ht))
    (fun _ _=>rfl) (fun i _=>lt_of_lt_of_le
      (CubeReturn.fits _ ((D i).joint_lt _)) (pow_le_pow_right (by decide) (D i).full))

theorem rowPaid [Venue.Char0] {f:ι→Nat→Nat→σ.K} (a:Callable (antimix mode bank head) D f)
    (child:Child mode cl bank (fun i=>(D i).rows) U F):
    Executes mode cl bank (fun i=>2^(D i).v.k) head (fun i=>(D i).rowLetter (f i))
      (fun i=>15*2^(D i).v.k+2*(Slab.rows (D i).v.k (D i).rows*U i))
      (fun i=>2*(Slab.rows (D i).v.k (D i).rows*F i)):=by
  have h:=routePaid (cl:=cl) g
  have w:=Bare.chain (Bare.chain h (taggedPaid g a child)) h
  simp only [attach] at w
  exact w.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)
end
end Setup
end
end Deck
end Pro8.CounterSupport.Batch
end

namespace Pro8.CounterSupport.Batch
section
open Nat (mul_le_mul_left mul_le_mul_right le_trans)
-- SevenCharge
/- Numerical integration of the nested brackets, all six occupied
   batches and the local charges for placement. An arbitrary fixed number
   of further full-array passes can be included in the multiplier. -/
def deck7 {u n:Nat} (ha:44≤scale u) (fit:n+widthCap (scale u)≤u):Deck:=
  ⟨node ha fit,le_trans (batch ha fit) (by
    change 2^(27+9*scale u)≤u/2
    apply (Nat.le_div_iff_mul_le (by decide:0<2)).mpr
    rw [←Nat.pow_succ]
    exact le_trans (pow_le_pow_right (by decide) (by omega)) (span ha).1),
    by
      change controls (node ha fit)+n≤u
      have:=batch ha fit;omega,
    by
      change u≤(u-n)^2
      apply le_trans _ (Nat.pow_le_pow_left (by omega:widthCap (scale u)≤u-n) 2)
      rw [widthCap,←Nat.pow_mul]
      exact le_trans (Nat.le_of_lt (span ha).2) (pow_le_pow_right (by decide) (by omega)),
    count (scale u)⟩

theorem sevenThin {ι:Type u} {k n:ι→Nat} (ha:∀i,44≤scale (k i)) (fit:∀i,n i+widthCap (scale (k i))≤k i):
    ∀d:Nat,∃C:Nat,∀i,d*(deck7 (ha i) (fit i)).e.bits≤k i+C:=by
  intro d
  refine ⟨d^2,?_⟩
  intro i
  let v:=(deck7 (ha i) (fit i)).e
  by_cases e:d≤v.bits
  · apply le_trans (Nat.mul_le_mul_right v.bits e)
    have l:v.bits≤v.H*v.H:=mul_le_mul_left _ (show v.p≤v.H by
      have a:=Nat.lt_two_pow_self (n:=v.p-1);unfold EdgeFrame.H;omega)
    apply le_trans (Nat.mul_le_mul l l)
    apply le_trans _ (le_trans (span (ha i)).1 (Nat.le_add_right ..))
    change 2^(2*scale (k i)+7)*2^(2*scale (k i)+7)*(2^(2*scale (k i)+7)*2^(2*scale (k i)+7))≤_
    rw [←Nat.pow_add,←Nat.pow_add]
    exact pow_le_pow_right (by decide) (by have:=ha i;omega)
  rw [Nat.pow_two]
  exact le_trans (mul_le_mul_left d (by omega:v.bits≤d)) (Nat.le_add_left ..)

def charged (d:Deck) (p t r z:Nat):Nat:=
  8385*p*2^d.v.k + 18*(Slab.rows d.v.k d.e.tags*t) +
    48*(Slab.rows d.v.k d.rows*r) + 1120*(Slab.rows d.v.k d.aux*z)

theorem rowsBound {k n x U:Nat} (h:n≤k) (b:U≤2^n*x):Slab.rows k n*U≤2^k*x:=by
  apply le_trans (mul_le_mul_left _ b)
  unfold Slab.rows
  rw [←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel h]
  exact Nat.le_refl _
end

section
open Nat (le_trans mul_le_mul_left mul_le_mul_right)
-- PerEntry
def rate128 (n:Nat):Nat:=(len n)^128

def rate46 (n:Nat):Nat:=(grade n)^46

theorem contract46 {x y:Nat} (h:11*grade x ≤ 9*grade y):
    10100*rate46 x≤rate46 y:=by
  have w:=Nat.pow_le_pow_left h 46
  rw [Nat.mul_pow,Nat.mul_pow] at w
  have c:9^46*10100≤11^46:=by decide
  apply Nat.le_of_mul_le_mul_left _ (by decide:0<9^46)
  rw [←Nat.mul_assoc]
  exact le_trans (mul_le_mul_right _ c) w

theorem entry46 {u n:Nat} (ha:44≤scale u) (fit:n+widthCap (scale u)≤u):
    let d:=deck7 ha fit
    let fits (s:Nat):=s<u ∧ 10100*rate46 s≤rate46 u
    fits d.e.tags ∧ fits d.rows ∧ fits d.aux ∧ fits (widthCap (scale u)):=by
  intro d fits
  have cap:widthCap (scale u)<u:=Nat.lt_of_lt_of_le
    (Nat.pow_lt_pow_right (by decide:1<2) (by omega:27+9*scale u<11*scale u)) (span ha).1
  have w:d.e.tags+d.e.bits+d.rows+d.aux≤widthCap (scale u):=
    le_trans (Nat.le_of_eq d.total) (batch ha fit)
  have cut {s:Nat} (e:s≤widthCap (scale u)):fits s:=
    ⟨Nat.lt_of_le_of_lt e cap,contract46 (shorter ha (span ha).1 e)⟩
  exact ⟨cut (by omega),cut (by omega),cut (by omega),cut (le_refl _)⟩
end
end Pro8.CounterSupport.Batch

namespace Pro9.B10.Q64.Fixed.Direct3
-- StatusDensity
/-- Split the status word into 32 blocks. With twice as many
    codes as lanes, each block loses a factor of at most 63/61. -/
theorem status_density {p:Nat} (large:7≤p) :
    let A:=2^p
    let H:=2^(p-1)
    A^H ≤ 6*H*(A-2)^(H-1) := by
  intro A H
  let n:=2^(p-6)
  have big:128≤A:=Nat.pow_le_pow_right (by decide:0<2) large
  have hn:A=n*64:=by
    change 2^p=2^(p-6)*2^6
    rw [←Nat.pow_add,Nat.sub_add_cancel (by omega)]
  have hm:H=n*32:=by
    change 2^(p-1)=2^(p-6)*2^5
    rw [←Nat.pow_add,show p-6+5=p-1 by omega]
  have t:=Tight.binomial (A-2) 2 n
  rw [Nat.sub_add_cancel (by omega),←Nat.mul_assoc n] at t
  have w:61*(A-2)+63*(n*2)≤63*(A-2):=by omega
  have q:=Nat.mul_le_mul_right (A^n) w
  rw [Nat.add_mul, Nat.mul_assoc 61, Nat.mul_assoc 63, Nat.mul_assoc 63] at q
  have m:61*A^n≤63*(A-2)^n:=by
    apply Nat.le_of_mul_le_mul_left _ (show 0<A-2 by omega)
    rw [Nat.mul_left_comm (A-2), Nat.mul_left_comm (A-2) 63]
    omega
  have a:=Nat.pow_le_pow_left m 32
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul A n,←Nat.pow_mul (A-2) n,←hm] at a
  apply Nat.le_trans (m:=3*(A-2)^H)
  · apply Nat.le_of_mul_le_mul_left _ (show 0<61^32 by decide)
    rw [←Nat.mul_assoc (61^32)]
    exact Nat.le_trans a (Nat.mul_le_mul_right _ (by decide))
  rw [show (A-2)^H=(A-2)*(A-2)^(H-1) by
    rw [←Nat.pow_succ',Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)], ←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)
end Pro9.B10.Q64.Fixed.Direct3

section
open OAI.PowerSaving RAM
namespace Pro8.CounterSupport.Batch.EdgeFrame
open GrayMask
-- StatusCount
variable (v:EdgeFrame)
private theorem laneStep (out:Bool) (x i n:Nat) (hi:i<v.A) :
    Bill.total (v.entry out (x*v.A+i)) (n+1) =
    (if i = bit out then 1 else 0) + Bill.total (v.entry out x) n := by
  have low:v.status (x*v.A+i) 0=i:=by
    simp [status,offset,Nat.mod_eq_of_lt hi]
  have rest (j:Nat):v.status (x*v.A+i) (1+j)=v.status x j:=by
    unfold status offset
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, ←Nat.div_div_eq_div_mul]
    change (x*v.A+i)/v.A/2^(j*v.p)%v.A=_
    rw [Nat.add_comm (x*v.A),Nat.add_mul_div_right _ _ (show 0<v.A from Nat.two_pow_pos _),Nat.div_eq_of_lt hi,Nat.zero_add]
  have h:v.entry out (x*v.A+i) 0 = if i = bit out then 1 else 0:=by
    rw [entry,low];by_cases e:i=bit out <;> simp [e] <;> rfl
  rw [Nat.add_comm n 1, Bill.total,Ranges.cat,←h]
  simp only [Ranges.step,Ranges.first,Nat.zero_add]
  exact congrArg (_+·) (Bill.congr_total fun j _=>by rw [entry,rest];rfl)

private def statuses (n z x:Nat) : Nat :=
  if Bill.total (v.entry false x) n = z ∧ Bill.total (v.entry true x) n = 0 then 1 else 0
private theorem rowCount (n x z:Nat) :
    Bill.total (fun i=>v.statuses (n+1) z (x*v.A+i)) v.A =
    (if z=0 then 0 else v.statuses n (z-1) x) + v.statuses n z x*(v.A-2) := by
  let f (i:Nat):=v.statuses (n+1) z (x*v.A+i)
  have big:128≤v.A:=Nat.pow_le_pow_right (by decide:0<2) v.large
  have start:f 0=(if z=0 then 0 else v.statuses n (z-1) x):=by
    unfold f statuses
    rw [v.laneStep _ _ _ _ (by omega),v.laneStep _ _ _ _ (by omega)]
    change (if 1 + Bill.total (v.entry false x) n = z ∧ 0+Bill.total (v.entry true x) n = 0 then 1 else 0) = _
    by_cases e:z=0
    · simp [e]
    rw [ite_eq_right e]
    split <;> split <;> omega
  have stop:f 1=0:=by
    unfold f statuses
    rw [v.laneStep _ _ _ _ (by omega),v.laneStep _ _ _ _ (by omega)]
    simp [bit]
  have other (i:Nat) (l:i<v.A-2):f (2+i)=v.statuses n z x:=by
    unfold f statuses
    rw [v.laneStep _ _ _ _ (by omega),v.laneStep _ _ _ _ (by omega)]
    simp [bit,show 2+i≠1 by omega]
  have p:Bill.total (fun i=>f (2+i)) (v.A-2)=(v.A-2)*v.statuses n z x :=
    (Bill.congr_total other).trans (Bill.constant ..)
  change Bill.total f v.A=_
  rw [show v.A=2+(v.A-2) by omega, Bill.total,Ranges.cat]
  change 0+f 0+f 1+Bill.total (fun i=>f (2+i)) (v.A-2)=_
  rw [start,stop,p,Nat.zero_add,Nat.add_zero,Nat.mul_comm,Nat.add_sub_cancel_left]

private theorem count (n:Nat) :
    Bill.total (v.statuses n 0) (v.A^n)=(v.A-2)^n ∧
    Bill.total (v.statuses n 1) (v.A^n)=n*(v.A-2)^(n-1) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have group (z:Nat):Bill.total (v.statuses (n+1) z) (v.A^(n+1))=
        Bill.total (fun x=>if z=0 then 0 else v.statuses n (z-1) x) (v.A^n)
          + Bill.total (v.statuses n z) (v.A^n)*(v.A-2):=by
      rw [Nat.pow_succ v.A, ←Bill.total_mul,←Bill.add_total]
      refine Eq.trans (Ranges.blocks (e:=0) (m:=(·+·)) _ _ _) ?_
      exact Bill.congr_total fun i _=>v.rowCount n i z
    constructor
    · rw [group];simp [ih.1,Nat.pow_succ]
    rw [group,ih.2]
    simp only [show (1:Nat)≠0 by decide, ite_false, Nat.sub_self, ih.1, Nat.add_sub_cancel]
    cases n with
    | zero => simp
    | succ n =>
      rw [Nat.add_sub_cancel, Nat.mul_assoc,←Nat.pow_succ, Nat.succ_mul (n+1)]
      exact Nat.add_comm ..

theorem statusCount :
    Rank.before (fun s=>decide (v.tally false s=1 ∧ v.tally true s=0)) (2^v.bits) =
      v.H*(v.A-2)^(v.H-1) := by
  rw [bits,Nat.mul_comm, Nat.pow_mul]
  refine Eq.trans ?_ (v.count v.H).2
  refine Bill.congr_total fun x _=>?_
  unfold statuses
  change (if decide (v.tally false x=1 ∧ v.tally true x=0) then 1 else 0) = if v.tally false x=1 ∧ v.tally true x=0 then 1 else 0
  by_cases h:v.tally false x=1 ∧ v.tally true x=0 <;> simp [h]

theorem statusCover :
    2^v.bits≤6*Rank.before (fun s=>decide (v.tally false s=1 ∧ v.tally true s=0)) (2^v.bits) := by
  rw [v.statusCount, bits,Nat.mul_comm v.H v.p, Nat.pow_mul, ←Nat.mul_assoc]
  exact Pro9.B10.Q64.Fixed.Direct3.status_density v.large
end Pro8.CounterSupport.Batch.EdgeFrame
end

section
open OAI.PowerSaving.RAM Ty Bench
namespace Pro8.CounterSupport.Batch.EdgeFrame
open GrayMask GrayBank Bare
set_option maxHeartbeats 900000
-- StatusRank
/- Occupied status-rank RAM tables for the seven-digit copy layout.
   As in the Flag Lot of Native2, all addresses above the table are
   independent rows. The polynomial setup cost is charged below. -/
def active (v:EdgeFrame) (x:Nat):Bool:=decide (v.tally false x=1 ∧ v.tally true x=0)
def card (v:EdgeFrame):Nat:=Rank.before v.active (2^v.bits)
/- On admissible addresses this is the unique selected copy. Elsewhere a bounded
   arbitrary copy suffices, since these addresses are never read back. -/
def anchor (v:EdgeFrame) (s:Nat):Nat:=Bill.total (fun i=>i*v.entry false s i) v.H%v.H
theorem anchor_lt (v:EdgeFrame) (s:Nat):v.anchor s<v.H:=Nat.mod_lt _ (two_pow_pos _)
def lim (v:EdgeFrame):Nat:=v.k+2^v.bits
theorem cardPos (v:EdgeFrame):0<v.card:=by
  have h:=v.statusCover
  change 2^v.bits≤6*v.card at h
  have:=two_pow_pos v.bits
  omega
noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {V:ι→EdgeFrame}
namespace Plan
variable {x j:ι→Nat} (g:Plan b V)
include g

theorem anchorM (hx:b.FreeWord x) :
    b.WordIn (fun i=>(V i).lim) (fun i=>(V i).anchor (x i)):=by
  let k i:=(V i).k
  let E:=FreeReads.scan b (fun i=>(V i).H)
  let G:=g.link E
  have j:=scanIndex g.hH
  have p:=G.tools.power (j.mul G.hp) (fun i=>(V i.i).off_le i.hj)
  have read:=((hx.transfer E).div p).residue G.hA
  have t:=sumWord (g.hH.grain k) ((Small.self k).mono (fun i=>(V i).count_le))
    (fun i r=>r*(V i).entry false (x i) r) ((j.mul (sameM read (.wc 0))).grain _)
  have y:=t.residue (g.hH.grain k)
  exact ⟨PolyCan.weaken y.dry (Small.self _) ((Small.self _).mono fun _=>Nat.le_add_right ..),y.small⟩

theorem keepM (hx:b.FreeWord x) :
    b.WordIn (fun i=>(V i).lim) (fun i=>bit ((V i).active (x i))):=by
  have f:=bothM (sameM (g.tallyM false hx) (.wc 1)) (sameM (g.tallyM true hx) (.wc 0))
  refine WordIn.congr ⟨PolyCan.weaken f.dry (Small.self _) ((Small.self _).mono fun _=>Nat.le_add_right ..),f.small⟩ ?_
  intro i; simp [active]
end Plan
end

def Thin {ι:Type u} (V:ι→EdgeFrame):Prop:=∀d:Nat,∃C:Nat,∀i,d*(V i).bits≤(V i).k+C

theorem twoBits (v:EdgeFrame): 2≤v.bits:=
  le_trans (show 2≤v.p by have:=v.large;omega) (Nat.le_mul_of_pos_left _ (two_pow_pos _))
end Pro8.CounterSupport.Batch.EdgeFrame
end
