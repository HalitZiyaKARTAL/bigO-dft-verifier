prelude
import Submission.HalitZiyaKARTAL_21_OuterGridsAndCubeRouting




section
universe u

namespace Pro8.CounterSupport.Batch
open JointSelector Bare ChargedChart MixedLifts GrayBank GrayMask MarkerBits

section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing Ty Bench
open Venue hiding cat start
section
open Nat (le_trans le_of_lt le_refl pow_le_pow_right two_pow_pos)
namespace EdgeFrame
set_option maxHeartbeats 1000000
section

open Bare
namespace Catalog
variable {m:Nat} {mask:Bool}
section
variable (v:Catalog mask)
def field (x:Nat):=Slab.col v.tags v.bits x
def putStatus (x t:Nat):Nat:=Shear.update v.tags (v.field x ^^^ t) x
def group (x:Nat):Nat:=v.field x/v.card
def seat (x:Nat):Nat:=Rank.seek v.active (2^v.bits) (v.field x%v.card)
def serial (j x:Nat):Nat:=Rank.before v.active (v.field x)+v.card*j
def encode (x:Nat):Nat:=v.putStatus x (v.seat x)
def decode (j x:Nat):Nat:=v.putStatus x (v.serial j x%2^v.bits)
def keep (j x:Nat):Bool:=v.active (v.field x) && decide (v.serial j x<2^v.bits)

theorem field_lt (x:Nat):v.field x<2^v.bits:=Nat.mod_lt _ (two_pow_pos _)
theorem put_lt {x t:Nat} (hx:x<2^v.k) (ht:t<2^v.bits):v.putStatus x t<2^v.k:=
  Shear.change_lt hx (Nat.xor_lt_two_pow (v.field_lt x) ht) v.fit

theorem put_field (x:Nat) {t:Nat} (ht:t<2^v.bits):v.field (v.putStatus x t)=t:=by
  change Shear.field v.bits v.tags (v.putStatus x t)=t
  rw [putStatus,Shear.change_here (Nat.xor_lt_two_pow (v.field_lt x) ht)]
  change v.field x ^^^ (v.field x ^^^ t)=t
  rw [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem group_lt (limit:2^v.bits≤(m+1)*v.card) (x:Nat):v.group x<m+1:=
  (Nat.div_lt_iff_lt_mul v.cardPos).mpr (Nat.lt_of_lt_of_le (v.field_lt x) limit)

theorem seat_lt (x:Nat):v.seat x<2^v.bits:=Rank.seek_lt _ (two_pow_pos _) _

theorem hit (x:Nat):
    v.active (v.field (v.encode x))=true ∧
    v.serial (v.group x) (v.encode x)=v.field x ∧
    v.decode (v.group x) (v.encode x)=x:=by
  obtain ⟨y,hy,on,rank⟩:=Rank.reached (show v.field x%v.card<v.card from Nat.mod_lt _ v.cardPos)
  have e:v.seat x=y:=by unfold seat;rw [←rank,Rank.recover hy on]
  have u:v.field (v.encode x)=y:=(v.put_field x (v.seat_lt x)).trans e
  have t:v.serial (v.group x) (v.encode x)=v.field x:=by
    rw [serial,u,rank,group,Nat.mod_add_div]
  refine ⟨u.symm ▸ on,t,?_⟩
  rw [decode,t,Nat.mod_eq_of_lt (v.field_lt x),putStatus,u,encode,putStatus,e,Nat.xor_comm y,
    Shear.change_twice]

noncomputable section
variable [σ:Venue]
def pack (j:Nat):Op:=
  if mask then diag (fun x=>if v.keep j x then 1 else 0)*Bare.pull (v.decode j)
  else Bare.pull (v.decode j)
def unpack (j:Nat):Op:=diag (fun x=>if v.group x=j then 1 else 0)*Bare.pull v.encode

theorem roundTrip (j:Nat) (f:Line) (x:Nat):
    v.unpack j (v.pack j f) x=(if v.group x=j then 1 else 0)*f x:=by
  by_cases e:v.group x=j
  · subst j
    obtain ⟨act,s,h⟩:=v.hit x
    have y:v.keep (v.group x) (v.encode x)=true:=by
      rw [keep,act,s];simp [v.field_lt x]
    cases mask <;> simp only [Bool.false_eq_true,ite_false,pack,unpack,Op.mul_apply,diag_apply,Bare.pull,y,h,ite_true,one_mul]
  simp only [unpack,Op.mul_apply,diag_apply,e,ite_false,zero_mul]

def CorrectOnActive (m:Nat) (A B:Op):Prop:=
  ∀j<m+1, ∀ f:Line,∀x:Nat,v.active (v.field x)=true→A (v.pack j f) x=v.pack j (B f) x

theorem recover {A B:Op} (limit:2^v.bits≤(m+1)*v.card) (ok:v.CorrectOnActive m A B):
    S (fun j=>v.unpack j*(A*v.pack j)) (m+1)=B:=by
  refine Op.point fun f x=>?_
  rw [Op.sum_apply,S_pick (v.group_lt limit x)]
  · have p:=v.roundTrip (v.group x) (B f) x
    simp only [unpack,Op.mul_apply,diag_apply,Bare.pull,ite_true,one_mul] at p ⊢
    exact (ok _ (v.group_lt limit x) f _ (v.hit x).1).trans p
  intro j _ ne
  simp only [unpack,Op.mul_apply,diag_apply,Ne.symm ne,ite_false,zero_mul]

end
end
noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {V:ι→Catalog mask}
namespace Book
variable {x j:ι→Nat} (g:Book b V)
include g

theorem fieldM (hx:b.FreeWord x):b.FreeWord (fun i=>(V i).field (x i)):=
  g.kit.read g.hb g.ht (fun i=>(V i).bits_le) (fun i=>(V i).tags_le) hx

theorem putM (hx:b.FreeWord x) (hj:b.FreeWord j)
    (l:∀i,x i<2^(V i).k) (r:∀i,j i<2^(V i).bits):
    b.FreeWord (fun i=>(V i).putStatus (x i) (j i)):=by
  have hi i:=pow_le_pow_right (by decide:0<2) (V i).bits_le
  have y:=g.kit.xor (g.fieldM hx) hj
    (fun i=>Nat.lt_of_lt_of_le ((V i).field_lt (x i)) (hi i))
    (fun i=>Nat.lt_of_lt_of_le (r i) (hi i))
  exact g.kit.xor hx (y.mul (g.tools.power g.ht (fun i=>(V i).tags_le))) l
    (fun i=>Shear.mask_below (Nat.xor_lt_two_pow ((V i).field_lt (x i)) (r i)) (V i).fit)

theorem encodeM (hx:b.FreeWord x) (l:∀i,x i<2^(V i).k):
    b.FreeWord (fun i=>(V i).encode (x i)):=
  g.putM hx (g.seekM (g.fieldM hx)) l (fun i=>(V i).seat_lt _)

theorem serialM (hx:b.FreeWord x) (hj:b.FreeWord j):
    b.FreeWord (fun i=>(V i).serial (j i) (x i)):=
  (g.rankM (g.fieldM hx) (fun i=>(V i).field_lt _)).add (g.card.mul hj)

theorem decodeM (hx:b.FreeWord x) (hj:b.FreeWord j) (l:∀i,x i<2^(V i).k):
    b.FreeWord (fun i=>(V i).decode (j i) (x i)):=
  g.putM hx ((g.serialM hx hj).residue g.sizeM) l (fun _=>Nat.mod_lt _ (two_pow_pos _))

theorem keepM (a:mask=true) (hx:b.FreeWord x) (hj:b.FreeWord j):
    b.FreeWord (fun i=>bit ((V i).keep (j i) (x i))):=by
  have j:=g.maskM a (g.fieldM hx) (fun i=>(V i).field_lt _)
  have test:=((g.serialM hx hj).cmp g.sizeM)
  exact bothM j (test.congr (y:=fun i=>bit (decide ((V i).serial _ _<2^(V i).bits)))
    fun i=>by simp [bit])
end Book

namespace Plan
variable {cl:Paint} {r:Port} {bank:Bank r ι} {hdr:Ty} {head:ι→hdr.Cell}
    {j:ι→Nat} (g:Plan (antimix mode bank head) V) (thin:Thin V)
include g thin
theorem statusRoute (pos:ι→Nat→Nat) (on:ι→Nat→Bool)
    (bound:∀i x,x<2^(V i).k→pos i x<2^(V i).k)
    (read:∀{κ:Type u}{d:Bench mode κ}{φ:κ→ι}{x:κ→Nat},d.FreeReads (antimix mode bank head) φ →
      Book d (V ∘ φ)→d.FreeWord x→(∀i,x i<2^(V (φ i)).k)→
      d.FreeWord (fun i=>pos (φ i) (x i)) ∧ d.FreeWord (fun i=>bit (on (φ i) (x i)))):
    Executes mode cl bank (fun i=>2^(V i).k) head
      (fun i=>diag (fun x=>if on i x then 1 else 0)*Bare.pull (pos i))
      (fun i=>2^(V i).k) 0:=by
  let N i:=2^(V i).k
  let K:=bank.comap (Prod.fst:ι×Line→ι)
  let src (t:ι×Line):=(head t.1,Tape.tab (N t.1) t.2)
  let b:=antimix mode K (s:=Ty.p hdr (ary cl)) src
  let n (t:ι×Line):=N t.1
  have E:b.FreeReads (antimix mode bank head) Prod.fst:=⟨Can.first,Small.self _⟩
  have a:b.Now (ary cl) (fun i=>Tape.tab (n i) i.2):=Can.second
  have z:Thin (V ∘ (Prod.fst:ι×Line→ι)):=fun d=>by
    obtain ⟨C,h⟩:=thin d
    exact ⟨C,fun i=>h i.1⟩
  refine Able.of_can ((g.link E).book (t:=ary cl) z ?_)
  intro d H T
  let F:=FreeReads.scan d n
  have h:=((g.tools.hw.reindex Prod.fst).trans E.covers).trans H.covers
  have w:d.FreeWord n:=⟨(Can.len (a.transfer H) h).toPoly _,h⟩
  refine arrayNow (t:=c cl) w _ ?_
  have q:=read (F.next (H.next E)) (T.link F) (scanIndex w) (fun i=>i.hj)
  have y:=Can.pick (t:=c cl) (n:=fun i:During n=>n i.i) (fun i=>i.i.2)
    ((a.transfer H).transfer F) q.1.toMoves (fun i=>bound _ _ i.hj)
  have p:(d.scan n).Now sc (fun i=>if on i.i.1 i.j then 1 else 0):=by
    refine (q.2.toMoves.branch Can.zero Can.one).congr fun i=>?_
    cases h:on i.i.1 i.j <;>simp [bit,h]
  exact p.mul y

theorem packPaid (hj:(antimix mode bank head).FreeWord j):
    Executes mode cl bank (fun i=>2^(V i).k) head (fun i=>(V i).pack (j i))
      (fun i=>2^(V i).k) 0:=by
  cases mask
  · have y:=g.statusRoute (cl:=cl) thin (fun i=>(V i).decode (j i)) (fun _ _=>true)
      (fun i x hx=>(V i).put_lt hx (Nat.mod_lt _ (two_pow_pos _)))
      (fun E T h l=>⟨T.decodeM h (hj.transfer E) l,.wc 1⟩)
    simpa only [pack,Bool.false_eq_true,ite_false,ite_true,diag_one,one_mul] using y
  · refine g.statusRoute thin (fun i=>(V i).decode (j i)) (fun i=>(V i).keep (j i))
      (fun i x hx=>(V i).put_lt hx (Nat.mod_lt _ (two_pow_pos _))) ?_
    exact fun E T h l=>⟨T.decodeM h (hj.transfer E) l,T.keepM rfl h (hj.transfer E)⟩

theorem unpackPaid (hj:(antimix mode bank head).FreeWord j):
    Executes mode cl bank (fun i=>2^(V i).k) head (fun i=>(V i).unpack (j i))
      (fun i=>2^(V i).k) 0:=by
  have y:=g.statusRoute (cl:=cl) thin (fun i=>(V i).encode) (fun i x=>decide ((V i).group x=j i))
      (fun i x hx=>(V i).put_lt hx ((V i).seat_lt x)) (fun E T h l=>
      ⟨T.encodeM h l,sameM ((T.fieldM h).div T.card) (hj.transfer E)⟩)
  simpa only [unpack,decide_eq_true_eq] using y

variable {A B:ι→Op} {U F:ι→Nat}
theorem cover (limit:∀i,2^(V i).bits≤(m+1)*(V i).card) (run:Executes mode cl bank (fun i=>2^(V i).k) head A U F)
    (correct:∀i,(V i).CorrectOnActive m (A i) (B i)):
    Executes mode cl bank (fun i=>2^(V i).k) head B
      (fun i=>(m+1)*(U i+3*2^(V i).k)) (fun i=>(m+1)*F i):=by
  let N i:=2^(V i).k
  let Z i n:=(V i).unpack n*(A i*(V i).pack n)
  have body (n:Nat):Executes mode cl bank N head (fun i=>Z i n) (fun i=>U i+2*N i) F:=by
    have r:=Bare.chain (g.unpackPaid (cl:=cl) thin (.wc n)) (Bare.chain run (g.packPaid thin (.wc n)))
    exact r.mono (fun _=>by dsimp [N];omega) (fun _=>by dsimp;omega)
  have all (n:Nat):Executes mode cl bank N head (fun i=>S (Z i) (n+1))
      (fun i=>(n+1)*(U i+3*N i)) (fun i=>(n+1)*F i):=by
    induction n with
    | zero =>
      simp only [Venue.next,Venue.start,plus_zero,Nat.zero_add,Nat.one_mul]
      exact (body 0).mono (fun _=>by dsimp;omega) (fun _=>le_refl _)
    | succ n ih =>
      simp only [Venue.next _ (n+1)]
      exact (PathPaid.plus g.tools.hw ih (body (n+1))).mono
        (fun _=>by dsimp [N];rw [Nat.succ_mul (n+1)];omega)
        (fun _=>by dsimp;rw [Nat.succ_mul (n+1)];exact le_refl _)
  have final:=all m
  have eq:(fun i=>S (Z i) (m+1))=B:=funext fun i=>(V i).recover (limit i) (correct i)
  rw [eq] at final
  exact final
end Plan
end
end Catalog

def layout (v:EdgeFrame):Catalog false:=
  ⟨v.k,v.bits,v.tags,v.active,v.anchor,v.fit,v.twoBits,v.cardPos,by simp⟩

variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {V:ι→EdgeFrame}
theorem Plan.catalog (g:Plan b V):Catalog.Plan b (layout ∘ V):=
  ⟨g.tools,g.hb,g.ht,fun e x=>⟨(g.link e).keepM x,(g.link e).anchorM x⟩⟩
abbrev Book (b:Bench mode ι) (s:ι→EdgeFrame):=Catalog.Book b (layout ∘ s)
end

section
variable (v:EdgeFrame)

noncomputable section
variable [σ:Venue]


theorem correct_cube {A:Op} {u n:Nat} (h:v.tags+v.bits≤u)
    (ok:∀f:Line,∀x:Nat,v.active (v.field x)=true→A f x=Binary.cube u n f x):
    v.layout.CorrectOnActive 5 A (Binary.cube u n):=by
  intro j _ f x hx
  rw [ok _ x hx]
  change Binary.cube u n (fun y=>f (v.layout.decode j y)) x=
    Binary.cube u n f (v.layout.decode j x)
  simp only [Binary.cube,Op.sum_apply]
  refine S_congr fun i _=>congrArg f ?_
  have e:v.layout.field (WeightedAdjacency.flip x (u+i))=v.layout.field x:=
    v.field_flip x _ (le_trans h (Nat.le_add_right ..))
  change v.layout.decode j (WeightedAdjacency.flip x (u+i))=
    WeightedAdjacency.flip (v.layout.decode j x) (u+i)
  unfold Catalog.decode Catalog.putStatus Catalog.serial
  rw [e,flip_update,flip_update,Shear.change_commute]

namespace Plan
variable {mode:Bool} {ι:Type u} {V:ι→EdgeFrame} {cl:Paint} {r:Port} {bank:Bank r ι}
    {hdr:Ty} {head:ι→hdr.Cell} {A:ι→Op} {U F o n:ι→Nat}

theorem coverCube (g:Plan (antimix mode bank head) V) (thin:Thin V)
    (run:Executes mode cl bank (fun i=>2^(V i).k) head A U F)
    (h:∀i,(V i).tags+(V i).bits≤o i)
    (correct:∀i,∀f:Line,∀x:Nat,(V i).active ((V i).field x)=true→A i f x=Binary.cube (o i) (n i) f x):
    Executes mode cl bank (fun i=>2^(V i).k) head (fun i=>Binary.cube (o i) (n i))
      (fun i=>6*(U i+3*2^(V i).k)) (fun i=>6*F i):=
  g.catalog.cover (m:=5) thin (fun i=>(V i).statusCover) run (fun i=>(V i).correct_cube (h i) (correct i))

end Plan
end


def chosen (x:Nat):Nat:=v.anchor (v.field x)
def checkIn (x i:Nat):Nat:=Shear.update v.tags (2^v.offset i) x
def landing (x:Nat):Nat:=v.checkIn x (v.chosen x)

theorem chosen_lt (x:Nat):v.chosen x<v.H:=v.anchor_lt _

theorem selected {s:Nat} (h:v.active s=true):
    v.status s (v.anchor s)=0 ∧
    (∀i<v.H,i≠v.anchor s→v.status s i≠0) ∧
    (∀i<v.H,v.status s i≠1):=by
  obtain ⟨start,stop⟩:=of_decide_eq_true h
  let use i:=decide (v.status s i=0)
  let done i:=decide (v.status s i=1)
  change Rank.before use v.H=1 at start
  change Rank.before done v.H=0 at stop
  obtain ⟨j,hj,e,q⟩:=Rank.reached (show 0<Rank.before use v.H by omega)
  have unique (i:Nat) (hi:i<v.H) (hn:i≠j):v.status s i≠0:=by
    intro yes
    have on:use i=true:=decide_eq_true yes
    have w:=Rank.lt hi on
    exact hn (Rank.unique on e (by omega))
  have eq:v.anchor s=j:=by
    rw [anchor,Bill.total,Ranges.pick hj]
    · simp only [entry,show bit false=0 from rfl,show decide (v.status s j=0)=true from e]
      simp [bit,Nat.mod_eq_of_lt hj]
    intro i hi ne
    simp [entry,bit,unique i hi ne]
  rw [eq]
  refine ⟨of_decide_eq_true e,unique,?_⟩
  intro i hi bad
  have w:=Rank.lt hi (show done i=true from decide_eq_true bad)
  omega

theorem offset_lt {i:Nat} (hi:i<v.H):v.offset i<v.bits:=by
  have:=v.next hi
  have:=v.large
  omega

theorem checkIn_lt {x i:Nat} (hx:x<2^v.k) (hi:i<v.H):v.checkIn x i<2^v.k:=
  Shear.change_lt hx (Nat.pow_lt_pow_right (by decide:1<2) (v.offset_lt hi)) v.fit

theorem checkIn_twice (x i:Nat):v.checkIn (v.checkIn x i) i=x:=Shear.change_twice _ _ _

theorem status_checkIn (x i j:Nat) (h:i<v.H):
    v.status (v.field (v.checkIn x i)) j=v.status (v.field x) j ^^^ (if j=i then 1 else 0):=by
  have t:v.field (v.checkIn x i)=v.field x ^^^ (2^v.offset i):=
    Shear.change_here (Nat.pow_lt_pow_right (by decide:1<2) (v.offset_lt h)) _ _
  rw [t]
  simpa only [Nat.mul_one] using v.status_move (show 1<v.A by have:=v.codes;unfold A;omega)
    (v.field x) j i

theorem soleFinish {x:Nat} (h:v.active (v.field x)=true) {i:Nat} (hi:i<v.H):
    v.status (v.field (v.landing x)) i=1 ↔ i=v.chosen x:=by
  rw [landing,v.status_checkIn _ _ _ (v.chosen_lt _)]
  by_cases eq:i=v.chosen x
  · rw [eq,ite_eq_left rfl,chosen,(v.selected h).1,Nat.zero_xor]
    exact iff_of_true rfl rfl
  rw [ite_eq_right eq,Nat.xor_zero]
  exact iff_of_false ((v.selected h).2.2 _ hi) eq

noncomputable section
variable [σ:Venue]
def reset:Op:=Bare.pull v.landing
def raiseCopy (i:Nat):Op:=
  diag (fun x=>if v.status (v.field x) i=1 then 1 else 0)*Bare.pull (fun x=>v.checkIn x i)

theorem retarget (C:Nat→Op) (f:Line) {x:Nat} (h:v.active (v.field x)=true):
    v.reset (S (fun i=>v.raiseCopy i*C i) v.H f) x=C (v.chosen x) f x:=by
  change S (fun i=>v.raiseCopy i*C i) v.H f (v.landing x)=_
  rw [Op.sum_apply,S_pick (v.chosen_lt x)]
  · simp only [Op.mul_apply,raiseCopy,diag_apply,(v.soleFinish h (v.chosen_lt x)).mpr rfl,ite_true,
      Bare.pull,one_mul]
    rw [landing,v.checkIn_twice]
  intro i hi hn
  simp only [Op.mul_apply,raiseCopy,diag_apply,v.soleFinish h hi,hn,ite_false,zero_mul]

end
end


noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {V:ι→EdgeFrame}

namespace Book
variable {x:ι→Nat} (g:Book b V) (p:Plan b V)
include g p

theorem chosenM (hx:b.FreeWord x):b.FreeWord (fun i=>(V i).chosen (x i)):=by
  have y:=Can.pick (t:=w) (n:=fun i=>2^(V i).bits)
    (fun i=>(V i).anchor) g.anchors (g.fieldM hx).toMoves (fun i=>(V i).layout.field_lt _)
  exact ⟨y.toPoly _,p.hH.small.mono fun i=>le_of_lt ((V i).chosen_lt _)⟩

theorem landingM (hx:b.FreeWord x) (l:∀i,x i<2^(V i).k):
    b.FreeWord (fun i=>(V i).landing (x i)):=by
  have z:=p.tools.power ((chosenM g p hx).mul p.hp) (fun i=>(V i).off_le ((V i).chosen_lt _))
  exact p.kit.xor hx (z.mul (p.tools.power p.ht (fun i=>(V i).tags_le))) l
    (fun i=>Shear.mask_below (Nat.pow_lt_pow_right (by decide:1<2)
      ((V i).offset_lt ((V i).chosen_lt _))) (V i).fit)
end Book

namespace Plan
variable {cl:Paint} {r:Port} {bank:Bank r ι} {hdr:Ty} {head:ι→hdr.Cell}
    (g:Plan (antimix mode bank head) V) (thin:Thin V)
include g thin
theorem resetPaid:Executes mode cl bank (fun i=>2^(V i).k) head (fun i=>(V i).reset)
      (fun i=>2^(V i).k) 0:=by
  have y:=g.catalog.statusRoute (cl:=cl) thin (fun i=>(V i).landing) (fun _ _=>true)
    (fun i _ hx=>(V i).checkIn_lt hx ((V i).chosen_lt _))
    (fun e T h l=>⟨Book.landingM T (g.link e) h l,.wc 1⟩)
  have eq:(fun i=>diag (fun _:Nat=>if true then 1 else 0)*Bare.pull (V i).landing)=
      (fun i=>(V i).reset):=by
    refine funext fun i=>Op.point fun f x=>?_
    simp only [reset,Op.mul_apply,diag_apply,ite_true,one_mul]
  rw [eq] at y
  exact y

end Plan
end
end EdgeFrame
end

section
open Nat (le_trans le_of_lt le_refl lt_of_lt_of_le pow_le_pow_right two_pow_pos)
namespace EdgeFrame
section
open WeightedAdjacency (flip)
set_option maxHeartbeats 950000


variable (v:EdgeFrame)
variable {j i:Nat}
theorem single (h:v.lane i=v.lane j) (e:v.choice i=v.choice j):i=j:=by
  unfold lane at h
  unfold choice at e
  have g:=Nat.mod_add_div i v.W
  rw [h] at g
  have a:=Nat.mod_add_div j v.W
  omega

theorem stay (f:Bool) (x:Nat) (hj:j<v.tags) (ne:v.lane i≠v.lane j):
    v.atLane (v.source f j x) i=v.atLane x i:=by
  rw [atLane,v.status_source f x _ hj,ite_eq_right ne,Nat.xor_zero];rfl

theorem swapSource (f g:Bool) (i j x:Nat):
    v.source f i (v.source g j x)=v.source g j (v.source f i x):=by
  simp only [source,MarkerBits.move,WeightedAdjacency.flip]
  ac0

theorem inZero (x:Nat) (hj:j<v.tags) (h:v.atLane x j=v.choice j):
    v.atLane (v.source false j x) j=0:=(v.at_source false x hj).mpr h

theorem outBranch (x:Nat) (hj:j<v.tags) (h:v.atLane x j=1):
    v.atLane (v.source true j x) j=v.choice j:=by
  unfold atLane at *
  rw [v.status_source true x _ hj,h,ite_eq_left rfl,shift]
  change (1:Nat) ^^^ (1 ^^^ v.choice j)=_
  rw [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem cancelTag (x j:Nat):
    v.source false j (v.source true j x)=move v.tags (2^v.offset (v.lane j)) x:=by
  have z:v.displacement false j=v.displacement true j ^^^ 2^v.offset (v.lane j):=by
    unfold displacement shift
    change 2^v.offset (v.lane j)*(0 ^^^ v.choice j)=
      2^v.offset (v.lane j)*(1 ^^^ v.choice j) ^^^ 2^v.offset (v.lane j)
    rw [MarkerBits.shiftXor _ 1,Nat.mul_one,Nat.zero_xor,Nat.xor_comm _ (2^_),←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  rw [source,source,crossed,z,MarkerBits.twice,WeightedAdjacency.flip,WeightedAdjacency.flip,
    Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

noncomputable section
variable [σ:Venue]
def guard (j:Nat):Op:=diag (fun x=>if v.atLane x j=v.choice j then 1 else 0)
def component (out:Bool) (j:Nat):Op:=
  diag (fun x=>if v.atLane x j=(if out then 1 else v.choice j) then 1 else 0) *
    Bare.pull (v.source out j)


def destination (out:Bool) (i x:Nat):=if out then v.source true i x else x
def gate (out:Bool) (i:Nat):Op:=
  diag (fun x=>if v.atLane x i=(if out then 1 else v.choice i) then 1 else 0) *
    Bare.pull (v.destination out i)

theorem passGate (out:Bool) (hi:i<v.tags) (hj:j<v.tags):
    Path.ad (v.gate out i) (v.component false j)=
      if i=j then (if out then v.raiseCopy (v.lane j) else v.component false j) else 0:=by
  by_cases h:v.lane i=v.lane j
  · let code:=if out then 1 else v.choice i
    have back:v.component false j*v.gate out i=0:=by
      refine Op.point fun f x=>?_
      have z:v.atLane (v.source false j x) i=v.atLane (v.source false j x) j:=by rw [atLane,atLane,h]
      simp only [gate,component,Op.mul_apply,diag_apply,Bare.pull,Bool.false_eq_true,ite_false,z]
      by_cases l:v.atLane x j=v.choice j
      · have y:0≠code:=by unfold code choice;split <;>omega
        rw [v.inZero x hj l,ite_eq_right y,zero_mul,mul_zero];rfl
      rw [ite_eq_right l,zero_mul];rfl
    rw [Path.ad,back,sub_eq_add_neg,←zero_sub,diagonal (0:Op),add_zero]
    have arrive (x:Nat) (e:v.atLane x i=code):v.atLane (v.destination out i x) j=v.choice i:=by
      rw [atLane,←h]
      cases out
      · exact e
      exact v.outBranch x hi e
    by_cases same:i=j
    · subst i;rw [ite_eq_left rfl]
      refine Op.point fun f x=>?_
      have q:=arrive x
      cases out <;>simp only [gate,component,Op.mul_apply,diag_apply,Bare.pull,
        Bool.false_eq_true,ite_false,ite_true,raiseCopy,destination,v.cancelTag] at q ⊢
      · split <;>simp [*,one_mul,zero_mul]
      change (if v.atLane x j=1 then 1 else 0) * _=(if v.atLane x j=1 then 1 else 0)*_
      have eq:move v.tags (2^v.offset (v.lane j)) x=v.checkIn x (v.lane j):=by
        rw [checkIn,Shear.update,move,Nat.mul_comm]
      rw [eq]
      by_cases l:v.atLane x j=1
      · rw [q l,ite_eq_left rfl,one_mul]
      rw [ite_eq_right l,zero_mul,zero_mul]
    rw [ite_eq_right same]
    refine Op.point fun f x=>?_
    simp only [gate,component,Op.mul_apply,diag_apply,Bare.pull,Bool.false_eq_true,ite_false]
    by_cases l:v.atLane x i=code
    · rw [arrive x l,ite_eq_right (fun t=>same (v.single h t)),zero_mul,mul_zero];rfl
    rw [ite_eq_right l,zero_mul];rfl
  have t:Commute (v.gate out i) (v.component false j):=by
    refine Op.point fun f x=>?_
    cases out <;> simp only [gate,component,Op.mul_apply,diag_apply,Bare.pull,destination,
      Bool.false_eq_true,ite_false,ite_true,v.stay false x hj h,v.stay true x hi (Ne.symm h)]
    · exact mul_left_comm ..
    rw [mul_left_comm,v.swapSource]
  rw [Path.ad,t.eq,diagonal,ite_eq_right (fun a=>h (congrArg v.lane a))]


structure Private (A:Nat→Op):Prop where
  filter : ∀i<v.tags, ∀j<v.tags, Commute (v.guard i) (A j)
  entry : ∀i<v.tags, ∀j<v.tags, Commute (v.component false i) (A j)
  exit : ∀i<v.tags, ∀j<v.tags, Commute (v.component true i) (A j)

def Apart (A B:Nat→Op):Prop:=
  ∀i<v.tags,∀j<v.tags,v.lane i≠v.lane j → Commute (A i) (B j)

def letters (A:Nat→Op):Op:=S (fun j=>v.guard j*A j) v.tags
def openPath (A:Nat→Op):Op:=S (fun j=>v.component false j*A j) v.tags

variable {A B C:Nat→Op}

theorem lock (f g h:Nat→Op)
    (law:∀i<v.tags,∀j<v.tags, Path.ad (f i) (g j) = if i=j then h j else 0):
    Path.ad (S f v.tags) (S g v.tags)=S h v.tags:=by
  rw [Path.ad,S_lmul,S_mul _ _ (S f v.tags),←S_sub]
  refine S_congr fun j hj=>?_
  rw [S_mul,S_lmul,←S_sub]
  change S (fun i=>Path.ad (f i) (g j)) v.tags=_
  rw [S_congr (fun i hi=>law i hi j hj),S_delta,ite_eq_left hj]

theorem commuteBracket {x y z:Op} (a:Commute x y) (b:Commute x z):Commute x (Path.ad y z):=
  (a.mul_right b).sub_right (b.mul_right a)

theorem privateBracket (a:v.Private A) (b:v.Private B):v.Private (fun j=>Path.ad (A j) (B j)) where
  filter i h j l :=commuteBracket (a.filter i h j l) (b.filter i h j l)
  entry i h j l :=commuteBracket (a.entry i h j l) (b.entry i h j l)
  exit i h j l :=commuteBracket (a.exit i h j l) (b.exit i h j l)

theorem guardPair (h:v.lane i=v.lane j):
    v.guard i*v.guard j=if i=j then v.guard j else 0:=by
  refine Op.point fun f x=>?_
  by_cases e:i=j
  · subst i;rw [ite_eq_left rfl]
    simp only [guard,Op.mul_apply,diag_apply]
    split <;>simp [zero_mul,one_mul]
  rw [ite_eq_right e]
  have z:v.choice i≠v.choice j:=fun a=>e (v.single h a)
  have eq:v.atLane x i=v.atLane x j:=by rw [atLane,atLane,h]
  simp only [guard,Op.mul_apply,diag_apply,eq]
  by_cases t:v.atLane x j=v.choice i
  · rw [t,ite_eq_right z,zero_mul,mul_zero]; rfl
  rw [ite_eq_right t,zero_mul];rfl



theorem bracket (a:v.Private A) (b:v.Private B) (sep:v.Apart A B):
    Path.ad (v.letters A) (v.letters B)=v.letters (fun j=>Path.ad (A j) (B j)):=by
  refine v.lock (fun i=>v.guard i*A i) (fun j=>v.guard j*B j)
    (fun j=>v.guard j*Path.ad (A j) (B j)) ?_
  intro i hi j hj
  have gg:Commute (v.guard i) (v.guard j):=by
    refine Op.point fun f x=>?_
    simp only [guard,Op.mul_apply,diag_apply]
    exact mul_left_comm ..
  by_cases h:v.lane i=v.lane j
  · rw [Path.ad,mul_assoc,←mul_assoc (A i),←(a.filter j hj i hi).eq,
      mul_assoc (v.guard j),←mul_assoc,mul_assoc (v.guard j) (B j),
      ←mul_assoc (B j),←(b.filter i hi j hj).eq,mul_assoc (v.guard i) (B j),
      ←mul_assoc (v.guard j),←gg.eq,v.guardPair h]
    by_cases e:i=j
    · subst i;rw [ite_eq_left rfl,ite_eq_left rfl,Path.ad,Op.mul_sub]
    rw [ite_eq_right e,ite_eq_right e,zero_mul,zero_mul,diagonal]
  have z:=(gg.mul_right (b.filter i hi j hj)).mul_left
    ((a.filter j hj i hi).symm.mul_right (sep i hi j hj h))
  rw [Path.ad,z.eq,diagonal,ite_eq_right (fun t=>h (congrArg v.lane t))]

theorem advance (a:v.Private A):
    Path.ad (v.letters A) (v.edge false)=v.openPath A:=by
  refine v.lock (fun i=>v.guard i*A i) (v.component false)
    (fun j=>v.component false j*A j) ?_
  intro i hi j hj
  have eq:Path.ad (v.guard i) (v.component false j)=
      (if i=j then v.component false j else 0):=v.passGate false hi hj
  rw [Path.ad,mul_assoc,←(a.entry j hj i hi).eq,←mul_assoc,←mul_assoc (v.component false j),
    ←Op.sub_mul,←Path.ad,eq]
  by_cases e:i=j
  · subst i;rw [ite_eq_left rfl,ite_eq_left rfl]
  rw [ite_eq_right e,ite_eq_right e,zero_mul]

def result (A:Nat→Op):Op:=S (fun i=>v.raiseCopy i * S (fun j=>A (i*v.W+j)) v.W) v.H

theorem close (a:v.Private A):
    Path.ad (v.edge true) (v.openPath A)=v.result A:=by
  have z:Path.ad (v.edge true) (v.openPath A)=S (fun j=>v.raiseCopy (v.lane j)*A j) v.tags:=by
    refine v.lock (v.component true) (fun j=>v.component false j*A j)
      (fun j=>v.raiseCopy (v.lane j)*A j) ?_
    intro i hi j hj
    have eq:Path.ad (v.component true i) (v.component false j)=
        (if i=j then v.raiseCopy (v.lane j) else 0):=v.passGate true hi hj
    rw [Path.ad,←mul_assoc,mul_assoc (v.component false j),←(a.exit i hi j hj).eq,
      ←mul_assoc (v.component false j),←Op.sub_mul,←Path.ad,eq]
    by_cases e:i=j
    · subst i;rw [ite_eq_left rfl,ite_eq_left rfl]
    rw [ite_eq_right e,ite_eq_right e,zero_mul]
  rw [z,result,tags,blocks]
  refine S_congr fun i _=>?_
  rw [S_lmul]
  refine S_congr fun j hj=>?_
  rw [lane,Nat.add_comm (i*v.W),Nat.mul_comm i v.W,Nat.add_mul_div_left _ _ v.positive,
      Nat.div_eq_of_lt hj,Nat.zero_add]

theorem nested (a:v.Private A) (b:v.Private B) (c:v.Private C)
    (ab:v.Apart A B) (ac:v.Apart A C) (bc:v.Apart B C):
    Path.ad (v.edge true) (Path.ad (Path.ad (v.letters A) (Path.ad (v.letters B) (v.letters C)))
      (v.edge false))=v.result (fun j=>Path.ad (A j) (Path.ad (B j) (C j))):=by
  have p:=v.privateBracket b c
  have q:=v.privateBracket a p
  rw [v.bracket b c bc,v.bracket a p (fun i h j t l=>
    commuteBracket (ab i h j t l) (ac i h j t l)),v.advance q,v.close q]

end
end
end EdgeFrame

section
open WeightedAdjacency (flip)
set_option maxHeartbeats 800000
namespace Deck


variable (d:Deck)
def height (i:Nat):=d.middle+i*d.v.t
noncomputable section
variable [σ:Venue]
def helperLetter (f:Nat→Nat→σ.K):Op:=
  S (fun i=> S (fun j=>diag (fun x=>f (d.code x i) j) *
    Binary.translate (d.height i) (d.v.toggle j)) d.v.n) d.e.H
end
end Deck
end

namespace Deck
open WeightedAdjacency (flip)
set_option maxHeartbeats 1200000


variable (d:Deck)
abbrev Maps:=Nat→Nat→Nat→Nat
structure Clean (n:Nat) (p:Maps):Prop where
  quiet : ∀i<d.e.H,∀j<n,∀x l,d.code (p i j x) l=d.code x l
  commute : ∀i<d.e.H,∀j<n,∀x o,∀t<d.e.tags,p i j (d.e.source o t x)=d.e.source o t (p i j x)

def Separate (v:EdgeFrame) (n r:Nat) (p q:Maps):Prop:=
  ∀i<v.H,∀l<v.H, i≠l → ∀j<n,∀h<r,∀x,q l h (p i j x)=p i j (q l h x)

noncomputable section
variable [σ:Venue] {n r:Nat} {p q:Maps} {a b:Nat→Nat→σ.K}
def payload (n:Nat) (p:Maps) (a:Nat→Nat→σ.K) (t:Nat):Op:=
  S (fun j=>a (d.e.choice t) j • Bare.pull (p (d.e.lane t) j)) n

def Blank (v:EdgeFrame) (n:Nat) (a:Nat→Nat→σ.K):Prop:=
  ∀z, (z<2 ∨ v.W+2≤z) → ∀j<n,a z j=0

def batch (n:Nat) (p:Maps) (a:Nat→Nat→σ.K):Op:=
  S (fun i=>S (fun j=>diag (fun x=>a (d.code x i) j) * Bare.pull (p i j)) n) d.e.H

theorem privatePayload (h:d.Clean n p) (a:Nat→Nat→σ.K):
    d.e.Private (d.payload n p a):=by
  have keep (i t:Nat) (ht:t<d.e.tags) (j:Nat) (hj:j<n) (x:Nat):
       d.e.atLane (p (d.e.lane t) j x) i=d.e.atLane x i:=
    h.quiet _ (d.e.lane_lt ht) j hj x _
  have edge (o:Bool) (i:Nat) (hi:i<d.e.tags) (t:Nat) (ht:t<d.e.tags):
      Commute (d.e.component o i) (d.payload n p a t):=by
    refine Commute.sum_right _ _ _ fun j hj=>Op.point fun f x=>?_
    simp only [EdgeFrame.component,Op.mul_apply,diag_apply,Op.smul_apply,Pi.smul_apply,
      Bare.pull,h.commute _ (d.e.lane_lt ht) j hj x o _ hi,keep i t ht j hj x]
    rw [mul_left_comm]
  refine ⟨?_,edge false,edge true⟩
  intro i _ t ht
  refine Commute.sum_right _ _ _ fun j hj=>Op.point fun f x=>?_
  simp only [EdgeFrame.guard,Op.mul_apply,diag_apply,Op.smul_apply,Pi.smul_apply,
      Bare.pull,keep i t ht j hj x]
  rw [mul_left_comm]

theorem apartPayload (h:Separate d.e n r p q) (a b:Nat→Nat→σ.K):
    d.e.Apart (d.payload n p a) (d.payload r q b):=by
  intro i hi l hl ne
  refine Commute.sum_left _ _ _ fun j hj=>Commute.sum_right _ _ _ fun u hu=>Op.point fun f x=>?_
  simp only [Op.mul_apply,Op.smul_apply,Pi.smul_apply,Bare.pull,
    h _ (d.e.lane_lt hi) _ (d.e.lane_lt hl) ne _ hj _ hu x]
  rw [mul_left_comm]

omit σ in
theorem laneBlock (i:Nat) {j:Nat} (l:j<d.e.W):d.e.lane (i*d.e.W+j)=i ∧ d.e.choice (i*d.e.W+j)=j+2:=by
  rw [EdgeFrame.lane,EdgeFrame.choice,Nat.add_comm,Nat.mul_comm i d.e.W,
      Nat.add_mul_div_left _ _ d.e.positive,Nat.div_eq_of_lt l,Nat.zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]
  exact ⟨rfl,rfl⟩

theorem select (ha:Blank d.e n a) (p:Maps):
    d.e.letters (d.payload n p a)=d.batch n p a:=by
  rw [EdgeFrame.letters,EdgeFrame.tags,blocks,batch]
  refine S_congr fun i _=>?_
  simp only [payload,S_lmul]
  rw [S_comm]
  refine S_congr fun j hj=>Op.point fun f x=>?_
  rw [Op.sum_apply]
  let z:=d.code x i
  have point (w:Nat) (hw:w<d.e.W):
      (d.e.guard (i*d.e.W+w)*(a (d.e.choice (i*d.e.W+w)) j •
         Bare.pull (p (d.e.lane (i*d.e.W+w)) j))) f x=
        (if z=w+2 then a (w+2) j*f (p i j x) else 0):=by
    simp only [EdgeFrame.guard,EdgeFrame.atLane,(d.laneBlock i hw).1,(d.laneBlock i hw).2,
      Op.mul_apply,diag_apply,Op.smul_apply,Pi.smul_apply,Bare.pull]
    change (if z=w+2 then 1 else 0)*_ = _
    split <;> simp [one_mul,zero_mul]
  rw [S_congr point]
  change _=a z j*f (p i j x)
  by_cases ok:2≤z ∧ z<d.e.W+2
  · rw [S_pick (show z-2<d.e.W by omega),Nat.sub_add_cancel ok.1,ite_eq_left rfl]
    exact fun _ _ ne=>ite_eq_right (by omega)
  rw [S_null (fun w hw=>ite_eq_right (show z≠w+2 by omega)),ha z (by omega) j hj,zero_mul]

def byRow (i j x:Nat):=d.input x (i*d.v.q+j)
def byHelper (i j x:Nat):=move (d.height i) (d.v.toggle j) x

theorem rowsAsLetters (ha:Blank d.e d.v.q a):
    d.e.letters (d.payload d.v.q d.byRow a)=d.rowLetter a:=by
  rw [d.select ha,batch,rowLetter,rows,blocks]
  refine S_congr fun i _=>S_congr fun j hj=>?_
  have z:d.lane (i*d.v.q+j)=i ∧ d.localRow (i*d.v.q+j)=j:=by
    rw [lane,localRow,Nat.add_comm,Nat.mul_comm i d.v.q,Nat.add_mul_div_left _ _ d.v.hq,
        Nat.div_eq_of_lt hj,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
    exact ⟨rfl,rfl⟩
  simp only [weight,z.1,z.2]
  rfl

theorem helperAsLetters (ha:Blank d.e d.v.n a):
    d.e.letters (d.payload d.v.n d.byHelper a)=d.helperLetter a:=by
  rw [d.select ha]
  rfl

omit σ
theorem heightBelow {i:Nat} (hi:i<d.e.H):d.height i+d.v.t≤d.width:=by
  unfold height width aux
  rw [Nat.add_assoc,←Nat.succ_mul];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
theorem heightAbove (i:Nat):d.low≤d.height i:=le_trans d.low_bound (Nat.le_add_right ..)
theorem fieldAfter {i:Nat} (h:d.low≤i) (x a:Nat):d.e.field (move i a x)=d.e.field x:=by
  rw [move,Nat.mul_comm (2^i)]
  change Shear.field _ _ (Shear.update i a x)=Shear.field _ _ x
  unfold low at h
  rw [Shear.field_cut,Shear.change_low h,←Shear.field_cut]
theorem codeMove {a:Nat} (l:d.low≤a) (b x i:Nat):d.code (move a b x) i=d.code x i:=by
  rw [code,d.fieldAfter l];rfl
theorem moveLow {a:Nat} (l:d.low≤a) (o:Bool) {j:Nat} (h:j<d.e.tags) (x:Nat):
    d.e.source o j x / 2^a=x/2^a:=by
  rw [EdgeFrame.source,move,Nat.mul_comm (2^d.e.tags)]
  exact Eq.trans (Shear.change_high (d.e.displacement_lt o h) l _)
    (MarkerBits.top (lt_of_lt_of_le h (le_trans (Nat.le_add_right ..) l)) x)
theorem helperClip (x i:Nat) (hi:i<d.e.H):d.helper (x%2^d.width) i=d.helper x i:=by
  have z:=Nat.pow_dvd_pow 2 (d.heightBelow hi)
  unfold height at z
  rw [helper,helper,Slab.col,Slab.col,←Nat.mod_mul_right_div_self,
      ←Nat.mod_mul_right_div_self,←Nat.pow_add,Nat.mod_mod_of_dvd _ z]

theorem rawRow (x i:Nat) (hi:i<d.e.H) (j:Nat) (hj:j<d.v.q):
    d.byRow i j x=move d.width (d.v.l.masks j (d.helper x i))
      (flip x (d.low+(i*d.v.q+j))):=by
  have z:d.lane (i*d.v.q+j)=i ∧ d.localRow (i*d.v.q+j)=j:=by
    rw [lane,localRow,Nat.add_comm,Nat.mul_comm i d.v.q,Nat.add_mul_div_left _ _ d.v.hq,
        Nat.div_eq_of_lt hj,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
    exact ⟨rfl,rfl⟩
  rw [byRow,input,mask,z.1,z.2,d.helperClip _ _ hi]
theorem rowClean:d.Clean d.v.q d.byRow where
  quiet i _ j _ x l:=by
    rw [byRow,input,d.codeMove (le_trans d.low_bound d.middle_bound),d.code_flip]
  commute i hi j hj x o t ht:=by
    have z:=d.moveLow (d.heightAbove i) o ht x
    unfold height at z
    rw [d.rawRow _ _ hi _ hj,d.rawRow _ _ hi _ hj,helper,helper,Slab.col,Slab.col,z]
    simp only [EdgeFrame.source,move,WeightedAdjacency.flip]
    ac0

theorem helperClean:d.Clean d.v.n d.byHelper where
  quiet i _ j _ x l:=d.codeMove (d.heightAbove i) _ x l
  commute i _ j _ x o t _:=by
    simp only [byHelper,EdgeFrame.source,move,WeightedAdjacency.flip]
    ac0

theorem toggleBound {j:Nat} (hj:j<d.v.n):
    d.v.toggle j<2^d.v.t:=by
  suffices ∀a≤d.v.J, CounterSupport.toggle d.v.p d.v.m d.v.a d.v.q j a<2^d.v.t from
    this d.v.J (Nat.le_refl _)
  intro a
  induction a with
  | zero=>intro _;exact two_pow_pos _
  | succ a ih=>
    intro h
    rw [CounterSupport.toggle]
    apply Nat.xor_lt_two_pow (ih (by omega))
    split
    · exact Nat.pow_lt_pow_right (by decide) (d.v.hits _ hj _ h)
    exact two_pow_pos _

theorem untouched (x i l:Nat) (ne:i≠l) (j:Nat) (hj:j<d.v.n):
    d.helper (d.byHelper i j x) l=d.helper x l:=by
  unfold byHelper height helper
  rw [
    EdgeFrame.stride (n:=d.v.t) (d.toggleBound hj) d.middle l i x,ite_eq_right (Ne.symm ne),Nat.xor_zero]

theorem noChange (x i l:Nat) (hi:i<d.e.H) (hl:l<d.e.H) (j:Nat) (hj:j<d.v.q):
    d.helper (d.byRow i j x) l=d.helper x l:=by
  have u:i*d.v.q+j<d.rows:=by
    have h:=Nat.mul_le_mul_right d.v.q hi
    rw [Nat.succ_mul] at h
    unfold rows;omega
  have t:d.low+(i*d.v.q+j)<d.middle+l*d.v.t:=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left u _) (Nat.le_add_right ..)
  rw [d.rawRow _ _ hi _ hj,←d.helperClip _ _ hl,MarkerBits.low,d.helperClip _ _ hl,helper,helper,
    Slab.col,Slab.col,MarkerBits.top t]

theorem rowRow:Separate d.e d.v.q d.v.q d.byRow d.byRow:=by
  intro i hi l hl _ j hj h hh x
  rw [d.rawRow _ _ hl _ hh,d.rawRow x _ hi _ hj,d.rawRow _ _ hi _ hj,d.rawRow x _ hl _ hh]
  have e (x i l j:Nat) (hi:i<d.e.H) (hl:l<d.e.H) (hj:j<d.v.q):
      d.helper (move d.width (d.v.l.masks j (d.helper x i))
       (flip x (d.low+(i*d.v.q+j)))) l=d.helper x l:=by
    rw [←d.rawRow x i hi j hj,d.noChange _ _ _ hi hl _ hj]
  rw [e _ _ _ _ hi hl hj,e _ _ _ _ hl hi hh]
  unfold move WeightedAdjacency.flip
  ac0

theorem rowHelper:Separate d.e d.v.q d.v.n d.byRow d.byHelper:=by
  intro i hi l _ ne j hj h hh x
  rw [d.rawRow _ _ hi _ hj,d.rawRow _ _ hi _ hj,d.untouched _ _ _ (Ne.symm ne) _ hh]
  unfold byHelper move WeightedAdjacency.flip
  ac0

end
end Deck

section
open WeightedAdjacency (flip)
set_option maxHeartbeats 800000
open Binary ShortMark
namespace Deck



variable (d:Deck)
noncomputable section
variable [σ:Venue]
def bankPrefix (i j r:Nat):Op:=diag (fun x=>s d.v j (d.helper x i) r)
def phases (f:Nat→Nat→σ.K) (x:Nat):σ.K:=
  S (fun i=>S (fun j=>f (d.code x i) j * s d.v j (d.helper x i) d.v.J) d.v.n) d.e.H

omit σ in
theorem inBank {i l:Nat} (hi:i<d.e.H) (hl:l<d.v.t):i*d.v.t+l<d.aux:=by
  have h:=d.heightBelow hi
  unfold height width at h;omega

theorem sweep [Venue.Char0] {i j:Nat} (hi:i<d.e.H) (hj:j<d.v.n) (r:Nat) (hr:r≤d.v.J)
    {M:Op} (stop:Commute (spin d.middle d.aux) M):
    Ladder.Has (spin d.middle d.aux) (M*d.bankPrefix i j r)
      (M*translate (d.height i) (toggle d.v.p d.v.m d.v.a d.v.q j r)) (degree d.v.p d.v.m r):=by
  induction r with
  | zero=>
    have e:d.bankPrefix i j 0=1:=Op.point fun _ _=>one_mul _
    rw [e,toggle,translate_zero,mul_one,degree]
    exact Ladder.stay stop
  | succ r ih=>
    have ok:=ih (by omega)
    have h:=d.v.hits j hj r hr
    rw [toggle,degree]
    by_cases t:GrayMask.count r.testBit d.v.m+1=d.v.p
    · have e:d.bankPrefix i j (r+1)=d.bankPrefix i j r*CubeReturn.Z (d.height i+d.v.h j r):=by
        refine Op.point fun f x=>?_
        simp only [bankPrefix,diag_apply,s,t,ite_true,Op.mul_apply,CubeReturn.Z,helper,Slab.col,
          Nat.testBit_mod_two_pow,decide_eq_true h,Bool.true_and,Nat.testBit_div_two_pow,
          height,Nat.add_comm (d.v.h j r) (d.middle+i*d.v.t),mul_assoc]
        rfl
      rw [e,ite_eq_left t,ite_eq_left t,translate_xor,height,Nat.add_assoc,Nat.add_assoc,
        ←mul_assoc,←mul_assoc M]
      exact Ladder.push ok (rotateZ d.middle (d.inBank hi h)) (rotateX d.middle (d.inBank hi h))
    · have e:d.bankPrefix i j (r+1)=d.bankPrefix i j r:=by
        simp only [bankPrefix,s,ite_eq_right t,mul_one]
      rw [e,ite_eq_right t,ite_eq_right t,Nat.xor_zero]
      exact ok

theorem still [Venue.Char0] (f:Nat→Nat→σ.K) (i j:Nat):
    Commute (spin d.middle d.aux) (diag (fun x=>f (d.code x i) j)):=by
  let m:=diag (fun x=>f (d.code x i) j)
  have h:Commute (S (fun j=>pivot (d.middle+j)) d.aux) m:=by
    apply Commute.sum_left
    intro r _
    have eq (x:Nat):d.code (flip x (d.middle+r)) i=d.code x i:=by
      unfold middle;rw [Nat.add_assoc,d.code_flip]
    refine Op.point fun y x=>?_
    simp only [m,pivot,CubeReturn.Z,Op.mul_apply,Match.flip,Bare.pull,diag_apply,eq]
    ac0
  rw [Commute,spin,pivots,Op.smul_mul,Op.mul_smul,h.eq]

theorem convert [Venue.Char0] (f:Nat→Nat→σ.K) (seven:d.v.p=4):
    Ladder.Has (spin d.middle d.aux) (diag (d.phases f)) (d.helperLetter f) 35:=by
  have eq:diag (d.phases f)=S (fun i=>S (fun j=>diag (fun x=>f (d.code x i) j) *
      d.bankPrefix i j d.v.J) d.v.n) d.e.H:=by
    refine Op.point fun u x=>?_
    simp only [phases,bankPrefix,diag_apply,S_mul,Op.sum_apply,Op.mul_apply,mul_assoc]
  have deg:degree d.v.p d.v.m d.v.J=35:=by rw [Node.J,Node.m,seven];exact live
  rw [eq,helperLetter,←deg]
  exact Ladder.sum fun i hi=>Ladder.sum fun j hj=>d.sweep hi hj _ (le_refl _) (d.still f i j)

theorem phases_short (f:Nat→Nat→σ.K) (x:Nat):d.phases f (Slab.col 0 d.width x)=d.phases f x:=by
  refine S_congr fun i hi=>S_congr fun j _=>?_
  have a:d.code (x%2^d.width) i=d.code x i:=by
    rw [←d.code_short,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 d.middle_bound),d.code_short]
  rw [show Slab.col 0 d.width x=x%2^d.width by simp [Slab.col],a,d.helperClip _ _ hi]

variable {mode:Bool} {ι:Type u} {cl:Paint} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {U F:ι→Nat} {D:ι→Deck} {f:ι→Nat→Nat→σ.K}

namespace Setup
section
theorem phasesM {b:Bench mode ι} (g:Setup b D) (a:Callable b D f) {x:ι→Nat} (hx:b.FreeWord x):
    b.PolyMoves (fun i=>(D i).v.k) sc (fun i=>(D i).phases (f i) (x i)):=by
  let H i:=(D i).e.H
  let k i:=(D i).v.k
  let N (i:During H):=(D i.i).v.n
  let E:=FreeReads.scan b H
  let F:=FreeReads.scan (b.scan H) N
  have i:=scanIndex (ed g).hH
  have P:Setup _ (D ∘ During.i):=g.link E
  have st:=codeM P (hx.transfer E) i (fun t=>t.hj)
  have label:=a (F.next E) (st.transfer F) (scanIndex P.hn)
  have h:=P.tools.power ((midM P).add (i.mul P.ht)) (fun t=>(D t.i).offset t.hj)
  have c:=((hx.transfer E).div h).residue (P.tools.power P.ht (fun t=>(D t.i).v.tk))
  have z:=(P.link F).signM ((c.transfer F).grain _) ((scanIndex P.hn).grain _) (fun t=>t.hj)
  exact sumScalar (cl:=.scalar) ((ed g).hH.grain k) ((Small.self k).mono (fun i=>(D i).e.count_le)) _
    (sumScalar (cl:=.scalar) (P.hn.grain _) ((Small.self _).mono (fun t=>(D t.i).v.nk)) _ (label.mul z))

variable (g:Setup (antimix mode bank head) D)
include g
theorem phasePaid (a:Callable (antimix mode bank head) D f):
    Executes mode cl bank (fun i=>2^(D i).v.k) head (fun i=>diag ((D i).phases (f i)))
      (fun i=>2^(D i).v.k) 0:=by
  let E:=FreeReads.scan (antimix mode bank head) (fun i=>2^(D i).width)
  have z:Callable _ (D ∘ During.i) (f ∘ During.i):=fun H=>a (H.next E)
  have fit (i:ι): (D i).width≤(D i).v.k:=le_trans (D i).bound (Nat.sub_le ..)
  have w:=table_paid (cl:=cl) g.tools (.wc 0) (widthM g)
    (fun i=>by rw [Nat.zero_add];exact fit i) (fun i=>(D i).bound)
    (fun i=>(D i).phases (f i))
    (phasesM (D:=D ∘ During.i) (g.link E) z
      (scanIndex (g.tools.power (widthM g) fit)))
  simp only [phases_short] at w
  exact w
end

section
variable (g:Setup (antimix mode bank head) D)
include g
theorem helperPaid [Venue.Char0] (seven:∀i,(D i).v.p=4)
    (a:Callable (antimix mode bank head) D f)
    (child:Child mode cl bank (fun i=>(D i).aux) U F):
    Executes mode cl bank (fun i=>2^(D i).v.k) head (fun i=>(D i).helperLetter (f i))
      (fun i=>492*2^(D i).v.k+70*(Slab.rows (D i).v.k (D i).aux*U i))
      (fun i=>70*(Slab.rows (D i).v.k (D i).aux*F i)):=by
  have h:=g.tools.hw
  have fit (i:ι):(D i).middle+(D i).aux≤(D i).v.k:=le_trans (D i).bound (Nat.sub_le ..)
  have t:=aimPaid g.tools (midM g) (auxM g) fit
    (fun i=>le_trans (Nat.le_add_left ..) (D i).bound) child
  have half:(antimix mode bank head).Moves (fun _=>0) sc (fun _=>(2:σ.K)⁻¹):=by
    rw [ofNat_eq_natCast 2]
    exact (Can.natC 2).inv fun _=>cast_nz.mpr (by decide)
  have y:=PathPaid.scale h t half
  have run:=Ladder.horner 35 h y (phasePaid g a)
    (C:=fun i=>(D i).helperLetter (f i)) (fun i=>(D i).convert _ (seven i))
  exact run.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)
end
end Setup
end
end Deck
end

namespace Deck
noncomputable section
set_option maxHeartbeats 1100000
variable [σ:Venue] (d:Deck)


def tagAt (a j:Nat):σ.K:=d.v.l.selector (j%d.v.q) a
def signedAt (a b j:Nat):σ.K:=CounterSupport.weight d.v.m d.v.a d.v.q a b j
def coeff (s:Nat) (a:σ.K):σ.K:=if s<2 then 0 else if s<d.e.W+2 then a else 0
def rowF (first:Bool) (s j:Nat):σ.K:=
  d.coeff s (d.tagAt (if first then (s-2)/d.v.l.L else (s-2)%d.v.l.L) j)
def helperF (s j:Nat):σ.K:=d.coeff s (d.signedAt ((s-2)/d.v.l.L) ((s-2)%d.v.l.L) j)

theorem zeroCoeff {s:Nat} (h:s<2 ∨ d.e.W+2≤s) (a:σ.K):d.coeff s a=0:=by
  unfold coeff
  split; rfl
  rw [ite_eq_right (by omega)]

def localM (i a:Nat):Op:=S (fun j=>d.tagAt a j • Bare.pull (d.byRow i j)) d.v.q
def localD (i a b:Nat):Op:=S (fun j=>d.signedAt a b j • Bare.pull (d.byHelper i j)) d.v.n
def localRaw (i:Nat):Op:=CubeReturn.raw d.v.l.L (d.localM i) (d.localD i)
def selected:Op:=S (fun i=>d.e.raiseCopy i * d.localRaw i) d.e.H

theorem pairSum (i:Nat):
    S (fun j=>Path.ad (d.localM i (j/d.v.l.L))
      (Path.ad (d.localM i (j%d.v.l.L)) (d.localD i (j/d.v.l.L) (j%d.v.l.L)))) d.e.W=
    d.localRaw i:=by
  rw [show d.e.W=d.v.l.L^2 from rfl,Nat.pow_two,blocks,localRaw,CubeReturn.raw]
  refine S_congr fun a _=>S_congr fun b hb=>?_
  rw [Nat.add_comm (a*d.v.l.L),Nat.mul_comm a,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt hb,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hb]

theorem fiveEq:
    Path.ad (d.e.edge true) (Path.ad (Path.ad (d.rowLetter (d.rowF true))
      (Path.ad (d.rowLetter (d.rowF false)) (d.helperLetter d.helperF))) (d.e.edge false))=
    d.selected:=by
  have r (t:Bool):Blank d.e d.v.q (d.rowF t):=fun _ h _ _=>d.zeroCoeff h _
  have l:Blank d.e d.v.n d.helperF:=fun _ h _ _=>d.zeroCoeff h _
  rw [←d.rowsAsLetters (r true),←d.rowsAsLetters (r false),←d.helperAsLetters l,
      d.e.nested (d.privatePayload d.rowClean _) (d.privatePayload d.rowClean _)
        (d.privatePayload d.helperClean _) (d.apartPayload d.rowRow _ _)
        (d.apartPayload d.rowHelper _ _) (d.apartPayload d.rowHelper _ _),
      EdgeFrame.result,selected]
  refine S_congr fun i _=>congrArg (fun y:Op=>d.e.raiseCopy i*y) ?_
  rw [←d.pairSum]
  refine S_congr fun j hj=>?_
  simp only [payload,(d.laneBlock i hj).1,(d.laneBlock i hj).2,rowF,helperF,coeff,
    ite_eq_right (show ¬j+2<2 by omega),ite_eq_left (show j+2<d.e.W+2 by omega),
    Nat.add_sub_cancel,ite_true,Bool.false_eq_true,ite_false,localM,localD]
namespace Setup
variable {mode:Bool} {ι:Type u} {B:Bench mode ι} {D:ι→Deck}
section
variable (g:Setup B D)
include g
theorem coeffM {s:ι→Nat} {a:ι→σ.K} (v:B.FreeWord s)
    (A:B.PolyMoves (fun i=>(D i).v.k) sc a):
    B.PolyMoves (fun i=>(D i).v.k) sc (fun i=>(D i).coeff (s i) (a i)):=by
  let k i:=(D i).v.k
  have h:=v.grain k
  have w:=((ed g).hw.add (.wc 2)).grain k
  have zero:B.PolyMoves k sc (fun _=>0):=Can.zero
  refine ((h.cmp (.wc 2)).dry.branch ((h.cmp w).dry.branch zero A) zero).congr fun i=>?_
  unfold coeff;repeat' split
  all_goals first|rfl|omega

theorem rowCallable (first:Bool):Callable B D (fun i=>(D i).rowF first):=by
  intro κ c φ E s j hs hj
  have y:Setup c (D ∘ φ):=g.link E
  let k i:=(D (φ i)).v.k
  have one:c.PolyMoves k sc (fun _=>1):=Can.one
  have p:=hs.sub (.wc 2)
  have t:c.FreeWord (fun i=>if first then (s i-2)/(D (φ i)).v.l.L else (s i-2)%(D (φ i)).v.l.L):=by
    cases first
    · exact p.residue y.hL
    exact p.div y.hL
  exact coeffM y hs (chooseM one.neg y.tools (y.hm.grain k) (y.ha.grain k)
    ((hj.residue y.hq).grain k) (t.grain k) (fun i=>(D (φ i)).v.ak) (fun i=>(D (φ i)).v.digits))

theorem helperCallable:Callable B D (fun i=>(D i).helperF):=by
  intro κ c φ E s j hs hj
  have y:Setup c (D ∘ φ):=g.link E
  let k i:=(D (φ i)).v.k
  have p:=hs.sub (.wc 2)
  exact coeffM y hs (weightM y.tools (y.hm.grain k) (y.ha.grain k) (y.hq.grain k)
    ((p.div y.hL).grain k) ((p.residue y.hL).grain k) (hj.grain k)
    (fun i=>(D (φ i)).v.ak) (fun i=>(D (φ i)).v.digits))
end

variable {cl:Paint} {r:Port} {bank:Bank r ι} {hdr:Ty} {head:ι→hdr.Cell} {U F W G P Q:ι→Nat}
theorem fivePaid [Venue.Char0] (g:Setup (antimix mode bank head) D)
    (seven:∀i,(D i).v.p=4)
    (tags:Child mode cl bank (fun i=>(D i).e.tags) P Q)
    (child:Child mode cl bank (fun i=>(D i).rows) U F)
    (hel:Child mode cl bank (fun i=>(D i).aux) W G):
    Executes mode cl bank (fun i=>2^(D i).v.k) head (fun i=>(D i).selected)
      (fun i=>charged (D i) 1 (P i) (U i) (W i))
      (fun i=>charged (D i) 0 (Q i) (F i) (G i)):=by
  have hw:=g.tools.hw
  have q:=CubeReturn.adPaid hw (rowPaid (f:=fun i=>(D i).rowF true) g (rowCallable g true) child)
    (CubeReturn.adPaid hw (rowPaid (f:=fun i=>(D i).rowF false) g (rowCallable g false) child)
      (helperPaid (f:=fun i=>(D i).helperF) g seven (helperCallable g) hel))
  have p:=CubeReturn.adPaid hw ((ed g).edgePaid true tags)
    (CubeReturn.adPaid hw q ((ed g).edgePaid false tags))
  simp only [fiveEq] at p
  exact p.mono (fun _=>by dsimp [charged,e,edges];omega) (fun _=>by dsimp [charged,e,edges];omega)
end Setup
end
end Deck
end
end
end Pro8.CounterSupport.Batch
end


section
open OAI.PowerSaving hiding Line
universe u

namespace Pro8.CounterSupport.Batch
open JointSelector Bare ChargedChart MixedLifts GrayBank GrayMask MarkerBits
open Nat (le_trans le_of_lt le_refl lt_of_lt_of_le pow_le_pow_right two_pow_pos)

section
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing Ty Bench
open Venue hiding cat start
section
section
set_option maxHeartbeats 1200000
noncomputable section

variable [σ:Venue]
namespace Deck
def relabel (d:Deck):Op:=d.e.reset*d.selected

theorem relabel_eq (d:Deck) (f:Line) {x:Nat} (h:d.e.active (d.e.field x)=true):
    d.relabel f x=d.localRaw (d.e.chosen x) f x:=by
  exact d.e.retarget d.localRaw f h

namespace Setup
variable {mode:Bool} {ι:Type u} {cl:Paint} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {U F W G P Q:ι→Nat} {D:ι→Deck}
theorem relabelPaid [Venue.Char0] (g:Setup (antimix mode bank head) D)
    (thin:EdgeFrame.Thin (fun i=>(D i).e))
    (seven:∀i,(D i).v.p=4)
    (tags:Child mode cl bank (fun i=>(D i).e.tags) P Q)
    (child:Child mode cl bank (fun i=>(D i).rows) U F)
    (hel:Child mode cl bank (fun i=>(D i).aux) W G):
    Executes mode cl bank (fun i=>2^(D i).v.k) head (fun i=>(D i).relabel)
      (fun i=>charged (D i) 1 (P i) (U i) (W i)+2^(D i).v.k)
      (fun i=>charged (D i) 0 (Q i) (F i) (G i)):=by
  have p:=g.fivePaid seven tags child hel
  exact (Bare.chain ((ed g).resetPaid thin) p).mono
    (fun _=>Nat.le_refl _) (fun i=>by dsimp;omega)

end Setup
end Deck
end
end

section
open WeightedAdjacency (flip)
set_option maxHeartbeats 800000
namespace Deck
noncomputable section


variable [σ:Venue] (d:Deck)
open CubeReturn

omit σ in
theorem changed (x i j:Nat) (hj:j<d.v.n):
    d.helper (d.byHelper i j x) i=d.v.T j (d.helper x i):=by
  change (x ^^^ 2^d.height i*d.v.toggle j)/2^d.height i%2^d.v.t=
    x/2^d.height i%2^d.v.t ^^^ d.v.toggle j
  rw [Nat.xor_div_two_pow,Nat.mul_div_cancel_left _ (two_pow_pos _),
    Nat.xor_mod_two_pow,Nat.mod_eq_of_lt (d.toggleBound hj)]

def R (i j:Nat):Op:=Bare.pull (d.byRow i j)
def T (i j:Nat):Op:=Bare.pull (d.byHelper i j)
def X (j:Nat):Op:=Match.flip (d.width+j)

theorem unit (i:Nat) (hi:i<d.e.H) (r:Nat) (hr:r<d.v.q):d.R i r*d.R i r=1:=by
  refine Op.point fun f x=>?_
  change f (d.byRow i r (d.byRow i r x))=f x
  rw [d.rawRow _ _ hi _ hr,d.noChange _ _ _ hi hi _ hr,d.rawRow _ _ hi _ hr,crossed]
  simp [move,WeightedAdjacency.flip,Nat.xor_assoc]

theorem share (i:Nat) (hi:i<d.e.H) (r:Nat) (hr:r<d.v.q) (s:Nat) (hs:s<d.v.q):
    Commute (d.R i r) (d.R i s):=by
  refine Op.point fun f x=>?_
  change f (d.byRow i s (d.byRow i r x))=f (d.byRow i r (d.byRow i s x))
  rw [d.rawRow _ _ hi _ hs,d.noChange _ _ _ hi hi _ hr,d.rawRow _ _ hi _ hr,
    d.rawRow _ _ hi _ hr,d.noChange _ _ _ hi hi _ hs,d.rawRow _ _ hi _ hs]
  unfold move WeightedAdjacency.flip
  congr 1;ac0

theorem far (i:Nat) (hi:i<d.e.H) (j:Nat) (hj:j<d.v.n) (r:Nat) (hr:r<d.v.q)
    (ne:r≠d.v.l.home j) (nz:d.v.l.dist (d.v.l.home j) r≠d.v.l.p):
    Commute (d.R i r) (d.T i j):=by
  refine Op.point fun f x=>?_
  change f (d.byHelper i j (d.byRow i r x))=f (d.byRow i r (d.byHelper i j x))
  rw [d.rawRow _ _ hi _ hr,d.rawRow _ _ hi _ hr,d.changed _ _ _ hj,
    (rowLaw d.v hj (d.helper x i)).unchanged hj ne nz]
  unfold byHelper move WeightedAdjacency.flip
  congr 1;ac0

theorem matchRow (i:Nat) (hi:i<d.e.H) (j:Nat) (hj:j<d.v.n):
    d.R i (d.v.l.home j) * d.T i j * d.R i (d.v.l.home j) = d.X j * d.T i j:=by
  refine Op.point fun f x=>?_
  let r:=d.v.l.home j
  let m:=d.v.l.masks r (d.helper x i)
  let p:=d.low+(i*d.v.q+r)
  have hr:=d.v.l.valid j hj
  change f (d.byRow i r (d.byHelper i j (d.byRow i r x)))=f (d.byHelper i j (flip x (d.width+j)))
  rw [d.rawRow _ _ hi _ hr,d.changed _ _ _ hj,d.noChange _ _ _ hi hi _ hr,d.rawRow _ _ hi _ hr]
  have h:d.v.l.masks r (d.v.T j (d.helper x i))= m ^^^ 2^j:=by
    have z:=(rowLaw d.v hj (d.helper x i)).toggle hj
    rw [←z];unfold m r;rw [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  have y:flip (d.byHelper i j (move d.width m (flip x p))) p=move d.width m (d.byHelper i j x):=by
    unfold byHelper move WeightedAdjacency.flip
    rw [←Nat.xor_zero (x ^^^ 2^d.height i*d.v.toggle j ^^^ 2^d.width*m),←Nat.xor_self (2^p)]
    ac0
  change f (move d.width (d.v.l.masks r (d.v.T j (d.helper x i)))
    (flip (d.byHelper i j (move d.width m (flip x p))) p))=_
  rw [h,y,MarkerBits.twice]
  unfold byHelper move WeightedAdjacency.flip
  rw [Nat.pow_add];congr 1;ac0

theorem selection (i:Nat) (hi:i<d.e.H):
    Selection d.v.l.p d.v.l.q d.v.l.L d.v.l.n d.v.l.selector d.v.l.weights d.v.l.home
      (d.R i) (d.T i) d.X:=by
  let l:=d.v.l
  have z (h i:Nat) (hh:h<l.q):
      CubeReturn.g l.L l.selector l.weights h i=gain l.p-2*Nat.cast (l.dist h i):=
    CubeReturn.labels l.large rfl l.inside hh
  refine ⟨l.valid,?_,d.unit i hi,d.share i hi,?_,d.matchRow i hi⟩
  · intro j hj
    rw [z _ _ (l.valid j hj),CubeReturn.Layout.dist,CubeReturn.self_distance,
      natCast_zero,mul_zero]
    exact (apart (add_zero _)).symm
  intro j hj r hr ne
  by_cases a:d.v.l.dist (d.v.l.home j) r=d.v.l.p
  · left
    rw [z _ _ (l.valid j hj),a,gain,diagonal]
  exact Or.inr (d.far i hi j hj r hr ne a)

theorem localRaw_eq (i:Nat) (hi:i<d.e.H):
    d.localRaw i=CubeReturn.mass d.v.p • S (fun j=>Bare.pull (d.byHelper i j) -
      Match.flip (d.width+j)*Bare.pull (d.byHelper i j)) d.v.n:=by
  have h:d.localM i=CubeReturn.marker d.v.l.q d.v.l.selector (d.R i):=by
    funext a
    refine S_congr fun j hj=>?_
    simp only [tagAt,Nat.mod_eq_of_lt (show j<d.v.q from hj)]
    rfl
  rw [localRaw,h]
  exact CubeReturn.nested (d.selection i hi)
end
end Deck
end
end

namespace Deck
section
open WeightedAdjacency (flip)
set_option maxHeartbeats 1200000


variable (d:Deck)

def changes (y:Nat):=Hinge.comb y d.v.toggle d.v.n
def action (x:Nat):=d.changes (x/2^d.width)
def liftAt (x:Nat):=move (d.height (d.e.chosen x)) (d.action x) x

theorem changes_lt (y:Nat):d.changes y<2^d.v.t:=Hinge.combL (fun _ h=>d.toggleBound h) _
theorem action_lt (x:Nat):d.action x<2^d.v.t:=d.changes_lt _
theorem lifted_lt (x:Nat):2^d.height (d.e.chosen x)*d.action x<2^d.width:=
  lt_of_lt_of_le (CubeReturn.fits _ (d.action_lt _)) (pow_le_pow_right (by decide)
    (d.heightBelow (d.e.chosen_lt _)))
theorem liftBound {x:Nat} (hx:x<2^d.v.k):d.liftAt x<2^d.v.k:=
  Nat.xor_lt_two_pow hx (lt_of_lt_of_le (d.lifted_lt _) (pow_le_pow_right (by decide)
    (le_trans d.bound (Nat.sub_le ..))))

theorem liftField (x:Nat):d.e.field (d.liftAt x)=d.e.field x:=d.fieldAfter (d.heightAbove _) _ _
theorem dataHigh (x j:Nat):flip x (d.width+j)/2^d.width=flip (x/2^d.width) j:=by
  rw [WeightedAdjacency.flip,Nat.xor_div_two_pow,Nat.pow_add,
      Nat.mul_div_cancel_left _ (two_pow_pos _)];rfl
theorem acted (x i:Nat) {j:Nat} (hj:j<d.v.n) (hi:i<d.e.H):
    d.action (d.byHelper i j (flip (d.liftAt x) (d.width+j)))=d.action x ^^^ d.v.toggle j:=by
  have z:=lt_of_lt_of_le (CubeReturn.fits _ (d.toggleBound hj))
    (pow_le_pow_right (by decide) (d.heightBelow hi))
  rw [action,byHelper,move,Nat.xor_div_two_pow,Nat.div_eq_of_lt z,Nat.xor_zero,d.dataHigh,
      liftAt,move,Nat.xor_div_two_pow,Nat.div_eq_of_lt (d.lifted_lt x),Nat.xor_zero,changes,MarkerBits.toggle hj]
  rfl

theorem cancel (x:Nat) {j:Nat} (hj:j<d.v.n):
    d.liftAt (d.byHelper (d.e.chosen x) j (flip (d.liftAt x) (d.width+j)))=flip x (d.width+j):=by
  have l:d.e.tags+d.e.bits≤d.width+j:=
    le_trans (le_trans d.low_bound d.middle_bound) (Nat.le_add_right ..)
  have c (i:Nat):d.e.chosen (d.byHelper i j (flip (d.liftAt x) (d.width+j)))=d.e.chosen x:=by
    rw [EdgeFrame.chosen,byHelper,d.fieldAfter (d.heightAbove _),d.e.field_flip _ _ l,d.liftField];rfl
  rw [liftAt,c,d.acted _ _ hj (d.e.chosen_lt _),byHelper,liftAt,crossed]
  have q (k u a:Nat):move k u (move k u a)=a:=by
    simp only [move,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
  rw [Nat.xor_comm,MarkerBits.twice,q]

noncomputable section
variable [σ:Venue]
def openCopy (s _j:Nat):σ.K:=if s=0 then 1 else 0
def plainT (i:Nat):Op:=S (fun j=>Bare.pull (d.byHelper i j)) d.v.n
def plainXT (i:Nat):Op:=S (fun j=>Match.flip (d.width+j)*Bare.pull (d.byHelper i j)) d.v.n
def lifting:Op:=Bare.pull d.liftAt

theorem liftReturn (x:Nat) (f:Line):
    d.plainXT (d.e.chosen x) (d.lifting f) (d.liftAt x)=Binary.cube d.width d.v.n f x:=by
  rw [plainXT,Binary.cube,Op.sum_apply,Op.sum_apply]
  refine S_congr fun j hj=>?_
  exact congrArg f (d.cancel x hj)

theorem activeT {x:Nat} (hx:d.e.active (d.e.field x)=true) (f:Line):
    d.helperLetter openCopy f x=d.plainT (d.e.chosen x) f x:=by
  rw [helperLetter,Op.sum_apply,S_pick (d.e.chosen_lt x)]
  · rw [plainT,Op.sum_apply,Op.sum_apply]
    refine S_congr fun j _=>?_
    simp only [Op.mul_apply,diag_apply,openCopy,code,EdgeFrame.chosen,(d.e.selected hx).1,ite_true,one_mul]
    rfl
  intro i hi ne
  rw [Op.sum_apply]
  exact S_null fun _ _=>by
    rw [Op.mul_apply,diag_apply,openCopy,code,ite_eq_right ((d.e.selected hx).2.1 _ hi ne),zero_mul]

variable {mode:Bool} {ι:Type u} {cl:Paint} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {D:ι→Deck} {b:Bench mode ι}

theorem openCopy_Callable:Callable b D (fun _=>openCopy):=by
  intro κ c φ e s j hs _
  let k (i:κ):=(D (φ i)).v.k
  have one:c.PolyMoves k sc (fun _=>1):=Can.one
  have zero:c.PolyMoves k sc (fun _=>0):=Can.zero
  refine (((sameM hs (.wc 0)).grain k).dry.branch zero one).congr fun i=>?_
  by_cases z:s i=0 <;>simp [bit,openCopy,z]
end
end

section
set_option maxHeartbeats 1200000
noncomputable section



variable [σ:Venue] (d:Deck)

theorem massNZ [Venue.Char0]:CubeReturn.mass d.v.p≠0:=by
  have e:CubeReturn.gain d.v.p≠0:=nonz two_ne_zero (cast_nz.mpr (by have:=d.v.large;omega))
  exact nonz (nonz e e) two_ne_zero

theorem rawRepair [Venue.Char0] (i:Nat) (hi:i<d.e.H):
    d.plainT i - (CubeReturn.mass d.v.p)⁻¹ • d.localRaw i=d.plainXT i:=by
  rw [d.localRaw_eq i hi,←Op.smul_mul_smul,inv_mul_cancel d.massNZ,Op.smul_one, S_sub]
  change d.plainT i-(d.plainT i-d.plainXT i)=d.plainXT i
  symm
  exact apart (by rw [add_comm,sub_eq_add_neg,add_assoc,neg_add_cancel,add_zero])

def repaired:Op:=d.helperLetter openCopy-(CubeReturn.mass d.v.p)⁻¹ • d.relabel
def finalOp:Op:=d.lifting*(d.repaired*d.lifting)

theorem repairedActive [Venue.Char0] (f:Line) {x:Nat} (h:d.e.active (d.e.field x)=true):
    d.repaired f x=d.plainXT (d.e.chosen x) f x:=by
  rw [←d.rawRepair _ (d.e.chosen_lt _)]
  simp only [repaired,Op.sub_apply,Pi.sub_apply,Op.smul_apply,Pi.smul_apply,
    d.relabel_eq _ h,d.activeT h]

theorem finalActive [Venue.Char0] (f:Line) {x:Nat} (h:d.e.active (d.e.field x)=true):
    d.finalOp f x=Binary.cube d.width d.v.n f x:=by
  change d.repaired (d.lifting f) (d.liftAt x)=_
  rw [d.repairedActive _ (by rw [d.liftField];exact h)]
  have e:d.e.chosen (d.liftAt x)=d.e.chosen x:=by rw [EdgeFrame.chosen,d.liftField];rfl
  rw [e,d.liftReturn]

namespace Setup
variable {mode:Bool} {ι:Type u} {cl:Paint} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {U F W G P Q:ι→Nat} {D:ι→Deck}
theorem massPrice [Venue.Char0] (g:Setup (antimix mode bank head) D):
    (antimix mode bank head).Moves (fun i=>(D i).v.p) sc
      (fun i=>(CubeReturn.mass (D i).v.p)⁻¹):=by
  let b:=antimix mode bank head
  have two:b.Moves (fun i=>(D i).v.p) sc (fun _=>(2:σ.K)):=by
    rw [ofNat_eq_natCast 2];exact Can.natC _
  have c:=two.mul g.hp.numeralM
  exact ((c.mul c).mul two).inv (fun i=>(D i).massNZ)

theorem repairPaid [Venue.Char0] (g:Setup (antimix mode bank head) D)
    (thin:EdgeFrame.Thin (fun i=>(D i).e))
    (seven:∀i,(D i).v.p=4)
    (tags:Child mode cl bank (fun i=>(D i).e.tags) P Q)
    (child:Child mode cl bank (fun i=>(D i).rows) U F)
    (hel:Child mode cl bank (fun i=>(D i).aux) W G):
    Executes mode cl bank (fun i=>2^(D i).v.k) head (fun i=>(D i).repaired)
      (fun i=>charged (D i) 1 (P i) (U i) (W i)+496*2^(D i).v.k+
         70*(Slab.rows (D i).v.k (D i).aux*W i))
      (fun i=>charged (D i) 0 (Q i) (F i) (G i)+
         70*(Slab.rows (D i).v.k (D i).aux*G i)):=by
  have p:=relabelPaid g thin seven tags child hel
  have t:=helperPaid (f:=fun _=>openCopy) g seven (openCopy_Callable (D:=D)) hel
  have z:=PathPaid.scale g.tools.hw p (massPrice g)
  refine (PathPaid.diff g.tools.hw t z).mono ?_ (fun _=>by dsimp;omega)
  intro i
  have h:(D i.1).v.p≤2^(D i.1).v.k:=by
    have u:=(D i.1).v.mK
    unfold Node.m at u
    have l:=Nat.lt_two_pow_self (n:=(D i.1).v.k)
    omega
  dsimp
  omega
end Setup
end
end

section
open WeightedAdjacency (flip)
set_option maxHeartbeats 1200000


variable (d:Deck)
def event (j r:Nat):=if GrayMask.count r.testBit d.v.m+1=d.v.p then 2^d.v.h j r else 0

theorem asMask (j:Nat):d.v.toggle j=Hinge.comb (2^d.v.J-1) (d.event j) d.v.J:=by
  suffices ∀n≤d.v.J,CounterSupport.toggle d.v.p d.v.m d.v.a d.v.q j n=
      Hinge.comb (2^d.v.J-1) (d.event j) n from this _ (le_refl _)
  intro n hn
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [CounterSupport.toggle,Hinge.comb,Nat.testBit_two_pow_sub_one,decide_eq_true
      (show n<d.v.J from hn),ite_eq_left rfl,ih (by omega)]
    rfl

theorem event_lt {j r:Nat} (hj:j<d.v.n) (hr:r<d.v.J):d.event j r<2^d.v.k:=by
  rw [event]
  split
  · exact Nat.pow_lt_pow_right (by decide) (lt_of_lt_of_le (d.v.hits _ hj _ hr) d.v.tk)
  exact two_pow_pos _

noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u} {cl:Paint} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {D:ι→Deck} {b:Bench mode ι}
namespace Setup
variable (g:Setup b D)
include g
theorem eventM {j r:ι→Nat} (a:b.FreeWord j) (h:b.FreeWord r)
    (hj:∀i,j i<(D i).v.n) (hr:∀i,r i<(D i).v.J):
    b.PolyMoves (fun i=>(D i).v.k) w (fun i=>(D i).event (j i) (r i)):=by
  let k i:=(D i).v.k
  have addr:=siteM g.tools (g.hp.grain k) (g.hm.grain k) (g.ha.grain k) (g.hq.grain k)
    (a.grain k) (h.grain k) (fun i=>(D i).v.mK) (fun i=>(D i).v.ak) (fun i=>(D i).v.digits)
    (fun i=>(D i).v.ck)
  have p:=g.tools.power addr (fun i=>le_trans
     (le_of_lt ((D i).v.hits _ (hj i) _ (hr i))) (D i).v.tk)
  have q:=sameM ((countM g.tools (g.hm.grain k) (h.grain k) (fun i=>(D i).v.mK)).add (.wc 1)) (g.hp.grain k)
  exact (q.mul p).dry.congr fun i=>by simp only [event,Node.h,bit,decide_eq_true_eq];split <;>simp

theorem toggleM {j:ι→Nat} (a:b.FreeWord j) (hj:∀i,j i<(D i).v.n):
    b.PolyMoves (fun i=>(D i).v.k) w (fun i=>(D i).v.toggle (j i)):=by
  let E:=FreeReads.scan b (fun i=>(D i).v.J)
  have P:Setup _ (D ∘ During.i):=g.link E
  simp only [asMask]
  exact (ed g).kit.comb (W:=fun i=>(D i).event (j i)) g.hJ
    ((g.tools.power g.hJ (fun i=>(D i).v.Jk)).sub (.wc 1)) (fun i=>(D i).v.Jk)
    (fun i _ h=>(D i).event_lt (hj i) h)
    (eventM P (a.transfer E) (scanIndex g.hJ) (fun i=>hj i.i) (fun i=>i.hj))

theorem changesM {y:ι→Nat} (a:b.FreeWord y):
    b.PolyMoves (fun i=>(D i).v.k) w (fun i=>(D i).changes (y i)):=by
  have P:Setup _ (D ∘ During.i):=g.link (FreeReads.scan b (fun i=>(D i).v.n))
  exact (ed g).kit.comb (W:=fun i=>(D i).v.toggle) g.hn a (fun i=>(D i).v.nk)
    (fun i _ h=>lt_of_lt_of_le ((D i).toggleBound h)
      (pow_le_pow_right (by decide) (D i).v.tk))
    (toggleM P (scanIndex g.hn) (fun i=>i.hj))

theorem liftM (T:EdgeFrame.Book b (fun i=>(D i).e))
    (table:b.Now (.a w) (fun i=>Tape.tab (2^(D i).v.n) (D i).changes))
    {x:ι→Nat} (a:b.FreeWord x) (h:∀i,x i<2^(D i).v.k):
    b.FreeWord (fun i=>(D i).liftAt (x i)):=by
  have y:=a.div (g.tools.power (widthM g) (fun i=>le_trans (D i).bound (Nat.sub_le ..)))
  have sizes:=g.tools.power g.hn (fun i=>(D i).v.nk)
  have key:=Can.pick (t:=w) (n:=fun i=>2^(D i).v.n) (fun i=>(D i).changes)
    table (y.residue sizes).toMoves (fun _=>Nat.mod_lt _ (two_pow_pos _))
  have read:b.Now w (fun i=>(D i).action (x i)):=key.congr fun _=>MarkerBits.markerOnly ..
  have word:b.FreeWord (fun i=>(D i).action (x i)):=⟨read.toPoly _,g.tools.hw.mono
    fun i=>le_of_lt (lt_of_lt_of_le ((D i).action_lt _) (pow_le_pow_right (by decide) (D i).v.tk))⟩
  have pow:=g.tools.power ((midM g).add ((EdgeFrame.Book.chosenM T (ed g) a).mul g.ht))
    (fun i=>(D i).offset ((D i).e.chosen_lt _))
  exact (ed g).kit.xor a (pow.mul word) h (fun i=>lt_of_lt_of_le ((D i).lifted_lt _)
    (pow_le_pow_right (by decide) (le_trans (D i).bound (Nat.sub_le ..))))
end Setup



omit σ in
private theorem deckRoom (D:ι→Deck) (e:Nat):
    Dom (fun i=>2^(D i).v.k)
      (fun i=>(2^(D i).v.n+1)*((D i).v.k+2)^e):=by
  let C:=(2*e+2)^(2*e)
  refine ⟨2*C+1,fun i=>?_⟩
  let m:=(D i).v.k-(D i).v.n
  have base:(D i).v.k+2≤(m+2)^2:=by
    have q:(D i).v.k≤m^2:=(D i).margin
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add] at q ⊢
    omega
  have h:((D i).v.k+2)^e≤C*2^m:=by
    have p:=Nat.pow_le_pow_left base e
    rw [←Nat.pow_mul] at p
    exact le_trans p (SpinBlock.poly_bound ..)
  have w:=two_pow_pos (D i).v.n
  rw [Nat.mul_succ,Nat.succ_mul]
  refine Nat.add_le_add (le_trans ?_ (Nat.le_add_right ..)) (Nat.succ_pos _)
  calc
    _ ≤ (2*2^(D i).v.n)*(C*2^m):=Nat.mul_le_mul (by omega) h
    _ = 2*C*2^((D i).v.n+m):=by rw [Nat.pow_add];ac0
    _ ≤ 2*C*2^(D i).v.k:=Nat.mul_le_mul_left _ (pow_le_pow_right (by decide)
      (by have:=(D i).v.nk;unfold m;omega))

theorem Setup.liftingPaid (g:Setup (antimix mode bank head) D)
    (thin:EdgeFrame.Thin (fun i=>(D i).e)):
    Executes mode cl bank (fun i=>2^(D i).v.k) head (fun i=>(D i).lifting)
      (fun i=>2^(D i).v.k) 0:=by
  let b:=antimix mode bank head
  let k i:=(D i).v.k
  let T i:=2^(D i).v.n
  let M i:=(D i).changes
  have size:b.FreeWord T:=g.tools.power g.hn (fun i=>(D i).v.nk)
  obtain ⟨e,pay⟩:=Bare.pedestal (t:=w) (size.grain k) M
    (Setup.changesM (D:=D ∘ During.i) (g.link (FreeReads.scan b T)) (scanIndex size))
  have prep:=pay.weaken (deckRoom D e)
  let z (i:ι):(Ty.p hdr (Ty.a w)).Cell:=(head i,Tape.tab (T i) (M i))
  let c:=antimix mode bank z
  have g':Setup c D:=g.link (FreeReads.extend (t:=Ty.a w) b (fun i=>(z i).2))
  have lookup:c.Now (.a w) (fun i=>Tape.tab (T i) (M i)):=Can.second
  have route:=(Setup.ed g').catalog.statusRoute (cl:=cl) thin (fun i=>(D i).liftAt)
    (fun _ _=>true) (fun i _ h=>(D i).liftBound h)
    (fun {_ _ φ _} E R a h=>⟨Setup.liftM (D:=D ∘ φ) (g'.link E) R (lookup.transfer E) a h,.wc 1⟩)
  have eq:(fun i=>diag (fun _:Nat=>if true then 1 else 0)*Bare.pull (D i).liftAt)=
      (fun i=>(D i).lifting):=by
    refine funext fun i=>Op.point fun f x=>?_
    simp only [lifting,Op.mul_apply,diag_apply,ite_true,one_mul]
  rw [eq] at route
  exact (route.header (head:=head) (Can.id.pair prep)).weaken (Dom.two _) (fun _=>le_refl _)
end
end
end Deck

namespace Deck.Setup
set_option maxHeartbeats 1200000
noncomputable section



variable [σ:Venue] [Venue.Char0] {mode:Bool} {ι:Type u} {cl:Paint} {r:Port}
  {bank:Bank r ι} {hdr:Ty} {head:ι→hdr.Cell} {U F W G P Q:ι→Nat} {D:ι→Deck}

theorem packLift (g:Setup (antimix mode bank head) D)
    (thin:EdgeFrame.Thin (fun i=>(D i).e))
    (seven:∀i,(D i).v.p=4)
    (tags:Child mode cl bank (fun i=>(D i).e.tags) P Q)
    (child:Child mode cl bank (fun i=>(D i).rows) U F)
    (hel:Child mode cl bank (fun i=>(D i).aux) W G):
    Executes mode cl bank (fun i=>2^(D i).v.k) head
      (fun i=>Binary.cube (D i).width (D i).v.n)
      (fun i=>6*(charged (D i) 1 (P i) (U i) (W i)+501*2^(D i).v.k+
         70*(Slab.rows (D i).v.k (D i).aux*W i)))
      (fun i=>6*(charged (D i) 0 (Q i) (F i) (G i)+
         70*(Slab.rows (D i).v.k (D i).aux*G i))):=by
  have p:=repairPaid g thin seven tags child hel
  have lifted:=liftingPaid (cl:=cl) g thin
  have run:=Bare.chain lifted (Bare.chain p lifted)
  have z:=(ed g).coverCube (o:=fun i=>(D i).width) (n:=fun i=>(D i).v.n) thin run
    (fun i=>le_trans (D i).low_bound (D i).middle_bound)
    (fun i f _ h=>(D i).finalActive f h)
  exact z.mono (fun i=>by
    dsimp
    change 6*(_+3*2^(D i.1).v.k)≤_
    omega) (fun i=>by dsimp;omega)

end
end Deck.Setup

section
open WeightedAdjacency (flip)
set_option maxHeartbeats 800000
namespace Drive

variable [σ:Venue] {mode:Bool} {ι:Type u} {r:Port} {bank:Bank r ι}

theorem setup (k:ι→Nat) (hw:Small bank.B fun i=>2^k i):
    ∃hdr:Ty,∃head:ι→hdr.Cell, Can mode bank.B Ty.w hdr k head (fun i=>2^k i) ∧
    SpinBlock.Ready (antimix mode bank head) k ∧ (antimix mode bank head).FreeWord k ∧
    (antimix mode bank head).FreeWord (fun i=>scale (k i)):=by
  let a i:=scale (k i)
  let b:Bench mode ι:=⟨k,w,k⟩
  have hk:b.PolyWord k:=⟨Can.id,.self _⟩
  have ha:b.PolyWord a:=(hk.logarithm hk.small).div (.wc 11)
  have ks:Small bank.B k:=hw.mono fun _=>le_of_lt Nat.lt_two_pow_self
  have data:Can mode bank.B w w k a (fun i=>2^k i):=by
    obtain ⟨d,c⟩:=PolyCan.weaken ha.dry ks (Small.self k)
    refine Can.weaken c ?_
    simpa only [Nat.zero_add,Nat.one_mul] using
      roomCost (k:=k) (n:=fun _=>0) d (fun _=>Nat.zero_le _)
  have start:(antimix mode bank (s:=w) k).FreeWord k:=⟨Can.id,ks⟩
  have prep:=SpinBlock.prepare start hw
  exact ⟨Ty.p (Ty.p w w) SpinBlock.toolsTy,fun i=>((k i,a i),SpinBlock.tools (k i)),
    (Can.id.pair data).pair prep,⟨hw,Can.second⟩,⟨Can.first.fst,ks⟩,⟨Can.first.snd,ha.small.trans ks⟩⟩

end Drive
end
end
end Pro8.CounterSupport.Batch

section
open Nat (le_trans le_of_lt le_refl mul_le_mul_left)
namespace Pro8.CounterSupport.Batch.Drive
open GrayBank
set_option maxHeartbeats 1100000



def bill (u:Nat):Nat:=2^u*rate46 u
def budget (u:Nat):Nat:=rate46 u/10100
def localWork (d:Deck):Nat:=
  6*(charged d 1 0 0 0+501*2^d.v.k+70*(Slab.rows d.v.k d.aux*0))
def localFee (d:Deck) (x y z:Nat):Nat:=
  6*(charged d 0 x y z+70*(Slab.rows d.v.k d.aux*z))
theorem localWork_eq (d:Deck):localWork d=53316*2^d.v.k:=by
  simp only [localWork,charged,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  omega

theorem localFee_le (d:Deck) {x y z r:Nat}
    (a:x≤2^d.e.tags*r) (b:y≤2^d.rows*r) (c:z≤2^d.aux*r):
    localFee d x y z≤2^d.v.k*(7536*r):=by
  have p:=rowsBound (show d.e.tags≤d.v.k from d.e.tags_le) a
  have l:d.low+d.rows+d.aux≤d.v.k:=le_trans d.bound (Nat.sub_le ..)
  have q:=rowsBound (by omega:d.rows≤d.v.k) b
  have s:=rowsBound (by omega:d.aux≤d.v.k) c
  simp only [localFee,charged,Nat.mul_zero,Nat.zero_mul]
  rw [Nat.mul_left_comm (2^d.v.k) 7536]
  omega

theorem subFee {w u:Nat} (c:Nat) (h:10100*rate46 w≤rate46 u):
    c*bill w≤2^w*(c*budget u):=by
  have f:rate46 w≤budget u:=(Nat.le_div_iff_mul_le (by decide:0<10100)).mpr (by omega)
  rw [bill,Nat.mul_left_comm c]
  exact mul_le_mul_left _ (mul_le_mul_left _ f)

def allowance (u c:Nat):=2^u*(7536*(c*budget u))
theorem feeCap (u c:Nat):2^u*(c*budget u)+allowance u c≤c*(3*bill u/4):=by
  have f:7537*(2^u*budget u)≤3*bill u/4:=by
    apply (Nat.le_div_iff_mul_le (by decide:0<4)).mpr
    have m:=mul_le_mul_left (2^u) (show 10100*budget u≤rate46 u from Nat.mul_div_le ..)
    rw [Nat.mul_left_comm (2^u) (10100)] at m
    unfold bill;omega
  apply le_trans _ (mul_le_mul_left c f)
  rw [allowance,Nat.mul_left_comm (2^u) 7536,Nat.mul_left_comm c 7537,Nat.mul_left_comm c (2^u)]
  omega
end Pro8.CounterSupport.Batch.Drive
end

section
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing Ty Bench
open Venue hiding cat start
open Nat (le_trans le_of_lt)
namespace Pro8.CounterSupport.Batch.Drive
open JointSelector Bare ChargedChart MixedLifts GrayBank GrayMask MarkerBits JordanTape
open Pro9.B10.Q64 (Tail)
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 2048
noncomputable section



def ready (u:Nat):Prop:=44≤scale u
theorem starts:Tail ready:=by
  refine ⟨2^(11*44),fun {u} h=>?_⟩
  have p:u≠0:=Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h)
  exact (Nat.le_div_iff_mul_le (by decide:0<11)).mpr ((Nat.le_log2 p).mpr h)
theorem wide (u:Nat):2^u≤bill u:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (grade_pos _))

open Dot.Weave
variable [σ:Venue] {mode:Bool} {cl:Paint}



def ordinaryJob:Call.Plan Unit:=
  ⟨fun _=>0,fun _=>(),fun _=>by decide,fun _=>rfl,fun p=>Match.Arc.cube p.2⟩

theorem smallJob:Call.Finite ordinaryJob mode cl:=by
  intro ι r bank k L _ below
  apply Pro9.B10.Q64.FiniteRows.run (fun n => Match.Arc.cube n) below
  intro i j hj
  simp only [Match.Arc.cube,Op.sum_apply]
  apply Pro9.B10.Q64.FiniteRows.sum
  intro t ht
  exact Pro9.B10.Q64.FiniteRows.read (WeightedAdjacency.valid_flip hj ht)

variable [Venue.Char0]
theorem body:Call.Body ordinaryJob mode cl (fun p=>bill p.2) ready:=by
  intro ι _ f u high
  have ask (x:ι→Nat) (lt:∀i,x i<u i):Child mode cl
      ((Call.branch ordinaryJob cl (fun (p:Unit×Nat)=>bill p.2)).comap f) x 0
      (fun i=>(f i).scalar*bill (x i)):=Call.use () f x lt
  have large (i:ι):44≤scale (u i):=high i
  let bank:=(Call.branch ordinaryJob cl (fun (p:Unit×Nat)=>bill p.2)).comap f
  have hw:Small bank.B (fun i=>2^u i):=Small.self _
  obtain ⟨t,head,prep,tools,hk,ha⟩:=setup (mode:=mode) (bank:=bank) u hw
  let b:=antimix mode bank head
  let fee i:=allowance (u i) (f i).scalar
  let m i:=widthCap (scale (u i))
  let n i:=u i-m i
  have bound (i:ι):m i≤u i:=le_trans (Nat.pow_le_pow_right (by decide)
    (by have:=large i;omega:27+9*scale (u i)≤11*scale (u i))) (span (large i)).1
  have fit (i:ι):n i+m i≤u i:=Nat.le_of_eq (Nat.sub_add_cancel (bound i))
  have hm:b.FreeWord m:=tools.power ((WordIn.wc 27).add ((WordIn.wc 9).mul ha))
    (fun i=>le_trans (le_of_lt Nat.lt_two_pow_self) (bound i))
  have hn:b.FreeWord n:=hk.sub hm
  let D i:=deck7 (large i) (fit i)
  have ok (i:ι):=entry46 (large i) (fit i)
  have q:=tools.power ((WordIn.wc 7).mul ha) (fun i=>by
    change 7*scale (u i)≤u i;rw [Nat.mul_comm];exact (D i).v.digits)
  have g:Deck.Setup b D:=⟨tools,.wc 4,ha,q,hn⟩
  have tags:=ask (fun i=>(D i).e.tags) (fun i=>(ok i).1.1)
  have child:=ask (fun i=>(D i).rows) (fun i=>(ok i).2.1.1)
  have hel:=ask (fun i=>(D i).aux) (fun i=>(ok i).2.2.1.1)
  have spare:=ask m (fun i=>(ok i).2.2.2.1)
  have run:=Deck.Setup.packLift g (sevenThin large fit) (fun _=>rfl) tags child hel
  have paid:Executes mode cl bank (fun i=>2^u i) head
      (fun i=>Binary.cube (D i).width (n i)) (fun i=>53316*2^u i) fee:=by
    refine run.mono (fun i=>Nat.le_of_eq (localWork_eq (D i.1))) ?_
    rintro ⟨i,_⟩
    obtain ⟨x,y,z,_⟩:=ok i
    let c:=(f i).scalar
    exact localFee_le (D i) (subFee c x.2) (subFee c y.2) (subFee c z.2)
  have hi:=Slide.move tools (Deck.Setup.widthM g) hm hn (fun i=>(D i).full)
    (fun i=>by have:=fit i;omega) paid
  have lo:=Binary.cube_paid tools (.wc 0) hm (fun i=>by rw [Nat.zero_add];exact bound i) spare
  have both:=PathPaid.plus hw lo hi
  have eq (i:ι):Binary.cube 0 (m i)+Binary.cube (m i) (n i)=Match.Arc.cube (u i):=by
    simp only [Binary.cube,Match.Arc.cube,Nat.zero_add]
    have z:=Venue.cat Match.flip (m i) (n i)
    rw [show m i+n i=u i by unfold n;have:=bound i;omega] at z
    exact z.symm
  simp only [eq] at both
  refine (both.header (hdr:=Ty.w) (head:=u) (U:=fun i=>2^u i) prep).mono ?_ ?_
  rotate_left
  · rintro ⟨i,_⟩
    let c:=(f i).scalar
    exact le_trans (Nat.add_le_add_right (rowsBound (bound i) (subFee c (ok i).2.2.2.2)) _)
      (feeCap (u i) c)
  rintro ⟨i,_⟩
  have big:80≤grade (u i):=by
    have p:=large i
    unfold scale at p
    unfold grade len;omega
  have m:=Nat.mul_le_mul_left (2^u i) (show 80^3≤rate46 (u i) by
    exact le_trans (Nat.pow_le_pow_left big _) (Nat.pow_le_pow_right (grade_pos _) (by decide)))
  rw [Nat.mul_comm (2^u i)] at m
  dsimp [bill];omega

theorem ordinary46 (mode:Bool) (cl:Paint):
    Can mode (fun i:Nat×Line=>2^i.1) (Ty.p Ty.w (TapeTy cl)) (TapeTy cl)
      (fun i=>(i.1,Tape.tab (2^i.1) i.2))
      (fun i=>Tape.tab (2^i.1) (Match.Arc.cube i.1 i.2))
      (fun i=>2^i.1*rate46 i.1):=
  Call.solve smallJob (fun p=>bill p.2) (fun p=>wide p.2) starts body () id

theorem ordinary (mode:Bool) (cl:Paint):
    Can mode (fun i:Nat×Line=>2^i.1) (Ty.p Ty.w (TapeTy cl)) (TapeTy cl)
      (fun i=>(i.1,Tape.tab (2^i.1) i.2))
      (fun i=>Tape.tab (2^i.1) (Match.Arc.cube i.1 i.2))
      (fun i=>2^i.1*rate128 i.1):=
  (ordinary46 mode cl).mono fun i=>Nat.mul_le_mul_left _ (le_trans
    (Nat.pow_le_pow_left (by unfold grade len;omega : grade i.1≤len i.1) _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)))
end
end Pro8.CounterSupport.Batch.Drive
end

section
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts
open Pro8.CounterSupport.Batch
namespace Pro8.Mark204
open Bench Ty GrayBank
set_option maxHeartbeats 1500000



section
open Pro8.Binary (cube cube_paid)
noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k n a N U V F G:ι→Nat} {A B:ι→Op}
def meter128 (k n:Nat):=2^k*(9+2*rate128 n)

theorem exterior128 [Venue.Char0] (q:SpinBlock.Ready (antimix mode bank head) k)
    (ha:(antimix mode bank head).FreeWord a) (hn:(antimix mode bank head).FreeWord n)
    (room:∀i,a i+n i≤k i-k i/4):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>S (fun j=>mark (a i+j)) (n i)) (fun i=>meter128 (k i) (n i)) 0:=by
  have fit (i:ι):a i+n i≤k i:=Nat.le_trans (room _) (Nat.sub_le ..)
  have lo (i:ι):n i≤k i:=by have:=fit i;omega
  have u:Child mode cl bank n (fun i=>2^n i*rate128 (n i)) 0:=
    Able.of_can (((Drive.ordinary mode cl).reindex (Prod.map n id)).ambient
      ((q.hw.mono (fun i=>Nat.pow_le_pow_right (by decide:0<2) (lo i))).reindex Prod.fst))
  have p:=shearPaid q ha hn fit (fun i=>Nat.le_trans (Nat.le_add_left ..) (room i)) u
  refine p.mono ?_ (by simp)
  rintro ⟨i,_⟩
  simpa only [meter128,Slab.rows,←Nat.mul_assoc (2^(k i-n i)),Nat.pow_sub_mul_pow 2 (lo i),
    Nat.mul_add (2^k i),Nat.mul_left_comm (2^k i) 2,Nat.mul_comm (2^k i) 9]
      using Nat.le_refl (meter128 (k i) (n i))
end
end
def sweepCost (k m t U:Nat):=
  2*meter128 k m+t*(4*(3*U+12*2^k)+2*meter128 k m+2^k+2)+2^k
section
open Bench Ty ShortMark
noncomputable section
variable [σ:Venue] [Venue.Char0] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k m q f a c t W U F:ι→Nat}
theorem Budget.sweep128 (b:Budget mode cl bank (fun i=>2^k i) head W)
    (v:Board (antimix mode bank head) k m q f a)
    (hk:(antimix mode bank head).FreeWord k)
    (hc:(antimix mode bank head).FreeWord c)
    (ht:(antimix mode bank head).FreeWord t)
    (hm:∀i,0<m i) (hq:∀i,0<q i)
    (e:∀i,c i-t i+c i+1=q i) (p:∀i,c i-t i+t i=c i)
    (narrow:∀d:Nat,∃C:Nat,∀i,d*a i≤k i+C)
    (cost:∀i,Pro9.B10.Q64.SquarePanel.LowBall.ball (q i) (c i-t i) * (q i*f i)^2 ≤ 4*2^q i)
    (l:∀i,2^k i*m i≤W i)
    (w:∀i,sweepCost (k i) (m i) (t i) (U i)≤W i)
    {rows:ι→Nat} (ok:∀i,m i*q i≤rows i ∧ 2*f i*rows i≤a i)
    (h:Executes mode cl bank (fun i=>2^k i) head (fun i=>filtered (rows i) (f i) (m i*q i)) U F):
    b.Paid (fun i=>ink (a i) (m i) (zeta (f i) (q i))) (fun i=>12*t i*F i):=by
  obtain ⟨y,z,corner⟩:=v.compact (cl:=cl) hk hc ht hm hq
    (fun i=>by have:=e i;omega) (fun i=>by have:=e i;omega) narrow cost
  have flip:=b.flat (v.switches (cl:=cl)).1
  have boundary:=(b.take y l).minus (flip.wrap (b.take z l))
  let s i:=tracks (m i) (q i) (f i) (a i) (v.pos i) (v.fit i)
  have both:=streamPaid (X:=fun i=>S (s i).x (m i)) (E:=fun i=>S (s i).mark (m i))
    v.tools.hw ht (v.economy ok h) (exterior128 v.tools v.ha v.hm v.room) boundary.program
  simp only [Slots.singleDegree,Slots.truncation] at both
  have take {A:ι→Op} {H G:ι→Nat} (u:Executes mode cl bank (fun i=>2^k i) head A H G)
      (l:∀i,H i+1≤3*(W i+1)) (r:∀i,G i=12*t i*F i):b.Paid A (fun i=>12*t i*F i):=
    u.weaken ⟨3,fun y=>l y.1⟩ (fun y=>Nat.le_of_eq (r y.1))
  have core:=take both (fun i=>by have:=w i;unfold sweepCost at this;omega)
    (fun _=>by rw [←Nat.mul_assoc,Nat.mul_right_comm 4])
  refine ((core.joint (b.take corner l)).congr ?_).fee (fun _=>by simp)
  intro i
  have d:=combined (v.pos i) (v.fit i) (c i) (t i)
  dsimp only at d
  exact (congrArg (fun z=>dense (m i) (q i) (f i) (a i) (t i) + z +
    ink (a i) (m i) (fun j=>cross (f i) (q i) j (c i) (t i))) d).trans
      (by rw [←add_assoc,joinInk (v.pos i) (e i) (p i)])
end
end
end Pro8.Mark204
end

section
open Pro8.CounterSupport.Batch
namespace Pro8.Mark204.Mini


variable {m f k t j x s:Nat}


def invoice (k m f t x:Nat):Nat:=
  672*(m*(2^k*f)+t*(2^k*(x+rate128 m)))

theorem workCap (k:Nat) (hf:1≤f) (hm:0<m) (ht:1≤t) (hj:j≤t) (x:Nat):
    2^k≤invoice k m f t x ∧
    2^k*m≤invoice k m f t x ∧
    m*(2^k*f)≤invoice k m f t x ∧
    sweepCost k m j (2*(2^k*x)+3*2^k)≤invoice k m f t x:=by
  let n:=2^k
  let d:=rate128 m
  let y:=2^k*(x+d)
  have np:1≤n:=Nat.two_pow_pos _
  have dp:1≤d:=Nat.pow_pos (Nat.succ_pos _)
  have ny:n≤y:=Nat.le_mul_of_pos_right _ (show 0<x+d by omega)
  have nx:n*x≤y:=Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  have yn:y≤t*y:=Nat.le_mul_of_pos_left _ ht
  have mn:n≤m*(n*f):=Nat.le_trans (Nat.le_mul_of_pos_right _ hf) (Nat.le_mul_of_pos_left _ hm)
  have mw:n*m≤m*(n*f):=by rw [Nat.mul_comm];exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hf)
  have total:invoice k m f t x=672*(m*(n*f)+t*y):=rfl
  have rate:meter128 k m≤16*y:=by
    change n*(9+2*d)≤16*(n*(x+d))
    rw [Nat.mul_left_comm 16]
    exact Nat.mul_le_mul_left _ (by omega)
  have bound {b c:Nat} (u:b≤c*y):j*b≤c*(t*y):=by
    rw [Nat.mul_left_comm c];exact Nat.mul_le_mul hj u
  have lhs:=bound (b:=4*(3*(2*(n*x)+3*n)+12*n)+2*meter128 k m+n+2) (c:=150) (by omega)
  rw [total]
  change n≤_ ∧ n*m≤_ ∧ m*(n*f)≤_ ∧
    2*meter128 k m+j*(4*(3*(2*(n*x)+3*n)+12*n)+2*meter128 k m+n+2)+n≤_
  omega

theorem feeCap (k m f x s:Nat) (le:j≤t):
    28*(12*j*(2*(s*(2^k*x))))≤s*invoice k m f t x:=by
  have h:j*(2^k*x)≤m*(2^k*f)+t*(2^k*(x+rate128 m)):=
    Nat.le_trans (Nat.mul_le_mul le (Nat.mul_le_mul_left _ (Nat.le_add_right ..))) (Nat.le_add_left ..)
  have e:=Nat.mul_le_mul_left s (Nat.mul_le_mul_left 672 h)
  rw [Nat.mul_left_comm s 672,Nat.mul_left_comm s j] at e
  rw [Nat.mul_assoc 12,Nat.mul_left_comm j 2,←Nat.mul_assoc 12,←Nat.mul_assoc 28]
  exact e

theorem invoiceEq (k m f t x:Nat):
    invoice k m f t x=2^k*(672*(m*f+t*(x+rate128 m))):=by
  rw [Nat.mul_left_comm (2^k) 672,Nat.mul_add (2^k),Nat.mul_left_comm (2^k) m,
    Nat.mul_left_comm (2^k) t];rfl
end Pro8.Mark204.Mini
end

namespace Pro9.B10.Q64.Fixed.Ambient.Pilot

def L (c:Pro8.Label.Panel):=32*c.M*c.b
end Pro9.B10.Q64.Fixed.Ambient.Pilot

section
open OAI.PowerSaving.RAM Bench Ty
open Pro8.JointSelector Pro8.JordanTape
namespace Pro8.CounterSupport.Batch.Drive

variable [σ:Venue] [Venue.Char0]
theorem signed (mode:Bool) (cl:Paint):
    Can mode (fun i:Nat×Line=>2^i.1) (Ty.p Ty.w (TapeTy cl)) (TapeTy cl)
      (fun i=>(i.1,Tape.tab (2^i.1) i.2))
      (fun i=>Tape.tab (2^i.1) (Orbit.standard i.1 i.2)) (fun i=>2^i.1*len i.1^129):=
  Pro9.B10.Q64.CubePrice.liftPoly 128 (ordinary mode cl)
end Pro8.CounterSupport.Batch.Drive
end
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
universe u
open Nat (le_trans le_of_lt le_refl lt_of_lt_of_le pow_le_pow_right two_pow_pos)
open Nat (le_add_right le_mul_of_pos_left mul_le_mul_left le_of_add_right_le)

namespace Pro8.Stream238
section
open JointSelector Bare ChargedChart MixedLifts JordanProduct
open Hinge (chunk)
set_option maxHeartbeats 1400000
noncomputable section


variable [σ:Venue]

def guard (j k:Nat) (w:Op):Op:=if j≤k ∧ k≤j+1 then w else 0

def next (s:Option Bool) (r y c i:Nat) (a b e:Op):Op:=
 let u:=a+guard y c e
 let v:=b-guard c y e
 if s=none then b else if r=0 then (if i=0 then a else 0)
 else if i=0 then (if s.getD false then u else (2:σ.K)⁻¹ • (u+v))
 else if i=r then (2:σ.K)⁻¹ • (u-v) else 0

theorem next_sum (s:Option Bool) (r y c i:Nat) (a b e:Nat→Op) (m:Nat):
 S (fun j=>next s r y c i (a j) (b j) (e j)) m=
 next s r y c i (S a m) (S b m) (S e m):=by
 have g (y c:Nat):S (fun j=>guard y c (e j)) m=guard y c (S e m):=by
   unfold guard
   by_cases h:y≤c ∧ c≤y+1 <;> simp [h,S_zero]
 simp only [next]
 split <;> repeat' first | split | solve | simp only [S_add,S_sub,Op.sum_smul,g,S_zero]

theorem next_mul (s:Option Bool) (r y c i:Nat) (a b e w:Op):
 next s r y c i a b e*w=next s r y c i (a*w) (b*w) (e*w):=by
 have g (y c:Nat):guard y c e*w=guard y c (e*w):=by
   unfold guard
   split <;> rfl
 simp only [next]
 split <;> repeat' first | split | solve | simp only [Op.smul_mul,right_distrib,Op.sub_mul,g,zero_mul]

theorem next_scale (s:Option Bool) (r y c i:Nat) (a b e:σ.K) (w:Op):
 next s r y c i (a • w) (b • w) (e • w) =
 (if s=none then b else if r=0 then (if i=0 then a else 0)
  else Walk.blend (s.getD false) r i (a+Walk.gate y c e) (b-Walk.gate c y e)) • w:=by
 have z:(0:σ.K) • w=0:=Op.point fun _ _=>zero_mul _
 have g (y c:Nat):guard y c (e • w)=Walk.gate y c e • w:=by
   unfold guard Walk.gate
   split <;> simp [z]
 have p (a b:σ.K):(a+b) • w=a • w+b • w:=Op.point fun _ _=>right_distrib ..
 have q (a b:σ.K):(a-b) • w=a • w-b • w:=by
   apply Op.point
   intro f j
   change (a-b)*w f j=a*w f j-b*w f j
   rw [mul_comm,mminus,mul_comm _ a,mul_comm _ b]
 simp only [next,g,Walk.blend]
 split <;> repeat' first | split | solve | simp only [p,q,z,Op.smul_mul_smul]
omit σ
theorem block {a b i j:Nat} (x:i<a) (y:j<b):i*b+j<a*b:=by
 apply lt_of_lt_of_le (Nat.add_lt_add_left y _)
 rw [←Nat.succ_mul]
 exact Nat.mul_le_mul_right _ x

theorem quotient {b j:Nat} (i:Nat) (h:j<b):(i*b+j)/b=i:=by
 rw [Nat.mul_comm,Nat.add_comm,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,Nat.zero_add]

theorem remain {b j:Nat} (i:Nat) (h:j<b):(i*b+j)%b=j:=by
 rw [Nat.mul_comm,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

def states (d t:Nat):=(d+1)*((2*t+1)*(t+1))
def slot (m t i r y p:Nat):=(r*((2*t+1)*(t+1))+(y*(t+1)+p))*m+i
variable {m d t i r y p:Nat}
theorem fits (hi:i<m) (hr:r≤d) (hy:y≤2*t) (hp:p≤t):slot m t i r y p<states d t*m:=
 block (block (Nat.lt_succ_of_le hr) (block (Nat.lt_succ_of_le hy) (Nat.lt_succ_of_le hp))) hi

def applyAt (m t j:Nat) {α:Type} (F:Nat→Nat→Nat→Nat→α):α:=
 let k:=j/m
 let l:=k%((2*t+1)*(t+1))
 F (j%m) (k/((2*t+1)*(t+1))) (l/(t+1)) (l%(t+1))

theorem read_slot (hi:i<m) (hy:y≤2*t) (hp:p≤t) {α:Type}
 (F:Nat→Nat→Nat→Nat→α):applyAt m t (slot m t i r y p) F=F i r y p:=by
 have b:=Nat.lt_succ_of_le hp
 have c:=block (Nat.lt_succ_of_le hy) b
 unfold applyAt slot
 simp only [quotient _ hi,remain _ hi,quotient _ c,remain _ c,quotient _ b,remain _ b]

def advance (p j:Nat):=if j=0 then p else p+1
def done (s:Option Bool) (h r:Nat):Prop:=h=0 ∧ r≠0 ∧ s≠none
instance doneDec (s:Option Bool) (h r:Nat):Decidable (done s h r):=by unfold done;infer_instance
include σ
def edge (s:Option Bool) (h r k:Nat) (a:Op) (l:Nat):Op:=if l=k then (if done s h r then 0 else a) else 0
def accept (s:Option Bool) (h r:Nat) (w:Op):Op:=if done s h r then 0 else w
theorem edge_sum {s:Option Bool}{n k:Nat}(hk:k<n) (h r:Nat) (a:Op) (w:Nat→Op):
 S (fun l=>edge s h r k a l*w l) n=a*accept s h r (w k):=by
 rw [S_pick hk fun l _ hl=>by rw [edge,ite_eq_right hl,zero_mul]]
 unfold edge accept
 rw [ite_eq_left rfl]
 split <;> simp [zero_mul,mul_zero]
end
end

section
open JointSelector Bare ChargedChart MixedLifts JordanProduct Shear
open Hinge (chunk)
set_option maxHeartbeats 1800000
noncomputable section
section
variable [σ:Venue]
section

abbrev Letters:=Nat→Nat→Nat→Nat→Op
variable (A:Letters) (s:Option Bool) (L t:Nat)

def grade (L t x:Nat) (s:Option Bool) (h r y:Nat):σ.K:=
 match s with
 |none=>1
 |some z=>Walk.tree L t x z h r y

theorem grade_step (x h r y:Nat):
 grade L t x s (h+1) r y=
   let c:=t-(h+1)
   let z:=grade L t x s h
   let i:=chunk L x h
   if s=none then z r y else if r=0 then (if i=0 then z r (y+2) else 0) else
     Walk.blend (s.getD false) r i (z r (y+2)+Walk.gate y c (z (r-1) (c+1)))
       (z r y-Walk.gate c y (z (r-1) (c+1))):=by
 cases s
 · rfl
 simp only [grade,Walk.tree,Option.getD,reduceCtorEq,ite_false]

def route (i:Nat) (x:Nat):Nat→Nat→Op
 |0,_=>1
 |h+1,p=>
   let a:=chunk L x h
   A i h p a*route i x h (advance p a)

def weighted (i h p r y:Nat):Op:=
 S (fun x=>grade L t x s h r y • route A L i x h p) (2^(L*h))

theorem sameWord {x z h:Nat} (e:∀j<h,chunk L x j=chunk L z j) (i p r y:Nat):
 grade L t x s h r y=grade L t z s h r y ∧
 route A L i x h p=route A L i z h p:=by
 induction h generalizing p r y with
 | zero=>cases s <;> simp [grade,Walk.tree,route]
 | succ h ih=>
   have a:=ih (fun j hj=>e _ (by omega))
   simp only [grade_step,route,e h (by omega),(a p r (y+2)).1,(a p r y).1,
    (a p (r-1) (t-(h+1)+1)).1,(a (advance p (chunk L z h)) r y).2,and_self]

theorem pushWord (i h p r y:Nat) {a x:Nat} (ha:a<2^L) (hx:x<2^(L*h)):
 let z:=a*2^(L*h)+x
 let c:=t-(h+1)
 let Q:=A i h p a
 let q:=advance p a
 let w (r y:Nat):=Q*(grade L t x s h r y • route A L i x h q)
 grade L t z s (h+1) r y • route A L i z (h+1) p=
 next s r y c a (w r (y+2)) (w r y) (w (r-1) (c+1)):=by
 intro z c Q q w
 have hhigh:chunk L z h=a:=by rw [chunk,field,show z=a*2^(L*h)+x from rfl,quotient a hx,Nat.mod_eq_of_lt ha]
 have low (j:Nat)(hj:j<h):chunk L z j=chunk L x j:=by
   have lt:=Nat.mul_le_mul_left L hj
   rw [Nat.mul_succ] at lt
   rw [chunk,←field_trunc lt,remain a hx];rfl
 have w0 (r y:Nat): w r y=grade L t z s h r y • (Q*route A L i z h q):=by
   have v:=sameWord A s L t low i q r y
   unfold w
   rw [v.1,v.2,Op.mul_smul]
 rw [w0,w0,w0,next_scale,grade_step,route]
 simp only [hhigh]
 rfl

theorem weighted_succ (i h p r y:Nat):
 let c:=t-(h+1)
 let w (a r y:Nat):=A i h p a*weighted A s L t i h (advance p a) r y
 weighted A s L t i (h+1) p r y=
 S (fun a=>next s r y c a (w a r (y+2)) (w a r y) (w a (r-1) (c+1))) (2^L):=by
 intro c w
 unfold weighted
 rw [Nat.mul_succ,Nat.add_comm (L*h),Nat.pow_add,blocks]
 refine S_congr fun a ha=>?_
 unfold w weighted
 rw [S_lmul,S_lmul,S_lmul,←next_sum]
 exact S_congr fun x hx=>pushWord A s L t i h p r y ha hx

theorem weighted_zero (i p r y:Nat):weighted A s L t i 0 p r y=accept s 0 r 1:=by
 have z:(0:σ.K) • (1:Op)=0:=Op.point fun _ _=>zero_mul _
 cases s <;> by_cases h:r=0 <;> simp [weighted,grade,Walk.tree,route,h,accept,done,S,Ranges.fold,Op.smul_one,z] <;> exact plus_zero _

def transition (m h i r y p a l:Nat):Op:=
 let c:=t-(h+1)
 let k (r y:Nat):=slot m t i r y (advance p a)
 let w (r y:Nat):=edge s h r (k r y) (A i h p a) l
 next s r y c a (w r (y+2)) (w r y) (w (r-1) (c+1))

def row (m h z l:Nat):Op:=applyAt m t z fun i r y p=>
 S (fun a=>transition A s t m h i r y p a l) (2^L)

variable {m a d:Nat}
variable (C:Chart (states d t*m) a t)

theorem eval (shape:∀h z l,C.factor h z l=row A s L t m h z l)
 (h i p r y:Nat) (hi:i<m) (hr:r≤d) (hy:y≤2*(t-h)) (hp:p≤t-h) (ht:h≤t):
 accept s h r (word C h (slot m t i r y p))=weighted A s L t i h p r y:=by
 induction h generalizing r y p with
 | zero=>rw [word,weighted_zero]
 | succ h ih=>
   have atSlot (l:Nat):C.factor h (slot m t i r y p) l=
     S (fun a=>transition A s t m h i r y p a l) (2^L):=by
     rw [shape,row,read_slot hi (by omega) (by omega)]
   rw [accept,ite_eq_right (by unfold done;omega),word,weighted_succ]
   simp only [atSlot,S_mul]
   rw [S_comm]
   refine S_congr fun j _=>?_
   simp only [transition,next_mul,next_sum]
   have hq:advance p j≤t-h:=by unfold advance;split <;> omega
   have ev (r y:Nat) (hr:r≤d) (hy:y≤2*(t-h)):
     S (fun l=>edge s h r (slot m t i r y (advance p j)) (A i h p j) l * word C h l)
        (states d t*m)=A i h p j * weighted A s L t i h (advance p j) r y:=by
     rw [edge_sum (fits hi hr (by omega) (by omega)),ih _ r y hr hy hq (by omega)]
   rw [ev _ _ hr (by omega),ev _ _ hr (by omega),ev _ _ (by omega) (by omega)]

def endpoint (m d t:Nat)(B:Nat→Op)(z:Nat):Op:=
 if z/m =d*((2*t+1)*(t+1)) then B (z%m) else 0

theorem consume (B:Nat→Op)
 (shape:∀h z l,C.factor h z l=row A s L t m h z l)
 (last:∀z,C.weight z=endpoint m d t B z) (ht:0<t):
 C.output=S (fun i=>weighted A s L t i t 0 d 0*B i) m:=by
 rw [Chart.output,blocks]
 have hd:d*((2*t+1)*(t+1))<states d t:=by
   exact block (Nat.lt_succ_self d) (Nat.mul_pos (Nat.succ_pos (2*t)) (Nat.succ_pos t))
 rw [S_pick hd fun j _ hne=>by
   rw [←S_zero m]
   exact S_congr fun i hi=>by rw [last,endpoint,quotient _ hi,ite_eq_right hne,mul_zero]]
 refine S_congr fun i hi=>?_
 rw [last,endpoint,remain _ hi,quotient _ hi,ite_eq_left rfl]
 have e:=eval A s L t C shape t i 0 d 0 hi (le_refl _) (Nat.zero_le _) (Nat.zero_le _) (le_refl _)
 rw [accept,ite_eq_right (by unfold done;omega)] at e
 simp only [slot,Nat.zero_mul,Nat.add_zero] at e
 rw [e]
end

section

theorem zeroR (x:Op):Commute x 0:=by rw [Commute,mul_zero,zero_mul]
theorem addR {x a b:Op}(ha:Commute x a)(hb:Commute x b):Commute x (a+b):=by
 rw [Commute,left_distrib,right_distrib,ha.eq,hb.eq]
theorem scaleR (z:σ.K) {x a:Op}(ha:Commute x a):Commute x (z • a):=by
 rw [Commute,Op.smul_mul,Op.mul_smul,ha.eq]

theorem nextR {x a b e:Op}(s:Option Bool)(r y c j:Nat)(ha:Commute x a)(hb:Commute x b)(he:Commute x e):
 Commute x (next s r y c j a b e):=by
 have g (c y:Nat):Commute x (guard c y e):=by unfold guard;split;exact he;exact zeroR _
 have u:=addR ha (g y c)
 have v:=hb.sub_right (g c y)
 simp only [next]
 split
 · exact hb
 split
 · split;exact ha;exact zeroR _
 split
 · split;exact u;exact scaleR _ (addR u v)
 split;exact scaleR _ (u.sub_right v);exact zeroR _

theorem edgeR {s:Option Bool}{x w:Op}(h r k l:Nat)(a:Commute x w):Commute x (edge s h r k w l):=by
 unfold edge;split
 · split;exact zeroR _;exact a
 exact zeroR _

variable {m d a L t:Nat} {A:Letters} {B:Nat→Op}

theorem rowR {x:Op} (s:Option Bool) {h z:Nat} (l:Nat) (hi:z<states d t*m)
 (ha:∀i p j,i<m→p≤t→j<2^L→Commute x (A i h p j)):
 Commute x (row A s L t m h z l):=by
 have hm:0<m:=by cases m with | zero=>simp at hi | succ _=>exact Nat.succ_pos _
 unfold row applyAt
 refine Commute.sum_right _ _ _ fun j hj=>?_
 simp only [transition]
 have g:=ha (z%m) (z/m%((2*t+1)*(t+1))%(t+1)) j
             (Nat.mod_lt _ hm) (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))) hj
 exact nextR _ _ _ _ _ (edgeR _ _ _ _ g) (edgeR _ _ _ _ g) (edgeR _ _ _ _ g)

theorem endpointR {x:Op} {z:Nat} (hi:z<states d t*m)
 (hb:∀i<m,Commute x (B i)):
 Commute x (endpoint m d t B z):=by
 have hm:0<m:=by cases m with | zero=>simp at hi | succ _=>exact Nat.succ_pos _
 unfold endpoint
 split;exact hb _ (Nat.mod_lt _ hm);exact zeroR _

structure Apart (A:Letters)(B:Nat→Op)(m d L t a:Nat):Prop where
 ff : ∀h k i p j i' p' j', h<k→k<t→i<m→p≤t→j<2^L→i'<m→p'≤t→j'<2^L→
    Commute (A i h p j) (A i' k p' j')
 fw : ∀h i p j k,h<t→i<m→p≤t→j<2^L→k<m→Commute (A i h p j) (B k)
 tf : ∀h k z i p j,h≤t→k<t→z<states d t*m→i<m→p≤t→j<2^L→
    Commute (sign (states d t*m) a h z) (A i k p j)
 tw : ∀h z i,h≤t→z<states d t*m→i<m→Commute (sign (states d t*m) a h z) (B i)

def build (f:Apart A B m d L t a)(s:Option Bool):Chart (states d t*m) a t where
 factor:=row A s L t m
 weight:=endpoint m d t B
 ff h k z y z' y' hk kt hz _ hz' _:=by
   refine rowR s y' hz' fun i p j hi hp hj=>Commute.symm ?_
   exact rowR s y hz fun i' p' j' hi' hp' hj'=>(f.ff h k i' p' j' i p j hk kt hi' hp' hj' hi hp hj).symm
 fw h z y u ht hz _ hu:=by
   refine endpointR hu fun i hi=>Commute.symm ?_
   exact rowR s y hz fun i' p' j' hi' hp' hj'=>(f.fw h i' p' j' i ht hi' hp' hj' hi).symm
 tf h k z u v ht kt hz hu _:=rowR s v hu fun i p j=>f.tf h k z i p j ht kt hz
 tw h z u ht hz hu:=endpointR hu fun i=>f.tw h z i ht hz

theorem contract (f:Apart A B m d L t a)(s:Option Bool)(ht:0<t):
 let C:=build f s
 let W:=finish C
 let E:=Path.iter C.earlier t C.marker
 W*E+E*W=(2:σ.K)^(t+1) •
   S (fun i=>S (fun x=>grade L t x s t d 0 • (route A L i x t 0*B i)) (2^(L*t))) m:=by
 intro C W E
 rw [show W*E+E*W=_ from charge C,consume A s L t C B (fun _ _ _=>rfl) (fun _=>rfl) ht]
 simp only [weighted,S_mul,Op.smul_mul]
end

section


def test (s:Option Bool) (h r g v:Nat):σ.K:=if v=g then (if done s h r then 0 else 1) else 0

def gateStep (s:Option Bool) (h t r y p j v:Nat):σ.K:=
 let c:=t-(h+1)
 let k (r y:Nat):=r*((2*t+1)*(t+1))+(y*(t+1)+advance p j)
 let w (r y:Nat):σ.K:=test s h r (k r y) v
 if s=none then w r y else if r=0 then (if j=0 then w r (y+2) else 0)
 else Walk.blend (s.getD false) r j (w r (y+2)+Walk.gate y c (w (r-1) (c+1)))
  (w r y-Walk.gate c y (w (r-1) (c+1)))

variable {m d t a i k:Nat}
theorem edge_case {s:Option Bool} (hi:i<m) (hk:k<m) (h r g v:Nat)(w:Op):
 edge s h r (g*m+i) w (v*m+k)=test s h r g v • (if k=i then w else 0):=by
 have e:v*m+k=g*m+i ↔ v=g ∧ k=i:=by
   constructor
   · intro z
     exact ⟨by rw [←quotient v hk,z,quotient g hi],by rw [←remain v hk,z,remain g hi]⟩
   rintro ⟨rfl,rfl⟩;rfl
 have z (w:Op):(0:σ.K) • w=0:=Op.point fun _ _=>zero_mul _
 unfold edge test
 simp only [e]
 by_cases h:v=g <;> by_cases b:k=i <;> simp [h,b,z] <;> split <;> simp [Op.smul_one,z]
variable (A:Letters) (s:Option Bool) (L:Nat)

def coeff (s:Option Bool) (h t u v j:Nat):σ.K:=
 gateStep s h t (u/((2*t+1)*(t+1))) (u%((2*t+1)*(t+1))/(t+1)) (u%(t+1)) j v

theorem row_case (hi:i<m) (hk:k<m) (h u v:Nat):
 row A s L t m h (u*m+i) (v*m+k)=
 S (fun j=>coeff s h t u v j • (if k=i then A i h (u%(t+1)) j else 0)) (2^L):=by
 unfold row applyAt
 simp only [remain _ hi,quotient _ hi,Nat.mod_mul_left_mod]
 refine S_congr fun j _=>?_
 simp only [transition,slot,edge_case hi hk,next_scale]
 rfl

def paired (A:Letters)(m d t a h u v j:Nat):Op:=
 S (fun i=>sign (states d t*m) a (h+1) (u*m+i)*sign (states d t*m) a h (v*m+i)*
    A i h (u%(t+1)) j) m

def grouped (A:Letters)(s:Option Bool)(L m d t a:Nat):Op:=
 S (fun h=>S (fun u=>S (fun v=>S
  (fun j=>coeff s h t u v j • paired A m d t a h u v j) (2^L)) (states d t)) (states d t)) t

variable {B:Nat→Op}
theorem link_case (f:Apart A B m d L t a) (hi:i<m) (h u v:Nat):
 S (fun k=>link (build f s) h (u*m+i) (v*m+k)) m=
 S (fun j=>coeff s h t u v j •
  (sign (states d t*m) a (h+1) (u*m+i)*sign (states d t*m) a h (v*m+i)*
   A i h (u%(t+1)) j)) (2^L):=by
 rw [S_pick hi]
 · simp only [link,build,row_case A s L hi hi,ite_true,S_lmul,Op.mul_smul]
 intro k hk hne
 have z (c:σ.K):c • (0:Op)=0:=Op.point fun _ _=>mul_zero _
 simp only [link,build,row_case A s L hi hk,ite_eq_right hne,z,S_zero,mul_zero]

theorem grouped_eq (f:Apart A B m d L t a):
 (build f s).earlier=grouped A s L m d t a:=by
 unfold Chart.earlier grouped
 refine S_congr fun h _=>?_
 unfold stage
 rw [blocks]
 refine S_congr fun u _=>?_
 simp only [blocks]
 rw [S_comm]
 refine S_congr fun v _=>?_
 simp only [paired,←Op.sum_smul]
 conv=>rhs;rw [S_comm]
 exact S_congr fun i hi=>link_case A s L f hi h u v
end

section
open Bench Ty Label Label.Panel Label.Motion
section


def home (m d t:Nat):=states d t*m*t+d*((2*t+1)*(t+1))*m
omit σ in
theorem home_room (m d t:Nat):home m d t+m≤states d t*m*(t+1):=by
 have z:d*((2*t+1)*(t+1))<states d t:=
   block (Nat.lt_succ_self d) (Nat.mul_pos (Nat.succ_pos (2*t)) (Nat.succ_pos t))
 rw [home,Nat.add_assoc,←Nat.succ_mul,Nat.mul_succ]
 exact Nat.add_le_add_left (Nat.mul_le_mul_right _ z) _

variable {m a d L t n:Nat} {A:Letters} {B:Gains}

theorem finish_eq (f:Apart A (gain n B) m d L t a) (s:Option Bool):
 finish (build f s)=weighed a (home m d t) m n B:=by
 rw [finish,blocks]
 have hd:d*((2*t+1)*(t+1))<states d t:=
   block (Nat.lt_succ_self d) (Nat.mul_pos (Nat.succ_pos (2*t)) (Nat.succ_pos t))
 rw [S_pick hd fun j _ hne=>by
   rw [←S_zero m]
   exact S_congr fun i hi=>by simp only [build,endpoint,quotient _ hi,ite_eq_right hne,zero_mul]]
 refine S_congr fun i hi=>?_
 simp only [build,endpoint,quotient _ hi,remain _ hi,ite_true,JordanProduct.sign,JordanProduct.bit,home,Nat.add_assoc]

def fee (t s e f:Nat):Nat:=
 let h:=2*t*f+(t+1)*s
 h+2*e+(2*e+h)

section
variable [Venue.Char0] {ι:Type u} {mode:Bool} {cl:Paint} {r:Port} {bank:Bank r ι}
 {hdr:Ty} {head:ι→hdr.Cell}
 {K U V M D W T R H G J sf ef:ι→Nat} {letters:ι→Letters} {pay:ι→Gains}

theorem pathPaid (s:Option Bool)
 (g:Ready (antimix mode bank head) K V)
 (top:(antimix mode bank head).FreeWord W)
 (slots:(antimix mode bank head).FreeWord M)
 (len:(antimix mode bank head).FreeWord T)
 (high:(antimix mode bank head).FreeWord D)
 (size:(antimix mode bank head).FreeWord K)
 (width:(antimix mode bank head).FreeWord fun i=>states (R i) (T i)*M i)
 (place:(antimix mode bank head).FreeWord fun i=>home (M i) (R i) (T i))
 (positive:∀i,0<T i)
 (sep:∀i,Apart (letters i) (gain (K i-D i) (pay i)) (M i) (R i) (H i) (T i) (W i))
 (fit:∀i,W i+states (R i) (T i)*M i*(T i+1)≤K i-D i)
 (space:∀i,D i+M i≤K i/2)
 (zero:∀i j y,M i≤j→pay i j y=0)
 (signal:Signal (antimix mode bank head) M D K pay)
 (startCube:CliffordCNOT.Signed mode cl bank (fun i=>states (R i) (T i)*M i) (fun i _=>sf i))
 (endCube:CliffordCNOT.Signed mode cl bank M (fun i _=>ef i))
 (links:Executes mode cl bank (fun i=>2^K i) head
   (fun i=>grouped (letters i) s (H i) (M i) (R i) (T i) (W i)) U G):
 Executes mode cl bank (fun i=>2^K i) head
   (fun i=>S (fun j=>S (fun x=>grade (H i) (T i) x s (T i) (R i) 0 •
    (route (letters i) (H i) j x (T i) 0*gain (K i-D i) (pay i) j)) (2^(H i*T i))) (M i))
   (fun i=>routeWork (T i) (2^K i) (U i))
   (fun i=>fee (T i) (Slab.rows (K i) (states (R i) (T i)*M i)*sf i)
    (Slab.rows (K i) (M i)*ef i) (G i)):=by
 let C i:=build (sep i) s
 let J i:=states (R i) (T i)*M i
 have cap i:W i+J i*T i+J i≤K i-D i:=by
   rw [Nat.add_assoc,←Nat.mul_succ]
   exact fit i
 have init:Executes mode cl bank (fun i=>2^K i) head (fun i=>(C i).marker)
     (fun i=>3*2^K i) (fun i=>Slab.rows (K i) (J i)*sf i):=by
   have eq i:(C i).marker=Slab.slab (W i) (J i):=by
     unfold Chart.marker JordanProduct.layer Slab.slab
     refine S_congr fun j _=>?_
     change JordanWigner.generator (W i) (J i*0+j) * 1=_
     rw [Nat.mul_zero,Nat.zero_add,mul_one]
   simp only [eq]
   have h:=Slab.signed (head:=head) (k:=K) (n:=J) (a:=W)
     (fun i=>by have:=cap i;omega) g.hw g.tools.power top width startCube
   simp only [one_mul] at h
   exact h
 have useLinks:Executes mode cl bank (fun i=>2^K i) head (fun i=>(C i).earlier) U G:=by
   simp only [C,grouped_eq]
   exact links
 have h:=PathPaid.execute g.hw len useLinks init
 have f:=Motion.paid (W:=pay) g top slots place high size
     (fun i=>by rw [Nat.add_assoc];exact Nat.le_trans (Nat.add_le_add_left (home_room ..) _) (fit i))
     space slots (fun _=>le_refl _) zero signal endCube
 refine Tree.unscalePair g.hw (len.add (.wc 1)) (Bare.chain f h) (Bare.chain h f) ?_
 intro i
 rw [←finish_eq (sep i) s]
 exact contract (sep i) s (positive i)
end
end



def unitSign (s:Option Bool)(j:Nat):σ.K:=if s=none then 1 else if j=0 then 1 else -1

def orient (s:Option Bool)(A:Letters):Letters:=fun i h p j=>unitSign s j • A i h p j

theorem Apart.oriented {A:Letters} {B:Nat→Op} {m d L t a:Nat} (f:Apart A B m d L t a)(s:Option Bool):
 Apart (orient s A) B m d L t a where
 ff h k i q j i' q' j' x y u v w r g e:=
   (scaleR _ (scaleR _ (f.ff h k i q j i' q' j' x y u v w r g e)).symm).symm
 fw h i p j k x y u v w:=(scaleR _ (f.fw h i p j k x y u v w).symm).symm
 tf h k z i p j x y u v w r:=scaleR _ (f.tf h k z i p j x y u v w r)
 tw:=f.tw

theorem oriented (s:Option Bool)(A:Letters)(L i x h p:Nat):
 route (orient s A) L i x h p=
 Venue.P (fun j=>unitSign s (chunk L x j)) h • route A L i x h p:=by
 induction h generalizing p with
 |zero=>exact (Op.smul_one 1).symm
 |succ h ih=>
  rw [route,route,Venue.times]
  simp only [orient,ih,Op.smul_mul,Op.mul_smul]
  rw [←Op.smul_mul_smul,mul_comm]

theorem noTax (A:Letters)(L i x h p:Nat):
 route (orient none A) L i x h p=route A L i x h p:=by
 rw [oriented]
 simp only [unitSign,ite_true,P_one,Op.smul_one]

theorem taxed (s:Bool)(A:Letters)(c:Panel)(i x:Nat):
 route (orient (some s) A) c.L i x c.t 0=c.tax x • route A c.L i x c.t 0:=by
 rw [oriented]
 rfl
end
end
end
end
end Pro8.Stream238

section
open OAI.PowerSaving RAM
open Nat (le_trans le_of_lt le_refl mul_le_mul_left mul_le_mul_right two_pow_pos)
namespace Pro8.Stream238
open Hinge CounterSupport




structure Dense where
  L:Nat
  J:Nat
namespace Dense
variable (v:Dense)

def r:=2*v.L+3+v.J
def P:=2^v.r
def M:=2^v.L*2^v.J
def Q:=v.P-v.M
def t:=3*(2^v.L-1)
def bits:=v.r*v.t
def mark (i p letter:Nat):=v.Q+letter+2^v.L*chunk v.J i p
def off (x j:Nat):=chunk v.r x j+1-v.Q
def clean (n x:Nat):Bool:=decide (Bill.total (v.off x) n=0)
def plain (x:Nat):Bool:=v.clean v.t x
def card:=Rank.before v.plain (2^v.bits)

theorem split:v.P=(8*2^v.L)*v.M:=by
  unfold P r M
  rw [show 8=2^3 by rfl,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  congr 1;omega
theorem reserve:2*v.t*v.M≤v.P:=by
  rw [v.split];exact mul_le_mul_right _ (by unfold t;omega)
theorem posM:0<v.M:=Nat.mul_pos (two_pow_pos _) (two_pow_pos _)
theorem span:v.Q+v.M=v.P:=by
  have z:v.M≤v.P:=by rw [v.split];exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (two_pow_pos _))
  exact Nat.sub_add_cancel z
theorem pos:0<v.Q:=by
  have e:=le_trans (mul_le_mul_right v.M (show 2≤8*2^v.L by have:=two_pow_pos v.L;omega))
    (Nat.le_of_eq v.split.symm)
  have:=v.posM;have:=v.span;omega

theorem mark_lt {a:Nat} (i p:Nat) (h:a<2^v.L):v.mark i p a<v.P:=by
  have e:=mul_le_mul_left (2^v.L) (show chunk v.J i p+1≤2^v.J from Nat.mod_lt _ (two_pow_pos _))
  rw [Nat.mul_succ] at e
  rw [←v.span]
  unfold mark M;omega
theorem marked (i p a:Nat):v.Q≤v.mark i p a:=by unfold mark;omega

theorem read_letter {a:Nat} (i p:Nat) (h:a<2^v.L):
    (v.mark i p a-v.Q)%2^v.L=a:=by
  rw [mark,Nat.add_assoc,Nat.add_sub_cancel_left,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
theorem read_chunk {a:Nat} (i p:Nat) (h:a<2^v.L):
    (v.mark i p a-v.Q)/2^v.L=chunk v.J i p:=by
  rw [mark,Nat.add_assoc,Nat.add_sub_cancel_left,Nat.add_mul_div_left _ _ (two_pow_pos _),
    Nat.div_eq_of_lt h,Nat.zero_add]

theorem clean_iff (n x:Nat):v.clean n x=true ↔ ∀j<n,chunk v.r x j<v.Q:=by
  unfold clean
  rw [decide_eq_true_eq]
  induction n with
  | zero=>simp [Bill.total,Ranges.first]
  | succ n ih=>
    change Bill.total (v.off x) n+v.off x n=0↔_
    rw [Nat.add_eq_zero_iff,ih]
    unfold off
    constructor
    · rintro ⟨w,h⟩ j l
      by_cases e:j=n
      · subst j;omega
      exact w j (by omega)
    intro w
    exact ⟨fun j h=>w j (by omega),by have:=w n (by omega);omega⟩

theorem plain_iff (x:Nat):v.plain x=true ↔ ∀j<v.t,chunk v.r x j<v.Q:=v.clean_iff _ _
end Dense
end Pro8.Stream238

namespace Pro8.Stream238.Dense
open Hinge Walk Label



variable (v:Dense)
def pick (x j:Nat):=chunk v.L x j
def cell (w j:Nat):=chunk v.r w j
def tail (x j:Nat):=active v.L x v.t-active v.L x j
def write (i x w j:Nat):=
  if v.pick x j=0 then v.cell w j else v.mark i (v.tail x (j+1)) (v.pick x j)
def middle (i x w:Nat):=pack v.r v.t (v.write i x w)
def quiet (x w z:Nat):Prop:=∀j<v.t,v.pick x j=0→v.cell w j=v.cell z j
def tag (y j:Nat):=if v.cell y j<v.Q then 0 else (v.cell y j-v.Q)%2^v.L
def unpacked (y:Nat):=pack v.L v.t (v.tag y)
def extract (y j:Nat):=
  if v.tag y j=0 then 0 else
    2^(v.J*v.tail (v.unpacked y) (j+1))*((v.cell y j-v.Q)/2^v.L)
def decode (y:Nat):=Bill.total (v.extract y) v.t
def site (m y:Nat):=min (m-1) (v.decode y)

theorem write_lt (i x w j:Nat):v.write i x w j<2^v.r:=by
  unfold write
  split
  · exact inWord ..
  exact v.mark_lt _ _ (inWord ..)
theorem middle_lt (i x w:Nat):v.middle i x w<2^v.bits:=bound (v.write_lt i x w) _
theorem tag_lt (y j:Nat):v.tag y j<2^v.L:=by
  unfold tag;split;exact two_pow_pos _;exact Nat.mod_lt _ (two_pow_pos _)

variable {v} {w z x i j:Nat}
theorem digit (v:Dense) (i x w:Nat) (h:j<v.t):
    v.cell (v.middle i x w) j=v.write i x w j:=take (v.write_lt i x w) h
theorem paired (v:Dense) (i x w z:Nat):
    v.middle i x w=v.middle i x z ↔ v.quiet x w z:=by
  rw [←unpack (v.middle_lt i x w) (v.middle_lt i x z)]
  constructor
  · intro e j h a
    have t:v.cell (v.middle i x w) j=v.cell (v.middle i x z) j:=e j h
    rw [digit _ _ _ _ h,digit _ _ _ _ h,write,write,ite_eq_left a,ite_eq_left a] at t
    exact t
  intro e j h
  unfold middle; rw [take (v.write_lt i x w) h,take (v.write_lt i x z) h,write,write]
  split;exact e j h (by assumption);rfl

theorem flag (u:v.plain w=true) (i x:Nat) (h:j<v.t):
    v.tag (v.middle i x w) j=v.pick x j:=by
  rw [tag,digit _ _ _ _ h,write]
  split
  · rename_i p
    unfold cell;rw [p,ite_eq_left ((v.plain_iff _).mp u j h)]
  unfold pick;rw [ite_eq_right (Nat.not_lt_of_ge (v.marked ..)),v.read_letter _ _ (inWord ..)]

theorem recover (u:v.plain w=true) (i:Nat) (p:x<2^(v.L*v.t)):
    v.unpacked (v.middle i x w)=x:=by
  apply (unpack (bound (v.tag_lt _) v.t) p).mp
  intro j h;rw [take (v.tag_lt _) h]
  exact flag u i x h

theorem drop (v:Dense) (x:Nat) (h:j<v.t):
    v.tail x j=v.tail x (j+1)+(if v.pick x j=0 then 0 else 1):=by
  have k:active v.L x (j+1)≤active v.L x v.t:=by
    have l (n:Nat):v.t=j+1+n→active v.L x (j+1)≤active v.L x v.t:=by
      intro e;rw [e]
      unfold active Bill.total
      rw [Ranges.cat _ (j+1) n];exact Nat.le_add_right ..
    exact l (v.t-(j+1)) (by omega)
  have g:active v.L x (j+1)=active v.L x j+(if v.pick x j=0 then 0 else 1):=rfl
  unfold tail;omega

theorem retrieve (u:v.plain w=true) (i:Nat) (p:x<2^(v.L*v.t)) (h:j≤v.t):
    Bill.total (v.extract (v.middle i x w)) j+i%2^(v.J*v.tail x j)=
      i%2^(v.J*active v.L x v.t):=by
  induction j with
  | zero=>simp [tail,active,Bill.Prefix.start]
  | succ j ih=>
    rw [←ih (by omega),Bill.Prefix.step,extract,flag u i x h,recover u i p,digit _ _ _ _ h,write,
      drop v x h]
    split
    · simp only [Nat.add_zero]
    rw [v.read_chunk _ _ (show v.pick x j<2^v.L from inWord ..),walk_prefix]
    omega

def Wide (v:Dense) (m:Nat):Prop:=m≤2^(v.J*2^v.L)

theorem read {m:Nat} (u:v.plain w=true) (p:x<2^(v.L*v.t)) (hi:i<m)
    (z:v.Wide m) (g:2^v.L≤active v.L x v.t):v.decode (v.middle i x w)=i:=by
  have r:=retrieve u i p (le_refl v.t)
  have l:=Nat.lt_of_lt_of_le hi (le_trans z
    (Nat.pow_le_pow_right (by decide:0<2) (mul_le_mul_left v.J g)))
  rw [tail,Nat.sub_self,Nat.mul_zero,Nat.pow_zero,Nat.mod_one,Nat.add_zero,Nat.mod_eq_of_lt l] at r
  exact r

theorem chosen {m:Nat} (u:v.plain w=true) (p:x<2^(v.L*v.t)) (hi:i<m)
    (z:v.Wide m) (g:2^v.L≤active v.L x v.t):v.site m (v.middle i x w)=i:=by
  rw [site,read u p hi z g,Nat.min_eq_right (by omega)]

theorem unique {m r:Nat} (u:v.plain w=true) (u':v.plain z=true)
    (p:x<2^(v.L*v.t)) (p':r<2^(v.L*v.t)) (hi:i<m) (hj:j<m)
    (a:v.Wide m) (g:2^v.L≤active v.L x v.t) (e:v.middle i x w=v.middle j r z):
    i=j ∧ x=r ∧ v.quiet x w z:=by
  have f:=(recover u i p).symm.trans ((congrArg v.unpacked e).trans (recover u' j p'))
  subst r
  have h:=(read u p hi a g).symm.trans ((congrArg v.decode e).trans (read u' p hj a g))
  subst j
  exact ⟨rfl,rfl,(v.paired ..).mp e⟩
end Pro8.Stream238.Dense
end

section
open Nat (le_of_lt le_refl le_trans two_pow_pos)
namespace Pro8.Stream238.Arm
open JointSelector Bare ChargedChart MixedLifts JordanProduct Shear Label Label.Panel
set_option maxHeartbeats 1500000
noncomputable section




variable [σ:Venue] (c:Panel) (v:Dense) (p:Route)
structure Match:Prop where
  r:c.r=v.r
  L:c.L=v.L

def swap (i j a d e:Nat):Prop:=
  e<v.Q ∧ d=(if a=0 then e else v.mark i j a)
def valid (i j a d e:Nat):Prop:=match p with
  | .free=> (a=0 ↔ d=e)
  | .coded false=>swap v i j a d e
  | .coded true=>swap v i j a e d
open scoped Classical
def elem (i h j a d e:Nat):Op:=
  if valid v p i j a d e then c.dir i a h (c.LHS p d e) (RHS p d e) else 0
def edge (i h j a d e:Nat):Op:=elem c v p i h j a d e*(c.token h d e).gate
def letters (i h j a:Nat):Op:=S (fun d=>S (edge c v p i h j a d) c.P) c.P
open Resolver DigitArith

variable {c} {i l h k d e z w:Nat}
theorem elemL (hi:i<c.m) (hh:h<c.t) (hd:d<c.P) (he:e<c.P) (j a:Nat):
    Below c.start (elem c v p i h j a d e):=by
  unfold elem
  split
  · exact signL _ hi hh (lim p hd he).1 (lim p hd he).2
  intro u q r s
  rw [Commute,zero_mul,mul_zero]

theorem edgeL (hi:i<c.m) (hh:h<c.t) (hd:d<c.P) (he:e<c.P) (j a:Nat):
    Below c.top (edge c v p i h j a d e):=
  ((elemL v p hi hh hd he j a).mono (Nat.le_add_right ..)).mul
    (Digit.below _ (away hh))

variable [Venue.Char0]
theorem inter (hi:i<c.m) (hl:l<c.m) (u:h<k) (hk:k<c.t)
    (hd:d<c.P) (he:e<c.P) (hz:z<c.P) (hw:w<c.P) (j a j' a':Nat):
    Commute (edge c v p i h j a d e) (edge c v p l k j' a' z w):=by
  have hh:=Nat.lt_trans u hk
  have g:=elemL v p hi hh hd he j a
  have b:=elemL v p hl hk hz hw j' a'
  have x:Commute (elem c v p i h j a d e) (elem c v p l k j' a' z w):=by
    unfold elem
    split <;>split
    · exact other hi hl hh hk (Nat.ne_of_lt u) ..
    all_goals simp only [Commute,zero_mul,mul_zero]
  exact ((x.mul_right (Digit.free _ (Nat.le_add_right ..) _ g)).mul_left
    ((Digit.free _ (Nat.le_add_right ..) _ b).symm.mul_right
      (Digit.free _ (show c.start+c.r*h+c.r≤c.start+c.r*k by
      rw [Nat.add_assoc,←Nat.mul_succ];exact Nat.add_le_add_left (Nat.mul_le_mul_left _ u) _) _
        (Digit.below _ (le_refl _)))))

theorem ff (hi:i<c.m) (hl:l<c.m) (u:h<k) (hk:k<c.t) (j a j' a':Nat):
    Commute (letters c v p i h j a) (letters c v p l k j' a'):=by
  refine Commute.sum_left _ _ _ fun d hd=>Commute.sum_left _ _ _ fun e he=>?_
  refine Commute.sum_right _ _ _ fun z hz=>Commute.sum_right _ _ _ fun w hw=>?_
  exact inter v p hi hl u hk hd he hz hw j a j' a'

theorem fw (i h:Nat) (hl:l<c.m) (j a:Nat):
    Commute (letters c v p i h j a) (Bare.K c.f (c.pos l)):=by
  have g:Below c.start (Bare.K c.f (c.pos l)):=below_K (le_trans (fit hl)
    (le_trans (show c.n≤c.rack.cap from Nat.le_add_right ..) (Nat.le_add_right ..)))
  refine Commute.sum_left _ _ _ fun d _=>Commute.sum_left _ _ _ fun e _=>?_
  refine Commute.mul_left ?_ (Digit.free _ (Nat.le_add_right ..) _ g).symm
  unfold elem;split
  · exact privateK c hl ..
  rw [Commute,mul_zero,zero_mul]

omit [Venue.Char0] in
theorem low (hi:i<c.m) (hk:h<c.t) (j a:Nat):Below c.top (letters c v p i h j a):=by
  intro k l x y
  exact Commute.sum_left _ _ _ fun _ hd=>Commute.sum_left _ _ _ fun _ he=>
    edgeL v p hi hk hd he j a k l x y

theorem split (a:Nat) (q:c.top≤a):
    Apart (letters c v p) (fun i=>Bare.K c.f (c.pos i)) c.m c.d c.L c.t a:=by
  refine ⟨fun _ _ _ _ _ _ _ _ u hk hi _ _ hl _ _=>ff v p hi hl u hk ..,
    fun _ _ _ _ _ _ _ _ _ hl=>fw v p _ _ hl ..,?_,?_⟩
  · intro _ _ _ _ _ _ _ hk _ hi _ _
    exact ((low v p hi hk _ _).tag q _).symm
  intro _ _ _ _ _ hi
  have fit':c.n≤c.top:=le_trans (show c.n≤c.rack.cap from Nat.le_add_right ..)
    (le_trans (show c.rack.cap≤c.start from Nat.le_add_right ..) (Nat.le_add_right ..))
  exact ((below_K (fit hi)).tag (le_trans fit' q) _).symm

theorem splitGain (z:Nat) (B:Gains)
    (q:c.top+states c.d c.t*c.m*(c.t+1)≤z):
    Apart (letters c v p) (gain z B) c.m c.d c.L c.t c.top:=by
  have t:=split (c:=c) v p c.top (le_refl _)
  refine ⟨t.ff,?_,t.tf,?_⟩
  · intro _ _ _ _ _ hk hi _ _ _
    exact (low v p hi hk _ _).gain (le_trans (Nat.le_add_right ..) q) _
  intro h d i hh hd _
  refine tag_gain (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ?_ _) q) _
  exact Nat.lt_of_lt_of_le (different 0 hd (Nat.lt_succ_of_le hh))
    (by rw [JordanProduct.bit,Nat.add_zero];exact le_refl _)
end
end Pro8.Stream238.Arm
end

namespace Pro8.Stream238
open JointSelector Bare ChargedChart MixedLifts JordanProduct Shear
open Hinge (chunk)
set_option maxHeartbeats 1800000
noncomputable section
section
variable [σ:Venue]
open Bench Ty Label Label.Panel Label.Motion
open Resolver DigitArith


namespace Wire
variable (c:Panel) (p:Route)
def stripe (c:Panel)(h x y:Nat):=h*c.q+(x*c.P+y)
def port (i h j x y:Nat):Pin:=
 ⟨c.locAt i j 0,c.locAt i j 1,stripe c h x y,c.switchOff p (stripe c h x y) j⟩

variable {c} {i h j x y:Nat}

omit σ in
theorem safe (hi:i<c.m)(hh:h<c.t)(hj:j≤c.d)(hx:x<c.P)(hy:y<c.P):
 c.rack.safe (port c p i h j x y):=
 ⟨entryBd hi hj (by decide) (Nat.zero_lt_of_lt hh),
  entryBd hi hj (by decide) (Nat.zero_lt_of_lt hh),lt_join hh (lt_join hx hy)⟩

theorem meaning [Venue.Char0] (hj:j≤c.d) (x y i h:Nat):
 (c.dock p).showAt (stripe c h x y) (port c p i h j x y)=
 c.dir i j (c.shard (stripe c h x y)) (c.hand p (stripe c h x y)) (c.glove p (stripe c h x y)):=by
 let r:=stripe c h x y
 rw [Dock.showAt]
 change (if c.switchOff p r j=0 then _ else _)=c.dir i j (c.shard r) (c.hand p r) (c.glove p r)
 by_cases g:j=0
 · rw [g,skip,switchOff,ite_eq_left rfl,ite_eq_right (by decide)]
 by_cases d:c.hand p r=c.glove p r
 · rw [d,same,switchOff,ite_eq_right g,ite_eq_left d,ite_eq_right (by decide)]
 rw [switchOff,ite_eq_right g,ite_eq_right d,ite_eq_left rfl]
 have k (u t:Nat):=beamAt (Nat.pos_of_ne_zero g) hj i u t
 refine Bare.H_compare c.rack.n fun z=>funext fun t=>?_
 rw [Rack.readDir,show c.rack.n=c.n from rfl,rd]
 unfold r at d ⊢
 simp only [Panel.dock,wrist,ite_eq_right d,port,Rack.light,Rack.shift,rack,k];rfl
def g (c:Panel):=states c.d c.t
variable (c) (v:Dense) (s:Option Bool)
open scoped Classical
def scalar (h u w j i x y:Nat):σ.K:=
 if Arm.valid v p i (u%(c.t+1)) j x y then coeff s h c.t u w j * unitSign s j else 0
def twin (h u w i:Nat):Op:=
 JordanProduct.sign (g c*c.m) c.top (h+1) (u*c.m+i) *
 JordanProduct.sign (g c*c.m) c.top h (w*c.m+i)
def raw (h u w j i x y:Nat) (on:Bool):Op:=
 let K:=port c p i h j x y
 let F:=scalar c p v s h u w j i x y • twin c h u w i
 let X:=if on then (Nat.cast K.p:σ.K) • F else F
 X*c.rack.raw K*(c.hook K.p).gate
variable {c} {u w:Nat}
theorem focus [Venue.Char0] (hi:i<c.m)(hh:h<c.t)(hj:j<2^c.L)(hx:x<c.P)(hy:y<c.P):
 (c.loom p).shuttle.couple (c.rack.whorl (raw c p v s h u w j i x y false))
  (c.rack.whorl (raw c p v s h u w j i x y true))=
 (coeff s h c.t u w j * unitSign s j) • (twin c h u w i*Arm.edge c v p i h (u%(c.t+1)) j x y):=by
 let F:=scalar c p v s h u w j i x y • twin c h u w i
 have eq:=reassemble (s:=c.loom p) (u:=port c p i h j x y)
   (safe p hi hh (by unfold d;omega) hx hy) F fun X hX=>
      scaleR _ ((hX.tag (le_refl _) _).mul_right (hX.tag (le_refl _) _))
 refine eq.trans ?_
 change F*((c.dock p).showAt (stripe c h x y) (port c p i h j x y) *
   (c.hook (stripe c h x y)).gate)=_
 rw [meaning p (by unfold d;omega)]
 have q:x*c.P+y<c.q:=lt_join hx hy
 simp only [F,scalar,Arm.edge,Arm.elem,hand,glove,hook,shard,a0,a1,stripe,
   div_join q,mod_join q,div_join hy,mod_join hy]
 split
 · rw [Op.smul_mul]
 rw [Op.zero_smul,zero_mul,zero_mul,mul_zero]
 exact (Op.point fun _ _=>mul_zero _).symm

def pile (c:Panel) (p:Route) (v:Dense) (s:Option Bool)(on:Bool):Op:=
 S (fun h=>S (fun u=>S (fun w=>S (fun j=>S (fun x=>S (fun y=>S
  (fun i=>raw c p v s h u w j i x y on) c.m) c.P) c.P) (2^c.L)) (g c)) (g c)) c.t

theorem reassembleAll [Venue.Char0] (c:Panel):
 (c.loom p).shuttle.couple (c.rack.whorl (pile c p v s false))
  (c.rack.whorl (pile c p v s true))=
 grouped (orient s (Arm.letters c v p)) s c.L c.m c.d c.t c.top:=by
 unfold pile grouped
 rw [Rack.gather,Rack.gather,Shuttle.linear]
 refine S_congr fun h hh=>?_
 rw [Rack.gather,Rack.gather,Shuttle.linear]
 refine S_congr fun u _=>?_
 rw [Rack.gather,Rack.gather,Shuttle.linear]
 refine S_congr fun w _=>?_
 rw [Rack.gather,Rack.gather,Shuttle.linear]
 refine S_congr fun j hj=>?_
 unfold paired orient Arm.letters
 simp only [S_lmul,←Op.sum_smul,Op.mul_smul,←Op.smul_mul_smul]
 rw [Rack.gather,Rack.gather,Shuttle.linear]
 conv=>rhs;rw [S_comm]
 refine S_congr fun x hx=>?_
 rw [Rack.gather,Rack.gather,Shuttle.linear]
 conv=>rhs;rw [S_comm]
 refine S_congr fun y hy=>?_
 rw [Rack.gather,Rack.gather,Shuttle.linear]
 exact S_congr fun i hi=>focus p v s hi hh hj hx hy
end Wire



namespace Wire
open JordanWigner (generator skew)
variable (c:Panel) (p:Route) (v:Dense) (s:Option Bool)
def base (h w:Nat):=g c*c.m*h+w*c.m
def gap (u w:Nat):=(g c+u-w)*c.m
def qTable (h u w j x y:Nat)(on:Bool):Gains:=fun i k=>
 if i=k then if i<c.m then
  let z:=scalar c p v s h u w j i x y
  if on then (Nat.cast (stripe c h x y):σ.K)*z else z
 else 0 else 0
def castRow (h j x y z i:Nat):=if i<c.m then c.rack.row (port c p i h j x y) z else 0
def bend (h u w j x y:Nat):Op:=
 pull (castWire (c.top+base c h w+gap c u w) (gap c u w) c.rack.span c.rack.n (castRow c p h j x y))
def unit (h u w j x y:Nat) (on:Bool):Op:=
 let E:=bend c p h u w j x y
 let A:=fired c.top (base c h w) (gap c u w)
    (meshSeed c.top (base c h w) (gap c u w) (qTable c p v s h u w j x y on))
 (-(E*A*E*(c.hook (stripe c h x y)).gate))
variable {c} {i h u w j x y:Nat}
omit σ in
theorem ge (u:Nat) (hw:w<g c):c.m≤gap c u w:=
 Nat.le_mul_of_pos_left _ (by omega)
omit σ in
theorem hit (h u:Nat)(hw:w<g c):
 base c h w+gap c u w=g c*c.m*(h+1)+u*c.m:=by
 rw [base,gap,Nat.add_assoc,←Nat.add_mul, Nat.add_sub_of_le (by omega),Nat.add_mul,Nat.mul_succ,Nat.add_assoc]
omit σ in
theorem room (hh:h<c.t)(hu:u<g c)(hw:w<g c):
 base c h w+gap c u w+gap c u w≤g c*c.m*(c.t+3):=by
 rw [hit h u hw,Nat.mul_add _ c.t 3]
 have a:g c*c.m*(h+1)≤g c*c.m*c.t:=Nat.mul_le_mul_left (g c*c.m) hh
 have b:=Nat.mul_le_mul_right c.m (le_of_lt hu)
 have e:gap c u w≤g c*c.m+g c*c.m:=by
   rw [gap,←Nat.add_mul]
   exact Nat.mul_le_mul_right _ (by omega)
 omega

omit σ in
theorem cast_bound (hh:h<c.t)(hj:j<2^c.L)(hx:x<c.P)(hy:y<c.P)
 (z i:Nat):castRow c p h j x y z i<2^c.rack.n:=by
 unfold castRow
 split
 · exact Rack.rowL (safe (j:=j) p (by assumption) hh (by unfold d;omega) hx hy) _
 exact Nat.two_pow_pos _

theorem unit_eq [Venue.Char0] (hh:h<c.t)(hw:w<g c)(hj:j<2^c.L)(hx:x<c.P)(hy:y<c.P)(on:Bool):
 unit c p v s h u w j x y on=
 S (fun i=>raw c p v s h u w j i x y on) c.m:=by
 have bound:∀z,z<2^c.rack.span→∀i,i<gap c u w→castRow c p h j x y z i<2^c.rack.n:=
    fun z _ i _=>cast_bound p hh hj hx hy z i
 have low:c.rack.n+c.rack.span≤c.top:=(c.loom p).room.via (c.loom p).top
 dsimp only [unit]
 have Sneg (f:Nat→Op) (n:Nat): -(S f n)=S (fun i=> -(f i)) n:=by
    induction n with
    | zero=>rw [Venue.start,Venue.start,Lean.Grind.AddCommGroup.neg_zero]
    | succ n ih=>rw [Venue.next,Venue.next,neg_plus,ih]
 rw [firedMesh,mesh,S_lmul,S_mul,S_mul,Sneg,←S_prefix _ (ge u hw)]
 refine S_congr fun i hi=>?_
 rw [S_pick hi]
 · rw [qTable,ite_eq_left rfl]
   by_cases a:i<c.m
   · have ne:base c h w+i≠base c h w+gap c u w+i:=by omega
     rw [ite_eq_left a,ite_eq_left a,Op.mul_smul,Op.smul_mul,bend,upperBend bound low hi hi,
       skew _ _ _ ne,neg_mul]
     have shift:Bare.pull (Motion.exchange c.rack.span c.rack.n (castRow c p h j x y) i)=c.rack.raw (port c p i h j x y):=by
       apply congrArg Bare.pull
       funext b
       simp only [Motion.exchange,castRow,ite_eq_left a]
     have ns (v:σ.K) (x:Op):v • (-x)= -(v • x):=Op.point fun _ _=>mul_neg ..
     rw [hit h u hw]
     cases on <;> simp only [raw,twin,JordanProduct.sign,JordanProduct.bit,
       Op.smul_mul,←Op.smul_mul_smul,neg_mul,ns,opp,ite_true,Bool.false_eq_true,ite_false,base,Nat.add_assoc,shift] <;> rfl
   rw [ite_eq_right a,ite_eq_right a,Op.zero_smul,mul_zero,zero_mul,zero_mul,Lean.Grind.AddCommGroup.neg_zero]
 intro k _ ne
 rw [qTable,ite_eq_right (Ne.symm ne),Op.zero_smul]

def units (c:Panel)(p:Route)(v:Dense)(s:Option Bool)(on:Bool):Op:=
 S (fun h=>S (fun u=>S (fun w=>S (fun j=>S (fun x=>S
  (fun y=>unit c p v s h u w j x y on) c.P) c.P) (2^c.L)) (g c)) (g c)) c.t

theorem pile_eq [Venue.Char0] (c:Panel)(on:Bool):
 units c p v s on=pile c p v s on:=by
 refine S_congr fun h hh=>S_congr fun _ _=>S_congr fun w hw=>S_congr fun j hj=>
    S_congr fun x hx=>S_congr fun y hy=>?_
 exact unit_eq p v s hh hw hj hx hy on

theorem meshFull [Venue.Char0] (c:Panel):
 (c.loom p).shuttle.couple (c.rack.whorl (units c p v s false))
  (c.rack.whorl (units c p v s true))=
 grouped (orient s (Arm.letters c v p)) s c.L c.m c.d c.t c.top:=by
 rw [pile_eq,pile_eq,reassembleAll]
end Wire



namespace Wire
variable {mode:Bool} {ι κ:Type u} {b:Bench mode ι} {o:Bench mode κ}
 {φ:κ→ι} {K:ι→Nat} {C:ι→Panel} {V:ι→Dense}
structure Stock (b:Bench mode ι)(K:ι→Nat)(C:ι→Panel)(V:ι→Dense):Prop extends ThinStock b K C where
 matchD:∀i, Arm.Match (C i) (V i)
 space:∀i, (C i).top + g (C i)*(C i).m*((C i).t+3)+(C i).m ≤ K i
 small:∀i, 8*(g (C i)*(C i).m) ≤ K i
 rack:∀i,4*(C i).rack.span≤K i
 countK:∀i,(C i).M≤K i
namespace Stock
variable (q:Stock b K C V)
include q
theorem move (e:o.FreeReads b φ):
 Stock o (fun i=>K (φ i)) (fun i=>C (φ i)) (fun i=>V (φ i)):=
 ⟨q.toThinStock.lift e,fun _=>q.matchD _,fun _=>q.space _,fun _=>q.small _,fun _=>q.rack _,fun _=>q.countK _⟩

theorem rig:Rig b K (fun i=>(C i).rack):=by
  have bdB (i:ι):(C i).b≤(C i).f:=le_mul_of_pos_left _ (by
    have:=(q.shape i).time;unfold Panel.t at *;omega:0<(C i).d)
  exact ⟨⟨q.kit.tools,fun i=>(mul_le_mul_left _ (bdB i)).via (q.kit.fit i),q.depth⟩,
    ((WordIn.wc 2).mul q.kit.f).mul q.m,q.t.mul q.pairs,fun i=>q.countK i,
    fun i=>(le_add_right ..).via (q.shape i).startK,
    fun i=>(le_add_right ..).via (show (C i).rack.span≤K i/2 by have:=q.rack i;omega)⟩

theorem groups:b.FreeWord fun i=>g (C i):=
 (q.d.add (.wc 1)).mul ((((WordIn.wc 2).mul q.t).add (.wc 1)).mul (q.t.add (.wc 1)))
theorem slots:b.FreeWord fun i=>g (C i)*(C i).m:=q.groups.mul q.m

theorem gap_limit (i:ι) {u:Nat} (hu:u<g (C i)) (w:Nat):
  4*gap (C i) u w≤K i:=by
 have e:gap (C i) u w≤g (C i)*(C i).m+g (C i)*(C i).m:=by
   rw [gap,←Nat.add_mul]
   exact Nat.mul_le_mul_right _ (by omega)
 have:=q.small i;omega
end Stock
end Wire



namespace Wire
variable {mode:Bool} {ι κ:Type u} {b:Bench mode ι} {o:Bench mode κ}
 {φ:κ→ι} {K:ι→Nat} {C:ι→Panel} {V:ι→Dense}
variable {I U W J X Y:ι→Nat}
structure Axes (b:Bench mode ι)(K:ι→Nat)(C:ι→Panel)(V:ι→Dense)
    (I U W J X Y:ι→Nat):Prop extends Stock b K C V where
 h:b.FreeWord I
 u:b.FreeWord U
 w:b.FreeWord W
 j:b.FreeWord J
 x:b.FreeWord X
 y:b.FreeWord Y
 hh:∀i,I i<(C i).t
 hu:∀i,U i<g (C i)
 hw:∀i,W i<g (C i)
 hj:∀i,J i<2^(C i).L
 hx:∀i,X i<(C i).P
 hy:∀i,Y i<(C i).P

namespace Axes
variable (q:Axes b K C V I U W J X Y)
include q
theorem lift (e:o.FreeReads b φ):
 Axes o (K ∘ φ) (C ∘ φ) (V ∘ φ) (I ∘ φ) (U ∘ φ) (W ∘ φ) (J ∘ φ) (X ∘ φ) (Y ∘ φ):=
 ⟨q.move e,q.h.transfer e,q.u.transfer e,q.w.transfer e,q.j.transfer e,q.x.transfer e,q.y.transfer e,
   fun _=>q.hh _,fun _=>q.hu _,fun _=>q.hw _,fun _=>q.hj _,fun _=>q.hx _,fun _=>q.hy _⟩

theorem off:b.FreeWord fun i=>base (C i) (I i) (W i):=
 (q.slots.mul q.h).add (q.w.mul q.m)
theorem width:b.FreeWord fun i=>gap (C i) (U i) (W i):=
 ((q.groups.add q.u).sub q.w).mul q.m
theorem pilot:b.FreeWord fun i=>stripe (C i) (I i) (X i) (Y i):=
 (q.h.mul q.pairs).add ((q.x.mul q.P).add q.y)
theorem fit (i:ι):
 (C i).top+base (C i) (I i) (W i)+gap (C i) (U i) (W i)+gap (C i) (U i) (W i)≤K i:=by
 have:=q.space i
 have:=room (q.hh i) (q.hu i) (q.hw i);omega
theorem small_gap (i:ι):4*gap (C i) (U i) (W i)≤K i:=q.gap_limit i (q.hu i) _
theorem stripe_bound (i:ι):stripe (C i) (I i) (X i) (Y i)<(C i).M:=lt_join (q.hh i) (lt_join (q.hx i) (q.hy i))

theorem endpoints (p:Route):
 (b.FreeWord fun i=>(C i).hand p (stripe (C i) (I i) (X i) (Y i))) ∧
 b.FreeWord fun i=>(C i).glove p (stripe (C i) (I i) (X i) (Y i)):=by
 have r:=q.pilot.residue q.pairs
 have d:=r.div q.P
 have e:=r.residue q.P
 cases p with
 |free=>exact ⟨d,e⟩
 |coded a=>cases a
           · exact ⟨q.P,e⟩
           exact ⟨q.P,d⟩

theorem pins (p:Route):
 Pins b (fun i=>(C i).m) (fun i l=>port (C i) p l (I i) (J i) (X i) (Y i)):=by
 intro κ o φ j E R _
 have z:=q.lift E
 have a:=z.endpoints p
 have f:=z.kit.f
 have m:=((WordIn.wc 2).mul f).mul R
 have u (k:Nat):=(m.add ((WordIn.wc k).mul f)).add (z.depth.mul (z.j.sub (.wc 1)))
 exact ⟨u 0,u 1,z.pilot,Panel.Stock.eqF z.j (.wc 0) (.wc 1) (Panel.Stock.eqF a.1 a.2 (.wc 1) (.wc 0))⟩

theorem live (p:Route):
 LiveWire b K (fun i=>gap (C i) (U i) (W i)) (fun i=>(C i).rack.span) (fun i=>(C i).rack.n)
   (fun i=>castRow (C i) p (I i) (J i) (X i) (Y i)):=by
 refine ⟨fun i _ _ l _=>cast_bound p (q.hh i) (q.hj i) (q.hx i) (q.hy i) _ l,?_⟩
 have real:=q.rig.wire (q.pins p) fun i _ hi=>safe p hi (q.hh i)
    (show J i≤(C i).d by have:=q.hj i;unfold Panel.d;omega) (q.hx i) (q.hy i)
 intro κ o φ y j E R H hy _
 have z:=q.lift E
 have r:=real.read E R (H.residue z.m) hy (fun i=>Nat.mod_lt _ (z.shape i).mp)
 have ans:=Panel.Stock.eqF ((H.add (.wc 1)).sub z.m) (.wc 0) r (.wc 0)
 have e (i:κ):castRow (C (φ i)) p (I (φ i)) (J (φ i)) (X (φ i)) (Y (φ i)) (y i) (j i)=
    if j i+1-(C (φ i)).m=0 then (C (φ i)).rack.row
      (port (C (φ i)) p (j i%(C (φ i)).m) (I (φ i)) (J (φ i)) (X (φ i)) (Y (φ i))) (y i)
     else 0:=by
   unfold castRow
   split
   · rename_i l;rw [Nat.mod_eq_of_lt l,ite_eq_left (by omega)]
   rw [ite_eq_right (by omega)]
 simp only [e]
 exact ans

end Axes
variable {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
namespace Axes
variable (q:Axes (antimix mode bank head) K C V I U W J X Y)
include q
theorem bend_paid (p:Route):
 Executes mode cl bank (fun i=>2^K i) head
   (fun i=>bend (C i) p (I i) (U i) (W i) (J i) (X i) (Y i))
     (fun i=>2*2^K i) 0:=by
 have step:=Motion.cast_paid (cl:=cl) q.kit ((q.top.add q.off).add q.width)
    q.width q.rig.span q.rig.n (q.fit)
    (fun i=>by
      have e:(C i).rack.n+(C i).rack.span≤(C i).top:=((C i).loom p).room.via ((C i).loom p).top
      exact e.via ((le_add_right ..).via (le_add_right ..)))
    (fun i=>by have:=q.rack i;have:=q.small_gap i;omega) (q.live p)
 exact step.emit.mono (fun _=>by dsimp;omega) (fun _=>le_refl _)
end Axes
end Wire



namespace Wire
variable {mode:Bool} {ι κ:Type u} {b:Bench mode ι} {o:Bench mode κ}
 {φ:κ→ι} {K:ι→Nat} {C:ι→Panel} {V:ι→Dense}
variable {I U W J X Y:ι→Nat}
variable {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
open PathPaid
open Nat (le_of_add_left_le)
namespace Axes
variable (q:Axes (antimix mode bank head) K C V I U W J X Y)
include q
theorem gate_paid :
 Executes mode cl bank (fun i=>2^K i) head
   (fun i=>((C i).hook (stripe (C i) (I i) (X i) (Y i))).gate)
   (fun i=>2^K i) 0:=by
 let D i:=(C i).hook (stripe (C i) (I i) (X i) (Y i))
 have p (i:ι):(D i).atBit+(D i).width≤K i:=
    (away (c:=C i) (shardL (q.stripe_bound i))).via (by have:=q.space i;omega)
 have k:=q.kit
 let z:=q.pilot.residue q.pairs
 have a:=(q.start.add (q.r.mul (q.pilot.div q.pairs)))
 have f:=q.r
 have u:=(z.residue q.P).residue q.P
 have v:=(z.div q.P).residue q.P
 have t (i:ι):=pow_le_pow_right (by decide:0<2) (le_of_add_left_le (p i))
 have h:=k.xor u v (fun i=>lt_of_lt_of_le (D i).low (t i))
   (fun i=>lt_of_lt_of_le (D i).high (t i))
 have l (i:ι):=Nat.xor_lt_two_pow (D i).low (D i).high
 obtain ⟨E,x⟩:=k.walk
 have r:=k.link E
 have c:=r.read (f.transfer E) (a.transfer E) (fun _=>le_of_add_left_le (p _)) (fun _=>le_of_add_right_le (p _)) x
 have y:=r.xor x ((h.mul (k.tools.power a (fun i=>le_of_add_right_le (p i)))).transfer E) (fun i=>i.hj)
   (fun i=>mask_below (l _) (p _))
 have r0:=Turn.route (cl:=cl) (pos:=fun i t=>update (D i).atBit ((D i).src ^^^ (D i).dst) t)
   (gain:=fun i t=>if field (D i).width (D i).atBit t=(D i).dst then 1 else 0)
   (y.toMoves.pair (test_equal c (v.transfer E))) (fun i _ e=>change_lt e (l i) (p i))
 exact Turn.toE k.hw r0

theorem unit_paid {sf:ι→Nat} (p:Route) (s:Option Bool) (on:Bool)
 (signed:CliffordCNOT.Signed mode cl bank (fun i=>gap (C i) (U i) (W i)) (fun i _=>sf i))
 (weights:Cloth (antimix mode bank head) (fun i=>gap (C i) (U i) (W i)) K
  (fun i=>qTable (C i) p (V i) s (I i) (U i) (W i) (J i) (X i) (Y i) on)):
 Executes mode cl bank (fun i=>2^K i) head
   (fun i=>unit (C i) p (V i) s (I i) (U i) (W i) (J i) (X i) (Y i) on)
     (fun i=>40*2^K i)
     (fun i=>6*(Slab.rows (K i) (gap (C i) (U i) (W i))*sf i)):=by
 have pay:=Motion.strand (cl:=cl) (W:=fun i=>qTable (C i) p (V i) s (I i) (U i) (W i) (J i) (X i) (Y i) on) q.kit q.top q.width q.off
    (fun i=>le_of_add_right_le (q.fit i))
    (fun i=>by have:=q.small_gap i;omega)
    (fun e x y a b=>weights e x y a b)
 have wire:=q.bend_paid (cl:=cl) p
 have fire:=firePaid q.kit q.top q.off q.width q.fit signed pay.emit
 have flip:(antimix mode bank head).Moves (fun _=>0) sc (fun _=> -(1:σ.K)):=Can.one.neg
 have run:=PathPaid.scale q.kit.hw (Bare.chain (Bare.chain (Bare.chain wire fire) wire)
   q.gate_paid) flip
 have neg (x:Op):(-(1:σ.K)) • x= -x:=
   Op.point fun _ _=>by simp only [Op.smul_apply,Op.neg_apply,Pi.smul_apply,Pi.neg_apply,neg_mul,one_mul]
 simp only [neg] at run
 exact run.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)
end Axes
end Wire



namespace Wire
variable {mode:Bool} {ι κ:Type u} {b:Bench mode ι} {o:Bench mode κ}
 {φ:κ→ι} {K:ι→Nat} {C:ι→Panel} {V:ι→Dense}
variable {I U W J X Y:ι→Nat}

def Check (b:Bench mode ι)(P:ι→Prop):Prop:=∃x,b.FreeWord x ∧ ∀i,P i ↔ x i=0
namespace Check
variable {P Q:ι→Prop} {Z T:ι→Nat}
theorem pick {t:Ty} [DecidablePred P] {x y:ι→t.Cell}
 (h:Check b P)(a:b.PolyMoves K t x)(c:b.PolyMoves K t y):
 b.PolyMoves K t fun i=>if P i then x i else y i:=by
 obtain ⟨z,f,v⟩:=h
 refine ((f.toMoves.toPoly _).branch a c).congr fun i=>?_
 simp only [v]
theorem eq (z:b.FreeWord Z)(t:b.FreeWord T):Check b fun i=>Z i=T i:=
 ⟨_,(z.sub t).add (t.sub z),fun _=>by dsimp;omega⟩
theorem lt (z:b.FreeWord Z)(t:b.FreeWord T):Check b fun i=>Z i<T i:=
 ⟨_,(z.add (.wc 1)).sub t,fun _=>by dsimp;omega⟩
theorem le (z:b.FreeWord Z)(t:b.FreeWord T):Check b fun i=>Z i≤T i:=
 ⟨_,z.sub t,fun _=>by dsimp;omega⟩
theorem both (x:Check b P)(y:Check b Q):Check b fun i=>P i ∧ Q i:=by
 obtain ⟨_,a,p⟩:=x
 obtain ⟨_,c,q⟩:=y
 exact ⟨_,a.add c,fun i=>by dsimp;rw [p,q];omega⟩
theorem neg (x:Check b P):Check b fun i=>¬P i:=by
 obtain ⟨z,a,p⟩:=x
 exact ⟨_,(WordIn.wc 1).sub a,fun i=>by dsimp;rw [p];omega⟩
theorem iff (x:Check b P)(y:Check b Q):Check b fun i=>P i ↔ Q i:=by
 obtain ⟨z,a,p⟩:=x
 obtain ⟨t,c,q⟩:=y
 refine ⟨_,(Panel.Stock.eqF a (.wc 0) c ((WordIn.wc 1).sub c)),fun i=>?_⟩
 dsimp;rw [p,q];split <;>omega
end Check

theorem testM (s:Option Bool) (h:b.FreeWord I)(r:b.FreeWord U)(g:b.FreeWord W)(v:b.FreeWord J):
 b.PolyMoves K sc fun i=>test s (I i) (U i) (W i) (J i):=by
 refine (Check.eq v g).pick ?_ Can.zero
 have f:= (Check.eq h (.wc 0)).both (Check.eq r (.wc 0)).neg
 cases s
 · simp only [done,ne_eq,not_true_eq_false,and_false,ite_false]
   exact Can.one
 simp only [done,ne_eq,reduceCtorEq,not_false_eq_true,and_true]
 exact f.pick Can.zero Can.one

theorem gateM {Y:ι→σ.K}(h:b.FreeWord I)(r:b.FreeWord U)(y:b.PolyMoves K sc Y):
 b.PolyMoves K sc fun i=>Walk.gate (I i) (U i) (Y i):=
 ((Check.le h r).both (Check.le r (h.add (.wc 1)))).pick y Can.zero

variable [Venue.Char0]
theorem blendM {A B:ι→σ.K}(s:Bool) (r:b.FreeWord I)(j:b.FreeWord J)
 (a:b.PolyMoves K sc A)(c:b.PolyMoves K sc B):
 b.PolyMoves K sc fun i=>Walk.blend s (I i) (J i) (A i) (B i):=by
 have d:b.PolyMoves K sc fun _=>(2:σ.K)⁻¹:=by
   have z:b.PolyMoves K sc fun _=>(1:σ.K)+1:=Can.one.add Can.one
   simp only [←two_add] at z
   exact z.inv fun _=>two_ne_zero
 refine (Check.eq j (.wc 0)).pick ?_ ((Check.eq j r).pick (d.mul (a.sub c)) Can.zero)
 cases s
 · exact d.mul (a.add c)
 exact a

theorem coeffM {T:ι→Nat}(s:Option Bool)(h:b.FreeWord I)(t:b.FreeWord T)
 (u:b.FreeWord U)(w:b.FreeWord W)(j:b.FreeWord J):
 b.PolyMoves K sc fun i=>coeff s (I i) (T i) (U i) (W i) (J i):=by
 have a:=t.add (.wc 1)
 have g:=(((WordIn.wc 2).mul t).add (.wc 1)).mul a
 have r:=u.div g
 have y:=(u.residue g).div a
 have p:=u.residue a
 have c:=t.sub (h.add (.wc 1))
 have z:=Panel.Stock.eqF j (.wc 0) p (p.add (.wc 1))
 have v {X Y:ι→Nat}(x:b.FreeWord X)(y:b.FreeWord Y):=
   testM (K:=K) s h x ((x.mul g).add ((y.mul a).add z)) w
 have n:=v r (y.add (.wc 2))
 have m:=v r y
 have e:=v (r.sub (.wc 1)) (c.add (.wc 1))
 unfold coeff gateStep
 by_cases S:s=none
 · simp only [S,ite_true]
   subst s; exact m
 simp only [ite_eq_right S]
 exact (Check.eq r (.wc 0)).pick ((Check.eq j (.wc 0)).pick n Can.zero)
    (blendM (s.getD false) r j (n.add (gateM y c e)) (m.sub (gateM c y e)))

omit [Venue.Char0] in
theorem signM (s:Option Bool)(j:b.FreeWord J):
 b.PolyMoves K sc fun i=>unitSign s (J i):=by
 cases s
 · exact Can.one
 exact (Check.eq j (.wc 0)).pick Can.one (PolyCan.neg Can.one)

namespace Axes
variable (q:Axes b K C V I U W J X Y)
include q
omit [Venue.Char0] in
theorem decode : b.FreeWord fun i=>(V i).J:=by
 have h:=q.r.sub (((WordIn.wc 2).mul q.L).add (.wc 3))
 have e (i:ι):(C i).r-(2*(C i).L+3)=(V i).J:=by
   rw [(q.matchD i).r,(q.matchD i).L,Dense.r,Nat.add_sub_cancel_left]
 simp only [e] at h
 exact h
omit [Venue.Char0] in
theorem below (i:ι):(V i).J≤(C i).r:=by rw [(q.matchD i).r,Dense.r];omega

omit [Venue.Char0] in
theorem alpha : b.FreeWord fun i=>2^(V i).L:=by
 have h:=q.kit.tools.power q.L (fun i=>(q.shape i).bdL.via (q.shape i).bdR)
 simp only [fun i=>(q.matchD i).L] at h
 exact h

omit [Venue.Char0] in
theorem quiet : b.FreeWord fun i=>(V i).Q:=by
 have h:=q.P
 unfold Panel.P at h
 simp only [fun i=>(q.matchD i).r] at h
 exact h.sub (q.alpha.mul (q.kit.tools.power q.decode (fun i=>(q.below i).via (q.shape i).bdR)))

omit [Venue.Char0] in
theorem markM {Z:ι→Nat} (z:b.FreeWord Z):
 b.FreeWord fun i=>(V i).mark (Z i) (U i%((C i).t+1)) (J i):=by
 have a:=q.u.residue (q.t.add (.wc 1))
 have l:=q.kit.read q.decode (q.decode.mul a)
  (fun i=>(q.below i).via (q.shape i).bdR)
  (fun i=>(Nat.mul_le_mul (q.below i)
   (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))).via (q.shape i).dimK) z
 exact (q.quiet.add q.j).add (q.alpha.mul l)

omit [Venue.Char0] in
theorem valid {Z:ι→Nat} (z:b.FreeWord Z) (p:Route):
 Check b fun i=>Arm.valid (V i) p (Z i) (U i%((C i).t+1)) (J i) (X i) (Y i):=by
 cases p with
 |free=>exact (Check.eq q.j (.wc 0)).iff (Check.eq q.x q.y)
 |coded a=>
   cases a
   · exact (Check.lt q.y q.quiet).both
       (Check.eq q.x (Panel.Stock.eqF q.j (.wc 0) q.y (q.markM z)))
   exact (Check.lt q.x q.quiet).both
       (Check.eq q.y (Panel.Stock.eqF q.j (.wc 0) q.x (q.markM z)))

open scoped Classical
theorem price (p:Route)(s:Option Bool)(on:Bool):
 Cloth b (fun i=>gap (C i) (U i) (W i)) K
  (fun i=>qTable (C i) p (V i) s (I i) (U i) (W i) (J i) (X i) (Y i) on):=by
 intro κ o φ j t E a d _ _
 have z:=q.lift E
 refine (Check.eq a d).pick ((Check.lt a z.m).pick ?_ Can.zero) Can.zero
 have r:=coeffM (K:=K ∘ φ) s z.h z.t z.u z.w z.j
 have w:=(z.valid a p).pick (r.mul (signM s z.j)) Can.zero
 cases on
 · exact w
 have x:=PolyCan.of_can (FreeWord.numeralM z.pilot)
    ((Small.self (fun i=>K (φ i))).mono fun i=>(le_of_lt (z.stripe_bound i)).via (z.countK i))
 exact x.mul w

omit q in
theorem paid {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}{sf:ι→Nat}
 (z:Axes (antimix mode bank head) K C V I U W J X Y)
 (p:Route) (s:Option Bool) (on:Bool)
 (signed:CliffordCNOT.Signed mode cl bank (fun i=>gap (C i) (U i) (W i)) (fun i _=>sf i)):
 Executes mode cl bank (fun i=>2^K i) head
   (fun i=>unit (C i) p (V i) s (I i) (U i) (W i) (J i) (X i) (Y i) on)
     (fun i=>40*2^K i)
     (fun i=>6*(Slab.rows (K i) (gap (C i) (U i) (W i))*sf i)):=
 z.unit_paid p s on signed (fun e x y a b=>z.price p s on e x y a b)
end Axes
end Wire



namespace Wire
variable {mode:Bool} {ι κ:Type u} {b:Bench mode ι} {o:Bench mode κ}
 {φ:κ→ι} {K:ι→Nat} {C:ι→Panel} {V:ι→Dense}
variable {I U W J X Y:ι→Nat}
def total (c:Panel):=((((c.t*g c)*g c)*2^c.L)*c.P)*c.P
def atXY (c:Panel)(z:Nat):=z/c.P/c.P
def atUW (c:Panel)(z:Nat):=atXY c z/2^c.L
def high (c:Panel)(z:Nat):=atUW c z/g c/g c
def left (c:Panel)(z:Nat):=atUW c z/g c%g c
def right (c:Panel)(z:Nat):=atUW c z%g c
def letter (c:Panel)(z:Nat):=atXY c z%2^c.L
def src (c:Panel)(z:Nat):=z/c.P%c.P
def dst (c:Panel)(z:Nat):=z%c.P
def entry (c:Panel)(p:Route)(v:Dense)(s:Option Bool)(on:Bool)(z:Nat):Op:=
 unit c p v s (high c z) (left c z) (right c z) (letter c z) (src c z) (dst c z) on

theorem launch (c:Panel)(p:Route)(v:Dense)(s:Option Bool)(on:Bool):
 S (entry c p v s on) (total c)=units c p v s on:=by
 unfold total units
 rw [blocks,blocks,blocks,blocks,blocks]
 refine S_congr fun i _=>S_congr fun u hu=>S_congr fun w hw=>S_congr fun j hj=>
    S_congr fun x hx=>S_congr fun y hy=>?_
 simp only [entry,high,left,right,letter,src,dst,atUW,atXY,quotient _ hy,
   quotient _ hx,quotient _ hj,quotient _ hw,quotient _ hu,
   remain _ hy,remain _ hx,remain _ hj,remain _ hw,remain _ hu]

omit σ in
theorem count_pos (c:Panel):0<g c:=Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
omit σ in
theorem high_lt {z:Nat}{c:Panel}(h:z<total c): high c z<c.t:=
 (Nat.div_lt_iff_lt_mul (count_pos c)).2 ((Nat.div_lt_iff_lt_mul (count_pos c)).2
  ((Nat.div_lt_iff_lt_mul (two_pow_pos _)).2 ((Nat.div_lt_iff_lt_mul c.pp).2
    ((Nat.div_lt_iff_lt_mul c.pp).2 h))))

namespace Stock
variable (q:Stock b K C V)
include q
theorem letters:b.FreeWord fun i=>2^(C i).L:=
 q.kit.tools.power q.L fun i=>(q.shape i).bdL.via (q.shape i).bdR
theorem steps:b.FreeWord fun i=>total (C i):=
 (((((q.t.mul q.groups).mul q.groups).mul q.letters).mul q.P).mul q.P)
theorem scan :
 let M i:=total (C i)
 Axes (b.scan M) (K ∘ During.i) (C ∘ During.i) (V ∘ During.i)
  (fun i=>high (C i.i) i.j) (fun i=>left (C i.i) i.j) (fun i=>right (C i.i) i.j)
  (fun i=>letter (C i.i) i.j) (fun i=>src (C i.i) i.j) (fun i=>dst (C i.i) i.j):=by
 intro M
 let z:=q.move (FreeReads.scan b M)
 have a:=scanIndex q.steps
 have b:=a.div z.P
 have c:=b.div z.P
 have d:=c.div z.letters
 have e:=d.div z.groups
 exact ⟨z,e.div z.groups,e.residue z.groups,d.residue z.groups,c.residue z.letters,
   b.residue z.P,a.residue z.P,fun i=>high_lt i.hj,fun _=>Nat.mod_lt _ (count_pos _),
   fun _=>Nat.mod_lt _ (count_pos _),fun _=>Nat.mod_lt _ (two_pow_pos _),
   fun _=>Nat.mod_lt _ (Panel.pp _),fun _=>Nat.mod_lt _ (Panel.pp _)⟩
end Stock
end Wire



namespace Wire
variable {mode:Bool} {ι κ:Type u} {b:Bench mode ι} {o:Bench mode κ}
 {φ:κ→ι} {K:ι→Nat} {C:ι→Panel} {V:ι→Dense}

open CounterSupport.Batch (len)
def work (c:Panel)(k:Nat):=2^k+total c*(40*2^k+2^k+1)
def cost (c:Panel)(k u:Nat):=total c*(6*(u*(2^k*len k^129)))
def Supply (mode:Bool)(cl:Paint){r:Port}(bank:Bank r ι) (K R:ι→Nat):Prop:=
 ∀{κ:Type u} (φ:κ→ι) (M:κ→Nat), (∀i,M i<K (φ i))→
 CliffordCNOT.Signed mode cl (bank.comap φ) M (fun i _=>R (φ i)*(2^M i*len (K (φ i))^129))

omit σ in
theorem flat (u:Nat){n k:Nat} (h:n≤k):
 Slab.rows k n*(u*(2^n*len k^129))=u*(2^k*len k^129):=by
 rw [Slab.rows,Nat.mul_left_comm,←Nat.mul_assoc (2^(k-n)),←Nat.pow_add,Nat.sub_add_cancel h]

namespace Stock
variable {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}{R:ι→Nat}

theorem raw_paid [Venue.Char0] (q:Stock (antimix mode bank head) K C V)
 (sigma:Supply mode cl bank K R) (p:Route)(s:Option Bool)(on:Bool):
 Executes mode cl bank (fun i=>2^K i) head
   (fun i=>units (C i) p (V i) s on) (fun i=>work (C i) (K i)) (fun i=>cost (C i) (K i) (R i)):=by
 let M i:=total (C i)
 let b:=bank.comap (During.i (n:=M))
 let h (i:During M):(Ty.p hdr w).Cell:=(head i.i,i.j)
 let n (i:During M):=gap (C i.i) (left (C i.i) i.j) (right (C i.i) i.j)
 have z:Axes (antimix mode b h) (K ∘ During.i) (C ∘ During.i) (V ∘ During.i)
  (fun i=>high (C i.i) i.j) (fun i=>left (C i.i) i.j) (fun i=>right (C i.i) i.j)
  (fun i=>letter (C i.i) i.j) (fun i=>src (C i.i) i.j) (fun i=>dst (C i.i) i.j):=q.scan
 have down (i:During M):n i<K i.i:=by
   have l:4*n i≤K i.i:=z.small_gap i
   have:=Nat.lt_of_lt_of_le (q.shape i.i).mp (q.shape i.i).bdM
   omega
 have run:=z.paid p s on (sigma During.i n down)
 have agg:=dynamic_sum (F:=fun i=>entry (C i) p (V i) s on)
    (W:=fun i=>40*2^K i) (Z:=fun i=>6*(R i*(2^K i*len (K i)^129)))
    q.kit.hw q.steps (run.mono (fun _=>le_refl _)
       (fun i=>Nat.le_of_eq (congrArg (6*·) (flat _ (le_of_lt (down i.1))))))
 simp only [launch] at agg
 exact agg
end Stock
end Wire
end
end
end Pro8.Stream238

section
open Nat (le_of_add_left_le le_of_add_right_le)
open Bench Ty
namespace Pro8.Stream238.Wire.Stock
open Label Label.Panel Label.Motion
set_option maxHeartbeats 1900000
open Pro8 JointSelector Bare Shear Resolver Motion MixedLifts PathPaid
noncomputable section

variable [σ:Venue]
variable {ι:Type u}{mode:Bool}{C:ι→Panel}{K U V:ι→Nat}
 {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
variable {D:ι→Dense}
variable (q:Stock (antimix mode bank head) K C D)



include q
theorem swap (p:Route):
    Shuttle.Series mode cl bank head (fun i=>2^K i) (fun i=>(C i).rack.m)
      (fun i=>((C i).loom p).shuttle.swap) (fun i=>2^K i):=by
  let E:=FreeReads.scan (antimix mode bank head) (fun i=>(C i).M)
  have h:=q.move E
  have u:=scanIndex q.rig.m
  have d:=(u.residue h.pairs).div h.P
  have e:=(u.residue h.pairs).residue h.P
  have D:((antimix mode bank head).scan (fun i=>(C i).M)).FreeWord
      (fun z=>(C z.i).hand p z.j) ∧
    ((antimix mode bank head).scan (fun i=>(C i).M)).FreeWord
      (fun z=>(C z.i).glove p z.j):=by
    cases p with
    | free =>exact ⟨d,e⟩
    | coded t => cases t;exact ⟨h.P,e⟩;exact ⟨h.P,d⟩
  have L {a:During (fun i=>(C i).M)→Nat}
      (x:((antimix mode bank head).scan (fun i=>(C i).M)).FreeWord a):=
    h.rig.cap.add (h.depth.mul ((u.div h.pairs).add (h.t.mul x)))
  exact Dock.paid (D:=fun i=>(C i).dock p) q.rig (fun i=>(q.shape i).startK)
    (L (Panel.Stock.eqF D.1 D.2 h.P D.1)) (L D.2)
theorem mount
 (h:Executes mode cl bank (fun i=>2^K i) head (fun i=>Bare.T (C i).M (C i).b) U V):
 Executes mode cl bank (fun i=>2^K i) head (fun i=>(C i).rack.base) (fun i=>U i+2*2^K i) V:=by
 obtain ⟨E,ix⟩:=q.kit.walk
 have a (i:ι):(C i).rack.n+(C i).rack.block≤K i:=by
   have u:=q.rig.room i;unfold Rack.cap Rack.span at u;omega
 have n:=q.kit.tools.power q.rig.block (fun i=>le_of_add_left_le (a i))
 let P i (_:Nat):=(C i).rack.n
 obtain ⟨p,u⟩:=puncture (p:=fun t=>P t.i) (x:=During.j) (N:=fun t=>(C t.i).rack.block) (q.kit.link E).tools (n.transfer E) (q.rig.n.transfer (f:=During.i) E)
    (fun t=>le_of_add_right_le (a t.i)) ix
 have b i t:=Choice.ports (p:=P i) (t:=t) (Slab.dyadic (a i))
 have L:=Turn.toE (mode:=mode) (head:=head) (cl:=cl) (A:=fun i=>Bare.pull (Bare.pack (C i).rack.block (P i)))
   q.kit.hw (Turn.pull (pos:=fun i=>Bare.pack (C i).rack.block (P i)) p (fun i t x=>(b i t x).1))
 have R:=Turn.toE (mode:=mode) (head:=head) (cl:=cl) (A:=fun i=>Bare.pull (Bare.unpack (C i).rack.block (P i)))
   q.kit.hw (Turn.pull (pos:=fun i=>Bare.unpack (C i).rack.block (P i)) u (fun i t x=>(b i t x).2))
 simp only [Rack.carryK]
 exact (Bare.chain (Bare.chain L h) R).mono
   (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)

theorem links_paid [Venue.Char0] {R:ι→Nat}
 (sigma:Supply mode cl bank K R)
 (pilot:Executes mode cl bank (fun i=>2^K i) head (fun i=>Bare.T (C i).M (C i).b) U V)
 (p:Route)(s:Option Bool):
 Executes mode cl bank (fun i=>2^K i) head
   (fun i=>grouped (orient s (Arm.letters (C i) (D i) p)) s (C i).L (C i).m (C i).d (C i).t (C i).top)
   (fun i=>allWork (2^K i) (C i).M (U i+2*2^K i) (work (C i) (K i)))
   (fun i=>5*(4*V i+3*cost (C i) (K i) (R i))):=by
 have mark flag:=PathPaid.steerM q.kit.hw (q.mount (U:=U) (V:=V) pilot) (q.raw_paid sigma p s flag)
 have run:=Shuttle.couple_paid (C:=fun i=>((C i).loom p).shuttle) q.kit.hw q.rig.m
     (fun i=>Nat.le_trans (q.countK i) (Nat.le_of_lt Nat.lt_two_pow_self))
     (fun i=>Nat.mul_pos (q.shape i).time (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)))
     (q.swap p) (mark false) (mark true)
 have e i:=meshFull p (D i) s (C i)
 unfold Rack.whorl Scheme.steer at e
 simp only [e] at run
 exact run
end
end Pro8.Stream238.Wire.Stock
end
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Bench Ty
universe u
open Nat (le_of_lt le_refl le_trans two_pow_pos zero_le)
open Nat (le_trans le_of_lt le_refl pow_le_pow_right two_pow_pos)

namespace Pro8.Stream238.Arm
open JointSelector Bare ChargedChart MixedLifts JordanProduct Shear Label Label.Panel
open scoped Classical
section
set_option maxHeartbeats 1500000
noncomputable section



variable [σ:Venue] (c:Panel) (b:Dense) (p:Route)
def path (i x:Nat):Nat→Op
 |0=>1
 |j+1=>letters c b p i j (b.tail x (j+1)) (c.pick x j)*path i x j

def trace (i x w v:Nat):Nat→Op
 |0=>1
 |j+1=>elem c b p i j (b.tail x (j+1)) (c.pick x j) (c.atV w j) (c.atV v j)*trace i x w v j
variable {c b p} {i j x k w r:Nat}

omit σ in
theorem Match.time (f:Match c b):c.t=b.t:=by unfold Panel.t Panel.d Dense.t;rw [f.L]
omit σ in
theorem Match.volume (f:Match c b):c.volume=2^b.bits:=by unfold Panel.volume Dense.bits;rw [f.r,f.time]
omit σ in
theorem Match.pick (f:Match c b) (x j:Nat):c.pick x j=b.pick x j:=by
  unfold Panel.pick Dense.pick;rw [f.L]
omit σ in
theorem Match.cell (f:Match c b) (w j:Nat):c.atV w j=b.cell w j:=by
  unfold Panel.atV Dense.cell;rw [f.r]

theorem route_eq (f:Match c b) (p:Route) (i x:Nat) (h:j≤c.t):
    route (letters c b p) c.L i x j (b.tail x j)=path c b p i x j:=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    have e:advance (b.tail x (j+1)) (Hinge.chunk c.L x j)=b.tail x j:=by
      change advance _ (c.pick x j)=_
      rw [f.pick,b.drop (j:=j) x (by rw [←f.time];exact h)]
      unfold advance;split <;>rfl
    rw [route,path,e,ih (by omega)]
    rfl

theorem openPhase (b:Dense) (u:i<c.m) (h:w<c.volume) (r:j<c.t) (p:Route) (l a:Nat):
 c.V w*letters c b p i j l a=S (fun e=>elem c b p i j l a (c.atV w j) e*c.V (c.move w j e)) c.P:=by
 rw [letters,S_lmul,S_pick (c.letter w j)]
 · rw [S_lmul]
   refine S_congr fun e k=>?_
   rw [edge,←mul_assoc,(peer (elemL b p u r (c.letter w j) k l a) w).eq,mul_assoc,openToken h r (c.letter w j) k,ite_eq_left rfl]
 intro d s t
 rw [S_lmul]
 exact S_null fun e k=>by rw [edge,←mul_assoc,(peer (elemL b p u r s k l a) w).eq,mul_assoc,
    openToken h r s k,ite_eq_right (Ne.symm t),mul_zero]

theorem steady (b:Dense) (p:Route)(i x w v:Nat)(h:j≤r)(l:k<c.P):
 trace c b p i x (c.move w r k) v j=trace c b p i x w v j:=by
 induction j with
 |zero=>rfl
 |succ j ih=>rw [trace,trace,past l (show j≠r by omega),ih (by omega)]

theorem scan (b:Dense) (u:i<c.m) (h:w<c.volume) (a:j≤c.t) (p:Route) (x:Nat):
 c.V w*path c b p i x j=S (fun v=>if c.rest j w v then trace c b p i x w v j*c.V v else 0) c.volume:=by
 induction j generalizing w with
 |zero=>
   have f {v:Nat}(l:v<c.volume):c.rest 0 w v↔w=v:=
    ⟨fun g=>(unpack h l).mp (fun j hj=>g j (zero_le _) hj),fun e _ _ _=>by rw [e]⟩
   rw [S_pick h,ite_eq_left ((f h).mpr rfl),path,trace,mul_one,one_mul]
   exact fun _ l b=>ite_eq_right fun a=>b ((f l).mp a).symm
 |succ j ih=>
   rw [path,←mul_assoc,openPhase b u h a,S_mul]
   simp only [mul_assoc]
   rw [S_congr (fun e l=>congrArg (elem c b p i j (b.tail x (j+1)) (c.pick x j) (c.atV w j) e * ·)
     (ih (inMove h a l) (le_of_lt a)))]
   simp only [S_lmul];rw [S_comm]
   refine S_congr fun v _=>?_
   rw [S_pick (c.letter v j)]
   · rw [after a (c.letter v j),steady b p i x w v (le_refl _) (c.letter v j),trace]
     split <;> simp_all only [and_true,↓reduceIte,mul_assoc,mul_zero]
   intro d l g
   rw [after a l,ite_eq_right (fun r=>g r.2),mul_zero]

theorem erase (c:Panel) (b:Dense) (p:Route) (i x w v j:Nat):
 trace c b p i x w v j=if ∀k<j,valid b p i (b.tail x (k+1)) (c.pick x k) (c.atV w k) (c.atV v k)
 then c.unrolled p i x w v j else 0:=by
 induction j with
 |zero=>
   rw [ite_eq_left (fun _ k=>by omega)]
   cases p <;>rfl
 |succ j ih=>
   rw [trace,ih,elem];simp only [Nat.forall_lt_succ_right]
   split <;>split <;> simp_all only [and_true,and_false,↓reduceIte,mul_zero,zero_mul]
   rw [ite_eq_left (show ∀k:Nat,k<j→True from fun _ _=>trivial)]
   cases p with
   |free=>rfl
   |coded z=>cases z <;>rfl

theorem route_scan (f:Match c b) (u:i<c.m) (h:w<c.volume) (p:Route) (x:Nat):
    c.V w*route (letters c b p) c.L i x c.t 0=
      S (fun v=>trace c b p i x w v c.t*c.V v) c.volume:=by
  have e:=route_eq f p i x (le_refl _)
  have e0:b.tail x c.t=0:=by rw [f.time,Dense.tail,Nat.sub_self]
  rw [e0] at e
  rw [e,scan b u h (le_refl _) p x]
  exact S_congr fun _ _=>ite_eq_left (fun _ l r=>by omega)
omit σ in
theorem paired (f:Match c b) (h:w<c.volume) (i x v:Nat):
    (∀j<c.t, swap b i (b.tail x (j+1)) (c.pick x j) (c.atV w j) (c.atV v j)) ↔
    b.plain v=true ∧ w=b.middle i x v:=by
  rw [f.volume] at h
  rw [b.plain_iff,←Label.unpack h (b.middle_lt i x v)]
  simp only [swap,f.pick,f.cell,f.time]
  constructor
  · intro e
    exact ⟨fun j h=>(e j h).1,fun j h=>by
      change b.cell w j=b.cell (b.middle i x v) j
      rw [Dense.digit _ _ _ _ h]
      exact (e j h).2⟩
  rintro ⟨a,z⟩ j l
  refine ⟨a j l,?_⟩
  change b.cell w j=b.write i x v j
  rw [←Dense.digit _ _ _ _ l];exact z j l

theorem front (f:Match c b) (h:w<c.volume) (i x v:Nat):
    trace c b (.coded false) i x w v c.t=
    if b.plain v=true ∧ w=b.middle i x v then c.arm i x v c.t else 0:=by
  rw [erase]
  simp only [valid,paired f h,unrolled,Bool.false_eq_true,↓reduceIte]
theorem back (f:Match c b) {v:Nat} (h:v<c.volume) (i x w:Nat):
    trace c b (.coded true) i x w v c.t=
    if b.plain w=true ∧ v=b.middle i x w then c.arm i x w c.t else 0:=by
  rw [erase]
  simp only [valid,paired f h,unrolled,↓reduceIte]

theorem free (c:Panel) (b:Dense) (i x w v:Nat):
    trace c b .free i x w v c.t=
    if c.exactSlots x w v then c.bridge i x w v c.t else 0:=by
  rw [erase]
  by_cases q:c.exactSlots x w v
  · exact (ite_eq_left q).trans (ite_eq_left q).symm
  exact (ite_eq_right q).trans (ite_eq_right q).symm
end
end

section
set_option maxHeartbeats 1600000
noncomputable section
section
variable [σ:Venue] (c:Panel) (b:Dense)
section



def word (p:Route) (i x:Nat):=route (letters c b p) c.L i x c.t 0
def enter:=S (fun i=>S (word c b (.coded false) i) c.count) c.m
def close (i x:Nat):=
  if c.d<c.s x c.t then c.refund x • word c b (.coded true) i x else 0
def exit:=S (fun i=>S (close c b i) c.count) c.m
def loose (n:Nat) (L:Gains):=S (fun i=>S (fun x=>gain n L i*
    ((c.tax x*c.stamp x) • word c b .free i x)) c.count) c.m
def aim (t:Nat):=c.pos (b.site c.m (c.home t))
def boost (n:Nat) (L:Gains) (t:Nat):=L (b.site c.m (c.home t)) (t/2^n)
def center (n:Nat) (L:Gains):=diag (boost c b n L)*Bare.selectK c.f (aim c b)
def emit (n:Nat) (L:Gains):=exit c b*(center c b n L*enter c b)+loose c b n L

variable {c b} {i j x y w z n:Nat}
omit σ in
theorem Match.count (f:Match c b) (p:x<c.count):x<2^(b.L*b.t):=by
  rw [←f.L,←f.time];exact p

omit σ in
theorem Match.live (f:Match c b) (h:c.d<c.s x c.t):2^b.L≤Walk.active b.L x b.t:=by
  rw [←f.L,←f.time]
  unfold Panel.d Panel.s at h
  have:=two_pow_pos c.L;omega

omit σ in
theorem Match.middle (f:Match c b) (i x w:Nat):b.middle i x w<c.volume:=by
  rw [f.volume];exact b.middle_lt ..

omit σ in
theorem Match.quiet (f:Match c b) (x w z:Nat):b.quiet x w z↔c.quiet x w z:=by
  unfold Dense.quiet Panel.quiet
  simp only [f.time,f.pick,f.cell]

theorem pivot (b:Dense) (H:c.top≤n) (L:Gains) (p:y<c.volume)
    (u:b.site c.m y=i) (a:i<c.m):
    c.V y*center c b n L=gain n L i*(Bare.K c.f (c.pos i)*c.V y):=by
  have A:c.V y*Bare.selectK c.f (aim c b)=Bare.K c.f (c.pos i)*c.V y:=by
    rw [←(peer (below_K ((fit a).via c.margin)) y).eq]
    refine Op.point fun x t=>?_
    change Bare.K c.f (aim c b (c.place y t)) x (c.place y t)=Bare.K c.f (c.pos i) x (c.place y t)
    rw [aim,home_at p,u]
  have D:c.V y*diag (boost c b n L)=gain n L i*c.V y:=by
    rw [gain,←((Vlow p).gain H (L i)).eq]
    refine Op.point fun x t=>?_
    rw [Op.mul_apply,see,ChargedChart.diag_apply,boost,home_at p,u];rfl
  rw [center,←mul_assoc,D,mul_assoc,A]

theorem reverse (f:Match c b) (a:i<c.m) (h:w<c.volume) (u:b.plain w=true) (x:Nat):
    c.V w*word c b (.coded true) i x=c.arm i x w c.t*c.V (b.middle i x w):=by
  rw [word,route_scan f a h,S_pick (f.middle i x w)]
  · rw [back f (f.middle i x w),ite_eq_left ⟨u,rfl⟩]
  intro v hv e
  rw [back f hv,ite_eq_right (fun z=>e z.2),zero_mul]

theorem select (f:Match c b) (C:b.Wide c.m) (a:i<c.m) (p:x<c.count)
    (u:b.plain w=true) (g:c.d<c.s x c.t):
    c.V (b.middle i x w)*enter c b=S (fun v=>
      if b.plain v=true ∧ c.quiet x w v then c.arm i x v c.t*c.V v else 0) c.volume:=by
  have eq (l r:Nat) (hl:l<c.m):
      c.V (b.middle i x w)*word c b (.coded false) l r=
      S (fun v=>if b.plain v=true ∧ b.middle i x w=b.middle l r v
        then c.arm l r v c.t*c.V v else 0) c.volume:=by
    rw [word,route_scan f hl (f.middle i x w)]
    refine S_congr fun v _=>?_
    rw [front f (f.middle i x w)];split;rfl;exact zero_mul _
  have unique {l r v:Nat} (hl:l<c.m) (hr:r<c.count)
      (e:b.plain v=true ∧ b.middle i x w=b.middle l r v):i=l ∧ x=r:=
    let z:=Dense.unique u e.1 (f.count p) (f.count hr) a hl C (f.live g) e.2
    ⟨z.1,z.2.1⟩
  rw [enter,S_lmul,S_pick a]
  · rw [S_lmul,S_pick p]
    · rw [eq i x a]
      simp only [Dense.paired,f.quiet]
    intro r hr ne
    rw [eq i r a]
    exact S_null fun _ _=>ite_eq_right fun e=>ne (unique a hr e).2.symm
  intro l hl ne
  rw [S_lmul]
  exact S_null fun r hr=>by rw [eq l r hl];exact S_null fun _ _=>ite_eq_right fun e=>ne (unique hl hr e).1.symm
end

section



variable {c:Panel} {b:Dense} {i x y w n:Nat}
theorem fuse (f:Match c b) (C:b.Wide c.m) (H:c.top≤n) (L:Gains) (a:i<c.m) (p:x<c.count)
    (h:w<c.volume) (u:b.plain w=true):
    c.V w*close c b i x*(center c b n L*enter c b)=
      S (fun v=>if b.plain v=true then gain n L i*(c.rebate i w v x*c.V v) else 0) c.volume:=by
  rw [close]
  split
  · rename_i g
    have A:Commute (c.arm i x w c.t) (gain n L i):=(armL a (le_refl _) _ _).gain
      ((Nat.le_add_right ..).via H) _
    rw [Op.mul_smul,reverse f a h u,Op.smul_mul,mul_assoc,←mul_assoc (c.V _),
      pivot b H L (f.middle i x w) (Dense.chosen u (f.count p) a C (f.live g)) a,
      mul_assoc (gain ..),mul_assoc (Bare.K ..),select f C a p u g]
    simp only [S_lmul,←Op.sum_smul]
    refine S_congr fun v _=>?_
    rw [rebate]
    by_cases s:b.plain v=true
    · rw [ite_eq_left s]
      by_cases q:c.quiet x w v
      · rw [ite_eq_left ⟨s,q⟩,ite_eq_left ⟨g,q⟩,Op.smul_mul,Op.mul_smul,clasp,
          ←mul_assoc (c.arm i x w c.t),A.eq]
        simp only [mul_assoc]
      rw [ite_eq_right (fun z=>q z.2),ite_eq_right (fun z=>q z.2)]
      simp only [mul_zero,zero_mul]
      exact Op.point fun _ _=>mul_zero _
    rw [ite_eq_right s,ite_eq_right (fun z=>s z.1)]
    simp only [mul_zero];exact Op.point fun _ _=>mul_zero _
  rename_i g
  rw [mul_zero,zero_mul]
  symm
  exact S_null fun v _=>by simp only [rebate,g,false_and,ite_false,zero_mul,mul_zero,ite_self]

theorem loose_read (f:Match c b) (H:c.top≤n) (L:Gains) (a:i<c.m)
    (h:w<c.volume) (x:Nat):
    c.V w*(gain n L i*((c.tax x*c.stamp x) • word c b .free i x))=
    S (fun v=>gain n L i*(c.gift i w v x*c.V v)) c.volume:=by
  have e:Commute (c.V w) (gain n L i):=(Vlow h).gain H _
  rw [←mul_assoc,e.eq,mul_assoc,Op.mul_smul,word,route_scan f a h,
    ←Op.sum_smul,S_lmul]
  refine S_congr fun v _=>?_
  rw [free,gift]
  by_cases q:c.exactSlots x w v
  · rw [ite_eq_left q,ite_eq_left q,Op.smul_mul]
  rw [ite_eq_right q,ite_eq_right q,zero_mul,zero_mul,Op.zero_smul,zero_mul]
  congr 1
  exact Op.point fun _ _=>mul_zero _

theorem read (f:Match c b) (C:b.Wide c.m) (H:c.top≤n) (L:Gains)
    (h:w<c.volume) (u:b.plain w=true):
    c.V w*emit c b n L=S (fun i=>S (fun v=>
      gain n L i*(((if b.plain v=true then S (c.rebate i w v) c.count else 0)+
        S (c.gift i w v) c.count)*c.V v)) c.volume) c.m:=by
  rw [emit,left_distrib,←mul_assoc,exit,loose,S_lmul,S_mul,S_lmul,←S_add]
  refine S_congr fun i a=>?_
  rw [S_lmul,S_mul,S_lmul,←S_add]
  have r (x:Nat) (p:x<c.count):=fuse f C H L a p h u
  rw [S_add,S_congr r,S_congr (fun x _=>loose_read f H L a h x)]
  simp only [←S_add]
  rw [S_comm]
  refine S_congr fun v _=>?_
  by_cases q:b.plain v=true
  · simp only [q,ite_true,S_add,S_mul,S_lmul,right_distrib,left_distrib]
  simp only [q,Bool.false_eq_true,ite_false,plus_zero,S_mul,S_lmul]

theorem correct [Venue.Char0] (f:Match c b) (C:b.Wide c.m) (H:c.top≤n) (L:Gains)
    (h:w<c.volume) (u:b.plain w=true) (T:Op)
    (mask:∀v<c.volume,b.plain v≠true→c.V v*T=0):
    c.V w*emit c b n L*T=c.V w*Bare.weighted c.m c.f (fun i t=>L i (t/2^n))*T:=by
  rw [read f C H L h u,S_mul,Bare.weighted,S_lmul,S_mul]
  refine S_congr fun i a=>?_
  rw [S_mul,S_pick h]
  · change _=c.V w*(gain n L i*Bare.K c.f (c.pos i))*T
    rw [ite_eq_left u,balance a h h,ite_eq_left rfl,←mul_assoc (c.V w),gain,
      ((Vlow h).gain H (L i)).eq,mul_assoc (diag ..) (c.V w), (peer (below_K ((fit a).via c.margin)) w).eq]
  intro v hv ne
  by_cases q:b.plain v=true
  · rw [ite_eq_left q,balance a h hv,ite_eq_right (Ne.symm ne),zero_mul,mul_zero,zero_mul]
  rw [mul_assoc,mul_assoc,mask v hv q,mul_zero,mul_zero]
end
end
end
end
end Pro8.Stream238.Arm

section
open OAI.PowerSaving RAM
open Nat (le_trans le_of_lt le_refl mul_le_mul_left mul_le_mul_right two_pow_pos)
namespace Pro8.Stream238.Dense
open Hinge CounterSupport

variable (v:Dense)

theorem lane (n x:Nat) {i:Nat} (h:i<v.P):
    v.clean (n+1) (x*v.P+i)=true ↔ i<v.Q ∧ v.clean n x=true:=by
  have low:chunk v.r (x*v.P+i) 0=i:=by unfold P at h; simp [chunk,Shear.field,P,Nat.mod_eq_of_lt h]
  have high (j:Nat):chunk v.r (x*v.P+i) (j+1)=chunk v.r x j:=by
    unfold chunk Shear.field
    rw [Nat.mul_succ,Nat.add_comm (v.r*j),Nat.pow_add,←Nat.div_div_eq_div_mul]
    change (x*v.P+i)/v.P/2^(v.r*j)%v.P=_
    rw [Nat.add_comm (x*v.P),Nat.add_mul_div_right _ _ (show 0<v.P from Nat.two_pow_pos _),
      Nat.div_eq_of_lt h,Nat.zero_add]
    rfl
  rw [v.clean_iff,v.clean_iff]
  constructor
  · intro w
    exact ⟨low ▸ w 0 (by omega),fun j hj=>high j ▸ w (j+1) (by omega)⟩
  rintro ⟨a,b⟩ j hj
  cases j with
  | zero=>rw [low];exact a
  | succ j=>rw [high];exact b j (by omega)

theorem strip (n x:Nat):
    Bill.total (fun i=>if v.clean (n+1) (x*v.P+i) then 1 else 0) v.P=
      (if v.clean n x then 1 else 0)*v.Q:=by
  let b:=if v.clean n x then 1 else 0
  let f i:=if v.clean (n+1) (x*v.P+i) then 1 else 0
  have l:Bill.total f v.Q=v.Q*b:=by
    rw [←Bill.constant]
    apply Bill.congr_total
    intro i hi
    have h:i<v.P:=by have:=v.span;omega
    unfold f b
    simp only [v.lane n x h,and_iff_right hi]
  have r:Bill.total (fun i=>f (v.Q+i)) v.M=0:=by
    apply Eq.trans _ (Bill.empty v.M)
    apply Bill.congr_total
    intro i hi
    have a:v.Q+i<v.P:=by have:=v.span;omega
    unfold f
    exact ite_eq_right (by rw [v.lane n x a];omega)
  change Bill.total f v.P=b*v.Q
  rw [←v.span,Bill.total,Ranges.cat]
  change Bill.total f v.Q + Bill.total (fun i=>f (v.Q+i)) v.M=_
  rw [l,r,Nat.add_zero,Nat.mul_comm]

theorem card_eq:v.card=v.Q^v.t:=by
  have e (n:Nat):Rank.before (v.clean n) (v.P^n)=v.Q^n:=by
    induction n with
    | zero=>rfl
    | succ n ih=>
      rw [Nat.pow_succ,Nat.pow_succ,←ih]
      unfold Rank.before
      rw [←Bill.total_mul]
      refine Eq.trans (Ranges.blocks (e:=0) (m:=(·+·)) _ _ _) ?_
      exact Bill.congr_total fun i _=>v.strip n i
  unfold card plain bits
  rw [Nat.pow_mul]
  exact e _

theorem cardPos:0<v.card:=by rw [v.card_eq];exact Nat.pow_pos v.pos

theorem cover:2^v.bits≤2*v.card:=by
  have a:v.Q≤v.P:=by have:=v.span;omega
  have p:0<v.P:=two_pow_pos _
  have loss (n:Nat):v.P*v.P^n≤v.P*v.Q^n+n*v.M*v.P^n:=by
    induction n with
    | zero=>simp
    | succ n ih=>
      have b:=mul_le_mul_right v.P ih
      rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc (n*v.M), ←Nat.pow_succ] at b
      have c:v.P*v.Q^n*v.P=v.P*v.Q^(n+1)+v.M*v.Q^n*v.P:=by
        rw [Nat.pow_succ,Nat.mul_assoc v.P (v.Q^n),Nat.mul_comm v.M (v.Q^n),
          Nat.mul_right_comm (v.Q^n) v.M,Nat.mul_left_comm v.P,←Nat.mul_assoc,←Nat.mul_assoc,
          Nat.mul_comm v.P (v.Q^n), ←Nat.mul_add,v.span]
      rw [c] at b
      have y:=mul_le_mul_right v.P (mul_le_mul_left v.M (Nat.pow_le_pow_left a n))
      rw [Nat.mul_assoc v.M (v.P^n),←Nat.pow_succ] at y
      rw [Nat.succ_mul, Nat.add_mul (n*v.M)]
      rw [Nat.add_comm (n*v.M*(v.P^(n+1))),←Nat.add_assoc]
      exact le_trans b (Nat.add_le_add_right (Nat.add_le_add_left y _) _)
  have z:=loss v.t
  have l:=mul_le_mul_right (v.P^v.t) v.reserve
  rw [Nat.mul_assoc 2,Nat.mul_assoc 2] at l
  rw [v.card_eq,bits,Nat.pow_mul]
  change v.P^v.t≤_
  apply Nat.le_of_mul_le_mul_left _ p
  rw [Nat.mul_left_comm v.P 2]
  omega
end Pro8.Stream238.Dense
end

section
namespace Pro8.Stream238
open GrayMask GrayBank Bare JointSelector ChargedChart MixedLifts CounterSupport
set_option maxHeartbeats 950000




structure Seat extends Dense where
  tags:Nat
  k:Nat
  fit:tags+toDense.bits≤k
  positive:0<toDense.t
namespace Seat
variable (v:Seat)
theorem bits_le:v.bits≤v.k:=by have:=v.fit;omega
theorem r_le:v.r≤v.k:=le_trans (Nat.le_mul_of_pos_right _ v.positive) v.bits_le
theorem t_le:v.t≤v.k:=le_trans
  (Nat.le_mul_of_pos_left _ (show 0<v.r by unfold Dense.r;omega)) v.bits_le
end Seat
end Pro8.Stream238
end

section
namespace Pro8.Stream238.Seat
open GrayMask GrayBank Bare CounterSupport
set_option maxHeartbeats 1000000

def lim (v:Seat):Nat:=v.k+2^v.bits
noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {V:ι→Seat}
structure Plan (b:Bench mode ι) (V:ι→Seat):Prop where
  tools:SpinBlock.Ready b (fun i=>(V i).k)
  hr:b.FreeWord (fun i=>(V i).r)
  hq:b.FreeWord (fun i=>(V i).Q)
  htime:b.FreeWord (fun i=>(V i).t)
  ht:b.FreeWord (fun i=>(V i).tags)

namespace Plan
variable {x j:ι→Nat} (g:Plan b V)
include g
theorem link {κ:Type u} {c:Bench mode κ} {φ:κ→ι} (e:c.FreeReads b φ):Plan c (V ∘ φ):=
  ⟨g.tools.transfer e,g.hr.transfer e,g.hq.transfer e,g.htime.transfer e,g.ht.transfer e⟩
theorem hb:b.FreeWord (fun i=>(V i).bits):=g.hr.mul g.htime
theorem kit:Shear.Ready b (fun i=>(V i).k) (fun _=>0):=⟨g.tools,fun _=>Nat.zero_le _,.wc 0⟩
theorem keepM (hx:b.FreeWord x) :
    b.WordIn (fun i=>(V i).lim) (fun i=>bit ((V i).plain (x i))):=by
  let E:=FreeReads.scan b (fun i=>(V i).t)
  let G:=g.link E
  have j:=scanIndex g.htime
  have read:=G.kit.read G.hr (G.hr.mul j) (fun i=>(V i.i).r_le)
    (fun i=>le_trans (Nat.mul_le_mul_left _ (le_of_lt i.hj)) (V i.i).bits_le) (hx.transfer E)
  have t:=sumWord (g.htime.grain (fun i=>(V i).lim))
    ((Small.self _).mono (fun i=>le_trans (V i).t_le (Nat.le_add_right ..)))
    (fun i=>(V i).off (x i)) (((read.add (.wc 1)).sub G.hq).grain _)
  exact sameM t (.wc 0)
end Plan
end

def Thin {ι:Type u} (V:ι→Seat):Prop:=∀d:Nat,∃C:Nat,∀i,d*(V i).bits≤(V i).k+C

open Batch.EdgeFrame
def layout (v:Seat):Catalog true:=
  ⟨v.k,v.bits,v.tags,v.plain,fun x=>bit (v.plain x),v.fit,
    le_trans (by unfold Dense.r;omega:2≤v.r) (Nat.le_mul_of_pos_right _ v.positive),
    v.cardPos,fun _ _=>rfl⟩
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {V:ι→Seat}
theorem Plan.catalog (g:Plan b V):Catalog.Plan b (layout ∘ V):=
  ⟨g.tools,g.hb,g.ht,fun e x=>let f:=(g.link e).keepM x;⟨f,f⟩⟩
end Pro8.Stream238.Seat
end

namespace Pro8.Stream238
open JointSelector Bare ChargedChart MixedLifts Shear Label Label.Panel CounterSupport
set_option maxHeartbeats 1500000
noncomputable section

open Batch.EdgeFrame
variable [σ:Venue]
namespace Seat
variable (s:Seat)
theorem packLow (j:Nat):Below (s.tags+s.bits) (s.layout.pack j):=by
  simp only [Catalog.pack,ite_true]
  apply Below.mul
  · apply below_diag
    intro k l x t
    have eq:s.layout.field (update k x t)=s.layout.field t:=low_field _ l _ _
    rw [Catalog.keep,Catalog.serial,eq];rfl
  apply below_move
  · intro k l x
    exact change_high (Nat.xor_lt_two_pow (s.layout.field_lt x)
      (show s.layout.serial j x%2^s.bits<2^s.bits from Nat.mod_lt _ (two_pow_pos _))) l x
  intro k l y x
  have eq:s.layout.field (update k y x)=s.layout.field x:=low_field _ l _ _
  simp only [Catalog.decode,Catalog.putStatus,Catalog.serial,eq,change_commute _ k]

theorem packHigh (j:Nat) (X:Op) (l:Below s.tags X):Commute X (s.layout.pack j):=by
  let r t:=Rank.before s.plain (t%2^s.bits)+s.card*j
  let z t:=if (s.plain (t%2^s.bits) && decide (r t<2^s.bits)) then (1:σ.K) else 0
  let u t:=(t%2^s.bits) ^^^ (r t%2^s.bits)
  exact l _ (le_refl _) z u

variable {s} {c:Panel} {n:Nat}

omit σ in
theorem home_field (h:Arm.Match c s.toDense) (o:s.tags=c.start) (x:Nat):
    s.layout.field x=c.home x:=by
  change Slab.col s.tags s.bits x=c.home x
  unfold Panel.home Slab.col Shear.field
  rw [o,h.r,h.time];rfl

theorem packW (h:Arm.Match c s.toDense) (o:s.tags=c.start) (H:c.top≤n) (L:Gains) (j:Nat):
    Commute (Bare.weighted c.m c.f (fun i x=>L i (x/2^n))) (s.layout.pack j):=by
  have room:s.tags+s.bits≤n:=by
    unfold Panel.top at H
    rw [h.r,h.time] at H
    rw [o];exact H
  refine Commute.sum_left _ _ _ fun i a=>
    (((s.packLow j).gain room (L i)).symm.mul_left (s.packHigh j _ ?_))
  rw [o]
  exact below_K ((Label.Panel.fit a).via c.margin)

theorem mask (h:Arm.Match c s.toDense) (o:s.tags=c.start) (j:Nat):
    ∀v<c.volume,s.plain v≠true→c.V v*s.layout.pack j=0:=by
  intro v a b
  refine Op.point fun x t=>?_
  have r:s.layout.keep j (c.place v t)=false:=by
    rw [Catalog.keep,home_field h o,home_at a]
    simp [layout,b]
  simp only [Op.mul_apply,see,Catalog.pack,ite_true,diag_apply,r,Bool.false_eq_true,ite_false,zero_mul]
  rfl

theorem correct [Venue.Char0] (h:Arm.Match c s.toDense) (o:s.tags=c.start) (C:s.Wide c.m)
    (H:c.top≤n) (L:Gains):
    s.layout.CorrectOnActive 1 (Arm.emit c s.toDense n L) (Bare.weighted c.m c.f (fun i x=>L i (x/2^n))):=by
  intro j _ x t a
  rw [home_field h o] at a
  have z:=Arm.correct h C H L (c.homeL t) a (s.layout.pack j) (mask h o j)
  have p:=congrArg (fun y:Op=>y x t) z
  rw [mul_assoc,mul_assoc, (packW h o H L j).eq] at z
  have q:=congrArg (fun y:Op=>y x t) z
  simpa only [Op.mul_apply,see,place,Nat.xor_self,Nat.zero_mul,Nat.xor_zero,update] using q
end Seat
end
end Pro8.Stream238

namespace Pro8.Stream238.Arm
open JointSelector Bare ChargedChart MixedLifts JordanProduct Shear Label Label.Panel
open scoped Classical
set_option maxHeartbeats 1600000
noncomputable section

variable [σ:Venue] (c:Panel) (b:Dense)
def style:Route→Option Bool
  |.coded false=>none
  |.coded true=>some true
  |.free=>some false

def lamp (p:Route) (L:Gains):Gains:=if p=.free then L else prefixGain c.m
def leg (p:Route) (n:Nat) (L:Gains):Op:=S (fun i=>S (fun x=>
    grade c.L c.t x (style p) c.t c.d 0 •
      (route (orient (style p) (letters c b p)) c.L i x c.t 0*gain n (lamp c p L) i))
    (2^(c.L*c.t))) c.m
def tri (n:Nat) (L:Gains):Op:=
  ((Nat.cast c.m:σ.K) • (1:Op) - leg c b (.coded true) n L)*
    (center c b n L*leg c b (.coded false) n L)+leg c b .free n L

variable {c:Panel} {b:Dense} {i x y w n:Nat}
theorem bright {m:Nat} (h:i<m)(n:Nat): gain n (prefixGain m) i=1:=by
  simp only [gain,prefixGain,h,ite_true,diag_one]

theorem in_eq (c:Panel)(b:Dense)(n:Nat)(L:Gains):
    leg c b (.coded false) n L=enter c b:=by
  refine S_congr fun i h=>S_congr fun x _=>?_
  simp only [style,grade,lamp,reduceCtorEq,ite_false,bright h,noTax,mul_one,Op.smul_one]
  rfl

theorem routeLow (b:Dense)(p:Route)(h:i<c.m)(a:y≤c.t)(x j:Nat):
    Below c.top (route (letters c b p) c.L i x y j):=by
  induction y generalizing j with
  | zero=>intro _ _ _ _;rw [route,Commute,one_mul,mul_one]
  | succ y ih=>
    rw [route]
    exact (low b p h a _ _).mul (ih (Nat.le_of_lt a) _)

theorem loose_eq (b:Dense)(q:c.top≤n)(L:Gains):
    leg c b .free n L=loose c b n L:=by
  refine S_congr fun i h=>S_congr fun x _=>?_
  simp only [style,lamp,ite_true,taxed,Op.smul_mul,←Op.smul_mul_smul,word,Op.mul_smul]
  rw [gain,((routeLow b .free h (le_refl _) x 0).gain q (L i)).eq,mul_comm]
  rfl
theorem fix (c:Panel)(b:Dense)(n:Nat)(L:Gains):
    exit c b+leg c b (.coded true) n L=S (fun i=>word c b (.coded true) i 0) c.m:=by
  rw [exit,leg,←S_add]
  refine S_congr fun i h=>?_
  change _ + S _ c.count=_
  simp only [style,lamp,reduceCtorEq,ite_false,bright h,taxed,mul_one,←Op.smul_mul_smul]
  change S _ _ + S (fun x=>(c.bill x*c.tax x) • word c b (.coded true) i x) c.count=_
  rw [←S_add,S_pick (show 0<c.count from two_pow_pos _)]
  · have f:c.bill 0=1:=Walk.initial c.honest (blankS c)
    have z:c.tax 0=1:=(P_congr (g:=fun _=>1) (fun j _=>ite_eq_left (blank c j))).trans (P_one _)
    simp only [close,blankS,Nat.not_lt_zero,ite_false,plus_zero,z,f,mul_one,Op.smul_one]
  intro x hx ne
  by_cases g:c.d<c.s x c.t
  · rw [close,ite_eq_left g,refund,mul_comm (c.bill x),←Op.add_smul,neg_add_cancel,Op.zero_smul]
  have u:c.bill x=0:=Walk.swept c.honest (Nat.pos_of_ne_zero fun q=>ne (lowS hx q)) (Nat.le_of_not_gt g)
  simp only [close,ite_eq_right g,u,zero_mul,Op.zero_smul,plus_zero]

omit σ in
theorem Match.still (f:Match c b)(p:w<c.volume)(i:Nat):
    b.middle i 0 w=w:=by
  rw [f.volume] at p
  apply (Label.unpack (b.middle_lt i 0 w) p).mp
  intro j l
  change b.cell (b.middle i 0 w) j=b.cell w j
  rw [Dense.digit _ _ _ _ l,Dense.write,←f.pick,blank,ite_eq_left rfl]

theorem multiple (X:Op)(m:Nat):S (fun _=>X) m=(Nat.cast m:σ.K) • X:=by
  induction m with
  | zero=>rw [natCast_zero,Op.zero_smul];rfl
  | succ m ih=>
    rw [natCast_succ,Op.add_smul,Op.smul_one,←ih]
    rfl

variable [Venue.Char0]
theorem out_eq (f:Match c b)(h:w<c.volume)(u:b.plain w=true)(n:Nat)(L:Gains):
    c.V w*exit c b=c.V w*((Nat.cast c.m:σ.K) • (1:Op) - leg c b (.coded true) n L):=by
  rw [apart (fix c b n L)]
  rw [Op.mul_sub,Op.mul_sub,S_lmul,Op.mul_smul,mul_one,←multiple]
  refine congrArg (·-_) (S_congr fun i hi=>?_)
  have a (j:Nat):c.arm i 0 w j=1:=by
    induction j with
    | zero=>rfl
    | succ j ih=>rw [arm,blank,skip,ih,one_mul]
  rw [reverse f hi h u,a,one_mul,f.still h]

theorem express (f:Match c b) (h:w<c.volume) (u:b.plain w=true) (q:c.top≤n) (L:Gains):
    c.V w*tri c b n L=c.V w*emit c b n L:=by
  rw [tri,emit,in_eq,loose_eq b q,left_distrib,left_distrib,←mul_assoc,←mul_assoc (c.V w) (exit c b),
    out_eq f h u n L]

theorem ready {s:Seat} (h:Match c s.toDense) (o:s.tags=c.start) (C:s.Wide c.m)
    (H:c.top≤n) (L:Gains):
    s.layout.CorrectOnActive 1 (tri c s.toDense n L) (Bare.weighted c.m c.f (fun i x=>L i (x/2^n))):=by
  intro j l x t a
  refine Eq.trans ?_ (Seat.correct h o C H L j l x t a)
  rw [Seat.home_field h o] at a
  have z:=express h (c.homeL t) a H L
  have q:=congrArg (fun y:Op=>y (s.layout.pack j x) t) z
  simpa only [Op.mul_apply,see,place,Nat.xor_self,Nat.zero_mul,Nat.xor_zero,update] using q
end
end Pro8.Stream238.Arm

section
open Nat (le_of_lt le_refl le_trans mul_le_mul mul_le_mul_left le_mul_of_pos_right
  pow_le_pow_right sub_le)
namespace Pro8.Stream238
open Bare Shear Label Label.Panel
set_option maxHeartbeats 1700000
noncomputable section



variable [σ:Venue] {m:Bool} {ι:Type _} {b:Bench m ι} {x j:ι→Nat} {c:ι→Panel} {v:ι→Dense}
namespace Arm
variable (g:Gear b c) (f:∀i,Match (c i) (v i)) (time:∀i,0<(c i).t)
include g f
theorem denseJ:b.PolyWord fun i=>(v i).J:=by
  refine (g.r.sub (((WordIn.wc 2).mul g.data.bits).add (.wc 3))).congr fun i=>?_
  rw [(f i).r,(f i).L,Dense.r]
  omega

include time
theorem denseQ:b.PolyWord fun i=>(v i).Q:=by
  have z:Small b.size fun i=>2^(v i).J:=g.width.mono fun i=>pow_le_pow_right (by decide)
    (le_trans (by rw [(f i).r,Dense.r];omega:(v i).J≤(c i).r) (le_mul_of_pos_right _ (time i)))
  refine ((g.Pword time).sub (g.data.letters.mul ((denseJ g f).pow2 z))).congr fun i=>?_
  rw [Panel.P,(f i).r,(f i).L];rfl

theorem denseTag (Y:b.PolyWord x)(I:b.PolyWord j)(l:∀i,j i<(c i).t):
    b.PolyWord fun i=>(v i).tag (x i) (j i):=by
  have w:b.PolyWord fun i=>(v i).cell (x i) (j i):=
    (g.atWord Y I l).congr fun i=>(f i).cell _ _
  have r:=denseQ g f time
  have e:b.PolyWord fun i=>2^(v i).L:=g.data.letters.congr fun i=>by rw [(f i).L]
  exact iteN (Decides.lt w r) (.wc 0) ((w.sub r).residue e)

theorem denseUnpack (Y:b.PolyWord x):b.PolyWord fun i=>(v i).unpacked (x i):=by
  let e:=PolyReads.scan b (fun i=>(c i).t)
  have a:=g.moved e
  have h:=scanIndex g.data.total
  have z:=((a.data.bits.mul h).pow2 (a.data.room.mono fun i=>
    pow_le_pow_right (by decide) (mul_le_mul_left _ (le_of_lt i.hj))))
  have T:=denseTag (v:=fun i=>v i.i) a (fun _=>f _) (fun _=>time _) (draw e Y) h (fun i=>i.hj)
  refine (sumWord g.data.total g.data.total.small (fun i j=>2^((c i).L*j)*(v i).tag (x i) j)
    (z.mul T)).congr fun i=>?_
  rw [(f i).L,(f i).time];rfl

omit time in
theorem densePower (Y:b.PolyWord x)(I:b.PolyWord j)(l:∀i,j i≤(c i).t):
    b.PolyWord fun i=>2^((v i).J*(v i).tail (x i) (j i)):=by
  have h:=g.rank Y g.data.total (fun _=>le_refl _)
  have z:b.PolyWord fun i=>(v i).tail (x i) (j i):=by
    refine (h.sub (g.rank Y I l)).congr fun i=>?_
    rw [Panel.s,Panel.s,(f i).L,(f i).time];rfl
  refine ((denseJ g f).mul z).pow2 (g.width.mono fun i=>pow_le_pow_right (by decide)
    (mul_le_mul (by rw [(f i).r,Dense.r];omega) ?_))
  rw [Dense.tail,←(f i).time,←(f i).L]
  exact le_trans (sub_le ..) (Gear.sBound ..)

theorem denseSite (Y:b.PolyWord x):b.PolyWord fun i=>(v i).site (c i).m (x i):=by
  let e:=PolyReads.scan b (fun i=>(c i).t)
  have a:=g.moved e
  have h:=scanIndex g.data.total
  have w: (b.scan _).PolyWord fun i=>(v i.i).cell (x i.i) i.j:=
    (a.atWord (draw e Y) h (fun i=>i.hj)).congr fun i=>(f i.i).cell _ _
  have q:=draw e (denseQ g f time)
  have k:=denseTag (v:=fun i=>v i.i) a (fun _=>f _) (fun _=>time _) (draw e Y) h (fun i=>i.hj)
  have z:=densePower (v:=fun i=>v i.i) a (fun _=>f _) (draw e (denseUnpack g f time Y))
    (h.add (.wc 1)) (fun i=>i.hj)
  have p:=draw e (show b.PolyWord (fun i=>2^(v i).L) from g.data.letters.congr fun i=>by rw [(f i).L])
  refine (g.mword.sub (.wc 1)).minimum ?_
  refine (sumWord g.data.total g.data.total.small (fun i=>(v i).extract (x i))
    (iteN (Decides.eq k (.wc 0)) (.wc 0) (z.mul ((w.sub q).div p)))).congr fun i=>?_
  rw [(f i).time];rfl
end Arm
end
end Pro8.Stream238
end

section
open Nat (le_mul_of_pos_right le_of_lt le_refl mul_le_mul mul_le_mul_left mul_le_mul_right
  pow_le_pow_right sub_le two_pow_pos zero_le)
namespace Pro8.Label.Panel
open Pro8 JointSelector Bare Shear Resolver Motion MixedLifts PathPaid
noncomputable section

variable [σ:Venue]
open Pro8.Stream238
section
variable {ι:Type u}{mode:Bool}{C:ι→Panel}{K Z wf:ι→Nat}{E:ι→Dense}
 {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
namespace ThinStock
variable (q:ThinStock (antimix mode bank head) K C)


include q
theorem denseCenter [Char0] (h:∀i,Arm.Match (C i) (E i)) (wa:Slab.Walsh mode cl bank (fun i=>(C i).f) wf)
 (m:(antimix mode bank head).FreeWord Z)(on:Bool):
 Executes mode cl bank (fun i=>2^K i) head
 (fun i=>Arm.center (C i) (E i) (K i-(C i).m) ((C i).drive on (Z i))) (fun i=>7*2^K i)
 (fun i=>2*(Slab.rows (K i) (C i).f*wf i)):=by
 let D i:=K i-(C i).m
 have R (i:ι):(C i).start≤K i:=(q.shape i).startK
 obtain ⟨v,pay,g⟩:=keyed (τ:=Ty.w) (y:=fun _ _=>0) q.kit q.start
   (q.r.mul q.t) (.wc 0) R (fun i=>by have:=(q.shape i).label;omega)
   (fun i v _=>(E i).site (C i).m v) (by
      intro κ t φ S Y f j _ l _
      have r:=q.lift f
      have a:=r.vol.mono fun i=>le_of_lt (l i)
      exact r.run j j j a a a (fun t b _ _=>(Arm.denseSite (v:=fun i=>E (φ i)) t (fun _=>h _) (fun _=>(q.shape _).time) b).dry))
   (.wc 0) (fun _ _ _=>two_pow_pos _)
 let b:=antimix mode bank (s:=Ty.p hdr (Ty.a Ty.w)) (fun i=>(head i,v i))
 have p:=q.lift (show b.FreeReads (antimix mode bank head) id from ⟨Can.first,Small.self _⟩)
 have li (i:ι)(x:Nat):(E i).site (C i).m x<(C i).m:=by
    have:=(q.shape i).mp;unfold Dense.site;omega
 have law i:Bare.Choice (2*(C i).f) (C i).start (Arm.aim (C i) (E i)):=by
    refine Bare.Choice.above (fun _=>(fit (li _ _)).via (C i).margin) ?_
    intro t s h; simp only [Arm.aim,home,field,h]
 have i:b.FreeWord (fun j=>(C j).m):=p.m
 have z:(b.scan (fun i=>2^K i)).FreeWord (fun t=>(E t.i).site (C t.i).m ((C t.i).home t.j)):=
    ⟨g.toPoly _,(i.small.reindex During.i).mono fun _=>le_of_lt (li ..)⟩
 have pos:=((WordIn.wc 2).mul (p.kit.f.transfer (FreeReads.scan b (fun i=>2^K i)))).mul z
 obtain ⟨H,x⟩:=p.kit.walk
 have hy:=x.div ((p.kit.link H).tools.power ((p.k.sub p.m).transfer H) (fun _=>sub_le ..))
 have gain:=(p.lift H).arm ((m.transfer (show b.FreeReads _ id from ⟨Can.first,Small.self _⟩)).transfer H)
   on z hy (fun _=>li ..)
 have out:=Bare.chosen_ready (hdr:=Ty.p hdr (Ty.a Ty.w)) (head:=fun i=>(head i,v i))
    (P:=fun i=>Arm.aim (C i) (E i)) (G:=fun i=>Arm.boost (C i) (E i) (D i) ((C i).drive on (Z i)))
    p.kit R pos gain law wa
 exact (out.header (Can.id.pair pay)).mono (fun _=>by dsimp;omega) (fun _=>le_refl _)
end ThinStock
end
end
end Pro8.Label.Panel
end

section
namespace Pro8.Stream238
open Label



def triWork (K U:Nat):=2*(3*U+16*2^K)
def triFee (K f wf F:Nat):=2*(3*F+2*(Slab.rows K f*wf))

noncomputable def Arm.tune [σ:Venue] (plain:Bool) (c:Panel):Gains:=
  fun i x=>if i<c.m then c.drive plain c.m i x else 0
noncomputable def Arm.readout [σ:Venue] (plain:Bool) (c:Panel) (k:Nat):JointSelector.Op:=
  if plain then Bare.T c.m c.f else Bare.weighted c.m c.f (Halo.tune c.m (k-c.m))
end Pro8.Stream238
end

section
open Nat (le_trans le_mul_of_pos_right le_of_lt le_refl mul_le_mul mul_le_mul_left
  mul_le_mul_right pow_le_pow_right sub_le two_pow_pos zero_le)
namespace Pro8.Label.Panel
open Pro8 JointSelector Bare Shear Resolver Motion MixedLifts PathPaid
noncomputable section

variable [σ:Venue]
open Pro8.Stream238
section
variable {ι:Type u}{mode:Bool}{C:ι→Panel}{K U F wf:ι→Nat}{E:ι→Dense}
 {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
namespace ThinStock
set_option maxHeartbeats 2000000
variable (q:ThinStock (antimix mode bank head) K C)
    (h:∀i,Arm.Match (C i) (E i)) (w:∀i,(E i).Wide (C i).m)
    (room:∀i,(C i).top≤K i-(C i).m)
include q
theorem castUnit :
    Executes mode cl bank (fun i=>2^K i) head
      (fun i=>(Nat.cast (C i).m:σ.K) • (1:Op)) (fun i=>3*2^K i) 0:=by
  let b:Bench mode ι:=⟨K,Ty.w,fun i=>(C i).m⟩
  have M:b.PolyWord (fun i=>(C i).m):=⟨Can.id,(Small.self K).mono fun i=>(q.shape i).bdM⟩
  have p:(antimix mode bank head).Moves (fun i=>2^K i) sc (fun i=>(Nat.cast (C i).m:σ.K)):=
    (q.m.toMoves.weaken (Dom.const _ _)).then_do
      (Can.ambient (SpinBlock.linear (Computes.cast M)) q.kit.hw)
  have one:Executes mode cl bank (fun i=>2^K i) head (fun _=>1) (fun i=>2^K i) 0:=
    PathPaid.Turn.toE q.kit.hw .skip
  exact (PathPaid.scale q.kit.hw one p).mono (fun _=>by dsimp;omega) (fun _=>le_refl _)

include h room
def seats (i:ι):Seat:=
  ⟨E i,(C i).start,K i,by
    rw [Dense.bits,←(h i).r,←(h i).time]
    exact (room i).via (sub_le ..),by rw [←(h i).time];exact (q.shape i).time⟩

theorem plan :Seat.Plan (antimix mode bank head) (seats q h room):=by
  have r:(antimix mode bank head).FreeWord fun i=>(E i).r:=q.r.congr fun i=>(h i).r
  have l:(antimix mode bank head).FreeWord fun i=>(E i).L:=q.L.congr fun i=>(h i).L
  have j:(antimix mode bank head).FreeWord fun i=>(E i).J:=by
    refine (r.sub (((WordIn.wc 2).mul l).add (.wc 3))).congr fun i=>?_
    rw [Dense.r];omega
  have V:=q.kit.tools.power r fun i=>by rw [←(h i).r];exact (q.shape i).bdR
  have A:=q.kit.tools.power l fun i=>by rw [←(h i).L];exact (q.shape i).bdL.via (q.shape i).bdR
  have B:=q.kit.tools.power j fun i=>le_trans
    (show (E i).J≤(C i).r by rw [(h i).r,Dense.r];omega) (q.shape i).bdR
  exact ⟨q.kit.tools,r,V.sub (A.mul B),q.t.congr fun i=>(h i).time,q.start⟩

theorem narrow:Seat.Thin (seats q h room):=by
  intro d
  obtain ⟨N,hN⟩:=Pro9.B10.Q64.exponential (d*256) 1
  refine ⟨d*256*N,fun i=>?_⟩
  change d*(E i).bits≤K i+_
  rw [Dense.bits,←(h i).r,←(h i).time]
  apply le_trans (Nat.mul_le_mul_left d (q.shape i).dim)
  rw [←Nat.mul_assoc]
  by_cases u:N≤(C i).a
  · have e:=hN u
    simp only [Nat.pow_one] at e
    exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
      (le_trans e (le_trans (q.shape i).key (Nat.le_add_right ..)))
  exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_add_left ..)

omit room h in
theorem tuneCenter [Char0] (plain:Bool) (a:∀i,Arm.Match (C i) (E i)) (wa:Slab.Walsh mode cl bank (fun i=>(C i).f) wf):
    Executes mode cl bank (fun i=>2^K i) head
      (fun i=>Arm.center (C i) (E i) (K i-(C i).m) (Arm.tune plain (C i))) (fun i=>7*2^K i)
      (fun i=>2*(Slab.rows (K i) (C i).f*wf i)):=by
  have eq (i:ι):Arm.boost (C i) (E i) (K i-(C i).m) (Arm.tune plain (C i))=
      Arm.boost (C i) (E i) (K i-(C i).m) ((C i).drive plain (C i).m):=by
    funext x
    have e:(E i).site (C i).m ((C i).home x)<(C i).m:=by
      have:=(q.shape i).mp;unfold Dense.site;omega
    rw [Arm.boost,Arm.boost,Arm.tune,ite_eq_left e]
  simp only [Arm.center,eq]
  exact q.denseCenter a wa q.m plain

include w
theorem denseReadout [Char0] (plain:Bool) (wa:Slab.Walsh mode cl bank (fun i=>(C i).f) wf)
    (legs:∀p,Executes mode cl bank (fun i=>2^K i) head
      (fun i=>Arm.leg (C i) (E i) p (K i-(C i).m) (Arm.tune plain (C i))) U F):
    Executes mode cl bank (fun i=>2^K i) head
      (fun i=>Arm.readout plain (C i) (K i))
      (fun i=>triWork (K i) (U i)) (fun i=>triFee (K i) (C i).f (wf i) (F i)):=by
  have rev:=PathPaid.diff q.kit.hw q.castUnit (legs (.coded true))
  have front:=Bare.chain (q.tuneCenter plain h wa) (legs (.coded false))
  have run:=PathPaid.plus q.kit.hw (Bare.chain rev front) (legs .free)
  have eq (i:ι):Arm.readout plain (C i) (K i)=
      Bare.weighted (C i).m (C i).f (fun j x=>Arm.tune plain (C i) j (x/2^(K i-(C i).m))):=by
    cases plain
    · refine S_congr fun j hj=>?_
      simp only [Arm.tune,hj,ite_true,drive,Bool.false_eq_true,ite_false]
      rfl
    · refine S_congr fun j hj=>?_
      simp only [Arm.tune,drive,ite_true,prefixGain,hj,ChargedChart.diag_one,one_mul]
  have paid:Executes mode cl bank (fun i=>2^K i) head
      (fun i=>Arm.tri (C i) (E i) (K i-(C i).m) (Arm.tune plain (C i)))
      (fun i=>3*U i+13*2^K i) (fun i=>3*F i+2*(Slab.rows (K i) (C i).f*wf i)):=
      run.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)
  simp only [eq]
  have guard (i:ι):=(Arm.ready (s:=seats q h room i) (h i) rfl (w i) (room i) (Arm.tune plain (C i)))
  exact ((q.plan h room).catalog.cover (m:=1) (q.narrow h room) (fun i=>(E i).cover) paid guard).mono
    (fun _=>by dsimp [triWork,seats,Seat.layout];omega) (fun _=>le_refl _)
end ThinStock
end
end
end Pro8.Label.Panel
end
end


section
namespace Pro9.B10.Q64.Fixed.StreamRoot
section
open SquarePanel Pro8 Pro8.Label Pro8.ListCode64 Pro8.Stream238
open Nat (le_trans le_of_lt le_of_eq le_refl mul_le_mul mul_le_mul_left mul_le_mul_right mul_pos
          le_mul_of_pos_left le_mul_of_pos_right pow_le_pow_left pow_le_pow_right two_pow_pos)
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024



def z (k:Nat):=Y (Y k)
def J (k:Nat):=8*z k
def L (k:Nat):=Y (Y k/J k)
def order (k:Nat):=logK k - 64*(8*(1+logK (Y k)))
theorem order_eq (k:Nat):order k=logK k-64*J k:=by unfold order;rw [Nat.add_comm 1];rfl
def d (k:Nat):=2^L k-1
def home (k:Nat):Dense:=⟨L k,J k⟩
def tile (k:Nat):=4*((255*k)/(2048*queries (order k)*d k))
def panel (k:Nat):Panel:=⟨order k,J k+L k-1,L k,tile k⟩
def Good (k:Nat):Prop:=Ready k ∧ 8192*J k≤logK k
theorem eventual:Tail Good:=by
  have g:=(yg.next log_growth).lift (exponential (8192*8*2) 1)
  refine (eventually.and g).mono ?_
  rintro k ⟨r,e⟩
  rw [Nat.pow_one] at e
  have b:=le_trans e (Nat.log2_self_le (Nat.ne_of_gt (ypos k)))
  have l:0<Y (Y k):=ypos _
  change 8192*8*2*Y (Y k)≤Y k at b
  have t:Y k=logK k+1:=rfl
  have a:8192*J k≤logK k:=by unfold J z;omega
  exact ⟨r,a⟩

variable {k:Nat}
theorem positive (k:Nat):0<J k:=mul_pos (by decide) (ypos _)
theorem radix (k:Nat):(panel k).r=(home k).r:=by
  change 1+(L k+(J k+L k-1+3))=2*L k+3+J k
  have:=positive k;omega
theorem reach (k:Nat):order k≤(d k+1)*J k:=by
  have x:Y k/J k<2^L k:=Nat.lt_log2_self
  have b:0<2^L k:=two_pow_pos _
  unfold d
  rw [Nat.sub_add_cancel b]
  apply le_trans (Nat.sub_le ..)
  exact le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) ((Nat.div_lt_iff_lt_mul (positive k)).mp x))
theorem smallL (k:Nat):L k≤z k:=ymono (Nat.div_le_self _ _)
theorem active (k:Nat):0<d k:=by
  have w:=pow_le_pow_right (by decide:0<2) (show 1≤L k from ypos _)
  unfold d;omega
theorem count (k:Nat):d k+1≤2^z k:=by
  unfold d
  rw [Nat.sub_add_cancel (two_pow_pos _)]
  exact pow_le_pow_right (by decide) (smallL k)
theorem thin (g:Good k):d k*J k≤2*Y k:=by
  have p:0<Y k/J k:=(Nat.le_div_iff_mul_le (positive k)).mpr
    (by rw [Nat.one_mul];have:=g.2;unfold Y;omega)
  have a:=mul_le_mul_right (J k) (le_trans (Nat.sub_le _ 1) (boundP p).2)
  rw [Nat.mul_assoc] at a
  exact le_trans a (mul_le_mul_left _ (Nat.div_mul_le_self ..))

theorem parameters (g:Good k):
    3≤order k ∧ order k+64*J k=logK k ∧ 128≤J k ∧ z k≤J k ∧ 0<k:=by
  have a:=g.2
  have l:0<z k:=ypos _
  have m:=g.1.size
  have u:=lmono (show 2^15≤Y k by unfold J at a;unfold Y;omega)
  rw [Nat.log2_two_pow] at u
  have h:16≤z k:=Nat.succ_le_succ u
  simp only [order_eq,J] at *
  omega

theorem packLimit (g:Good k):2048*queries (order k)*d k≤k:=by
  obtain ⟨_,a,h,v,p⟩:=parameters g
  have s:=le_trans (Nat.le_succ _) (count k)
  apply le_trans (mul_le_mul (mul_le_mul_left _ (Nat.sub_le (2^order k) 1)) s)
  rw [show (2048:Nat)=2^11 by rfl,←Nat.pow_add,←Nat.pow_add]
  exact le_trans (pow_le_pow_right (by decide) (show 11+order k+z k≤logK k by omega))
    (Nat.log2_self_le (Nat.ne_of_gt p))


theorem layout (k : Nat) :
    let D := 2048*queries (order k)*d k
    256*foot (order k) (panel k).f=D*(255*k/D) := by
  intro D
  change 256*(2*(d k*(4*(255*k/D)))*queries (order k))=(2048*queries (order k)*d k)*(255*k/D)
  rw [show (2048:Nat)=256*2*4 by decide]
  ac0

theorem footprint (k : Nat) : 2*(panel k).f*(panel k).m ≤ k := by
  change foot (order k) (panel k).f ≤ k
  have h := le_trans (Nat.le_of_eq (layout k)) (Nat.mul_div_le _ _)
  omega

theorem fits (h:Good k):Fits k (order k) (panel k).f ∧ 128*(k-(panel k).n)≤k:=by
 let a:=order k
 let f:=(panel k).f
 let G:=d k
 have s:3≤a:=(parameters h).1
 have l:0<G:=active k
 have D0:0<queries a:=by have:=pow_le_pow_right (by decide:0<2) s;unfold queries;omega
 let D:=2048*queries a*G
 have U:D≤k:=packLimit h
 have p:0<D:=mul_pos (mul_pos (by decide) D0) l
 have v:1≤255*k/D:=(Nat.le_div_iff_mul_le p).mpr (by rw [Nat.one_mul];omega)
 have E:256*foot a f=D*(255*k/D):=layout k
 have y:=Nat.mod_add_div (255*k) D
 have z:=Nat.mod_lt (255*k) p
 rw [←E] at y
 have u:4≤f:=(le_mul_of_pos_right 4 v).via (le_mul_of_pos_left _ l)
 have small:256*a≤k:=le_trans (mul_le_mul_left _ (Nat.sub_le ..)) h.1.size
 change Fits k a f ∧ 128*(k-foot a f)≤k
 exact ⟨⟨s,u,Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right 4 _) _,by omega,by omega⟩,by omega⟩

theorem breadthUpper (h:Good k):(panel k).f≤2^(64*J k+2):=by
 have e:=(parameters h).2.1
 have a:2^order k≤2*queries (order k):=by have:=(fits h).1.count;unfold queries at *;omega
 apply Nat.le_of_mul_le_mul_left _ (two_pow_pos (order k))
 apply le_trans (mul_le_mul_right _ a)
 rw [Nat.mul_assoc,←Nat.pow_add,←Nat.add_assoc,e,Nat.add_assoc (logK k) 1 1,←Nat.add_assoc]
 apply le_trans (mul_le_mul_left 2 (fits h).1.use)
 rw [Nat.pow_succ']
 exact mul_le_mul_left _ (le_of_lt Nat.lt_log2_self)

theorem broad (h:Good k):2^(60*J k)≤(panel k).b:=by
  obtain ⟨_,e,lo,r,_⟩:=parameters h
  have s:d k≤2^(2*J k):=le_trans (Nat.le_succ _) (le_trans (count k)
    (pow_le_pow_right (by decide) (by omega)))
  have a:0<d k:=active k
  have z:0<queries (order k):=Nat.lt_of_lt_of_le (by decide:0<2) (fits h).1.two
  have p:0<2048*queries (order k)*d k:=Nat.mul_pos (Nat.mul_pos (by decide) z) a
  apply le_trans _ (le_mul_of_pos_left _ (by decide:0<4))
  apply (Nat.le_div_iff_mul_le p).mpr
  apply le_trans (mul_le_mul_left _ (Nat.mul_le_mul
    (mul_le_mul_left 2048 (Nat.sub_le (2^order k) 1)) s))
  rw [show 2048=2^11 by rfl,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  have kp:0<k:=by have:=h.1.size;have:=h.1.wide;omega
  exact le_trans (pow_le_pow_right (by decide) (by omega:60*J k+(11+order k+2*J k)≤logK k))
    (le_trans (Nat.log2_self_le (Nat.ne_of_gt kp)) (le_mul_of_pos_left _ (by decide)))
theorem rowWidth (k:Nat):(panel k).r≤2*J k:=by
    rw [radix]
    change 2*L k+3+J k≤_
    have:=smallL k;have l:0<z k:=ypos _
    unfold J;omega
theorem chartBounds (k:Nat):(panel k).t+3≤2^J k ∧ Wire.g (panel k)≤2^J k:=by
  let B:=2^(z k+3)
  have x:=count k
  have e: (panel k).t+3≤B ∧ 2*(panel k).t+1≤B:=by
    change 3*d k+3≤2^(z k+3) ∧ 2*(3*d k)+1≤2^(z k+3)
    rw [Nat.pow_add];omega
  have l:0<z k:=ypos _
  have f:(panel k).t+1≤2^(z k+2):=by
    change 3*d k+1≤_;rw [Nat.pow_add];omega
  refine ⟨le_trans e.1 (pow_le_pow_right (by decide) (by unfold J;omega)),?_⟩
  apply le_trans (mul_le_mul x (mul_le_mul e.2 f))
  unfold B
  rw [←Nat.pow_add,←Nat.pow_add]
  exact pow_le_pow_right (by decide) (by unfold J;omega)

theorem pilots (_g:Good k):(panel k).M≤2^(5*J k):=by
  have t:(panel k).t≤2^J k:=le_trans (Nat.le_add_right ..) (chartBounds k).1
  have a:=pow_le_pow_right (by decide:0<2) (rowWidth k)
  apply le_trans (mul_le_mul t (mul_le_mul a a))
  rw [←Nat.pow_add,←Nat.pow_add,show J k+(2*J k+2*J k)=5*J k by omega]
  exact le_refl _

theorem area (g:Good k):steps (order k)^2*(panel k).f≤4*k:=by
  have a:2^order k≤2*queries (order k):=by have:=(fits g).1.two;unfold queries at *;omega
  apply le_trans (mul_le_mul_right _ (le_trans (root_size _) (mul_le_mul_left 2 a)))
  rw [←Nat.mul_assoc,Nat.mul_assoc (2*2)]
  exact mul_le_mul_left 4 (fits g).1.use

def localPrice (k q:Nat):=(panel k).t*q+64*(W 0 (panel k).f+2^(30*J k))
end

section
open SquarePanel Pro8 Pro8.Label Pro8.ListCode64
open Pro8.Stream238 (states)
open Nat (le_trans le_of_lt le_of_eq le_refl mul_le_mul mul_le_mul_left mul_le_mul_right mul_pos
          le_mul_of_pos_left le_mul_of_pos_right pow_le_pow_left pow_le_pow_right two_pow_pos)
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024


variable {k:Nat}

def rackSpace (k:Nat):=(panel k).b*(panel k).M
def chartSpace (k:Nat):=states (d k) (panel k).t*(panel k).m

theorem matched (k:Nat):Stream238.Arm.Match (panel k) (home k):=⟨radix k,rfl⟩

theorem ledger (g:Good k):4096*(chartSpace k*((panel k).t+3))≤k:=by
  have u:(panel k).m≤2^order k:=Nat.sub_le _ _
  obtain ⟨t,w⟩:=chartBounds k
  apply le_trans (mul_le_mul_left _ (mul_le_mul (mul_le_mul w u) t))
  rw [show 4096=2^12 by rfl,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
  obtain ⟨_,a,b,c,p⟩:=parameters g
  unfold logK at a
  exact le_trans (pow_le_pow_right (by decide) (by omega)) (Nat.log2_self_le (Nat.ne_of_gt p))

theorem rackFit (g:Good k):4096*rackSpace k≤k:=by
  have u:(panel k).b≤(panel k).f:=le_mul_of_pos_left _ (active k)
  apply le_trans (mul_le_mul_left _ (mul_le_mul (le_trans u (breadthUpper g)) (pilots g)))
  rw [show (4096:Nat)=2^12 by rfl,←Nat.pow_add,←Nat.pow_add]
  have m:=g.2
  obtain ⟨_,_,b,_,p⟩:=parameters g
  unfold logK at m
  exact le_trans (pow_le_pow_right (by decide) (by omega)) (Nat.log2_self_le (Nat.ne_of_gt p))

theorem key (g:Good k):4096*256*2^order k≤k:=by
  rw [show 4096*256=2^20 by rfl,←Nat.pow_add]
  obtain ⟨_,a,b,_,p⟩:=parameters g
  unfold logK at a
  exact le_trans (pow_le_pow_right (by decide) (by omega)) (Nat.log2_self_le (Nat.ne_of_gt p))

theorem labelSize (g:Good k):(panel k).r*(panel k).t≤256*(panel k).a:=by
  apply le_trans (mul_le_mul_right _ (rowWidth k))
  change 2*J k*(3*d k)≤256*order k
  rw [show 2*J k*(3*d k)=6*(d k*J k) by rw [show (6:Nat)=2*3 by rfl];ac0]
  have a:=thin g
  have:=g.2
  have b:=(parameters g).2.1
  have p:=positive k
  unfold Y at a
  omega

theorem labels (g:Good k):4096*((panel k).r*(panel k).t)≤k:=by
  apply le_trans (mul_le_mul_left _ (labelSize g))
  rw [←Nat.mul_assoc]
  exact le_trans (mul_le_mul_left _ (le_of_lt Nat.lt_two_pow_self)) (key g)

theorem extra (g:Good k):
    (panel k).top+chartSpace k*((panel k).t+3)+(panel k).m≤k:=by
  let c:=panel k
  have h:=rackFit g
  change 4096*(c.b*c.M)≤k at h
  have x:4096*c.rack.span≤3*k:=by
    change 4096*(2*c.b*c.M+c.b*c.M)≤_
    rw [Nat.mul_assoc 2];omega
  have v:4096*(c.b*(c.t*(c.P+1)))≤4*k:=by
    have t:c.P+1≤4*c.q:=by
      have:c.P≤c.q:=le_mul_of_pos_left _ c.pp
      have:=c.pp;omega
    apply le_trans (mul_le_mul_left _ (mul_le_mul_left _ (mul_le_mul_left _ t)))
    apply le_trans _ (mul_le_mul_left 4 h)
    unfold Panel.M;exact le_of_eq (by ac0)
  have l:=labels g
  have w:=ledger g
  have m:4096*256*c.m≤k:=le_trans (mul_le_mul_left _ (Nat.sub_le ..)) (key g)
  have y:256*c.n+k≤256*k:=(fits g).1.space
  have a:c.rack.cap=c.n+c.rack.span:=rfl
  change 4096*(c.r*c.t)≤k at l
  change 4096*(chartSpace k*(c.t+3))≤k at w
  change c.top+chartSpace k*(c.t+3)+c.m≤k
  rw [Panel.top,Panel.start,a]
  omega

theorem usable (g:Good k):Panel.Thin (panel k) k:=by
  have t:0<(panel k).t:=mul_pos (by decide:0<3) (active k)
  have l:=labels g
  have y:=key g
  have w:=extra g
  have q:order k≤2^order k:=le_of_lt Nat.lt_two_pow_self
  have a:(panel k).a=order k:=rfl
  rw [Panel.top] at w
  refine ⟨t,labelSize g,by omega,by omega,(fits g).1.count,?_⟩
  rw [a];omega
end
end Pro9.B10.Q64.Fixed.StreamRoot

section
open Nat (le_of_lt le_trans pow_le_pow_right lt_two_pow_self)
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8 Pro8.SpinBlock Pro8.ListCode64 Pro8.JointSelector Pro8.MixedLifts
open Pro8.Label (Panel)
namespace Pro9.B10.Q64.Fixed.StreamRoot



def wing (k:Nat):=3*steps (order k)/2
open Bench Ty
noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type} {b:Bench mode ι} {k:ι→Nat}
  {r:Port} {bank:Bank r ι}


theorem formulas (hk:b.PolyWord k) (h:∀i,Good (k i)):
    b.Computes tupleTy (fun i=>tuple (panel (k i))) ∧ b.PolyWord (fun i=>wing (k i)):=by
  have l:=hk.logarithm hk.small
  have y:=yWord hk
  have x:b.PolyWord fun i=>J (k i):=(WordIn.wc 8).mul (yWord y)
  have u:=y.div x
  have hbit:=(x.add (yWord u)).sub (.wc 1)
  have a:b.PolyWord fun i=>order (k i):=by simp only [order_eq];exact l.sub ((WordIn.wc 64).mul x)
  have m:=(a.pow2 (hk.small.mono fun i=>(usable (h i)).key)).sub (.wc 1)
  have z:=(yPower u).sub (.wc 1)
  have t:=(WordIn.wc 4).mul (((WordIn.wc 255).mul hk).div (((WordIn.wc 2048).mul m).mul z))
  have j:=((a.add (.wc 1)).div (.wc 2)).pow2 (hk.small.mono fun i=>
    le_trans (pow_le_pow_right (by decide:0<2) (show (order (k i)+1)/2≤order (k i) by have:=(parameters (h i)).1;omega))
      (usable (h i)).key)
  exact ⟨(a.dry.pair hbit.dry).pair ((yWord u).dry.pair t.dry),((WordIn.wc 3).mul j).div (.wc 2)⟩

theorem mountWing (mode:Bool) (hw:Small bank.B fun i=>2^k i) (h:∀i,Good (k i)):
    ∃s H,(antimix mode bank (s:=w) k).Moves (fun i=>2^k i) s H ∧
    let b:=antimix mode bank (s:=s) H
    Panel.ThinStock b k (fun i=>panel (k i)) ∧ b.FreeWord (fun i=>wing (k i)):=by
  let b:Bench mode ι:=⟨k,w,k⟩
  have hk:b.PolyWord k:=⟨Can.id,Small.self _⟩
  obtain ⟨T,x⟩:=formulas hk h
  have data:=(hk.dry.pair x.dry).pair T
  have l:Small bank.B k:=hw.mono fun _=>le_of_lt lt_two_pow_self
  have tool:(antimix mode bank (s:=w) k).Moves (fun i=>2^k i) toolsTy (fun i=>tools (k i)):=
    SpinBlock.prepare ⟨Can.id,l⟩ hw
  refine ⟨_,_,tool.pair (Can.ambient (linear data) hw),?_⟩
  let C i:=panel (k i)
  let β:=antimix mode bank (s:=p toolsTy (p (p w w) tupleTy)) fun i=>(tools (k i),(k i,wing (k i)),tuple (C i))
  have K:β.FreeWord k:=⟨Can.second.fst.fst,l⟩
  have z:SpinBlock.Ready β k:=⟨hw,Can.first⟩
  have f i:Panel.Thin (C i) (k i):=usable (h i)
  have r:β.Now tupleTy (fun i=>tuple (C i)):=Can.second.snd
  have L:β.FreeWord (fun i=>(C i).L):=⟨r.snd.fst.toPoly _,l.mono fun i=>(f i).bdL.via (f i).bdR⟩
  have a:β.FreeWord (fun i=>(C i).b):=⟨r.snd.snd.toPoly _,l.mono fun i=>by
    have u:(C i).d>0:=by have:=(f i).time;unfold Panel.t at this;omega
    exact le_trans (Nat.le_mul_of_pos_left _ u) (Nat.le_of_mul_le_mul_left
      (le_trans (fits (h i)).1.fit (Nat.le_mul_of_pos_left (k i) (by decide:0<4))) (by decide:0<4))⟩
  have D:β.FreeWord (fun i=>(C i).d):=(z.power L fun i=>(f i).bdL.via (f i).bdR).sub (.wc 1)
  exact ⟨⟨⟨z,fun i=>(fits (h i)).1.fit,D.mul a⟩,f,K,⟨r.fst.fst.toPoly _,l.mono fun i=>(f i).bit⟩,
    ⟨r.fst.snd.toPoly _,l.mono fun i=>by change (C i).H≤k i;have:=(f i).bdR;unfold Panel.r Panel.J at this;omega⟩,L,a⟩,
    ⟨Can.second.fst.snd,x.small.trans l⟩⟩

end
end Pro9.B10.Q64.Fixed.StreamRoot
end

section
open Nat (le_trans le_of_lt le_refl mul_le_mul_left mul_le_mul_right le_mul_of_pos_left
  le_mul_of_pos_right two_pow_pos pow_le_pow_right pow_le_pow_left)
open Pro8 Pro8.ListCode64 Pro8.Label
namespace Pro9.B10.Q64.Fixed.StreamPilot
open SquarePanel
open StreamRoot hiding L
open Ambient.Pilot
set_option maxHeartbeats 1600000



variable {k:Nat} (h:Good k)
include h
theorem dimensions :
    0<(panel k).M ∧ (panel k).b≤(panel k).M^32 ∧
    2^(60*J k)≤L (panel k) ∧ L (panel k)≤2^(77*J k):=by
  let c:=panel k
  have t:=active k
  have u:0<c.t:=Nat.mul_pos (by decide:0<3) t
  have z:0<c.M:=Nat.mul_pos u (Nat.mul_pos (two_pow_pos _) (two_pow_pos _))
  have hr:J k+1≤c.r:=by
    unfold c
    rw [radix]
    change J k+1≤2*StreamRoot.L k+3+J k
    omega
  have b:c.b≤2^(64*J k+2):=le_trans (le_mul_of_pos_left _ t) (breadthUpper h)
  have m:2^(2*c.r)≤c.M:=by
    rw [Nat.two_mul,Nat.pow_add]
    exact le_mul_of_pos_left _ u
  refine ⟨z,?_,le_trans (broad h) (le_mul_of_pos_left _ (Nat.mul_pos (by decide) z)),?_⟩
  · apply le_trans b
    apply le_trans _ (pow_le_pow_left m 32)
    rw [←Nat.pow_mul]
    exact pow_le_pow_right (by decide) (by omega)
  apply le_trans (Nat.mul_le_mul (mul_le_mul_left 32 (pilots h)) b)
  rw [show 32=2^5 by rfl,←Nat.pow_add,←Nat.pow_add]
  exact pow_le_pow_right (by decide) (by have:=(parameters h).2.2.1;omega)
theorem small (u:Nat) (v:u≤2^J k):u*L (panel k)≤k:=by
  apply le_trans (Nat.mul_le_mul v (dimensions h).2.2.2)
  rw [←Nat.pow_add]
  exact le_trans (pow_le_pow_right (by decide) (by have w:=h.2;unfold logK at w;omega))
    (Nat.log2_self_le (Nat.ne_of_gt (parameters h).2.2.2.2))
omit h in
theorem narrow {ι:Type} {K:ι→Nat} (g:∀i,Good (K i)) (u:Nat):
    ∃D:Nat,∀i,u*L (panel (K i))≤K i+D:=by
  refine ⟨u*2^(77*u),fun i=>?_⟩
  by_cases x:u≤J (K i)
  · exact le_trans (small (g i) _ (le_trans x (le_of_lt Nat.lt_two_pow_self))) (Nat.le_add_right ..)
  exact le_trans (mul_le_mul_left _ (le_trans (dimensions (g i)).2.2.2
    (pow_le_pow_right (by decide) (mul_le_mul_left _ (by omega))))) (Nat.le_add_left ..)

theorem logBound:logK (L (panel k))≤77*J k:=by
  have hi:=lmono (dimensions h).2.2.2
  rwa [Nat.log2_two_pow] at hi
end Pro9.B10.Q64.Fixed.StreamPilot
end

section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
open Pro8 JointSelector MixedLifts Label Label.Panel JordanTape
open Nat (mul_le_mul_left mul_le_mul_right le_of_lt le_of_eq le_refl le_trans two_pow_pos)
namespace Pro9.B10.Q64.Fixed.StreamRoot
set_option maxHeartbeats 2200000

variable [σ:Venue]
theorem stock {mode:Bool} {ι:Type} {b:Bench mode ι} {k:ι→Nat} (e:∀i,Good (k i))
    (w:ThinStock b k (fun i=>panel (k i))):
    Stream238.Wire.Stock b k (fun i=>panel (k i)) (fun i=>home (k i)):=by
  refine ⟨w,fun _=>matched _,fun i=>extra (e i),?_,?_,?_⟩
  · intro i
    change 8*chartSpace (k i)≤k i
    have h:=ledger (e i)
    have a:=Nat.le_mul_of_pos_right (chartSpace (k i)) (show 0<(panel (k i)).t+3 by omega)
    omega
  · intro i
    have h:=rackFit (e i)
    unfold rackSpace at h
    let c:=panel (k i)
    change 4096*(c.b*c.M)≤_ at h
    change 4*(2*c.b*c.M+c.b*c.M)≤_
    rw [Nat.mul_assoc 2];omega
  · intro i
    have h:=rackFit (e i)
    have p:=Nat.lt_of_lt_of_le (two_pow_pos _) (broad (e i))
    exact le_trans (Nat.le_mul_of_pos_left _ p) (le_trans (Nat.le_mul_of_pos_left _ (by decide:0<4096)) h)
end Pro9.B10.Q64.Fixed.StreamRoot
end

section
open Nat (le_trans le_of_lt le_of_eq le_refl mul_le_mul mul_le_mul_left mul_le_mul_right mul_pos
          le_mul_of_pos_left le_mul_of_pos_right pow_le_pow_left pow_le_pow_right two_pow_pos)
open Pro8 Pro8.Label Pro8.Label.Panel Pro8.ListCode64 Pro8.Stream238
namespace Pro9.B10.Q64.Fixed.StreamRoot
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000

variable {k:Nat}

def units (c:Panel):=((((c.t*Wire.g c)*Wire.g c)*2^c.L)*c.P)*c.P
def block (k:Nat):=2^(29*J k)
def signedRate (k:Nat):=Y k^129
theorem smallWork (g:Good k):
    let c:=panel k
    units c*signedRate k ≤ block k ∧ c.M*c.M≤block k ∧
    signedRate k≤block k ∧ c.t*block k≤2^(30*J k):=by
  let c:=panel k
  obtain ⟨time,w⟩:=chartBounds k
  have t:c.t≤2^J k:=le_trans (Nat.le_add_right ..) time
  have l:2^c.L≤2^J k:=pow_le_pow_right (by decide) (le_trans (smallL k) ((parameters g).2.2.2.1))
  have p:c.P≤2^(2*J k):=pow_le_pow_right (by decide) (rowWidth k)
  have s:signedRate k≤2^(17*J k):=by
    apply le_trans (pow_le_pow_left (show Y k≤2^z k from le_of_lt Nat.lt_log2_self) 129)
    rw [←Nat.pow_mul]
    exact pow_le_pow_right (by decide) (by unfold J;omega)
  unfold block
  refine ⟨?_,?_,le_trans s (pow_le_pow_right (by decide) (by omega)),?_⟩
  · apply le_trans (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul t w) w) l) p) p) s)
    simp only [←Nat.pow_add]
    exact pow_le_pow_right (by decide) (by omega)
  · apply le_trans (mul_le_mul (pilots g) (pilots g))
    rw [←Nat.pow_add]
    exact pow_le_pow_right (by decide) (by omega)
  · apply le_trans (mul_le_mul_right _ t)
    rw [←Nat.pow_add]
    exact pow_le_pow_right (by decide) (by omega)

def linkWork (c:Panel) (v q:Nat):=
  allWork v c.M (v*q+2*v) (v+units c*(40*v+v+1))
def linkFee (c:Panel) (k u q:Nat):=
  5*(4*(u*(2^k*q))+3*(units c*(6*(u*(2^k*signedRate k)))))
end Pro9.B10.Q64.Fixed.StreamRoot
end

section
open OAI.PowerSaving hiding Line
section
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
open Pro8 JointSelector MixedLifts Label Label.Panel JordanTape Stream238
open Nat (mul_le_mul_left le_of_lt le_refl le_trans two_pow_pos pow_le_pow_right)
namespace Pro9.B10.Q64.Fixed.StreamRoot
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

theorem wide (k:Nat):(home k).Wide (panel k).m:=by
  have h:=reach k
  have e:0<2^L k:=two_pow_pos _
  unfold d at h
  rw [Nat.sub_add_cancel e,Nat.mul_comm] at h
  exact le_trans (Nat.sub_le (2^order k) 1) (pow_le_pow_right (by decide:0<2) h)

theorem room {k:Nat} (g:Good k):(panel k).top≤k-(panel k).m:=by
  have:=extra g
  omega

theorem fdown {k:Nat} (g:Good k):(panel k).f<k:=by
  have a:=(fits g).1.fit
  have b:=(fits g).1.nonzero
  omega
end Pro9.B10.Q64.Fixed.StreamRoot
end

section
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Nat (le_trans le_of_lt le_refl pow_le_pow_right two_pow_pos)
namespace Pro8.Stream238
open JointSelector Bare ChargedChart MixedLifts JordanProduct Shear
open Hinge (chunk)
set_option maxHeartbeats 1800000
noncomputable section

variable [σ:Venue]
open Bench Ty Label Label.Panel Label.Motion

open Resolver DigitArith
namespace Wire
open Nat (le_mul_of_pos_left mul_le_mul_left)
universe u
variable {mode:Bool} {ι κ:Type u} {b:Bench mode ι} {o:Bench mode κ}
 {φ:κ→ι} {K:ι→Nat} {C:ι→Panel} {V:ι→Dense}

open CounterSupport.Batch (len)
namespace Stock
variable (q:Stock b K C V)
include q
theorem position:b.FreeWord fun i=>Stream238.home (C i).m (C i).d (C i).t:=
 (q.slots.mul q.t).add ((q.d.mul ((((WordIn.wc 2).mul q.t).add (.wc 1)).mul (q.t.add (.wc 1)))).mul q.m)

theorem limit (i:ι):(C i).top+g (C i)*(C i).m*((C i).t+1)≤K i-(C i).m:=by
 have l:=q.space i
 have y:=Nat.mul_le_mul_left (g (C i)*(C i).m) (show (C i).t+1≤(C i).t+3 by omega)
 omega

theorem smaller (i:ι): (C i).m≤g (C i)*(C i).m ∧ g (C i)*(C i).m<K i ∧ (C i).m+(C i).m≤K i/2:=by
 have l:=q.small i
 have y:=(q.shape i).mp
 have a:=Nat.le_mul_of_pos_left (C i).m (count_pos (C i))
 omega

theorem weight (plain:Bool) (p:Route):
 Signal b (fun i=>(C i).m) (fun i=>(C i).m) K
    (fun i=>Arm.lamp (C i) p (Arm.tune plain (C i))):=by
 intro κ d φ j t E a z hj _
 cases p with
 |free=>
   refine (((q.move E).arm (q.move E).m plain a z hj).toPoly _).congr fun i=>?_
   simp only [Arm.lamp,Arm.tune,ite_true,ite_eq_left (hj i)]
 |coded r=>
    refine (Can.one.toPoly _).congr fun i=>?_
    simp only [Arm.lamp,prefixGain,reduceCtorEq,ite_false,ite_eq_left (hj i)]

end Stock

def legWork (c:Panel)(k u:Nat):=routeWork c.t (2^k)
 (allWork (2^k) c.M (u+2*2^k) (work c k))
def legFee (c:Panel)(k r f:Nat):=Stream238.fee c.t
 (Slab.rows k (g c*c.m)*(r*(2^(g c*c.m)*len k^129)))
 (Slab.rows k c.m*(r*(2^c.m*len k^129))) (5*(4*f+3*cost c k r))

namespace Stock
variable {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}{R U F:ι→Nat}

theorem leg_paid [Venue.Char0] (plain:Bool) (q:Stock (antimix mode bank head) K C V)
 (sigma:Supply mode cl bank K R)
 (pilot:Executes mode cl bank (fun i=>2^K i) head (fun i=>Bare.T (C i).M (C i).b) U F)
 (p:Route):
 Executes mode cl bank (fun i=>2^K i) head
  (fun i=>Arm.leg (C i) (V i) p (K i-(C i).m) (Arm.tune plain (C i)))
  (fun i=>legWork (C i) (K i) (U i)) (fun i=>legFee (C i) (K i) (R i) (F i)):=by
 have init:=sigma id (fun i=>g (C i)*(C i).m) (fun i=>(q.smaller i).2.1)
 have last:=sigma id (fun i=>(C i).m) (fun i=>Nat.lt_of_le_of_lt (q.smaller i).1 (q.smaller i).2.1)
 have links:=q.links_paid sigma pilot p (Arm.style p)
 let A i:=orient (Arm.style p) (Arm.letters (C i) (V i) p)
 let B i:=Arm.lamp (C i) p (Arm.tune plain (C i))
 have zero (i:ι)(j y:Nat)(h:(C i).m≤j):B i j y=0:=by
   unfold B Arm.lamp
   split <;> exact ite_eq_right (Nat.not_lt_of_ge h)
 have sep (i:ι):Apart (A i) (gain (K i-(C i).m) (B i)) (C i).m (C i).d (C i).L (C i).t (C i).top:=
   (Arm.splitGain (V i) p _ (B i) (q.limit i)).oriented _
 exact pathPaid (letters:=A) (pay:=B) (R:=fun i=>(C i).d) (H:=fun i=>(C i).L)
   (sf:=fun i=>R i*(2^(g (C i)*(C i).m)*len (K i)^129))
   (ef:=fun i=>R i*(2^(C i).m*len (K i)^129))
   (Arm.style p) q.kit q.top q.m q.t q.m q.k q.slots q.position
   (fun i=>(q.shape i).time) sep q.limit (fun i=>(q.smaller i).2.2) zero
   (fun e x y a b=>q.weight plain p e x y a b) init last links
end Stock
end Wire
end
end Pro8.Stream238
end

section
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
open Pro8 JointSelector MixedLifts Label Label.Panel JordanTape Stream238
namespace Pro9.B10.Q64.Fixed.StreamRoot
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000



variable [σ:Venue] [Venue.Char0]

theorem assemble (plain:Bool) {mode:Bool} {cl:Paint} {ι:Type} {hdr:Ty} {head:ι→hdr.Cell}
    {r:Port} {bank:Bank r ι} {k R U V W A B:ι→Nat} {C:ι→Panel} {D:ι→Dense}
    (stock:Wire.Stock (antimix mode bank head) k C D)
    (w:∀i,(D i).Wide (C i).m) (rm:∀i,(C i).top≤k i-(C i).m)
    (sign:Wire.Supply mode cl bank k R)
    (center:Slab.Walsh mode cl bank (fun i=>(C i).f) W)
    (pilot:Executes mode cl bank (fun i=>2^k i) head (fun i=>Bare.T (C i).M (C i).b) U V)
    (work:∀i,triWork (k i) (Wire.legWork (C i) (k i) (U i))≤A i)
    (fee:∀i,triFee (k i) (C i).f (W i) (Wire.legFee (C i) (k i) (R i) (V i))≤B i):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>Arm.readout plain (C i) (k i)) A B:=by
  have legs:=stock.leg_paid plain (U:=U) (F:=V) sign pilot
  have run:=stock.toThinStock.denseReadout (plain:=plain) (E:=D)
    (U:=fun i=>Wire.legWork (C i) (k i) (U i))
    (F:=fun i=>Wire.legFee (C i) (k i) (R i) (V i))
    (wf:=W) stock.matchD w rm center legs
  exact run.mono (fun i=>work i.1) (fun i=>fee i.1)
end Pro9.B10.Q64.Fixed.StreamRoot
end
end
end


section
section
open Nat (le_of_lt le_trans mul_le_mul_left mul_le_mul_right le_refl le_mul_of_pos_left
  le_mul_of_pos_right two_pow_pos pow_le_pow_right pow_le_pow_left)
section
open Pro8 Pro8.ListCode64 Pro8.Mark204.Move Pro8.Label
namespace Pro9.B10.Q64.Fixed.Nested
section
open SquarePanel
open StreamRoot hiding L
open Pro8.CounterSupport.Batch (rate128)



def L (c:Panel):=32*c.M*c.b
def m (c:Panel):=(panel (L c)).m
def f (c:Panel):=(panel (L c)).f
def chunks (c:Panel):=c.b/(f c-1)
def residue (c:Panel):=c.b%(f c-1)
def ticks (c:Panel):=2*LowBall.cut (chunks c) c.M+1

structure Config (c:Panel) (k:Nat):Prop where
  inner:Good (L c)
  mp:0<c.M
  ratio:c.b≤c.M^32
  qwide:ticks c≤chunks c
  safe:L c+3*c.M≤k-k/4

namespace Config
variable {c:Panel} {k:Nat} (h:Config c k)
include h
theorem fwide:2≤f c:=Nat.le_trans (by decide:2≤4) (StreamRoot.fits h.inner).1.first
theorem descent:L c<k:=by have:=h.safe;have:=h.mp;omega
theorem pos:1≤chunks c:=le_trans (Nat.succ_pos _) h.qwide
theorem depth:c.b≤L c:=le_mul_of_pos_left _ (Nat.mul_pos (by decide) h.mp)
theorem positive:0<c.b:=by
  by_cases e:0<c.b
  · exact e
  have z:c.b=0:=by omega
  have p:=h.pos
  rw [chunks,z,Nat.zero_div] at p
  omega
theorem count:c.M≤L c:=le_trans (le_mul_of_pos_left _ (by decide:0<32)) (le_mul_of_pos_right _ h.positive)
theorem data:f c*chunks c≤2*c.b:=by
  have a:f c≤2*(f c-1):=by have:=h.fwide;omega
  apply le_trans (mul_le_mul_right _ a)
  rw [Nat.mul_assoc,Nat.mul_comm (f c-1)]
  exact mul_le_mul_left _ (Nat.div_mul_le_self ..)

theorem packing:2*f c*m c≤L c ∧ L c≤4*f c*m c:=by
  have a:2*f c*m c≤L c:=le_of_lt (StreamRoot.fits h.inner).1.taken
  have b:128*(L c-2*f c*m c)≤L c:=(StreamRoot.fits h.inner).2
  rw [Nat.mul_assoc] at a b ⊢
  rw [Nat.mul_assoc 4]
  omega

theorem fits:c.M*chunks c≤m c/2:=by
  have a:=mul_le_mul_left c.M h.data
  have z:=h.packing.2
  rw [Nat.mul_left_comm,Nat.mul_left_comm _ 2] at a
  unfold L at z
  rw [Nat.mul_assoc,Nat.mul_assoc 4] at z
  apply (Nat.le_div_iff_mul_le (by decide:0<2)).mpr
  apply Nat.le_of_mul_le_mul_left _ (show 0<f c by have:=h.fwide;omega)
  rw [←Nat.mul_assoc];omega

theorem site:2*f c*(c.M*chunks c)≤L c:=
  le_trans (mul_le_mul_left _ (le_trans h.fits (Nat.div_le_self ..))) h.packing.1


def grid (h:Config c k):Grid where
  m:=c.M
  q:=chunks c
  f:=f c
  r:=residue c
  b:=c.b
  wide:=h.fwide
  pos:=h.pos
  split:=(Nat.div_add_mod' ..).symm

include h
theorem hResidue:residue c<f c-1:=Nat.mod_lt _ (by have:=h.fwide;omega)

theorem capacity:2*f c*(c.M*chunks c)+2*residue c*c.M≤L c:=by
  change 2*h.grid.f*(h.grid.m*h.grid.q)+2*h.grid.r*h.grid.m≤L c
  rw [←h.grid.span, h.grid.size]
  change 2*c.M*c.b+2*(c.M*chunks c)≤L c
  have a:=mul_le_mul_left c.M (Nat.div_le_self c.b (f c-1))
  unfold L chunks;rw [Nat.mul_assoc,Nat.mul_assoc 32]
  omega

open LowBall
open Nat (lt_log2_self mul_le_mul)
theorem compact {a q:Nat} (hq:0<q)
 (ha:2*(a+cut q c.M)≤q) :
 ball q a*(c.M*c.b^2)≤2^q:=by
 let M:=c.M
 have small : M*c.b^2≤2^(80*Y M):=by
   apply le_trans (mul_le_mul_left M (pow_le_pow_left h.ratio 2))
   change M*(M^32)^2≤_
   rw [←Nat.pow_mul,←Nat.pow_succ',Nat.mul_comm 80 _,Nat.pow_mul]
   exact le_trans (pow_le_pow_left (le_of_lt lt_log2_self) 65)
     (pow_le_pow_right (two_pow_pos _) (by decide))
 have large:4*(80*Y M)*q≤(cut q M)^2:=by
   rw [cut,Nat.mul_pow,show 4*(80*Y M)*q=320*(q*Y M) by rw [show 320=4*80 by rfl];ac0]
   exact mul_le_mul (by decide) (le_of_lt (sq_h _))
 exact le_trans (mul_le_mul_left _ small) (thinning hq (Nat.mul_pos (by decide)
   (Nat.succ_pos _)) ha large)

theorem ball (j:Nat)(z:2*(j+LowBall.cut (chunks c) c.M)≤chunks c):
    LowBall.ball (chunks c) j*(chunks c*f c)^2≤4*2^chunks c:=by
  have hq:chunks c*f c≤2*c.b:=by rw [Nat.mul_comm];exact h.data
  have a:=h.compact h.pos z
  have b:c.b^2≤c.M*c.b^2:=le_mul_of_pos_left _ h.mp
  apply le_trans (mul_le_mul_left _ (pow_le_pow_left hq 2))
  rw [Nat.mul_pow,Nat.mul_left_comm]
  exact mul_le_mul_left _ (le_trans (mul_le_mul_left _ b) a)

theorem room:h.grid.total≤k-k/4:=by
  rw [h.grid.span]
  exact le_trans h.capacity (le_trans (Nat.le_add_right ..) h.safe)
end Config
end

section
open SquarePanel
open StreamRoot hiding L
open Pro8.CounterSupport.Batch (rate128)
set_option exponentiation.threshold 1024





def Deep (k:Nat):Prop:=
  Good (L (panel k))

theorem eventual:Tail (fun k=>Good k ∧ Deep k):=by
  obtain ⟨N,q⟩:=StreamRoot.eventual
  have growth:Grows J:=fun n=>((yg.next yg) n).mono fun _ a=>le_trans a
    (le_mul_of_pos_left _ (by decide:0<8))
  refine (StreamRoot.eventual.and (growth N)).mono ?_
  rintro k ⟨e,b⟩
  exact ⟨e,q (le_trans (by omega:N≤60*J k)
    (le_trans (le_of_lt Nat.lt_two_pow_self) (StreamPilot.dimensions e).2.2.1))⟩
variable {k:Nat} (h:Good k) (d:Deep k)
include h d
theorem fsmall:f (panel k)≤2^J k:=by
  have p:=d.2
  have l:logK (L (panel k))≤77*J k:=StreamPilot.logBound h
  have u:=positive (L (panel k))
  exact le_trans (breadthUpper d) (pow_le_pow_right (by decide) (by omega))
theorem qfloor:2^(59*J k)≤chunks (panel k):=by
  apply (Nat.le_div_iff_mul_le (show 0<f (panel k)-1 by have:4≤f (panel k):=(StreamRoot.fits d).1.first;omega)).mpr
  apply le_trans (mul_le_mul_left _ (le_trans (Nat.sub_le ..) (fsmall h d)))
  rw [←Nat.pow_add,show 59*J k+J k=60*J k by omega]
  exact (broad h)

theorem tickCost:
    ticks (panel k)^2≤37^2*(chunks (panel k)*Y (panel k).M):=by
  let y:=chunks (panel k)*Y (panel k).M
  have a:37≤y.sqrt:=by
    apply belowSqrt
    apply le_trans _ (le_mul_of_pos_right _ (ypos _))
    exact le_trans (by decide:37^2≤2^11) (le_trans (pow_le_pow_right (by decide:0<2) (by have:=(parameters h).2.2.1;omega:11≤59*J k))
      (qfloor h d))
  have b:ticks (panel k)≤37*y.sqrt:=by change 2*(18*(y.sqrt+1))+1≤_;omega
  apply le_trans (pow_le_pow_left b 2)
  rw [Nat.mul_pow];exact mul_le_mul_left _ (sq_l _)

theorem qwide:ticks (panel k)≤chunks (panel k):=by
  have a:37^2*Y (panel k).M≤chunks (panel k):=by
    have l:=lmono (pilots h)
    rw [Nat.log2_two_pow] at l
    have z:Y (panel k).M≤13*J k:=by unfold Y logK;have:=(parameters h).2.2.1;omega
    apply le_trans (mul_le_mul_left _ z)
    rw [←Nat.mul_assoc]
    apply le_trans (Nat.mul_le_mul (by decide:37^2*13≤2^17)
      (le_of_lt (Nat.lt_two_pow_self (n:=J k))))
    rw [←Nat.pow_add]
    exact le_trans (pow_le_pow_right (by decide) (by have:=(parameters h).2.2.1;omega)) (qfloor h d)
  apply (Nat.pow_le_pow_iff_left (by decide:(2:Nat)≠0)).mp
  apply le_trans (tickCost h d)
  rw [Nat.mul_left_comm,Nat.pow_two (chunks (panel k))]
  exact mul_le_mul_left _ a

theorem setup:Config (panel k) k:=by
  refine ⟨d,(StreamPilot.dimensions h).1,(StreamPilot.dimensions h).2.1,qwide h d,?_⟩
  have u:4*L (panel k)≤k:=StreamPilot.small h 4 (le_trans (by decide:4≤2^2)
    (pow_le_pow_right (by decide) (by have:=(parameters h).2.2.1;omega)))
  have c:0<(panel k).b:=Nat.lt_of_lt_of_le (two_pow_pos _) (broad h)
  have e:32*(panel k).M≤L (panel k):=le_mul_of_pos_right _ c
  omega
omit h d
variable (s:Good k) (a:Deep k)
include s a
local notation "cc" => panel k

theorem restRate:((cc).M*f cc)^2≤(cc).b:=by
  apply le_trans (pow_le_pow_left (Nat.mul_le_mul (pilots s) (fsmall s a)) 2)
  rw [←Nat.pow_add,←Nat.pow_mul]
  exact le_trans (pow_le_pow_right (by decide) (by omega)) (broad s)

theorem meterRate : rate128 (cc).M^2≤f cc:=by
  let t:=L cc
  have p:Y (cc).M≤2^(z t):=le_trans (ymono (setup s a).count) (le_of_lt (Nat.lt_log2_self (n:=Y t)))
  apply le_trans (pow_le_pow_left (pow_le_pow_left p 128) 2)
  rw [←Nat.pow_mul,←Nat.pow_mul]
  apply le_trans (pow_le_pow_right (by decide:0<2) (show z t*(128*2)≤60*J t by unfold J;omega))
  exact le_trans (broad a) (le_mul_of_pos_left _ (active _))
end
end Pro9.B10.Q64.Fixed.Nested
end

section
set_option maxRecDepth 12000
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
open Pro8 Pro8.ListCode64 JointSelector MixedLifts Label Label.Panel Mark204
section
namespace Pro9.B10.Q64.Fixed.Nested
open SquarePanel
noncomputable section

section
variable [σ:Venue] {mode:Bool} {ι:Type} {b:Bench mode ι} {k:ι→Nat} {C:ι→Panel}
  {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}


theorem compute (h:∀i,Config (C i) (k i))
    (hm:b.PolyWord fun i=>(C i).M)
    (hb:b.PolyWord fun i=>(C i).b):
    b.PolyWord (fun i=>f (C i)) ∧ b.PolyWord (fun i=>ticks (C i)):=by
  have l:b.PolyWord (fun i=>L (C i)):=((WordIn.wc 32).mul hm).mul hb
  have y:=yWord l
  have a:b.PolyWord (fun i=>StreamRoot.J (L (C i))):=(WordIn.wc 8).mul (yWord y)
  have z:=l.logarithm l.small
  have b0:b.PolyWord (fun i=>StreamRoot.order (L (C i))):=by simp only [StreamRoot.order_eq];exact z.sub ((WordIn.wc 64).mul a)
  have w:=(b0.pow2 (l.small.mono fun i=>(StreamRoot.usable (h i).inner).key)).sub (.wc 1)
  have d:=(yPower (y.div a)).sub (.wc 1)
  have width:b.PolyWord (fun i=>f (C i)):=
    d.mul ((WordIn.wc 4).mul (((WordIn.wc 255).mul l).div (((WordIn.wc 2048).mul w).mul d)))
  have q:=hb.div (width.sub (.wc 1))
  have j:=(SpinBlock.sqrt (q.mul (yWord hm))).add (.wc 1)
  exact ⟨width,((WordIn.wc 2).mul ((WordIn.wc 18).mul j)).add (.wc 1)⟩

def data (k:Panel):(p w w).Cell:=(f k,ticks k)

theorem header (h:∀i,Config (C i) (k i)) (g:ThinStock b k C):
    b.Moves (fun i=>2^k i) (p w w) (fun i=>data (C i)) ∧
    Small b.size (fun i=>f (C i)) ∧ Small b.size (fun i=>ticks (C i)):=by
  let o:Bench mode ι:=⟨k,p w w,fun i=>((C i).M,(C i).b)⟩
  have p:Small k (fun i=>(C i).b):=(Small.self k).mono fun i=>
    le_trans (h i).depth (le_of_lt (h i).descent)
  obtain ⟨e,z⟩:=compute (b:=o) h ⟨Can.first,(Small.self k).mono fun i=>le_trans (h i).count (le_of_lt (h i).descent)⟩ ⟨Can.second,p⟩
  have q:=Can.ambient (SpinBlock.linear (e.dry.pair z.dry)) g.kit.tools.hw
  have u:=(g.t.mul g.pairs).toMoves.pair g.depth.toMoves
  exact ⟨Can.then_do (Can.weaken u (Dom.of_le fun _=>Nat.zero_le _)) q,
    e.small.trans g.k.small,z.small.trans g.k.small⟩
end

section
variable [σ:Venue] {mode:Bool} {ι:Type} {b:Bench mode ι} {k:ι→Nat} {C:ι→Panel}
  {cl:Paint} {port:Port} {bank:Bank port ι} {u:ι→Nat} {hdr:Ty} {head:ι→hdr.Cell}


theorem board (h:∀i,Config (C i) (k i)) (g:ThinStock b k C)
    (hf:b.FreeWord fun i=>f (C i)):
    Board b k (fun i=>(C i).M) (fun i=>chunks (C i)) (fun i=>f (C i)) (fun i=>L (C i)) ∧
    Move.Words b (fun i=>(h i).grid):=by
  have hm:=g.t.mul g.pairs
  have hq:=g.depth.div (hf.sub (.wc 1))
  exact ⟨⟨g.kit.tools,hm,hq,hf,((WordIn.wc 32).mul hm).mul g.depth,
    fun i=>by have:=(h i).fwide;omega,fun i=>(h i).site,fun i=>by have:=(h i).safe;omega⟩,
    ⟨hm,hq,hf,g.depth.residue (hf.sub (.wc 1)),g.depth⟩⟩

theorem row {a b c d:Nat} (u:a=c) (v:b=d):Bare.T a b=Bare.T c d:=by rw [u,v]

theorem source0 (z:ι→Nat) [Venue.Char0] (h:∀i,Config (C i) (k i))
    (v:Board (antimix mode bank head) k (fun i=>(C i).M) (fun i=>chunks (C i)) (fun i=>f (C i)) (fun i=>L (C i)))
    (child:Executes mode cl bank (fun i=>2^L (C i)) (hdr:=w) (fun i=>L (C i))
      (fun i=>Bare.T (m (C i)) (f (C i)))
      (fun i=>2^L (C i)*z i)
      (fun i=>u i*(2^L (C i)*z i))):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>filtered (m (C i)) (f (C i)) ((C i).M*chunks (C i)))
      (fun i=>2*(2^k i*(3+z i))+3*2^k i)
      (fun i=>2*(u i*(2^k i*(3+z i)))):=by
  have p:=Mark204.batch (head:=head) v.tools v.ha (fun i=>le_of_lt (h i).descent) (fun i=>(h i).packing.1) child
  have y:Executes mode cl bank (fun i=>2^k i) head
      (fun i=>Bare.T (m (C i)) (f (C i)))
      (fun i=>2^k i*(3+z i))
      (fun i=>u i*(2^k i*(3+z i))):=by
    refine p.mono ?_ ?_
    · rintro ⟨i,_⟩
      change 3*2^k i+Slab.rows (k i) (L (C i))*(2^L (C i)*z i)≤2^k i*(3+z i)
      rw [Slab.rows,←Nat.mul_assoc, Nat.pow_sub_mul_pow 2 (le_of_lt (h i).descent),Nat.mul_add,Nat.mul_comm 3]
      exact le_refl _
    · rintro ⟨i,_⟩
      change Slab.rows (k i) (L (C i))*(u i*(2^L (C i)*z i))≤u i*(2^k i*(3+z i))
      rw [Slab.rows,Nat.mul_left_comm,←Nat.mul_assoc (2^(_-_)),Nat.pow_sub_mul_pow 2 (le_of_lt (h i).descent)]
      exact mul_le_mul_left _ (mul_le_mul_left _ (Nat.le_add_left ..))
  exact parityPaid v.tools v.hf (v.hm.mul v.hq) v.pos
    (fun i=>le_trans (v.fit i) (le_trans (Nat.le_add_right ..) (v.room i))) y

end
end
end Pro9.B10.Q64.Fixed.Nested
end

namespace Pro9.B10.Q64.Fixed.Nested
open SquarePanel
noncomputable section

variable [σ:Venue] {mode:Bool} {ι:Type} {b:Bench mode ι} {k:ι→Nat} {C:ι→Panel}
  {cl:Paint} {port:Port} {bank:Bank port ι} {u:ι→Nat} {hdr:Ty} {head:ι→hdr.Cell}
open Pro8.CounterSupport.Batch (rate128)
def cost (price:Nat→Nat) (c:Panel):=
  672*(c.M*f c+ticks c*((3+price (L c))+rate128 c.M))

omit σ in
theorem costFloor (price:Nat→Nat) {k:Nat} {c:Panel} (h:Config c k):1≤cost price c:=by
  have p:0<c.M*f c:=Nat.mul_pos h.mp (by have:=h.fwide;omega)
  exact Nat.mul_pos (by decide:0<672) (Nat.lt_of_lt_of_le p (Nat.le_add_right ..))

theorem run (price:Nat→Nat) [Venue.Char0] (h:∀i,Config (C i) (k i))
    (stock:ThinStock (antimix mode bank head) k C)
    (narrow:∀u,∃D:Nat,∀i,u*L (C i)≤k i+D)
    (child:Executes mode cl bank (fun i=>2^L (C i)) (hdr:=w) (fun i=>L (C i))
      (fun i=>Bare.T (m (C i)) (f (C i)))
      (fun i=>2^L (C i)*price (L (C i)))
      (fun i=>u i*(2^L (C i)*price (L (C i))))):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>Bare.T (C i).M (C i).b)
      (fun i=>2^k i*cost price (C i)) (fun i=>u i*(2^k i*cost price (C i))):=by
  let b:=antimix mode bank head
  obtain ⟨setup,fs,ts⟩:=header h stock
  let H i:(p hdr (p w w)).Cell:=(head i,data (C i))
  let E:=FreeReads.extend (t:=p w w) b (fun i=>data (C i))
  have hf:(antimix mode bank H).FreeWord (fun i=>f (C i)):=⟨Can.second.fst.toPoly _,fs⟩
  have ht:(antimix mode bank H).FreeWord (fun i=>ticks (C i)):=⟨Can.second.snd.toPoly _,ts⟩
  obtain ⟨v,words⟩:=board h (stock.lift E) hf
  have s:=source0 (head:=H) (u:=u) (fun i=>price (L (C i))) h v child
  let m i:=(C i).M
  let t i:=ticks (C i)
  let q i:=chunks (C i)
  let j i:=t i-q i%2
  let c i:=q i/2+t i/2
  let U i:=Mark204.Mini.invoice (k i) (m i) (f (C i)) (t i) (3+price (L (C i)))
  have hj:(antimix mode bank H).FreeWord j:=ht.sub (v.hq.residue (.wc 2))
  have hc:(antimix mode bank H).FreeWord c:=(v.hq.div (.wc 2)).add (ht.div (.wc 2))
  have span i:c i-j i+c i+1=q i ∧ c i-j i+j i=c i ∧
      2*(c i-j i+LowBall.cut (q i) (m i))≤q i:=by
    have a:2*LowBall.cut (q i) (m i)+1≤q i:=(h i).qwide
    have b:t i=2*LowBall.cut (q i) (m i)+1:=rfl
    unfold c j;omega
  have hm i:0<m i:=(h i).mp
  have cap i:=Mark204.Mini.workCap (k i) (v.pos i) (hm i) (show 1≤t i from Nat.succ_pos _)
    (show j i≤t i from Nat.sub_le ..) (3+price (L (C i)))
  have budget:Budget mode cl bank (fun i=>2^k i) H U:=⟨v.tools.hw,fun i=>(cap i).1⟩
  have main:=budget.sweep128 v (stock.k.transfer E) hc hj hm (fun i=>(h i).pos)
    (fun i=>(span i).1) (fun i=>(span i).2.1) narrow (fun i=>(h i).ball _ (span i).2.2)
    (fun i=>(cap i).2.1) (fun i=>(cap i).2.2.2)
    (fun i=>⟨le_trans (h i).fits (Nat.div_le_self ..),(h i).packing.1⟩) s
  have done:=budget.economyFinish v (stock.k.transfer E) words.hr hm
    (fun i=>le_trans (le_of_lt (h i).hResidue) (Nat.sub_le ..))
    (fun i=>(h i).capacity) (fun i=>by have:=(h i).safe;omega)
    (fun i=>(cap i).2.2.1) main
  have rise i:U i≤2^k i*cost price (C i):=Nat.le_of_eq (Mark204.Mini.invoiceEq ..)
  have y:Executes mode cl bank (fun i=>2^k i) H
      (fun i=>endProduct (m i) (q i) (f (C i)) (residue (C i)))
      (fun i=>2^k i*cost price (C i))
      (fun i=>u i*(2^k i*cost price (C i))):=
    done.program.mono (fun a=>rise a.1) (fun i=>le_trans
    (Mark204.Mini.feeCap (k i.1) (m i.1) (f (C i.1)) (3+price (L (C i.1))) (u i.1) (show j i.1≤t i.1 from Nat.sub_le ..))
    (Nat.mul_le_mul_left _ (rise i.1)))
  have z:=Move.restore v.tools words (fun i=>(h i).room) y
  refine (z.header (head:=head) (Can.id.pair setup)).weaken ⟨4,?_⟩ (fun _=>le_refl _)
  rintro ⟨i,_⟩
  have a:=le_mul_of_pos_right (2^k i) (costFloor price (h i))
  change 2^k i+(2^k i*cost price (C i)+2*2^k i)+1≤4*(2^k i*cost price (C i)+1)
  omega
end
end Pro9.B10.Q64.Fixed.Nested
end
end
end
end


section
namespace Pro9.B10.Q64.Fixed.Fine
open SquarePanel
open StreamRoot Pro8 Pro8.Label Pro8.ListCode64 Pro8.Stream238
open Nat (le_trans le_of_lt mul_le_mul mul_le_mul_left mul_le_mul_right mul_pos
  le_mul_of_pos_left le_mul_of_pos_right pow_le_pow_left two_pow_pos)
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024



variable {k:Nat}

theorem cheap:Tail fun k=>(65*J k)^2≤Y k:=by
  refine ((yg.next log_growth).lift (exponential ((65*8)^2) 2)).mono ?_
  intro k a
  rw [J,←Nat.mul_assoc,Nat.mul_pow]
  exact le_trans a (Nat.log2_self_le (Nat.ne_of_gt (ypos k)))

theorem pilot {P q G:Nat} (g:Good k) (qprice:q^2≤P*(panel k).b*J k*G) :
    ((panel k).t*q)^2≤(18*P)*((panel k).f*Y k*G):=by
  rw [Nat.mul_pow]
  apply le_trans (mul_le_mul_left _ qprice)
  let b:=(panel k).b
  change (3*d k)^2*(P*b*J k*G)≤_
  calc
    _ = (9*P)*((d k*b)*(d k*J k)*G):=by
      rw [Nat.pow_two (3*d k),show 9=3*3 by rfl]
      ac0
    _ ≤ (9*P)*((d k*b)*(2*Y k)*G):=mul_le_mul_left _ (mul_le_mul_right _ (mul_le_mul_left _ (thin g)))
    _ = (18*P)*((d k*b)*Y k*G):=by
      rw [show 18=9*2 by rfl];ac0


theorem center (g:Good k) (cost:(65*J k)^2≤Y k):
    W 0 (panel k).f ^ 2≤8*((panel k).f*Y k):=by
  let f:=(panel k).f
  have a:=ymono (breadthUpper g)
  have h: Y f≤65*J k:=by
    have l:=(parameters g).2.2.1
    unfold Y logK at *
    rw [Nat.log2_two_pow] at a
    unfold f;omega
  have p:0<f*Y f^2:=mul_pos (fits g).1.nonzero (Nat.pow_pos (ypos _))
  have s: W 0 f^2≤8*(f*Y f^2):=by
    unfold W fixedPower
    rw [Nat.pow_zero,Nat.mul_one]
    have l:=sq_l (f*Y f^2)
    apply le_trans (Inner.sqSum 1 1 (t:=f*Y f^2) (by decide) (by decide) (by omega) (by omega))
    omega
  exact le_trans s (mul_le_mul_left _ (mul_le_mul_left _ (le_trans (pow_le_pow_left h 2) cost)))

theorem signed (g:Good k):(2^(30*J k))^2≤(panel k).f:=by
  rw [←Nat.pow_mul,show 30*J k*2=60*J k by omega]
  exact le_trans (broad g) (le_mul_of_pos_left _ (active k))

def power (G:Nat→Nat) (k:Nat):=k*Y k*G k

end Pro9.B10.Q64.Fixed.Fine

section
open Pro8 Pro8.JointSelector Pro8.JordanTape
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty
namespace Pro9.B10.Q64.Fixed.Fine



def W (G:Nat→Nat) (k:Nat):=(power G k).sqrt+1
def bill (G:Nat→Nat) (k:Nat):=2^k*W G k
def Solved [σ:Venue] (G:Nat→Nat):Prop:=
  ∀(mode:Bool) (cl:Paint),
  Can mode (fun i:Nat×Line=>2^i.1) (p w (TapeTy cl)) (TapeTy cl)
    (fun i=>(i.1,Tape.tab (2^i.1) i.2))
    (fun i=>Tape.tab (2^i.1) (WHT.walshLine i.1 i.2)) (fun i=>bill G i.1)

open SquarePanel
open Nat (le_trans le_of_lt mul_pos mul_le_mul mul_le_mul_left mul_le_mul_right le_mul_of_pos_right)
structure Factor (G:Nat→Nat):Prop where
  pos:∀k,0<G k
  mono:∀{a b},a≤b→G a≤G b
  small:∀D:Nat,Tail (fun k=>D*G k≤Y k)

structure Plan where
  G:Nat→Nat
  good:Factor G
  D:Nat
  live:0<D

namespace Plan
variable (d:Plan)
def scale (k:Nat):=d.D*Y k*d.G k
def pow (k:Nat):=k*d.scale k
def cost (k:Nat):=(d.pow k).sqrt+1
def due (k:Nat):=2^k*d.cost k
theorem eq (k:Nat):d.pow k=d.D*power d.G k:=by unfold pow scale power;ac0
theorem pos (k:Nat):0<d.scale k:=mul_pos (mul_pos d.live (ypos _)) (d.good.pos _)
theorem gain (k:Nat):k≤d.pow k:=le_mul_of_pos_right _ (d.pos k)
theorem lower (k:Nat):d.pow k≤d.cost k^2:=le_of_lt (sq_h _)
theorem rise {r k:Nat} (h:r≤k):d.scale r≤d.scale k:=
  mul_le_mul (mul_le_mul_left _ (ymono h)) (d.good.mono h)
theorem grow {r k:Nat} (h:r≤k):d.cost r≤d.cost k:=
  Nat.succ_le_succ (sqrt_mono (mul_le_mul h (d.rise h)))
theorem smallPrice:Tail fun k=>d.due k≤Fixed.bill 0 k:=by
  refine (d.good.small d.D).mono ?_
  intro k a
  apply mul_le_mul_left
  apply Nat.succ_le_succ
  apply sqrt_mono
  rw [fixedPower,Nat.pow_zero,Nat.mul_one,pow];apply mul_le_mul_left
  rw [scale,Nat.pow_two (Y k),Nat.mul_comm d.D,Nat.mul_assoc]
  exact mul_le_mul_left _ a
theorem toRate (k:Nat):d.due k≤d.D*bill d.G k:=by
  rw [due,bill,Nat.mul_left_comm]
  apply mul_le_mul_left
  have b:power d.G k<W d.G k^2:=sq_h _
  have s:d.D*power d.G k<(d.D*W d.G k)^2:=by
    rw [Nat.mul_pow]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left b d.live) (mul_le_mul_right _ (by rw [Nat.pow_two];exact Nat.le_mul_self _))
  rw [cost,d.eq]
  exact sqrt_hi s

end Plan
end Pro9.B10.Q64.Fixed.Fine
end

section
open Nat (le_trans le_of_lt mul_le_mul mul_le_mul_left mul_le_mul_right mul_pos
  le_mul_of_pos_left le_mul_of_pos_right pow_le_pow_left two_pow_pos)
open Pro8 Pro8.Label Pro8.Label.Panel Pro8.ListCode64 Pro8.Stream238
namespace Pro9.B10.Q64.Fixed.Fine
open StreamRoot
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000


variable {k:Nat}

def price (k q:Nat):=480*localPrice k q
private theorem localWorkBound {c:Panel} {v b m q w:Nat}
    (vt:0<v) (bt:0<b) (tt:0<c.t) (n:units c≤b) (r:c.M*c.M≤b) (pb:c.t*b≤m):
    2*(3*routeWork c.t v (linkWork c v q)+16*v)≤v*(480*(c.t*q+64*(w+m))):=by
  have bv:v≤b*v:=le_mul_of_pos_left _ bt
  have l:v+units c*(40*v+v+1)≤43*(b*v):=by
    have a:=mul_le_mul n (by omega:40*v+v+1≤42*v)
    rw [Nat.mul_left_comm b 42] at a
    omega
  have z:c.M*(c.M*v)≤b*v:=by rw [←Nat.mul_assoc];exact mul_le_mul_right _ r
  have u:linkWork c v q≤20*(v*q)+1000*(b*v):=by
    unfold linkWork allWork Shuttle.meter
    omega
  have a:=mul_le_mul_left c.t u
  rw [Nat.mul_add,Nat.mul_left_comm c.t 20,Nat.mul_left_comm c.t 1000] at a
  have t:c.t*(b*v)≤v*m:=by rw [←Nat.mul_assoc,Nat.mul_comm];exact mul_le_mul_left _ pb
  have t':c.t*v≤c.t*(b*v):=mul_le_mul_left _ bv
  have d:v≤c.t*v:=le_mul_of_pos_left _ tt
  have e:c.t≤c.t*v:=le_mul_of_pos_right _ vt
  unfold routeWork;dsimp only
  rw [Nat.mul_assoc 2 c.t,Nat.add_mul,Nat.one_mul,Nat.mul_left_comm c.t 3,
    Nat.mul_add c.t v,Nat.mul_comm c.t 2,Nat.mul_left_comm v 480,Nat.mul_add v,Nat.mul_left_comm v 64,
    Nat.mul_add v,Nat.mul_left_comm v c.t]
  omega

private theorem feeArithmetic {t s b q w v n d:Nat} (tt:0<t)
    (ss:s≤b) (ns:n*s≤b) (dt:t*b≤d):
    2*(3*Stream238.fee t (v*s) (v*s) (5*(4*(v*q)+3*(n*(6*(v*s)))))+2*(v*w))≤
      v*(480*(t*q+64*(w+d))):=by
  have e: t*(v*s)≤v*d:=by
    rw [Nat.mul_left_comm]
    exact mul_le_mul_left _ (le_trans (mul_le_mul_left _ ss) dt)
  have r: v*s≤t*(v*s):=le_mul_of_pos_left _ tt
  have a:t*(n*(v*s))≤v*d:=by
    rw [Nat.mul_left_comm n v,Nat.mul_left_comm t v]
    exact mul_le_mul_left _ (le_trans (mul_le_mul_left _ ns) dt)
  unfold Stream238.fee
  dsimp only
  rw [Nat.mul_assoc 2 t,Nat.mul_left_comm t 5,Nat.mul_add t,Nat.mul_left_comm t 4,
      Nat.mul_left_comm t 3,Nat.mul_left_comm n 6,Nat.mul_left_comm t 6,
      Nat.add_mul,Nat.one_mul,Nat.mul_left_comm v 480,Nat.mul_add v,Nat.mul_left_comm v 64,Nat.mul_add v,
      Nat.mul_left_comm v t]
  omega

def legWork (k q:Nat):=routeWork (panel k).t (2^k) (linkWork (panel k) (2^k) q)

theorem workCap (g:Good k)(q:Nat):
    triWork k (legWork k q)≤2^k*price k q:=by
  obtain ⟨u,m,_,r⟩:=smallWork g
  have s:0<signedRate k:=Nat.pow_pos (ypos _)
  exact localWorkBound (two_pow_pos _) (two_pow_pos _) (usable g).time
    (le_trans (le_mul_of_pos_right _ s) u) m r

def legFee (k u q:Nat):=
  let c:=panel k
  let x:=Wire.g c*c.m
  Stream238.fee c.t (Slab.rows k x*(u*(2^x*signedRate k)))
    (Slab.rows k c.m*(u*(2^c.m*signedRate k))) (linkFee c k u q)
theorem feeCap (g:Good k) (u q:Nat):
    triFee k (panel k).f (u*Fixed.bill 0 (panel k).f) (legFee k u q)≤u*2^k*price k q:=by
  let c:=panel k
  have x:Wire.g c*c.m≤k:=by
    change chartSpace k≤k
    exact le_trans (le_mul_of_pos_right _ (Nat.succ_pos _))
      (le_trans (le_mul_of_pos_left _ (by decide:0<4096)) (ledger g))
  have a:c.m≤k:=by have:=StreamRoot.extra g;unfold c;omega
  have b:c.f≤k:=le_trans (le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide:0<2) (fits g).1.two)) (fits g).1.use
  have row {m:Nat} (h:m≤k) (y:Nat):Slab.rows k m*(u*(2^m*y))=u*2^k*y:=by
    rw [Nat.mul_left_comm,←Nat.mul_assoc (Slab.rows ..),Slab.rows,←Nat.pow_add,Nat.sub_add_cancel h, Nat.mul_assoc]
  obtain ⟨n,_,s,z⟩:=smallWork g
  unfold triFee legFee linkFee Fixed.bill
  dsimp only
  rw [row x,row a,row b,←Nat.mul_assoc u,←Nat.mul_assoc u]
  exact feeArithmetic (usable g).time s n z
end Pro9.B10.Q64.Fixed.Fine
end
end


section
set_option maxRecDepth 12000

section
open Nat (le_of_eq le_of_lt le_trans mul_le_mul mul_le_mul_left mul_le_mul_right le_refl
  le_mul_of_pos_left le_mul_of_pos_right two_pow_pos pow_le_pow_right pow_le_pow_left)
open Pro8 Pro8.ListCode64 Pro8.Label
namespace Pro9.B10.Q64.Fixed.Nested
open SquarePanel
open StreamRoot hiding L
open Pro8.CounterSupport.Batch (rate128)
section




variable {k:Nat} (h:Good k) (d:Deep k)
include h d
local notation "c" => panel k

omit d in
theorem logs : Y (L c)≤78*J k ∧ Y (c).M≤3*J k:=by
  have a:logK (L c)≤77*J k:=StreamPilot.logBound h
  have b: (c).M≤2^(3*J k-1):=by
    have x:(c).t≤2^(2+z k):=by
      rw [Nat.pow_add]
      exact mul_le_mul (by decide:3≤2^2) (le_trans (Nat.le_succ _) (count k))
    apply le_trans (mul_le_mul x (le_refl ((c).P*(c).P)))
    unfold Panel.P
    rw [←Nat.pow_add,←Nat.pow_add,radix]
    apply pow_le_pow_right (by decide)
    change 2+z k+(2*StreamRoot.L k+3+J k+(2*StreamRoot.L k+3+J k))≤_
    have:=smallL k
    have:=(parameters h).2.2.1
    unfold J at *
    omega
  have b:=lmono b
  rw [Nat.log2_two_pow] at b
  have v:=positive k
  unfold Y logK at *
  omega
end

section
section




def gateC:=(9+1)^2
def tickC:=37^2*3*gateC*2
def C:=672^2*(1+912)^2
variable {k:Nat} (h:Good k) (d:Deep k) (p:Nat→Nat) (g:Nat)
include h d
local notation "c" => panel k

theorem advance (pos:0<g) (small:p (L c)^2≤f c*Y (L c)*g):
    (3+p (L c)+rate128 (c).M)^2≤gateC*(f c*J k*g):=by
  have v:p (L c)^2≤78*(f c*J k*g):=by
    apply le_trans small
    apply le_trans (mul_le_mul_right _ (mul_le_mul_left _ (logs h).1))
    exact le_of_eq (by ac0)
  have u:0<f c*g:=Nat.mul_pos (by have:=(setup h d).fwide;omega) pos
  have a: (3+rate128 (c).M)^2≤(3+1)^2*(f c*g):=
    Inner.sqSum 3 1 (by decide) (by decide)
      (le_mul_of_pos_right _ u) (by rw [Nat.one_pow,Nat.one_mul];exact le_trans (meterRate h d) (le_mul_of_pos_right _ pos))
  rw [Nat.add_right_comm,Nat.add_comm (3+_)]
  refine Inner.sqSum 9 1 (by decide) (by decide) (by omega) ?_
  rw [Nat.one_pow,Nat.one_mul,Nat.mul_right_comm (f c),Nat.mul_comm (f c*g)]
  exact le_trans a (mul_le_mul_right _ (by have:=(parameters h).2.2.1;omega))

theorem runTicks (pos:0<g) (small:p (L c)^2≤f c*Y (L c)*g):
    (ticks c*(3+p (L c)+rate128 (c).M))^2≤tickC*((c).b*J k^2*g):=by
  rw [Nat.mul_pow]
  apply le_trans (mul_le_mul (tickCost h d) (advance h d p g pos small))
  apply le_trans (mul_le_mul_right _ (mul_le_mul_left _
    (mul_le_mul_left _ (logs h).2)))
  apply le_trans _ (le_trans (mul_le_mul_left (37^2*3*gateC)
    (mul_le_mul_right g (mul_le_mul_right (J k^2) (setup h d).data))) ?_)
  · exact le_of_eq (by rw [Nat.pow_two (J k)];ac0)
  exact le_of_eq (by unfold tickC;ac0)

theorem capped (pos:0<g) (small:p (L c)^2≤f c*Y (L c)*g):
    cost p (panel k)^2≤C*(panel k).b*J k^2*g:=by
  have w:((c).M*f c)^2≤(c).b*J k^2*g:=le_trans (restRate h d)
    (le_trans (le_mul_of_pos_right _ (Nat.pow_pos (positive k))) (le_mul_of_pos_right _ pos))
  unfold cost
  rw [Nat.mul_pow]
  have t:=runTicks h d p g pos small
  rw [C,Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc]
  apply mul_le_mul_left
  apply Inner.sqSum 1 912 (by decide) (by decide)
  · simp only [Nat.mul_assoc] at w ⊢;omega
  simp only [Nat.mul_assoc] at t
  unfold tickC gateC at t;omega
end

section



def price (G:Nat→Nat) (k:Nat):=Nat.sqrt ((panel k).f * Y k * G k)
def directC:=(2800000+64*4)^2
def A:=(2*480)^2*directC*8
variable {k:Nat} {G:Nat→Nat}

theorem leg {q r:Nat} (g:Good k) (cheap:(65*J k)^2≤Y k) (pos:0<r)
    (input:q^2≤C*(panel k).b*J k*r):
    (2*Fine.price k q)^2≤(2*480)^2*directC*((panel k).f*Y k*r):=by
  let a:=(panel k).t*q
  let b:=W 0 (panel k).f
  let x:=2^(30*J k)
  let y:=(panel k).f*Y k*r
  have s:b^2≤8*y:=le_trans (Fine.center g cheap) (mul_le_mul_left _ (le_mul_of_pos_right _ pos))
  have t:x^2≤y:=le_trans (Fine.signed g) (le_trans (le_mul_of_pos_right _ (ypos k)) (le_mul_of_pos_right _ pos))
  rw [Fine.price,←Nat.mul_assoc,Nat.mul_pow,Nat.mul_assoc]
  apply mul_le_mul_left
  change (a+64*(b+x))^2≤directC*y
  apply Inner.sqSum 2800000 (64*4) (by decide) (by decide)
  · exact le_trans (Fine.pilot g input) (mul_le_mul_right _ (by decide))
  rw [Nat.mul_pow,Nat.mul_pow 64 4,Nat.mul_assoc]
  exact mul_le_mul_left _ (Inner.sqSum 3 1 (by decide) (by decide) (by omega) (by omega))

variable (p:∀k,0<G k) (grow:Tail fun k=>A*z k*G (L (panel k)) ≤G k)
local notation "c" => panel k
include p
theorem fit (h:Good k) (d:Deep k):
    cost (price G) c ^2≤C*(c).b*J k*(J k*G (L c)):=by
  have v:=capped h d (price G) (G (L c)) (p _) (sq_l _)
  rw [Nat.pow_two (J k)] at v
  exact le_trans v (le_of_eq (by ac0))

include grow
theorem close:Tail fun k=>2*Fine.price k (cost (price G) (panel k)) ≤ price G k:=by
  refine ((eventual.and Fine.cheap).and grow).mono ?_
  rintro k ⟨⟨⟨h,d⟩,cheap⟩,b⟩
  apply belowSqrt
  apply le_trans (leg h cheap (Nat.mul_pos (positive _) (p _)) (fit p h d))
  apply le_trans _ (mul_le_mul_left _ b)
  exact le_of_eq (by unfold A J;ac0)

omit grow in
theorem live {k:Nat} (h:Good k):1≤price G k:=by
  apply belowSqrt
  exact Nat.mul_pos (Nat.mul_pos (fits h).1.nonzero (ypos _)) (p _)
end
end
end Pro9.B10.Q64.Fixed.Nested
end

section
section
open Nat (mul_le_mul mul_le_mul_left mul_le_mul_right le_trans le_of_lt le_mul_of_pos_right
  le_mul_of_pos_left pow_le_pow_right pow_le_pow_left le_refl two_pow_pos)
open Pro8 Pro8.ListCode64 Pro8.Label
namespace Pro9.B10.Q64.Fixed.Fine
open StreamRoot
open SquarePanel
open Fine.Plan (pow cost due lower rise grow)


private theorem smaller {r k a:Nat}(d:Fine.Plan)(h:r≤k)(e:a^2*4*(r+1)≤k):a*d.cost r≤d.cost k:=by
  let z:=d.scale r
  have p:0<z:=d.pos r
  have u:d.cost r^2≤4*((r+1)*z):=by
    have l:=Native2Sqrt.sqrt_le (d.pow r)
    have j:=Nat.le_mul_self (d.pow r).sqrt
    have f:d.pow r=r*z:=rfl
    rw [cost,Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,Nat.succ_mul r z]
    omega
  apply (Nat.pow_le_pow_iff_left (by decide:(2:Nat)≠0)).mp
  rw [Nat.mul_pow]
  apply le_trans (mul_le_mul_left _ u)
  rw [←Nat.mul_assoc,←Nat.mul_assoc]
  apply le_trans _ (d.lower k)
  rw [pow]
  exact mul_le_mul e (d.rise h)

private theorem spread {k:Nat} (r:Good k):2^24*2^order k≤k:=by
  rw [←Nat.pow_add]
  have:=r.2
  have:=(parameters r).2.2.1
  have:=(parameters r).2.2.2.2
  apply le_trans (pow_le_pow_right (by decide) (show 24+order k≤logK k by rw [order_eq];omega))
  exact Nat.log2_self_le (by omega)

private theorem stepBudget {k:Nat}(r:Good k)(d:Fine.Plan):1024*steps (order k)≤d.cost k:=by
  apply (Nat.pow_le_pow_iff_left (by decide:(2:Nat)≠0)).mp
  rw [Nat.mul_pow]
  apply le_trans (mul_le_mul_left _ (root_size _))
  rw [←Nat.mul_assoc]
  apply le_trans (mul_le_mul_right _ (by decide:1024^2*2≤2^24))
  apply le_trans (spread r)
  apply le_trans _ (d.lower k)
  exact d.gain k

private theorem space {A k:Nat} (pos:1≤A) (r:Good k) (g:A≤J k):
    Halo.Room A (panel k).m (panel k).f (StreamRoot.wing k) k:=by
  have q:=r.2
  have t:=(parameters r).2.2.1
  have s:=(parameters r).2.2.2.2
  have large:16≤order k:=by rw [order_eq];omega
  have p:=fits r
  have m:1024*A*queries (order k)≤k:=by
    apply le_trans (mul_le_mul (mul_le_mul_left _ (le_of_lt Nat.lt_two_pow_self)) (Nat.sub_le (2^order k) 1))
    rw [show (1024:Nat)=2^10 by decide,←Nat.pow_add,←Nat.pow_add]
    exact le_trans (pow_le_pow_right (by decide) (show 10+A+order k≤logK k by rw [order_eq];omega))
      (Nat.log2_self_le (by omega))
  have y:1024*A≤queries (order k):=by
    have y₁:=pow_le_pow_right (by decide:0<2) (show 10+A≤order k by rw [order_eq];omega)
    rw [Nat.pow_add] at y₁
    have:=Nat.lt_two_pow_self (n:=A)
    unfold queries
    omega
  have f:=le_trans (mul_le_mul_right _ y) p.1.use
  have L:=Wing large
  refine ⟨pos,?_,L.2.1,L.2.2,?_⟩
  · change A*(queries (order k)+(panel k).f+2)+foot (order k) (panel k).f≤k
    have b:1024*A≤k:=le_trans (le_mul_of_pos_right _ p.1.nonzero) f
    have l:=p.1.space
    rw [Nat.mul_assoc] at m f
    simp only [Nat.mul_add]
    omega
  · have h:0<steps (order k):=two_pow_pos _
    exact (show ∀x:Nat,0<x→0<3*x/2 from by intro x v;omega) _ h



private theorem readout {k q:Nat} (d:Fine.Plan) (h:Good k)
    (reserve:repairB≤d.D) (cap:2*q≤Nested.price d.G k):
    256*(steps (order k)*q)≤d.cost k:=by
  apply (Nat.pow_le_pow_iff_left (by decide:(2:Nat)≠0)).mp
  apply le_trans _ (d.lower k)
  rw [Nat.mul_pow,d.eq]
  apply mul_le_mul reserve
  have a:(2*q)^2≤(panel k).f*Y k*d.G k:=le_trans (pow_le_pow_left cap 2) (sq_l _)
  rw [Nat.mul_pow] at a
  apply Nat.le_of_mul_le_mul_left _ (by decide:0<4)
  rw [Nat.mul_pow,Nat.mul_left_comm]
  apply le_trans (mul_le_mul_left _ a)
  rw [←Nat.mul_assoc,←Nat.mul_assoc]
  apply le_trans (mul_le_mul_right _ (mul_le_mul_right _ (area h)))
  exact Nat.le_of_eq (by unfold power;ac0)

private theorem billLocal {x u s k c:Nat} (t:0<s) (a:2*u=3*s)
    (b:2^k*(1024*s)≤2^k*c) (v:256*(s*x)≤2^k*c):
    2^k+2^k+Halo.invoice u k x≤2^k*c:=by
  rw [Nat.mul_left_comm _ 1024,Nat.mul_comm (2^k) s] at b
  have z:=le_mul_of_pos_right s (two_pow_pos k)
  have w:=le_mul_of_pos_left (2^k) t
  simp only [Halo.invoice,Sparse.Paid.work,a,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc]
  omega

private theorem localCover {x k:Nat} {d:Fine.Plan} (r:Good k)
    (e:256*(steps (order k)*x)≤2^k*d.cost k):
    2^k+2^k+Halo.invoice (StreamRoot.wing k) k x≤d.due k:=by
  have t:0<steps (order k):=two_pow_pos _
  have a:2*StreamRoot.wing k=3*steps (order k):=(Wing
    (show 16≤order k by have:=(parameters r).2.2.1;have:=r.2;rw [order_eq];omega)).1
  have b:=mul_le_mul_left (2^k) (stepBudget r d)
  exact billLocal t a b e

private theorem recursiveCover {A k y p:Nat} {d:Fine.Plan} (r:Good k)
    (tg:Halo.Room A (panel k).m (panel k).f (StreamRoot.wing k) k)
    (a:256*(steps (order k)*y)≤p*2^k*d.cost k):
    let c:=panel k
    Halo.tariff c.m c.f (StreamRoot.wing k) k y (p*d.due c.n) (p*d.due c.m) (p*d.due (k-c.n))≤p*(3*d.due k/4):=by
  let c:=panel k
  have l:c.n+c.m≤k:=tg.fits
  have v:c.n≤k:=by omega
  have w:c.m≤k:=by omega
  have normal:2*StreamRoot.wing k=3*steps (order k):=(Wing
    (show 16≤order k by have:=(parameters r).2.2.1;have:=r.2;rw [order_eq];omega)).1
  have tail:= (fits r).2
  have large:=r.1.lo
  have huge:=r.1.wide
  have size:=r.1.size
  have zz:1024^2*4*(c.m+1)≤k:=by
    change 1024^2*4*(2^order k-1+1)≤k
    have:=spread r
    have:=two_pow_pos (order k)
    omega
  have g:=smaller d w zz
  have gr:=smaller (a:=4) d (Nat.sub_le k c.n) (by unfold c;omega)
  let D:=Halo.card c.m (Halo.radius c.m (StreamRoot.wing k))
  have m:9*(D*2^(k-c.m-c.n)*d.due c.n)≤d.due k:=by
    rw [due,←Nat.mul_assoc (D*_),Nat.mul_assoc D,←Nat.pow_add,Nat.sub_add_cancel (by omega),
      ←Nat.mul_assoc,←Nat.mul_assoc,Nat.mul_comm 9 D]
    apply le_trans (mul_le_mul (mul_le_mul_right _ tg.rare) (d.grow v))
    change 2^c.m*2^(k-c.m)*d.cost k≤_
    rw [←Nat.pow_add,Nat.add_sub_of_le w]
    exact le_refl _
  have m₁:1024*(2^(k-c.m)*d.due c.m)≤d.due k:=by
    rw [due,←Nat.mul_assoc (2^(k-c.m)),←Nat.pow_add,Nat.sub_add_cancel w,Nat.mul_left_comm 1024]
    exact mul_le_mul_left _ g
  have m₂:4*(2^c.n*d.due (k-c.n))≤d.due k:=by
    rw [due,←Nat.mul_assoc (2^c.n),←Nat.pow_add,Nat.add_sub_of_le v,Nat.mul_left_comm 4]
    exact mul_le_mul_left _ gr
  rw [Nat.mul_assoc p] at a
  change 256*(steps (order k)*y)≤p*d.due k at a
  change 2*(2*StreamRoot.wing k)*y+(8*(2^(k-c.m)*(p*d.due c.m))+
    2*(D*2^(k-c.m-c.n)*(p*d.due c.n)))+2^c.n*(p*d.due (k-c.n))≤_
  have shift (x z:Nat):x*(p*z)=p*(x*z):=Nat.mul_left_comm ..
  simp only [shift,←Nat.mul_add p,normal]
  have b:1024≤d.due k:=le_trans (le_mul_of_pos_right _ (two_pow_pos _ : 0<steps (order k)))
    (le_trans (stepBudget r d) (le_mul_of_pos_left _ (two_pow_pos k)))
  have excess:8*(2^(k-c.m)*d.due c.m)+2*(D*2^(k-c.m-c.n)*d.due c.n)+
      2^c.n*d.due (k-c.n)+d.due k/8≤3*d.due k/4:=by omega
  have q:=mul_le_mul_left p excess
  rw [Nat.mul_add p] at q
  have t:=Nat.div_add_mod (d.due k) 8
  have t':=Nat.mod_lt (d.due k) (by decide:0<8)
  have le:d.due k≤16*(d.due k/8):=by omega
  have o:=mul_le_mul_left p le
  rw [Nat.mul_left_comm p 16] at o
  rw [←Nat.mul_assoc 2 3, Nat.mul_assoc (2*3)]
  simp only [Nat.mul_add p] at q ⊢
  omega

theorem repairCost (A:Nat)(pos:1≤A)(d:Fine.Plan) (reserve:repairB≤d.D):Tail fun k=>
    let c:=panel k
    let u:=StreamRoot.wing k
    let v:=2^k
    Halo.Room A c.m c.f u k ∧
    ∀p q:Nat, 2*q≤Nested.price d.G k →
      v+v+Halo.invoice u k (v*q)≤d.due k ∧
      Halo.tariff c.m c.f u k (p*v*q) (p*d.due c.n) (p*d.due c.m) (p*d.due (k-c.n))≤p*(3*d.due k/4):=by
  have big:Tail fun k=>A≤J k:=((yg.next yg) A).mono fun _ a=>le_trans a
    (le_mul_of_pos_left _ (by decide:0<8))
  refine (eventual.and big).mono ?_
  intro k ⟨r,h⟩
  have tg:=space pos r h
  refine ⟨tg,?_⟩
  intro p q cap
  have scale (v:Nat):256*(steps (order k)*(v*q))≤v*d.cost k:=by
    rw [Nat.mul_left_comm (steps _),Nat.mul_left_comm 256]
    exact mul_le_mul_left _ (readout d r reserve cap)
  exact ⟨localCover r (scale _),recursiveCover r tg (scale _)⟩
end Pro9.B10.Q64.Fixed.Fine
end
end

section
open Nat (le_mul_of_pos_left le_mul_of_pos_right le_of_eq le_of_lt le_refl le_trans mul_le_mul
  mul_le_mul_left mul_le_mul_right pow_le_pow_right two_pow_pos)
open OAI.PowerSaving.RAM.SumRing
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
open Pro8 Pro8.JointSelector Pro8.Bare Pro8.Shear Pro8.Label Pro8.Label.Panel
open Pro8.MixedLifts Pro8.PathPaid
namespace Pro9.B10.Q64.Fixed.Plain
open StreamRoot (panel Good)
noncomputable section
theorem workOK {k f r:Nat} (p:1≤r) (h:2*f≤r) : 2^k+2^k*f≤2^k*r:=by
  rw [show 2^k+2^k*f=2^k*(1+f) by rw [Nat.mul_add,Nat.mul_one]]
  exact mul_le_mul_left _ (by omega)

theorem feeOK {k f r:Nat} (h:2*f≤r) (a:Nat) : a*2^k*f≤a*(3*(2^k*r)/4):=by
  rw [Nat.mul_assoc]
  have b:=mul_le_mul_left (2^k) h
  rw [Nat.mul_left_comm] at b
  exact mul_le_mul_left _ (by omega)

end
end Pro9.B10.Q64.Fixed.Plain
end
end


section


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
open Pro8 JointSelector MixedLifts Label JordanTape Stream238 Dot.Weave
open Nat (mul_le_mul_left le_of_lt le_refl le_trans)
namespace Pro9.B10.Q64.Fixed.Twin
open Joint (Kind Job)
open Joint.Kind
open StreamRoot (panel Good)
open CounterSupport.Batch (len)
noncomputable section
abbrev Plan:=Fine.Plan
def due (d:Plan) (u:Job):Nat:=
  match u.1 with
  | walsh=>min (d.due u.2) (Fixed.bill 0 u.2)
  | sign=>2^u.2*len u.2^129
  | pencil=>2^u.2*max 1 (Nested.price d.G u.2)

theorem wide (d:Plan) (u:Job):2^u.2≤due d u:=by
  unfold due; split
  · exact Nat.le_min.mpr ⟨Nat.le_mul_of_pos_right _ (Nat.succ_pos _),Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩
  · exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (ypos _))
  exact Nat.le_mul_of_pos_right _ (Nat.le_max_left ..)

variable [σ:Venue]

def act (u:Job):Op:=
  match u.1 with
  |walsh=>Slab.H u.2 0
  |sign=>Orbit.standard u.2
  |pencil=>Bare.T (panel u.2).m (panel u.2).f

abbrev jobs:=Joint.fromJobs act
abbrev Frame (cl:Paint) (d:Plan):=Call.Frame jobs cl (due d)
abbrev branch (cl:Paint) (d:Plan):=Call.branch jobs cl (due d)
abbrev Body (mode:Bool) (cl:Paint) (d:Plan) (v:Nat→Prop):=Call.Body jobs mode cl (due d) v

variable {mode:Bool} {cl:Paint} {ι:Type} {d:Plan}
theorem finite [Venue.Char0] : Call.Finite jobs mode cl:=by
  intro ι r bank k L on below
  cases on
  · exact FiniteRows.walsh below
  · exact FiniteRows.orbit below
  · exact FiniteRows.pencil (fun n => (panel n).m) (fun n => (panel n).f)
      below (fun i => StreamRoot.footprint (k i))

theorem center (f:ι→Frame cl d) (k:ι→Nat) (down:∀i,k i<(f i).job.2)
    {v:Nat→Nat} (cap:∀n,due d (walsh,n)≤v n):
    Slab.Walsh mode cl ((branch cl d).comap f) k (fun i=>(f i).scalar*v (k i)):=by
  have j:=Call.use (mode:=mode) walsh f k down
  have z:=j.mono (fun _=>le_refl _) (fun i=>mul_le_mul_left (f i.1).scalar (cap (k i.1)))
  exact Able.cong z (fun _=>rfl) (fun _=>walsh_image ..)

theorem supply (f:ι→Frame cl d) (k:ι→Nat) (job:∀i,k i=(f i).job.2):
    Wire.Supply mode cl ((branch cl d).comap f) k (fun i=>(f i).scalar):=by
  intro κ φ m h
  have s:=Call.use (mode:=mode) sign (fun i=>f (φ i)) m
    (fun i=>by rw [←job];exact h i)
  simp only [jobs,Joint.fromJobs,act,Orbit.standard,JordanWigner.sum_eq,Executes] at s
  exact Able.mono s (fun _=>le_refl _) (fun i=>mul_le_mul_left _
    (mul_le_mul_left _ (Nat.pow_le_pow_left (ymono (le_of_lt (h i.1))) _)))

theorem call (f:ι→Frame cl d) (k:ι→Nat) (g:∀i,Good (k i))
    (down:∀i,k i<(f i).job.2):
    Executes mode cl ((branch cl d).comap f) (fun i=>2^k i) (hdr:=w) k
      (fun i=>Bare.T (panel (k i)).m (panel (k i)).f)
      (fun i=>2^k i*Nested.price d.G (k i)) (fun i=>(f i).scalar*(2^k i*Nested.price d.G (k i))):=by
  have x:=Call.use (mode:=mode) pencil f k down
  have eq i:=Nat.max_eq_right (Nested.live d.good.pos (g i))
  simp only [due,eq] at x
  exact x.mono (fun _=>Nat.zero_le _) (fun _=>le_refl _)
open Label.Panel
variable [Venue.Char0]

theorem readout {hdr:Ty} (f:ι→Frame cl d) (k:ι→Nat)
    (H:ι→hdr.Cell) (job:∀i,k i=(f i).job.2) (g:∀i,Good (k i)) (deep:∀i,Nested.Deep (k i))
    (t:ThinStock (antimix mode ((branch cl d).comap f) H) k (fun i=>panel (k i))):
    let q i:=Nested.cost (Nested.price d.G) (panel (k i))
    ∀plain,Executes mode cl ((branch cl d).comap f) (fun i=>2^k i) H
      (fun i=>Arm.readout plain (panel (k i)) (k i))
      (fun i=>2^k i*Fine.price (k i) (q i))
      (fun i=>(f i).scalar*2^k i*Fine.price (k i) (q i)):=by
  intro q plain
  let b:=(branch cl d).comap f
  have config i:=Nested.setup (g i) (deep i)
  let C i:=panel (k i)
  let next i:=Nested.L (C i)
  have child:=call (mode:=mode) f next deep
    (fun i=>by rw [←job];exact (config i).descent)
  rw [funext fun i=>Nested.row (show (panel (next i)).m=Nested.m (C i) from rfl)
    (show (panel (next i)).f=Nested.f (C i) from rfl)] at child
  let u i:=(f i).scalar
  let U i:=2^k i*q i
  have pilot:=Nested.run (Nested.price d.G) (C:=C) (mode:=mode) (k:=k) (cl:=cl)
    (bank:=b) (head:=H) (u:=u) config t (StreamPilot.narrow g)
    child
  have wa:=center (mode:=mode) (v:=Fixed.bill 0) f (fun i=>(panel (k i)).f)
    (fun i=>by rw [←job];exact StreamRoot.fdown (g i)) (fun _=>Nat.min_le_right ..)
  exact StreamRoot.assemble plain (C:=C) (R:=u) (U:=U) (V:=fun i=>u i*U i)
      (W:=fun i=>u i*Fixed.bill 0 (C i).f) (D:=fun i=>StreamRoot.home (k i))
      (StreamRoot.stock g t) (fun i=>StreamRoot.wide (k i)) (fun i=>StreamRoot.room (g i))
      (supply f k job) wa pilot (fun i=>Fine.workCap (g i) (q i))
      (fun i=>Fine.feeCap (g i) (u i) (q i))
end
end Pro9.B10.Q64.Fixed.Twin

namespace Pro9.B10.Q64.Fixed.Fine
open StreamRoot
noncomputable section


variable [σ:Venue] [Venue.Char0]

def tariff {G:Nat→Nat} (okG:Factor G):Twin.Plan:=⟨G,okG,repairB,by decide⟩

theorem paidJobs (d:Fine.Plan) (reserve:repairB≤d.D)
    (grow:Tail fun k=>Nested.A*StreamRoot.z k*d.G (Nested.L (panel k))≤d.G k)
    (mode:Bool) (cl:Paint):∃valid,Tail valid ∧ Twin.Body mode cl d valid:=by
  obtain ⟨A,apos,repair⟩:=Halo.repair.{0} mode cl
  have all:=(Nested.eventual.and (Nested.close d.good.pos grow)).and
    (d.smallPrice.and (repairCost A apos d reserve))
  refine ⟨_,all,?_⟩
  change Twin.Body mode cl d _
  intro ι on f k good
  let B:=(Twin.branch cl d).comap f
  let u i:=(f i).scalar
  have hw:Small B.B (fun i=>2^k i):=Small.self _
  have sc i:Good (k i):=(good i).1.1.1
  have child i:Nested.Deep (k i):=(good i).1.1.2
  have close i:= (good i).1.2
  obtain ⟨s,H,load,g,wingCode⟩:=StreamRoot.mountWing mode hw sc
  have output:=Twin.readout (mode:=mode) f k H (fun _=>rfl) sc child g
  cases on with
  | sign=>
    have a:=CounterSupport.Batch.Drive.signed mode cl
    exact Able.mono (Able.of_can (a.reindex (Prod.map k id))) (fun _=>le_refl _) (fun _=>Nat.zero_le _)
  | pencil=>
    have plain:=output true
    simp only [Arm.readout,ite_true] at plain
    simp only [Twin.due]
    have r i:=le_trans (close i) (Nat.le_max_right 1 (Nested.price d.G (k i)))
    exact (plain.header load).mono (fun i=>Plain.workOK (Nat.le_max_left ..) (r i.1)) (fun i=>Plain.feeOK (r i.1) _)
  | walsh=>
    have room i:=(good i).2.2.1
    have small (i:ι):(panel (k i)).m<k i:=by
      have a:2*(panel (k i)).f*(panel (k i)).m+(panel (k i)).m≤k i:=Halo.Room.fits (room i)
      have b:0<2*(panel (k i)).f*(panel (k i)).m:=Nat.mul_pos (Nat.mul_pos (by decide)
        (fits (sc i)).1.nonzero) (g.shape i).mp
      omega
    have self (n:ι→Nat) (down:∀i,n i<k i):=Twin.center (mode:=mode) (v:=d.due) f n down (fun _=>Nat.min_le_left ..)
    have left:=self (fun i=>(panel (k i)).n) (fun i=>(fits (sc i)).1.taken)
    have top:=self (fun i=>(panel (k i)).m) small
    have rest:=self (fun i=>k i-(panel (k i)).n) (fun i=>(fits (sc i)).1.leftover)
    have task:=output false
    simp only [Arm.readout,Bool.false_eq_true,ite_false] at task
    let nm i:=(panel (k i)).m
    let nf i:=(panel (k i)).f
    have done:=repair (bank:=B) (head:=H) (m:=nm) (f:=nf) (h:=fun i=>StreamRoot.wing (k i)) (k:=k)
      g.m wingCode g.k g.kit room task left top rest

    have z i:=(good i).2.2.2 (u i) _ (close i)
    have eq (i:ι):Twin.due d (.walsh,k i)=d.due (k i):=
      Nat.min_eq_left (good i).2.1
    simp only [eq]
    refine (done.header load).mono ?_ (fun i=>(z i.1).2)
    rintro ⟨i,_⟩
    exact le_trans (Nat.add_le_add_right (Nat.le_add_right ..) _) (z i).1
theorem joined {G:Nat→Nat} (okG:Factor G)
    (grow:Tail fun k=>Nested.A*StreamRoot.z k*G (Nested.L (panel k))≤G k)
    :Fine.Solved G:=by
  intro mode cl
  let d:=tariff okG
  obtain ⟨_,good,pay⟩:=paidJobs d (le_refl _) grow mode cl
  have run:=Call.solve (mode:=mode) (cl:=cl) Twin.finite (Twin.due d) (Twin.wide d)
    good pay Joint.Kind.walsh (id:Nat→Nat)
  refine Can.weaken (Can.congr run (fun _=>walsh_image ..)) ⟨d.D,?_⟩
  intro i
  rw [Nat.mul_succ]
  exact Nat.add_le_add (le_trans (Nat.min_le_left ..) (d.toRate _)) d.live
end
end Pro9.B10.Q64.Fixed.Fine
end
end


section
open OAI.PowerSaving RAM Bench Ty ReelKit Spectral Modulus
open Pro9.B10 LineWalsh
namespace Pro9.B10.Q64.Compact
open Fixed
set_option maxHeartbeats 2400000

variable [F:Venue] [Venue.Char0]
theorem inner : Runs (fun k=>2^k*invoice k) := by
  have q:Fine.Factor density:=⟨density_pos,fun h=>density_mono h,density_small⟩
  have go:Tail fun k=>Nested.A*StreamRoot.z k*density (Nested.L (StreamRoot.panel k))≤density k:=
    ((growth (A:=Nested.A) (by decide)).and StreamRoot.eventual).mono
      fun _ v=>v.1 _ (StreamPilot.dimensions v.2).2.2.2
  have sol:=Fine.joined q go
  exact fun cl v=>sol v cl

end Pro9.B10.Q64.Compact
namespace Pro9.B10.Q64.Iterated.Explicit
noncomputable section
variable [F:Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]
theorem all_positive_from46 {E:Nat}(he:46≤E):∃d:Nat→Nat,AllAt (F:=F) E d:=
  fromRuns he Compact.inner
theorem all_positive46: ∃d:Nat→Nat,AllAt (F:=F) 46 d:=all_positive_from46 (by decide)
#print axioms all_positive46
theorem all_positive_at {E:Nat}(he:68≤E):∃d:Nat→Nat,AllAt (F:=F) E d:=
  all_positive_from46 (Nat.le_trans (by decide:46≤68) he)
theorem all_positive68: ∃d:Nat→Nat,AllAt (F:=F) 68 d:=all_positive_at (by decide)
theorem all_positive69: ∃d:Nat→Nat,AllAt (F:=F) 69 d:=all_positive_at (by decide)

end
end Pro9.B10.Q64.Iterated.Explicit

namespace Pro9.B10.Q64
open Iterated.Explicit Iterated.Audit
namespace Compact
variable [F:Venue] [Quarter] [PhaseLaw] {d:Nat→Nat}


def ExactWith (work:Nat→Nat→Nat) (mode:Bool) (N:Nat→Nat) {X:Type} (t:Ty) (cl:Paint)
    (load:Nat→F.K→X→t.Cell) (out:Nat→X→Line):Prop:=
  ∃ (o:Prog false w w) (s:Prog mode t (a (c cl))) (C p:Nat),
  ∀ n:Nat, 0<n →
    let v:=exec o n
    let m:=v.val
    v.valid ∧ v.peak≤(n+2)^p ∧ 0<m ∧ m<8*N n^3 ∧ N n∣m ∧
    PrimRoot (knot m) m ∧ knot m^(m/N n)=knot (N n) ∧
    ∀ x:X, let z:=exec s (load n (knot m) x)
      z.valid ∧ z.peak≤(n+2)^p ∧ z.val=Tape.tab (N n) (out n x) ∧
      v.work+1+z.work+10*(n+2)≤(n+2)^p ∧
      v.work+1+z.work≤work C n

theorem forgetPlan {E:Nat} {mode:Bool} {N:Nat→Nat} {X:Type} {t:Ty} {cl:Paint}
    {load:Nat→F.K→X→t.Cell} {out:Nat→X→Line}
    (h:OutputAt E d mode N N t cl load out):
    ExactWith (fun C n => cost63 C E n) mode N t cl load out:=by
  obtain ⟨o,s,C,p,h⟩:=h
  refine ⟨o,s,C,p,fun n hn=>?_⟩
  obtain ⟨v,l,_,m,u,w,r,q,run⟩:=h n hn
  exact ⟨v,l,m,u,w,r,q,run⟩

end Compact

namespace Iterated.Explicit
variable [F:Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]

abbrev DFTWith (work:Nat→Nat→Nat) : Prop :=
  Compact.ExactWith work false id (p w (p sc (a (c .left)))) .left
    (fun n r (x:Line)=>(n,r,Tape.tab n x)) (fun n=>freq n (knot n))

theorem exact_dft63_at {E:Nat} (he:46≤E) :
    DFTWith (fun C n => cost63 C E n) := by
  obtain ⟨_,h,_,_⟩ := all_positive_from46 (F:=F) he
  exact Compact.forgetPlan h

theorem exact_dft63_46 : DFTWith (fun C => cost63 C 46) :=
  exact_dft63_at (Nat.le_refl _)

theorem exact_dft63_69 : DFTWith (fun C n => cost63 C 69 n) :=
  exact_dft63_at (by decide)

theorem exact_dft63_one_radical :
    DFTWith (fun C n => C*n*(Audit.product63 n*2^(138*star n)).sqrt) := by
  obtain ⟨o,s,C,p,h⟩:=exact_dft63_69 (F:=F)
  refine ⟨o,s,C,p,fun n hn=>?_⟩
  obtain ⟨v,l,m,u,w,r,q,run⟩:=h n hn
  refine ⟨v,l,m,u,w,r,q,fun x=>?_⟩
  obtain ⟨ok,peak,value,total,work⟩:=run x
  refine ⟨ok,peak,value,total,Nat.le_trans work ?_⟩
  simp only [cost63, Nat.mul_assoc (C*n)]
  exact Nat.mul_le_mul_left _ (oneRadical _ _)

#print axioms all_positive69
#print axioms exact_dft63_46
#print axioms exact_dft63_69
#print axioms exact_dft63_one_radical
end Iterated.Explicit
end Pro9.B10.Q64
end


section
open OAI.PowerSaving RAM Bench Ty ReelKit Spectral Modulus
open Pro9.B10 LineWalsh
namespace Pro9.B10.Q64.Compact
open Iterated.Explicit Iterated.Audit

theorem cost69_eq (C n:Nat) :
    cost63 C 69 n=C*n*(lower (lg n)).sqrt*2^(69*star n):=by
  rw [cost63,product63_eq]

theorem native [F:Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect] :
    ∃ d:Nat→Nat, (∀ m:Bool, FourierKernel.{0} (batchPlan d) m) ∧ Prices d :=
  outer inner

variable [F:Venue] [Quarter] [PhaseLaw]

def Exact := ExactWith (F:=F) (fun C n => C*n*(lower (lg n)).sqrt*2^(69*star n))

variable [Venue.Char0] [Dual] [Reflect]

theorem exact_dft63_69 :
    Exact false id (p w (p sc (a (c .left)))) .left
      (fun n r (x:Line)=>(n,r,Tape.tab n x)) (fun n=>freq n (knot n)):=by
  simpa only [Exact, DFTWith, cost69_eq] using Iterated.Explicit.exact_dft63_69 (F:=F)

theorem exact_conv63_69 :
    Exact true convLen Iterated.Wrap.Input .both pairInput
      (fun n x=>linearCoeff n x.1 x.2):=by
  obtain ⟨_,_,h,_⟩:=all_positive69 (F:=F)
  simpa only [Exact, cost69_eq] using forgetPlan h

end Pro9.B10.Q64.Compact

#print axioms Pro9.B10.Q64.Compact.native
#print axioms Pro9.B10.Q64.Compact.exact_dft63_69
#print axioms Pro9.B10.Q64.Compact.exact_conv63_69
end


section
namespace NativeTarget
open OAI.PowerSaving RAM Ty ReelKit Pro9.B10.Q64.Iterated


def BoundedBy (work : Nat → Nat → Nat) (W : Nat → Nat) : Prop :=
  ∃ C : Nat, ∀ n : Nat, 0 < n → W n ≤ work C n

def Logception3At (E : Nat) := BoundedBy (fun C => Audit.cost63 C E)
def Logception3 := Logception3At 69

theorem relax {E D : Nat} (h : E ≤ D) {W : Nat → Nat}
    (price : Logception3At E W) : Logception3At D W := by
  obtain ⟨C,paid⟩ := price
  exact ⟨C,fun n hn => Nat.le_trans (paid n hn) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right (star n) h)))⟩


def HalfPlus (W : Nat → Nat) : Prop :=
  ∀ q : Nat, 0 < q → ∃ B T : Nat, ∀ n : Nat, T ≤ n →
    W n ^ (2*q) ≤ B * (n^2 * n.log2)^q * n.log2.log2^(q+2)

section
variable [F : Venue] [Quarter] [PhaseLaw]
abbrev Vec (n : Nat) := Fin n → F.K
def atIndex {n : Nat} (x : Vec n) (j : Nat) : F.K :=
  if hj : j < n then x ⟨j,hj⟩ else 0
def sum (n : Nat) (f : Nat → F.K) : F.K :=
  Nat.rec (motive := fun _ => F.K) 0 (fun i acc => acc + f i) n
def dft (n : Nat) (x : Vec n) : Vec n := fun j =>
  sum n fun k => (knot n)^(j.val*k) * atIndex x k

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
end
end NativeTarget

section
open Nat (le_trans mul_le_mul mul_le_mul_left mul_le_mul_right pow_le_pow_left)
open Pro9.B10.Q64 Pro9.B10.Q64.Compact
namespace NativeTarget


private def weight (x : Nat) := 2^(138*star x) * lower x

private theorem nextWeight {x : Nat} (h : 1 < x) :
    weight x = 2^138 * (x-1) * weight (lg x) := by
  rw [weight, star_step h, lower_step h, Nat.mul_succ, Nat.pow_add, weight]
  ac0



private theorem bounded (q : Nat) : Tail fun x => weight x ^ q ≤ x^(q+2) := by
  obtain ⟨B,b⟩ := quadratic
  refine ((far 2).and (log_growth.lift (exponential ((2^69*B^2*2^4)^q) (4*q)))).mono ?_
  rintro x ⟨p,m⟩
  have r : lg x ≤ x.log2+1 := lg_le.mpr (Nat.le_of_lt Nat.lt_log2_self)
  have u : (2^69 * mass (lg x)^2)^q ≤ x := by
    apply le_trans (pow_le_pow_left (mul_le_mul_left _ (pow_le_pow_left (le_trans (b _)
      (mul_le_mul_left _ (pow_le_pow_left (by omega : lg x+1 ≤ 2*(x.log2+1)) 2))) 2)) q)
    rw [Nat.mul_pow B, ←Nat.pow_mul _ 2 2, Nat.mul_pow 2 (x.log2+1), ←Nat.mul_assoc (B^2), ←Nat.mul_assoc (2^69),
      ←Nat.mul_assoc (2^69), Nat.mul_pow _ _ q, ←Nat.pow_mul]
    exact le_trans m (Nat.log2_self_le (by omega))
  have v : weight x ≤ x * (2^69 * mass (lg x)^2)^2 := by
    rw [nextWeight p, Nat.mul_right_comm, Nat.mul_comm _ (x-1)]
    apply mul_le_mul (Nat.sub_le ..)
    rw [Nat.mul_pow (2^69), ←Nat.pow_mul, show 69*2=138 by decide]
    apply mul_le_mul_left
    rw [←Nat.pow_mul, mass, Nat.mul_pow, ←Nat.pow_mul, weight]
    exact mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
      (Nat.le_self_pow (by decide) _)
  apply le_trans (pow_le_pow_left v q)
  rw [Nat.mul_pow x, Nat.pow_right_comm _ 2 q, Nat.pow_add]
  exact mul_le_mul_left _ (pow_le_pow_left u 2)

theorem halfPlus_of_logception3 {W : Nat → Nat} (hw : Logception3 W) : HalfPlus W := by
  obtain ⟨C,c⟩ := hw
  change ∀ n, 0 < n → W n ≤ C * n * (Iterated.Audit.product63 n).sqrt * 2^(69 * star n) at c
  intro q _
  have g : Grows lg := fun t => (log_growth t).mono fun n p => le_trans p (floor n)
  obtain ⟨T,b⟩ := ((log_growth.next log_growth 2).and ((g.next g).lift (bounded q)))
  refine ⟨(C^2*2^138*2^138)^q * 2^(q+2),T,fun n hn => ?_⟩
  obtain ⟨p,w⟩ := b hn
  change 2 ≤ n.log2.log2 at p
  have r : 1 < n.log2 := le_trans p (Nat.log2_le_self _)
  have s : 1 < n := le_trans r (Nat.log2_le_self _)
  have l : lg n ≤ n.log2+1 := lg_le.mpr (Nat.le_of_lt Nat.lt_log2_self)
  have v : lg (lg n) ≤ 2*n.log2.log2 := by
    apply le_trans (lg_le.mpr (le_trans l Nat.lt_log2_self))
    omega
  have a : weight (lg n) ≤ 2^138*n.log2*weight (lg (lg n)) := by
    rw [nextWeight (le_trans r (floor n))]
    exact mul_le_mul_right _ (mul_le_mul_left _ (by omega))
  have j : W n ^ 2 ≤ (C^2*2^138*2^138) * (n^2*n.log2) * weight (lg (lg n)) := by
    apply le_trans (pow_le_pow_left (c n (by omega)) 2)
    rw [Iterated.Audit.product63_eq, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ←Nat.pow_mul,
      show 69*star n*2=138*star n by omega, star_step s, Nat.mul_succ, Nat.pow_add]
    apply le_trans (mul_le_mul_right _ (mul_le_mul_left _ (sq_l _)))
    apply le_trans _ (le_trans (mul_le_mul_left (C^2*n^2*2^138) a) ?_)
    · unfold weight
      exact Nat.le_of_eq (by ac0)
    exact Nat.le_of_eq (by ac0)
  rw [Nat.pow_mul]
  apply le_trans (pow_le_pow_left j q)
  rw [Nat.mul_pow _ (weight _) q, Nat.mul_pow _ (n^2*n.log2) q]
  apply le_trans (mul_le_mul_left _ (le_trans w (pow_le_pow_left v (q+2))))
  rw [Nat.mul_pow 2 n.log2.log2]
  exact Nat.le_of_eq (by ac0)

end NativeTarget
end

namespace NativeTarget
open OAI.PowerSaving RAM Ty ReelKit Pro9.B10.Q64.Iterated



theorem program_of_cost [F : Venue] [Quarter] [PhaseLaw] {work : Nat → Nat → Nat}
    (proof : Explicit.DFTWith (F:=F) work) :
    ∃ order solve W, DFTProgram (F := F) order solve W ∧ BoundedBy work W := by
  obtain ⟨o,s,C,p,run⟩ := proof
  let W := fun n : Nat => min (work C n) ((n+2)^p - 10*(n+2))
  refine ⟨o,s,W,⟨p+6,fun n hn => ?_⟩,⟨C,fun _ _ => Nat.min_le_left ..⟩⟩
  obtain ⟨valid,peak,pos,small,_,_,_,evaluate⟩ := run n hn
  have cap : (n+2)^p ≤ (n+2)^(p+6) := Nat.pow_le_pow_right (by omega) (by omega)
  have ord : (exec o n).val ≤ (n+2)^(p+6) := by
    apply Nat.le_trans (Nat.le_of_lt small)
    have first : 8*n^3 ≤ (n+2)^3*(n+2)^3 := Nat.mul_le_mul
      (Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 3) (Nat.pow_le_pow_left (by omega) _)
    rw [← Nat.pow_add] at first
    exact Nat.le_trans first (Nat.pow_le_pow_right (by omega) (by omega))
  have wcap : W n + 10*(n+2) ≤ (n+2)^(p+6) := by
    have paid := (evaluate (fun _ => 0)).2.2.2.1
    have bounded : W n ≤ (n+2)^p - 10*(n+2) := Nat.min_le_right ..
    omega
  refine ⟨wcap,Nat.le_trans peak cap,valid,pos,Nat.lt_of_lt_of_le small
    (Nat.mul_le_mul_right _ (by decide : 8 ≤ (1024 : Nat))),ord,fun x => ?_⟩
  have load : Tape.tab n (atIndex x) = (⟨n,x⟩ : Tape F.K) := by
    exact congrArg (fun v : Fin n → F.K => (⟨n,v⟩ : Tape F.K))
      (show (fun j : Fin n => atIndex x j.val) = x from funext fun j => dite_eq_left j.isLt)
  have result := evaluate (atIndex x)
  simp only [load] at result
  obtain ⟨ok,pk,out,poly,bill⟩ := result
  exact ⟨ok,Nat.le_trans pk cap,Nat.le_min.mpr ⟨bill,Nat.le_sub_of_add_le poly⟩,out⟩

variable [F : Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]

theorem logception3_at {E : Nat} (h : 46 ≤ E) :
    ∃ order solve W, DFTProgram (F:=F) order solve W ∧ Logception3At E W :=
  program_of_cost (Explicit.exact_dft63_at h)

theorem logception3_46 :
    ∃ order solve W, DFTProgram (F:=F) order solve W ∧ Logception3At 46 W :=
  logception3_at (Nat.le_refl _)

theorem logception3 :
    ∃ order solve W, DFTProgram (F:=F) order solve W ∧ Logception3 W :=
  logception3_at (by decide)

end NativeTarget

namespace Pro9.B10.Q64.Compact
open NativeTarget


theorem paid {W:Nat→Nat} (h:Within W) :
    ∃ B T:Nat,∀ n,T≤n→W n^2≤B*n^2*n.log2*n.log2.log2^2:=by
  have price : Logception3At 46 W := by
    obtain ⟨C,c⟩:=h
    refine ⟨C,fun n hn => ?_⟩
    change W n ≤ Iterated.Audit.cost63 C 46 n
    rw [Iterated.Audit.cost63, Iterated.Audit.product63_eq, Nat.mul_assoc C n, Nat.mul_assoc C]
    exact c n hn
  obtain ⟨B,T,b⟩:=halfPlus_of_logception3 (relax (by decide : 46 ≤ 69) price) 2 (by decide)
  refine ⟨B,T,fun n hn => ?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [←Nat.pow_mul]
  apply Nat.le_trans (b n hn)
  rw [Nat.mul_assoc B (n^2),Nat.mul_pow (B * _) _ 2,Nat.mul_pow B,←Nat.pow_mul n.log2.log2 2 2]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _))

end Pro9.B10.Q64.Compact

#print axioms NativeTarget.program_of_cost
#print axioms NativeTarget.logception3_46
#print axioms NativeTarget.logception3
#print axioms NativeTarget.halfPlus_of_logception3
#print axioms Pro9.B10.Q64.Compact.paid
end


section
open Nat (le_trans le_of_lt le_of_eq le_refl mul_le_mul mul_le_mul_left mul_le_mul_right
  mul_pos pow_le_pow_left pow_le_pow_right two_pow_pos lt_of_le_of_lt lt_of_lt_of_le)
open OAI.PowerSaving AxisTensor Modulus RAM Bench Parcel
open DigitArith ReelKit Ty Spectral SumRing Festival Venue PlainAxis Dual
open Pro9.B10.LineWalsh
namespace Pro9.B10.Q64.Flat
open Iterated (star lg star_step)
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

def root (k : Nat) := (k+1).sqrt
def invoice (E k : Nat) := root k * 2^(E*star k)
def rate (E n : Nat) := n * root n.log2 * 2^((13+E)*star n)
def Within (E : Nat) (W : Nat → Nat) := ∃ C : Nat, ∀ n, 0<n → W n ≤ C * rate E n

theorem star_mono {x y : Nat} (h : x≤y) : star x ≤ star y := by
  induction y using Nat.strongRecOn generalizing x with
  | ind y ih =>
    by_cases e : 1<x
    · have f:=Nat.lt_of_lt_of_le e h
      rw [star_step e, star_step f]
      exact Nat.succ_le_succ (ih _ (Iterated.descent f) (Iterated.mono h))
    rw [star, ite_eq_left (by omega)]
    exact Nat.zero_le _

theorem root_pos (k : Nat) : 0 < root k := by
  have h := sq_h (k+1)
  unfold root
  apply Nat.pos_of_ne_zero
  intro q
  rw [show (k+1).sqrt=0 by omega] at h
  omega

theorem positive (E k : Nat) : 0 < invoice E k := mul_pos (root_pos _) (two_pow_pos _)

theorem increasing (E : Nat) : Increasing (invoice E) :=
  fun _ _ h => mul_le_mul (sqrt_mono (Nat.succ_le_succ h))
    (pow_le_pow_right (by decide) (mul_le_mul_left E (star_mono h)))

private theorem root_bound (n : Nat) : root n.log2 ≤ n+1 :=
  le_trans (le_trans (Nat.le_self_pow (by decide:2≠0) _) (sq_l _))
    (Nat.succ_le_succ (Nat.log2_le_self _))

private theorem star_bound (n : Nat) : 2^star n ≤ Compact.mass n := by
  have p : 0 < Iterated.lower n := by
    have := Compact.mass_pos n
    exact Nat.pos_of_ne_zero fun eq => by rw [Compact.mass,eq,Nat.mul_zero] at this;omega
  exact le_trans (pow_le_pow_right (by decide) (by omega : star n ≤ 66*star n))
    (Nat.le_mul_of_pos_right _ p)

private theorem finite {W : Nat → Nat} {C E : Nat}
    (h : Tail fun n => W n ≤ C * rate E n) : Within E W := by
  obtain ⟨N,paid⟩:=h
  have cap (k:Nat):∃B:Nat,∀n<k,W n≤B:=by
    induction k with
    | zero=>exact ⟨0,by omega⟩
    | succ k ih=>
      obtain ⟨D,t⟩:=ih
      refine ⟨D+W k,fun n hn=>?_⟩
      by_cases a:n=k
      · subst n;exact Nat.le_add_left ..
      exact le_trans (t _ (by omega)) (Nat.le_add_right ..)
  obtain ⟨D,t⟩:=cap N
  refine ⟨C+D,fun n hn=>?_⟩
  by_cases a:N≤n
  · exact le_trans (paid a) (mul_le_mul_right _ (Nat.le_add_right ..))
  have pos:0<rate E n:=mul_pos (mul_pos hn (root_pos _)) (two_pow_pos _)
  exact le_trans (t _ (by omega)) (le_trans (Nat.le_add_left ..) (Nat.le_mul_of_pos_right _ pos))

def Prices (E : Nat) (d : Nat → Nat) : Prop :=
  ∀ {f:Nat→Nat}, (∀n,n≤f n ∧ f n≤2*n) → ∀a b:CostWitness, Within E ((batchPlan d).total a b f)

theorem prepare [F:Venue] [Venue.Char0] {E:Nat} {d:Nat→Nat} (r:Prices E d):
    (batchPlan d).Preparation where
  order {N} h g:=by
    have ord : (batchPlan d).modulus = batchWorkModulus := rfl
    rw [ord]
    exact (h.batchWorkModulus_moves g).mono fun _=>Nat.le_add_right ..
  small N hn:=by
    obtain ⟨C,c⟩:=r (f:=id) (by simp [id,Nat.two_mul]) 0 0
    obtain ⟨B,b⟩:=Compact.quadratic
    have s:=Small.self N
    have t:=s.add (Small.const _ 1)
    have m:=(Small.const _ B).mul (t.pow 2)
    refine ((Small.const _ C).mul ((s.mul t).mul (m.pow (13+E)))).mono ?_
    intro i
    have e:=c (N i) (hn i)
    simp only [Bench.Plan.total,Nat.zero_add,Nat.add_zero,Nat.one_mul,id] at e
    apply le_trans (Nat.le_succ _) (le_trans e (mul_le_mul_left _ ?_))
    rw [rate,Nat.mul_comm (13+E), Nat.pow_mul]
    exact mul_le_mul (mul_le_mul_left _ (root_bound _))
      (pow_le_pow_left (le_trans (star_bound _) (b _)) _)

open Grid63 Grid63.Chain Grid63.Chain.Bill
section
variable {E K n N:Nat}

def meter (E K N : Nat) :=
  2 + groupDepth (reduced (batchOrder N)) * invoice E 1 + 2^(tree K N).g +
  (tree K N).d * (10+Pro9.B10.Sparse.height (tree K N).t + invoice E (size K N))

theorem fareMeter (E K N:Nat):(tree K N).fare (invoice E) N=orders N*meter E K N:=by
  unfold Cargo.fare meter Bill.size Parcel.invoice
  dsimp only
  simp only [Nat.mul_add,Nat.mul_two,Nat.add_assoc]
  ac0

private theorem gridBudget {x : Nat} (h : x^2 ≤ 2*n.log2) : x ≤ 4*invoice E n.log2 := by
  have sq := sq_h (n.log2+1)
  have u : x < 2 * (root n.log2 + 1) := by
    apply (Nat.pow_lt_pow_iff_left (by decide:2≠0)).mp
    rw [Nat.mul_pow,root]
    omega
  have m := Nat.le_mul_of_pos_right (root n.log2) (two_pow_pos (E*star n.log2))
  have := root_pos n.log2
  unfold invoice
  omega

private theorem first (E : Nat) : invoice E 1=1 := by
  rw [invoice,star,ite_eq_left (by decide),Nat.mul_zero,Nat.pow_zero,Nat.mul_one]

  have l:=sq_l 2
  unfold root
  change Nat.sqrt 2=1
  have k : (2:Nat).sqrt < 2 := (Nat.pow_lt_pow_iff_left (by decide:2≠0)).mp (le_trans (Nat.succ_le_succ l) (by decide))
  have w: 0 < Nat.sqrt 2 := root_pos 1
  omega

theorem meterBound (E:Nat) (k:GoodCut K) (h:HighBudget N) (hi:N≤2*n)
    (y:1024≤n.log2.log2):
    meter E K N ≤ 192*groupDepth K*(2^(13*star n)*invoice E n.log2):=by
  have z:1024≤n.log2:=le_trans y (Nat.log2_le_self _)
  have clip:axisBudget N≤n.log2+3:=by
    have v:=lmono hi
    unfold axisBudget
    rw [Nat.log2_two_mul (Nat.ne_of_gt h.pos)]
    rw [Nat.log2_two_mul (by have:=h.pos;omega)] at v
    omega
  obtain ⟨height,dep⟩:=overhead k h y clip
  have base:n.log2.log2+1≤4*invoice E n.log2:=by
    apply gridBudget
    have q:1*(n.log2.log2+1)^2≤2^n.log2.log2:=power_volume (by omega)
    have:=Nat.log2_self_le (by omega:n.log2≠0);omega
  have mask:2^(tree K N).g≤4*invoice E n.log2:=by
    apply gridBudget
    rw [←Nat.pow_mul]
    have r:4*(tree K N).g≤(axisBudget N).log2:=count_bits (valid k (raise h)) h.low
    exact le_trans (pow_le_pow_right (by decide) (by omega:_≤(axisBudget N).log2))
      (le_trans (Nat.log2_self_le (Nat.ne_of_gt (Nat.succ_pos _))) (by omega))
  have child:=increasing E (show size K N ≤ n.log2 by have:=widthCut k h;omega)
  let D:=groupDepth K*2^(13*star n)
  have pay:=mul_le_mul (time_bound k h hi)
    (show 10+Pro9.B10.Sparse.height (tree K N).t+invoice E (size K N)≤17*invoice E n.log2 by omega)
  have pos:0<D:=mul_pos (by unfold groupDepth;omega) (two_pow_pos _)
  have room:=Nat.le_mul_of_pos_left (invoice E n.log2) pos
  rw [show 192*groupDepth K*(2^(13*star n)*invoice E n.log2)=192*(D*invoice E n.log2) by unfold D;ac0]
  rw [Nat.mul_left_comm] at pay
  change _≤17*(D*invoice E n.log2) at pay
  unfold meter
  rw [first,Nat.mul_one]
  omega

theorem terminalPrice (E L:Nat) (f:Nat→Nat)(a b:CostWitness)
    (large:L≤axisBudget (f n)) (p:0<n) (lo:n≤f n) (hi:f n≤2*n):
    (Cargo.method L (tree K) (invoice E)).total a b f n≤((a+1+b)*11)*(n*meter E K (f n)):=by
  let N:=f n
  have u:=largeAxes_logSpec N (lt_of_lt_of_le p lo)
  have q:orders N≤8*n:=by have zz:orders N<4*N:=lt_of_le_of_lt (le_of_eq u.square.agrees.symm) u.upper;unfold N at *;omega
  have v:0<meter E K N:=Nat.add_pos_left (Nat.add_pos_right _ (Nat.two_pow_pos _)) _
  have w:=Nat.le_mul_of_pos_right n v
  have x:=mul_le_mul_right (meter E K N) q
  rw [Nat.mul_assoc 8] at x
  change (a+1+b)*(N+Cargo.traffic L (tree K) (invoice E) N+1)≤_
  rw [Cargo.traffic,ite_eq_left large,fareMeter,Nat.mul_assoc]
  apply mul_le_mul_left
  change N+orders N*meter E K N+1≤11*(n*meter E K N)
  change N≤_ at hi
  omega

theorem capped (E L:Nat) (k:GoodCut K) {f:Nat→Nat}
    (hf:∀n,n≤f n ∧ f n≤2*n) (a b:CostWitness):
    Within E ((Cargo.method L (tree K) (invoice E)).total a b f):=by
  apply finite (C:=(a+1+b)*11*(192*groupDepth K))
  refine (((far 1).and (log_growth L)).and
    ((log_growth.next log_growth) 1024)).mono ?_
  rintro n ⟨⟨e,p⟩,y⟩
  obtain ⟨lo,hi⟩:=hf n
  have v:n.log2≤axisBudget (f n):=le_trans (lmono (by omega:n≤2*f n)) (Nat.le_succ _)
  have z:HighBudget (f n):=⟨by omega,le_trans y (lmono v)⟩
  apply le_trans (terminalPrice (K:=K) E L f a b (le_trans p v) e lo hi)
  apply le_trans (mul_le_mul_left _ (mul_le_mul_left _ (meterBound E k z hi y)))
  have grow:invoice E n.log2 ≤ root n.log2 * 2^(E*star n):=
    mul_le_mul_left _ (pow_le_pow_right (by decide) (mul_le_mul_left E (star_mono (Nat.log2_le_self n))))
  apply le_trans (mul_le_mul_left _ (mul_le_mul_left _ (mul_le_mul_left _ (mul_le_mul_left _ grow))))
  rw [rate,Nat.add_mul 13 E,Nat.pow_add]
  exact le_of_eq (by ac0)
end

section
variable [F:Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]
theorem outer {E:Nat} (run:Runs (fun k=>2^k*invoice E k)):
    ∃ d:Nat→Nat, (∀m:Bool, FourierKernel.{0} (batchPlan d) m) ∧ Prices E d:=by
  obtain ⟨K,k⟩:=Grid63.Chain.cutoff
  obtain ⟨L,prod⟩:=Grid63.Chain.production k
  refine ⟨Cargo.traffic L (tree K) (invoice E), ?_, ?_⟩
  · intro m
    exact Cargo.kernel (rate:=invoice E) (prod m) run (positive E) (increasing E)
  · intro f hf a b
    exact capped E L k hf a b
end

open Iterated Iterated.Explicit
section
variable [F:Venue] [Quarter] [PhaseLaw]
omit F [Quarter] [PhaseLaw] in
private theorem length_dvd_modulus (d:Nat→Nat) (N:Nat):N∣(batchPlan d).modulus N := by
  unfold Bench.Plan.modulus
  split
  · exact ⟨2*(batchPlan d).volume N*2^(batchPlan d).order N,by ac0⟩
  · exact Nat.dvd_refl _

def Output (E:Nat) (d:Nat→Nat) (mode:Bool) (N L:Nat→Nat) {X:Type} (t:Ty) (cl:Paint)
    (load:Nat→F.K→X→t.Cell) (out:Nat→X→(Nat→F.K)) : Prop :=
  ∃(o:Prog false w w) (s:Prog mode t (a (c cl))) (C p:Nat),
    ∀ n, 0<n →
      let v:=exec o n
      let m:=v.val
      v.valid ∧ v.peak≤(n+2)^p ∧ m=(batchPlan d).modulus (N n) ∧
      0<m ∧ m<8*N n^3 ∧ N n∣m ∧ PrimRoot (knot m) m ∧ knot m^(m/N n)=knot (N n) ∧
        ∀ x, let z:=exec s (load n (knot m) x)
             z.valid ∧ z.peak≤(n+2)^p ∧ z.val=Tape.tab (L n) (out n x) ∧
             v.work+1+z.work+10*(n+2)≤(n+2)^p ∧
             v.work+1+z.work≤C * rate E n

variable {E:Nat} {d:Nat→Nat} {mode:Bool} {N L:Nat→Nat} {X:Type} {t:Ty} {cl:Paint}
  {load:Nat→F.K→X→t.Cell} {out:Nat→X→(Nat→F.K)}
theorem wire [Venue.Char0] (bounds:Prices E d) (span:∀n,n≤N n ∧ N n≤2*n)
    (hk:lengthOnly.FreeWord fun i=>N (entry i))
    (task:(batchPlan d).Task mode N L t cl
      (fun n x=>load n (knot ((batchPlan d).modulus (N n))) x) out):
    Output E d mode N L t cl load out:=by
  have prep:=prepare bounds
  let M i:=N (entry i)
  have pos (i:Sizes):0<M i:=le_trans i.2 (span _).1
  obtain ⟨s,b,p,r⟩:=Can.unfold_bound task
  obtain ⟨o,a,q,ho⟩:=Can.unfold_bound (prep.order hk pos)
  obtain ⟨C,bill⟩:=bounds span a b
  let P:=batchPlan d
  have g:Small entry M:=((Small.const _ 2).mul (Small.self _)).mono fun i=>(span _).2
  have total:Small entry (fun i=>P.total a b N (entry i)):=
    (Small.const _ (a+1+b)).mul (((prep.small M pos).trans g).add (.const _ 1))
  have u:=(Small.self entry).add (Small.const _ 2)
  obtain ⟨degree,cap⟩:=((total.add ((Small.const _ 10).mul u)).max (u.pow q)).max (u.pow p)
  refine ⟨o,s,C,degree,fun n hn=>?_⟩
  have h:max (max (P.total a b N n+10*(n+2)) ((n+2)^q)) ((n+2)^p)≤(n+2)^degree:=cap ⟨n,hn⟩
  obtain ⟨pair,pb⟩:=Nat.max_le.mp h
  obtain ⟨poly,qb⟩:=Nat.max_le.mp pair
  have v:=ho ⟨n,hn⟩
  obtain ⟨positive,bound⟩:=P.modulusBound (N n) (le_trans hn (span _).1)
  have div:=length_dvd_modulus d (N n)
  dsimp only
  erw [show (exec o n).val=P.modulus (N n) from v.result]
  refine ⟨v.valid,le_trans v.bound qb,rfl,positive,bound,div,knot_primitive _ positive,
    knot_factor positive div,fun x=>?_⟩
  have z:=r (⟨n,hn⟩,x)
  have tim:=(Nat.add_le_add (Nat.add_le_add_right v.time 1) z.time)
  have fee:a*(P.budget (N n)+1)+1+b*(P.budget (N n)+1)≤P.total a b N n:=by
    unfold Bench.Plan.total
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul];omega
  have paid:=le_trans tim fee
  exact ⟨z.valid,le_trans z.bound pb,z.result,le_trans (Nat.add_le_add_right paid _) poly,
    le_trans paid (bill n hn)⟩
end

section
variable [F:Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]

theorem exactDft {E:Nat} (run:Runs (fun k=>2^k*invoice E k)):
    DFTWith (fun C n=>C*rate E n):=by
  obtain ⟨d,kernel,prices⟩:=outer run
  have paid : Output E d false id id (p w (p sc (a (c .left)))) .left
      (fun n r (x:Line)=>(n,r,Tape.tab n x)) (fun n=>freq n (knot n)) :=
    wire prices (by simp [id,Nat.two_mul]) lengthOnly_word (kernel false).deliver
  obtain ⟨o,s,C,p,h⟩:=paid
  refine ⟨o,s,C,p,fun n hn=>?_⟩
  obtain ⟨v,l,_,m,u,w,r,q,run⟩:=h n hn
  exact ⟨v,l,m,u,w,r,q,run⟩

theorem dft {E:Nat} (run:Runs (fun k=>2^k*invoice E k)):
    ∃ o s W, NativeTarget.DFTProgram (F:=F) o s W ∧
      ∃ C:Nat, ∀ n:Nat, 0<n → W n ≤ C*(n*(n.log2+1).sqrt*2^((13+E)*star n)) :=
  NativeTarget.program_of_cost (exactDft run)

#print axioms dft
end
end Pro9.B10.Q64.Flat
end


section
open Nat (le_trans mul_le_mul mul_le_mul_left mul_le_mul_right pow_le_pow_left
  pow_le_pow_right two_pow_pos)
open OAI.PowerSaving RAM Bench Ty ReelKit Spectral Modulus
open Pro9.B10.LineWalsh
namespace Pro9.B10.Q64.Flat
open Iterated (star lg star_step)

private theorem star_le (n:Nat) : 2^star n ≤ Compact.mass n := by
  have p : 0 < Iterated.lower n := by
    have := Compact.mass_pos n
    exact Nat.pos_of_ne_zero fun eq => by rw [Compact.mass,eq,Nat.mul_zero] at this;omega
  exact le_trans (pow_le_pow_right (by decide) (by omega : star n ≤ 66*star n))
    (Nat.le_mul_of_pos_right _ p)


theorem slow (A E:Nat) : Tail fun n => A * 2^(E*star n) ≤ n := by
  obtain ⟨B,b⟩ := Compact.quadratic
  refine ((far 2).and (log_growth.lift (exponential (A*(2*B*2^2)^E) (2*E)))).mono ?_
  rintro n ⟨p,t⟩
  have l : lg n ≤ n.log2+1 := Iterated.lg_le.mpr (Nat.le_of_lt Nat.lt_log2_self)
  have bound : 2^star n ≤ 2*B*2^2*(n.log2+1)^2 := by
    rw [star_step p,Nat.pow_succ,Nat.mul_comm _ 2]
    apply le_trans (mul_le_mul_left 2 (le_trans (star_le _) (b _)))
    rw [Nat.mul_assoc (2*B),←Nat.mul_pow,Nat.mul_assoc]
    exact mul_le_mul_left _ (mul_le_mul_left _ (pow_le_pow_left (by omega) _))
  rw [Nat.mul_comm E, Nat.pow_mul]
  apply le_trans (mul_le_mul_left A (pow_le_pow_left bound E))
  rw [Nat.mul_pow,←Nat.pow_mul,←Nat.mul_assoc]
  exact le_trans t (Nat.log2_self_le (by omega))

private theorem shift {f:Nat→Nat} (E:Nat)
    (h : ∀ A:Nat, Tail fun n => A * 2^(E*star n) ≤ f n)
    (A:Nat) : Tail fun n => A * 2^(E*star n) ≤ f n.log2 := by
  refine ((log_growth 2).and (log_growth.lift (h (A*2^(E*2))))).mono ?_
  rintro n ⟨p,t⟩
  have u : 1<n:=le_trans p (Nat.log2_le_self _)
  have l := Iterated.lg_le.mpr (Nat.le_of_lt (Nat.lt_log2_self (n:=n)))
  have v : star n ≤ star n.log2 + 2 := by
    have a:=star_mono l
    rw [star_step (by omega : 1 < n.log2+1)] at a
    have b : star (lg (n.log2+1)) ≤ star n.log2 :=star_mono (Nat.le_of_lt_succ (Iterated.descent (show 1<n.log2+1 by omega)))
    rw [star_step u]
    omega
  apply le_trans (mul_le_mul_left _ (pow_le_pow_right (by decide:0<2) (mul_le_mul_left E v)))
  rw [Nat.mul_add,Nat.pow_add,Nat.mul_comm (2^(E*star n.log2)),←Nat.mul_assoc]
  exact t

theorem slowLogLog (E:Nat) : Tail fun n => 2^(E*star n) ≤ n.log2.log2 := by
  have h := shift (f:=id) E (fun A=>slow A E)
  simpa only [Nat.one_mul,id] using shift (f:=Nat.log2) E h 1

theorem halfPlus {W : Nat → Nat} {E : Nat} (price : Within E W) : NativeTarget.HalfPlus W := by
  obtain ⟨C,c⟩:=price
  intro q _
  obtain ⟨T,b⟩:=((log_growth.next log_growth 1).and (slowLogLog ((13+E)*(2*q))))
  refine ⟨(C^2*2)^q,T,fun n hn=>?_⟩
  obtain ⟨p,g⟩:=b hn
  change 1≤n.log2.log2 at p
  have l:=le_trans p (Nat.log2_le_self n.log2)
  have u:=le_trans l (Nat.log2_le_self n)
  have r : (C*(n*root n.log2))^2 ≤ C^2*2*(n^2*n.log2) := by
    rw [Nat.mul_pow,Nat.mul_pow,root]
    apply le_trans (mul_le_mul_left _ (mul_le_mul_left _ (le_trans (sq_l _)
      (show n.log2+1≤2*n.log2 by omega))))
    exact Nat.le_of_eq (by ac0)
  apply le_trans (pow_le_pow_left (c n u) _)
  rw [rate, ←Nat.mul_assoc C, Nat.mul_pow _ _ (2*q), ←Nat.pow_mul 2,
    Nat.mul_right_comm (13+E), Nat.pow_mul _ 2 q]
  exact mul_le_mul (by rw [←Nat.mul_pow];exact pow_le_pow_left r q)
    (le_trans g (Nat.le_self_pow (by omega) _))



theorem normalize [F:Venue] {W : Nat → Nat} {C E:Nat} (run:Runs W)
    (cost : Tail fun k => W k ≤ C*(2^k*invoice E k)) :
    Runs (fun k => 2^k*invoice E k) := by
  obtain ⟨N,paid⟩:=cost
  have cap (k:Nat):∃B:Nat,∀n<k,W n≤B:=by
    induction k with
    | zero=>exact ⟨0,by omega⟩
    | succ k ih=>
      obtain ⟨D,t⟩:=ih
      refine ⟨D+W k,fun n hn=>?_⟩
      by_cases a:n=k
      · subst n;exact Nat.le_add_left ..
      exact le_trans (t _ (by omega)) (Nat.le_add_right ..)
  obtain ⟨D,t⟩:=cap N
  intro cl mode
  refine (run cl mode).weaken ⟨C+D+1,fun ⟨k,_⟩=>?_⟩
  change W k + 1 ≤ (C+D+1)*(2^k*invoice E k+1)
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_add C,Nat.mul_add D,Nat.one_mul]
  by_cases h:N≤k
  · have:=paid h;omega
  have:=t k (by omega)
  omega

#print axioms normalize
#print axioms halfPlus
end Pro9.B10.Q64.Flat
end


section
open OAI.PowerSaving AxisTensor Modulus RAM Bench Parcel DigitArith ReelKit Ty Spectral SumRing Festival Venue PlainAxis Dual
open Pro9.B10.LineWalsh
namespace Pro9.B10.Q64.Flat.Scalar66
open Iterated (star lg star_step)
open Nat (le_trans le_of_lt mul_le_mul_left mul_le_mul_right pow_le_pow_right two_pow_pos)
set_option maxHeartbeats 800000
def top (T g:Nat) := 2^(T*lg g.log2)
def level (T g:Nat) := star (2^(g.log2/(4*T)))
theorem below (T g:Nat) : level T g ≤ star g := by
  by_cases e:g=0
  · subst g; simp only [level, show Nat.log2 0 = 0 by decide, Nat.zero_div, Nat.pow_zero]; rw [star, ite_eq_left (by decide : 1≤1)]; exact Nat.zero_le _
  exact star_mono (le_trans (pow_le_pow_right (by decide) (Nat.div_le_self ..))
    (Nat.log2_self_le e))



theorem drop {T g x:Nat} (t:0<T) (big:8*T+4≤g.log2.log2)
    (small:x≤top T g) : level T x + 1 ≤ level T g := by
  let n := g.log2.log2
  have hg:0<g.log2 := by have:=Nat.log2_le_self g.log2;omega
  have u : 0 < 4*T := by omega
  have gl : lg g.log2 ≤ n+1 :=
    Iterated.lg_le.mpr (le_of_lt Nat.lt_log2_self)
  have cap : x.log2 ≤ T*lg g.log2 := by
    have := lmono small
    rwa [top,Nat.log2_two_pow] at this
  have h1 : x.log2 / (4*T) ≤ n/2 := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm 4 T,Nat.mul_assoc]
    exact le_trans cap (mul_le_mul_left T (by omega))
  have h2 : 2^(n/2) ≤ g.log2/(4*T) := by
    apply (Nat.le_div_iff_mul_le u).mpr
    have a:4*T≤2^(n/2) := le_trans (show 4*T ≤ n/2 by omega)
      (le_of_lt (Nat.lt_two_pow_self (n:=n/2)))
    apply le_trans (mul_le_mul_left (2^(n/2)) a)
    rw [←Nat.pow_add]
    exact le_trans (pow_le_pow_right (by decide) (show n/2+n/2≤n by omega))
      (Nat.log2_self_le (Nat.ne_of_gt hg))
  have pos : 1 < 2^(g.log2/(4*T)) := by
    have q:=le_trans (two_pow_pos _) h2
    exact Nat.pow_lt_pow_right (by decide : 1<2) (show 0<g.log2/(4*T) by omega)
  unfold level
  rw [star_step pos]
  apply Nat.succ_le_succ
  apply star_mono
  have ident : lg (2^(g.log2/(4*T))) = g.log2/(4*T) := by
    refine Nat.le_antisymm (Iterated.lg_le.mpr (Nat.le_refl _)) ?_
    exact (Nat.pow_le_pow_iff_right (by decide:1<2)).mp
      (Iterated.lg_le.mp (Nat.le_refl _))
  rw [ident]
  exact le_trans (pow_le_pow_right (by decide) h1) h2

def charge (m:Nat) := 102*256*81*8*m*2*8*202*(3744+144+144)*158
theorem failsFull : 10000 * 2^53 < charge 2700 := by decide
theorem worksHalf : 1000*charge 1350 < 523 * (10000 * 2^53) := by decide
theorem worksMid : 1000*charge 675 < 262 * (10000 * 2^53) := by decide



inductive Paid (T C : Nat) : Nat → Nat → Nat → Prop where
  | direct {g m w} : w ≤ C*m → Paid T C g m w
  | split {g m n v w} : Paid T C g m v → Paid T C g n w → Paid T C g (m+n) (v+w)
  | weaken {g h m n v w} : Paid T C g m v → g ≤ h → m ≤ n → w ≤ v → Paid T C h n w
  | parent {g x m n v w} :
      0 < T → 8*T+4 ≤ g.log2.log2 → x ≤ top T g →
      10000*n ≤ (charge 1350 + 10000*2^51)*m →
      w ≤ C*m → Paid T C x n v → Paid T C g m (w+v)

theorem slots {m n : Nat} (h:10000*n ≤ (charge 1350 + 10000*2^51)*m) :
    m+n ≤ 2^53*m := by
  have : charge 1350 + 10000*2^51 ≤ 10000*(2^53-1) := by decide
  have a:=le_trans h (mul_le_mul_right m this)
  rw [Nat.mul_assoc 10000] at a
  omega

theorem sound {T C g m w:Nat} (paid : Paid T C g m w) :
    w ≤ C*m*2^(53*level T g) := by
  induction paid with
  | direct h=>exact le_trans h (Nat.le_mul_of_pos_right _ (two_pow_pos _))
  | split _ _ a b=>
    rw [Nat.mul_add,Nat.add_mul]
    exact Nat.add_le_add a b
  | @weaken g h m n v w _ gh mn wv a=>
    have ll : level T g ≤ level T h :=
      star_mono (pow_le_pow_right (by decide) (Nat.div_le_div_right (lmono gh)))
    exact le_trans wv (le_trans a (Nat.mul_le_mul (mul_le_mul_left _ mn)
      (pow_le_pow_right (by decide) (mul_le_mul_left _ ll))))
  | @parent g x m n v w t big small bound work _ ih=>
    have a:=drop t big small
    have b:=slots bound
    have e: C*m ≤ C*m*2^(53*level T x):=Nat.le_mul_of_pos_right _ (two_pow_pos _)
    apply le_trans (Nat.add_le_add (le_trans work e) ih)
    rw [←Nat.add_mul,←Nat.mul_add]
    apply le_trans (mul_le_mul_right _ (mul_le_mul_left C b))
    rw [Nat.mul_comm (2^53) m,←Nat.mul_assoc C m,Nat.mul_assoc (C*m),←Nat.pow_add]
    exact mul_le_mul_left _ (pow_le_pow_right (by decide) (by omega))


def Certified (T C : Nat) (W:Nat→Nat) : Prop :=
  Tail fun k => ∃ d:Nat, 0<d ∧ Paid T C k (d*(2^k*root k)) (d*W k)

theorem bound {T C:Nat} {W:Nat→Nat} (bill:Certified T C W) :
    Tail fun k => W k ≤ C * (2^k * invoice 53 k) := by
  refine Tail.mono bill ?_
  rintro k ⟨den,p,h⟩
  have w:=sound h
  apply Nat.le_of_mul_le_mul_left _ p
  apply le_trans w
  have e:=pow_le_pow_right (by decide : 0<2) (mul_le_mul_left 53 (below T k))
  apply le_trans (mul_le_mul_left _ e)
  unfold invoice
  exact Nat.le_of_eq (by ac0)



theorem toDft [F:Venue] [Venue.Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]
    {T C:Nat} {W:Nat→Nat} (run:Runs W) (bill:Certified T C W) :
    ∃ o s W', NativeTarget.DFTProgram (F:=F) o s W' ∧
      ∃ c:Nat, ∀ n:Nat, 0<n → W' n ≤ c*(n*(n.log2+1).sqrt*2^(66*star n)) :=
  dft (E:=53) (normalize run (bound bill))

#print axioms drop
#print axioms sound
#print axioms toDft
end Pro9.B10.Q64.Flat.Scalar66
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty Bench
open Pro8.JointSelector (Line Op)
open Pro8.JordanTape Pro8.MixedLifts
open Pro9.B10.Q64.Flat.Scalar66
open Nat (le_trans le_refl le_of_lt pow_le_pow_left pow_le_pow_right
  two_pow_pos le_max_left le_max_right mul_le_mul_left mul_le_mul_right)

namespace WidthBody
noncomputable section
set_option maxHeartbeats 1100000
structure Job where
  g : Nat
  m : Nat
  k : Nat
  row : Nat
  col : Nat
  dyadic : ∃ h : Nat, g = 2^h
  live : 0 < m
  slots : m^64 ≤ g
  space : 4*m*g+2*m ≤ k
  rx : row < 4
  cx : col < 4
  diff : row ≠ col

def price (T : Nat) (u : Job) : Nat :=
  2^u.k * (u.g * (u.m.log2 + 1)).sqrt * 2^(53 * level T u.g)

def coeff : Nat := 256*84*8*900*2*8*202*4032*158

theorem margin : 4 * (3 * 101 * coeff) ≤ 3 * (2 * 100 * 100 * 2^53) := by decide

theorem allowed {T g r n w : Nat} (pos : 0<T) (big : 8*T+4≤g.log2.log2)
    (small : r≤top T g)
    (bound : (2*100*100)*w ≤ 3*101*coeff*(n*2^(53*level T r))) :
    w ≤ 3*(n*2^(53*level T g))/4 := by
  have dropR := drop pos big small
  have hm := Nat.mul_le_mul_right (n*2^(53*level T r)) margin
  have hh := Nat.mul_le_mul_left 4 bound
  have ha : 2^53 * 2^(53*level T r) ≤ 2^(53*level T g) := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hb := Nat.mul_le_mul_left (2*100*100*3*n) ha
  apply Nat.le_div_iff_mul_le (by decide : 0<4) |>.mpr
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0<2*100*100)
  exact le_trans (le_trans (le_trans (Nat.le_of_eq (by ac0)) hh)
    (le_trans (Nat.le_of_eq (by ac0)) hm)) (le_trans
      (Nat.le_of_eq (by ac0)) (le_trans hb (Nat.le_of_eq (by ac0))))

variable [σ : Venue]
abbrev keyTy := p w (p w (p w (p w w)))
def key (u : Job) : keyTy.Cell := (u.g,u.m,u.k,u.row,u.col)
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
  · have sm : u.g ≤ u.k := le_trans
      (Nat.le_mul_of_pos_left _ (by have := u.live; omega : 0 < 4*u.m))
      (le_trans (Nat.le_add_right ..) u.space)
    have fit : u.g+1 ≤ 2^u.k+2 := by have := Nat.lt_two_pow_self (n:=u.k); omega
    show max ((2^u.k+2)^d) (u.g+1) ≤ max ((2^u.k+2)^(d+1)) 0
    exact le_trans (Nat.max_le_of_le_of_le (pow_le_pow_right (by omega) (by omega))
      (le_trans fit (by simpa only [Nat.pow_one] using
        (pow_le_pow_right (n:=2^u.k+2) (by omega) (by omega : 1 ≤ d+1))))) (le_max_left ..)


omit σ in
theorem pricePos (T : Nat) (u : Job) : 0 < price T u := by
  have live : 0 < u.g := by
    obtain ⟨h,eq⟩ := u.dyadic
    rw [eq]
    exact two_pow_pos h
  have spin := Nat.mul_pos live (Nat.succ_pos u.m.log2)
  refine Nat.mul_pos (Nat.mul_pos (two_pow_pos _) ?_) (two_pow_pos _)
  generalize eq : u.g * (u.m.log2+1) = t
  cases t with
  | zero => exact False.elim (Nat.ne_of_gt spin eq)
  | succ t => exact Pro9.B10.Q64.Flat.root_pos t

theorem paid {mode : Bool} {cl : Paint} {A : Job → Op} {T : Nat}
    (body : Body mode cl A (price T)) :
    Can mode (fun i : Job × Line => 2^i.1.k) (p w (arg cl)) (TapeTy cl)
      (fun i => (i.1.g+1,key i.1,Tape.tab (2^i.1.k) i.2))
      (fun i => Tape.tab (2^i.1.k) (A i.1 i.2)) (fun i => price T i.1) :=
  close body (pricePos T)

#print axioms margin
#print axioms allowed
#print axioms close
#print axioms pricePos
#print axioms paid
end
end WidthBody
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing Venue Ty Bench
open Pro8 Pro8.JointSelector Pro8.MixedLifts Pro8.PathPaid Pro8.Shear
open Pro9.B10.Sparse Pro9.B10.Sparse.Rails
namespace ChirpKernel
noncomputable section
universe u
variable [σ : Venue]
set_option maxHeartbeats 1200000

open Pro8.JordanTape


abbrev K (g : Nat) : Op := Bare.K g 0

def tone (g t : Nat) := wave g 1 (t % 2^(2*g))
def turn (g t : Nat) := swap g 1 (t % 2^(2*g)) + 2^(2*g) * (t/2^(2*g))
def pre (g : Nat) : Op := ChargedChart.diag (tone g)
def post (g : Nat) : Op :=
  ChargedChart.diag (fun t => tone g t * (2:σ.K)^g) * Bare.pull (turn g)

theorem gain [Char0] (g : Nat) (x : Line) (t : Nat) :
    (2:σ.K)^g * K g x t = gust g 1 0 x t := by
  rw [K, Label.foldedK, ← mul_assoc, mul_inv_cancel (square_nz g), one_mul,
      gust, Op.sum_apply, Nat.mul_one]
  exact S_congr (fun v _ => rfl)

theorem restore [Char0] (g : Nat) : post g * (K g * pre g) = Slab.H (2*g) 0 := by
  refine Op.point fun x t => ?_
  change tone g t * (2:σ.K)^g * K g (pre g x) (turn g t) = _
  rw [mul_assoc, gain]
  simpa only [Nat.mul_one] using! gust_apply g 1 x t

theorem tone_eq (g t : Nat) :
    tone g t = chi g (field g 0 (t % 2^(2*g))) (field g g (t % 2^(2*g))) := by
  simp only [tone, wave, times, unit, one_mul, Nat.mul_zero, frequency, Nat.zero_add]

omit σ in
theorem turn_eq (g t : Nat) :
    turn g t = (field g g (t % 2^(2*g)) + 2^g*field g 0 (t % 2^(2*g))) +
                 2^(2*g) * (t/2^(2*g)) := by
  simp only [turn, swap, Hinge.pack, Bill.Prefix.step, Bill.Prefix.start, cross,
    Nat.mul_zero, Nat.pow_zero, Nat.one_mul, Nat.zero_add]

omit σ in
theorem turn_lt {g k t : Nat} (fit : 2*g ≤ k) (ht : t < 2^k) : turn g t < 2^k := by
  have s : swap g 1 (t%2^(2*g)) < 2^(2*g) := by
    simpa only [Nat.mul_one] using swap_lt g 1 (t%2^(2*g))
  have a : t/2^(2*g) < 2^(k-2*g) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel fit]
    exact ht
  rw [turn, Nat.add_comm, Nat.mul_comm]
  exact Nat.lt_of_lt_of_eq (DigitArith.lt_join a s) (by rw [← Nat.pow_add, Nat.sub_add_cancel fit])

variable {mode : Bool} {cl : Paint} {ι : Type u} {b : Bench mode ι} {g k t : ι → Nat}

theorem address (q : Ready b k (fun _ => 0))
    (hg : b.FreeWord g) (ht : b.FreeWord t) (fit : ∀ i, 2*g i ≤ k i) :
    b.Now sc (fun i => tone (g i) (t i)) ∧ b.FreeWord (fun i => turn (g i) (t i)) := by
  have le : ∀ i, g i ≤ k i := fun i => by have := fit i; omega
  have modulus := q.tools.power ((WordIn.wc 2).mul hg) fit
  have a := ht.residue modulus
  have low := q.read hg (.wc 0) le (fun _ => Nat.zero_le _) a
  have high := q.read hg hg le le a
  have s := q.chiNow low high hg (fun _ => field_lt ..) (fun _ => field_lt ..) le
  have r := (high.add ((q.tools.power hg le).mul low)).add (modulus.mul (ht.div modulus))
  exact ⟨s.congr (fun _ => (tone_eq ..).symm), r.congr (fun _ => (turn_eq ..).symm)⟩

theorem scans {x : ι → Line} (q : Ready b k (fun _ => 0))
    (hk : b.FreeWord k) (hg : b.FreeWord g)
    (data : b.Now (ary cl) (fun i => Tape.tab (2^k i) (x i)))
    (scale : b.Now sc (fun i => (2:σ.K)^g i)) (fit : ∀ i, 2*g i ≤ k i) :
    b.Moves (fun i => 2^k i) (ary cl) (fun i => Tape.tab (2^k i) (pre (g i) (x i))) ∧
    b.Moves (fun i => 2^k i) (ary cl) (fun i => Tape.tab (2^k i) (post (g i) (x i))) := by
  have n := q.tools.power hk (fun _ => Nat.le_refl _)
  let e := FreeReads.scan b (fun i => 2^k i)
  obtain ⟨sign, addr⟩ := address (q.link e) (hg.transfer e) (scanIndex n) (fun t => fit t.i)
  have pt := Can.pick (t:=c cl) (n:=fun t : During (fun i => 2^k i) => 2^k t.i)
    (fun t => x t.i) (data.transfer e) addr.toMoves (fun t => turn_lt (fit t.i) t.hj)
  exact ⟨arrayNow (t:=c cl) n (fun i => pre (g i) (x i)) (sign.mul (lane (x:=x) n data)),
    arrayNow (t:=c cl) n (fun i => post (g i) (x i)) ((sign.mul (scale.transfer e)).mul pt)⟩

open Pro9.B10.Q64.Flat (invoice root_pos)


theorem programs (mode : Bool) (cl : Paint) (x : ι → Line) (fit : ∀ i, 2*g i ≤ k i) :
    let N (i : ι) := 2^k i
    let input (i : ι) := ((k i, g i), Tape.tab (N i) (x i))
    Can mode N (p (p w w) (TapeTy cl)) (TapeTy cl) input
      (fun i => Tape.tab (N i) (pre (g i) (x i))) N ∧
    Can mode N (p (p w w) (TapeTy cl)) (TapeTy cl) input
      (fun i => Tape.tab (N i) (post (g i) (x i))) N := by
  intro N input
  let d : Bench mode ι := ⟨N, p (p w w) (TapeTy cl), input⟩
  have size : Small d.size N := Small.self _
  have lk : ∀ i, k i ≤ N i := fun i => Nat.le_of_lt Nat.lt_two_pow_self
  have lg : ∀ i, g i ≤ N i := fun i => by have := lk i; have := fit i; omega
  have hk : d.FreeWord k := ⟨Can.first.fst, size.mono lk⟩
  have hg : d.FreeWord g := ⟨Can.first.snd, size.mono lg⟩
  have data : d.Now (ary cl) (fun i => Tape.tab (N i) (x i)) := Can.second
  have setup := (SpinBlock.prepare hk size).fork (Bare.doubling hg)
  let z := d.extend (p SpinBlock.toolsTy sc) (fun i => (SpinBlock.tools (k i), (2:σ.K)^g i))
  have e : z.FreeReads d id := FreeReads.extend _ _
  have q : Ready z k (fun _ => 0) := ⟨⟨size, Can.second.fst⟩, fun _ => by simp, .wc 0⟩
  obtain ⟨a,b⟩ := scans q (hk.transfer e) (hg.transfer e) (x:=x) (data.transfer e)
    Can.second.snd fit
  have bound : Dom N (fun i => N i + g i + N i) := by
    refine ⟨3, fun i => ?_⟩
    have := lg i
    change N i + g i + N i + 1 ≤ 3 * (N i + 1)
    omega
  exact ⟨(setup.save a).weaken bound, (setup.save b).weaken bound⟩



theorem convert [Char0]
    (kernel : Can mode (fun i : ι × Line => 2^k i.1) (p (p w w) (TapeTy cl)) (TapeTy cl)
      (fun i => ((k i.1,g i.1),Tape.tab (2^k i.1) i.2))
      (fun i => Tape.tab (2^k i.1) (K (g i.1) i.2))
      (fun i => 2^k i.1 * invoice 53 (g i.1)))
    (fit : ∀ i, 2*g i ≤ k i) :
    Can mode (fun i : ι × Line => 2^k i.1) (p (p w w) (TapeTy cl)) (TapeTy cl)
      (fun i => ((k i.1,g i.1),Tape.tab (2^k i.1) i.2))
      (fun i => Tape.tab (2^k i.1) (Slab.H (2*g i.1) 0 i.2))
      (fun i => 2^k i.1 * invoice 53 (g i.1)) := by
  let I := ι × Line
  let x (i : I) := pre (g i.1) i.2
  let y (i : I) := K (g i.1) (x i)
  have f (i : I) : 2*g i.1 ≤ k i.1 := fit i.1
  have cover (i : I) : 2^k i.1 ≤ 2^k i.1 * invoice 53 (g i.1) :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (root_pos _) (Nat.two_pow_pos _))
  have start := (programs mode cl (fun i : I => i.2) f).1.mono cover
  have finish := (programs mode cl y f).2.mono cover
  have middle := (Can.first.pair start).then_do (kernel.reindex (fun i : I => (i.1, x i)))
  refine ((Can.first.pair middle).then_do finish).congr fun i => ?_
  rw [← restore]
  rfl

#print axioms ChirpKernel.convert

end
end ChirpKernel
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty Bench Venue
open Pro8.JointSelector (Line Op)
open Pro8.JordanTape Pro8.MixedLifts Pro8.Slab Pro8.CliffordCNOT Pro8.Shear
open Pro9.B10.Q64.Flat
open Nat (le_trans le_refl le_of_lt pow_le_pow_right two_pow_pos
    mul_le_mul_left mul_le_mul_right mod_lt)
namespace TopChunks
noncomputable section
universe u v
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

def swap (a n t : Nat) := cat n (row a n t) (col a n t)
theorem swap_lt {a n t k : Nat} (fit : a+n≤k) (h : t<2^k) :
    swap a n t < 2^k := by
  have f := dyadic fit
  have z := cat_lt (row_lt f h) (col_lt a n t)
  rw [f.vol] at z
  exact z

variable [σ : Venue]
def permute (a n : Nat) (x : Line) : Line := fun t => x (swap a n t)
theorem swapped (a n : Nat) (x : Line) :
    permute a n (H n 0 (permute n a x)) = H n a x := by
  funext t
  unfold permute
  rw [H_floor,H_window,swap,cat_div (col_lt ..)]
  apply S_congr
  intro i hi
  have e : i+2^n*row a n t = cat n (row a n t) i := by unfold Pro8.CliffordCNOT.cat; ac0
  rw [e,swap,←chi_trunc n (cat n _ _),cat_mod (col_lt ..)]
  simp only [row,col,cat_div hi,cat_mod hi,chi_trunc,
    cat_div (mod_lt _ (two_pow_pos _)),cat_mod (mod_lt _ (two_pow_pos _))]
  unfold Pro8.CliffordCNOT.cat
  ac0


variable {ι : Type u} {mode : Bool} {cl : Paint} {s : Ty} {x : ι → s.Cell}
    {k a n : ι → Nat} {v : ι → Line} {W : ι → Nat}

theorem swapScan (fit : ∀ i, a i + n i ≤ k i) :
    Can mode (fun i => 2^k i) (p (p w w) (TapeTy cl)) (TapeTy cl)
      (fun i => ((2^a i,2^n i),Tape.tab (2^k i) (v i)))
      (fun i => Tape.tab (2^k i) (permute (a i) (n i) (v i))) (fun i => 2^k i) := by
  let N i := 2^k i
  let src (i:ι) : (p (p w w) (TapeTy cl)).Cell :=
    ((2^a i,2^n i),Tape.tab (N i) (v i))
  let D := During N
  let BD (d:D) := N d.i
  let inp (d:D) : (p (p (p w w) (TapeTy cl)) w).Cell := (src d.i,d.j)
  have A : Small BD (fun d=>2^a d.i) := (Small.self BD).mono fun d=>
    pow_le_pow_right (by decide) (le_trans (Nat.le_add_right ..) (fit d.i))
  have F : Small BD (fun d=>2^n d.i) := (Small.self BD).mono fun d=>
    pow_le_pow_right (by decide) (le_trans (Nat.le_add_left ..) (fit d.i))
  have J : Small BD (fun d=>d.j) := (Small.self BD).mono fun d=>le_of_lt d.hj
  have wi : Can mode BD _ w inp (fun d=>d.j) (fun _=>0) := Can.second
  have wa : Can mode BD _ w inp (fun d=>2^a d.i) (fun _=>0) := Can.first.fst.fst
  have wn : Can mode BD _ w inp (fun d=>2^n d.i) (fun _=>0) := Can.first.fst.snd
  have wd := wi.wdiv wa J.div
  have wr := ((wd.wdiv wn J.div.div).wmul wa (J.div.div.mul A)).wadd
    (wi.wmod wa J.mod) ((J.div.div.mul A).add J.mod)
  have addr : Can mode BD _ w inp (fun d=>swap (a d.i) (n d.i) d.j) (fun _=>0) :=
    (wr.wmul wn (((J.div.div.mul A).add J.mod).mul F)).wadd
      (wd.wmod wn J.div.mod) ((Small.self BD).mono fun d=>
        le_of_lt (swap_lt (fit d.i) d.hj))
  have size : Can mode N _ w src N (fun _=>0) := Can.second.len (Small.self N)
  have got : Can mode BD _ (c cl) inp
      (fun d=>permute (a d.i) (n d.i) (v d.i) d.j) (fun _=>0) :=
    Can.pick (t:=c cl) (fun d : D=>v d.i) (n:=fun d=>N d.i) Can.first.snd addr
      fun d=>swap_lt (fit d.i) d.hj
  exact (Can.tab (t:=c cl) (v:=fun i=>permute (a i) (n i) (v i)) (uB:=fun _ _=>0)
    size got (Small.self N)).mono fun i=>by simp [N]

theorem swapPaid (fit : ∀ i, a i + n i ≤ k i)
    (wide : ∀ i, 2^k i ≤ W i)
    (wa : Can mode (fun i=>2^k i) s w x a W)
    (wn : Can mode (fun i=>2^k i) s w x n W)
    (xt : Can mode (fun i=>2^k i) s (TapeTy cl) x (fun i=>Tape.tab (2^k i) (v i)) W) :
    Can mode (fun i=>2^k i) s (TapeTy cl) x
      (fun i=>Tape.tab (2^k i) (permute (a i) (n i) (v i))) W := by
  have power {f : ι → Nat} (hf:∀i,f i≤k i)
      (rwf : Can mode (fun i=>2^k i) s w x f W) :
      Can mode (fun i=>2^k i) s w x (fun i=>2^f i) W := by
    have ok i := le_trans (hf i) (le_of_lt (Nat.lt_two_pow_self (n:=k i)))
    exact rwf.wTwo ((Small.self _).mono ok)
      ((Small.self _).mono fun i=>pow_le_pow_right (by decide) (hf i))
      (Dom.of_le fun i=>le_trans (ok i) (wide i))
  have fa := power (fun i=>le_trans (Nat.le_add_right ..) (fit i)) wa
  have fn := power (fun i=>le_trans (Nat.le_add_left ..) (fit i)) wn
  exact ((fa.pair fn).pair xt).then_do ((swapScan fit).mono wide)

#print axioms swapped
#print axioms swapPaid
end
end TopChunks
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty Bench Venue SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape Pro8.Slab Pro8.Shear
namespace TopChunks
noncomputable section
universe u
set_option maxHeartbeats 900000
variable [σ : Venue]

theorem hZero (x : Line) : H 0 0 x = x := by
  funext t
  rw [H_floor,Nat.pow_zero,next,start,plus_zero,chi_zero,one_mul,Nat.div_one,
    Nat.one_mul,Nat.zero_add]

theorem hOne (x : Line) (t : Nat) :
    H 1 0 x t = if t%2=0 then x (2*(t/2))+x (2*(t/2)+1)
      else x (2*(t/2))-x (2*(t/2)+1) := by
  have pos : chi 1 0 1 = (1:σ.K) := by rw [chi_swap,chi_zero]
  have neg : chi 1 1 1 = (-1:σ.K) := by rw [chi,times,unit,one_mul];rfl
  rw [H_floor,Nat.pow_one,next,next,start,plus_zero,chi_zero,one_mul,
    Nat.zero_add,Nat.add_comm 1,←chi_trunc 1 t 1,Nat.pow_one]
  split
  · rename_i h
    rw [h,pos,one_mul]
  · rename_i h
    rw [show t%2=1 by omega,neg,neg_mul,one_mul,sub_eq_add_neg]

omit σ in
private theorem mate {k t : Nat} (fit : 1 ≤ k) (lt : t < 2^k) :
    2*(t/2)+1 < 2^k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ] at lt ⊢
    omega

theorem oneBit {ι : Type u} {k : ι → Nat} {cl : Paint} {mode : Bool}
    (fit : ∀ i, 1 ≤ k i) (x : ι → Line) :
    Can mode (fun i=>2^k i) (TapeTy cl) (TapeTy cl)
      (fun i=>Tape.tab (2^k i) (x i))
      (fun i=>Tape.tab (2^k i) (H 1 0 (x i)))
      (fun i=>2^k i) := by
  let N (i:ι):=2^k i
  let b : Bench mode ι := ⟨N,TapeTy cl,fun i=>Tape.tab (N i) (x i)⟩
  have input:b.Now (TapeTy cl) (fun i=>Tape.tab (N i) (x i)):=Can.id
  have n:b.FreeWord N:=⟨(input.len (Small.self N)).toPoly _,Small.self N⟩
  refine arrayNow (t:=c cl) n (fun i=>H 1 0 (x i)) ?_
  have j:=scanIndex n
  have lo:=(WordIn.wc 2).mul (j.div (.wc 2))
  have hi:=lo.add (.wc 1)
  have t:=input.transfer (FreeReads.scan b N)
  have lt (d:During N):2*(d.j/2)+1<N d.i:=mate (fit d.i) d.hj
  have a:=Can.pick (t:=c cl) (n:=fun d:During N=>N d.i)
    (fun d=>x d.i) t lo.toMoves (fun d=>Nat.lt_trans (Nat.lt_succ_self _) (lt d))
  have u:=Can.pick (t:=c cl) (n:=fun d:During N=>N d.i)
    (fun d=>x d.i) t hi.toMoves lt
  exact (Can.branch (j.residue (.wc 2)).toMoves (a.add u) (a.sub u)).congr
    fun d=>(hOne (x d.i) d.j).symm

#print axioms hZero
#print axioms hOne
#print axioms oneBit
end
end TopChunks
end


section
open Pro9.B10.Q64
open Pro9.B10.Q64.Flat (root root_pos)
namespace ChunkPrice
set_option maxHeartbeats 800000

def g (j : Nat) := 2^((j/8).log2)
def takeBits (j : Nat) := if j < 8 then min 1 j else 2*g j
def step (j : Nat) := if j = 0 then 0 else root (takeBits j)

theorem dyadic (j : Nat) : ∃ t : Nat, g j = 2^t := ⟨_,rfl⟩
theorem g_pos (j : Nat) : 0 < g j := Nat.two_pow_pos _
theorem g_le {j : Nat} (h : 8 ≤ j) : g j ≤ j/8 :=
  Nat.log2_self_le (by omega)

theorem space {j : Nat} (h : 8 ≤ j) : 4*g j + 2 ≤ j := by
  have := g_le h
  omega

theorem small {j : Nat} (h : j < 8) : takeBits j = min 1 j :=
  ite_eq_left h

theorem large {j : Nat} (h : 8 ≤ j) : takeBits j = 2*g j :=
  ite_eq_right (Nat.not_lt_of_ge h)

theorem take_le (j : Nat) : takeBits j ≤ j := by
  by_cases h : j < 8
  · rw [small h]
    omega
  · rw [large (by omega)]
    have := space (j:=j) (by omega)
    omega

theorem take_pos {j : Nat} (h : 0 < j) : 0 < takeBits j := by
  have := g_pos j
  unfold takeBits
  split <;> omega

theorem descend {j : Nat} (h : 0 < j) : j-takeBits j < j := by
  have := take_pos h
  omega

theorem eighth (j : Nat) : j ≤ 8*takeBits j := by
  by_cases h : j < 8
  · rw [small h]
    omega
  · rw [large (by omega)]
    have l : j/8 < 2^((j/8).log2+1) := Nat.lt_log2_self
    rw [Nat.pow_succ] at l
    unfold g
    omega

theorem step_zero : step 0 = 0 := rfl
theorem step_pos {j : Nat} (h : 0 < j) : 0 < step j := by
  rw [step,ite_eq_right (Nat.ne_of_gt h)]
  exact root_pos _



def fee (j : Nat) : Nat :=
  if _h : 0 < j then step j + fee (j-takeBits j) else 0
termination_by j
decreasing_by exact descend _h

theorem fee_zero : fee 0 = 0 := by
  rw [fee,dite_eq_right (Nat.lt_irrefl _)]

theorem fee_eq (j : Nat) : fee j = step j + fee (j-takeBits j) := by
  by_cases h : 0 < j
  · rw [fee,dite_eq_left h]
  · rw [show j=0 by omega,step_zero,Nat.zero_add,Nat.zero_sub]



def potential (j : Nat) := (256*j).sqrt

private theorem cross {x y t : Nat} (a : x*x ≤ 256*(7*t)) (b : y*y ≤ 2*t) :
    x*y ≤ 64*t := by
  by_cases h : x ≤ 32*y
  · have e := Nat.mul_le_mul_right y h
    rw [Nat.mul_assoc] at e
    omega
  · have e := Nat.mul_le_mul_left x (Nat.le_of_lt (Nat.lt_of_not_ge h))
    rw [Nat.mul_left_comm] at e
    omega

private theorem sqrt_lower {x n : Nat} (h : x*x ≤ n) : x ≤ n.sqrt := by
  apply Nat.le_of_not_lt
  intro t
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul t t) h) (Nat.lt_succ_sqrt n)

theorem payment (j : Nat) : step j + potential (j-takeBits j) ≤ potential j := by
  have len := take_le j
  have rem : j-takeBits j ≤ 7*takeBits j := by have := eighth j; omega
  have a : potential (j-takeBits j)*potential (j-takeBits j) ≤ 256*(j-takeBits j) :=
    Nat.sqrt_le _
  have b : step j*step j ≤ 2*takeBits j := by
    by_cases h : j = 0
    · rw [h,step_zero];omega
    · have := take_pos (Nat.pos_of_ne_zero h)
      rw [step,ite_eq_right h,root]
      have e := Nat.sqrt_le (takeBits j+1)
      omega
  have e := cross (Nat.le_trans a (Nat.mul_le_mul_left 256 rem)) b
  apply sqrt_lower
  rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm (step j) (potential _)]
  omega

theorem fee_potential (j : Nat) : fee j ≤ potential j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases h : 0 < j
    · rw [fee_eq]
      exact Nat.le_trans (Nat.add_le_add_left (ih _ (descend h)) _) (payment j)
    · rw [show j = 0 by omega,fee_zero]
      exact Nat.zero_le _

theorem fee_bound (j : Nat) : fee j ≤ 32 * root j := by
  have h := root_pos j
  have l : j+1 < (root j+1)^2 := sq_h _
  have t := Nat.pow_le_pow_left (by omega : root j+1 ≤ 2*root j) 2
  rw [Nat.mul_pow] at t
  have k : 256*j < (32*root j)^2 := by
    rw [Nat.mul_pow]
    omega
  exact Nat.le_trans (fee_potential j) (Nat.le_of_lt (sqrt_hi k))

theorem fee_le (j : Nat) : fee j ≤ 128 * root j := by
  have := fee_bound j
  omega

open OAI.PowerSaving.RAM



theorem feePrefix {k : Nat} (r : Nat → Nat) (init : r 0 = k)
    (n : Nat) (move : ∀ i, i < n → r (i+1) = r i - takeBits (r i)) :
    r n ≤ k - n ∧
    Bill.total (fun i => step (r i)) n + fee (r n) = fee k := by
  induction n with
  | zero =>
    rw [Bill.Prefix.start,init,Nat.zero_add,Nat.sub_zero]
    exact ⟨Nat.le_refl _,rfl⟩
  | succ n ih =>
    have p := ih (fun i h => move _ (Nat.lt_succ_of_lt h))
    rw [move n (Nat.lt_succ_self _),Bill.Prefix.step,Nat.add_assoc,←fee_eq]
    refine ⟨?_,p.2⟩
    by_cases h : 0 < r n
    · have := take_pos h
      omega
    · omega

theorem cumulative {k : Nat} (r : Nat → Nat) (init : r 0 = k)
    (move : ∀ i, i < k → r (i+1) = r i - takeBits (r i)) :
    r k = 0 ∧ Bill.total (fun i => step (r i)) k = fee k ∧
    Bill.total (fun i => step (r i)) k ≤ 32 * root k := by
  have p := feePrefix r init k move
  have done : r k = 0 := by omega
  rw [done,fee_zero,Nat.add_zero] at p
  exact ⟨done,p.2,Nat.le_trans (Nat.le_of_eq p.2) (fee_bound k)⟩

#print axioms dyadic
#print axioms space
#print axioms take_le
#print axioms take_pos
#print axioms fee_zero
#print axioms fee_eq
#print axioms payment
#print axioms fee_le
#print axioms cumulative
end ChunkPrice
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty Bench Modulus
open Pro8.JointSelector (Line Op)
open Pro8.JordanTape
open Pro9.B10.Q64 Pro9.B10.Q64.Flat
namespace WidthBody
noncomputable section
universe u
set_option maxHeartbeats 1500000


def replace (g c t : Nat) :=
  (t/2^(2*g)/4*4+c)*2^(2*g) + t%2^(2*g)

def digit (g t : Nat) := t/2^(2*g)%4

theorem digit_lt (g t : Nat) : digit g t < 4 := Nat.mod_lt _ (by decide)

theorem read_replace (g t : Nat) {c : Nat} (hc : c < 4) :
    digit g (replace g c t) = c := by
  rw [digit,replace,DigitArith.div_join (Nat.mod_lt t (Nat.two_pow_pos _)),
    DigitArith.mod_join hc]

theorem undo_replace (g t : Nat) {c : Nat} (hc : c < 4) :
    replace g (digit g t) (replace g c t) = t := by
  have lo := Nat.mod_lt t (Nat.two_pow_pos (2*g))
  rw [replace,replace,digit,DigitArith.div_join lo,DigitArith.mod_join lo,
    DigitArith.div_join hc,Nat.div_add_mod',Nat.div_add_mod']

theorem replace_fit {k g t c : Nat} (size : 2*g+2 ≤ k) (ht : t < 2^k) (hc : c < 4) :
    replace g c t < 2^k := by
  have e : 2^k = 2^(k-(2*g+2))*4*2^(2*g) := by
    rw [show (4:Nat)=2^2 by decide,←Nat.pow_add,←Nat.pow_add,
      show k-(2*g+2)+2+2*g = k by omega]
  rw [e] at ht ⊢
  have p := Nat.two_pow_pos (2*g)
  have atBlock := (Nat.div_lt_iff_lt_mul p).mpr ht
  have high := (Nat.div_lt_iff_lt_mul (by decide : 0<4)).mpr atBlock
  rw [replace,←Nat.div_lt_iff_lt_mul p,DigitArith.div_join (Nat.mod_lt t p)]
  omega

variable [σ : Venue]


def Single (A : Job → Op) (K : Nat → Op) : Prop :=
  ∀ (u : Job), u.m=1 → ∀ (x : Line) (t : Nat), t < 2^u.k →
    A u x t = if t/2^(2*u.g)%4 = u.row then K u.g x (replace u.g u.col t) else 0

open Pro8.Shear in


theorem single_of_slot {A : Job → Op} {K : Nat → Op}
    (law : ∀ (u : Job), u.m=1 → ∀ (x : Line) (t : Nat), t < 2^u.k →
      A u x t = if field 2 (2*u.g) t = u.row then
        K u.g x (update (2*u.g) (u.row ^^^ u.col) t) else 0) :
    Single A K := by
  intro u hu x t ht
  rw [law u hu x t ht]
  change _ = if field 2 (2*u.g) t = u.row then _ else _
  split
  · rename_i e
    rw [change_formula (Nat.xor_lt_two_pow (n:=2) u.rx u.cx),e,
      ←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,replace]
    change K u.g x (t%2^(2*u.g)+2^(2*u.g)*(u.col+4*(t/2^(2*u.g)/4))) = _
    congr 1
    ac0
  · rfl

variable {ι : Type u} {k g : ι → Nat}

omit σ in
def request (dyad : ∀i, ∃ h, g i = 2^h) (space : ∀i, 4*g i+2 ≤ k i) (i : ι) (j : Nat) :
    Job where
  g := g i
  m := 1
  k := k i
  row := (j+1)%4
  col := j%4
  dyadic := dyad i
  live := by decide
  slots := by
    obtain ⟨h,e⟩ := dyad i
    rw [e,Nat.one_pow]
    exact Nat.two_pow_pos h
  space := by simpa using space i
  rx := Nat.mod_lt _ (by decide)
  cx := Nat.mod_lt _ (by decide)
  diff := by omega

variable {mode : Bool} {cl : Paint} {A : Job → Op} {K : Nat → Op} {T : Nat}
variable (dyad : ∀i, ∃ h, g i = 2^h) (space : ∀i, 4*g i+2 ≤ k i)

omit σ in
theorem price_request (T : Nat) (i : ι) (j : Nat) :
    price T (request dyad space i j) ≤ 2^k i * invoice 53 (g i) := by
  simp only [price,request,show Nat.log2 1 = 0 by decide,Nat.zero_add,Nat.mul_one,
    Nat.mul_assoc,invoice,root]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (sqrt_mono (Nat.le_succ _))
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Scalar66.below _ _))))

theorem column (spec : Single A K) (i : ι) (x : Line) {t : Nat} (ht : t < 2^k i) :
    A (request dyad space i (digit (g i) t)) x
        (replace (g i) ((digit (g i) t+1)%4) t) = K (g i) x t := by
  let j := digit (g i) t
  have h : (j+1)%4 < 4 := Nat.mod_lt _ (by decide)
  rw [spec _ rfl x _ (replace_fit (by have := space i; change 2*g i+2 ≤ k i; omega) ht h)]
  change (if digit (g i) (replace (g i) ((j+1)%4) t) = (j+1)%4 then
    K (g i) x (replace (g i) (j%4) (replace (g i) ((j+1)%4) t)) else 0) = _
  rw [read_replace _ _ h,ite_eq_left rfl,Nat.mod_eq_of_lt (digit_lt (g i) t),
    undo_replace _ _ h]


private theorem selectFour {b : Bench mode ι} {c : ι → Nat} (idx : b.FreeWord c)
    (fit : ∀ i, c i < 4) (f : ι → Nat → (TapeTy cl).Cell)
    (h0 : b.Now (TapeTy cl) (fun i => f i 0))
    (h1 : b.Now (TapeTy cl) (fun i => f i 1))
    (h2 : b.Now (TapeTy cl) (fun i => f i 2))
    (h3 : b.Now (TapeTy cl) (fun i => f i 3)) :
    b.Now (TapeTy cl) (fun i => f i (c i)) := by
  have run := Can.branch idx.toMoves h0
    (Can.branch (idx.sub (.wc 1)).toMoves h1
      (Can.branch (idx.sub (.wc 2)).toMoves h2 h3))
  refine run.congr fun i => ?_
  have h := fit i
  split
  · congr 1
    omega
  split
  · congr 1
    omega
  split <;> congr 1 <;> omega

private abbrev quad (cl : Paint) :=
  p w (p (TapeTy cl) (p (TapeTy cl) (p (TapeTy cl) (TapeTy cl))))

private def packet (g n : Nat) (y : Nat → Line) : (quad cl).Cell :=
  (2^(2*g),Tape.tab n (y 0),Tape.tab n (y 1),Tape.tab n (y 2),Tape.tab n (y 3))



private theorem stitch {g k : ι → Nat} (room : ∀i, 2*g i+2 ≤ k i)
    (y : ι → Nat → Line) (z : ι → Line)
    (atCol : ∀i t, t<2^k i → y i (digit (g i) t)
        (replace (g i) ((digit (g i) t+1)%4) t) = z i t) :
    Can mode (fun i => 2^k i) (quad cl) (TapeTy cl)
      (fun i => packet (cl:=cl) (g i) (2^k i) (y i))
      (fun i => Tape.tab (2^k i) (z i)) (fun i => 2^k i) := by
  let n i := 2^k i
  let b : Bench mode ι := ⟨n,quad cl,fun i => packet (cl:=cl) (g i) (n i) (y i)⟩
  have bank0 : b.Now (TapeTy cl) (fun i => Tape.tab (n i) (y i 0)) := Can.second.fst
  have size : b.FreeWord n :=
    ⟨(Can.len bank0 (Small.self n)).toPoly _,Small.self n⟩
  have width : b.FreeWord (fun i => 2^(2*g i)) :=
    ⟨Can.first,(Small.self n).mono fun i => Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (Nat.le_add_right _ _) (room i))⟩
  let e := FreeReads.scan b n
  have wid := width.transfer e
  have t := scanIndex size
  have c := (t.div wid).residue (.wc 4)
  have row := (c.add (.wc 1)).residue (.wc 4)
  have loc := (((((t.div wid).div (.wc 4)).mul (.wc 4)).add row).mul wid).add
    (t.residue wid)
  have picked := selectFour (cl:=cl) c (fun _ => Nat.mod_lt _ (by decide))
    (fun d j => Tape.tab (n d.i) (y d.i j))
    Can.first.snd.fst Can.first.snd.snd.fst Can.first.snd.snd.snd.fst
    Can.first.snd.snd.snd.snd
  have cell := Can.pick (t:=Ty.c cl) (n:=fun d : During n => n d.i)
    (fun d => y d.i (digit (g d.i) d.j)) picked loc.toMoves
    (fun d => replace_fit (room d.i) d.hj (Nat.mod_lt _ (by decide : 0<4)))
  exact arrayNow (t:=Ty.c cl) size z (cell.congr fun d => atCol _ _ d.hj)




theorem unmark (body : Body mode cl A (price T)) (spec : Single A K)
    (dyad : ∀i : ι, ∃ h, g i = 2^h) (space : ∀i, 4*g i+2 ≤ k i) :
    Can mode (fun i : ι × Line => 2^k i.1) (p (p w w) (TapeTy cl)) (TapeTy cl)
      (fun i => ((k i.1,g i.1),Tape.tab (2^k i.1) i.2))
      (fun i => Tape.tab (2^k i.1) (K (g i.1) i.2))
      (fun i => 2^k i.1 * invoice 53 (g i.1)) := by
  let I := ι × Line
  let B (i : I) := 2^k i.1
  let W (i : I) := B i * invoice 53 (g i.1)
  let input (i : I) := ((k i.1,g i.1),Tape.tab (B i) i.2)
  let src := p (p w w) (TapeTy cl)
  let job (i : I) (j : Nat) := request dyad space i.1 j
  let y (i : I) (j : Nat) := A (job i j) i.2
  have cover (i : I) : B i ≤ W i := Nat.le_mul_of_pos_right _ (positive _ _)
  have fuel : Small B (fun i => g i.1+1) := (Small.self B).mono fun i => by
    have h := space i.1
    have e : k i.1 < B i := Nat.lt_two_pow_self
    omega
  have jobRun (j : Nat) :
      Can mode B src (TapeTy cl) input (fun i => Tape.tab (B i) (y i j)) W := by
    have header : Can mode B src (p w (arg cl)) input
        (fun i => (g i.1+1,key (job i j),Tape.tab (B i) i.2)) W :=
      (Can.first.snd.wadd (Can.wc 1) fuel).pair
        ((Can.first.snd.pair ((Can.wc 1).pair (Can.first.fst.pair
          ((Can.wc ((j+1)%4)).pair (Can.wc (j%4)))))).pair Can.second)
    exact header.then_do (((paid body).reindex (fun i : I => (job i j,i.2))).mono
      (fun i => price_request dyad space T i.1 j))
  have lg (i : I) : 2*g i.1 ≤ k i.1 := by have := space i.1;omega
  have h : ∀ i : I, 2*g i.1 ≤ B i :=
    fun i => Nat.le_trans (lg i) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hg := (Small.self B).mono h
  have powers : Can mode B src w input (fun i => 2^(2*g i.1)) W :=
    Can.wTwo ((Can.wc 2).wmul Can.first.snd hg) hg
      ((Small.self B).mono (fun i => Nat.pow_le_pow_right (by decide) (lg i)))
      (Dom.of_le (fun i => Nat.le_trans (h i) (cover i)))
  have prepare : Can mode B src (quad cl) input
      (fun i => packet (cl:=cl) (g i.1) (B i) (y i)) W :=
    powers.pair ((jobRun 0).pair ((jobRun 1).pair ((jobRun 2).pair (jobRun 3))))
  exact prepare.then_do ((stitch (k:=fun i : I => k i.1) (g:=fun i => g i.1)
    (fun i => by have := space i.1;omega) y (fun i => K (g i.1) i.2)
    (fun i _ ht => column dyad space spec i.1 i.2 ht)).mono cover)

end
end WidthBody
#print axioms WidthBody.single_of_slot
#print axioms WidthBody.unmark
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty Bench Venue
open Pro8.JointSelector (Line Op)
open Pro8.JordanTape Pro8.MixedLifts Pro8.Slab Pro8.CliffordCNOT Pro8.Shear
open Pro9.B10.Q64.Flat
open Nat (le_trans le_refl le_of_lt pow_le_pow_right two_pow_pos
    mul_le_mul_left mul_le_mul_right mod_lt)
namespace TopChunks
noncomputable section
universe u v
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open ChunkPrice WidthBody
open Pro9.B10.Q64.Iterated (star)
variable {ι : Type u} {mode : Bool} {cl : Paint} {s : Ty}
    {k j : ι → Nat} {T : Nat}
def charge (k j : Nat) := 2^k * (step j * 2^(53*star k))

theorem cover {k j : Nat} (hj : 0<j) : 2^k ≤ charge k j :=
  Nat.le_mul_of_pos_right _ (Nat.mul_pos (step_pos hj) (two_pow_pos _))

theorem smaller {k j : Nat} (lo : 8≤j) (le : j≤k) :
    2^k * invoice 53 (g j) ≤ charge k j := by
  have e := space lo
  unfold charge step invoice
  rw [ite_eq_right (by omega : ¬j=0),large lo]
  exact mul_le_mul_left _ (Nat.mul_le_mul
    (Pro9.B10.Q64.sqrt_mono (Nat.succ_le_succ (by omega)))
    (pow_le_pow_right (by decide) (mul_le_mul_left _ (star_mono (by omega)))))

variable [σ : Venue] {input : ι → s.Cell} {data : ι → Line}
    {A : Job → Op} {W : ι → Nat}

theorem findBlock (fit:∀i, j i ≤ k i) (wide : ∀i, 2^k i ≤ W i)
    (readJ : Can mode (fun i=>2^k i) s w input j W) :
    Can mode (fun i=>2^k i) s w input (fun i=>g (j i)) W := by
  let B i := 2^k i
  have sm : Small B j := (Small.self B).mono fun i=>
    le_trans (fit i) (le_of_lt Nat.lt_two_pow_self)
  have d : Small B (fun i=>j i/8) := sm.div
  have read := readJ.wdiv (Can.wc 8) d
  have hd i : j i/8 ≤ k i := le_trans (Nat.div_le_self ..) (fit i)
  have time : Dom W (fun i=>j i/8) := Dom.of_le fun i=>
    le_trans (hd i) (le_trans (le_of_lt Nat.lt_two_pow_self) (wide i))
  exact (read.log2C d time).wTwo (d.mono fun _=>Nat.log2_le_self _)
    ((Small.self B).mono fun i=>pow_le_pow_right (by decide)
      (le_trans (Nat.log2_le_self _) (hd i)))
    (Dom.of_le fun i=>le_trans (Nat.log2_le_self _) (le_trans (hd i)
      (le_trans (le_of_lt Nat.lt_two_pow_self) (wide i))))


theorem widthWord (fit:∀i,j i≤k i) (live:∀i,0<j i) (wide:∀i,2^k i≤ W i)
    (readJ:Can mode (fun i=>2^k i) s w input j W) :
    Can mode (fun i=>2^k i) s w input (fun i=>takeBits (j i)) W := by
  refine Can.testz (readJ.wlt (Can.wc 8)) ?_ ?_
  · let D := {i : ι // (if j i < 8 then 1 else 0) = 0}
    have high (i:D) : 8≤j i.val := by have := i.property; split at this <;> omega
    have h := (findBlock fit wide readJ).reindex (fun i:D=>i.val)
    have sm : Small (fun i:D=>2^k i.val) (fun i=>2*g (j i.val)) := by
      refine (Small.self _).mono fun i=>?_
      rw [←large (high i)]
      exact le_trans (take_le _) (le_trans (fit _) (le_of_lt Nat.lt_two_pow_self))
    exact ((Can.wc 2).wmul h sm).congr fun i=>(large (high i)).symm
  · refine (Can.wc 1).congr fun i=>?_
    have low : j i.val < 8 := by have := i.property; split at this <;> omega
    rw [small low,Nat.min_eq_left (live i.val)]

variable [Char0]
theorem lowMove (body : Body mode cl A (price T)) (spec : Single A ChirpKernel.K)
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
    have ker := unmark (k:=fun i:D=>k i.val) (g:=fun i:D=>g (j i.val))
      body spec (fun _=>ChunkPrice.dyadic _) room
    have run := ChirpKernel.convert (k:=fun i:D=>k i.val) (g:=fun i:D=>g (j i.val)) ker (fun i=>by have := room i; omega)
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


theorem active (body : Body mode cl A (price T)) (spec : Single A ChirpKernel.K)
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
    body spec fit live readK readJ beg
  have fin := swapPaid (v:=fun i=>H (n i) 0 (permute (n i) (a i) (data i))) f wide wa wn mid
  exact wa.pair (fin.congr fun i=>by rw [swapped])

theorem advance (body : Body mode cl A (price T)) (spec : Single A ChirpKernel.K)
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
      body spec (fun i=>fit i.val) (fun i=>Nat.pos_of_ne_zero i.property)
      (readK.reindex Subtype.val) (readJ.reindex Subtype.val) (tape.reindex Subtype.val)

#print axioms advance
end
end TopChunks
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty Bench Venue
open Pro8.JointSelector (Line Op)
open Pro8.JordanTape Pro8.MixedLifts Pro8.Slab Pro8.CliffordCNOT Pro8.Shear
open Pro9.B10.Q64.Flat
open Nat (le_trans le_refl le_of_lt pow_le_pow_right two_pow_pos
    mul_le_mul_left mul_le_mul_right mod_lt)
namespace TopChunks
noncomputable section
universe u v
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open WidthBody ChunkPrice Pro9.B10.Q64.Iterated
open Pro9.B10.LineWalsh

def left (k : Nat) : Nat → Nat
  | 0 => k
  | i+1 => left k i - takeBits (left k i)

theorem within (k i : Nat) : left k i ≤ k := by
  induction i with
  | zero => exact le_refl _
  | succ i ih => exact le_trans (Nat.sub_le ..) ih

theorem allSteps (k : Nat) : left k k = 0 ∧
    Bill.total (fun i => step (left k i)) k ≤ 32*root k := by
  have h := cumulative (k:=k) (left k) rfl (fun _ _=>rfl)
  exact ⟨h.1,h.2.2⟩

theorem factorCost (k n : Nat) :
    Bill.total (fun i=>charge k (left k i)) n =
    2^k*(Bill.total (fun i=>step (left k i)) n*2^(53*star k)) := by
  induction n with
  | zero => simp only [Bill.Prefix.start,Nat.zero_mul,Nat.mul_zero]
  | succ n ih =>
    rw [Bill.Prefix.step,Bill.Prefix.step (fun i=>step (left k i)),ih,
       Nat.add_mul,Nat.mul_add]
    rfl

theorem fullCost (k : Nat) :
    k + Bill.total (fun i=>charge k (left k i)) k ≤ 33*(2^k*invoice 53 k) := by
  rw [factorCost]
  have h : 2^k*(Bill.total (fun i=>step (left k i)) k*2^(53*star k)) ≤
      32 * (2^k*invoice 53 k) := by
    refine le_trans (mul_le_mul_left _ (mul_le_mul_right _ (allSteps k).2)) ?_
    unfold invoice
    apply Nat.le_of_eq
    ac0
  have g := le_trans (le_of_lt (Nat.lt_two_pow_self (n:=k)))
    (Nat.le_mul_of_pos_right _ (positive 53 k))
  omega

variable [σ : Venue]
def after (k : Nat) (x : Line) : Nat → Line
  | 0 => x
  | i+1 => H (takeBits (left k i)) (left k (i+1)) (after k x i)

theorem remaining (k : Nat) (x : Line) (i : Nat) :
    H (left k i) 0 (after k x i) = H k 0 x := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [after,← Op.mul_apply,left,H_below,
        Nat.sub_add_cancel (take_le _)]
    exact ih

theorem finished (k : Nat) (x : Line) : after k x k = H k 0 x := by
  have h := remaining k x k
  rwa [(allSteps k).1,hZero] at h


variable [Char0] {A : Job → Op} {T : Nat}

theorem fromBody
    (body : ∀ (cl:Paint) (mode:Bool), Body mode cl A (price T))
    (spec : Single A ChirpKernel.K) :
    Runs (fun k=>2^k*invoice 53 k) := by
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
      (data:=fun d:D=>after (k d.i) d.i.2 d.j) (body cl mode) spec
      (fun _=>within ..) Can.first.fst Can.second.snd.fst Can.second.snd.snd
  have whole := (Can.loop (uB:=bill) (v:=state) n h next smallK).snd
  refine (whole.weaken ?_).congr ?_
  · exact ⟨34,fun i=>by
      change 0+0+k i+Bill.total (fun u=>charge (k i) (left (k i) u)) (k i)+1 ≤
        34 * (2^k i*invoice 53 (k i)+1)
      have := fullCost (k i)
      omega⟩
  · intro i
    change Tape.tab (2^k i) (after (k i) i.2 (k i)) = _
    rw [finished]
    exact Pro9.B10.Q64.walsh_image (k i) i.2

#print axioms finished
#print axioms fullCost
#print axioms fromBody
end
end TopChunks
end
