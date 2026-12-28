prelude
import Submission.CubeRouting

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
-- PaidStatus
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
-- PayloadCover
noncomputable section
variable [σ:Venue]
/- Packing acts below the payload. It commutes with each payload
   flip, so the generic catalog recovers the entire cube. -/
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

-- StatusReset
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

-- ResetPaid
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
-- Master
/- The two sides use actual RAM status fields. No tag starts clean. -/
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
/- The guard and the exit use the same transition rule.
   Crossing the matching entry gives a new entry or a finished copy. -/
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

/-- A private letter leaves the tag and status fields alone. -/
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

/- Distinct copies commute. Within one copy, mutually exclusive
   guards multiply to zero. Thus letters preserve Lie brackets. -/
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
-- StatusLetters
/- In parallel, convert every occupied helper word from phases to translations. -/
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
-- Payload
/- Connect the indexed status algebra to both RAM payload families. -/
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
-- StatusHelpers
/- Parallel weighted helper sums. A fixed polynomial in one
   commutator rotates the 35 observed sites in each mask at once. -/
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
/- One branch per ordered pair. The two row diagonals use the
   quotient and remainder of its label. The helper uses both. -/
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
