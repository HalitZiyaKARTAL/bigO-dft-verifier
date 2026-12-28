prelude
import Submission.TightDrop

open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts
universe u

set_option maxHeartbeats 3200000
section
/- Only a short address width is needed to build the center lookup.
   The full noncompact chart may be much too large for this family. -/
open Nat (mul_le_mul_right le_trans le_of_lt le_refl le_mul_of_pos_left le_mul_of_pos_right
  pow_le_pow_right)
open Pro8 Pro8.Label Pro8.ListCode64
namespace Pro8.Label.Panel
structure Thin (c:Panel)(k:Nat):Prop where
 time:0<c.t
 dim:c.r*c.t≤256*c.a
 startK:c.start≤k
 label:c.r*c.t+c.a≤k/2
 mp:0<c.m
 key:2^c.a≤k
namespace Thin
variable {c:Panel}{k:Nat}(s:Thin c k)
include s
theorem bdM:c.m≤k:=le_trans (Nat.sub_le ..) s.key
theorem dimK:c.r*c.t≤k:=by have:=s.label;omega
theorem bdR:c.r≤k:=(le_mul_of_pos_right _ s.time).via s.dimK
theorem bdL:c.L≤c.r:=by have:=s.time;unfold Panel.r;omega
theorem bit:c.a≤k:=by have:=s.label;omega
end Thin
end Pro8.Label.Panel

end

section
open Nat (le_mul_of_pos_left le_mul_of_pos_right le_of_lt le_refl mul_le_mul_right
  pow_le_pow_right)
open Bench Ty
namespace Pro8.Label.Panel
open Pro8 JointSelector Bare Shear Resolver Motion MixedLifts PathPaid
noncomputable section
variable [σ:Venue]
section
universe v
variable {mode:Bool}{ι:Type u}{b:Bench mode ι}{κ:Type v}{o:Bench mode κ}{φ:κ→ι}
 {C:ι→Panel}{K X Y D:ι→Nat}
/- The generic
   Gear code only needs a polynomial bound on the label volume. -/
structure ThinStock (b:Bench mode ι)(K:ι→Nat)(C:ι→Panel):Prop where
 kit:Shear.Ready b K fun i=>(C i).f
 shape:∀i,Thin (C i) (K i)
 k:b.FreeWord K
 a:b.FreeWord fun i=>(C i).a
 H:b.FreeWord fun i=>(C i).H
 L:b.FreeWord fun i=>(C i).L
 depth:b.FreeWord fun i=>(C i).b

namespace ThinStock
variable (q:ThinStock b K C)
include q
theorem lift (e:o.FreeReads b φ):ThinStock o (fun i=>K (φ i)) (fun i=>C (φ i)):=
 ⟨q.kit.link e,fun _=>q.shape _,q.k.transfer e,q.a.transfer e,q.H.transfer e,q.L.transfer e,q.depth.transfer e⟩
theorem m:b.FreeWord fun i=>(C i).m:=(q.kit.tools.power q.a fun i=>(q.shape i).bit).sub (.wc 1)
theorem r:b.FreeWord fun i=>(C i).r:=(WordIn.wc 1).add (q.L.add (q.H.add (.wc 3)))
theorem P:b.FreeWord fun i=>(C i).P:=q.kit.tools.power q.r fun i=>(q.shape i).bdR
theorem pairs:b.FreeWord fun i=>(C i).q:=q.P.mul q.P
theorem d:b.FreeWord fun i=>(C i).d:=(q.kit.tools.power q.L fun i=>(q.shape i).bdL.via (q.shape i).bdR).sub (.wc 1)
theorem t:b.FreeWord fun i=>(C i).t:=(WordIn.wc 3).mul q.d
theorem start:b.FreeWord fun i=>(C i).start:=((((WordIn.wc 2).mul q.kit.f).mul q.m).add ((((WordIn.wc 2).mul q.depth).mul (q.t.mul q.pairs)).add (q.depth.mul (q.t.mul q.pairs)))).add (q.depth.mul (q.t.mul (q.P.add (.wc 1))))
theorem top:b.FreeWord fun i=>(C i).top:=q.start.add (q.r.mul q.t)
theorem vol:Small K fun i=>(C i).volume:=by
 refine ((Small.self _).pow 256).mono fun i=>?_
 exact (pow_le_pow_right (by decide:0<2) (q.shape i).dim).via (by
   rw [Nat.mul_comm 256,Nat.pow_mul];exact Nat.pow_le_pow_left (q.shape i).key _)
theorem run {τ:Ty}{f:ι→τ.Cell}(x:b.FreeWord X)(y:b.FreeWord Y)(z:b.FreeWord D)
 (l:Small K X)(m:Small K Y)(n:Small K D)
 (e:∀{o:Bench mode ι},Gear o C→o.PolyWord X→o.PolyWord Y→o.PolyWord D→o.Computes τ f):
 b.PolyMoves K τ f:=by
 let o:Bench mode ι:=⟨K,p Ty.w (p Ty.w (p Ty.w (p Ty.w (p Ty.w Ty.w)))), fun i=>((C i).a,(C i).H,(C i).L,X i,Y i,D i)⟩
 have R:Small K fun i=>(C i).r:=(Small.self _).mono fun i=>(q.shape i).bdR
 have B:o.PolyWord (fun i=>(C i).L):=⟨Can.second.snd.fst,R.mono fun i=>(q.shape i).bdL⟩
 have S:Small K fun i=>(C i).count:=q.vol.mono fun i=>pow_le_pow_right (by decide)
    (mul_le_mul_right _ (q.shape i).bdL)
 have g:Gear o C:=
   let d:=(B.pow2 (S.mono fun i=>pow_le_pow_right (by decide) (le_mul_of_pos_right _ (q.shape i).time))).sub (.wc 1)
   ⟨⟨Can.first,(Small.self K).mono fun i=>(q.shape i).bit⟩,
     ⟨Can.second.fst,R.mono fun i=>by unfold Panel.r J;omega⟩,⟨B,d,(WordIn.wc 3).mul d,fun i=>(C i).honest,S⟩,
     q.vol,q.vol.mono fun i=>pow_le_pow_right (by decide) (le_mul_of_pos_left _ (by unfold Panel.r;omega)),
     (Small.self K).mono fun i=>(q.shape i).key⟩
 have A:=e g ⟨Can.second.snd.snd.fst,l⟩ ⟨Can.second.snd.snd.snd.fst,m⟩ ⟨Can.second.snd.snd.snd.snd,n⟩
 exact ((q.a.toMoves.pair (q.H.toMoves.pair (q.L.toMoves.pair (x.toMoves.pair
   (y.toMoves.pair z.toMoves))))).toPoly K).pipe (PolyCan.weaken A q.k.small (Small.self _))

theorem arm (m:b.FreeWord D)(on:Bool)(j:b.FreeWord X)(y:b.FreeWord Y)(l:∀i,X i<(C i).m):
 b.Now sc fun i=>(C i).drive on (D i) (X i) (Y i):=by
 cases on
 · have bit:=q.kit.bit y j fun i=>(le_of_lt (l i)).via (q.shape i).bdM
   refine (bit.toMoves.branch (Can.neg Can.one) Can.one).congr fun i=>?_
   simp only [drive,Bool.false_eq_true,↓reduceIte,Slab.chi_trunc]
   rw [chi,P_pick (l i) (by intro a _ e;simp [Ne.symm e])]
   split <;> simp_all
 exact ((m.sub j).toMoves.branch Can.zero Can.one).congr fun _=>by
   simp only [drive,↓reduceIte,prefixGain];split <;>split <;>first|rfl|omega
end ThinStock
end

end
end Pro8.Label.Panel
end

namespace Pro8.Mark204
section
open Bench Ty
noncomputable section
namespace Run
variable [σ:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {cl:Paint}
  {M N L W:ι→Nat} {A:ι→Nat→Op}
theorem fold (hl:b.FreeWord L) (f:ι→Nat→Op)
    (seed:Run b cl M N (fun i=>f i 0) W)
    (step:∀{κ:Type u} {d:Bench m κ} {φ:κ→During L} {x:κ→Line},
      d.FreeReads (b.scan L) φ→
      d.Now (ary cl) (fun i=>Tape.tab (M (φ i).i) (x i))→
      d.Now (ary cl) (fun i=>Tape.tab (N (φ i).i) (f (φ i).i (φ i).j (x i)))→
      d.Moves (fun i=>W (φ i).i) (ary cl)
        (fun i=>Tape.tab (N (φ i).i) (f (φ i).i ((φ i).j+1) (x i)))):
    Run b cl M N (fun i=>f i (L i)) (fun i=>W i+L i+L i*W i):=by
  intro κ d φ x e hx
  let len:=L ∘ φ
  let state (i:κ) j:=Tape.tab (N (φ i)) (f (φ i) j (x i))
  let r:=FreeReads.climbs (t:=ary cl) d len state
  let ψ:During len→During L:=fun i=>⟨φ i.i,i.j,i.hj⟩
  have y:=step (FreeReads.select (f:=ψ) (r.next e) Can.second.fst) (hx.transfer r)
    (tokenNow (t:=ary cl) d len state)
  exact Can.mono (Can.loop (t:=ary cl) (v:=state) (uB:=fun i _=>W (φ i))
    (hl.transfer e).toMoves (seed e hx) y (hl.transfer e).small) fun _=>by
      simp only [Bill.constant,Nat.zero_add];exact Nat.le_refl _

theorem combine (hl:b.FreeWord L)
    (h:Run (b.scan L) cl (N ∘ During.i) (N ∘ During.i)
      (fun i=>A i.i i.j) (W ∘ During.i)):
    Run b cl N N (fun i=>across (A i) (L i)) (fun i=>W i+L i+L i*W i):=by
  refine fold hl (fun i=>across (A i)) one ?_
  intro κ d φ x e _ y
  exact h e y

theorem sum (hl:b.FreeWord L) (hn:b.FreeWord N) (w:∀i,N i≤W i)
    (h:Run (b.scan L) cl (M ∘ During.i) (N ∘ During.i)
      (fun i=>A i.i i.j) (W ∘ During.i)):
    Run b cl M N (fun i=>S (A i) (L i)) (fun i=>W i+L i+L i*W i):=by
  refine fold hl (fun i=>S (A i)) ((zero hn).mono w) ?_
  intro κ d φ x e u y
  refine Pro9.B10.Sparse.hold (b:=d) (h e u) ?_
  intro C r a
  have n:=hn.transfer ((r.next e).next (FreeReads.scan b L))
  exact Can.mono (arrayNow (t:=c cl) n _ ((scanNow (y.transfer r)).add (scanNow a)))
    (fun i=>w (φ i).i)

theorem hornerPaid [Venue.Char0] {c:ι→Nat} {T:ι→Op}
    (hl:b.FreeWord L) (hn:b.FreeWord N) (hc:b.FreeWord c)
    (valid:∀i,L i≤c i) (w:∀i,N i≤W i) (z:∀i,c i≤W i)
    (h:Run b cl N N T W):
    Run b cl N N (fun i=>horner 1 (T i) (c i) (L i)) (fun i=>W i+L i+L i*W i):=by
  refine fold hl (fun i=>horner 1 (T i) (c i)) one ?_
  intro κ d φ x e u y
  let E:=e.next (FreeReads.scan b L)
  have n:=hn.transfer E
  have C:=FreeWord.numeralM (hc.transfer E)
  have j:=(scanIndex hl).transfer e
  have low (i:κ):(φ i).j<c (φ i).i:=Nat.lt_of_lt_of_le (φ i).hj (valid _)
  have d0:=(C.sub (Can.mono (FreeWord.numeralM j) (fun i=>Nat.le_of_lt (low i)))).inv (fun i h=>
    Nat.ne_of_gt (low i) (cast_inj.mp (subnull h)))
  refine Pro9.B10.Sparse.hold (b:=d) ((h E y).pair (Can.mono d0 (fun i=>z (φ i).i))) ?_
  intro B r a
  have v:=PathPaid.scaledAdd (cl:=cl) (b:=B) (n.transfer r).small a.snd (u.transfer r) a.fst
  exact Can.mono (v.congr fun i=>by
    simp only [horner,one_mul,Op.add_apply,Op.one_apply,Op.smul_apply,Op.mul_apply];rfl) (fun i=>w (φ i).i)
end Run
end

section
set_option maxHeartbeats 1500000
noncomputable section
namespace ListView
variable [σ:Venue] (v:ListView)
def inside (X:Op):Op:=v.compress*X*v.expand
theorem insideOne:v.inside 1=1:=by rw [inside,mul_one,v.inverse]
theorem insideTimes {B:Op} (A:Op) (h:Commute v.proj B):
    v.inside (A*B)=v.inside A*v.inside B:=by
  have e:v.proj*v.expand=v.expand:=by rw [←v.project,mul_assoc,v.inverse,mul_one]
  rw [inside,inside,inside,←mul_assoc,←mul_assoc,←mul_assoc _ v.compress,mul_assoc _ v.expand,v.project,
    mul_assoc _ v.proj,h.eq]
  simp only [mul_assoc,e]
theorem insideSum (A:Nat→Op) (n:Nat):
    v.inside (S A n)=S (fun j=>v.inside (A j)) n:=by
  simp only [inside,S_lmul,S_mul]
theorem insideAdd (A B:Op):v.inside (A+B)=v.inside A+v.inside B:=by
  rw [inside,inside,inside,left_distrib,right_distrib]
theorem insideSub (A B:Op):v.inside (A-B)=v.inside A-v.inside B:=by
  rw [inside,inside,inside,Op.mul_sub,Op.sub_mul]
theorem insideScale (c:σ.K) (A:Op):v.inside (c • A)=c • v.inside A:=by
  rw [inside,inside,Op.mul_smul,Op.smul_mul]
theorem insideHorner (c j:Nat) (A:Op):
    v.expand*horner 1 (v.inside A) c j*v.compress=horner v.proj A c j:=by
  induction j with
  | zero=>rw [horner,horner,mul_one,v.project]
  | succ j ih=>
    rw [horner,horner,left_distrib,right_distrib,mul_one,v.project,one_mul,Op.mul_smul,
      Op.smul_mul,←ih,inside,←mul_assoc,←mul_assoc,←mul_assoc,v.project]
    simp only [mul_assoc]
end ListView

namespace Lot
def N (s:Lot):Nat:=2^s.k
def L (s:Lot):Nat:=s.view.slots
variable [σ:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {cl:Paint}
  {s:ι→Lot} {j:ι→Nat}

namespace Book
variable (g:Book b s)
include g
theorem full:b.FreeWord (N ∘ s):=g.tools.power g.hk (fun _=>Nat.le_refl _)
theorem compress:Run b cl (N ∘ s) (L ∘ s) (fun i=>(s i).view.compress) (L ∘ s):=by
  intro κ d φ x e y
  let z:=g.link e
  let E:=FreeReads.scan d (L ∘ s ∘ φ)
  exact arrayNow (t:=c cl) z.size _ (Can.pick (t:=c cl) (n:=fun i:During (L ∘ s ∘ φ)=>N (s (φ i.i)))
    (fun i=>x i.i) (y.transfer E) ((z.link E).back (scanIndex z.size)).toMoves
      (fun i=>(s (φ i.i)).view.back_lt i.hj))

theorem expand:Run b cl (L ∘ s) (N ∘ s) (fun i=>(s i).view.expand) (N ∘ s):=by
  intro κ d φ x e y
  let z:=g.link e
  let E:=FreeReads.scan d (N ∘ s ∘ φ)
  have r:=scanIndex z.full
  exact arrayNow (t:=c cl) z.full _ (((z.link E).active r).mul
    (Can.pick (t:=c cl) (n:=fun i:During (N ∘ s ∘ φ)=>L (s (φ i.i))) (fun i=>x i.i)
      (y.transfer E) ((z.link E).down r).toMoves (fun i=>(s (φ i.i)).view.down_lt i.hj)))

theorem flip (hj:b.FreeWord j) (lt:∀i,j i<(s i).k):
    Run b cl (L ∘ s) (L ∘ s) (fun i=>(s i).view.inside (Match.flip (j i))) (L ∘ s):=by
  intro κ d φ x e y
  let z:=g.link e
  let E:=FreeReads.scan d (L ∘ s ∘ φ)
  let p:=z.link E
  have u:=p.back (scanIndex z.size)
  have kit:Shear.Ready b (fun i=>(s i).k) (fun _=>0):=⟨g.tools,fun _=>Nat.zero_le _,.wc 0⟩
  have r:=g.tools.power hj fun i=>Nat.le_of_lt (lt i)
  have a i:=Nat.pow_lt_pow_right (by decide:1<2) (lt i)
  have v:=(kit.link (E.next e)).xor u (r.transfer (E.next e))
    (fun i=>(s (φ i.i)).view.back_lt i.hj) (fun i=>a _)
  exact arrayNow (t:=c cl) z.size _ ((p.active v).mul
    (Can.pick (t:=c cl) (n:=fun i:During (L ∘ s ∘ φ)=>L (s (φ i.i))) (fun i=>x i.i)
      (y.transfer E) (p.down v).toMoves (fun i=>(s (φ i.i)).view.down_lt
        (WeightedAdjacency.valid_flip ((s (φ i.i)).view.back_lt i.hj) (lt _)))))

theorem lampPaid (hj:b.FreeWord j) (lt:∀i,j i<(s i).k):
    Run b cl (L ∘ s) (L ∘ s) (fun i=>(s i).view.inside (lamp (j i))) (L ∘ s):=by
  intro κ d φ x e y
  let z:=g.link e
  let E:=FreeReads.scan d (L ∘ s ∘ φ)
  let p:=z.link E
  have u:=p.back (scanIndex z.size)
  have h:=litNow p.tools u (hj.transfer (E.next e)) (fun i=>Nat.le_of_lt (lt _))
  refine arrayNow (t:=c cl) z.size _ ((h.mul (scanNow y)).congr ?_)
  intro i
  change lit (j (φ i.i)) ((s (φ i.i)).view.back i.j)*x i.i i.j = lit (j (φ i.i)) ((s (φ i.i)).view.back i.j)*((s (φ i.i)).view.compress*(s (φ i.i)).view.expand) (x i.i) i.j
  rw [ListView.inverse,Op.one_apply]
end Book
end Lot
end

noncomputable section
variable [σ:Venue]
namespace ListView
variable (v:ListView)
theorem insideLeft {A:Op} (h:Commute v.proj A) (B:Op):
    v.inside (A*B)=v.inside A*v.inside B:=by
  rw [inside,inside,inside,←mul_assoc,←mul_assoc,←mul_assoc _ v.compress,
    mul_assoc _ v.expand,v.project, mul_assoc v.compress A v.proj,←h.eq,
    ←mul_assoc v.compress v.proj, v.fixed]
end ListView
namespace Lot
variable (s:Lot)
def group (s:Lot) (j:Nat):Nat:=s.i*s.q+j
def startBit (s:Lot) (j:Nat):Nat:=2*s.f*(s.group j)
def dataLow (s:Lot) (j:Nat):Op:=low s.f (s.startBit j)
def pairBit (s:Lot) (j:Nat):Nat→Op:=residueBit s.f (s.startBit j)

theorem untouched {j:Nat} (away:∀r<s.q,j≠flag s.f (s.group r)):
    Commute s.view.proj (Match.flip j):=
  (Slot.tests (f:=s.f) (i:=s.i) (fun _ h=>(lampFlip (away _ h).symm).symm)
    (Nat.le_refl s.q) (fun n=>if decide (n≤s.h) then 1 else 0)).symm

theorem quiet {j n:Nat} (hn:n<s.f-1):
    Commute s.view.proj (Match.flip (s.startBit j+n)) ∧
    Commute s.view.proj (Match.flip (s.startBit j+s.f+n)):=by
  have no (r:Nat):s.startBit j+n≠flag s.f (s.group r) ∧ s.startBit j+s.f+n≠flag s.f (s.group r):=by
    dsimp only [startBit,flag]
    by_cases e:s.group j=s.group r
    · rw [e];omega
    have:=Match.block_gap e s.f
    omega
  exact ⟨s.untouched fun r _=>(no r).1,s.untouched fun r _=>(no r).2⟩

theorem pairQuiet {j n:Nat} (hn:n<s.f-1):Commute s.view.proj (s.pairBit j n):=by
  obtain ⟨x,y⟩:=s.quiet (j:=j) hn
  exact pairCommutes x y

theorem lowQuiet (j:Nat):Commute s.view.proj (s.dataLow j):=
  ballLow s.wide s.q s.i s.h (s.group j)

/-- A common product law for compressed slices, slots and phases. -/
theorem products (A:Nat→Op) (n:Nat) (h:∀j<n,Commute s.view.proj (A j)):
    s.view.inside (across A n)=across (fun j=>s.view.inside (A j)) n:=by
  induction n with
  | zero=>exact s.view.insideOne
  | succ n ih=>rw [across,across,s.view.insideLeft (h n (by omega)),ih (fun _ e=>h _ (by omega))]

theorem lampQuiet (j:Nat):Commute s.view.proj (lamp j):=by
  refine Op.point fun x t=>?_
  simp only [ListView.proj,lamp,Op.mul_apply,diag_apply,mul_left_comm]
end Lot
end
end

noncomputable section
section
variable [σ:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {cl:Paint}
theorem Run.shorter {M N W n p:ι→Nat} {A:ι→Op} (h:Run b cl M N A (fun i=>W i+n i+n i*W i))
    (pos:∀i,0<W i) (p0:∀i,0<p i) (lt:∀i,n i≤p i):
    Run b cl M N A (fun i=>W i*p i):=by
  refine h.weak ⟨3,fun i=>?_⟩
  have a:=Nat.le_mul_of_pos_right (W i) (p0 i)
  have y:=Nat.le_trans (lt i) (Nat.le_mul_of_pos_left (p i) (pos i))
  have z:=Nat.mul_le_mul_left (W i) (lt i)
  dsimp only
  rw [Nat.mul_comm (n i)]
  omega

theorem Run.butterfly [Venue.Char0] {N:ι→Nat} {A B:ι→Op} (n:b.FreeWord N)
    (x:Run b cl N N A N) (y:Run b cl N N B N):
    Run b cl N N (fun i=>(2:σ.K)⁻¹ • ((1:Op)+A i+B i-A i*B i)) N:=
  Run.scale n (Run.sub n (Run.add n (Run.add n .one x) y) (x.times y)) halfM

namespace Lot
def C (s:Lot):Nat:=s.L*s.f
def D (s:Lot):Nat:=s.C*s.q
def B (s:Lot):Nat:=s.D*s.q
omit σ in
theorem lpos (s:Lot):0<s.L:=Nat.mul_pos (Nat.two_pow_pos _) s.view.pos
omit σ in
theorem lc (s:Lot):s.L≤s.C:=Nat.le_mul_of_pos_right _ s.wide
omit σ in
theorem cd (s:Lot):s.C≤s.D:=Nat.le_mul_of_pos_right _ s.nonzero
omit σ in
theorem db (s:Lot):s.D≤s.B:=Nat.le_mul_of_pos_right _ s.nonzero

namespace Book
variable [Venue.Char0] {s:ι→Lot} {j n:ι→Nat}
  (g:Book b s)
include g

theorem pairPaid (hj:b.FreeWord j) (hn:b.FreeWord n)
    (lj:∀i,j i<(s i).q) (ln:∀i,n i<(s i).f-1):
    Run b cl (L ∘ s) (L ∘ s)
      (fun i=>(s i).view.inside ((s i).pairBit (j i) (n i))) (L ∘ s):=by
  have start:b.FreeWord (fun i=>(s i).startBit (j i)):=
    ((WordIn.wc 2).mul g.hf).mul ((g.hi.mul g.hq).add hj)
  have lim (i:ι):(s i).startBit (j i)+2*(s i).f≤(s i).k:=
    Nat.le_trans ((s i).bits (lj i)) (s i).cap
  have x:=g.flip (cl:=cl) (start.add hn) (fun i=>by have:=lim i;have:=ln i;omega)
  have y:=g.flip (cl:=cl) ((start.add g.hf).add hn) (fun i=>by have:=lim i;have:=ln i;omega)
  refine (Run.butterfly g.size x y).congr ?_
  intro i
  dsimp only [pairBit,residueBit]
  rw [ListView.insideScale,ListView.insideSub,ListView.insideAdd,ListView.insideAdd,ListView.insideOne,
    ListView.insideTimes _ _ ((s i).quiet (j:=j i) (ln i)).2]

theorem dataPaid (hj:b.FreeWord j) (lj:∀i,j i<(s i).q):
    Run b cl (L ∘ s) (L ∘ s)
      (fun i=>(s i).view.inside ((s i).dataLow (j i))) (C ∘ s):=by
  let n i:=(s i).f-1
  have hn:b.FreeWord n:=g.hf.sub (.wc 1)
  let E:=FreeReads.scan b n
  have p:=Run.combine (N:=L ∘ s) (W:=L ∘ s)
    (A:=fun i r=>(s i).view.inside ((s i).pairBit (j i) r)) hn
    ((g.link E).pairPaid (cl:=cl) (hj.transfer E) (scanIndex hn) (fun i=>lj i.i) (fun i=>i.hj))
  exact (p.shorter (fun i=>(s i).lpos) (fun i=>(s i).wide) (fun _=>Nat.sub_le ..)).congr
    fun i=>by
      rw [←(s i).products _ _ (fun _ h=>(s i).pairQuiet h),pairBit]
      rfl

theorem hitPaid (hj:b.FreeWord j) (lj:∀i,j i<(s i).q):
    Run b cl (L ∘ s) (L ∘ s)
      (fun i=>(s i).view.inside (hit (s i).f ((s i).group (j i)))) (C ∘ s):=by
  have x:=g.flip (cl:=cl) (g.toProgram.labels hj) (fun i=>Nat.lt_of_lt_of_le
    ((s i).label (lj i)) (s i).cap)
  exact ((x.mono (fun i=>(s i).lc)).times (g.dataPaid hj lj)).congr
    fun i=>((s i).view.insideTimes _ ((s i).lowQuiet (j i))).symm

theorem bothPaid (hj:b.FreeWord j) (lj:∀i,j i<(s i).q):
    Run b cl (L ∘ s) (L ∘ s)
      (fun i=>(s i).view.inside (up (s i).f ((s i).group (j i)))) (C ∘ s) ∧
    Run b cl (L ∘ s) (L ∘ s)
      (fun i=>(s i).view.inside (downHit (s i).f ((s i).group (j i)))) (C ∘ s):=by
  have x:=g.lampPaid (cl:=cl) (g.toProgram.labels hj) (fun i=>Nat.lt_of_lt_of_le
    ((s i).label (lj i)) (s i).cap)
  have y:=g.hitPaid (cl:=cl) hj lj
  constructor
  · exact ((x.mono (fun i=>(s i).lc)).times y).congr
      fun i=>((s i).view.insideLeft ((s i).lampQuiet _) _).symm
  refine ((((Run.sub g.size .one x).mono (fun i=>(s i).lc))).times y).congr ?_
  intro i
  rw [downHit,ListView.insideLeft _ ((Commute.one_right _).sub_right ((s i).lampQuiet _)),
    ListView.insideSub,ListView.insideOne];rfl
end Book
end Lot
end

namespace Lot
section
open Nat (le_of_lt le_trans le_refl)
def Budget (s:Lot):Prop:=
  Pro9.B10.Q64.SquarePanel.LowBall.ball s.q s.h * (s.q*s.f)^2 ≤ 4*2^s.q

theorem spend {s:Lot} (x:s.Budget):s.B≤4*s.N:=by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos s.q)
  have p:s.q*s.f*s.q≤(s.q*s.f)^2:=by
    rw [Nat.pow_two];exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ s.wide)
  have h:=le_trans (Nat.mul_le_mul_left _ p) x
  dsimp only [B,D,C,L,N]
  rw [show s.view.slots*s.f*s.q*s.q*2^s.q=s.view.slots*2^s.q*(s.q*s.f*s.q) by ac0,
    s.scaled,Nat.mul_right_comm, Nat.mul_right_comm 4]
  exact Nat.mul_le_mul_right _ h

def shiftOp [σ:Venue] (s:Lot) (dn:Bool):Op:=
  if dn then downSector s.f s.q s.i else sector s.f s.q s.i

variable [σ:Venue] [Venue.Char0] {m:Bool} {ι:Type u} {b:Bench m ι} {cl:Paint}
    {s:ι→Lot} {c:ι→Nat}
namespace Book
variable (g:Book b s)
include g

theorem upDown (dn:Bool):
    Run b cl (L ∘ s) (L ∘ s)
      (fun i=>(s i).view.inside ((s i).shiftOp dn)) (D ∘ s):=by
  let E:=FreeReads.scan b (fun i=>(s i).q)
  have z:=(g.link E).bothPaid (cl:=cl) (scanIndex g.hq) (fun i=>i.hj)
  let A (i:ι) (r:Nat):=(s i).view.inside
    (if dn then downHit (s i).f ((s i).group r) else up (s i).f ((s i).group r))
  have u:Run (b.scan (fun i=>(s i).q)) cl (L ∘ s ∘ During.i) (L ∘ s ∘ During.i)
      (fun i=>A i.i i.j) (C ∘ s ∘ During.i):=by cases dn;exact z.1;exact z.2
  have p:=Run.sum (A:=A) (W:=C ∘ s) (M:=L ∘ s) g.hq g.size (fun i=>(s i).lc) u
  refine (p.shorter (fun i=>le_trans (s i).lpos (s i).lc) (fun i=>(s i).nonzero) (fun _=>le_refl _)).congr ?_
  intro i
  cases dn <;> exact ((s i).view.insideSum _ _).symm

theorem poly (hc:b.FreeWord c) (hc0:∀i,(s i).h≤c i) (h:∀i,c i≤(s i).q)
    (dn:Bool):
    Run b cl (L ∘ s) (L ∘ s)
      (fun i=>horner 1 ((s i).view.inside ((s i).shiftOp dn)) (c i) (s i).h) (B ∘ s):=by
  have ld (i:ι): (s i).L≤(s i).D:=le_trans (s i).lc (s i).cd
  have z (i:ι):c i≤(s i).D:=le_trans (h i)
    (Nat.le_mul_of_pos_left _ (le_trans (s i).lpos (s i).lc))
  have a:=Run.hornerPaid g.hh g.size hc hc0 ld z (g.upDown (cl:=cl) dn)
  exact a.shorter (fun i=>le_trans (s i).lpos (ld i)) (fun i=>(s i).nonzero)
    (fun i=>le_trans (hc0 i) (h i))

omit [Venue.Char0] in
theorem lift {A:ι→Op} (cost:∀i,(s i).Budget) (h:Run b cl (L ∘ s) (L ∘ s) A (B ∘ s)):
    Run b cl (N ∘ s) (N ∘ s)
      (fun i=>(s i).view.expand*A i*(s i).view.compress) (N ∘ s):=by
  have p:Run b cl (L ∘ s) (L ∘ s) A (N ∘ s):=h.weak ⟨4,fun i=>by
    have:=spend (cost i);dsimp only [Function.comp_apply];omega⟩
  exact (g.expand.times p).times (g.compress.mono fun i=>(s i).view.capSlots)

theorem polynomial (cost:∀i,(s i).Budget)
    (hc:b.FreeWord c) (hc0:∀i,(s i).h≤c i) (h:∀i,c i≤(s i).q)
    (dn:Bool):
    Run b cl (N ∘ s) (N ∘ s)
      (fun i=>horner (s i).view.proj ((s i).shiftOp dn) (c i) (s i).h) (N ∘ s):=
  (g.lift cost (g.poly hc hc0 h dn)).congr fun i=>(s i).view.insideHorner .. 
end Book
end

section
variable [σ:Venue] (s:Lot)
def data (s:Lot):Op:=across s.dataLow s.q

theorem exitData:s.data*s.view.expand=s.view.expand*s.view.inside s.data:=by
  have comm:Commute s.view.proj s.data:=acrossComm fun j _=>s.lowQuiet j
  rw [ListView.inside,←mul_assoc,←mul_assoc,s.view.project,comm.eq,
    mul_assoc,←s.view.project,mul_assoc s.view.expand,s.view.inverse,mul_one]

def rectangle (s:Lot):Op:=
  s.view.inside s.data * horner 1 (s.view.inside (s.shiftOp false)) s.h s.h *
    s.view.inside (parityLow s.f s.q s.i) * horner 1 (s.view.inside (s.shiftOp true)) s.h s.h

theorem decode {c t:Nat} (h:s.h=s.q-c-1):
    complement s.f s.q s.i * (s.view.expand*s.rectangle*s.view.compress)=cross s.f s.q s.i c t:=by
  dsimp only [cross]
  rw [←h,fused s.wide]
  change _=complement s.f s.q s.i*s.data * horner s.view.proj (s.shiftOp false) s.h s.h *
    parityLow s.f s.q s.i * horner s.view.proj (s.shiftOp true) s.h s.h
  rw [←s.view.insideHorner,←s.view.insideHorner,rectangle]
  have p:∀X:Op,s.data*(s.view.expand*X)=s.view.expand*(s.view.inside s.data*X):=by
    intro X;rw [←mul_assoc,s.exitData,mul_assoc]
  simp only [mul_assoc,p]
  simp only [ListView.inside,mul_assoc]
namespace Book
variable [Venue.Char0] {m:Bool} {ι:Type u} {b:Bench m ι} {cl:Paint}
    {v:ι→Lot} (g:Book b v)
include g

theorem allData:
    Run b cl (L ∘ v) (L ∘ v) (fun i=>(v i).view.inside (v i).data) (D ∘ v):=by
  let E:=FreeReads.scan b (fun i=>(v i).q)
  have r:=(g.link E).dataPaid (cl:=cl) (scanIndex g.hq) (fun i=>i.hj)
  have z:=Run.combine (A:=fun i j=>(v i).view.inside ((v i).dataLow j))
    (N:=L ∘ v) (W:=C ∘ v) g.hq r
  exact (z.shorter (fun i=>Nat.le_trans (v i).lpos (v i).lc)
    (fun i=>(v i).nonzero) (fun _=>Nat.le_refl _)).congr fun i=>
      ((v i).products _ _ (fun j _=>(v i).lowQuiet j)).symm

omit [Venue.Char0] in
theorem signs:
    Run b cl (L ∘ v) (L ∘ v)
      (fun i=>(v i).view.inside (parityLow (v i).f (v i).q (v i).i)) (D ∘ v):=by
  let E:=FreeReads.scan b (fun i=>(v i).q)
  let z:=g.link E
  have r:=z.lampPaid (cl:=cl) (z.toProgram.labels (scanIndex g.hq))
    (fun i=>Nat.lt_of_lt_of_le ((v i.i).label i.hj) (v i.i).cap)
  let A (i:ι) (j:Nat):=phaseBit (v i).f ((v i).group j)
  have p:Run (b.scan (fun i=>(v i).q)) cl (L ∘ v ∘ During.i) (L ∘ v ∘ During.i)
      (fun i=>(v i.i).view.inside (A i.i i.j)) (C ∘ v ∘ During.i):=by
    refine ((Run.sub z.size (Run.sub z.size .one r) r).mono
      (fun i=>(v i.i).lc)).congr ?_
    intro i
    dsimp only [A,phaseBit,refl,void]
    rw [ListView.insideSub,ListView.insideSub,ListView.insideOne];rfl
  have u:=Run.combine (A:=fun i j=>(v i).view.inside (A i j))
    (N:=L ∘ v) (W:=C ∘ v) g.hq p
  refine (u.shorter (fun i=>Nat.le_trans (v i).lpos (v i).lc)
    (fun i=>(v i).nonzero) (fun _=>Nat.le_refl _)).congr ?_
  intro i
  rw [←phaseAlong]
  exact ((v i).products (A i) _ (fun j _=>((Commute.one_right _).sub_right ((v i).lampQuiet _)).sub_right
    ((v i).lampQuiet _))).symm

theorem core (h:∀i,(v i).h≤(v i).q):
    Run b cl (L ∘ v) (L ∘ v) (rectangle ∘ v) (B ∘ v):=
  (((g.allData.mono fun i=>(v i).db).times (g.poly g.hh (fun _=>Nat.le_refl _) h false)).times
    (g.signs.mono fun i=>(v i).db)).times (g.poly g.hh (fun _=>Nat.le_refl _) h true)
end Book
end

end Lot

section
variable [σ:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {cl:Paint}
theorem Run.closed {N W:ι→Nat} {A:ι→Op}
    (h:Executes m cl (Bank.closed b.size) N (hdr:=b.tray) b.env A W 0):
    Run b cl N N A W:=by
  intro κ d φ x e y
  let B:Bench m (ι×Line):=⟨fun i=>b.size i.1,Ty.p b.tray (ary cl),
    fun i=>(b.env i.1,Tape.tab (N i.1) i.2)⟩
  have p:B.Moves (fun i=>W i.1) (ary cl) (fun i=>Tape.tab (N i.1) (A i.1 i.2)):=h
  exact p.transfer (f:=fun i=>(φ i,x i)) ⟨e.prep.pair y,e.covers⟩

namespace Lot
variable {s:ι→Lot} {j c t:ι→Nat}
theorem Program.invert (g:Program b s):
    Run b cl (N ∘ s) (N ∘ s)
      (fun i=>complement (s i).f (s i).q (s i).i) (N ∘ s):=by
  let E:=FreeReads.scan b (fun i=>(s i).q)
  exact Run.closed (maskFlip (r:=fun i r=>flag (s i).f ((s i).group r))
    g.tools g.hq (fun i=>(s i).qk) ((g.link E).labels (scanIndex g.hq))
    (fun i _ h=>Nat.lt_of_lt_of_le ((s i).label h) (s i).cap))

theorem Book.crossPaid [Venue.Char0] (g:Book b s) (cost:∀i,(s i).Budget)
    (h:∀i,(s i).h=(s i).q-c i-1):
    Run b cl (N ∘ s) (N ∘ s)
      (fun i=>cross (s i).f (s i).q (s i).i (c i) (t i)) (N ∘ s):=
  (g.toProgram.invert.times (g.lift cost (g.core fun i=>by rw [h i];omega))).congr
    fun i=>(s i).decode (h i)

theorem Program.withBook {A:ι→Op} (g:Program b s) (thin:Thin s)
    (p:∀{κ:Type u} {d:Bench m κ} {φ:κ→ι},d.FreeReads b φ→Book d (s ∘ φ)→
      Run d cl (N ∘ s ∘ φ) (N ∘ s ∘ φ) (A ∘ φ) (N ∘ s ∘ φ)):
    Run b cl (N ∘ s) (N ∘ s) A (N ∘ s):=by
  intro κ d φ x e y
  have small:Thin (s ∘ φ):=fun z=>by obtain ⟨D,h⟩:=thin z;exact ⟨D,fun i=>h (φ i)⟩
  refine (g.link e).book small ?_
  intro B r v
  have H:=p (r.next e) v
  exact H (φ:=id) ⟨Can.id,Small.self _⟩ (y.transfer r)

theorem Program.tails [Venue.Char0] (g:Program b s) (thin:Thin s) (cost:∀i,(s i).Budget)
    (hc:b.FreeWord c) (hc0:∀i,(s i).h≤c i) (h:∀i,c i≤(s i).q) (dn:Bool):
    Run b cl (N ∘ s) (N ∘ s)
      (fun i=>horner (s i).view.proj ((s i).shiftOp dn) (c i) (s i).h) (N ∘ s):=by
  refine g.withBook thin ?_
  intro κ d φ e v
  exact v.polynomial (fun i=>cost (φ i)) (hc.transfer e) (fun i=>hc0 _) (fun i=>h _) dn

theorem Program.crossPaid [Venue.Char0] (g:Program b s) (thin:Thin s) (cost:∀i,(s i).Budget)
    (h:∀i,(s i).h=(s i).q-c i-1):
    Run b cl (N ∘ s) (N ∘ s)
      (fun i=>cross (s i).f (s i).q (s i).i (c i) (t i)) (N ∘ s):=by
  refine g.withBook thin ?_
  intro κ d φ e v
  exact v.crossPaid (c:=c ∘ φ) (t:=t ∘ φ) (fun i=>cost (φ i)) (fun i=>h _)

theorem Program.exterior (g:Program b s) (h:∀i,(s i).a+(s i).i<(s i).k):
    Run b cl (N ∘ s) (N ∘ s) (fun i=>lamp ((s i).a+(s i).i)) (N ∘ s) ∧
    Run b cl (N ∘ s) (N ∘ s) (fun i=>1-lamp ((s i).a+(s i).i)) (N ∘ s) ∧
    Run b cl (N ∘ s) (N ∘ s) (fun i=>mark ((s i).a+(s i).i)) (N ∘ s):=by
  have x:Run b cl (N ∘ s) (N ∘ s) (fun i=>lamp ((s i).a+(s i).i)) (N ∘ s):=
    Run.closed (lampPaid g.tools (g.ha.add g.hi) h)
  exact ⟨x,Run.closed (voidPaid g.tools (g.ha.add g.hi) h),
    x.times (Run.closed (GrayBank.flip_paid g.tools (g.ha.add g.hi) h))⟩
end Lot
end

section
variable [σ:Venue] [Venue.Char0] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k m q f a c t:ι→Nat}
theorem Board.compact (g:Board (antimix mode bank head) k m q f a)
    (hk:(antimix mode bank head).FreeWord k)
    (hc:(antimix mode bank head).FreeWord c)
    (ht:(antimix mode bank head).FreeWord t)
    (hm:∀i,0<m i) (hq:∀i,0<q i)
    (le:∀i,c i≤q i)
    (radius:∀i,c i-t i=q i-c i-1)
    (narrow:∀d:Nat,∃C:Nat,∀i,d*a i≤k i+C)
    (cost:∀i,Pro9.B10.Q64.SquarePanel.LowBall.ball (q i) (c i-t i) * (q i*f i)^2 ≤ 4*2^q i):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>S (fun j=>(1-lamp (a i+j))*tail (f i) (q i) j (c i) (t i)) (m i))
      (fun i=>2^k i*m i) 0 ∧
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>S (fun j=>lamp (a i+j)*horner (ball (f i) (q i) j (c i-t i))
        (downSector (f i) (q i) j) (c i) (c i-t i)) (m i))
      (fun i=>2^k i*m i) 0 ∧
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>ink (a i) (m i) (fun j=>cross (f i) (q i) j (c i) (t i)))
      (fun i=>2^k i*m i) 0:=by
  let b:=antimix mode bank head
  let N i:=2^k i
  let s (i:During m):Lot:=⟨k i.i,a i.i,f i.i,q i.i,i.j,c i.i-t i.i,
    by have:=g.room i.i;omega,g.pos _,hq _,Nat.le_trans (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_right _ i.hj)) (g.fit _)⟩
  let E:=FreeReads.scan b m
  have u:Lot.Program (b.scan m) s:=⟨g.tools.transfer E,hk.transfer E,g.ha.transfer E,
    g.hf.transfer E,g.hq.transfer E,scanIndex g.hm,(hc.sub ht).transfer E⟩
  have th:Lot.Thin s:=fun d=>by obtain ⟨C,h⟩:=narrow d;exact ⟨C,fun i=>h i.i⟩
  have bd (i:During m):(s i).Budget:=cost i.i
  have z:=u.exterior (cl:=cl) (fun i=>by
    have:=g.room i.i;dsimp only [s];have:=i.hj;omega)
  have endSum (X:ι→Nat→Op) (r:Run (b.scan m) cl (N ∘ During.i) (N ∘ During.i)
      (fun i=>X i.i i.j) (N ∘ During.i)):
      Executes mode cl bank N head (fun i=>S (X i) (m i)) (fun i=>N i*m i) 0:=
    ((Run.sum (A:=X) (M:=N) (N:=N) (W:=N) g.hm (g.tools.power hk (fun _=>Nat.le_refl _))
      (fun _=>Nat.le_refl _) r).shorter (fun _=>Nat.two_pow_pos _) hm (fun _=>Nat.le_refl _)).execute
  have y:=u.tails (cl:=cl) th bd (hc.transfer E) (fun _=>Nat.sub_le ..) (fun i=>le i.i)
  exact ⟨endSum (fun i j=>(1-lamp (a i+j))*tail (f i) (q i) j (c i) (t i))
      (z.2.1.times (y false)),
    endSum (fun i j=>lamp (a i+j)*horner (ball (f i) (q i) j (c i-t i))
      (downSector (f i) (q i) j) (c i) (c i-t i)) (z.1.times (y true)),
    endSum (fun i j=>mark (a i+j)*cross (f i) (q i) j (c i) (t i))
      (z.2.2.times (u.crossPaid (c:=c ∘ During.i) (t:=t ∘ During.i) th bd (fun i=>radius i.i)))⟩
end

end

section
set_option maxHeartbeats 1500000
noncomputable section
variable [σ:Venue]
namespace Slot
theorem middle (f q:Nat):Slot f q (Mark204.middle f q):=
  ((parity f q).mul (zetaD f q)).mul (parity f q)
theorem garnish (f q:Nat):Slot f q (Mark204.garnish f q):=
  (parity f q).mul (complement f q)
theorem chunksOp (f q:Nat):Slot f q (Mark204.chunksOp f q):=chunk f q
end Slot

variable [Venue.Char0] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k r f j:ι→Nat}

theorem Kpaid (g:SpinBlock.Ready (antimix mode bank head) k)
    (hk:(antimix mode bank head).FreeWord k)
    (hr:(antimix mode bank head).FreeWord r)
    (_hf:(antimix mode bank head).FreeWord f)
    (hj:(antimix mode bank head).FreeWord j)
    (p:∀i,0<f i) (lt:∀i,r i≤f i) (fit:∀i,j i+2*r i≤k i):
    Executes mode cl bank (fun i=>2^k i) head (fun i=>K (r i) (j i)) (fun i=>2^k i*f i) 0:=by
  let b:=antimix mode bank head
  let N i:=2^k i
  let E:=FreeReads.scan b r
  have n:b.FreeWord N:=g.power hk (fun _=>Nat.le_refl _)
  have flip {s:During r→Nat} (u:(b.scan r).FreeWord s) (h:∀i,s i<k i.i):
      Run (b.scan r) cl (N ∘ During.i) (N ∘ During.i) (fun i=>Match.flip (s i)) (N ∘ During.i):=
    Run.closed (GrayBank.flip_paid (g.transfer E) u h)
  have x:=flip ((hj.transfer E).add (scanIndex hr)) (fun i=>by have:=fit i.i;have:=i.hj;omega)
  have y:=flip (((hj.add hr).transfer E).add (scanIndex hr)) (fun i=>by have:=fit i.i;have:=i.hj;omega)
  have bit:=Run.butterfly (n.transfer E) x y
  have all:=Run.combine (A:=fun i=>residueBit (r i) (j i)) (N:=N) (W:=N) hr bit
  exact ((all.shorter (fun _=>Nat.two_pow_pos _) p lt).congr
    (B:=fun i=>K (r i) (j i)) (fun i=>sliceK ..)).execute
end
end

noncomputable section
section
variable [σ:Venue] {a m q f r i j h:Nat} {x:Nat→Op} {A:Op}
/- Residual pairs occupy the interval immediately following the flag
   chunks. They are independent of all marked terms and the exterior. -/
def rest (m q f r i:Nat):Op:=K r (2*f*(m*q)+2*r*i)
theorem localRest [Venue.Char0] (fit:2*f*(m*q)+2*r*m≤a):Local a m (rest m q f r):=by
  intro i hi j hj
  have t:=Nat.mul_le_mul_left (2*r) hi
  rw [Nat.mul_succ] at t
  exact ⟨(KComm (fun _ _ _=>lampFlip (by omega))).symm,(KComm (fun _ _ _=>flipFlip ..)).symm⟩
end

section
variable [σ:Venue] [Venue.Char0] {a m q f:Nat}
/- A constant number of calls to one marked shear, with all residue,
   mask and occupied return work charged. -/
omit [Venue.Char0] in
theorem mirrorF (hf:1≤f) (fit:2*f*(m*q)≤a):
    fullF f q m*ink a m (zeta f q)*fullF f q m=ink a m (zetaD f q):=by
  have u:=Slot.complement f q
  exact mirrorInk (u.apart u hf) (fun _ _=>complementInv hf q _)
    (u.localAt hf fit) (u.apart (Slot.zeta f q) hf) (fun _ _=>flipZeta hf q _)

omit [Venue.Char0] in
theorem mirrorJ (hf:1≤f) (fit:2*f*(m*q)≤a):
    fullJ f q m*ink a m (zetaD f q)*fullJ f q m=ink a m (middle f q):=by
  have u:=Slot.parity f q
  exact mirrorInk (u.apart u hf) (fun _ _=>phaseInv f q _)
    (u.localAt hf fit) (u.apart (Slot.zetaD f q) hf) (fun _ _=>rfl)

end

section
variable [σ:Venue] {a m q f c t:Nat}
/- Assemble the full shear from a single prefix, two degree calls and
   three compact factors. The reflected term is in reverse order. -/
def downEnd (f q c t i:Nat):Op:=horner (ball f q i (c-t)) (downSector f q i) c (c-t)
def lowEnd (f q c t i:Nat):Op:=term (sector f q i) t*tail f q i c t
def highEnd (f q c t i:Nat):Op:=
  complement f q i*(downEnd f q c t i*term (downSector f q i) t)*complement f q i

theorem layerLow (hf:1≤f) (fit:2*f*(m*q)≤a) (c t:Nat):
    Path.ad (layer m q f a t) (post a m (fun i=>tail f q i c t))=
      ink a m (lowEnd f q c t):=by
  have x:=Slot.layer f q t
  have y:=Slot.tail f q c t
  exact inkPost (x.localAt hf fit) (y.localAt hf fit) (x.apart y hf)

theorem layerHigh (hf:1≤f) (fit:2*f*(m*q)≤a) (c t:Nat):
    let P:=fullF f q m
    P*Path.ad (pre a m (downEnd f q c t)) (P*layer m q f a t*P)*P=
      ink a m (highEnd f q c t):=by
  have x:=Slot.layer f q t
  have y:Slot f q (downEnd f q c t):=Slot.downTail f q c t
  have z:Slot f q (fun i=>term (downSector f q i) t):=((Slot.down f q).pow t).scale _
  have u:=Slot.complement f q
  have p:fullF f q m*layer m q f a t*fullF f q m=ink a m (fun i=>term (downSector f q i) t):=
    mirrorInk (u.apart u hf) (fun _ _=>complementInv hf q _)
      (u.localAt hf fit) (u.apart x hf) (fun i _=>termMirror hf q i t)
  dsimp only
  rw [p,preInk (y.localAt hf fit) (z.localAt hf fit) (y.apart z hf)]
  exact mirrorInk (u.apart u hf) (fun _ _=>complementInv hf q _)
    (u.localAt hf fit) (u.apart (y.mul z) hf) (fun _ _=>rfl)

theorem joinInk [Venue.Char0] (hf:1≤f) (e:c-t+c+1=q) (p:c-t+t=c) (a m:Nat):
    dense m q f a t + ink a m (lowEnd f q c t) + ink a m (highEnd f q c t) +
      ink a m (fun i=>cross f q i c t)=ink a m (zeta f q):=by
  unfold dense ink
  rw [←S_add,←S_add,←S_add]
  refine S_congr fun i _=>?_
  rw [sweep hf e p i]
  simp only [part,Nat.zero_add,term,lowEnd,highEnd,downEnd,left_distrib,mul_assoc]
end

end
end

section
open Bench Ty ShortMark
noncomputable section
variable [σ:Venue] [Venue.Char0] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k m q f a t U F:ι→Nat}
/- The same clock works twice, since the exterior lamps are idempotent.
   Compile the resulting quadratic with three applications of X. -/
theorem three (A X:Op):
    (2:σ.K)⁻¹ • (Path.ad A (Path.ad A X)+Path.ad A X)=
      (2:σ.K)⁻¹ • ((A*A+A)*X+X*(A*A-A))-A*X*A:=by
  have e:Path.ad A (Path.ad A X)+Path.ad A X=
      ((A*A+A)*X+X*(A*A-A))-(2:σ.K) • (A*X*A):=by
    simp only [Path.ad,Op.mul_sub,Op.sub_mul,right_distrib,Op.dbl ]
    simp only [sub_eq_add_neg,neg_plus,opp,mul_assoc]
    ac0
  rw [e,show ∀(u v:Op),(2:σ.K)⁻¹ • (u-v)= (2:σ.K)⁻¹ • u-(2:σ.K)⁻¹ • v from
    fun _ _=>Op.point fun _ _=>mminus ..,←Op.smul_mul_smul,inv_mul_cancel two_ne_zero,Op.smul_one]

theorem Board.economy (v:Board (antimix mode bank head) k m q f a)
    {p:ι→Nat} (ok:∀i,m i*q i≤p i ∧ 2*f i*p i≤a i)
    (h:Executes mode cl bank (fun i=>2^k i) head (fun i=>filtered (p i) (f i) (m i*q i)) U F):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>S (machine (a i) (f i) (q i)) (m i))
      (fun i=>3*U i+12*2^k i) (fun i=>3*F i):=by
  let b:=antimix mode bank head
  let n i:=m i*q i
  have hn:b.FreeWord n:=v.hm.mul v.hq
  let E:=FreeReads.scan b n
  have x (i:ι) (j:Nat) (hj:j<n i):
      flag (f i) j<a i+m i ∧ a i+j/q i<a i+m i:=by
    have l:=Nat.le_trans (Tree.block_fit hj) (v.fit i)
    have z:=v.pos i
    have p:0<q i:=Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hj)
    exact ⟨by unfold flag;omega,Nat.add_lt_add_left ((Nat.div_lt_iff_lt_mul p).mpr hj) _⟩
  have bound (i:ι):n i≤k i:=Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide:0<2) (v.pos i)))
    (Nat.le_trans (v.fit i) (by have:=v.room i;omega))
  have hf:=(v.hf.grain k).transfer E
  have slot:=((v.ha.grain k).transfer E).add ((scanIndex (hn.grain k)).div ((v.hq.grain k).transfer E))
  have field:=((((WordIn.wc 2).mul hf).mul (scanIndex (hn.grain k))).add hf).sub (.wc 1)
  have c:=(readingsPaid (n:=n) (cl:=cl) (r:=fun i j=>a i+j/q i) (s:=fun i=>flag (f i))
    v.tools (v.ha.add v.hm) hn bound v.room slot field (fun i j hj=>(x i j hj).symm)).1
  have square:=Bare.chain c c
  have edge:=MarkerBits.halves v.tools.hw (Bare.chain (PathPaid.plus v.tools.hw square c) h)
    (Bare.chain h (PathPaid.diff v.tools.hw square c))
  have z:=PathPaid.diff v.tools.hw edge (Bare.chain (Bare.chain c h) c)
  have eq i:drive (m i) (q i) (f i) (a i) (p i)=S (machine (a i) (f i) (q i)) (m i):=
    driven (v.pos i) (ok i).1 (ok i).2
  rw [←funext eq]
  simp only [drive,three]
  exact z.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;simp;omega)
end
end

section
open Bench Ty
noncomputable section
variable [σ:Venue] {a m q f:Nat}
/- Use one degree bracket for the sum of the two compact terms. -/
theorem collect {P:Op} (inv:P*P=1) (X A B:Op):
    Path.ad X (A-P*B*P)=Path.ad X A+P*Path.ad B (P*X*P)*P:=by
  have a:P*(B*(P*X*P))*P=P*B*P*X:=by
    simp only [mul_assoc,inv,mul_one]
  have b:P*(P*X*P*B)*P=X*(P*B*P):=by
    simp only [←mul_assoc,inv,one_mul]
  rw [Path.ad,Path.ad,Path.ad,Op.mul_sub P,Op.sub_mul,Op.sub_mul,a,b,Op.mul_sub]
  simp only [sub_eq_add_neg,neg_plus,opp]
  ac0

theorem combined (hf:1≤f) (fit:2*f*(m*q)≤a) (c t:Nat):
    let P:=fullF f q m
    Path.ad (layer m q f a t) (post a m (fun i=>tail f q i c t)-P*pre a m (downEnd f q c t)*P)=
      ink a m (lowEnd f q c t)+ink a m (highEnd f q c t):=by
  have u:=Slot.complement f q
  have inv:fullF f q m*fullF f q m=1:=
    acrossInv (u.apart u hf) (fun _ _=>complementInv hf q _)
  dsimp only
  rw [collect inv,layerLow hf fit,layerHigh hf fit]

variable [Venue.Char0] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k m q f a c t W U F:ι→Nat}

omit [Venue.Char0] in
theorem Budget.Paid.minus {N:ι→Nat} {A B:ι→Op} {b:Budget mode cl bank N head W}
    (p:b.Paid A 0) (q:b.Paid B 0):b.Paid (fun i=>A i-B i) 0:=
  (PathPaid.diff b.hw p.program q.program).weaken ⟨3,fun t=>by have:=b.fit t.1;dsimp;omega⟩
    (fun _=>by simp)
end
end

section
open ShortMark
noncomputable section
variable [σ:Venue] {m a i j q f r:Nat} {x y:Nat→Op}
/- Form one marked triple and close it with a single odd anticommutator.
   Only the two orders of the last product need to agree. -/
open JordanWigner (generator square skew)
open Path (ad)

theorem wovenInk [Venue.Char0] (h:Local a m x) (k:Local a m y)
    (xx:Apart m x x) (xy:Apart m x y):
    (2:σ.K)⁻¹ • ad (ad (ad (ink a m x) (oddSum (a+m) m (fun i=>void (a+i))))
      (dipped a m y)) (ink a m x)=
      oddSum (a+m) m (fun i=>mark (a+i)*(x i*y i*x i)):=by
  let X i:=mark (a+i)*x i
  let Y i:=lower (a+i)*y i
  have s:Apart m X X:=by
    refine Apart.combo (fun _ hi j _=>h.raised hi j) (fun _ hi j _=>h.raised hi j) ?_ xx
    intro i _ j _ ne
    have u:=pairComm (by omega:a+i≠a+j)
    exact u.1.mul_right u.2
  have t:Apart m (fun i=>ad (X i) (Y i)) X:=by
    intro i hi j hj e
    have v:=s i hi j hj e
    have w:Commute (Y i) (X j):=(h.across k xy).rev i hi j hj e
    exact ((v.mul_left w).symm.sub_right (w.mul_left v).symm).symm
  rw [tagMark h,ink,dipped,oddLeft (h.across k xy) k.gDown,oddLeft t h.gUp,
    oddSum,oddSum,←Op.sum_smul]
  refine S_congr fun i hi=>?_
  have u:=h.lit hi i
  have v:=h.raised hi i
  have w:=k.raised hi i
  rw [←Op.mul_smul,ad,ad,exchange _ _ (h.fallen hi i),exchange _ _ w,markLower,lowerMark,
    Op.sub_mul,Op.mul_sub,exchange _ _ (v.mul_left w),exchange _ _ (w.mul_left v),
    exchange _ _ u,exchange _ _ (h.vac hi i),(lampMark _).1,(lampMark _).2,
    (voidMark _).1,(voidMark _).2,zero_mul,zero_mul,opZero,zero_sub,sub_eq_add_neg,
    opp,←mul_assoc (x i),←Op.dbl,←Op.smul_mul_smul,inv_mul_cancel two_ne_zero,Op.smul_one]

theorem erase {v z:Nat→Op}
    (h:Local a m x) (g:Local a m v) (s:Apart m x v)
    (l:∀i<m,x i*v i=z i) (r:∀i<m,v i*x i=z i):
    let X:=oddSum (a+m) m (fun i=>mark (a+i)*x i)
    let V:=oddSum (a+m) m (fun i=>lower (a+i)*v i)
    X*V+V*X=S z m:=by
  dsimp only
  rw [oddSum,S_mul,S_lmul,←S_add]
  refine S_congr fun i hi=>?_
  rw [oddSum,S_lmul,S_mul,←S_add,S_pick hi]
  · rw [exchange _ _ (h.gUp i hi i),exchange _ _ (g.gDown i hi i),square,one_mul,one_mul,
      exchange _ _ (h.fallen hi i),exchange _ _ (g.raised hi i),markLower,lowerMark,
      l i hi,r i hi,←right_distrib,litPlus,one_mul]
  intro j hj ne
  rw [exchange _ _ (h.gUp i hi j),exchange _ _ (g.gDown j hj i),skew (a+m) i j ne.symm,
    neg_mul,((h.across g s) i hi j hj ne.symm).eq,neg_add_cancel]

def woven (f q i:Nat):Op:=zeta f q i*middle f q i*zeta f q i
def finalLeaf (m q f r i:Nat):Op:=garnish f q i*rest m q f r i
def finalCell (m q f r i:Nat):Op:=rest m q f r i*chunksOp f q i

theorem allRest [Venue.Char0] (hf:1≤f) (z:Slot f q x) (hj:j<m) (r i:Nat):
    Commute (rest m q f r i) (x j):=by
  refine (KComm (fun l hl _=>Commute.symm (z j ?_))).symm
  intro t ht A e
  have eq:=Nat.mul_le_mul_right q hj
  rw [Nat.succ_mul] at eq
  have k:=Tree.block_fit (f:=f) (show j*q+t<m*q by omega)
  exact e (lampFlip (by unfold flag;omega)).symm
    (flipFlip ..) ((flipFlip ..).mul_right (flipLow ..))

theorem localLeaf [Venue.Char0] (hf:1≤f) (fit:2*f*(m*q)+2*r*m≤a):Local a m (finalLeaf m q f r):=
  ((Slot.garnish f q).localAt hf (by omega)).mul (localRest fit)

theorem apartLeaf [Venue.Char0] (hf:1≤f) (z:Slot f q x):Apart m x (finalLeaf m q f r):=by
  intro i hi j hj ne
  exact (z.apart (m:=m) (Slot.garnish f q) hf i hi j hj ne).mul_right
    (allRest hf z hi r j).symm
theorem phaseQuiet (hf:1≤f) (q i:Nat):
    Commute (chunksOp f q i) (parityLow f q i):=
  Slot.tests (f:=f) (i:=i) (fun _ _=>(acrossComm fun _ _=>flagLow hf _ _).symm)
    (Nat.le_refl q) (fun n=>(-1:σ.K)^n)

variable [Venue.Char0]
theorem forwardLeaf (hf:1≤f) (hi:i<m) (q r:Nat):
    woven f q i*finalLeaf m q f r i=finalCell m q f r i:=by
  rw [woven,finalLeaf,←mul_assoc,finishTriple hf,finalCell,(allRest hf (Slot.chunksOp f q) hi r i).eq]

theorem backwardLeaf (hf:1≤f) (hi:i<m) (q r:Nat):
    finalLeaf m q f r i*woven f q i=finalCell m q f r i:=by
  rw [finalLeaf,←(allRest hf (Slot.garnish f q) hi r i).eq,mul_assoc,woven,triple hf,
    garnish,mul_assoc,←mul_assoc (complement ..),unmask hf,(phaseQuiet hf q i).eq,←mul_assoc (parityLow ..),
    phaseInv,one_mul,finalCell]
end
end

section
open Bench Ty ShortMark
noncomputable section
variable [σ:Venue] [Venue.Char0] {a m q f:Nat}
variable {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k m q f a r W F:ι→Nat}
/- The Jordan-Wigner return directly executes the final leaf factors. -/
theorem Budget.economyFinish (b:Budget mode cl bank (fun i=>2^k i) head W)
    (v:Board (antimix mode bank head) k m q f a)
    (hk:(antimix mode bank head).FreeWord k) (hr:(antimix mode bank head).FreeWord r)
    (_hm:∀i,0<m i) (lt:∀i,r i≤f i)
    (fit:∀i,2*f i*(m i*q i)+2*r i*m i≤a i)
    (room:∀i,a i+2*m i≤k i)
    (l:∀i,m i*(2^k i*f i)≤W i)
    (main:b.Paid (fun i=>ink (a i) (m i) (zeta (f i) (q i))) F):
    b.Paid (fun i=>endProduct (m i) (q i) (f i) (r i)) (fun i=>28*F i):=by
  obtain ⟨fl,ph,ext⟩:=v.switches (cl:=cl)
  have le i:m i*2^k i≤W i:=Nat.le_trans
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (v.pos i))) (l i)
  have dv:=((b.flat fl).wrap main).congr (fun i=>mirrorF (v.pos i) (v.fit i))
  have zs:=((b.flat ph).wrap dv).congr (fun i=>mirrorJ (v.pos i) (v.fit i))
  have y:=((b.flat ext).wrap zs).congr
    (fun i=>mirrorExt ((Slot.middle (f i) (q i)).localAt (v.pos i) (v.fit i)))
  let d:=antimix mode bank head
  let e:=FreeReads.scan d m
  let c:=bank.comap (During.i (n:=m))
  let H (i:During m):(p hdr Ty.w).Cell:=(head i.i,i.j)
  let j i t:=2*f i*(m i*q i)+2*r i*t
  have u:(d.scan m).FreeWord (fun t=>j t.i t.j):=
    ((((WordIn.wc 2).mul v.hf).mul (v.hm.mul v.hq)).transfer e).add
      ((((WordIn.wc 2).mul hr).transfer e).mul (scanIndex v.hm))
  have p (t:During m):j t.i t.j+2*r t.i≤k t.i:=by
    have z:=Nat.mul_le_mul_left (2*r t.i) t.hj
    rw [Nat.mul_succ] at z
    have:=v.room t.i;have:=fit t.i;unfold j;omega
  have x:=Kpaid (cl:=cl) (bank:=c) (head:=H) (v.tools.transfer e) (hk.transfer e)
    (hr.transfer e) (v.hf.transfer e) u (fun t=>v.pos t.i) (fun t=>lt t.i) p
  have ld i:2^k i≤2^k i*f i:=Nat.le_mul_of_pos_right _ (v.pos i)
  have p:=Mark204.switches (cl:=cl) (bank:=c) (head:=H) (v.tools.transfer e)
    (v.ha.transfer e) (v.hq.transfer e) (v.hf.transfer e)
    ((scanIndex v.hm).mul (v.hq.transfer e))
    (fun t=>by have:=v.room t.i;omega) (fun t=>v.pos t.i)
    (fun t=>by
      rw [←Nat.succ_mul]
      exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ t.hj)) (v.fit t.i))
  have rr (i:During m):a i.i+i.j<k i.i:=by have:=room i.i;have:=i.hj;omega
  have size (i:During m):a i.i+m i.i+i.j<k i.i:=by have:=room i.i;have:=i.hj;omega
  have gamma:=gammaPaid (cl:=cl) (bank:=c) (head:=H) (v.tools.transfer e)
    ((v.ha.add v.hm).transfer e) (scanIndex v.hm) size
  have vc:=voidPaid (cl:=cl) (bank:=c) (head:=H) (v.tools.transfer e)
    ((v.ha.transfer e).add (scanIndex v.hm)) rr
  have fx:=GrayBank.flip_paid (cl:=cl) (bank:=c) (head:=H) (v.tools.transfer e)
    ((v.ha.transfer e).add (scanIndex v.hm)) rr
  have D:b.Paid (fun i=>oddSum (a i+m i) (m i) (fun j=>void (a i+j))) 0:=
    b.fold (x:=fun i j=>JordanWigner.generator (a i+m i) j*void (a i+j)) (U:=fun i=>2^k i)
      v.hm (fun _=>Nat.two_pow_pos _) (fun _=>Nat.le_refl _) le
      ((Bare.chain gamma vc).weaken (Dom.two _) (fun _=>Nat.le_refl _))
  have V:b.Paid (fun i=>oddSum (a i+m i) (m i)
      (fun j=>lower (a i+j)*finalLeaf (m i) (q i) (f i) (r i) j)) 0:=by
    refine b.fold (x:=fun i j=>JordanWigner.generator (a i+m i) j*
      (lower (a i+j)*finalLeaf (m i) (q i) (f i) (r i) j))
      v.hm (fun i=>Nat.le_trans (Nat.two_pow_pos _) (ld i)) ld l ?_
    have k0:=Bare.chain gamma (Bare.chain (Bare.chain vc fx) (Bare.chain (Bare.chain p.2 p.1) x))
    simp only [phaseAlong] at k0
    exact k0.weaken ⟨6,fun t=>by have:=ld t.1.i;dsimp;omega⟩ (fun _=>Nat.le_refl _)
  have h:=((((main.bracket D).bracket y).bracket main).half).congr
    (B:=fun i=>oddSum (a i+m i) (m i) (fun j=>mark (a i+j)*woven (f i) (q i) j)) (fun i=>by
      have z:=Slot.zeta (f i) (q i)
      have w:=Slot.middle (f i) (q i)
      exact wovenInk (z.localAt (v.pos i) (v.fit i)) (w.localAt (v.pos i) (v.fit i))
        (z.apart z (v.pos i)) (z.apart w (v.pos i)))
  have done:=(h.chain V).joint (V.chain h)
  refine (done.congr (B:=fun i=>endProduct (m i) (q i) (f i) (r i)) ?_).fee (fun _=>by simp;omega)
  intro i
  have hf:=v.pos i
  have z:=Slot.zeta (f i) (q i)
  have w:Slot (f i) (q i) (woven (f i) (q i)):=(z.mul (Slot.middle (f i) (q i))).mul z
  exact erase (w.localAt hf (v.fit i)) (localLeaf hf (fit i)) (apartLeaf hf w)
    (z:=finalCell (m i) (q i) (f i) (r i))
    (fun _ h=>forwardLeaf hf h _ _) (fun _ h=>backwardLeaf hf h _ _)
end
end
end Pro8.Mark204

