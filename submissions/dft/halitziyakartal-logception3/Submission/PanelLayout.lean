prelude
import Submission.StreamRoute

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
-- NestedConfig
/- First nested polynomial-state panel. Keep the compact inner workspace
   and use the streamed schedule there. Geometry adapted from Ambient.Pilot. -/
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
/- Inner input data and bounds shared by setup and the two physical
   relocations. The residual pairs occupy their own part of L. -/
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
-- NestedSetup


/- These are exactly the child hypotheses used by the restarted panel. -/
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
-- NestedPay
section
variable [σ:Venue] {mode:Bool} {ι:Type} {b:Bench mode ι} {k:ι→Nat} {C:ι→Panel}
  {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
/- Compute f and the sweep budget using polynomial work in k, with the
   original length 2^k paying this preparation once per panel. -/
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
/- The parity extraction is applied to every row of the single strict
   child. Its fee carries the parent socket scale exactly once. -/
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
-- Restart
variable [σ:Venue] {mode:Bool} {ι:Type} {b:Bench mode ι} {k:ι→Nat} {C:ι→Panel}
  {cl:Paint} {port:Port} {bank:Bank port ι} {u:ι→Nat} {hdr:Ty} {head:ι→hdr.Cell}
open Pro8.CounterSupport.Batch (rate128)
def cost (price:Nat→Nat) (c:Panel):=
  672*(c.M*f c+ticks c*((3+price (L c))+rate128 c.M))
/- Pay the sweep on the actual grid, including the return of its residual pairs. -/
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

