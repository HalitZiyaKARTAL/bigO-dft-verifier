prelude
import Submission.CubeRows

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
-- ChosenFive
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
-- StatusCollapse
/- Local double bracket with the matched-site selection law. -/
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
-- Lift
/- Use selected status to toggle helpers. -/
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
-- RepairPayload
/- Recover the desired XT component from the local double bracket
   and a single extra application of the helper routine. -/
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
-- LiftPaid
/- Charge the helper restoration and all precomputation. -/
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

/- The reserved coordinates cover the polynomial setup of a full
   change table even when the payload fills almost the entire cube. -/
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
-- PackedCube
/- Cost of the entire occupied cube step, including the placement and
   retrieval, a separate helper call, extraction of the scalar and lifts. -/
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
/- A single header serves the deck and reserved coordinates. -/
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
-- CubeBill
/- Local and recursive charges for one ordinary cube. Call.use
   charges each strict subcall entirely to the fee, with a common scalar budget. -/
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

/- Complete ordinary cube, including the small-width program and recursive
   calls on the branch, row, helper and reserved widths. -/
def ready (u:Nat):Prop:=44≤scale u
theorem starts:Tail ready:=by
  refine ⟨2^(11*44),fun {u} h=>?_⟩
  have p:u≠0:=Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h)
  exact (Nat.le_div_iff_mul_le (by decide:0<11)).mpr ((Nat.le_log2 p).mpr h)
theorem wide (u:Nat):2^u≤bill u:=Nat.le_mul_of_pos_right _ (Nat.pow_pos (grade_pos _))

open Dot.Weave
variable [σ:Venue] {mode:Bool} {cl:Paint}

/- A one-job specialization of the existing tagged recursion. The tag is
   constant, and every cube width is legal, including zero. -/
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
-- Meter128
/- Reprice the exterior driver and both marked branches using the
   seven-digit cube. -/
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
-- MeterBudget

variable {m f k t j x s:Nat}
/- A concrete common envelope. The number of recursive calls is
   accounted for separately from ordinary work. -/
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
-- AmbientPilot
def L (c:Pro8.Label.Panel):=32*c.M*c.b
end Pro9.B10.Q64.Fixed.Ambient.Pilot

section
open OAI.PowerSaving.RAM Bench Ty
open Pro8.JointSelector Pro8.JordanTape
namespace Pro8.CounterSupport.Batch.Drive
-- Cubes
variable [σ:Venue] [Venue.Char0]
theorem signed (mode:Bool) (cl:Paint):
    Can mode (fun i:Nat×Line=>2^i.1) (Ty.p Ty.w (TapeTy cl)) (TapeTy cl)
      (fun i=>(i.1,Tape.tab (2^i.1) i.2))
      (fun i=>Tape.tab (2^i.1) (Orbit.standard i.1 i.2)) (fun i=>2^i.1*len i.1^129):=
  Pro9.B10.Q64.CubePrice.liftPoly 128 (ordinary mode cl)
end Pro8.CounterSupport.Batch.Drive
end
