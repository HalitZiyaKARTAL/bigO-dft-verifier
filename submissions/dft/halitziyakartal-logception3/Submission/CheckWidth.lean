prelude
import Submission.MatchedChart

open OAI.PowerSaving hiding Line
universe u

set_option maxHeartbeats 3200000
section
open Pro8.ListCode64
namespace Pro9.B10.Q64
def fixedPower (d k:Nat):=k*Y k^2*Y (Y k)^d
end Pro9.B10.Q64
end

section
open OAI.PowerSaving.RAM.SumRing
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
namespace Pro8.Label.Panel
open Pro8 JointSelector Bare Shear JordanProduct Resolver DigitArith Motion Path
section
open Nat (le_refl le_add_right)
open Pro8.JordanWigner (generator square skew)
open Nat (lt_of_lt_of_le pow_le_pow_right)
open Pro8.WeightedAdjacency renaming flip → tog
variable [σ:Venue] {e n j a l r:Nat} {W:Nat→Nat→Nat}

theorem upperBend (bound:∀y,y<2^a→∀i,i<n→W y i<2^l)
    (low:l+a≤e)(hj:j<n){k:Nat}(hk:k<n):
    let B:=pull (castWire (e+r+n) n a l W)
    B*(generator e (r+j)*generator e (r+n+k))*B=
    generator e (r+j)*generator e (r+n+k)*pull (exchange a l W k):=by
  let m:=e+r
  have keep (c x:Nat)(h:l≤c):castWire (m+n) n a l W x/2^c=x/2^c:=by
    rw [castWire,Nat.xor_div_two_pow,Nat.div_eq_of_lt
      (lt_of_lt_of_le (Hinge.combL (bound _ (field_lt ..)) _) (pow_le_pow_right (by decide) h)),Nat.xor_zero]
  have em:l+a≤m:=low.via (le_add_right ..)
  dsimp only
  refine Op.point fun x t=>?_
  change generator e (r+j) (generator e (r+n+k) (fun i=>x (castWire (m+n) n a l W i)))
    (castWire (m+n) n a l W t) =
    generator e (r+j) (generator e (r+n+k) (fun i=>x (exchange a l W k i))) t
  simp only [JordanWigner.apply,JordanWigner.shift,keep _ _ (by omega:l≤e)]
  congr 4
  have fl (x:Nat):field a l (tog x (m+j))=field a l x:=by rw [as_update,low_field a em]
  have fr (x:Nat):field n (m+n) (tog x (m+j))=field n (m+n) x:=by
    rw [as_update,change_other (Nat.pow_lt_pow_right (by decide) hj) (Or.inl (le_refl _))]
  have stay (d c:Nat)(h:l≤c):field d c (castWire (m+n) n a l W t)=field d c t:=by
    rw [field,keep c t h,field]
  rw [←Nat.add_assoc e r j,←Nat.add_assoc e (r+n) k,←Nat.add_assoc e r n,
    show e+r=m from rfl,castWire,
    as_update _ (m+n),low_field a (em.via (le_add_right m n)),←as_update _ (m+n),change hk,fr,fl,
    stay _ l (le_refl _),stay _ (m+n) (by omega),toggle,ite_eq_left hk,Motion.exchange,
    as_update _ (m+n),as_update _ (m+n),low_field a (em.via (le_add_right m n)),fl,castWire]
  unfold WeightedAdjacency.flip update
  generalize Motion.pulse _ _ _ = y
  rw [show t ^^^ y ^^^ 2^(m+j) ^^^ (2^k*2^(m+n)) ^^^ (y ^^^ W (field a l t) k) =
    t ^^^ 2^(m+j) ^^^ (2^k*2^(m+n)) ^^^ W (field a l t) k ^^^ (y ^^^ y) from by
      ac0]
  simp
variable [Venue.Char0] {c:Panel} {m:Nat}
noncomputable def fired (e b n:Nat) (X:Op):=pulseAd e (b+n) n (pulseAd e b n X)
noncomputable def meshSeed (e b n:Nat) (L:Gains):=mark (e+b) n (e+b+n) (thread n L)
theorem firedMesh (e b n:Nat) (L:Gains):fired e b n (meshSeed e b n L)=mesh e b n L:=by
 rw [fired,meshSeed,weighed_ad (le_refl _),Motion.loom]

end

section
open MixedLifts
variable [σ:Venue] {ι:Type u} {mode:Bool} {cl:Paint} {r:Port} {bank:Bank r ι}
 {hdr:Ty} {head:ι→hdr.Cell} {K F M sf U V T N B R W:ι→Nat} {X:ι→Op} {C:ι→Panel}
theorem firePaid (g:Ready (antimix mode bank head) K F)
 (e:(antimix mode bank head).FreeWord M)
 (b:(antimix mode bank head).FreeWord B)
 (n:(antimix mode bank head).FreeWord N)
 (fit:∀i,M i+B i+N i+N i≤K i)
 (signed:CliffordCNOT.Signed mode cl bank N (fun i _=>sf i))
 (seed:Executes mode cl bank (fun i=>2^K i) head X U 0):
 Executes mode cl bank (fun i=>2^K i) head (fun i=>fired (M i) (B i) (N i) (X i))
   (fun i=>24*2^K i+4*U i) (fun i=>6*(Slab.rows (K i) (N i)*sf i)):=by
 have pg:PathPaid.Page mode cl bank head (fun i=>2^K i) X 0 U 0:=by
   refine ⟨hdr,head,Can.id,?_⟩
   simpa only [Nat.zero_add] using seed.header (hdr:=Ty.p hdr hdr) (head:=fun i=>(head i,head i)) (U:=fun _=>0) Can.first
 have f:=Motion.pulse_paid g e n b (fun i=>by have:=fit i;omega) signed pg
 have z:=Motion.pulse_paid g e n (b.add n) (fun i=>by rw [←Nat.add_assoc];exact fit i) signed f
 exact z.emit.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)

def allWork (v m x y:Nat):=5*(4*x+3*y+3*v+4)+8*Shuttle.meter v m+8*v
end

end Pro8.Label.Panel
end

section
open Nat (le_trans mul_le_mul_left mul_le_mul_right pow_le_pow_right two_pow_pos)
open Pro8 Pro8.Label Pro8.ListCode64
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Modulus
namespace Pro9.B10.Q64.SquarePanel

namespace LowBall
variable {q a d j B s:Nat}

private theorem up (h:2*(j+1)+d≤q) :
 Modulus.triangle q j * (q+d) ≤ Modulus.triangle q (j+1) * q := by
 apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
 rw [Nat.mul_right_comm _ q _,(pascal q j).2,Nat.mul_assoc,Nat.mul_assoc]
 apply mul_le_mul_left
 have x : d*j.succ ≤ d*q:=mul_le_mul_left d (by omega)
 have y : (2*(j+1)+d)*q≤q*q:=mul_le_mul_right q h
 have z : (q-j)*q+j*q=q*q:=by rw [←Nat.add_mul,Nat.sub_add_cancel (by omega)]
 rw [Nat.add_mul,Nat.mul_comm q (j+1),Nat.succ_mul j q];rw [Nat.add_mul,Nat.mul_assoc,Nat.succ_mul j q] at y;
 omega

private theorem block (hq:0<q) (p:2*(j+B)+d≤q) :
 Modulus.triangle q j * (q+B*d) ≤ Modulus.triangle q (j+B) * q := by
 induction B with
 | zero=>simp
 | succ B ih=>
   have z:=ih (by omega)
   have y:=up (j:=j+B) (d:=d) (q:=q) (by omega)
   have x:Modulus.triangle q j≤Modulus.triangle q (j+B):=
     Nat.le_of_mul_le_mul_right (le_trans (mul_le_mul_left _ (Nat.le_add_right q _)) z) hq
   rw [Nat.succ_mul,Nat.add_succ,←Nat.add_assoc,Nat.mul_add _ (q+B*d)]
   apply le_trans (Nat.add_le_add z (mul_le_mul_right _ x))
   rw [←Nat.mul_add]
   exact y

private theorem shifted (hq:0<q) (p:2*(j+s*B)+d≤q) (hB:q≤B*d) :
 Modulus.triangle q j * 2^s ≤ Modulus.triangle q (j+s*B) := by
 induction s with
 | zero=>simp
 | succ s ih=>
   rw [Nat.succ_mul s B,←Nat.add_assoc] at p ⊢
   rw [Nat.pow_succ,←Nat.mul_assoc]
   apply le_trans (mul_le_mul_right _ (ih (by omega)))
   apply Nat.le_of_mul_le_mul_right _ hq
   rw [Nat.mul_assoc,Nat.two_mul]
   exact le_trans (mul_le_mul_left _ (Nat.add_le_add_left hB _)) (block hq p)

def ball (q a:Nat):=Bill.total (fun x=>if Halo.wt q x≤a then 1 else 0) (2^q)

private theorem layer (q j:Nat) :
 Bill.total (fun x=>if Halo.wt q x=j then 1 else 0) (2^q) = Modulus.triangle q j := by
 induction q generalizing j with
 | zero =>
   cases j with
   | zero=>rw [triangle_zero];rfl
   | succ j=>rw [triangle_above (Nat.succ_pos j)];rfl
 | succ q ih=>
   have split (f:Nat→Nat) : Bill.total f (2^(q+1))=Bill.total f (2^q)+
       Bill.total (fun x=>f (2^q+x)) (2^q) := by
     rw [Nat.pow_succ,Nat.mul_two]
     exact Ranges.cat _ _ _
   rw [split]
   have wt (x:Nat) (l:x<2^q) :
     Halo.wt (q+1) x=Halo.wt q x ∧ Halo.wt (q+1) (2^q+x)=Halo.wt q x+1:=by
     have z:=Tree.count_mod (2^q+x) q q
     rw [Nat.add_mod_left,Nat.mod_eq_of_lt l,Nat.min_self] at z
     have e (u:Nat):Halo.wt (q+1) u=Halo.wt q u+(if u.testBit q then 1 else 0):=rfl
     simp only [e,Halo.wt,←z,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow l,
       Bool.not_false,Bool.false_eq_true,↓reduceIte,Nat.add_zero,and_self]
   rw [Bill.congr_total (b:=fun x=>if Halo.wt q x=j then 1 else 0)
      (fun x l=>by rw [(wt x l).1]),ih]
   cases j with
   | zero =>
     rw [Bill.congr_total (b:=fun _=>0) (fun x l=>by simp [(wt x l).2]),Bill.empty]
     simp
   | succ j =>
     rw [Bill.congr_total (b:=fun x=>if Halo.wt q x=j then 1 else 0)
       (fun x l=>by simp only [(wt x l).2,Nat.add_right_cancel_iff]),ih,(pascal q j).1]

theorem sumBall (q a:Nat) : ball q a=Bill.total (Modulus.triangle q) (a+1) := by
 induction a with
 | zero=>rw [Bill.Prefix.step,Bill.Prefix.start,Nat.zero_add];simpa [ball] using layer q 0
 | succ a ih=>
   rw [Bill.Prefix.step,←ih,←layer,ball,ball,←Bill.add_total]
   refine Bill.congr_total fun x _=>?_
   split <;> split <;> split <;> omega

private theorem bound (q a:Nat) : Bill.total (Modulus.triangle q) (a+1)≤2^q := by
 rw [←sumBall,ball]
 apply le_trans _ (show Bill.total (fun _=>1) (2^q)≤2^q by rw [Bill.constant,Nat.mul_one];exact Nat.le_refl _)
 exact Bill.total_le fun _ _=>by split <;>omega

theorem thinning (hq:0<q) (hd:0<d) (ha:2*(a+d)≤q) (h:4*s*q≤d^2):
 ball q a*2^s≤2^q := by
 let B:=q/d+1
 have hB:q≤B*d:=by
   have z:=Nat.mod_add_div q d
   have t:=Nat.mod_lt q hd
   unfold B;rw [Nat.add_mul,Nat.mul_comm _ d,Nat.one_mul];omega
 have b:B*d≤2*q:=by
   have z:=Nat.mod_add_div q d
   unfold B;rw [Nat.add_mul,Nat.mul_comm _ d,Nat.one_mul];omega
 have fit:2*(s*B)≤d:=by
   apply Nat.le_of_mul_le_mul_right _ hd
   rw [Nat.mul_assoc,Nat.mul_assoc]
   apply le_trans (mul_le_mul_left 2 (mul_le_mul_left s b))
   rw [show 2*(s*(2*q))=4*s*q by rw [show 4=2*2 by rfl];ac0,←Nat.pow_two]
   exact h
 rw [sumBall,←Bill.total_mul]
 apply le_trans (show _≤Bill.total (fun j=>Modulus.triangle q (s*B+j)) (a+1) from
   Bill.total_le fun j hj=>by rw [Nat.add_comm (s*B)];exact shifted hq (by omega) hB)
 have c:Bill.total (Modulus.triangle q) (s*B+(a+1))=
   Bill.total (Modulus.triangle q) (s*B)+Bill.total (fun j=>Modulus.triangle q (s*B+j)) (a+1):=
   Ranges.cat _ _ _
 have e:=bound q (s*B+a)
 rw [←Nat.add_assoc] at c
 omega

def cut (q M:Nat):=18*((q*Y M).sqrt+1)

end LowBall
end Pro9.B10.Q64.SquarePanel
end

section
open Pro8 Pro8.JointSelector Pro8.JordanTape
open OAI.PowerSaving.RAM Ty
namespace Pro9.B10.Q64.Fixed
open SquarePanel
def W (d k:Nat):=(fixedPower d k).sqrt+1
def bill (d k:Nat):=2^k*W d k

end Pro9.B10.Q64.Fixed
end

section
open Nat (le_refl le_trans mul_le_mul_left mul_le_mul_right lt_of_lt_of_le two_pow_pos
  pow_le_pow_right)
open Pro8.ListCode64
namespace Pro9.B10.Q64.CubePrice
open SquarePanel (root)
/- Asymmetric parent split. The marker child receives more bits but
   avoids the two indexed sweeps paid by the counter child. -/

structure Big (k:Nat):Prop where
  large:1000000≤root k
  cheap:16*Y k≤2^(root k/2048)

variable {k:Nat} (h:Big k)
include h

end Pro9.B10.Q64.CubePrice
end

section
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts

namespace Pro8.Mark204
section
open Bench Ty GrayBank
noncomputable section
section
variable [σ:Venue] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k n a:ι→Nat} {r s:ι→Nat→Nat}
/- A table for sums of bit products. Both indices are computed.
   The diagonal can play the role of ordinary weight
   or occupied-control times weight. -/
def lit (j x:Nat):σ.K:=if x.testBit j then 1 else 0
def meter (n:Nat) (r s:Nat→Nat) (x:Nat):σ.K:=S (fun i=>lit (r i) x*lit (s i) x) n
def clock (n:Nat) (r s:Nat→Nat):Op:=diag (meter n r s)
def lamp (j:Nat):Op:=diag (lit j)

/-- The two scalar readings of a bit share the same power and quotient. -/
theorem readings {b:Bench mode ι} {x j S:ι→Nat} (q:SpinBlock.Ready b k)
    (hx:b.WordIn S x) (hj:b.WordIn S j) (le:∀i,j i≤k i):
    b.PolyMoves S sc (fun i=>lit (j i) (x i)) ∧
    b.PolyMoves S sc (fun i=>sign (j i) (x i)):=by
  have v:=bitValue (hx.div (q.power hj le))
  have o:b.PolyMoves S sc (fun _=>1):=Can.one
  have z:b.PolyMoves S sc (fun _=>0):=Can.zero
  refine ⟨(v.dry.branch z o).congr ?_,(v.dry.branch o o.neg).congr ?_⟩
  · intro i;unfold lit;cases (x i).testBit (j i) <;> simp
  intro i;unfold sign;cases (x i).testBit (j i) <;> simp

theorem litNow {b:Bench mode ι} {x j:ι→Nat} (q:SpinBlock.Ready b k)
    (hx:b.FreeWord x) (hj:b.FreeWord j) (le:∀i,j i≤k i):
    b.Now sc (fun i=>lit (j i) (x i)):=by
  obtain ⟨_,h⟩:=(readings q hx hj le).1
  exact Can.weaken h (Dom.const _ _)

/- The occupied clock is a sum over pairs of bits. The sign of one
   selected list is a product. Both use the same table layout. -/
theorem readingsPaid (q:SpinBlock.Ready (antimix mode bank head) k)
    (ha:(antimix mode bank head).FreeWord a)
    (hn:(antimix mode bank head).FreeWord n)
    (bound:∀i,n i≤k i)
    (room:∀i,a i≤k i-k i/4)
    (hr:((antimix mode bank head).scan n).WordIn (fun i=>k i.i) (fun i=>r i.i i.j))
    (hs:((antimix mode bank head).scan n).WordIn (fun i=>k i.i) (fun i=>s i.i i.j))
    (ok:∀i j,j<n i→r i j<a i ∧ s i j<a i):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>clock (n i) (r i) (s i)) (fun i=>2^k i) 0 ∧
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>diag (fun x=>P (fun j=>sign (r i j) x) (n i))) (fun i=>2^k i) 0:=by
  let b:=antimix mode bank head
  let f i:=meter (n i) (r i) (s i)
  let T i:=2^a i
  have fit (i:ι):a i≤k i:=Nat.le_trans (room _) (Nat.sub_le ..)
  have count:b.FreeWord T:=q.power ha fit
  let E:=FreeReads.scan b T
  let F:=FreeReads.scan (b.scan T) (fun i=>n i.i)
  let Y:=F.next E
  let L:=FreeReads.select (n:=n) (f:=fun i:During (fun i:During T=>n i.i)=>⟨i.i.i,i.j,i.hj⟩) Y Can.second
  have xr:=readings (q.transfer Y) ((scanIndex (count.grain k)).transfer F) (hr.transfer L)
    (fun i=>Nat.le_trans (Nat.le_of_lt (ok _ _ i.hj).1) (fit _))
  have xs:=readings (q.transfer Y) ((scanIndex (count.grain k)).transfer F) (hs.transfer L)
    (fun i=>Nat.le_trans (Nat.le_of_lt (ok _ _ i.hj).2) (fit _))
  have row:(b.scan T).PolyMoves (fun i=>k i.i) sc (fun i=>f i.i i.j):=
    sumScalar (cl:=.scalar) ((hn.grain k).transfer E)
      (((Small.self k).mono bound).reindex During.i)
      (fun i j=>lit (r i.i j) i.j*lit (s i.i j) i.j) (xr.1.mul xs.1)
  let V i x:=P (fun j=>sign (r i j) x) (n i)
  have prod:(b.scan T).PolyMoves (fun i=>k i.i) sc (fun i=>V i.i i.j):=
    prodScalar ((hn.grain k).transfer E) (((Small.self k).mono bound).reindex During.i)
      (fun i j=>sign (r i.i j) i.j) xr.2
  have pay:=table_paid (cl:=cl) q (.wc 0) ha
    (fun i=>by rw [Nat.zero_add];exact fit _) room
  refine ⟨CubeReturn.sameTape (pay f row) ?_,CubeReturn.sameTape (pay V prod) ?_⟩
  · intro i u t _
    simp only [clock,diag_apply,f,meter]
    refine congrArg (fun b=>b*u t) (S_congr fun j hj=>?_)
    simp [lit,Slab.col,Nat.testBit_mod_two_pow,(ok i j hj).1,(ok i j hj).2]
  intro i x t _
  rw [diag_apply,diag_apply]
  refine congrArg (fun b=>b*x t) (P_congr fun j hj=>?_)
  simp [sign,Slab.col,Nat.testBit_mod_two_pow,(ok i j hj).1]

end

section
variable [σ:Venue] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k m f A U F:ι→Nat}
theorem halfM [Venue.Char0] {b:Bench mode ι}:b.Now sc (fun _=>(2:σ.K)⁻¹):=by
  rw [ofNat_eq_natCast 2]
  exact (Can.natC 2).inv fun _=>cast_nz.mpr (by decide)

theorem parityPaid (q:SpinBlock.Ready (antimix mode bank head) k)
    (hf:(antimix mode bank head).FreeWord f) (ha:(antimix mode bank head).FreeWord A)
    (pos:∀i,1≤f i) (bound:∀i,2*f i*A i≤k i-k i/4)
    (x:Executes mode cl bank (fun i=>2^k i) head (fun i=>Bare.T (m i) (f i)) U F):
    Executes mode cl bank (fun i=>2^k i) head (fun i=>filtered (m i) (f i) (A i))
      (fun i=>2*U i+3*2^k i) (fun i=>2*F i):=by
  have cap (i:ι):A i≤k i:=Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide:0<2) (pos i)))
    (Nat.le_trans (bound i) (Nat.sub_le ..))
  have ok (i:ι)(j:Nat)(hj:j<A i):spare (f i) j<2*f i*A i:=by
    have:=Tree.block_fit (f:=f i) hj
    have:=pos i
    unfold spare
    omega
  let E:=FreeReads.scan (antimix mode bank head) A
  have g:=hf.transfer E
  let r i:=spare (f i)
  have read:=((((WordIn.wc 2).mul g).mul (scanIndex ha)).add g).add (g.sub (.wc 1))
  have y:=(readingsPaid (cl:=cl) (r:=r) (s:=r) q (((WordIn.wc 2).mul hf).mul ha) ha
    cap bound (read.grain _) (read.grain _) (fun i j h=>⟨ok i j h,ok i j h⟩)).2
  exact (PathPaid.plus q.hw x (CodedOrbit.compose (CodedOrbit.compose y x) y)).mono
    (fun _=>by dsimp;omega) (fun _=>by dsimp;simp;omega)
end

end

section
open Pro8.Binary (cube cube_paid)
noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k n a N U V F G:ι→Nat} {A B:ι→Op}
def mark (j:Nat) := lamp j*Match.flip j

theorem lampSq (i:Nat):lamp i*lamp i=lamp i:=by
  refine Op.point fun v t=>?_
  simp only [Op.mul_apply,lamp,diag_apply,lit]
  split <;>simp only [zero_mul,one_mul]

def void (j:Nat):Op:=1-lamp j
def lower (j:Nat):Op:=void j*Match.flip j
def refl (j:Nat):Op:=void j-lamp j

omit σ in
theorem opZero {R:Type} [Lean.Grind.Ring R] (x:R):x-0=x:=(apart (add_zero x)).symm

theorem litVoid (i:Nat):lamp i*void i=0 ∧ void i*lamp i=0:=by
  rw [void,Op.mul_sub,Op.sub_mul,lampSq,one_mul,mul_one,diagonal]
  exact ⟨rfl,rfl⟩

theorem voidSq (i:Nat):void i*void i=void i:=by
  change (1-lamp i)*void i=_
  rw [Op.sub_mul,one_mul,(litVoid _).1,opZero]

theorem litPlus (i:Nat):lamp i+void i=1:=(add_comm ..).trans (minus_plus ..)

theorem flipLamp (i:Nat):Match.flip i*lamp i=void i*Match.flip i:=by
  refine Op.point fun v t=>?_
  let y:=WeightedAdjacency.flip t i
  have e:y.testBit i= !(t.testBit i):=by simp [y,WeightedAdjacency.flip]
  change lit i y*v y=v y-lit i t*v y
  rw [lit,lit,e]
  cases t.testBit i <;> simp [zero_mul,one_mul,diagonal,opZero]

theorem project [Venue.Char0] (j:Nat):
    (2:σ.K)⁻¹ • (Match.flip j + Path.ad (lamp j) (Match.flip j))=mark j:=by
  have h (x y:Op):x+(y-(x-y))=y+y:=by
    rw [sub_eq_add_neg y,oppminus,add_comm x,add_assoc,minus_plus]
  rw [Path.ad,flipLamp,void,Op.sub_mul,one_mul,h,←Op.dbl,←Op.smul_mul_smul,
    inv_mul_cancel two_ne_zero,Op.smul_one];rfl

/- The same skew sum drives the helper rotation and the marked shear. -/
theorem shearPaid [Venue.Char0] (q:SpinBlock.Ready (antimix mode bank head) k)
    (ha:(antimix mode bank head).FreeWord a) (hn:(antimix mode bank head).FreeWord n)
    (fit:∀i,a i+n i≤k i) (room:∀i,n i≤k i-k i/4)
    (child:Child mode cl bank n U F):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>S (fun j=>mark (a i+j)) (n i))
      (fun i=>9*2^k i+2*(Slab.rows (k i) (n i)*U i))
      (fun i=>2*(Slab.rows (k i) (n i)*F i)):=by
  have x:=cube_paid q ha hn fit child
  have t:=Binary.aimPaid q ha hn fit room child
  have eq (j:Nat):Binary.pivot j=Path.ad (lamp j) (Match.flip j):=by
    refine Op.point fun f x=>?_
    have e:(WeightedAdjacency.flip x j).testBit j= !(x.testBit j):=by simp [WeightedAdjacency.flip]
    cases u:x.testBit j <;>
      simp [Binary.pivot,CubeReturn.Z,Path.ad,lamp,Match.flip,Bare.pull,diag_apply,
        lit,e,u,one_mul,zero_mul,neg_mul,sub_eq_add_neg,Lean.Grind.AddCommGroup.neg_zero,plus_zero,add_zero]
  have p:=MarkerBits.halves q.hw x t
  simp only [Binary.pivots] at p
  simp only [cube,←S_add,←Op.sum_smul,eq,project] at p
  exact p.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)



end
end

end

section
open Shear
section
open WeightedAdjacency (same_bit)
noncomputable section
variable [σ:Venue] {f h i j a n q m:Nat}
/- Assemble the actual occupied slots of the clock-free marked sweep.
   The two unused bits of each f-pair are the flag and its spectator.
   The exterior has one distinct occupied bit per slot. -/
def flag (f i:Nat):Nat:=2*f*i+f-1
def up (f i:Nat):Op:=lamp (flag f i)*hit f i
def sector (f q i:Nat):Op:=S (fun j=>up f (i*q+j)) q
def machine (a f q i:Nat):Op:=lamp (a+i)*sector f q i

theorem lampLamp (i j:Nat):Commute (lamp i) (lamp j):=by
  refine Op.point fun v t=>?_
  simp only [Op.mul_apply,lamp,diag_apply,mul_left_comm]

theorem lampFlip (ne:i≠j):Commute (lamp i) (Match.flip j):=by
  refine Op.point fun v t=>?_
  change lit i t*v (WeightedAdjacency.flip t j)=lit i (WeightedAdjacency.flip t j)*v (WeightedAdjacency.flip t j)
  rw [lit,lit,WeightedAdjacency.same_bit t ne.symm]

theorem pairCommutes {A X B:Op} (x:Commute A X) (y:Commute A B):
    Commute A ((2:σ.K)⁻¹ • ((1:Op)+X+B-X*B)):=by
  rw [Commute,Op.mul_smul,Op.smul_mul,Op.mul_sub,Op.sub_mul,left_distrib,left_distrib,
    right_distrib,right_distrib,mul_one,one_mul,x.eq,y.eq,(x.mul_right y).eq]

theorem sliceComm {A:Op} (p:∀j<n,Commute A (Match.flip (h+j)) ∧ Commute A (Match.flip (h+f+j))):
    Commute A (slice f h n):=by
  induction n with
  | zero=>rw [sliceZero];exact .one_right _
  | succ n ih=>
    obtain ⟨x,y⟩:=p n (by omega)
    rw [sliceStep]
    exact (pairCommutes x y).mul_right (ih fun j hj=>p j (by omega))

theorem KComm [Venue.Char0] {A:Op} {r:Nat} (p:∀j,i≤j→j<i+2*r→Commute A (Match.flip j)):Commute A (K r i):=by
  rw [←sliceK]
  exact sliceComm (n:=r) (h:=i) (f:=r) fun _ _=>⟨p _ (by omega) (by omega),p _ (by omega) (by omega)⟩

theorem flagLow (hf:1≤f) (i j:Nat):Commute (lamp (flag f i)) (low f (2*f*j)):=by
  unfold low
  refine sliceComm fun n hn=>⟨lampFlip ?_,lampFlip ?_⟩ <;>
    unfold flag <;>by_cases e:i=j
  all_goals first| (rw [e];omega) | (have:=Match.block_gap e f;omega)

theorem flagFlip (hf:1≤f) (ne:i≠j):Commute (lamp (flag f i)) (Match.flip (flag f j)):=by
  have :=Match.block_gap ne f
  exact lampFlip (by unfold flag;omega)

theorem flagHit (hf:1≤f) (ne:i≠j):Commute (lamp (flag f i)) (hit f j):=
  (flagFlip hf ne).mul_right (flagLow hf i j)

theorem flipFlip (i j:Nat):Commute (Match.flip i) (Match.flip j):=by
  refine Op.point fun z t=>?_
  change z (WeightedAdjacency.flip (WeightedAdjacency.flip t i) j)=z (WeightedAdjacency.flip (WeightedAdjacency.flip t j) i)
  rw [WeightedAdjacency.flip,WeightedAdjacency.flip,WeightedAdjacency.flip,WeightedAdjacency.flip,Nat.xor_assoc,Nat.xor_assoc,Nat.xor_comm (2^i)]

theorem flipSlice (j f h n:Nat):Commute (Match.flip j) (slice f h n):=
  sliceComm fun _ _=>⟨flipFlip ..,flipFlip ..⟩

theorem flipLow (i f h:Nat):Commute (Match.flip i) (low f h):=flipSlice i f h (f-1)

theorem hitHit (f i j:Nat):Commute (hit f i) (hit f j):=
  ((flipFlip ..).mul_right (flipLow ..)).mul_left
    ((flipLow ..).symm.mul_right (sliceComm (n:=f-1) (h:=2*f*j) (f:=f)
      fun _ _=>⟨(flipLow ..).symm,(flipLow ..).symm⟩))

theorem exteriorLow (lo:2*f*j+2*f≤a) (i:Nat):Commute (lamp (a+i)) (low f (2*f*j)):=by
  unfold low
  exact sliceComm fun _ _=>⟨lampFlip (by omega),lampFlip (by omega)⟩

theorem exteriorHit (hf:1≤f) (hj:j<m*q) (fit:2*f*(m*q)≤a) (i:Nat):
    Commute (lamp (a+i)) (hit f j):=by
  have lo:2*f*j+2*f≤a:=(Tree.block_fit hj).via fit
  exact (lampFlip (by omega)).mul_right (exteriorLow lo i)

theorem raising {X:Op} (p:X*lamp i=void i*X):
    lamp i*(lamp i*X)=lamp i*X ∧ lamp i*X*lamp i=0:=by
  rw [←mul_assoc,lampSq,mul_assoc,p,←mul_assoc,(litVoid _).1,zero_mul]
  exact ⟨rfl,rfl⟩

theorem lampMark (j:Nat):lamp j*mark j=mark j ∧ mark j*lamp j=0:=raising (flipLamp j)

end
end

noncomputable section
variable [σ:Venue]
theorem flipInv (i:Nat) : Match.flip i * Match.flip i=1:=by
  refine Op.point fun x t=>?_
  exact congrArg x (by simp [WeightedAdjacency.flip,Nat.xor_assoc])

theorem pairedInv {x y:Op} (c:Commute x y) (u:x*x=1) (v:y*y=1):x*y*(x*y)=1:=by
  rw [mul_assoc,←mul_assoc y,←c.eq,mul_assoc x y,v,mul_one,u]

theorem hitInv [Venue.Char0] (f i:Nat):hit f i*hit f i=1:=by
  unfold hit
  apply pairedInv (flipLow ..) (flipInv _)
  exact sliceInv f (2*f*i) (f-1)
end

end

noncomputable section
variable [σ:Venue] {f h i j a n q m:Nat}
/- The aggregate diagonal reads an occupied exterior times the weight of
   its own flags. Two differences isolate the raising direction. -/
theorem clockTwo (n:Nat) (r s:Nat→Nat):clock n r s=S (fun i=>lamp (r i)*lamp (s i)) n:=by
  refine Op.point fun v t=>?_
  rw [clock,diag_apply,meter,S_mul,Op.sum_apply]
  exact S_congr fun i _=>mul_assoc _ _ _

theorem doubleLamp (i:Nat):
    Path.ad (lamp i) (Path.ad (lamp i) (Match.flip i))=Match.flip i:=by
  rw [Path.ad,Path.ad,Op.mul_sub,Op.sub_mul,←mul_assoc,lampSq,mul_assoc _ _ (lamp i),
    flipLamp,←mul_assoc,(litVoid _).1,zero_mul,opZero,mul_assoc,flipLamp,
    ←mul_assoc,voidSq,zero_sub,sub_eq_add_neg,opp,←right_distrib,litPlus,one_mul]

theorem atFlag {X:Op} (hj:j<m*q) (out:∀i,Commute (lamp (a+i)) X)
    (other:∀i,i≠j→Commute (lamp (flag f i)) X):
    Path.ad (clock (m*q) (fun i=>a+i/q) (flag f)) X =
      lamp (a+j/q)*Path.ad (lamp (flag f j)) X:=by
  rw [clockTwo,Path.ad,S_mul,S_lmul,←S_sub,S_pick hj]
  · rw [mul_assoc,←mul_assoc X,←(out _).eq,mul_assoc,←Op.mul_sub];rfl
  intro i _ ne
  rw [((out (i/q)).mul_left (other _ ne)).eq,diagonal]

theorem secondDiff (hf:1≤f) (hj:j<m*q) (fit:2*f*(m*q)≤a):
    let C:=clock (m*q) (fun i=>a+i/q) (flag f)
    Path.ad C (Path.ad C (hit f j))=lamp (a+j/q)*hit f j:=by
  intro C
  have c:Commute C (lamp (a+j/q)):=Op.point fun _ _=>mul_left_comm ..
  have ext:=exteriorHit hf hj fit
  have next {b:Nat} (e:Commute (lamp b) (hit f j)):
      Commute (lamp b) (Path.ad (lamp (flag f j)) (hit f j)):=
    ((lampLamp ..).mul_right e).sub_right (e.mul_right (lampLamp ..))
  rw [atFlag hj ext (fun _ ne=>flagHit hf ne),Label.ad_l c,atFlag hj (fun i=>next (ext i))
    (fun _ ne=>next (flagHit hf ne)),←mul_assoc,lampSq,hit,
    Label.ad_r (flagLow hf _ _),Label.ad_r (flagLow hf _ _),flag,doubleLamp]
theorem adSum (A:Op) (x:Nat→Op) (n:Nat):Path.ad A (S x n)=S (fun i=>Path.ad A (x i)) n:=
  Path.jaw_sum A A x n

private theorem signsInv (f A:Nat):Y f A*Y f A=1:=by
  refine Op.point fun v t=>?_
  rw [Y,Op.mul_apply,diag_apply,diag_apply,←mul_assoc,←P_mul,Op.one_apply]
  suffices P (fun i=>sign (spare f i) t*sign (spare f i) t) A=(1:σ.K) by rw [this,one_mul]
  exact (P_congr fun i _=>show sign (spare f i) t*sign (spare f i) t=1 by
    unfold sign;split<;>simp [neg_mul,mul_neg,one_mul,opp]).trans (P_one _)

private theorem quietY {A x:Nat} (ne:∀i,x≠spare f i):Commute (Y f A) (Match.flip x):=by
  refine Op.point fun v t=>?_
  simp only [Y,Match.flip,Bare.pull,Op.mul_apply,diag_apply]
  exact congrArg (fun z=>z*v (WeightedAdjacency.flip t x))
    (P_congr fun i _=>by rw [sign,sign,WeightedAdjacency.same_bit t (ne i)])

private theorem highY {A:Nat} (hf:1≤f) (hj:j<A):
    Y f A*Match.flip (spare f j)*Y f A= - Match.flip (spare f j):=by
  refine Op.point fun v t=>?_
  let r:=WeightedAdjacency.flip t (spare f j)
  change P (fun i=>sign (spare f i) t) A*(P (fun i=>sign (spare f i) r) A*v r)= -(v r)
  rw [←mul_assoc,←P_mul]
  suffices P (fun i=>sign (spare f i) t*sign (spare f i) r) A=(-1:σ.K) by
    rw [this,neg_mul,one_mul]
  refine Eq.trans ?_ ((P_delta (fun _=>(-1:σ.K)) j A).trans (ite_eq_left hj))
  refine P_congr fun i _=>?_
  by_cases h:i=j
  · subst i
    simp only [sign,r,WeightedAdjacency.flip,Nat.testBit_xor,Nat.testBit_two_pow,
      ite_true]
    cases t.testBit (spare f j) <;>simp [mul_one,one_mul]
  have:=Match.block_gap h f
  unfold r
  rw [ite_eq_right h,sign,sign,WeightedAdjacency.same_bit t (by unfold spare;omega:spare f j≠spare f i)]
  split <;>simp [neg_mul,mul_neg,one_mul,opp]

private theorem combineMask [Venue.Char0] {H X B L:Op} (inv:H*H=1)
    (x:Commute H X) (z:H*B*H= -B) (l:Commute H L):
    let V:=((2:σ.K)⁻¹ • ((1:Op)+X+B-X*B))*L
    V+H*V*H=L+X*L:=by
  have hit:H*(1+X)*H=1+X:=by
    rw [left_distrib,right_distrib,mul_one,inv,x.eq,mul_assoc,inv,mul_one]
  have rest:H*(B-X*B)*H= -(B-X*B):=by
    rw [Op.mul_sub,Op.sub_mul,←mul_assoc H X,x.eq,mul_assoc X H B,mul_assoc X (H*B),z,
      mul_neg,sub_eq_add_neg,opp,oppminus,sub_eq_add_neg,add_comm]
  dsimp only
  rw [←mul_assoc H _ L,mul_assoc _ L,←l.eq,←mul_assoc _ H L,←right_distrib,
    Op.mul_smul,Op.smul_mul,←show ∀(a:σ.K)(x y:Op),a • (x+y)=a • x+a • y from
      fun _ _ _=>Op.point fun _ _=>left_distrib ..,
    show (1:Op)+X+B-X*B=1+X+(B-X*B) by rw [sub_eq_add_neg,sub_eq_add_neg,add_assoc (1+X)],
    left_distrib H,right_distrib _ _ H,hit,rest,rotate,←sub_eq_add_neg,diagonal,add_zero,
    ←Op.dbl,←Op.smul_mul_smul,inv_mul_cancel two_ne_zero,Op.smul_one,right_distrib,one_mul]

private theorem active [Venue.Char0] {A:Nat} (hf:1≤f) (hj:j<A):
    let V:=K f (2*f*j)
    V+Y f A*V*Y f A=low f (2*f*j)+hit f j:=by
  have p {u:Nat} (lo:2*f*j≤u) (hi:u<spare f j):Commute (Y f A) (Match.flip u):=by
    refine quietY fun i=>?_
    by_cases e:i=j
    · rw [e];omega
    have:=Match.block_gap e f
    unfold spare at *
    omega
  have l:Commute (Y f A) (low f (2*f*j)):=by
    unfold low
    exact sliceComm fun _ _=>⟨p (by omega) (by unfold spare;omega),p (by omega) (by unfold spare;omega)⟩
  have step:=sliceStep f (2*f*j) (f-1)
  rw [Nat.sub_add_cancel hf] at step
  rw [←sliceK]
  rw [step,hit,show 2*f*j+f-1=2*f*j+(f-1) by omega]
  exact combineMask (signsInv f A) (p (by omega) (by unfold spare;omega)) (highY hf hj) l

/- On an active pair the surviving operator is low + hit. Every low
   piece commutes with the clock, as do all unused child pairs. -/
theorem firstClock [Venue.Char0] {p:Nat} (hf:1≤f) (length:m*q≤p) (fit:2*f*p≤a):
    let C:=clock (m*q) (fun i=>a+i/q) (flag f)
    Path.ad C (filtered p f (m*q))=Path.ad C (hits f (m*q)):=by
  intro C
  rw [filtered,T,hits,S_lmul,S_mul,←S_add,adSum,adSum,←Venue.S_prefix _ length]
  refine S_congr fun j hj=>?_
  have lo:2*f*j+2*f≤a:=(Tree.block_fit hj).via fit
  have quiet {X:Op} (h:∀i<m*q,Commute (lamp (a+i/q)) X ∧ Commute (lamp (flag f i)) X):
      Commute C X:=by
    unfold C
    rw [clockTwo]
    exact Commute.sum_left _ _ _ fun i hi=>(h i hi).1.mul_left (h i hi).2
  by_cases e:j<m*q
  · have h:=quiet fun i _=>⟨exteriorLow lo (i/q),flagLow hf i j⟩
    rw [ite_eq_left e,active hf e,Path.ad,left_distrib,right_distrib,spread,h.eq,diagonal,plus_zero]
    rfl
  have k:Commute C (K f (2*f*j)):=by
    refine quiet fun i hi=>⟨KComm fun _ _ _=>lampFlip ?_,KComm fun _ _ _=>lampFlip ?_⟩
    · have:=Nat.zero_le (i/q);omega
    have:=Tree.block_fit (f:=f) hi
    have:=Nat.mul_le_mul_left (2*f) (Nat.le_of_not_gt e)
    unfold flag
    omega
  have y:Commute C (Y f (m*q)):=Op.point fun _ _=>mul_left_comm ..
  rw [ite_eq_right e,Path.ad,left_distrib,right_distrib,k.eq,((y.mul_right k).mul_right y).eq,diagonal]

def drive (m q f a p:Nat):Op:=
  let C:=clock (m*q) (fun i=>a+i/q) (flag f)
  let X:=Path.ad C (filtered p f (m*q))
  (2:σ.K)⁻¹ • (Path.ad C X+X)

theorem driven [Venue.Char0] {p:Nat} (hf:1≤f) (len:m*q≤p) (full:2*f*p≤a):
    drive m q f a p=S (machine a f q) m:=by
  have fit:2*f*(m*q)≤a:=(Nat.mul_le_mul_left _ len).via full
  simp only [drive,firstClock hf len full,hits]
  rw [adSum]
  rw [adSum,←S_add,←Op.sum_smul,Venue.blocks]
  refine S_congr fun i _=>?_
  rw [machine,sector,S_lmul]
  refine S_congr fun j hj=>?_
  have p:i*q+j<m*q:=by
    have hi:i<m:=by assumption
    have h:=Nat.mul_le_mul_right q hi
    rw [Nat.succ_mul] at h
    omega
  have d:(i*q+j)/q=i:=by
    rw [Nat.add_comm,Nat.mul_comm i,Nat.add_mul_div_left _ _ (by omega:0<q),Nat.div_eq_of_lt hj,Nat.zero_add]
  rw [secondDiff hf p fit,atFlag p (exteriorHit hf p fit) (fun _ ne=>flagHit hf ne),
    d,hit,Label.ad_r (flagLow hf _ _),←left_distrib,←right_distrib,
    ←Op.mul_smul,←Op.smul_mul]
  change lamp _*((2:σ.K)⁻¹ • (Match.flip (flag _ _) + _) * _) = _
  rw [flag,project,mark,mul_assoc]
  rfl
end

section
open Bench Ty ShortMark
noncomputable section
variable [σ:Venue] [Venue.Char0] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k m q f a t U F:ι→Nat}
/- Supply both the strict prefix and the normalized degree.
   No field factorial oracle is used. -/
def dense (m q f a t:Nat):Op:=
  S (fun i=>mark (a+i)*S (fun j=>scale 0 j • (sector f q i)^j) t) m
def layer (m q f a t:Nat):Op:=
  S (fun i=>mark (a+i)*(scale 0 t • (sector f q i)^t)) m

structure Board (b:Bench mode ι) (k m q f a:ι→Nat):Prop where
  tools:SpinBlock.Ready b k
  hm:b.FreeWord m
  hq:b.FreeWord q
  hf:b.FreeWord f
  ha:b.FreeWord a
  pos:∀i,1≤f i
  fit:∀i,2*f i*(m i*q i)≤a i
  room:∀i,a i+m i≤k i-k i/4

end
end

noncomputable section
variable [σ:Venue] {m a:Nat} {x y:Nat→Op}
/- Single occupied-bit marked kernels. Each payload leaves the exterior
   grades untouched, and opposite slots commute where the product is used. -/
def ink (a m:Nat) (x:Nat→Op):Op:=S (fun i=>mark (a+i)*x i) m
def Local (a m:Nat) (x:Nat→Op):Prop:=
  ∀i<m,∀j,a≤j→Commute (x i) (lamp j) ∧ Commute (x i) (Match.flip j)
def Apart (m:Nat) (x y:Nat→Op):Prop:=
  ∀i<m,∀j<m,i≠j→Commute (x i) (y j)

theorem Local.mul (hx:Local a m x) (hy:Local a m y):Local a m (fun i=>x i*y i):=by
  intro i hi j hj
  exact ⟨(hx i hi j hj).1.mul_left (hy i hi j hj).1,(hx i hi j hj).2.mul_left (hy i hi j hj).2⟩

theorem Apart.rev (h:Apart m x y):Apart m y x:=fun i hi j hj ne=>(h j hj i hi ne.symm).symm
end

end Pro8.Mark204

section
open Pro8.CounterSupport
namespace Pro8.Mark204
open Nat (le_trans le_refl two_pow_pos)
noncomputable section

def mass (f q i x:Nat):Nat:=Bill.total
  (fun j=>if x.testBit (flag f (i*q+j)) then 1 else 0) q
def keepBall (f q i h x:Nat):Bool:=decide (mass f q i x≤h)
def ball [σ:Venue] (f q i h:Nat):Op:=diag (fun x=>if keepBall f q i h x then 1 else 0)

structure ListView where
 k:Nat
 a:Nat
 active:Nat→Bool
 cap:a≤k
 first:active 0=true
 periodic:∀x,active (x%2^a)=active x

namespace ListView
variable (v:ListView)
def card:=Rank.before v.active (2^v.a)
def slots:=2^(v.k-v.a)*v.card
def down (x:Nat):Nat:=Rank.before v.active (x%2^v.a)%v.card+v.card*(x/2^v.a)
def back (x:Nat):Nat:=Rank.seek v.active (2^v.a) (x%v.card)+2^v.a*(x/v.card)

theorem pos:0<v.card:=Rank.lt (two_pow_pos _) v.first
theorem vol:2^v.k=2^(v.k-v.a)*2^v.a:=by rw [←Nat.pow_add,Nat.sub_add_cancel v.cap]
theorem capCard:v.card≤2^v.a:=by
  have t:=Rank.splitCount v.active (2^v.a)
  unfold card;omega
theorem capSlots:v.slots≤2^v.k:=by
  rw [v.vol];exact Nat.mul_le_mul_left _ v.capCard

theorem down_lt {x:Nat} (h:x<2^v.k):v.down x<v.slots:=by
  rw [v.vol] at h
  rw [down,Nat.add_comm,Nat.mul_comm v.card]
  exact DigitArith.lt_join ((Nat.div_lt_iff_lt_mul (two_pow_pos _)).mpr h) (Nat.mod_lt _ v.pos)
theorem back_lt {x:Nat} (h:x<v.slots):v.back x<2^v.k:=by
  rw [v.vol,back,Nat.add_comm,Nat.mul_comm (2^v.a)]
  exact DigitArith.lt_join ((Nat.div_lt_iff_lt_mul v.pos).mpr h) (Rank.seek_lt _ (two_pow_pos _) _)

theorem down_back (x:Nat):v.down (v.back x)=x ∧ v.active (v.back x)=true:=by
  obtain ⟨y,b,h,e⟩:=Rank.reached (f:=v.active) (N:=2^v.a) (Nat.mod_lt x v.pos)
  change Rank.before v.active y=x%v.card at e
  have w:Rank.seek v.active (2^v.a) (x%v.card)=y:=by rw [←e,Rank.recover b h]
  have lo:v.back x%2^v.a=y:=by
    rw [back,w,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b]
  have hi:v.back x/2^v.a=x/v.card:=by
    rw [back,w,Nat.add_mul_div_left _ _ (two_pow_pos _),Nat.div_eq_of_lt b,Nat.zero_add]
  exact ⟨by rw [down,lo,hi,e,Nat.mod_mod,Nat.mod_add_div],by rw [←v.periodic,lo,h]⟩

theorem back_down {x:Nat} (h:v.active x=true):v.back (v.down x)=x:=by
  have l:=Nat.mod_lt x (two_pow_pos v.a)
  have r:Rank.before v.active (x%2^v.a)<v.card:=Rank.lt l ((v.periodic x).trans h)
  rw [back,down,Nat.add_mul_mod_self_left,Nat.mod_mod,Nat.mod_eq_of_lt r,
    Rank.recover l ((v.periodic x).trans h),Nat.add_mul_div_left _ _ v.pos,
    Nat.div_eq_of_lt r,Nat.zero_add,Nat.mod_add_div]

variable [σ:Venue]
def proj:Op:=diag (fun x=>if v.active x then 1 else 0)
def compress:Op:=pull v.back
def expand:Op:=v.proj*pull v.down

theorem inverse:v.compress*v.expand=1:=by
  refine Op.point fun f x=>?_
  simp only [compress,expand,Op.mul_apply,proj,diag_apply,Bare.pull,(v.down_back x).1,
    (v.down_back x).2,ite_true,one_mul];rfl

theorem project:v.expand*v.compress=v.proj:=by
  refine Op.point fun f x=>?_
  simp only [compress,expand,Op.mul_apply,proj,diag_apply,Bare.pull]
  split
  · next h=>rw [v.back_down h]
  simp only [zero_mul]

theorem fixed:v.compress*v.proj=v.compress:=by
  rw [←v.project,←mul_assoc,v.inverse,one_mul]

end ListView
end

section
open WeightedAdjacency
namespace Scatter

def tally (u:Nat→Nat) (n x:Nat):Nat:=
  Bill.total (fun i=>if x.testBit (u i) then 1 else 0) n

def total (u:Nat→Nat) (n a:Nat) (w:Nat→Nat):Nat:=
  Bill.total (fun x=>w (tally u n x)) (2^a)

def Fits (u:Nat→Nat) (n a:Nat):Prop:=
  (∀i<n,u i<a) ∧ ∀i<n,∀j<n,i≠j→u i≠u j

variable {u v:Nat→Nat} {n a b:Nat}

theorem reduced (h:Fits u (n+1) a):Fits u n a:=
  ⟨fun i l=>h.1 i (by omega),fun i l j g=>h.2 i (by omega) j (by omega)⟩

theorem twice (h:Fits u (n+1) a) (w:Nat→Nat):
    total u (n+1) a w*2=total u n a (fun t=>w t+w (t+1)):=by
  let p x:=WeightedAdjacency.flip x (u n)
  let f x:=w (tally u (n+1) x)
  have inv (x:Nat):p (p x)=x:=by simp [p,WeightedAdjacency.flip,Nat.xor_assoc]
  have bd (x:Nat) (hx:x<2^a):p x<2^a:=valid_flip hx (h.1 n (Nat.lt_succ_self _))
  have s:Bill.total f (2^a)=Bill.total (fun x=>f (p x)) (2^a):=by
    have e:=Ranges.lens (X:=Nat) (e:=0) (m:=(·+·)) f p p (fun _=>True)
      (n:=2^a) (b:=2^a) (fun x hx=>⟨bd x hx,trivial,inv _⟩)
      (fun x hx _=>⟨bd x hx,inv _⟩)
    simp only [ite_true] at e;exact e
  change Bill.total f (2^a)*2=_
  rw [Nat.mul_two]
  refine (congrArg (Bill.total f (2^a)+·) s).trans ?_
  rw [←Bill.add_total]
  refine Bill.congr_total fun x _=>?_
  have keep:tally u n (p x)=tally u n x:=Bill.congr_total fun i hi=>by
    rw [show (p x).testBit (u i)=x.testBit (u i) from
      same_bit x (h.2 n (by omega) i (by omega) (by omega))]
  have e (x:Nat):tally u (n+1) x=tally u n x+if x.testBit (u n) then 1 else 0:=rfl
  have changes:(p x).testBit (u n)=!(x.testBit (u n)):=by simp [p,WeightedAdjacency.flip,Nat.testBit_xor]
  dsimp only [f]
  rw [e,e,keep,changes]
  cases x.testBit (u n) <;>simp [Nat.add_comm]

theorem measure (h:Fits u n a) (g:Fits v n b) (w:Nat→Nat):
    total u n a w*2^b=total v n b w*2^a:=by
  induction n generalizing w with
  | zero=>
    have e (u:Nat→Nat)(a:Nat):total u 0 a w=2^a*w 0:=Bill.constant (2^a) (w 0)
    rw [e,e];ac0
  | succ n ih=>
    apply Nat.eq_of_mul_eq_mul_right (by decide:0<2)
    rw [Nat.mul_right_comm,Nat.mul_right_comm (total v ..),twice h,twice g]
    exact ih (reduced h) (reduced g) _
end Scatter
end

/- An occupied low list with independent high rows. Ranking is by
   address, and each rank keeps its entire unmodified high suffix. -/
structure Lot where
  k:Nat
  a:Nat
  f:Nat
  q:Nat
  i:Nat
  h:Nat
  cap:a≤k
  wide:1≤f
  nonzero:0<q
  fit:2*f*((i+1)*q)≤a

namespace Lot
variable (s:Lot)

theorem bits {j:Nat} (hj:j<s.q):2*s.f*(s.i*s.q+j)+2*s.f≤s.a:=
  (Tree.block_fit (by rw [Nat.succ_mul];omega : s.i*s.q+j<(s.i+1)*s.q)).via s.fit

theorem label {j:Nat} (hj:j<s.q):flag s.f (s.i*s.q+j)<s.a:=by
  have:=s.bits hj;have:=s.wide;dsimp only [flag];omega

theorem fits:Scatter.Fits (fun j=>flag s.f (s.i*s.q+j)) s.q s.a:=by
  refine ⟨fun _ h=>s.label h,?_⟩
  intro i _ j _ ne
  have e:=Match.block_gap (by omega:s.i*s.q+i≠s.i*s.q+j) s.f
  have:=s.wide
  dsimp only [flag];omega

def view:ListView where
  k:=s.k
  a:=s.a
  active:=keepBall s.f s.q s.i s.h
  cap:=s.cap
  first:=by simp [keepBall,mass,Bill.empty]
  periodic x:=by
    have t:mass s.f s.q s.i (x%2^s.a)=mass s.f s.q s.i x:=
      Bill.congr_total fun j hj=>by simp [Nat.testBit_mod_two_pow,s.label hj]
    simp only [keepBall,t]

theorem scale:s.view.card*2^s.q=
    Pro9.B10.Q64.SquarePanel.LowBall.ball s.q s.h*2^s.a:=by
  have e:=Scatter.measure (v:=id) (b:=s.q) s.fits
    ⟨fun _ h=>h,fun _ _ _ _ y=>y⟩ (fun x=>if x≤s.h then 1 else 0)
  simp only [ListView.card,view,Rank.before,keepBall,decide_eq_true_eq]
  exact e

theorem scaled:s.view.slots*2^s.q=
    Pro9.B10.Q64.SquarePanel.LowBall.ball s.q s.h*2^s.k:=by
  change 2^(s.k-s.a)*s.view.card*2^s.q=_
  rw [Nat.mul_assoc,s.scale,Nat.mul_left_comm,←Nat.pow_add,Nat.sub_add_cancel s.cap]

end Lot

end Pro8.Mark204
end

end
