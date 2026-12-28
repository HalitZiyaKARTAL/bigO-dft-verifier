prelude
import Submission.Q64Install

open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts
universe u
open Nat (two_pow_pos xor_assoc xor_comm xor_self xor_zero)

set_option maxHeartbeats 3200000
section
open Pro8 JointSelector
namespace Pro8.ShortMark
variable [σ:Venue]
section
/- Clock-free truncated exponential for an indexed sum of raising operators.
   The strict prefix recurrence is the dense part, separated from
   both compact streams.
   The proof identifies each first difference with a scaled Native2 sweep. -/
/-- Inverse product of the j consecutive factors starting at r + 1. -/
def scale (r:Nat) : Nat → σ.K
 | 0 => 1
 | j+1 => scale (r+1) j * (Nat.cast r+1)⁻¹

theorem extendScale (r j:Nat):
    scale r (j+1)=scale r j*(Nat.cast (r+j)+1:σ.K)⁻¹:=by
  induction j generalizing r with
  | zero=>simp only [scale,Nat.add_zero]
  | succ j ih=>
    rw [scale,ih,show r+1+j=r+(j+1) by omega];conv=>rhs;lhs;rw [scale]
    ac0

theorem stepCoeff (r j:Nat):
    (Nat.cast (r+(j+1)):σ.K)-Nat.cast j=Nat.cast r+1:=by
  symm;apply apart
  rw [show r+(j+1)=r+1+j by omega,natCast_add,natCast_succ]

def beta : Nat → σ.K
 | 0 => 1
 | j+1 => -beta j * (Nat.cast j+1)⁻¹

theorem cancel [Venue.Char0] (r j:Nat):scale r j * Path.coeff (r+j) j = beta j := by
 induction j generalizing r with
 | zero => rw [scale,Path.coeff_zero,mul_one,beta]
 | succ j ih =>
   rw [scale,Path.coeff_step,beta,←ih (r+1),stepCoeff,show r+(j+1)=r+1+j by omega,
       neg_mul,neg_mul,neg_mul,mul_neg,
       show ∀ a b c d:σ.K,a*b⁻¹*(c*b*d)=(a*c*d)*(b⁻¹*b) from fun _ _ _ _=>by ac0,
       inv_mul_cancel (den _),mul_one]

theorem power (X:Op) (j:Nat):X*X^j=X^(j+1):=by rw [Nat.add_comm,pow_add,pow_one]

variable (X E:Op)
def rightTerm (j:Nat) := beta j • (X^j)
def scanned (j:Nat) := S (fun i=>E*rightTerm X i) j

/-- In a forward run of length t, r=t-j is the number of steps left.
    The recursive definition traverses exactly one diagonal of the (r,j) table. -/
def stream (r:Nat) : Nat→Op
 | 0 => 0
 | j+1 => (Nat.cast r+1:σ.K)⁻¹ • (X*stream (r+1) j) + scanned X E (j+1)

theorem right_step (j:Nat) :
 rightTerm X (j+1) = (-(Nat.cast j+1:σ.K)⁻¹) • (X*rightTerm X j) := by
 rw [rightTerm,rightTerm,Op.mul_smul,←Op.smul_mul_smul,power,beta,neg_mul,neg_mul,mul_comm]

theorem scanned_step (j:Nat) : scanned X E (j+1)=scanned X E j + E*rightTerm X j :=
 next _ _

private def partialSweep (n:Nat) : Nat→Op
 | 0 => E
 | j+1 => X*partialSweep n j + Path.coeff n (j+1) • (E*X^(j+1))

private theorem partial_apply (n j:Nat) (x:Line) :
 partialSweep X E n j x = Path.sweep X E n x j := by
 induction j with
 | zero => rfl
 | succ j ih => rw [partialSweep,Path.sweep,Op.add_apply,Op.mul_apply,ih];rfl

private theorem partial_end (n:Nat) : partialSweep X E n n = Path.iter X n E :=
 Op.ext fun x => (partial_apply X E n n x).trans (Path.sweep_end X E x n)

private theorem dist (c:σ.K) (u v:Op) : c • (u+v)=c • u+c • v :=
 Op.point fun _ _=>left_distrib ..

/- One partial binomial expansion gives the moving degree and the
   first difference of the strict prefix. -/
private def degree (r j:Nat):Op:=scale r j • partialSweep X E (r+j) j

private theorem degree_step [Venue.Char0] (r j:Nat):
    degree X E r (j+1)=(Nat.cast r+1:σ.K)⁻¹ • (X*degree X E (r+1) j) + E*rightTerm X (j+1):=by
  rw [degree,degree,partialSweep,dist,Op.mul_smul,←Op.smul_mul_smul,←Op.smul_mul_smul,
    cancel,rightTerm,Op.mul_smul,scale,
    show r+(j+1)=r+1+j by omega,mul_comm (Nat.cast r+1:σ.K)⁻¹]

private theorem twin_step [Venue.Char0] (r j:Nat) (A:Op):
    stream X E r (j+1)+degree X E r (j+1)*A =
      (Nat.cast r+1:σ.K)⁻¹ • (X*(stream X E (r+1) j+degree X E (r+1) j*A)) +
      scanned X E (j+1) + E*rightTerm X (j+1)*A:=by
  rw [stream,degree_step,right_distrib,left_distrib,dist,←mul_assoc,Op.smul_mul]
  ac0

private theorem step [Venue.Char0] (r j:Nat):
    stream X E r (j+1)=stream X E r j+degree X E r j:=by
  induction j generalizing r with
  | zero=>
    rw [stream,stream,stream,scanned_step,scanned,Venue.start,plus_zero,rightTerm,beta,pow_zero,
      Op.smul_one,mul_one,mul_zero,degree,scale,partialSweep,Op.smul_one]
    exact Op.point fun _ _=>by simp [mul_zero]
  | succ j ih=>
    conv => lhs;rw [stream,ih]
    conv => rhs;lhs;rw [stream]
    rw [left_distrib,dist,scanned_step X E (j+1),rotate,degree_step]

theorem stream_end [Venue.Char0] (t:Nat) :
 stream X E 0 t=S (fun j=>scale 0 j • Path.iter X j E) t := by
 induction t with
 | zero => rfl
 | succ j ih => rw [step,ih,degree,Nat.zero_add,partial_end,next]

/-- A local criterion for simultaneous marked exponentiation.
    X_i=½(E_aa(i)-E_bb(i)) U_i and M_i=E_ab(i) satisfy these laws
    when different slots commute and U_i ignores the exterior registers. -/
structure Slots (m:Nat) where
 x : Nat→Op
 mark : Nat→Op
 u : Nat→Op
 hit : ∀i<m,Path.ad (x i) (mark i)=mark i*u i
 away : ∀i<m,∀j<m,j≠i→Commute (x j) (mark i)
 unchanged : ∀i<m,∀j<m,Commute (x j) (u i)

namespace Slots
variable {m:Nat} (g:Slots m)

theorem matchOne {i:Nat} (hi:i<m) :
 Path.ad (S g.x m) (g.mark i)=g.mark i*g.u i := by
 rw [←g.hit i hi,Path.ad,S_mul,S_lmul,←S_sub,S_pick hi]
 · rfl
 intro j hj ne
 rw [(g.away i hi j hj ne).eq,diagonal]

theorem allPowers (j:Nat) :
 Path.iter (S g.x m) j (S g.mark m)=S (fun i=>g.mark i*(g.u i)^j) m := by
 induction j with
 | zero => simp only [Path.iter,pow_zero,mul_one]
 | succ j ih =>
   rw [Path.iter,ih]
   clear ih;let X:=S g.x m
   rw [show ∀f:Nat→Op,Path.ad X (S f m)=S (fun i=>Path.ad X (f i)) m from
     fun f=>Path.jaw_sum X X f m]
   refine S_congr fun i hi=>?_
   have cm : Commute X (g.u i) := Commute.sum_left _ _ _ (g.unchanged i hi)
   have cj : Commute X ((g.u i)^j) := by
     induction j with
     | zero=>exact Commute.one_right _
     | succ _ p=>exact p.mul_right cm
   rw [←power,←mul_assoc,←g.matchOne hi,Path.ad,Path.ad,Op.sub_mul,mul_assoc,mul_assoc,
       mul_assoc,cj.eq]

theorem truncation [Venue.Char0] (t:Nat) :
 stream (S g.x m) (S g.mark m) 0 t =
 S (fun i=>g.mark i*S (fun j=>scale 0 j • ((g.u i)^j)) t) m := by
 rw [stream_end]
 simp only [g.allPowers,←Op.sum_smul,S_lmul,Op.mul_smul]
 exact S_comm (fun j i=>scale 0 j • (g.mark i*(g.u i)^j)) t m

theorem singleDegree (t:Nat) :
 scale 0 t • Path.iter (S g.x m) t (S g.mark m) =
 S (fun i=>g.mark i*(scale 0 t • ((g.u i)^t))) m := by
 rw [g.allPowers,←Op.sum_smul]
 exact S_congr fun _ _=>(Op.mul_smul ..).symm
end Slots
end

section
open MixedLifts PathPaid Bench Ty
variable [Venue.Char0] {ι:Type u} {mode:Bool} {cl:Paint} {r:Port}
 {bank:Bank r ι} {N t U V F G:ι→Nat} {hdr:Ty} {head:ι→hdr.Cell} {X E:ι→Op}
/-- A single timed loop computes the strict prefix and its degree
    correction against a compact operator A. On input v, the two left
    accumulators finish at prefix(v)+degree(Av) and degree(v). The two
    right powers feed both and a running prefix of exterior terms.
    Each tick runs X four times and E twice. -/
theorem streamPaid {A:ι→Op} {W:ι→Nat}
    (len:Small bank.B N) (ht:(antimix mode bank head).FreeWord t)
    (hx:Executes mode cl bank N head X U F)
    (he:Executes mode cl bank N head E V 0)
    (ha:Executes mode cl bank N head A W 0):
    Executes mode cl bank N head (fun i=>stream (X i) (E i) 0 (t i) +
      Path.ad (scale 0 (t i) • Path.iter (X i) (t i) (E i)) (A i))
      (fun i=>W i+2*V i+t i*(4*U i+2*V i+N i+2)+W i+N i)
      (fun i=>4*t i*F i):=by
  let K:=bank.comap (Prod.fst:ι×Line→ι)
  let src (i:ι×Line):=(head i.1,Tape.tab (N i.1) i.2)
  let b:=antimix (s:=p hdr (ary cl)) mode K src
  have st:b.FreeWord (fun i=>t i.1):=ht.transfer (f:=Prod.fst) ⟨Can.first,Small.self _⟩
  let pair:=p (ary cl) (ary cl)
  let T:=p pair (p pair (ary cl))
  let state (i:ι×Line) (j:Nat):T.Cell:=
    let line:=Tape.tab (N i.1)
    let right:=rightTerm (X i.1) j
    let d:=degree (X i.1) (E i.1) (t i.1-j) j
    let z:=stream (X i.1) (E i.1) (t i.1-j) j+d*A i.1
    ((line (z i.2),line (d i.2)),(line (right i.2),line (right (A i.1 i.2))),
      line (scanned (X i.1) (E i.1) (j+1) i.2))
  have init:Able mode K (p hdr (ary cl)) T src (fun i=>state i 0)
      (fun i=>W i.1+2*V i.1) 0:=by
    let base:=ha.fork he
    have input:(held base).Now _ _:=Can.first
    have y:(held base).Now _ _:=Can.second
    have c:=runAt he Prod.fst input.fst y.fst
    have z:=base.save ((c.fork (Able.of_can y.snd)).fork
      (Able.of_can ((input.snd.pair y.fst).pair y.snd)))
    refine (z.cong (fun _=>rfl) (fun i=>?_)).mono (fun _=>by dsimp;omega) (fun _=>by simp)
    simp only [state,stream,degree,scale,partialSweep,Op.smul_one,plus_zero,Venue.next,
      scanned,Venue.start,rightTerm,beta,pow_zero,Op.one_apply,mul_one]
    rfl
  let D:=During (fun i:ι×Line=>t i.1)
  let f (d:D):=d.i.1
  let a:=b.climbs (fun i=>t i.1) (Clock T) (mark (fun i=>t i.1) state)
  have tile:a.Now _ _:=Can.second.snd.fst
  have h:a.Now _ _:=Can.first.fst
  have load:=((runAt hx f h tile.fst.fst).fork (runAt hx f h tile.fst.snd)).fork
    ((runAt hx f h tile.snd.fst.fst).fork (runAt hx f h tile.snd.fst.snd))
  have y:(held load).Now _ _:=Can.second.snd
  have hh:(held load).Now _ _:=Can.first.fst.fst
  have edges:=(runAt he f hh y.fst).fork (runAt he f hh y.snd)
  let q:=held edges
  have terms:q.Now _ _:=Can.second
  have read:q.Now _ _:=Can.first.snd
  have old:q.Now _ _:=Can.first.fst.snd.snd
  have w:q.FreeWord (fun d=>N (f d)):=⟨(Can.len read.fst.fst (len.reindex f)).toPoly _,len.reindex f⟩
  let expand:=FreeReads.scan q (fun d=>N (f d))
  have iz:q.Now sc (fun d=>(Nat.cast (t (f d)-(d.j+1))+1:σ.K)⁻¹):=by
    refine (old.snd.fst.inv fun d e=>Nat.ne_of_gt d.hj (cast_inj.mp (subnull e))).congr fun d=>?_
    apply congrArg Inv.inv
    symm;apply apart
    rw [←natCast_succ,←natCast_add,show t (f d)-(d.j+1)+1+d.j=t (f d) by have:=d.hj;unfold f;omega]
  have ir:q.Now sc _:=(old.snd.snd.inv fun d=>den d.j).neg
  have left:=iz.transfer expand
  have right:=ir.transfer expand
  have markR:=right.mul (lane w terms.fst)
  have markS:=right.mul (lane w terms.snd)
  have acc:=lane w old.fst.snd.snd
  have z:=((left.mul (lane w read.fst.fst)).add acc).add markS
  have d:=(left.mul (lane w read.fst.snd)).add markR
  have r:=right.mul (lane w read.snd.fst)
  have s:=right.mul (lane w read.snd.snd)
  have fin:q.Moves (fun d=>N (f d)) T (fun d=>state d.i (d.j+1)):=by
    have rem (d:D):t d.i.1-(d.j+1)+1=t d.i.1-d.j:=by have:=d.hj;omega
    simp only [state,twin_step]
    simp only [degree_step,scanned_step _ _ (_+1),right_step,rem,Op.mul_smul,Op.smul_mul,
      Op.mul_apply,Op.add_apply,Op.smul_apply]
    exact ((arrayNow (t:=c cl) w _ z).pair (arrayNow (t:=c cl) w _ d)).pair
      (((arrayNow (t:=c cl) w _ r).pair (arrayNow (t:=c cl) w _ s)).pair
        (arrayNow (t:=c cl) w _ (acc.add markR)))
  have advance:=load.save (edges.save (Able.of_can fin))
  have run:=timed (bank:=K) (hdr:=p hdr (ary cl)) st state init
    (U:=fun i=>4*U i.1+2*V i.1+N i.1) (G:=fun i=>4*F i.1)
    (advance.mono (fun _=>by dsimp [f];omega) (fun _=>by dsimp [f];omega))
  have both:=run.fst
  have result:(held both).Now _ _:=Can.second
  have header:(held both).Now _ _:=Can.first.fst
  have final:=runAt ha Prod.fst header result.snd
  let out:=held final
  have u:out.Now _ _:=Can.first.snd.fst
  have v:out.Now _ _:=Can.second
  have n:out.FreeWord (fun i=>N i.1):=⟨(Can.len u (len.reindex Prod.fst)).toPoly _,len.reindex Prod.fst⟩
  have sub:out.Moves (fun i=>N i.1) (ary cl) (fun i=>Tape.tab (N i.1)
      ((stream (X i.1) (E i.1) 0 (t i.1) +
        Path.ad (scale 0 (t i.1) • Path.iter (X i.1) (t i.1) (E i.1)) (A i.1)) i.2)):=by
    refine arrayNow (t:=c cl) n _ (((lane n u).sub (lane n v)).congr fun i=>?_)
    simp only [Nat.sub_self,degree,Nat.zero_add,partial_end,Path.ad,Op.add_apply,Op.mul_apply,
      Op.sub_apply,Pi.add_apply,Pi.sub_apply]
    change _ - _ = _
    rw [sub_eq_add_neg,sub_eq_add_neg,add_assoc]
  have total:=both.save (final.save (Able.of_can sub))
  exact total.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;simp [Nat.mul_left_comm,Nat.mul_assoc])
end

section
/- An occupied exterior return.
   One skew bank is used only at the endpoint. W_i may already include
   its full payload, so no skewed generator is needed inside the tick. -/
open Pro8.JordanWigner (generator)
def oddSum (a m:Nat) (u:Nat→Op) := S (fun i=>generator a i*u i) m

end

end Pro8.ShortMark
end

section
open Pro8 JointSelector Bare ChargedChart MixedLifts ShortMark
namespace Pro8.Binary
variable [σ:Venue]
/- Rotate a product of binary phases into translations by a polynomial
   in one commutator. p (j+1) collects the terms with j translations.
   Keeping the zero coefficient p 0 simplifies the boundary law. -/
namespace Ladder
variable {X U V W Y:Op} {d e:Nat}
def Law (X:Op) (n:Nat) (p:Nat→Op):Prop:=
  ∀j,Path.ad X (p (j+1))+(Nat.cast (n+1-j):Op)*p j=(Nat.cast (j+1):Op)*p (j+2)

def Has (X U V:Op) (n:Nat):Prop:=
  ∃p:Nat→Op,p 0=0 ∧ p 1=U ∧ p (n+1)=V ∧ (∀i,n+1<i→p i=0) ∧ Law X n p

theorem stay (h:Commute X U):Has X U U 0:=by
  refine ⟨fun i=>if i=1 then U else 0,rfl,rfl,rfl,fun _ l=>ite_eq_right (by omega),?_⟩
  intro j
  cases j <;>simp [Path.ad,h.eq,diagonal,natCast_zero,zero_mul,mul_zero,add_zero]

private theorem plus (x a b:Op):Path.ad x (a+b)=Path.ad x a+Path.ad x b:=by
  rw [Path.ad,Path.ad,Path.ad,left_distrib,right_distrib,spread]

theorem sum {a b:Nat→Op} {m:Nat} (h:∀i<m,Has X (a i) (b i) d):
    Has X (S a m) (S b m) d:=by
  induction m with
  | zero=>
    refine ⟨fun _=>0,rfl,rfl,rfl,fun _ _=>rfl,?_⟩
    intro j;simp [Path.ad,zero_mul,mul_zero,diagonal,add_zero]
  | succ m ih=>
    obtain ⟨p,p0,p1,pd,pz,l⟩:=ih fun _ r=>h _ (by omega)
    obtain ⟨q,q0,q1,qd,qz,k⟩:=h m (Nat.lt_succ_self _)
    refine ⟨fun i=>p i+q i,by simp only [p0,q0,add_zero],by simp only [p1,q1,next],by simp only [pd,qd,next],?_,?_⟩
    · intro i t;simp only [pz i t,qz i t,add_zero]
    intro j
    rw [plus,left_distrib,rotate,l j,k j,left_distrib]

private theorem leibniz (X a b:Op):
    Path.ad X (a*b)=Path.ad X a*b+a*Path.ad X b:=by
  rw [Path.ad,Path.ad,Path.ad,Op.sub_mul,Op.mul_sub,mul_assoc,mul_assoc,mul_assoc]
  rw [sub_eq_add_neg (a*(X*b)),←add_assoc,minus_plus,sub_eq_add_neg]

theorem push (h:Has X U V d) (u:Path.ad X W=Y) (v:Path.ad X Y= -W):
    Has X (U*W) (V*Y) (d+1):=by
  obtain ⟨p,z,t,f,stop,l⟩:=h
  let q i:=p i*W+p (i-1)*Y
  refine ⟨q,?_,?_,?_,?_,?_⟩
  · simp [q,z,zero_mul,add_zero]
  · simp [q,t,z,zero_mul,add_zero]
  · simp only [q,Nat.add_sub_cancel,f,stop _ (Nat.lt_succ_self _),zero_mul,plus_zero]
  · intro i hi
    unfold q; rw [stop i (by omega),stop (i-1) (by omega),zero_mul,zero_mul,add_zero]
  intro j
  have a:Path.ad X (p (j+1)) + (Nat.cast (d+1+1-j):Op)*p j =
      (Nat.cast (j+1):Op)*p (j+2)+p j:=by
    rw [←l j,add_assoc]
    by_cases ok:j≤d+1
    · rw [show d+1+1-j=d+1-j+1 by omega,natCast_succ,right_distrib,one_mul]
    rw [stop _ (by omega:j>d+1),mul_zero,mul_zero,add_zero,add_zero,add_zero]
  have b:Path.ad X (p j)+(Nat.cast (d+1+1-j):Op)*p (j-1)+p (j+1)=
      (Nat.cast (j+1):Op)*p (j+1):=by
    cases j with
    | zero=>simp [z,Path.ad,zero_mul,mul_zero,diagonal,add_zero,plus_zero,natCast_one,one_mul]
    | succ j=>
      rw [Nat.succ_sub_succ_eq_sub,Nat.add_sub_cancel,l j,natCast_succ (j+1),right_distrib,one_mul]
  simp only [q,Nat.add_sub_cancel,plus,leibniz,u,v,mul_neg,left_distrib,←mul_assoc]
  rw [show ∀a b c d e f:Op,a+b+(c+d)+(e+f)=(a+e+d)+(c+f+b) from fun _ _ _ _ _ _=>by ac0,
      ←right_distrib,←right_distrib _ _ Y,←right_distrib _ _ Y,a,b,right_distrib,
      add_assoc _ (p j*W),add_comm (p j*W),neg_add_cancel,add_zero,show j+2-1=j+1 by omega]

theorem castTimes (n:Nat) (X:Op):(Nat.cast n:Op)*X=(Nat.cast n:σ.K) • X:=by
  induction n with
  | zero=>rw [natCast_zero,natCast_zero,zero_mul];exact Op.point fun _ _=>(zero_mul _).symm
  | succ n ih=>rw [natCast_succ,natCast_succ,right_distrib,one_mul,ih,Op.add_smul,Op.smul_one]

open Bench Ty PathPaid
variable {mode:Bool} {cl:Paint} {ι:Type u} {A B C:ι→Op}
def row (A:ι→Op) (P:Nat→ι→Op) (j:Nat) (i:ι):=P j i-A i*P (j+1) i

/- P stores successive Horner tails in the left argument. Each row
   must be a pointwise expression in the right powers of A after B. -/
def Table (A B:ι→Op) (d:Nat) (P:Nat→ι→Op):Prop:=
  (∀j,d<j→∀i,P j i=0) ∧
  ∀ (j:Nat) ⦃κ:Type u⦄ ⦃m:Bool⦄ ⦃c:Paint⦄ ⦃b:Bench m κ⦄ (f:κ→ι) (x:κ→Line) (t:κ→Nat),
    (∀r≤d,b.Now (Ty.c c) (fun i=>B (f i) ((A (f i)^r) (x i)) (t i)))→
    b.Now (Ty.c c) (fun i=>row A P j (f i) (x i) (t i))

variable {P Q:Nat→ι→Op}
theorem Table.up (h:Table A B d P):Table A B (d+1) P:=
  ⟨fun j g=>h.1 j (by omega), fun j _ _ _ _ f x t views=>
    h.2 j f x t (fun r l=>views r (by omega))⟩

def left (A:ι→Op) (P:Nat→ι→Op):Nat→ι→Op
  | 0=>fun i=>A i*P 0 i
  | j+1=>P j
def raise (A:ι→Op) (P Q:Nat→ι→Op) (s r:Nat) (j:Nat) (i:ι):Op:=
  (Nat.cast (r+1):σ.K)⁻¹ • (left A P j i-P j i*A i+(Nat.cast s:σ.K) • Q j i)

private theorem rowRaise (A:ι→Op) (P Q:Nat→ι→Op) (s r j:Nat) (i:ι):
    row A (raise A P Q s r) j i=(Nat.cast (r+1):σ.K)⁻¹ •
      (row A (left A P) j i-row A P j i*A i+(Nat.cast s:σ.K) • row A Q j i):=by
  have z (u v w y:Op):u-v-(w-y)=u-w-(v-y):=by
    simp only [sub_eq_add_neg,neg_plus,opp]
    ac0
  have m (c:σ.K) (u v:Op):c • (u-v)=c • u-c • v:=Op.point fun _ _=>mminus ..
  simp only [row,raise,Op.mul_smul,←m,left_distrib,Op.mul_sub,Op.sub_mul,mul_assoc]
  rw [spread,z _ _ (A i*left A P (j+1) i),←m]

variable [Venue.Char0]
theorem Table.next (h:Table A B d P) (k:Table A B d Q) (s r:Nat):Table A B (d+1) (raise A P Q s r):=by
  constructor
  · intro j hj i
    cases j with
    | zero=>omega
    | succ j=>
      simp only [raise,left,h.1 _ (by omega:j>d),h.1 _ (by omega:j+1>d),k.1 _ (by omega:j+1>d),
        zero_mul,diagonal,plus_zero]
      exact Op.point fun _ _=>by simp [mul_zero]
  intro j κ m c b f x t v
  have l:b.Now (Ty.c c) (fun i=>row A (left A P) j (f i) (x i) (t i)):=by
    cases j with
    | zero=>simp only [row,left,diagonal,Op.zero_apply,Pi.zero_apply];exact Can.zero
    | succ j=>exact h.up.2 j f x t v
  have u:=h.2 j f (fun i=>A (f i) (x i)) t (fun a ha=>v (a+1) (by omega))
  have z:b.Now sc (fun _=>(Nat.cast (r+1):σ.K)⁻¹):=(Can.natC _).inv fun _=>cast_nz.mpr (by omega)
  simp only [rowRaise]
  exact z.mul ((l.sub u).add ((Can.natC s).mul (k.up.2 j f x t v)))

theorem build (l:∀i,Has (A i) (B i) (C i) d):∃P,Table A B d P ∧ P 0=C:=by
  let p i:=Classical.choose (l i)
  have a i:p i 0=0 ∧ p i 1=B i ∧ p i (d+1)=C i ∧ (∀j,d+1<j→p i j=0) ∧ Law (A i) d (p i):=
    Classical.choose_spec (l i)
  suffices ∀r,∃P Q,Table A B r P ∧ Table A B r Q ∧ (∀i,P 0 i=p i (r+1)) ∧ (∀i,Q 0 i=p i r) by
    obtain ⟨P,_,h,_,z,_⟩:=this d
    exact ⟨P,h,funext fun i=>(z i).trans (a i).2.2.1⟩
  intro r
  induction r with
  | zero=>
    refine ⟨fun j i=>if j=0 then B i else 0,fun _ _=>0,⟨fun j h _=>ite_eq_right (by omega),?_⟩,
      ⟨fun _ _ _=>rfl,?_⟩,fun i=>(a i).2.1.symm,fun i=>(a i).1.symm⟩
    · intro j κ m c b f x t v
      cases j
      · simp only [row,ite_true,ite_eq_right (by decide:1≠0),mul_zero,sub_eq_add_neg,
          Lean.Grind.AddCommGroup.neg_zero,add_zero]
        exact v 0 (Nat.le_refl _)
      simp only [row,ite_eq_right (Nat.succ_ne_zero _),mul_zero,diagonal,Op.zero_apply,Pi.zero_apply]
      exact Can.zero
    intro j κ m c b f x t v
    simp only [row,mul_zero,diagonal,Op.zero_apply,Pi.zero_apply]
    exact Can.zero
  | succ r ih=>
    obtain ⟨P,Q,h,g,u,v⟩:=ih
    refine ⟨_,P,h.next g (d+1-r) r,h.up,?_,u⟩
    intro i
    simp only [raise,left,u,v]
    rw [←castTimes,←Path.ad,(a i).2.2.2.2 r,castTimes,←Op.smul_mul_smul,
      inv_mul_cancel (cast_nz.mpr (by omega)),Op.smul_one]

variable {r:Port} {bank:Bank r ι} {hdr:Ty} {head:ι→hdr.Cell} {N R F:ι→Nat}
omit [Venue.Char0] in
theorem Table.fold (h:Table A B d P) (hw:Small bank.B N)
    (a:Executes mode cl bank N head A R F)
    {s:Ty} {env:(ι×Line)→s.Cell}
    (hh:(antimix mode (bank.comap Prod.fst) env).Now hdr (fun i=>head i.1))
    (view:∀j≤d,(antimix mode (bank.comap Prod.fst) env).Now (ary cl)
      (fun i=>Tape.tab (N i.1) (B i.1 ((A i.1^j) i.2)))):
    Able mode (bank.comap Prod.fst) s (ary cl) env
      (fun i=>Tape.tab (N i.1) (P 0 i.1 i.2))
      (fun i=>d*R i.1+(d+1)*N i.1) (fun i=>d*F i.1):=by
  let b:=antimix mode (bank.comap Prod.fst) env
  have m:=hw.reindex (Prod.fst:ι×Line→ι)
  have w:b.FreeWord (fun i=>N i.1):=⟨(Can.len (view 0 (Nat.zero_le d)) m).toPoly _,m⟩
  let D:=During (fun i:ι×Line=>N i.1)
  have rowAt (j:Nat): (b.scan (fun i=>N i.1)).Now (c cl) (fun t=>row A P j t.i.1 t.i.2 t.j):=
    h.2 j (fun t:D=>t.i.1) (fun t=>t.i.2) During.j (fun n e=>lane w (view n e))
  suffices ∀n j,n+j=d→Able mode (bank.comap Prod.fst) s (ary cl) env
      (fun i=>Tape.tab (N i.1) (P j i.1 i.2))
      (fun i=>n*R i.1+(n+1)*N i.1) (fun i=>n*F i.1) from this d 0 rfl
  intro n
  induction n with
  | zero=>
    intro j z
    have y:=rowAt j
    simp only [row,h.1 (j+1) (by omega),mul_zero,sub_eq_add_neg,Lean.Grind.AddCommGroup.neg_zero,add_zero] at y
    simp only [Nat.zero_mul,Nat.one_mul,Nat.zero_add]
    exact Able.of_can (arrayNow (t:=c cl) w _ y)
  | succ n ih=>
    intro j z
    have q:=ih (j+1) (by omega)
    have y:=q.save (runAt a Prod.fst (Can.first.then_do hh) Can.second)
    have p:(held y).Now _ _:=Can.second
    have e:(held y).FreeReads b id:=⟨Can.first,Small.self _⟩
    have v:=(rowAt j).transfer (FreeReads.select (f:=id) ((FreeReads.scan (held y)
      (fun i=>N i.1)).next e) Can.second)
    have step:=(v.add (lane (w.transfer e) p))
    have run:=(arrayNow (t:=c cl) (w.transfer e) (fun i=>P j i.1 i.2) (step.congr fun t=>by
      exact minus_plus ..))
    exact (y.save (Able.of_can run)).mono
      (fun _=>by dsimp;simp only [Nat.add_mul,Nat.one_mul];omega)
      (fun _=>by dsimp;simp only [Nat.add_mul,Nat.one_mul];omega)

/- Right powers are built once and kept as a typed stack. The left
   Horner pass then consumes the stack without recomputing any power.
   Degree d uses d right and d left calls, and d+1 diagonal scans. -/
theorem horner (d:Nat) (hw:Small bank.B N) (a:Executes mode cl bank N head A R F)
    (b:Executes mode cl bank N head B N 0) (l:∀i,Has (A i) (B i) (C i) d):
    Executes mode cl bank N head C
      (fun i=>2*d*R i+2*(d+1)*N i) (fun i=>2*d*F i):=by
  obtain ⟨P,h,eq⟩:=build l
  rw [←eq]
  let K:=bank.comap (Prod.fst:ι×Line→ι)
  have go (n j:Nat) (e:n+j=d) {s:Ty} {env:(ι×Line)→s.Cell}
      (hh:(antimix mode K env).Now hdr (fun i=>head i.1))
      (top:(antimix mode K env).Now (ary cl) (fun i=>Tape.tab (N i.1) ((A i.1^j) i.2)))
      (view:∀r<j,(antimix mode K env).Now (ary cl)
        (fun i=>Tape.tab (N i.1) (B i.1 ((A i.1^r) i.2)))):
      Able mode K s (ary cl) env (fun i=>Tape.tab (N i.1) (P 0 i.1 i.2))
        (fun i=>(d+n)*R i.1+(d+n+2)*N i.1) (fun i=>(d+n)*F i.1):=by
    induction n using Nat.strongRecOn generalizing j s with
    | ind n ih=>
      have z:=runAt b Prod.fst hh top
      have input:(held z).Now _ _:=Can.first
      have next:∀r<j+1,(held z).Now (ary cl)
          (fun i=>Tape.tab (N i.1) (B i.1 ((A i.1^r) i.2))):=by
        intro r hr
        by_cases q:r=j
        · subst r;exact Can.second
        exact input.then_do (view r (by omega))
      cases n with
      | zero=>
        have step:=h.fold hw a (input.then_do hh) (fun r hr=>next r (by omega))
        exact (z.save step).mono (fun _=>by dsimp;simp only [Nat.add_mul,Nat.one_mul];omega)
          (fun _=>by simp)
      | succ n=>
        have t:=runAt a Prod.fst (input.then_do hh) (input.then_do top)
        have y:(held t).Now _ _:=Can.first
        have k:=ih n (by omega) (j+1) (by omega) (y.then_do (input.then_do hh))
          (by simp only [←power]; exact Can.second) (fun r hr=>y.then_do (next r hr))
        exact (z.save (t.save k)).mono
          (fun _=>by simp only [Nat.add_mul,Nat.one_mul];omega)
          (fun _=>by dsimp;simp only [Nat.add_mul,Nat.one_mul];omega)
  let input (i:ι×Line):=(head i.1,Tape.tab (N i.1) i.2)
  have t:=go d 0 rfl (env:=input) (s:=p hdr (ary cl)) Can.first Can.second (fun _ h=>by omega)
  exact t.mono (fun _=>by dsimp;rw [Nat.two_mul,Nat.two_mul];simp only [Nat.add_mul,Nat.one_mul];omega)
    (fun _=>by dsimp;rw [Nat.two_mul];exact Nat.le_refl _)
end Ladder

end Pro8.Binary
end

section
open Pro8 Pro8.JointSelector Pro8.Bare Pro8.Shear
namespace Pro8.Mark204
variable [σ:Venue]
/- Build each slice as a circuit of commuting two-bit operations.
   The full-width circuit is identified with K on the Walsh basis. -/
def across (A:Nat→Op):Nat→Op
  | 0=>1
  | j+1=>A j*across A j

def residueBit (f h n:Nat):Op:=
  (2:σ.K)⁻¹ • ((1:Op)+Match.flip (h+n)+Match.flip (h+f+n)-
    Match.flip (h+n)*Match.flip (h+f+n))

def slice (f h:Nat):Nat→Op:=across (residueBit f h)
def low (f h:Nat):Op:=slice f h (f-1)
def hit (f i:Nat) : Op :=Match.flip (2*f*i+f-1) * low f (2*f*i)
def hits (f A:Nat) : Op :=S (hit f) A
def sign (j t:Nat):σ.K:=if t.testBit j then -1 else 1
def spare (f i:Nat):Nat:=2*f*i+f+(f-1)
def Y (f A:Nat):Op:=ChargedChart.diag (fun t=>P (fun i=>sign (spare f i) t) A)
/- Project away only the highest bit of the second half. The exterior
   clock will annihilate the unwanted constant term of the first half. -/
def filtered (p f A:Nat):Op:=T p f+Y f A*T p f*Y f A


theorem sliceZero (f h:Nat):slice f h 0=1:=rfl
theorem sliceStep (f h n:Nat):slice f h (n+1) =
    ((2:σ.K)⁻¹ • ((1:Op)+Match.flip (h+n)+Match.flip (h+f+n)-
       Match.flip (h+n)*Match.flip (h+f+n))) * slice f h n:=rfl

open Pro9.B10.Sparse
variable [Venue.Char0]

omit [Venue.Char0] in
private theorem flipRead {n j:Nat} (l:j<n) (x:Line) (t:Nat):
    Slab.H n 0 (Match.flip j x) t=sign j t*Slab.H n 0 x t:=by
  have p:=shift_read (Nat.pow_lt_pow_right (by decide:1<2) l) (show 0+n≤n by omega) x t
  simpa [Match.flip,shift,update,field,Halo.toggle l,Nat.testBit_mod_two_pow,l,sign,
    WeightedAdjacency.flip,pull] using p

private theorem readPair (u:σ.K) (a b:Bool):
    (2:σ.K)⁻¹*(u+(if a then  -1 else 1)*u+(if b then -1 else 1)*u-
      (if a then -1 else 1)*((if b then -1 else 1)*u))=
      (if a && b then -1 else 1)*u:=by
  apply cancel two_ne_zero
  rw [←mul_assoc,mul_inv_cancel two_ne_zero,one_mul,twomul]
  cases a <;> cases b <;> simp only [Bool.and_true,Bool.and_false,Bool.false_eq_true,
    ite_true,ite_false,neg_mul,one_mul,opp,sub_eq_add_neg,add_assoc,
    Lean.Grind.AddCommGroup.add_neg_cancel,plus_zero,add_zero]

theorem sliceRead {d f h n:Nat} (fit:h+f+n≤d) (x:Line) (t:Nat):
    Slab.H d 0 (slice f h n x) t=chi n (t/2^h) (t/2^(h+f))*Slab.H d 0 x t:=by
  induction n with
  | zero=>rw [sliceZero,Op.one_apply,chi,unit,one_mul]
  | succ n ih=>
    rw [sliceStep]
    simp only [Op.mul_apply,Op.smul_apply,Op.sub_apply,Op.add_apply,Op.one_apply,
      Op.map_smul,Op.map_sub,Op.map_add,Pi.smul_apply,Pi.sub_apply,Pi.add_apply,
      flipRead (by omega:h+n<d),flipRead (by omega:h+f+n<d),sign]
    rw [readPair,ih (by omega),chi,chi,times,Nat.testBit_div_two_pow,Nat.testBit_div_two_pow,
      Nat.add_comm n,Nat.add_comm n,mul_left_comm,←mul_assoc]

theorem sliceInv (f h n:Nat):slice f h n*slice f h n=1:=by
  refine H_compare (h+f+n) fun x=>funext fun t=>?_
  rw [Op.mul_apply,sliceRead (Nat.le_refl _),sliceRead (Nat.le_refl _),←mul_assoc,
    chi_unit,one_mul,Op.one_apply]

theorem sliceK (f h:Nat):slice f h f=K f h:=by
  refine H_compare (h+2*f) fun x=>funext fun t=>?_
  rw [sliceRead (by omega),K_read (Nat.le_refl _),frequency,field,field,Slab.chi_trunc,
    chi_swap _ _ (_%_),Slab.chi_trunc,chi_swap]

end Pro8.Mark204
end

section
open Venue hiding cat
section
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart
namespace Pro8.Match.Arc
open WeightedAdjacency (same_bit)
open JordanWigner (gamma)
noncomputable section
variable [σ:Venue] (q:Arc) {i j:Nat}
/- The four-way tree, with signed address routing.
A source-count commutator retains and orients the matching parents.
Conjugating by the matching involution adds exactly the child bit flip.
The two gauges supply the intervening signs. -/
def polarity (x i:Nat) : σ.K := if x.testBit i then 1 else -1
def aimed (j:Nat) : Op := diag (fun x=>polarity x j)*Match.flip j
def sourceCount (x:Nat) := S (fun i=>if q.A i=0 ∧ x.testBit i then (1:σ.K) else 0) q.R
def enter63 := pull q.C * diag (fun x=>q.J x q.R)
def leave := diag (fun x=>q.J x q.R) * pull q.C

theorem routed (hi:i<q.R)(a:q.A i=0):
    q.enter63 * aimed i * q.leave=gamma i*gamma (q.p i):=by
  have s (x:Nat):q.J (q.C x) q.R*q.J (WeightedAdjacency.flip (q.C x) i) q.R*polarity x i=
    WeightedAdjacency.signed x i*(-WeightedAdjacency.signed x (q.p i)):=by
    rw [q.gauge hi a,q.twice,I,sign,WeightedAdjacency.signed_push,polarity]
    cases x.testBit i <;>simp [mul_neg,neg_mul,mul_one]
  refine Op.point fun f x=>?_
  simp only [enter63,leave,aimed,Op.mul_apply,diag_apply,Match.flip,pull,gamma,JordanWigner.apply,
    Nat.pow_zero,Nat.div_one,Nat.zero_add,q.moved hi a,q.twice,CliffordCNOT.signs,ite_eq_left (q.bounds hi).1]
  rw [show polarity (q.C x) i=polarity x i by rw [polarity,polarity,q.stable _ hi a],←mul_assoc (WeightedAdjacency.signed x i),←s]
  ac0

def cube (k:Nat):Op:=S Match.flip k
def bitMask (i:Nat):Op:=diag (fun x=>if x.testBit i then 1 else 0)
theorem change_bit {k:Nat} (hi:i<k):
    Path.ad (bitMask i) (cube k)=aimed i:=by
  rw [Path.ad,cube,S_lmul,S_mul,←S_sub,S_pick hi]
  · refine Op.point fun f x=>?_
    simp only [bitMask,Match.flip,aimed,Op.sub_apply,Pi.sub_apply,Op.mul_apply,diag_apply,pull,
      polarity,WeightedAdjacency.flip,Nat.testBit_xor,Nat.testBit_two_pow,decide_true,Bool.xor_true]
    cases x.testBit i <;>
      simp [sub_eq_add_neg,zero_mul,neg_mul,one_mul,Lean.Grind.AddCommGroup.neg_zero,plus_zero,add_zero]
  intro j hj h
  refine Op.point fun f x=>?_
  simp only [bitMask,Match.flip,Op.sub_apply,Pi.sub_apply,Op.mul_apply,diag_apply,pull,
    same_bit x h,diagonal,Op.zero_apply,Pi.zero_apply]

theorem ordinary_match:
    q.run=q.enter63*Path.ad (diag q.sourceCount) (cube q.k)*q.leave:=by
  have d:diag q.sourceCount=S (fun i=>if q.A i=0 then bitMask i else 0) q.R:=by
    refine Op.point fun f x=>?_
    rw [diag_apply,sourceCount,S_mul,Op.sum_apply]
    refine S_congr fun i _=>?_
    by_cases a:q.A i=0 <;>simp [a,bitMask,diag_apply,zero_mul]
  rw [d,Path.ad,S_mul,S_lmul,←S_sub,S_lmul,S_mul,run]
  refine S_congr fun i hi=>?_
  by_cases a:q.A i=0
  · rw [ite_eq_left a,ite_eq_left a,←q.routed hi a,
      ←change_bit (Nat.lt_trans (q.bounds hi).1 (q.bounds hi).2.1)]
    rfl
  simp [a,mul_zero,zero_mul,diagonal]
end
end Pro8.Match.Arc
end

namespace Pro8.MarkerBits
open JointSelector ChargedChart Bare Shear
open JordanWigner (gamma)
open WeightedAdjacency (signed flip)
noncomputable section
variable [σ:Venue] {q i:Nat}
def move (q u x:Nat):=x ^^^ (2^q*u)
omit σ in
theorem low (q u x:Nat):move q u x%2^q=x%2^q:=by
  rw [move,Nat.xor_mod_two_pow,Nat.mul_mod_right,xor_zero]

omit σ in
theorem top (hi:i<q)(x:Nat):flip x i/2^q=x/2^q:=by
  rw [WeightedAdjacency.flip,Nat.xor_div_two_pow,Nat.div_eq_of_lt
      (Nat.pow_lt_pow_right (by decide) hi),xor_zero]

omit σ in
theorem same (q u x:Nat)(v:Nat→Nat):
    Hinge.comb (move q u x) v q=Hinge.comb x v q:=by
  have e (j:Nat)(hj:j<q):(move q u x).testBit j=x.testBit j:=by
    simpa [Nat.testBit_mod_two_pow,hj] using congrArg (fun t:Nat=>t.testBit j) (low q u x)
  suffices ∀r≤q,Hinge.comb (move q u x) v r=Hinge.comb x v r from this q (Nat.le_refl _)
  intro r hr
  induction r with
  | zero=>rfl
  | succ r ih=>rw [Hinge.comb,Hinge.comb,e r hr,ih (Nat.le_of_lt hr)]

omit σ in
theorem toggle (hi:i<q)(x:Nat)(v:Nat→Nat):
    Hinge.comb (flip x i) v q=Hinge.comb x v q ^^^ v i := by
  simpa only [Label.Motion.pulse,ite_eq_left hi] using Label.Motion.toggle v x i q

omit σ in
theorem crossed (q u x i:Nat):flip (move q u x) i=move q u (flip x i):=by
  unfold move WeightedAdjacency.flip
  rw [xor_assoc,xor_comm (2^q*u),←xor_assoc]

omit σ in
theorem shiftXor (q u v:Nat):2^q*(u ^^^ v)=(2^q*u) ^^^ (2^q*v):=by
  have d:=Nat.mod_add_div (2^q*u ^^^ 2^q*v) (2^q)
  rw [Nat.xor_mod_two_pow,Nat.xor_div_two_pow,Nat.mul_mod_right,Nat.mul_mod_right,
    Nat.mul_div_cancel_left _ (two_pow_pos _),Nat.mul_div_cancel_left _ (two_pow_pos _),
    xor_self,Nat.zero_add] at d
  exact d

omit σ in
theorem twice (q u v x:Nat):move q (u ^^^ v) (move q u x)=move q v x:=by
  rw [move,move,move,shiftXor,←xor_assoc,xor_assoc x,xor_self,xor_zero]

end
end Pro8.MarkerBits
end

section
open Nat (two_pow_pos le_of_lt le_refl)
open Ty Bench
open Venue hiding cat
namespace Pro8.MarkerBits
open JointSelector ChargedChart Bare Shear MixedLifts
noncomputable section
variable [σ:Venue] {mode:Bool} {cl:Paint} {ι:Type u} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {k q b N U F:ι→Nat} {v:ι→Nat→Nat}
omit σ in
theorem markerOnly (q x:Nat)(v:Nat→Nat):
    Hinge.comb (x%2^q) v q=Hinge.comb x v q:=by
  suffices ∀r≤q,Hinge.comb (x%2^q) v r=Hinge.comb x v r from this q (le_refl _)
  intro r hr
  induction r with
  | zero=>rfl
  | succ r ih=>rw [Hinge.comb,Hinge.comb,ih (le_of_lt hr)];simp [Nat.testBit_mod_two_pow,show r<q from hr]

theorem halves [Venue.Char0] {A B:ι→Op} {V G:ι→Nat}
    (hw:Small bank.B N) (x:Executes mode cl bank N head A U F)
    (y:Executes mode cl bank N head B V G):
    Executes mode cl bank N head (fun i=>(2:σ.K)⁻¹ • (A i+B i))
      (fun i=>U i+V i+N i) (fun i=>F i+G i):=by
  have t:=(x.fork y).comp (Able.of_can (PathPaid.scaledAdd (cl:=cl) (b:=⟨_,_,_⟩)
    (hw.reindex Prod.fst) ((Can.one.add Can.one).inv fun _=>by change (1:σ.K)+1≠0;rw [←two_add];exact two_ne_zero)
    Can.first Can.second true))
  refine (t.cong (fun _=>rfl) (fun i=>?_)).mono (fun _=>le_refl _) (fun _=>by simp)
  apply congrArg (Tape.tab _)
  change ((1:σ.K)+1)⁻¹ • (A i.1 i.2+B i.1 i.2)=_
  rw [←two_add]
  rfl
end
end Pro8.MarkerBits
end
