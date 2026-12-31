/-
Adapted from MarkClock.lean by Halit Ziya KARTAL, Logception3 (PR 450), Apache-2.0.
This file retains the definitions and lemmas used in the exact DFT proof.
-/
prelude
import Submission.CubeOps
import Submission.SparseWalsh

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

theorem power (X:Op) (j:Nat):X*X^j=X^(j+1):=by rw [Nat.add_comm,pow_add,pow_one]
end
end Pro8.ShortMark
end

section
open Pro8 JointSelector Bare ChargedChart MixedLifts ShortMark
namespace Pro8.Binary
variable [σ:Venue]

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
open Venue hiding cat
section
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart
namespace Pro8.Match.Arc
open WeightedAdjacency (same_bit)
open JordanWigner (gamma)
noncomputable section
variable [σ : Venue]

def cube (k:Nat):Op:=S Match.flip k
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
end
end Pro8.MarkerBits
end
