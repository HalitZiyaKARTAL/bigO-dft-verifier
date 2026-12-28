prelude
import Submission.SparseWalsh

section
open Nat (le_of_lt mul_le_mul_left pow_le_pow_right)
namespace Pro8.Hinge
open Nat OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing Venue Shear Slab
section
variable [F:Venue] {n j:Nat}
theorem P0 {f:Nat→F.K}(l:j<n)(e:f j=0):P f n=0:=by
 induction n with
 |zero=>omega
 |succ n ih=>rw [times];by_cases h:j=n;subst j;rw [e,mul_zero];rw [ih (by omega),zero_mul]
end
section
open Bench Ty Pro9.B10.Sparse
variable [Venue] {m:Bool} {ι:Type _} {b:Bench m ι} {k n x i a u d h r j q y:ι→Nat}
theorem ck (N:b.PolyWord n)(I:b.PolyWord i)(X:b.PolyWord x)
 (s:Small b.size fun t=>2^(n t*k t)) (l:∀t,i t<k t):
 b.PolyWord fun t=>chunk (n t) (x t) (i t):=
 (X.div ((N.mul I).pow2 (s.mono fun t=>pow_le_pow_right (by decide)
  (mul_le_mul_left _ (le_of_lt (l t)))))).residue (N.pow2 (s.mono fun t=>
   pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (l t)))))
end
end Pro8.Hinge
end

section
open Nat (le_add_right le_mul_of_pos_right le_of_eq le_of_lt le_refl lt_of_lt_of_le mod_lt
  mul_le_mul_left mul_succ ne_of_gt pow_le_pow_right two_pow_pos)
section
open OAI.PowerSaving.RAM.SumRing
noncomputable section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
universe u
namespace Pro8

section
open Shear

namespace Walk
open Hinge (chunk pack liftS)
variable {i j k h x L q t:Nat} {n r:Nat→Nat}
theorem inWord (L g j:Nat):chunk L g j<2^L:=mod_lt _ (two_pow_pos _)

variable [σ:Venue]
omit σ in
theorem part (c:Nat→Nat) (hi:i<q):c i≤Bill.total c q:=by
 induction q with
 | zero=>omega
 | succ q ih=>
   rw [Bill.Prefix.step]
   by_cases e:i=q
   · subst i;exact Nat.le_add_left ..
   · exact (ih (by omega)).via (le_add_right ..)
def Honest (L d t:Nat):Prop:=2^L=d+1 ∧ t=3*d
def active (L b h:Nat):=Bill.total (fun j=>if chunk L b j=0 then 0 else 1) h

variable {d a y c b:Nat}

def gate (i j:Nat)(w:σ.K):σ.K:=if i≤j ∧ j≤i+1 then w else 0
def blend (s:Bool) (r i:Nat) (u v:σ.K) : σ.K:=
 if i=0 then (if s then u else 2⁻¹*(u+v)) else if i=r then 2⁻¹*(u-v) else 0
def tree (L t x:Nat) (s:Bool) : Nat→Nat→Nat→σ.K
 |0,r,_=>if r=0 then 1 else 0
 |h+1,r,y=>
   let c:=t-(h+1)
   let z:=tree L t x s h
   let i:=chunk L x h
   if r=0 then (if i=0 then z r (y+2) else 0) else
     blend s r i (z r (y+2)+gate y c (z (r-1) (c+1))) (z r y-gate c y (z (r-1) (c+1)))

def score (L d t x:Nat):σ.K:=tree L t x false t d 0
def share (L d t x:Nat):σ.K:=tree L t x true t d 0
def still (r a y c:Nat):σ.K:=if a=0 then
 (if r=0 then 1 else if y<c then 2 else if y=c then 1 else 0) else 0

theorem drift (a c y:Nat) {r:Nat} (p:r≠0) :
 still r a (y+2) (c+1)+gate y c (still (r-1) a (c+1) (c+1))=still r a y c ∧
 still r a y (c+1)-gate c y (still (r-1) a (c+1) (c+1))=still r a y c:=by
 refine ⟨?_,Eq.symm (apart ?_)⟩
 all_goals
   by_cases e:a=0 <;> simp [still,gate,p,e]
   repeat' first | rfl | rw [add_zero] | rw [plus_zero] | rw [←two_add] | omega | split

theorem slack (m:h≤t) {r:Nat} (l:r+2*active L x h+(t-h)≤h+y) :
 tree L t x true h r y=still r (active L x h) y (t-h):=by
 induction h generalizing r y with
 |zero=>
   rw [tree,active,Bill.Prefix.start,still]
   by_cases z:r=0
   · simp [z]
   rw [ite_eq_right z,ite_eq_left rfl,ite_eq_right z,ite_eq_right (by omega),ite_eq_right (by omega)]
 |succ h ih=>
   let c:=t-(h+1)
   have k:t-h=c+1:=by unfold c;omega
   let i:=chunk L x h
   let a:=active L x h
   have e:active L x (h+1)=a+(if i=0 then 0 else 1):=Bill.Prefix.step ..
   have u (r y:Nat) (p:r+2*a+c+1≤h+y):
      tree L t x true h r y=still r a y (c+1):=by
     rw [←k];exact ih (by omega) (by rw [k];omega)
   rw [e] at l
   rw [e,tree]
   by_cases z:r=0
   · rw [ite_eq_left z]
     by_cases g:i=0
     · rw [ite_eq_left g,ite_eq_left g,Nat.add_zero,u _ _ (by omega)]
       simp [still,z]
     rw [ite_eq_right g,ite_eq_right g];simp [still]
   have p:tree L t x true h r (y+2)+gate y c (tree L t x true h (r-1) (c+1))=still r a y c:=by
     rw [u _ _ (by omega),←(drift a c y z).1]
     by_cases w:y≤c∧c≤y+1
     · rw [u (r-1) _ (by omega)]
     simp [gate,w]
   rw [ite_eq_right z,p,blend]
   by_cases v:i=0
   · rw [ite_eq_left v,ite_eq_left v,Nat.add_zero];rfl
   rw [ite_eq_right v,ite_eq_right v]
   rw [ite_eq_right v] at l
   have q:tree L t x true h r y-gate c y (tree L t x true h (r-1) (c+1))=still r a y c:=by
     rw [u _ _ (by omega),←(drift a c y z).2]
     by_cases w:c≤y∧y≤c+1
     · rw [u (r-1) _ (by omega)]
     simp [gate,w]
   rw [q,diagonal,mul_zero]
   simp [still]

theorem seed (a:Honest L d t) (l:active L b t≤d):
 share L d t b=(if active L b t=0 then 1 else 0):=by
 rw [share,slack (le_refl _) (by have:=a.2;omega)]
 unfold still;simp

theorem initial (a:Honest L d t) (z:active L b t=0) : share L d t b=1:=
 (seed a (by omega)).trans (ite_eq_left z)
theorem swept (a:Honest L d t) (z:0<active L b t) (l:active L b t≤d):share L d t b=0:=
 (seed a l).trans (ite_eq_right (ne_of_gt z))
theorem earlier (p:x<2^(L*h))(i t:Nat)(s:Bool):
 tree L t (i*2^(L*h)+x) s h=tree L t x s h:=by
 suffices ∀j,j≤h→tree L t (i*2^(L*h)+x) s j=tree L t x s j from this h (le_refl _)
 intro j
 induction j with
 |zero=>intro;rfl
 |succ j ih=>intro l;funext n y;rw [tree,tree,low p i l,ih (by omega)]

theorem scaled (a:σ.K) (r i:Nat) (u v:σ.K):
 a*blend false r i u v=blend false r i (a*u) (a*v):=by
 unfold blend
 split
 · simp only [Bool.false_eq_true,↓reduceIte];rw [mul_left_comm,left_distrib]
 split;rw [mul_left_comm,mminus];rw [mul_zero]

theorem guarded (a:σ.K) (i j:Nat) (v:σ.K):a*gate i j v=gate i j (a*v):=by
 unfold gate;split;rfl;rw [mul_zero]

theorem reflect (g:Nat→σ.K) (e:g 0=1) (f:∀i,g i=1 ∨ g i= -1 ∧ i≠0)
 (l:h≤t) {r y z:Nat} (v:g r=1 ∧ z=y ∨ g r= -1 ∧ r≠0 ∧ y+z=2*(t-h)) :
 P (fun j=>g (chunk L x j)) h * tree L t x false h r z=
 P (fun i=>g (i+1)) r * tree L t x false h r y:=by
 induction h generalizing r y z with
 |zero=>rw [tree,tree,unit];split;subst r;rw [unit];rw [mul_zero,mul_zero]
 |succ h ih=>
   let c:=t-(h+1)
   let A:=P (fun i=>g (chunk L x i)) h
   let B i:=P (fun j=>g (j+1)) i
   let T:=tree L t x false h
   have u (r):A*T r (c+1)=B r*T r (c+1):=ih (by omega)
    ((f r).imp (fun a=>⟨a,rfl⟩) (fun a=>⟨a.1,a.2,by unfold c;omega⟩))
   rw [tree,tree,times]
   by_cases k:r=0
   · subst r
     have zy:z=y:=v.elim And.right fun h=>False.elim (h.2.1 rfl)
     subst z
     simp only [↓reduceIte]
     split
     · rw [show g (chunk L x h)=1 by rw [show chunk L x h=0 by assumption,e],mul_one]
       exact ih (by omega) (.inl ⟨e,rfl⟩)
     rw [mul_zero,mul_zero]
   rw [ite_eq_right k,ite_eq_right k]
   have W:A*T (r-1) (c+1)=B r*(g r*T (r-1) (c+1)):=by
     rw [u,←mul_assoc];congr 1
     have q:B r=B (r-1)*g r:=by rw [show r=(r-1)+1 by omega];unfold B;rw [times];simp
     rw [q,mul_assoc]
     rcases f r with h|⟨h,_⟩
     · rw [h,one_mul,mul_one]
     rw [h,neg_mul,one_mul,mul_neg,mul_neg,opp,mul_one]
   rw [mul_comm A,mul_assoc,scaled A,scaled (B r),left_distrib,guarded,mminus,guarded,left_distrib (B r),guarded,
     mminus (B r),guarded,W]
   rcases v with ⟨v,rfl⟩|⟨v,_,w⟩
   · rw [v,one_mul]
     have w (j):A*T r j=B r*T r j:=ih (by omega) (.inl ⟨v,rfl⟩)
     rw [w,w z]
     unfold blend
     split
     · rename_i t;rw [t,e,one_mul]
     split
     · rename_i t;rw [t,v,one_mul]
     exact mul_zero _
   have a:A*T r (z+2)=B r * T r y:=ih (by omega) (.inr ⟨v,k,by omega⟩)
   have b:A*T r z=B r * T r (y+2):=ih (by omega) (.inr ⟨v,k,by omega⟩)
   have j (r s u v:Nat)(x:σ.K)(h:(r≤s∧s≤r+1)↔(u≤v∧v≤u+1)):
      gate r s (-x)= -gate u v x:=by
     unfold gate;simp only [h];split;rfl;rw [←zero_sub,diagonal]
   rw [a,b,v,neg_mul,one_mul,mul_neg,j z c c y _ (by unfold c;omega),j c z y c _ (by unfold c;omega),
       ←sub_eq_add_neg,sub_eq_add_neg (B r * T r (y+2)),opp]
   unfold blend
   split
   · rename_i m;rw [m,e,one_mul];simp only [Bool.false_eq_true,↓reduceIte];rw [add_comm]
   split
   · rename_i m;rw [m,v,neg_mul,one_mul,←mul_neg,oppminus]
   exact mul_zero _

theorem parity (g:Nat→σ.K) (e:g 0=1) (f:∀i,g i*g i=1) (p:score L d t x≠0) :
 P (fun j=>g (chunk L x j)) t=P (fun i=>g (i+1)) d:=by
 have v (i):g i=1 ∨ g i= -1 ∧ i≠0:=by
   by_cases l:g i=1
   · exact .inl l
   refine .inr ⟨cancel (show g i-1≠0 from fun h=>l (subnull h)) ?_,fun q=>l (q ▸ e)⟩
   rw [mul_comm _ (g i),mminus,f,mul_one,mul_neg,mul_one,oppminus]
 refine cancel p ?_
 rw [mul_comm (score ..),mul_comm (score ..)]
 exact reflect g e v (le_refl t) ((v d).imp (fun a=>⟨a,rfl⟩) (fun a=>⟨a.1,a.2,by omega⟩))

variable [Char0]
section
open Bare
variable {m:Bool} {ι:Type _} {b:Bench m ι} {x y i z L q h d t:ι→Nat}
structure Data (b:Bench m ι) (L d t:ι→Nat):Prop where
 bits:b.PolyWord L
 n:b.PolyWord d
 total:b.PolyWord t
 honest:∀s,Honest (L s) (d s) (t s)
 room:Small b.size fun s=>2^(L s*t s)

namespace Data
variable (p:Data b L d t)
include p
section
omit [Char0]
theorem pull {κ:Type _}{a:Bench m κ}{f:κ→ι} (e:a.PolyReads b f):
 Data a (fun j=>L (f j)) (fun j=>d (f j)) (fun j=>t (f j)):=
 ⟨draw e p.bits,draw e p.n,draw e p.total,fun _=>p.honest _,(p.room.reindex f).trans e.size⟩
theorem letters:b.PolyWord fun i=>2^L i:=
 p.bits.pow2 ((p.n.add (.wc 1)).small.mono fun i=>le_of_eq (p.honest i).1)
theorem word (X:b.PolyWord x) (I:b.PolyWord i) (l:∀s,i s<t s):
 b.PolyWord fun s=>chunk (L s) (x s) (i s):=Hinge.ck p.bits I X p.room l
end

end Data
end

end Walk
end

section
open Shear Walk

namespace Label
open Hinge (chunk pack take bound)
theorem walk_prefix (L x j:Nat):
 x%2^(L*(j+1))=x%2^(L*j)+2^(L*j)*chunk L x j:=by
 conv=>lhs;rw [mul_succ,Nat.pow_add,←Nat.mod_add_div (x%(2^(L*j)*2^L)) (2^(L*j)),
   Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self]
 rfl

theorem stitch (L x n:Nat):pack L n (chunk L x)=x%2^(L*n):=by
 induction n with
 | zero=>simp [pack,Bill.Prefix.start,Nat.mod_one]
 | succ n ih=>rw [pack,Bill.Prefix.step,←pack,ih,walk_prefix]

theorem unpack {L x y t:Nat}(p:x<2^(L*t))(q:y<2^(L*t)) :
 (∀j<t,chunk L x j=chunk L y j)↔x=y:=by
 constructor
 · intro e
   rw [←Nat.mod_eq_of_lt p,←Nat.mod_eq_of_lt q,←stitch,←stitch]
   exact Bill.congr_total fun j hj=>by rw [e _ hj]
 · rintro rfl;exact fun _ _=>rfl

structure Panel where
 a:Nat
 H:Nat
 L:Nat
 b:Nat
namespace Panel
variable (c:Panel)
def d:=2^c.L-1
def t:=3*c.d
def J:=c.H+3
def r:=1+(c.L+c.J)
def P:=2^c.r
def m:=ListCode64.queries c.a
def f:=c.d*c.b
def volume:=2^(c.r*c.t)
def count:=2^(c.L*c.t)
def s (x j:Nat):=active c.L x j
def pick (x j:Nat):=chunk c.L x j
def atV (w j:Nat):=chunk c.r w j
def quiet (x w v:Nat):Prop:=∀j<c.t,c.pick x j=0→c.atV w j=c.atV v j

theorem honest:Honest c.L c.d c.t:=⟨by unfold d;have:=two_pow_pos c.L;omega,rfl⟩
variable {c} {w v y x b i u j:Nat}

variable (c)

variable {c}

section
variable [σ:Venue]
open Bare
variable {m:Bool} {ι:Type _} {b:Bench m ι} {x i z h j u v w:ι→Nat} {c:ι→Panel}

structure Gear (b:Bench m ι) (c:ι→Panel):Prop where
 a:b.PolyWord fun t=>(c t).a
 H:b.PolyWord fun t=>(c t).H
 data:Walk.Data b (fun t=>(c t).L) (fun t=>(c t).d) (fun t=>(c t).t)
 width:Small b.size fun t=>(c t).volume
 carry:Small b.size fun t=>2^(c t).t
 key:Small b.size fun t=>2^(c t).a

namespace Gear
variable (g:Gear b c)
include g
theorem moved {κ:Type _}{a:Bench m κ}{f:κ→ι} (e:a.PolyReads b f):
 Gear a (fun j=>c (f j)):=
 ⟨draw e g.a,draw e g.H,g.data.pull e,(g.width.reindex f).trans e.size,
   (g.carry.reindex f).trans e.size,(g.key.reindex f).trans e.size⟩
theorem J:b.PolyWord fun i=>(c i).J:=g.H.add (.wc 3)
theorem r:b.PolyWord fun i=>(c i).r:=(WordIn.wc 1).add (g.data.bits.add g.J)
theorem mword:b.PolyWord fun i=>(c i).m:=(g.a.pow2 g.key).sub (.wc 1)
theorem Pword (h:∀i,0<(c i).t):b.PolyWord fun i=>(c i).P:=
 g.r.pow2 (g.width.mono fun i=>pow_le_pow_right (by decide)
   (le_mul_of_pos_right _ (h i)))
theorem atWord (Y:b.PolyWord x)(I:b.PolyWord i)(l:∀t,i t<(c t).t):
 b.PolyWord fun t=>(c t).atV (x t) (i t):=Hinge.ck g.r I Y g.width l
theorem rank (B:b.PolyWord x)(J:b.PolyWord j)(l:∀i,j i≤(c i).t):
 b.PolyWord fun i=>(c i).s (x i) (j i):=by
 let e:=PolyReads.scan b j
 have D:=(g.moved e).data.word (draw e B) (scanIndex J) fun y=>lt_of_lt_of_le y.hj (l _)
 exact sumWord J J.small _ (iteN (Decides.eq D (.wc 0)) (.wc 0) (.wc 1))

omit σ g in
theorem sBound (c:Panel)(x j:Nat):c.s x j≤j:=
 (Bill.total_le (b:=fun _=>1) (fun _ _=>by split <;> omega)).via
 (le_of_eq ((Bill.constant ..).trans (Nat.mul_one _)))

end Gear
end
end Panel
end Label
end

end Pro8
end
end
end
open Nat (le_add_right le_of_lt le_refl lt_of_lt_of_le lt_succ_of_lt mod_lt pow_le_pow_right
  two_pow_pos xor_assoc xor_comm xor_self xor_zero)
open OAI.PowerSaving.RAM.SumRing
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty
open Venue hiding cat

namespace Pro8.Tree
open JointSelector ChargedChart Shear
open JordanWigner (gamma)
noncomputable section
variable [σ:Venue] {i j k:Nat}
def oddWord (k:Nat):=2*2^(2*(k/2))/3
def pin (k:Nat):=diag (chi k (oddWord k))
def bar (k i:Nat):=if i%2=1 then pin k*gamma i else gamma i
theorem unitSeal (k:Nat):pin k*pin k=1:=by
 refine Op.point fun f x=>?_
 rw [pin,Op.mul_apply,diag_apply,diag_apply,←mul_assoc,chi_unit,one_mul];rfl
theorem commute (hi:i<k):gamma i*pin k=twist i (pin k*gamma i):=by
 have step (a:Nat):2^(a+1)%6=2+2*(a%2):=by
  induction a with
  | zero=>rfl
  | succ a ih=>rw [Nat.pow_succ,Nat.mul_mod,ih,show 2%6=2 from rfl];rcases Nat.mod_two_eq_zero_or_one a with h|h <;>rw [h,show (a+1)%2=1-a%2 by omega,h] <;>rfl
 have a:(oddWord k).testBit i=decide (i%2=1):=by
  rw [oddWord,Nat.testBit_eq_decide_div_mod_eq,Nat.div_div_eq_div_mul,Nat.mul_comm 3,
   ←Nat.div_div_eq_div_mul,←Nat.pow_succ',show (2*(k/2)).succ=i+(2*(k/2)-i+1) by omega,
   Nat.pow_add,Nat.mul_div_cancel_left _ (two_pow_pos _)]
  have:=step (2*(k/2)-i)
  congr 1;exact propext (by omega)
 have h:chi k (oddWord k) (2^i)=if i%2=1 then -1 else 1:=by
  rw [chi,Label.P_pick hi (by intro j _ ne;simp [Ne.symm ne])]
  simp [a]
 refine Op.point fun f x=>?_
 unfold twist
 split<;>simp only [gamma,Op.mul_apply,pin,diag_apply,JordanWigner.apply,Nat.zero_add,
  WeightedAdjacency.flip,chi_xor,h,Op.neg_apply,Pi.neg_apply] <;>
   simp_all only [ite_true,ite_false,mul_neg,neg_mul,mul_one] <;> rw [mul_left_comm]
theorem legal (k:Nat):Laws k (bar k):=by
 have odd {i}(hi:i<k)(e:i%2=1):pin k*gamma i*pin k= -gamma i:=by
  rw [mul_assoc,commute hi,twist,ite_eq_left e,mul_neg,←mul_assoc,unitSeal,one_mul]
 have even {i}(hi:i<k)(e:¬i%2=1):gamma i*pin k=pin k*gamma i:=(commute hi).trans (ite_eq_right e)
 constructor
 · intro i hi
   unfold bar twist
   split
   · next a=>rw [←mul_assoc,odd hi a,neg_mul,gamma,JordanWigner.square]
   exact JordanWigner.square ..
 intro i hi j hj ne
 have h:gamma i*gamma j= -(gamma j*gamma i):=JordanWigner.skew 0 _ _ ne
 unfold bar
 split <;>rename_i a <;> split <;>rename_i b
 · rw [←mul_assoc,odd hi a,←mul_assoc,odd hj b,neg_mul,neg_mul,h]
 · rw [mul_assoc,←mul_assoc (gamma j),even hj b,mul_assoc,h,mul_neg]
 · rw [←mul_assoc,even hi a,mul_assoc,mul_assoc,h,mul_neg]
 · exact h
def reflect (k:Nat) (X:Op):=(2:σ.K)⁻¹ • ((1+pin k)*X+(pin k-1)*X*pin k)
theorem exchange [Venue.Char0] {r:Nat} (hr:r≤k):
   reflect k (Orbit.standard r)=S (bar k) r ∧ reflect k (S (bar k) r)=Orbit.standard r:=by
 have e (B:Nat→Op)(h:∀i<r,B i*pin k=twist i (pin k*B i)):
     reflect k (S B r)=S (fun i=>if i%2=1 then pin k*B i else B i) r:=by
  rw [reflect,S_lmul,S_lmul,S_mul,←S_add,←Op.sum_smul]
  refine S_congr fun i hi=>?_
  rw [right_distrib,one_mul,mul_assoc _ (B i),h i hi,twist]
  have t: (pin k-1)*(pin k*B i)=B i-pin k*B i:=by rw [Op.sub_mul,←mul_assoc,unitSeal,one_mul,one_mul]
  split
  · rw [mul_neg,t,oppminus,sub_eq_add_neg,show ∀ b c:Op,b+c+(c+ -b)=c+c by intro b c;rw [add_comm c (-b),rotate,add_comm b,neg_add_cancel,plus_zero],←Op.dbl,←Op.smul_mul_smul,inv_mul_cancel two_ne_zero,Op.smul_one]
  rw [t,sub_eq_add_neg,rotate,add_comm (pin k*B i),neg_add_cancel,add_zero,←Op.dbl,←Op.smul_mul_smul,inv_mul_cancel two_ne_zero,Op.smul_one]
 refine ⟨e _ (fun i hi=>commute (lt_of_lt_of_le hi hr)),?_⟩
 have u (i:Nat)(hi:i<r):bar k i*pin k=twist i (pin k*bar k i):=by
  unfold bar
  split
  · rw [mul_assoc,commute (lt_of_lt_of_le hi hr)];unfold twist;split <;> simp only [mul_neg]
  · exact commute (lt_of_lt_of_le hi hr)
 rw [e _ u]
 refine S_congr fun i _=>?_
 unfold bar;split;rw [←mul_assoc,unitSeal,one_mul];rfl
end
end Pro8.Tree
namespace Pro8.Match
noncomputable section
set_option maxHeartbeats 700000
structure Arc where
  k : Nat
  z : Nat
  side : Nat
  large : 4≤k
namespace Arc
open WeightedAdjacency (signed same_bit flip)
open CliffordCNOT (signs sign_square)
variable (q:Arc) {i j r:Nat}
def R:=(q.k+3)/4
def base (i:Nat):=4*i+2*(q.side%2)
def v (i:Nat):=q.base i+(if q.z<2 then q.z else i%2)
def color (i p:Nat):=if i%2=p%2 then 2+(p.log2/2)%2 else p%2
def A (i:Nat):=if 0<q.v i ∧ q.v i<q.k ∧ color i (q.v i)=q.z then 0 else 1
def p (i:Nat):=min (q.k-1) (max 1 (q.v i))
theorem bounds (hi:i<q.R):i<q.p i ∧ q.p i<q.k ∧ q.p i≤4*i+3:=by
  have:=q.large
  unfold R at hi
  unfold p
  have u:4*i≤q.v i ∧ q.v i≤4*i+3:=by unfold v base;split <;>omega
  omega
theorem slot {i}(a:q.A i=0):q.p i=q.v i:=by
 unfold p;unfold A at a;split at a <;>omega
theorem active {i}(a:q.A i=0):4*i≤q.p i ∧ color i (q.p i)=q.z:=by
 rw [q.slot a]
 unfold A at a;split at a
 · exact ⟨by unfold v base;omega,by rename_i t;exact t.2.2⟩
 contradiction
theorem sep (hi:i<q.R)(hj:j<q.R)(a:q.A i=0)(b:q.A j=0):
    q.p i≠j ∧ (q.p i=q.p j → i=j) ∧ (i<j ↔ q.p i<q.p j):=by
  have c:=q.bounds hi;have x:=q.active a
  have d:=q.bounds hj;have y:=q.active b
  refine ⟨?_,by omega,by by_cases i=j;subst j;omega;omega⟩
  rintro rfl
  have h:=x.2.trans y.2.symm
  have g:=Nat.log2_def (q.p (q.p i))
  have w:=Nat.log2_def (q.p (q.p i)/2)
  rw [ite_eq_left (show 2≤q.p (q.p i) by omega),w,ite_eq_left (show 2≤q.p (q.p i)/2 by omega),show q.p (q.p i)/2/2=q.p i by omega] at g
  unfold color at h
  split at h <;> split at h <;>omega
def on (x i:Nat):=q.A i=0 ∧ x.testBit i
instance (x i:Nat):Decidable (q.on x i):=by unfold on;infer_instance
def cut (v:Nat→Nat)(r:Nat):=if q.A r=0 then v r else 0
def mark (x:Nat):=Hinge.comb x (q.cut fun i=>2^q.p i)
theorem step (x:Nat) (v:Nat→Nat) (r:Nat):
 Hinge.comb x (q.cut v) (r+1)=Hinge.comb x (q.cut v) r ^^^ (if q.on x r then v r else 0):=by
  rw [Hinge.comb];by_cases a:q.A r=0 <;>simp [cut,on,a]
def C (x:Nat):=x ^^^ q.mark x q.R
theorem fresh (x:Nat) (h:∀i<r,q.A i=0→q.p i≠j):
    (q.mark x r).testBit j=false:=by
  induction r with
  | zero=>simp [mark,Hinge.comb]
  | succ r ih=>
    unfold mark at *;rw [q.step,Nat.testBit_xor,ih (fun i a=>h i (lt_succ_of_lt a))]
    split
    · next p=>simp [h r (Nat.lt_succ_self r) p.1]
    simp
theorem secure (x:Nat):q.mark x q.R<2^q.k:=by
  apply Nat.lt_pow_two_of_testBit
  intro j h
  exact q.fresh x fun i a _=>Nat.ne_of_lt (lt_of_lt_of_le (q.bounds a).2.1 h)
theorem stable (x:Nat)(hi:i<q.R)(a:q.A i=0):(q.C x).testBit i=x.testBit i:=by
  simp [C,q.fresh (r:=q.R) (j:=i) x fun _ u e=>(q.sep u hi e a).1]
theorem agree {x y:Nat}(v:Nat→Nat)(h:∀i<q.R,q.A i=0→x.testBit i=y.testBit i):
     Hinge.comb x (q.cut v) q.R=Hinge.comb y (q.cut v) q.R:=by
  suffices ∀ r:Nat,r≤q.R→Hinge.comb x (q.cut v) r=Hinge.comb y (q.cut v) r from this _ (le_refl _)
  intro r l
  induction r with
  |zero=>rfl
  |succ r ih=>rw [q.step,q.step,ih (le_of_lt l)];by_cases a:q.A r=0 <;>simp [on,a,h r l]
theorem twice (x:Nat):q.C (q.C x)=x:=by
  have v:=q.agree (x:=q.C x) (y:=x) (fun i=>2^q.p i) (fun _=>q.stable x)
  unfold C mark at *
  rw [v,xor_assoc,xor_self,xor_zero]
theorem moved (hi:i<q.R)(a:q.A i=0)(x:Nat):q.C (flip x i)=flip (flip (q.C x) i) (q.p i):=by
  rw [C,C,mark,mark,show Hinge.comb (flip x i) (q.cut fun i=>2^q.p i) q.R=_ from Label.Motion.toggle _ _ _ _,ite_eq_left hi,Label.Motion.pulse,cut,ite_eq_left a]
  unfold WeightedAdjacency.flip
  rw [←xor_assoc,xor_assoc x,xor_comm (2^i),←xor_assoc]

variable [σ:Venue]
def I (i x:Nat):=sign (i+1) (q.p i) x
def J (x r:Nat):=P (fun i=>if q.on x i then q.I i x else 1) r
theorem sq (i x:Nat):q.I i x*q.I i x=1:=by
  unfold I sign
  rw [show ∀ a b:σ.K,a*b*(a*b)=a*a*(b*b) by intros;ac0,sign_square,sign_square,one_mul]
theorem cross (hi:i<q.R)(x t:Nat):q.I i (flip x t)=if i<t ∧ t<q.p i then -q.I i x else q.I i x:=by
  have:=(q.bounds hi).1
  unfold I sign;rw [signs,signs]
  split <;>split <;>split <;>first|omega|simp only [neg_mul,mul_neg,opp]|rfl
theorem gauge (hi:i<q.R)(a:q.A i=0)(x:Nat):
    q.J x q.R*q.J (flip x i) q.R=q.I i (q.C x):=by
  have g (r:Nat)(hr:r≤q.R):
      q.J x r*q.J (flip x i) r=q.I i (x ^^^ q.mark x r)*(if i<r then 1 else q.I i x):=by
    induction r with
    | zero=>simp [J,unit,mark,Hinge.comb,q.sq,one_mul]
    | succ r ih=>
      rw [J,J,times,times,show ∀ a b c d:σ.K,a*b*(c*d)=a*c*(b*d) by intros;ac0]
      change q.J x r*q.J (flip x i) r*_ = _
      rw [ih (le_of_lt hr),show q.mark x (r+1)=q.mark x r ^^^ _ from q.step ..]
      by_cases h:i=r
      · subst r
        have m (t:Nat):q.I i (t ^^^ 2^q.p i)=q.I i t:=
          (q.cross hi t (q.p i)).trans (ite_eq_right (fun u=>Nat.lt_irrefl _ u.2))
        rw [q.cross hi]
        cases e:x.testBit i <;>simp [on,a,e,WeightedAdjacency.flip,←xor_assoc,m,mul_assoc,q.sq,mul_one,one_mul]
      have d:q.on (flip x i) r=q.on x r:=by simp [on,same_bit x h]
      simp only [d,show (i<r+1)=(i<r) from propext (by omega)]
      by_cases t:q.on x r
      · have z:=(q.sep hr hi t.1 a).2.2
        have k:(r<i ∧ i<q.p r)=(i<q.p r ∧ q.p r<q.p i):=propext (by omega)
        simp only [ite_eq_left t,←xor_assoc,q.cross hr,k]
        rw [show q.I i (x ^^^ q.mark x r ^^^ 2^q.p r)=_ from q.cross hi _ (q.p r)]
        by_cases e:i<q.p r ∧ q.p r<q.p i <;>simp [e,mul_neg,q.sq,mul_one,neg_mul]
      simp [t,mul_one]
  simpa only [ite_eq_left hi,mul_one,C] using g q.R (le_refl _)
end Arc
end
end Pro8.Match
section
variable [σ:Venue]
open Pro8.JointSelector Pro8.Bare Pro8.Shear Pro8.ChargedChart
namespace Pro8.Match
section
variable {f j k p q m i u v : Nat}

open Pro8.Label
open Pro9.B10.Sparse.Rails

def flip (j : Nat) : Op := pull (fun x=>WeightedAdjacency.flip x j)

end
noncomputable section

variable (m f : Nat)

namespace Arc
open JordanWigner (gamma)
variable (q:Arc) {i:Nat}
def run:=S (fun i=>if q.A i=0 then gamma i*gamma (q.p i) else 0) q.R

end Arc
end
end Pro8.Match
end
namespace Pro8.Tree
open OAI.PowerSaving.RAM.Bench Pro8.Bare Pro8.Match
noncomputable section
universe u
section
variable [σ:Venue] {mode : Bool} {ι : Type u} {b : Bench mode ι} {k n x j f i : ι → Nat}

variable {m : ι → Nat}

end
section
variable [σ:Venue]
open Pro8.JointSelector Pro8.ChargedChart
open JordanWigner (gamma)
def spoke (q:Arc):=pin q.k*(Arc.run {q with z:=0}-Arc.run {q with z:=1})-
  (Arc.run {q with z:=2}+Arc.run {q with z:=3})
def term (k z i j:Nat):=if 0<j ∧ j<k ∧ Arc.color i j=z then gamma i*gamma j else 0
theorem run_eq (q:Arc):q.run=S (fun i=>term q.k q.z i (q.base i)+term q.k q.z i (q.base i+1)) q.R:=by
 refine S_congr fun i _=>?_
 have t (j:Nat)(a:q.base i≤j)(b:j≤q.base i+1)(h:q.v i≠j):term q.k q.z i j=0:=by
  unfold term Arc.color;unfold Arc.v Arc.base at h;unfold Arc.base at a b;split at h <;> split <;> split <;> first|rfl|omega
 have v:(if q.A i=0 then gamma i*gamma (q.p i) else 0)=term q.k q.z i (q.v i):=by
  split
  · next a=>rw [q.slot a]; unfold term;unfold Arc.A at a;split at a <;>first|contradiction|rw [ite_eq_left (by assumption)]
  · unfold term;split <;>first|rfl|simp_all [Arc.A]
 rw [v]
 have w:q.v i=q.base i ∨ q.v i=q.base i+1:=by unfold Arc.v;split <;> omega
 rcases w with e|e
 · rw [e,t _ (by omega) (le_refl _) (by omega),add_zero]
 rw [e,t _ (le_refl _) (by omega) (by omega),plus_zero]
def aggregate (q:Arc):=spoke {q with side:=0}+spoke {q with side:=1}
theorem spoke_eq (q:Arc):spoke q=S (fun i=>edge q.k (bar q.k) i (q.base i)+edge q.k (bar q.k) i (q.base i+1)) q.R:=by
 have t (i j:Nat)(a:2*i≤j):edge q.k (bar q.k) i j=
     pin q.k*(term q.k 0 i j-term q.k 1 i j)-(term q.k 2 i j+term q.k 3 i j):=by
  unfold edge term Arc.color
  by_cases h:0<j ∧ j<q.k
  · have u:gamma j*gamma i= -(gamma i*gamma j):=JordanWigner.skew 0 j i (by omega)
    have w:=commute h.2
    have g:pin q.k*gamma j*pin q.k=twist j (gamma j):=by
     rw [mul_assoc,w];unfold twist;split <;>simp only [mul_neg,←mul_assoc,unitSeal,one_mul]
    simp only [h,ite_true,true_and]
    have b:((j.log2/2)%2=0 ∨ (j.log2/2)%2=1):=Nat.mod_two_eq_zero_or_one _
    rcases Nat.mod_two_eq_zero_or_one i with x|x <;>
     rcases Nat.mod_two_eq_zero_or_one j with y|y <;>
     rcases b with b|b <;> simp [x,y,b,bar,twist] at g w ⊢ <;>
       simp only [sub_eq_add_neg,add_zero,plus_zero,mul_zero,show -(0:Op)=0 by rw [←zero_sub,diagonal],
        mul_neg,neg_mul,opp,←mul_assoc,w,g] <;>
       first |(rw [mul_assoc,u,mul_neg,opp];rfl) |(rw [mul_assoc,u,mul_neg];rfl) |rw [u] |skip
  simp only [←and_assoc,h,false_and,ite_false,add_zero,diagonal,mul_zero]
 rw [spoke,run_eq,run_eq,run_eq,run_eq]
 simp only [Arc.base,Arc.R,←S_add,←S_sub,S_lmul]
 refine S_congr fun i _=>?_
 rw [t _ _ (by omega),t _ _ (by omega),spread,left_distrib,rotate (term q.k 2 i _),spread]
theorem aggregate_eq (q:Arc):aggregate q=bank q.k (bar q.k):=by
 rw [aggregate,spoke_eq,spoke_eq,bank,blocks]
 change S _ q.R + S _ q.R=_
 rw [←S_add]
 refine S_congr fun i _=>?_
 simp only [Arc.base,Venue.next,start,Nat.add_zero,plus_zero]
 rw [show 4*i+2*(0%2)=2*(i*2) by omega,show 4*i+2*(1%2)=2*(i*2+1) by omega,show i*2/2=i by omega,show (i*2+1)/2=i by omega]
end
end
end Pro8.Tree

namespace Pro8.Match
open OAI.PowerSaving.RAM.Bench
noncomputable section
namespace Arc
open Tree
variable (q:Arc)
def interval (i:Nat):=(2^(i+1)-1) ^^^ (2^(q.p i)-1)
def veil (x:Nat):=Hinge.comb x (q.cut q.interval) q.R
theorem fill {k n:Nat}(h:n≤k):2^n-1<2^k:=by have:=Nat.two_pow_pos n;have:=pow_le_pow_right (by decide:0<2) h;omega
theorem cap {i:Nat}(h:i<q.R):q.interval i<2^q.k:=
 Nat.xor_lt_two_pow (fill ((q.bounds h).1.via (le_of_lt (q.bounds h).2.1))) (fill (le_of_lt (q.bounds h).2.1))
theorem veilL (x:Nat):q.veil x<2^q.k:=Hinge.combL (fun i h=>by unfold cut;split;exact q.cap h;exact two_pow_pos _) x
open Shear
variable [σ:Venue]
theorem mask {h k:Nat}(l:h≤k)(x:Nat):chi k x (2^h-1)=WeightedAdjacency.signed x h:=by
  conv => lhs; rw [←Nat.add_sub_of_le l,Slab.chi_div,Nat.div_eq_of_lt (fill (le_refl h)),
    chi_zero,mul_one,Pro9.B10.Sparse.chi_common]
  unfold WeightedAdjacency.signed
  congr 1
  exact Bill.congr_total fun i hi=>by simp [Nat.testBit_two_pow_sub_one,hi]
theorem lit (x:Nat):chi q.k x (q.veil x)=q.J x q.R:=by
 suffices ∀r:Nat,r≤q.R→chi q.k x (Hinge.comb x (q.cut q.interval) r)=q.J x r from this _ (le_refl _)
 intro r h;induction r with
 |zero=>rw [Hinge.comb,chi_zero];rfl
 |succ r ih=>
  have g:=q.bounds h
  rw [q.step,chi_xor,ih (le_of_lt h),J,J,times]
  split
  · rw [interval,chi_xor,mask (g.1.via (le_of_lt g.2.1)),mask (le_of_lt g.2.1)];rfl
  rw [chi_zero]
end Arc
end
end Pro8.Match
namespace Pro8.Tree
open OAI.PowerSaving.RAM.Bench Pro8.Bare Pro8.Match
noncomputable section
universe u
variable [σ:Venue]
section
end
section
open Pro8.JointSelector Pro8.MixedLifts Pro8.ChargedChart
variable [Venue.Char0] {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {N U F : ι → Nat}

variable {k : ι → Nat}

end
open Pro8.Orbit Pro8.JointSelector Pro8.MixedLifts Pro8.ChargedChart
variable {mode : Bool} {ι : Type u} {cl : Paint} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {k m n u f U V F G : ι → Nat}

theorem mirrored [Venue.Char0] (q:SpinBlock.Ready (antimix mode bank head) k)
 (hk:(antimix mode bank head).FreeWord k):
 Executes mode cl bank (fun i=>2^k i) head (fun i=>pin (k i)) (fun i=>2^k i) 0 ∧
 ∀{A:ι→Op} {C D:ι→Nat}, Executes mode cl bank (fun i=>2^k i) head A C D →
    Executes mode cl bank (fun i=>2^k i) head (fun i=>reflect (k i) (A i)) (fun i=>2*C i+5*2^k i) (fun i=>2*D i):= by
 let b:=antimix mode bank head
 let E:=FreeReads.scan b (fun i=>2^k i)
 have j:(b.scan (fun i=>2^k i)).FreeWord During.j:=⟨Can.second,q.hw.during⟩
 have P:Shear.Ready b k (fun _=>0):=⟨q,fun _=>Nat.zero_le _,.wc 0⟩
 have M:b.FreeWord (fun i=>oddWord (k i)):=((WordIn.wc 2).mul (q.power ((WordIn.wc 2).mul (hk.div (.wc 2))) (fun _=>by omega))).div (.wc 3)
 have h i:oddWord (k i)<2^k i:=by
  unfold oddWord
  have:=pow_le_pow_right (by decide:0<2) (show 2*(k i/2)≤k i by omega)
  have:=two_pow_pos (k i)
  omega
 have c:=(P.link E).chiNow (M.transfer E) j (hk.transfer E) (fun t=>h t.i) (fun t=>t.hj) (fun _=>le_refl _)
 have pinP:=PathPaid.Turn.toE (A:=fun i=>pin (k i)) (head:=head) (cl:=cl) (mode:=mode) q.hw
    (.route (pos:=fun _=>id) (gain:=fun i=>Shear.chi (k i) (oddWord (k i))) (Can.second.pair c) (fun _ _ h=>h))
 refine ⟨pinP,?_⟩
 intro A C D X
 have w:=PathPaid.Turn.toE (A:=fun _=>1) (head:=head) (cl:=cl) (mode:=mode) q.hw .skip
 have u:=PathPaid.plus q.hw w pinP
 have v:=PathPaid.diff q.hw pinP w
 have a:=PathPaid.plus q.hw (Bare.chain u X) (Bare.chain (Bare.chain v X) pinP)
 exact (PathPaid.scale (W:=0) (q:=fun _=>(2:σ.K)⁻¹) q.hw a
   (by rw [ofNat_eq_natCast 2];exact (Can.natC 2).inv fun _=>cast_nz.2 (by decide:2≠0))).weaken
   ⟨2,fun _=>by dsimp;omega⟩ (fun _=>by dsimp;omega)

end
end Pro8.Tree
end
