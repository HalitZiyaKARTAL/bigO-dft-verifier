prelude
import Submission.SparseWalsh

section
open Nat (eq_of_testBit_eq le_of_eq le_of_lt le_refl le_trans lt_of_lt_of_le mul_le_mul_left
  mul_le_mul_right mul_pos mul_succ ne_of_gt pow_le_pow_right testBit_div_two_pow
  testBit_mod_two_pow two_pow_pos xor_assoc xor_comm xor_self xor_zero zero_le zero_xor)
namespace Pro8.Hinge
open Nat OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing Venue Shear Slab
section
variable [F:Venue] {n j:Nat}
theorem liftS (f:Nat→Nat) (n:Nat):(Nat.cast (Bill.total f n):F.K)=S (fun i=>(Nat.cast (f i):F.K)) n:=by
 induction n with
 |zero=>rw [Bill.Prefix.start,Venue.start,natCast_zero]
 |succ n ih=>rw [Bill.Prefix.step,natCast_add,Venue.next,ih]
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
open Nat (div_le_self div_lt_iff_lt_mul le_add_right le_mul_of_pos_left le_mul_of_pos_right
  le_of_add_left_le le_of_add_right_le le_of_eq le_of_lt le_refl le_trans lt_of_lt_of_le
  lt_succ_of_lt lt_succ_self mod_lt mul_le_mul mul_le_mul_left mul_le_mul_right mul_succ ne_of_gt
  pow_le_pow_right sub_le succ_mul testBit_xor two_mul two_pow_pos zero_le)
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

theorem low (p:x<2^(L*h)) (i:Nat) (l:j<h) :
 chunk L (i*2^(L*h)+x) j=chunk L x j:=by
 have u:=mul_le_mul_left L l
 rw [mul_succ] at u
 rw [chunk,←field_trunc u,Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt p];rfl

theorem high (p:x<2^(L*h)) (hi:i<2^L) :
 chunk L (i*2^(L*h)+x) h=i:=by
 rw [chunk,field,DigitArith.div_join p,Nat.mod_eq_of_lt hi]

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
 constructor
 · unfold still gate
   simp only [p,↓reduceIte,Nat.lt_irrefl]
   repeat' first | omega | split | rw [add_zero] | rw [plus_zero] | rw [←two_add] | rfl
 · symm;apply apart
   unfold still gate
   simp only [p,↓reduceIte,Nat.lt_irrefl]
   repeat' first | omega | split | rw [add_zero] | rw [plus_zero] | rw [←two_add] | rfl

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
omit p [Char0] in
theorem gated {X Y:ι→Nat} {V:ι→σ.K} (u:b.PolyWord X)(v:b.PolyWord Y)(a:b.Computes sc V):
 b.Computes sc fun i=>gate (X i) (Y i) (V i):=
 Computes.ite ((Decides.le u v).both (Decides.le v (u.add (.wc 1)))) a Can.zero

omit p in
theorem blends {X Y:ι→Nat} {U V:ι→σ.K} (s:Bool) (x:b.PolyWord X)(y:b.PolyWord Y)
 (a:b.Computes sc U)(c:b.Computes sc V):b.Computes sc fun i=>blend s (X i) (Y i) (U i) (V i):=by
 have d:b.Computes sc fun _=>(2:σ.K)⁻¹:=by
   rw [ofNat_eq_natCast 2];exact (Computes.cast (.wc 2)).inv fun _=>cast_nz.2 (by decide)
 refine Computes.ite (Decides.eq y (.wc 0)) ?_ (Computes.ite (Decides.eq y x) (d.mul (a.sub c)) Can.zero)
 cases s
 · exact d.mul (a.add c)
 exact a

theorem gradeM (s:Bool)(X:b.PolyWord x):
 b.Computes sc fun i=>tree (L i) (t i) (x i) s (t i) (d i) 0:=by
 let v (i:ι) h:Cell (a (a sc)):=Tape.tab (d i+1) fun j=>Tape.tab (2*(t i-h)+1) (tree (L i) (t i) (x i) s h j)
 have g:=p.n.add (.wc 1)
 suffices b.Computes (a (a sc)) fun i=>v i (t i) by
   exact Can.pick (t:=sc) _ (Can.pick (t:=a sc) _ this p.n.dry (fun _=>lt_succ_self _))
    (Can.wc 0) (fun _=>Nat.succ_pos _)
 refine loop (t:=a (a sc)) p.total v ?_ ?_
 · let E:=FreeReads.scan b (fun i=>d i+1)
   have j:=((WordIn.wc 2).mul ((p.total.transfer E).sub (.wc 0))).add (.wc 1)
   refine tab (t:=a sc) g _ (tab (t:=sc) j _ ?_)
   exact Computes.ite (Decides.eq ((scanIndex g).transfer (.scan ..)) (.wc 0)) Can.one Can.zero
 let B:=b.climbs t (a (a sc)) v
 let E:=FreeReads.climbs (t:=a (a sc)) b t v
 let H:=FreeReads.scan B (fun i=>d i.i+1)
 have C:=(p.total.transfer E).sub ((climbIndex (t:=a (a sc)) p.total v).add (.wc 1))
 have N:=((WordIn.wc 2).mul C).add (.wc 1)
 refine tab (b:=B) (t:=a sc) (g.transfer E) _ (tab (b:=B.scan fun i=>d i.i+1) (t:=sc) (N.transfer H) _ ?_)
 let G:=FreeReads.scan (B.scan fun i=>d i.i+1) (fun i=>2*(t i.i.i-(i.i.j+1))+1)
 let J:=G.next H
 have R:=(scanIndex (g.transfer E)).transfer G
 have Y:=scanIndex (N.transfer H)
 have K:=C.transfer J
 have M:=(PolyMoves.token (t:=a (a sc)) b t b.size v).transfer J
 have A:=Can.pick (graded:=true) (t:=a sc) _ M R.dry (fun i=>i.i.hj)
 have U:=Can.pick (t:=sc) _ A (Y.add (.wc 2)).dry (fun i=>by
   have:=i.hj;have:=i.i.i.hj;omega)
 have V:=Can.pick (t:=sc) _ A Y.dry (fun i=>by have:=i.hj;omega)
 have W:=Can.pick (t:=sc) _ (Can.pick (t:=a sc) _ M (R.sub (.wc 1)).dry
     (fun i=>lt_of_lt_of_le (by have:=i.i.hj;omega) (le_refl _)))
   (K.add (.wc 1)).dry (fun i=>by have:=i.i.i.hj;omega)
 have I:=((p.pull (.climbs b (t:=a (a sc)) t v)).word (X.transfer E) (climbIndex (t:=a (a sc)) p.total v) (fun i=>i.hj)).transfer J
 exact Computes.ite (Decides.eq R (.wc 0))
   (Computes.ite (Decides.eq I (.wc 0)) U Can.zero)
   (blends s R I (U.add (gated Y K W)) (V.sub (gated K Y W)))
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
def fuel (i u:Nat):=i+2^c.a*u
def bit (x w j:Nat):=if c.pick x j=0 then c.atV w j%2 else 0
def carry (x w:Nat):=pack 1 c.t (c.bit x w)
def forge (i x u j:Nat):=1+2*(c.pick x j+2^c.L*chunk c.J (c.fuel i u) (c.s x j))
def put (i x u w j:Nat):=if c.pick x j=0 then 2*(w/2) else c.forge i x u j
def write (i x u w j:Nat):=if c.pick x j=0 then 2*(c.atV w j/2) else c.forge i x u j
def middle (i x u w:Nat):=pack c.r c.t (c.write i x u w)
def quiet (x w v:Nat):Prop:=∀j<c.t,c.pick x j=0→c.atV w j=c.atV v j
def joins (i x u y w:Nat):Prop:=
 ∀j<c.t, chunk 1 u j=c.bit x w j ∧ c.atV y j=c.write i x u w j
def Wide:Prop:=(c.d+1)*c.J≥c.a+c.t

theorem honest:Honest c.L c.d c.t:=⟨by unfold d;have:=two_pow_pos c.L;omega,rfl⟩
theorem bitL (x w j:Nat):c.bit x w j<2^1:=by unfold bit;split <;> omega
theorem carryL (x w:Nat):c.carry x w<2^c.t:=by simpa only [carry,Nat.one_mul] using bound (c.bitL x w) c.t
theorem writeL (i x u w j:Nat):c.write i x u w j<2^c.r:=by
 unfold write
 split
 · have:=inWord c.r w j;unfold atV;omega
 · have h:=mul_le_mul_left (2^c.L) (inWord c.J (c.fuel i u) (c.s x j))
   rw [mul_succ] at h
   rw [forge,r,Nat.pow_add,Nat.pow_one,Nat.pow_add]
   have:=inWord c.L x j;unfold pick;omega
theorem middleL (i x u w:Nat):c.middle i x u w<c.volume:=bound (c.writeL i x u w) _
variable {c} {w v y x b i u j:Nat}
theorem bind (p:u<2^c.t) (q:y<c.volume):
 c.joins i x u y w ↔ u=c.carry x w ∧ y=c.middle i x u w:=by
 have a:=c.carryL x w
 have g:u<2^(1*c.t):=by rwa [Nat.one_mul]
 have l:c.carry x w<2^(1*c.t):=by rwa [Nat.one_mul]
 rw [←unpack g l,←unpack q (c.middleL i x u w)]
 have e (j) (h:j<c.t):chunk 1 (c.carry x w) j=c.bit x w j:=take (c.bitL x w) h
 have f (j) (h:j<c.t):chunk c.r (c.middle i x u w) j=c.write i x u w j:=take (c.writeL i x u w) h
 exact ⟨fun z=>⟨fun j h=>(z j h).1.trans (e j h).symm,fun j h=>(z j h).2.trans (f j h).symm⟩,
    fun z j h=>⟨(z.1 j h).trans (e j h),(z.2 j h).trans (f j h)⟩⟩


theorem paired (p:u<2^c.t) (q:y<c.volume):
 c.joins i x u y w ∧ c.joins i x u y v ↔
 c.quiet x w v ∧ u=c.carry x w ∧ y=c.middle i x u w:=by
 constructor
 · rintro ⟨a,h⟩
   refine ⟨fun j l z=>?_,(bind p q).mp a⟩
   have k:=(a j l).1.symm.trans (h j l).1
   have g:=(a j l).2.symm.trans (h j l).2
   simp only [bit,write,z,↓reduceIte] at k g;omega
 · rintro ⟨z,l,r⟩
   have a:c.joins i x u y w:=(bind p q).mpr ⟨l,r⟩
   refine ⟨a,fun j h=>?_⟩
   rw [(a j h).1,(a j h).2,bit,bit,write,write]
   split
   · rw [z j h (by assumption)];exact ⟨rfl,rfl⟩
   · exact ⟨rfl,rfl⟩

variable (c)
def tag (y j:Nat):=if c.atV y j%2=0 then 0 else c.atV y j/2%2^c.L
def unpacked (y:Nat):=pack c.L c.t (c.tag y)
def decode (y n:Nat):=
 Bill.total (fun j=>if c.tag y j=0 then 0 else 2^(c.J*c.s (c.unpacked y) j)*(c.atV y j/2/2^c.L)) n
def site (y:Nat):=min (c.m-1) ((c.decode y c.t)%2^c.a)
theorem tagL (y j:Nat):c.tag y j<2^c.L:=by
 unfold tag;split
 · exact two_pow_pos _
 exact mod_lt _ (two_pow_pos _)

variable {c}
theorem flag (u:c.joins i x b y w) (l:j<c.t):c.tag y j=c.pick x j:=by
 rw [tag,(u j l).2,write]
 split
 · rename_i e;rw [e,ite_eq_left (by omega)]
 · rw [forge,ite_eq_right (by omega),show ∀a:Nat,(1+2*a)/2=a from fun _=>by omega,
     Nat.add_mul_mod_self_left,pick,Nat.mod_eq_of_lt (inWord ..)]

theorem recover (u:c.joins i x b y w)(p:x<c.count):c.unpacked y=x:=by
 apply (unpack (bound (c.tagL y) c.t) p).mp
 intro j l;rw [take (c.tagL y) l];exact flag u l

theorem retrieve (u:c.joins i x b y w)(p:x<c.count)(l:j≤c.t):
 c.decode y j = c.fuel i b % 2^(c.J*c.s x j):=by
 induction j with
 | zero=>simp [decode,s,active,Bill.Prefix.start,Nat.mod_one]
 | succ j ih=>
   have v:=(u j l).2
   rw [decode,Bill.Prefix.step,←decode,ih (le_of_lt l),flag u l,recover u p,v,write]
   have g:c.s x (j+1)=c.s x j+(if c.pick x j=0 then 0 else 1):=rfl
   rw [g]
   split
   · rw [Nat.add_zero,Nat.add_zero]
   · rw [walk_prefix,forge,show ∀a:Nat,(1+2*a)/2=a from fun _=>by omega,
       Nat.add_mul_div_left _ _ (two_pow_pos _),Nat.div_eq_of_lt (show c.pick x j<2^c.L from inWord ..),Nat.zero_add]

theorem read (u:c.joins i x b y w)(p:x<c.count)(hi:i<c.m)(hb:b<2^c.t)
 (z:c.Wide) (g:c.d<c.s x c.t):c.decode y c.t=c.fuel i b:=by
 have l:i<2^c.a:=by unfold m ListCode64.queries at hi;omega
 have a:=mul_le_mul_left (2^c.a) hb
 rw [mul_succ] at a
 have t:c.a+c.t≤c.J*c.s x c.t:=by
   rw [Nat.mul_comm];exact z.via (mul_le_mul_right _ g)
 rw [retrieve u p (le_refl _)]
 apply Nat.mod_eq_of_lt
 exact lt_of_lt_of_le (show c.fuel i b<2^(c.a+c.t) by rw [fuel,Nat.pow_add];omega)
   (pow_le_pow_right (by decide) t)


theorem chosen (u:c.joins i x b y w)(p:x<c.count)(hi:i<c.m)(hb:b<2^c.t)
 (z:c.Wide) (g:c.d<c.s x c.t):c.site y=i:=by
 have l:i<2^c.a:=by unfold m ListCode64.queries at hi;omega
 rw [site,read u p hi hb z g,fuel,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,Nat.min_eq_right (by omega)]

theorem unique {j r a:Nat} (z:c.Wide)
 (e:c.joins i x u y w)(p:x<c.count)(hi:i<c.m)(hu:u<2^c.t)(g:c.d<c.s x c.t)
 (e':c.joins j r a y v)(p':r<c.count)(hj:j<c.m)(ha:a<2^c.t):
 i=j ∧ x=r ∧ u=a:=by
 have h:=(recover e p).symm.trans (recover e' p')
 subst r
 have h:=(chosen e p hi hu z g).symm.trans (chosen e' p hj ha z g)
 subst j
 have l:=(read e p hi hu z g).symm.trans (read e' p hi ha z g)
 unfold fuel at l
 exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left (two_pow_pos _) (Nat.add_left_cancel l)⟩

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
theorem power (B:b.PolyWord x)(J:b.PolyWord j)(l:∀i,j i≤(c i).t):
 b.PolyWord fun i=>2^((c i).J*(c i).s (x i) (j i)):=
 (g.J.mul (g.rank B J l)).pow2 (g.width.mono fun i=>pow_le_pow_right (by decide)
 (mul_le_mul (by unfold Panel.r;omega) ((sBound ..).via (l _))))
theorem tagM (Y:b.PolyWord x)(I:b.PolyWord i)(l:∀t,i t<(c t).t):
 b.PolyWord fun t=>(c t).tag (x t) (i t):=by
 have w:=g.atWord Y I l
 exact iteN (Decides.eq (w.residue (.wc 2)) (.wc 0)) (.wc 0) ((w.div (.wc 2)).residue g.data.letters)
theorem unpackedM (Y:b.PolyWord x):b.PolyWord fun t=>(c t).unpacked (x t):=by
 let e:=PolyReads.scan b (fun t=>(c t).t)
 have a:=g.moved e
 have h:=scanIndex g.data.total
 have z:=((a.data.bits.mul h).pow2 (a.data.room.mono fun i=>
   pow_le_pow_right (by decide) (mul_le_mul_left _ (le_of_lt i.hj))))
 exact sumWord g.data.total g.data.total.small _ (z.mul (a.tagM (draw e Y) h (fun i=>i.hj)))
theorem siteM (Y:b.PolyWord x):b.PolyWord fun t=>(c t).site (x t):=by
 let e:=PolyReads.scan b (fun t=>(c t).t)
 have a:=g.moved e
 have h:=scanIndex g.data.total
 have w:=a.atWord (draw e Y) h (fun i=>i.hj)
 have z:=a.power (draw e (g.unpackedM Y)) h (fun i=>le_of_lt i.hj)
 have k:=a.tagM (draw e Y) h (fun i=>i.hj)
 refine (g.mword.sub (.wc 1)).minimum (WordIn.residue ?_ (g.a.pow2 g.key))
 exact sumWord g.data.total g.data.total.small _ (iteN (Decides.eq k (.wc 0)) (.wc 0)
   (z.mul ((w.div (.wc 2)).div a.data.letters)))
theorem writeM (I:b.PolyWord i)(X:b.PolyWord x)(U:b.PolyWord u)(W:b.PolyWord w)
 (E:b.PolyWord j)(l:∀s,j s<(c s).t):
 b.PolyWord fun s=>(c s).put (i s) (x s) (u s) (w s) (j s):=by
 have a:=g.data.word X E l
 have R:=(I.add ((g.a.pow2 g.key).mul U)).div (g.power X E (fun i=>le_of_lt (l i)))
 have A:=g.J.pow2 (g.width.mono fun i=>pow_le_pow_right (by decide)
   (le_trans (show (c i).J≤(c i).r by unfold Panel.r;omega)
     (le_mul_of_pos_right _ (Nat.zero_lt_of_lt (l i)))))
 exact iteN (Decides.eq a (.wc 0)) ((WordIn.wc 2).mul (W.div (.wc 2)))
   ((WordIn.wc 1).add ((WordIn.wc 2).mul (a.add (g.data.letters.mul (R.residue A)))))

end Gear
end
end Panel
end Label
end

end Pro8
end
end
end
open Nat (add_mul_div_left add_mul_mod_self_left add_sub_of_le div_eq_of_lt div_one le_add_left
  le_add_right le_mul_of_pos_left le_of_eq le_of_lt le_refl le_trans lt_of_lt_of_le lt_succ_of_lt
  lt_trans lt_two_pow_self min_comm mod_add_div mod_eq_of_lt mod_lt mul_le_mul_left mul_pos
  mul_succ pow_le_pow_right sub_le succ_mul succ_pos two_mul two_pow_pos xor_assoc xor_comm
  xor_self xor_zero)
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
private theorem setBitXor {x j : Nat} (hj : x.testBit j=false) : x+2^j=WeightedAdjacency.flip x j := by
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at hj
  have z := (Nat.mod_two_eq_zero_or_one _).resolve_right hj
  have h:=mod_add_div (x/2^j) 2
  rw [z,Nat.zero_add] at h
  rw [←WeightedAdjacency.changed_eq,WeightedAdjacency.changed,z,Nat.sub_zero,
    Nat.add_comm 1,h,mul_succ,←Nat.add_assoc,mod_add_div]

set_option maxHeartbeats 700000
structure Arc where
  k : Nat
  z : Nat
  side : Nat
  u : Nat
  f : Nat
  span : (k+3)/4≤2*f*u
  window : 2*f*u≤k/2
  fx : 4*f≤k
  positive : 0<f

namespace Arc
open WeightedAdjacency (signed same_bit flip)
open CliffordCNOT (signs sign_square)
variable (q:Arc) {i j r:Nat}
def W:=2*q.f*q.u
def R:=(q.k+3)/4
def base (i:Nat):=4*i+2*(q.side%2)
def v (i:Nat):=q.base i+(if q.z<2 then q.z else i%2)
def color (i p:Nat):=if i%2=p%2 then 2+(p.log2/2)%2 else p%2
def A (i:Nat):=if 0<q.v i ∧ q.v i<q.k ∧ color i (q.v i)=q.z then 0 else 1
def p (i:Nat):=min (q.k-1) (max 1 (q.v i))
theorem bounds (hi:i<q.R):i<q.p i ∧ q.p i<q.k ∧ q.p i≤4*i+3:=by
  have:=q.fx;have:=q.positive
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
  rw [show ∀ a b:σ.K,a*b*(a*b)=a*a*(b*b) by intros;ac_rfl,sign_square,sign_square,one_mul]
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
      rw [J,J,times,times,show ∀ a b c d:σ.K,a*b*(c*d)=a*c*(b*d) by intros;ac_rfl]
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
def right (x:Nat):=q.J x q.R * phase (countBits x q.W)
def left (x:Nat):=-(q.J x q.R * phase (countBits x q.W+1))
theorem gain [Venue.Char0] (hi:i<q.R)(a:q.A i=0)(x:Nat):
    q.left x*q.right (flip x i)= - sign i (q.p i) (q.C x):=by
  have h:=phase_flip (n:=q.W) (lt_of_lt_of_le hi q.span) x
  rw [left,right,neg_mul,show ∀ a b c d:σ.K,a*b*(c*d)=a*c*(b*d) by intros;ac_rfl,q.gauge hi a]
  rw [h]
  unfold I sign;rw [WeightedAdjacency.signed_push,q.stable x hi a]
  cases e:x.testBit i <;>simp only [Bool.false_eq_true,ite_true,ite_false,mul_neg,neg_mul,mul_one,opp]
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

def note (f j p x : Nat) := chi (2*f) (mirror (2*f) (field (2*f) j x)) (2^p)

end
noncomputable section

variable (m f : Nat)

theorem away {b c p : Nat} (ne : b ≠ c) :
    Commute (K f (2*f*b)) (diag (note f (2*f*c) p)) := by
  show K f (2*f*b) * diag (note f (2*f*c) p) = _
  apply Op.ext
  intro x
  funext t
  simp only [Op.mul_apply,Label.foldedK,diag_apply]
  rw [mul_left_comm (note f (2*f*c) p t),S_lmul (note f (2*f*c) p t)]
  refine congrArg _ (S_congr fun v hv=>?_ )
  rw [note,change_other hv (block_gap ne f),note,mul_left_comm]

open Pro8.Label in
theorem single [Venue.Char0] {m f i p:Nat}(hi:i<m)(hp:p<2*f):
    let A:=K f (2*f*i)
    let Q:=diag (sheet m f)
    Q*(A*diag (note f (2*f*i) p)*A)*Q=flip (2*f*i+p):=by
  intro A Q
  refine Op.point fun x t=>?_
  let a:=2*f*i
  have r (t:Nat):railSign m f 0 t=sheet m f t:=by simpa [sheet] using rail_product m f 0 t
  have v:=orbit (t:=t) hi (l:=0) (a:=a) (by simp [a]) (Nat.pow_lt_pow_right (by decide:1<2) hp)
    (diag (note f a p) (A (Q x))) (A (Q x)) 1 (fun _ _=>by rw [one_mul];rfl)
  have sq:A (A (Q x))=Q x:=by rw [←Op.mul_apply,show A*A=1 from K_square ..];rfl
  rw [r,r,one_mul,sq] at v
  change _=sheet m f _*(sheet m f _*x _) at v
  change _=x (WeightedAdjacency.flip t (a+p))
  rw [bit_eq];exact v.trans (by rw [←mul_assoc,sheet_unit,one_mul])
namespace Arc
open JordanWigner (gamma)
variable (q:Arc) {i:Nat}
def bank (i:Nat):=i/(2*q.f)
def j (i:Nat):=2*q.f*q.bank i
def tone (i:Nat):=note q.f (q.j i) (i%(2*q.f))
def weight (x:Nat):=S (fun i=>if q.A i=0 then q.tone i x else 0) q.R
def enter (x:Nat):=sheet q.u q.f x*q.right x
def out (x:Nat):=q.left x*sheet q.u q.f x
def run:=S (fun i=>if q.A i=0 then gamma i*gamma (q.p i) else 0) q.R
omit σ in
theorem occ (hi:i<q.R):q.bank i<q.u:=by
  apply (Nat.div_lt_iff_lt_mul (mul_pos (by decide) q.positive)).mpr
  rw [Nat.mul_comm]
  exact lt_of_lt_of_le hi q.span

theorem prepared [Venue.Char0]:
 let d:=diag q.weight
 let C:=pull q.C
 q.run=(diag (fun x=>q.out (q.C x))*C)*
  (d-(2:σ.K)⁻¹ • Path.iter (T q.u q.f) 2 d)*(diag q.enter*C):=by
  let C:=pull q.C
  let Q:=diag (sheet q.u q.f)
  let L:=diag (fun x=>q.left (q.C x))*C
  let R:=diag q.right*C
  let U i:=K q.f (2*q.f*i)
  let B i:=if q.A i=0 then diag (q.tone i) else 0
  have d:diag q.weight=S B q.R:=by
    refine Op.point fun f x=>?_
    rw [diag_apply,weight,S_mul,Op.sum_apply]
    exact S_congr fun i _=>by unfold B;split <;>first|rfl|exact zero_mul _
  have h:=Path.pencil q.u U q.R B q.bank (fun i h=>q.occ h)
     (fun _ _=>K_square ..) (fun _ _ _ _ _=>K_commute ..) (by
       intro a _ i _ ne;unfold B;split
       · exact away q.f ne
       show _*0=0*_;rw [mul_zero,zero_mul])
  have l:L*Q=diag (fun x=>q.out (q.C x))*C:=Op.point fun f x=>(mul_assoc _ _ _).symm
  have r:Q*R=diag q.enter*C:=Op.point fun f x=>(mul_assoc _ _ _).symm
  dsimp only
  rw [d,T,h,←l,←r,S_lmul,S_mul,run]
  refine S_congr fun i hi=>?_
  unfold B;split
  · next a=>
    have z:Q*(U (q.bank i)*diag (q.tone i)*U (q.bank i))*Q=flip i:=by
      simpa [Q,U,tone,j,bank,Nat.div_add_mod] using single (q.occ hi) 
       (mod_lt i (mul_pos (by decide) q.positive))
    rw [mul_assoc L Q,mul_assoc L,←mul_assoc _ Q R,z]
    refine Op.point fun f x=>?_
    simp only [L,R,C,Op.mul_apply,diag_apply,pull,flip,gamma,JordanWigner.apply,
      Nat.pow_zero,Nat.div_one,Nat.zero_add,q.moved hi a,q.twice,CliffordCNOT.signs,
      ite_eq_left (q.bounds hi).1]
    rw [←mul_assoc,←mul_assoc,q.gain hi a,q.twice,mul_neg];rfl
  rw [mul_zero,zero_mul,mul_zero,zero_mul]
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

theorem note_at (q : SpinBlock.Ready b k) (hx : b.WordIn k x)
    (hf : b.WordIn k f) (hj : b.WordIn k j) (fit : ∀ i, j i + 2*f i ≤ k i)
    (hp : b.WordIn k n) (lt : ∀ i, n i<2*f i) :
    b.PolyMoves k sc (fun i => note (f i) (j i) (n i) (x i)) := by
  have v:=(hx.div (q.power hj fun i=>le_trans (le_add_right ..) (fit i))).residue
    (q.power ((WordIn.wc 2).mul hf) fun i=>le_trans (le_add_left ..) (fit i))
  have p:=q.power hf fun i=>by have:=fit i;omega
  have y:=((v.div p).residue p).add (p.mul (v.residue p))
  refine (sign_at (bitValue (y.div (q.power hp fun i=>by have:=lt i;have:=fit i;omega)))).congr fun i=>?_
  rw [note,Shear.chi,Label.P_pick (lt i) (by
    intro j _ ne
    simp [Ne.symm ne])]
  simp [Label.mirror,Shear.field]
  split <;> simp_all [pow_zero,pow_one]

variable {m : ι → Nat}


theorem note_trunc {f j a : Nat} (fit : j+2*f≤a) (p x : Nat) :
    note f j p (x%2^a) = note f j p x := by
  rw [note,Pro8.Shear.field_trunc fit,note]

theorem sheet_trunc (m f x : Nat) :
    sheet m f (x%2^(2*f*m)) = sheet m f x := by
  exact P_congr fun _ h=>Pro9.B10.Sparse.frequency_low (block_fit h) x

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
abbrev rawTy:=p w (p sc (p sc sc))
namespace Arc
open Tree
variable (q:Arc)
theorem block {i:Nat}(u:i<q.R):q.j i+2*q.f≤q.W:=by
  exact block_fit (q.occ u)
theorem keep (x:Nat)(hx:x<2^q.k):q.C x<2^q.k:=Nat.xor_lt_two_pow hx (q.secure _)
def interval (i:Nat):=(2^(i+1)-1) ^^^ (2^(q.p i)-1)
def veil (x:Nat):=Hinge.comb x (q.cut q.interval) q.R
theorem fill {k n:Nat}(h:n≤k):2^n-1<2^k:=by have:=Nat.two_pow_pos n;have:=pow_le_pow_right (by decide:0<2) h;omega
theorem cap {i:Nat}(h:i<q.R):q.interval i<2^q.k:=
 Nat.xor_lt_two_pow (fill ((q.bounds h).1.via (le_of_lt (q.bounds h).2.1))) (fill (le_of_lt (q.bounds h).2.1))
theorem veilL (x:Nat):q.veil x<2^q.k:=Hinge.combL (fun i h=>by unfold cut;split;exact q.cap h;exact two_pow_pos _) x
open Shear
variable [σ:Venue]
theorem mask {h k:Nat}(l:h≤k)(x:Nat):chi k x (2^h-1)=WeightedAdjacency.signed x h:=by
 induction h with
 |zero=>rw [Nat.pow_zero,Nat.sub_self,chi_zero,WeightedAdjacency.signed,Bill.Prefix.start,pow_zero]
 |succ h ih=>
  have z:(2^h-1).testBit h=false:=by
    rw [Nat.testBit_eq_decide_div_mod_eq,Nat.div_eq_of_lt (fill (le_refl h))];rfl
  have e:2^(h+1)-1=(2^h-1) ^^^ 2^h:=by
    rw [←show 2^h-1+2^h=(2^h-1) ^^^ 2^h from setBitXor z,Nat.pow_succ];have:=two_pow_pos h;omega
  rw [e,chi_xor,ih (le_of_lt l),WeightedAdjacency.signed_push]
  congr 1
  rw [chi,Label.P_pick l (by intro j _ ne;simp [Ne.symm ne])]
  simp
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
abbrev pageTy:=Ty.p w rawTy
def raw (x:Nat):pageTy.Cell:=
 (q.veil x,q.mark x q.R,q.weight x,sheet q.u q.f x*phase (countBits x q.W),
     -phase (countBits x q.W+1)*sheet q.u q.f x)
def weld (r:pageTy.Cell)(s:σ.K):rawTy.Cell:=(r.2.1,r.2.2.1,r.2.2.2.1*s,r.2.2.2.2*s)
theorem short (x:Nat):weld (q.raw (x%2^q.W)) (chi q.k x (q.veil (x%2^q.W)))=
    (q.mark x q.R,q.weight x,q.enter x,q.out x):=by
 have bit (i:Nat)(u:i<q.R):(x%2^q.W).testBit i=x.testBit i:=by
  have up:i<q.W:=lt_of_lt_of_le u q.span
  simp [Nat.testBit_mod_two_pow,up]
 have d:q.weight (x%2^q.W)=q.weight x:=by
  apply S_congr;intro i u
  simp [tone,note_trunc (q.block u)]
 have e:sheet q.u q.f (x%2^q.W)=sheet q.u q.f x:=sheet_trunc ..
 simp only [weld,raw,d,mark,veil,q.agree (y:=x) _ (fun i u _=>bit i u),enter,out,left,right,e,count_mod,Nat.min_self,neg_mul,show chi q.k x (Hinge.comb x (q.cut q.interval) q.R)=_ from q.lit x]
 exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by ac_rfl) (congrArg Neg.neg (by ac_rfl))))
end Arc
end
end Pro8.Match
namespace Pro8.Tree
open OAI.PowerSaving.RAM.Bench Pro8.Bare Pro8.Match
noncomputable section
universe u
variable [σ:Venue]
section
theorem samples {mode:Bool}{ι:Type u}{b:Bench mode ι}{k x:ι→Nat}
    (g:ι→Arc) (q:SpinBlock.Ready b k)
    (hk:b.FreeWord k)
    (hu:b.FreeWord fun i=>(g i).u) (hf:b.FreeWord fun i=>(g i).f)
    (hs:b.FreeWord fun i=>(g i).side) (hz:b.FreeWord fun i=>(g i).z)
    (fit:∀i,(g i).k=k i)
    (hx:b.FreeWord x):
    b.PolyMoves k Arc.pageTy (fun i=>(g i).raw (x i)):=by
  let n i:=(g i).R
  have calls i:(g i).W≤k i:=by rw [←fit];exact (g i).window.via (Nat.div_le_self ..)
  have W:=((WordIn.wc 2).mul hf).mul hu
  have K:b.FreeWord (fun i=>(g i).k):=hk.congr (fun i=>(fit i).symm)
  have R:b.FreeWord n:=(K.add (.wc 3)).div (.wc 4)
  have H:Small k n:=(Small.self _).mono fun i=>le_trans (g i).span (calls i)
  let E:=FreeReads.scan b n
  let k' (d:During n):=k d.i
  have Q:=q.transfer E
  have i:=scanIndex R
  have z:=hz.transfer E
  have v:(b.scan n).FreeWord fun d=>(g d.i).v d.j:=by
   refine (((WordIn.wc 4).mul i).add ((WordIn.wc 2).mul (((hs.transfer E).residue (.wc 2))))).add ?_
   refine ⟨((z.cmp (.wc 2)).dry.branch (i.residue (.wc 2)).dry z.dry).congr fun _=>by split <;> simp_all,?_⟩
   exact (Small.const _ 2).mono fun _=>by split <;>omega
  have k0:=K.transfer E
  have p:(b.scan n).FreeWord fun d=>(g d.i).p d.j:=
   (k0.sub (.wc 1)).minimum ((v.add ((WordIn.wc 1).sub v)).congr fun _=>by omega)
  have B (d:During n):=(g d.i).bounds d.hj
  have top (d:During n):(g d.i).p d.j≤k' d:=by rw [show k' d=(g d.i).k from (fit _).symm];exact le_of_lt (B d).2.1
  have a:=(v.grain k').logarithm (((Small.self k').add (.const k' 3)).mono fun d=>by
   change (g d.i).v d.j≤k d.i+3
   have u:d.j<(g d.i).R:=d.hj
   rw [←fit];unfold Arc.R at u;unfold Arc.v Arc.base;split <;>omega)
  have c:(b.scan n).WordIn k' fun d=>Arc.color d.j ((g d.i).v d.j):=by
   refine ⟨((((i.add v).residue (.wc 2)).grain k').dry.branch
     (((WordIn.wc 2).add ((a.div (.wc 2)).residue (.wc 2))).dry) (((v.residue (.wc 2)).grain k').dry)).congr
      fun d=>by unfold Arc.color;split <;>split <;>first|rfl|omega,?_⟩
   exact (Small.const _ 3).mono fun d=>by unfold Arc.color;split <;>omega
  have A:(b.scan n).PolyMoves k' w fun d=>(g d.i).A d.j:=by
   have t:=z.grain k'
   refine ((v.grain k').dry.branch (.wc 1) (((v.cmp k0).grain k').dry.branch (.wc 1)
    (((c.sub t).add (t.sub c)).dry.branch (.wc 0) (.wc 1)))).congr fun d=>?_
   unfold Arc.A;repeat' split
   all_goals first|rfl|omega
  have X:=hx.transfer E
  have r:Shear.Ready b k (fun i=>(g i).f):=⟨q,fun i=>by rw [←fit];exact (g i).fx,hf⟩
  have ask {v:ι→Nat→Nat}(a:(b.scan n).FreeWord fun t=>v t.i t.j)
      (l:∀t:During n,v t.i t.j<2^k t.i):b.PolyMoves k w
       (fun i=>Hinge.comb (x i) ((g i).cut (v i)) (n i)):=by
    refine r.comb R hx (fun i=>(g i).span.via (calls i)) ?_ (A.branch (a.grain k').dry (Can.wc 0))
    intro i j h;unfold Arc.cut;split;exact l ⟨_,_,h⟩;exact two_pow_pos _
  have base:=Q.power p top
  have M:=ask (v:=fun i j=>2^(g i).p j) base (fun t=>Nat.pow_lt_pow_right (by decide)
    (by rw [←fit];exact (B t).2.1))
  have I:=Q.power (i.add (.wc 1)) (fun d=>(B d).1.via (top d))
  have Wd:=ask (v:=fun i=>(g i).interval)
    ((r.link E).xor (I.sub (.wc 1)) (base.sub (.wc 1)) (fun t=>Arc.fill ((B t).1.via (top _))) (fun t=>Arc.fill (top _)))
    (fun t=>by rw [←fit];exact (g t.i).cap t.hj)
  have f:=(hf.transfer E).grain k'
  have two:=(WordIn.wc 2).mul f
  have np:=note_at Q (X.grain k') f (two.mul ((i.grain k').div two))
    (fun d=>le_trans ((g d.i).block d.hj) (calls _)) ((i.grain k').residue two)
    (fun d=>mod_lt _ (mul_pos (by decide) (g d.i).positive))
  have score:b.PolyMoves k sc (fun i=>(g i).weight (x i)):=
    sumScalar (cl:=.scalar) (R.grain k) H _ (A.branch np Can.zero)
  have count (i:ι):(g i).u≤k i:=
    le_trans (le_mul_of_pos_left _ (mul_pos (by decide) (g i).positive)) (calls i)
  have S:=q.waveM hu hf hx calls count
  have N:=(q.population hx W calls).grain k
  exact Wd.pair (M.pair (score.pair ((S.mul (phase_at N)).pair ((phase_at (N.add (.wc 1))).neg.mul S))))
end
section
open Pro8.JointSelector Pro8.MixedLifts Pro8.ChargedChart
variable [Venue.Char0] {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {N U F : ι → Nat}

variable {k : ι → Nat}

theorem part_paid (g:ι→Arc)
    (hk:(antimix mode bank head).FreeWord k)
    (hu:(antimix mode bank head).FreeWord fun i=>(g i).u)
    (hf:(antimix mode bank head).FreeWord fun i=>(g i).f)
    (hs:(antimix mode bank head).FreeWord fun i=>(g i).side)
    (hz:(antimix mode bank head).FreeWord fun i=>(g i).z)
    (fit:∀i,(g i).k=k i)
    (ready:SpinBlock.Ready (antimix mode bank head) k)
    (supply:Executes mode cl bank (fun i=>2^k i) head (fun i=>Bare.T (g i).u (g i).f) U F):
    PathPaid.Page mode cl bank head (fun i=>2^k i) (fun i=>(g i).run)
      (fun i=>2^k i) (fun i=>4*U i+8*2^k i+4) (fun i=>4*F i):=by
  have hw:=ready.hw
  let D i:=2^(g i).W
  have bounded i:(g i).W≤k i-k i/4:=by rw [←fit];exact (g i).window.via (by omega)
  have size:=ready.power (((WordIn.wc 2).mul hf).mul hu) fun i=>(bounded i).via (sub_le ..)
  let Y:=FreeReads.scan (antimix mode bank head) D
  have prep:=Bare.table (t:=Arc.pageTy) (size.grain k)
    (fun i=>pow_le_pow_right (by decide) (bounded i)) (fun i=>(g i).raw)
    (samples (fun t:During D=>g t.i) (ready.transfer Y) (hk.transfer Y)
      (hu.transfer Y) (hf.transfer Y) (hs.transfer Y) (hz.transfer Y) (fun t=>fit t.i) (scanIndex size))
  let H:=p hdr (a Arc.pageTy)
  let w (i:ι):H.Cell:=(head i,Tape.tab (D i) (g i).raw)
  let c:=antimix mode bank w
  let A:=During (fun i=>2^k i)
  let E:=FreeReads.scan c (fun i=>2^k i)
  let G:=E.next (FreeReads.extend (t:=a Arc.pageTy) (antimix mode bank head) (fun i=>(w i).2))
  let R:=c.scan (fun i=>2^k i)
  have j:R.FreeWord During.j:=⟨Can.second,hw.during⟩
  have h:Shear.Ready R (fun t=>k t.i) (fun t=>(g t.i).f):=⟨ready.transfer G,
    fun t=>by rw [←fit];exact (g t.i).fx,hf.transfer G⟩
  have get {x:A→Nat}(z:R.FreeWord x)(e:∀t,x t<2^k t.i):
      R.Now rawTy (fun t=>((g t.i).mark (x t) (g t.i).R,(g t.i).weight (x t),
         (g t.i).enter (x t),(g t.i).out (x t))):=by
    have p:R.Now Arc.pageTy (fun t=>(g t.i).raw (x t%D t.i)):=
      Can.pick (n:=fun t:A=>D t.i) (fun t=>(g t.i).raw) Can.first.snd
        (z.residue (size.transfer G)).toMoves (fun _=>mod_lt _ (two_pow_pos _))
    have l (t:A):(g t.i).veil (x t%D t.i)<2^k t.i:=by rw [←fit];exact (g t.i).veilL _
    have u:=h.chiNow z ⟨p.fst.toPoly _,(hw.reindex During.i).mono fun t=>le_of_lt (l t)⟩ (hk.transfer G) e l (fun _=>le_refl _)
    exact (p.snd.fst.pair (p.snd.snd.fst.pair ((p.snd.snd.snd.fst.mul u).pair (p.snd.snd.snd.snd.mul u)))).congr
     fun t=>by rw [←fit];exact (g t.i).short (x t)
  have row:=get j (fun t=>t.hj)
  have keep (i:ι)(x:Nat)(e:x<2^k i):(g i).C x<2^k i:=by rw [←fit i] at e ⊢;exact (g i).keep x e
  have cap (t:A):(g t.i).mark t.j (g t.i).R<2^k t.i:=by rw [←fit];exact (g t.i).secure _
  have ix:R.FreeWord fun t=>(g t.i).C t.j:=h.xor j ⟨row.fst.toPoly _,(hw.reindex During.i).mono fun t=>le_of_lt (cap t)⟩ (fun t=>t.hj) cap
  have other:=get ix (fun t=>keep _ _ t.hj)
  have u:=supply.header (hdr:=H) (head:=w) (U:=fun _=>0) Can.first
  have mid:=PathPaid.steerM hw u
    (PathPaid.Turn.toE (A:=fun i=>diag (g i).weight) hw
      (.route (pos:=fun _=>id) (gain:=fun i=>(g i).weight) (Can.second.pair row.snd.fst) (fun _ _ h=>h)))
  have side (f:ι→JointSelector.Line) (gain:R.Now sc fun t=>f t.i t.j):=
    PathPaid.Turn.toE (A:=fun i=>diag (f i)*Bare.pull (g i).C) (head:=w) (cl:=cl) (mode:=mode) hw
      (.route (pos:=fun i=>(g i).C) (gain:=f) (ix.toMoves.pair gain) keep)
  have enter:=side (fun i=>(g i).enter) row.snd.snd.fst
  have exit:=side (fun i x=>(g i).out ((g i).C x)) other.snd.snd.snd
  rw [funext fun i=>(g i).prepared]
  refine ⟨_,_,prep,?_⟩
  exact (Bare.chain (Bare.chain exit mid) enter).mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)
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
 have d (f:ι→JointSelector.Line) (g:(b.scan (fun i=>2^k i)).Now sc (fun t=>f t.i t.j)):=
   PathPaid.Turn.toE (A:=fun i=>diag (f i)) (head:=head) (cl:=cl) (mode:=mode) q.hw
     (.route (pos:=fun _=>id) (gain:=f) (Can.second.pair g) (fun _ _ h=>h))
 have pinP:=d (fun i=>Shear.chi (k i) (oddWord (k i))) c
 refine ⟨pinP,?_⟩
 intro A C D X
 have u:=d (fun i x=>1+Shear.chi (k i) (oddWord (k i)) x) (.add .one c)
 have v:=d (fun i x=>Shear.chi (k i) (oddWord (k i)) x-1) (.sub c .one)
 have e (i:ι):1+pin (k i)=diag (fun x=>1+Shear.chi (k i) (oddWord (k i)) x):=by
   exact Op.point fun x t=>by rw [diag_apply,right_distrib,one_mul];rfl
 have f (i:ι):pin (k i)-1=diag (fun x=>Shear.chi (k i) (oddWord (k i)) x-1):=by
   exact Op.point fun x t=>by rw [diag_apply,sub_eq_add_neg (_:σ.K),right_distrib,neg_mul,one_mul,←sub_eq_add_neg];rfl
 simp only [reflect,e,f]
 have a:=PathPaid.plus q.hw (Bare.chain u X) (Bare.chain (Bare.chain v X) pinP)
 exact (PathPaid.scale (W:=0) (q:=fun _=>(2:σ.K)⁻¹) q.hw a
   (by rw [ofNat_eq_natCast 2];exact (Can.natC 2).inv fun _=>cast_nz.2 (by decide:2≠0))).mono
   (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)
def miniFee (h F G : Nat) := 128*h*F+4*(h+1)*G
def miniWork (v h U : Nat) := 128*h*U+(334*h+42)*v+134*h

theorem child [Venue.Char0] (hk : (antimix mode bank head).FreeWord k) (hm : (antimix mode bank head).FreeWord m)
    (hn : (antimix mode bank head).FreeWord n) (hu : (antimix mode bank head).FreeWord u)
    (hf : (antimix mode bank head).FreeWord f) (fx:∀i,0<f i)
    (pool:∀i,4*f i≤k i) (span:∀i,(k i+3)/4≤2*f i*u i) (window:∀i,2*f i*u i≤k i/2)
    (even:∀i,m i%2=0) (lower:∀i,4^(n i-1)*m i≤k i) (top:∀i,k i≤4^n i*m i)
    (q:SpinBlock.Ready (antimix mode bank head) k)
    (pencil : Executes mode cl bank (fun i=>2^k i) head (fun i => Bare.T (u i) (f i)) U F)
    (root : CliffordCNOT.Signed mode cl bank m (fun i _ => G i)) :
    Executes mode cl bank (fun i=>2^k i) head (fun i => standard (k i))
      (fun i=>miniWork (2^k i) (n i) (U i))
      (fun i=>miniFee (n i) (F i) (Slab.rows (k i) (m i)*G i)):=by
 let g (i:ι):Arc:=⟨k i,0,0,u i,f i,span i,window i,pool i,fx i⟩
 let b:=antimix mode bank head
 have hw:=q.hw
 have fit (i:ι):m i≤k i:=(Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))).via (lower i)
 have start:=Slab.signed (head:=head) (a:=fun _=>0) (n:=m) (fun i=>by rw [Nat.zero_add];exact fit i) hw q.power (.wc 0) hm root
 simp only [one_mul] at start
 have spokeP (s:Nat):PathPaid.Page mode cl bank head (fun i=>2^k i)
    (fun i=>spoke {g i with side:=s}) (fun i=>4*2^k i)
    (fun i=>16*U i+36*2^k i+16) (fun i=>16*F i):=by
  have load (z:Nat):=part_paid (fun i=>{g i with z:=z,side:=s}) hk hu hf (.wc s) (.wc z) (fun _=>rfl) q pencil
  obtain ⟨d0,v0,p0,a0⟩:=load 0
  obtain ⟨d1,v1,p1,a1⟩:=load 1
  obtain ⟨d2,v2,p2,a2⟩:=load 2
  obtain ⟨d3,v3,p3,a3⟩:=load 3
  let D:=p (p d0 d1) (p d2 d3)
  let v (i:ι):D.Cell:=((v0 i,v1 i),(v2 i,v3 i))
  let H i:(p hdr D).Cell:=(head i,v i)
  let E:=FreeReads.extend (t:=D) b v
  have mir:=mirrored (head:=H) (cl:=cl) (q.transfer E) (hk.transfer E)
  have act:=PathPaid.diff hw (Bare.chain mir.1 (PathPaid.diff hw
     (a0.header (head:=H) (U:=fun _=>0) (Can.first.pair Can.second.fst.fst))
     (a1.header (head:=H) (U:=fun _=>0) (Can.first.pair Can.second.fst.snd))))
    (PathPaid.plus hw
     (a2.header (head:=H) (U:=fun _=>0) (Can.first.pair Can.second.snd.fst))
     (a3.header (head:=H) (U:=fun _=>0) (Can.first.pair Can.second.snd.snd)))
  refine ⟨D,v,((p0.fork p1).fork (p2.fork p3)).mono (fun _=>by omega),?_⟩
  exact act.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)
 obtain ⟨d,v,pv,x⟩:=spokeP 0
 obtain ⟨e,w,pw,y⟩:=spokeP 1
 let H i:(p hdr (p d e)).Cell:=(head i,v i,w i)
 let E:=FreeReads.extend (t:=p d e) b (fun i=>(v i,w i))
 have mir:=mirrored (head:=H) (cl:=cl) (q.transfer E) (hk.transfer E)
 have act:=PathPaid.plus hw (x.header (head:=H) (U:=fun _=>0) (Can.first.pair Can.second.fst))
   (y.header (head:=H) (U:=fun _=>0) (Can.first.pair Can.second.snd))
 have tall:=hn.transfer E
 have root':=mir.2 (A:=fun i=>standard (m i)) (start.header (U:=fun _=>0) Can.first)
 have result:=PathPaid.execute (A:=fun i=>aggregate (g i)) hw tall act root'
 have out:=mir.2 (PathPaid.scale hw result (Bare.ratio tall))
 have e:(fun i=>reflect (k i) (((2:σ.K)^n i)⁻¹ • Path.iter (aggregate (g i)) (n i)
      (reflect (k i) (standard (m i)))))=fun i=>standard (k i):=by
    funext i
    rw [aggregate_eq,(exchange (fit i)).1,tree (legal (k i)) (even i) (lower i) (top i),
     ←Op.smul_mul_smul,inv_mul_cancel (Pro9.B10.Sparse.square_nz _),Op.smul_one,(exchange (le_refl _)).2]
 dsimp only [id] at out
 rw [e] at out
 refine Able.mono (out.header (Can.id.pair (pv.fork pw))) ?_ ?_
 · intro i
   simp only [miniWork,Nat.zero_add,Nat.mul_add,Nat.add_mul,Nat.one_mul,
     Nat.mul_assoc,Nat.mul_left_comm (n i.1) 3,Nat.mul_left_comm (n i.1) 5,Nat.mul_left_comm (n i.1) 16,Nat.mul_left_comm (n i.1) 36,
     Nat.mul_left_comm (n i.1) 2]
   omega
 · intro i
   simp only [miniFee,Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm (n i.1) 16,
     Nat.mul_left_comm (n i.1) 2]
   omega
end
end Pro8.Tree
end
