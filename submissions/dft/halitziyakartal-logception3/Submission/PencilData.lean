prelude
import Submission.BareRadial
import Submission.Hinge

section
open Nat (div_lt_iff_lt_mul le_add_right le_of_lt le_refl mod_lt mul_le_mul_left
  mul_le_mul_right mul_succ ne_of_gt two_pow_pos zero_le)
section
open OAI.PowerSaving.RAM.SumRing
noncomputable section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
variable [σ:Venue]
universe u
namespace Pro8
open JointSelector Bare Shear

namespace Label.Panel

section
open Nat (xor_comm xor_assoc xor_self add_le_add_left)
open Pro9.B10.Sparse (K_read frequency)
open Slab hiding H
set_option maxHeartbeats 1200000
variable (c:Panel)
def n:=2*c.f*c.m
def q:=c.P*c.P
def M:=c.t*c.q
def rack:Rack:=⟨c.n,c.b,c.M⟩
def start:=c.rack.cap+c.b*(c.t*(c.P+1))
def loc (j d:Nat):=c.rack.cap+c.b*(j+c.t*d)
def pos (i:Nat):=2*c.f*i
def arg (i u t:Nat):=field c.f (c.pos i+u*c.f) t
def mem (j d t:Nat):=field c.b (c.loc j d) t
def beam (i u a t:Nat):=if a=0 then 0 else Hinge.chunk c.b (c.arg i u t) (a-1)
def slide (i a j d e t:Nat):=update (c.loc j d) (c.beam i 1 a t) (update (c.loc j e) (c.beam i 1 a t) t)
def sign (i a j d e t:Nat):=chi c.b (c.beam i 0 a t) (c.mem j d t ^^^ c.mem j e t)
def phase (i a t:Nat):=chi c.b (c.beam i 0 a t) (c.beam i 1 a t)
def dir (i a j d e:Nat):=Bare.box c.n 0 (ChargedChart.diag (c.sign i a j d e)*Bare.pull (c.slide i a j d e))
variable {c} {i l j k d e u v w q r s:Nat}
section
omit σ
theorem fit (p:i<c.m):c.pos i+2*c.f≤c.n:=by
 rw [pos,←mul_succ];exact mul_le_mul_left _ p
theorem floor (c:Panel)(j d:Nat):c.n≤c.loc j d:=
 (show c.n≤c.rack.cap from le_add_right ..).via (le_add_right ..)
theorem ceilL (p:j<c.t)(h:d≤c.P):c.loc j d+c.b≤c.start:=by
 rw [loc,Nat.add_assoc,←mul_succ,start,mul_succ c.t]
 exact add_le_add_left (mul_le_mul_left _ (by have:=mul_le_mul_left c.t h;omega)) _
theorem sep (p:j<c.t)(r:k<c.t)(u:j≠k ∨ d≠e):
 c.loc j d+c.b≤c.loc k e ∨ c.loc k e+c.b≤c.loc j d:=by
 have h:j+c.t*d≠k+c.t*e:=by
   intro z
   have l:=congrArg (·%c.t) z
   simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt r] at l
   subst k
   exact (u.resolve_left (not_not_intro rfl)) (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel z))
 simp only [loc,Nat.add_assoc,←mul_succ]
 exact (Nat.lt_or_gt_of_ne h).imp (fun a=>add_le_add_left (mul_le_mul_left _ a) _)
   (fun a=>add_le_add_left (mul_le_mul_left _ a) _)
theorem beamL (c:Panel)(i q j t:Nat):c.beam i q j t<2^c.b:=by
 unfold beam;split
 · exact two_pow_pos _
 exact Walk.inWord ..
theorem fixed (p:i<c.m)(a:c.n≤k)(u:q≤1)(j x t:Nat):
 c.beam i q j (update k x t)=c.beam i q j t:=by
 have h:=(fit p).via a
 have z:=Nat.mul_le_mul_right c.f u
 rw [Nat.one_mul] at z
 rw [beam,beam,arg,low_field _ (show c.pos i+q*c.f+c.f≤k by omega)];rfl

theorem stable (p:i<c.m)(a:q≤1)(l s j k d e t:Nat):
 c.beam i q k (c.slide l s j d e t)=c.beam i q k t:=by
 rw [slide,fixed p (floor ..) a,fixed p (floor ..) a]
end
theorem signL (s:Nat) (p:i<c.m)(r:j<c.t)(l:d≤c.P)(m:e≤c.P):
 Below c.start (c.dir i s j d e):=by
 have a:=(floor c j d).via ((le_add_right ..).via (ceilL r l))
 have B:=below_H (j:=0) (f:=c.n) (b:=c.start) (by omega)
 unfold dir Bare.box
 refine (B.mul ((below_diag _ ?_).mul (below_move ?_ ?_)) |>.mul B).smul _
 · intro k t x y
   rw [sign,fixed p (a.via t) (by decide),mem,mem,low_field _ ((ceilL r l).via t),low_field _ ((ceilL r m).via t)];rfl
 · intro k t y
   rw [slide,change_high (beamL ..) ((ceilL r l).via t),change_high (beamL ..) ((ceilL r m).via t)]
 intro k t x y
 rw [slide,fixed p (a.via t) (by decide),change_commute _ k,change_commute (c.loc j d) k];rfl
variable [Venue.Char0]
theorem rd (c:Panel)(i s j d e:Nat)(x:Line)(t:Nat):
 Slab.H c.n 0 (c.dir i s j d e x) t=c.sign i s j d e t*Slab.H c.n 0 x (c.slide i s j d e t):=by rw [dir,Bare.box_read];rfl
theorem privateK (c:Panel)(p:l<c.m)(i s j d e:Nat):
 Commute (c.dir i s j d e) (Bare.K c.f (c.pos l)):=by
 refine Bare.H_compare c.n fun x=>funext fun t=>?_
 rw [Op.mul_apply,Op.mul_apply,rd,K_read (fit p),K_read (fit p),rd]
 have a:=(fit p).via (floor c j d)
 have b:=(fit p).via (floor c j e)
 rw [frequency,frequency,slide,low_field _ (by omega:c.pos l+c.f≤c.loc j d),low_field _ (by omega:c.pos l+c.f≤c.loc j e),
   low_field _ (by omega:c.pos l+c.f+c.f≤c.loc j d),low_field _ (by omega:c.pos l+c.f+c.f≤c.loc j e),mul_left_comm]

omit σ [Venue.Char0] in
theorem spare (p:j<c.t)(r:k<c.t)(u:j≠k ∨ d≠e){x:Nat}(l:x<2^c.b)(t:Nat):
 c.mem k e (update (c.loc j d) x t)=c.mem k e t:=by
 have a:=sep p r u
 exact change_other l (by omega) _
theorem other (P:i<c.m)(Q:l<c.m)(p:j<c.t)(r:k<c.t)(a:j≠k)(s a' d e u v:Nat):
 Commute (c.dir i s j d e) (c.dir l a' k u v):=by
 refine Bare.H_compare c.n fun x=>funext fun t=>?_
 simp only [Op.mul_apply,rd,sign,stable P (zero_le _),stable Q (zero_le _)]
 rw [slide,spare p r (.inl a) (beamL ..),spare p r (.inl a) (beamL ..),spare p r (.inl a) (beamL ..),spare p r (.inl a) (beamL ..)]
 simp only [slide,spare r p (.inl a.symm) (beamL ..),fixed P (floor ..) (le_refl _),fixed Q (floor ..) (le_refl _)]
 rw [mul_left_comm]
 simp only [update,xor_assoc];ac0
theorem same (c:Panel)(i s j d:Nat):c.dir i s j d d=1:=by
 refine Bare.H_compare c.n fun x=>funext fun t=>?_
 rw [rd,sign,slide,change_twice,xor_self,chi_zero,one_mul];rfl
theorem cross (P:i<c.m)(p:j<c.t)(s:Nat)(a:d<c.P)(b:e<c.P)(x:Line)(t:Nat):
 Slab.H c.n 0 (c.dir i s j c.P d (c.dir i s j c.P e x)) t=
 (if d=e then 1 else c.phase i s t)* Slab.H c.n 0 (c.dir i s j d e x) t:=by
 rw [rd,rd,rd,sign,sign,sign,stable P (zero_le _),slide]
 have m (y:Nat):c.mem j c.P (update (c.loc j c.P) (c.beam i 1 s t) y)=c.mem j c.P y ^^^ c.beam i 1 s t:=change_here (beamL ..) _ _
 rw [m,spare p p (.inr (Nat.ne_of_lt a)) (beamL ..),spare p p (.inr (Nat.ne_of_gt b)) (beamL ..)]
 simp only [slide,fixed P (floor ..) (le_refl _)]
 rw [change_commute (c.loc j e) (c.loc j c.P),change_twice,change_commute (c.loc j e) (c.loc j d),
   ←mul_assoc,←chi_xor]
 by_cases z:d=e
 · subst e
   have n:c.mem j d (update (c.loc j d) (c.beam i 1 s t) t)=c.mem j d t ^^^ c.beam i 1 s t:=change_here (beamL ..) _ _
   rw [n,ite_eq_left rfl]
   simp only [xor_self,chi_zero,one_mul]
   have u (a b c:Nat):a^^^b^^^(a^^^c^^^(b^^^c))=0:=by
     rw [show a^^^c^^^(b^^^c)=(a^^^b)^^^(c^^^c) by ac0,xor_self,Nat.xor_zero,xor_self]
   rw [u,chi_zero,one_mul]
 rw [spare p p (.inr z) (beamL ..),ite_eq_right z,←mul_assoc,phase,←chi_xor]
 congr 2
 rw [xor_comm (c.mem j c.P t) (c.mem j d t),xor_assoc _ (c.mem j c.P t),xor_assoc (c.mem j c.P t),←xor_assoc (c.mem j c.P t),xor_self,Nat.zero_xor];ac0

theorem skip (c:Panel)(i j d e:Nat):c.dir i 0 j d e=1:=by
 refine Bare.H_compare c.n fun x=>funext fun t=>?_
 rw [rd,sign,slide,chi_swap]
 simp [beam,update,one_mul,chi_zero]

def arm (c:Panel)(i b w:Nat):Nat→Op
 |0=>1
 |j+1=>c.dir i (c.pick b j) j c.P (c.atV w j)*arm c i b w j
def bridge (c:Panel)(i b w v:Nat):Nat→Op
 |0=>1
 |j+1=>c.dir i (c.pick b j) j (c.atV w j) (c.atV v j)*bridge c i b w v j
def spark (c:Panel)(i b w v t j:Nat):σ.K:=if c.atV w j=c.atV v j then 1 else c.phase i (c.pick b j) t
omit σ [Char0] in
theorem letter (c:Panel)(w j:Nat):c.atV w j<c.P:=Walk.inWord ..
omit [Venue.Char0] in
theorem armL (p:i<c.m)(h:j≤c.t)(b w:Nat):Below c.start (c.arm i b w j):=by
 induction j with
 |zero=>exact below_one _
 |succ j ih=>exact (signL _ p h (le_refl _) (le_of_lt (letter ..))).mul (ih (by omega))
theorem armK (p:l<c.m)(b w i j:Nat):Commute (c.arm i b w j) (Bare.K c.f (c.pos l)):=by
 induction j with
 |zero=>exact (Commute.one_right _).symm
 |succ j ih=>exact (privateK c p ..).mul_left ih
theorem inter (p:i<c.m)(h:j≤k)(l:k<c.t)(b w x s:Nat):
 Commute (c.arm i b w j) (c.dir i s k c.P x):=by
 induction j with
 |zero=>exact (Commute.one_right _).symm
 |succ j ih=>exact (other p p (by omega:j<c.t) l (by omega) ..).mul_left (ih (by omega))

theorem arms (p:i<c.m)(h:j≤c.t)(b w v:Nat)(x:Line)(t:Nat):
 Slab.H c.n 0 ((c.arm i b w j*c.arm i b v j) x) t=
 Venue.P (c.spark i b w v t) j * Slab.H c.n 0 (c.bridge i b w v j x) t:=by
 induction j generalizing t with
 |zero=>rw [unit,one_mul];rfl
 |succ j ih=>
  rw [arm,arm,exchange _ _ (inter p (le_refl _) h ..),Op.mul_apply,Op.mul_apply,
    cross p h _ (letter ..) (letter ..),rd,ih (by omega),bridge,Op.mul_apply,rd,times]
  have z:c.spark i b w v (c.slide i (c.pick b j) j (c.atV w j) (c.atV v j) t)=c.spark i b w v t:=by
    funext r;simp only [spark,phase,stable p (zero_le _),stable p (le_refl _)]
  rw [z];unfold spark;ac0

def exactSlots (c:Panel) (x w v:Nat):Prop:=∀j<c.t,c.pick x j=0 ↔ c.atV w j=c.atV v j
def stamp (c:Panel) (x:Nat):σ.K:=Walk.score c.L c.d c.t x
def bill (c:Panel) (b:Nat):σ.K:=Walk.share c.L c.d c.t b
variable {x b:Nat}
omit [Char0] in
theorem factor (u:c.stamp x≠0) (p:c.exactSlots x w v) (i t:Nat):
 Venue.P (c.spark i x w v t) c.t=frequency c.f (c.pos i) t:=by
 let g j:=c.phase i j t
 have e:g 0=1:=by simp [g,phase,beam]
 have h (j) (l:j<c.t):c.spark i x w v t j=g (c.pick x j):=by
   unfold spark;split
   · rename_i a;rw [(p j l).mpr a,e]
   rfl
 change Walk.score c.L c.d c.t x≠0 at u
 rw [P_congr h]
 unfold pick
 rw [Walk.parity g e (fun _=>chi_unit ..) u,frequency]
 unfold g
 have y:c.f=c.b*c.d:=Nat.mul_comm ..
 rw [y,Hinge.splitChi]
 simp only [phase,beam,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,arg,Nat.one_mul,Nat.zero_mul,Nat.add_zero,y]

theorem close (p:i<c.m) (u:c.stamp x≠0) (e:c.exactSlots x w v):
 c.arm i x w c.t*Bare.K c.f (c.pos i)*c.arm i x v c.t=c.bridge i x w v c.t:=by
 rw [(armK p ..).eq,mul_assoc]
 refine Bare.H_compare c.n fun X=>funext fun t=>?_
 rw [Op.mul_apply,K_read (fit p),arms p (le_refl _),factor u e,←mul_assoc,frequency,chi_unit,one_mul]

open scoped Classical
def tax (c:Panel) (x:Nat):σ.K:=Venue.P (fun j=>if c.pick x j=0 then 1 else -1) c.t
omit [Char0] in
theorem filter (n:Nat)(p:Nat→Prop)[DecidablePred p](f:Nat→σ.K):
 Venue.P (fun i=>if p i then f i else 0) n=@ite σ.K (∀i<n,p i) (Classical.propDecidable _) (Venue.P f n) 0:=by
 split
 · rename_i e;exact P_congr fun i hi=>ite_eq_left (e i hi)
 rename_i e
 obtain ⟨i,h⟩:=Classical.not_forall.mp e
 obtain ⟨l,u⟩:=Classical.not_imp.mp h
 exact Hinge.P0 l (ite_eq_right u)
def clasp (c:Panel)(i b w v:Nat):=
 c.arm i b w c.t*Bare.K c.f (c.pos i)*c.arm i b v c.t
def whole (c:Panel)(i w v b:Nat):=
 ((if c.quiet b w v then c.tax b else 0)*c.bill b) • c.clasp i b w v
def gift (c:Panel)(i w v x:Nat):=
 ((if c.exactSlots x w v then c.tax x else 0)*c.stamp x) • c.bridge i x w v c.t
def refund (c:Panel)(b:Nat):= -(c.tax b*c.bill b)
def rebate (c:Panel)(i w v b:Nat):=
 if c.d<c.s b c.t ∧ c.quiet b w v then c.refund b • c.clasp i b w v else 0

open Walk (tree)
section
variable {L d t h:Nat}

def letters (L x:Nat) (A:Nat→Nat→Op):Nat→Op
 |0=>1
 |h+1=>A h (Hinge.chunk L x h)*letters L x A h

def mean (L t h:Nat)(s:Bool)(A:Nat→Nat→Op)(r y:Nat):=
 S (fun x=>tree L t x s h r y • letters L x A h) (2^(L*h))
def advance (s:Bool)(c r y:Nat)(X:Nat→Nat→Op)(i:Nat):=
 let W:=X (r-1) (c+1)
 let U:=X r (y+2)+(if y≤c ∧ c≤y+1 then W else 0)
 let V:=X r y-(if c≤y ∧ y≤c+1 then W else 0)
 if r=0 then (if i=0 then X r (y+2) else 0) else
 if i=0 then (if s then U else (2:σ.K)⁻¹ • (U+V)) else if i=r then (2:σ.K)⁻¹ • (U-V) else 0

omit [Char0] in
theorem nextMean (L t h:Nat)(s:Bool)(A:Nat→Nat→Op)(r y:Nat):
 mean L t (h+1) s A r y=S (fun i=>A h i*advance s (t-(h+1)) r y (mean L t h s A) i) (2^L):=by
 unfold mean
 rw [Nat.mul_succ,Nat.add_comm _ L,Nat.pow_add,blocks]
 refine S_congr fun i hi=>?_
 let X x:=tree L t (i*2^(L*h)+x) s (h+1) r y
 refine Eq.trans (b:=A h i*S (fun x=>X x • letters L x A h) (2^(L*h))) ?_ ?_
 · rw [S_lmul]
   refine S_congr fun x hx=>?_ 
   have e (k:Nat)(l:k≤h):letters L (i*2^(L*h)+x) A k=letters L x A k:=by
     induction k with
     | zero=>rfl
     | succ k ih=>rw [letters,letters,Walk.low hx i l,ih (by omega)]
   rw [letters,e h (le_refl _),Walk.high hx hi,Op.mul_smul]
 congr 1
 have h1 {P:Prop}[Decidable P](a b:σ.K)(X:Op):
    (if P then a else b) • X=if P then a • X else b • X:=by split <;>rfl
 have h2 {P:Prop}[Decidable P](a b:Nat→Op)(n):
    S (fun j=>if P then a j else b j) n=if P then S a n else S b n:=by split <;>rfl
 have h3 (a b:σ.K)(X:Op):(a-b) • X=a • X-b • X:=
   apart (by rw [←Op.add_smul,minus_plus])
 have r0 (x)(hx:x<2^(L*h)): X x=
      (if r=0 then (if i=0 then tree L t x s h r (y+2) else 0) else
       Walk.blend s r i (tree L t x s h r (y+2)+Walk.gate y (t-(h+1)) (tree L t x s h (r-1) (t-(h+1)+1)))
          (tree L t x s h r y-Walk.gate (t-(h+1)) y (tree L t x s h (r-1) (t-(h+1)+1)))):=by
    unfold X;rw [tree,Walk.high hx hi,Walk.earlier hx]
 refine Eq.trans (S_congr fun x hx=>congrArg (· • letters L x A h) (r0 x hx)) ?_
 simp only [advance,Walk.blend,Walk.gate,h1,h2,h3,Op.add_smul,Op.zero_smul,Op.smul_mul_smul,
    S_zero,S_add,S_sub,Op.sum_smul]

theorem affine (A B:Nat→Nat→Op)
 (e:∀j<t,∀i<2^L,B j i=A j 0+(if i=0 then 0 else A j i))
 (r y:Nat)(l:h≤t)(u:r<2^L):
 mean L t h true A r y=mean L t h false B r y:=by
 induction h generalizing r y with
 |zero=>simp [mean,letters,tree]
 |succ h ih=>
   let c:=t-(h+1)
   let X:=mean L t h true A
   let V:=advance false c r y X
   have m:S V (2^L)=advance true c r y X 0:=by
     by_cases z:r=0
     · rw [S_pick (two_pow_pos _)]
       · simp [V,advance,z]
       intro i _ hi;simp [V,advance,z,hi]
     have k:S V (2^L)=V 0+V r:=by
       have d:=(S_delta V r (2^L)).trans (ite_eq_left u)
       have a:=S_delta V 0 (2^L)
       rw [ite_eq_left (two_pow_pos _)] at a
       rw [←a,←d,←S_add]
       refine S_congr fun i _=>?_
       by_cases q:i=0 <;> by_cases j:i=r <;> simp [V,advance,z,Ne.symm z,q,j,plus_zero,add_zero]
     rw [k]
     simp only [V,advance,z,↓reduceIte]
     have p (U V:Op):(2:σ.K)⁻¹ • (U+V)+(2:σ.K)⁻¹ • (U-V)=U:=by
       have d:(U+V)+(U-V)=U+U:=by rw [sub_eq_add_neg,rotate,add_comm V,neg_add_cancel,add_zero]
       rw [←show ∀a b:Op,(2:σ.K)⁻¹ • (a+b)=(2:σ.K)⁻¹ • a+(2:σ.K)⁻¹ • b from
         fun _ _=>Op.point fun _ _=>left_distrib ..,d,←Op.dbl,←Op.smul_mul_smul,inv_mul_cancel two_ne_zero,Op.smul_one]
     exact p .. 
   rw [nextMean,nextMean]
   refine Eq.trans (b:=S (fun i=>A h 0*V i+(if i=0 then 0 else A h i*V i)) (2^L)) ?_ ?_
   · have k:=S_delta (fun _=>A h 0*advance true c r y X 0) 0 (2^L)
     rw [ite_eq_left (two_pow_pos _)] at k
     rw [S_add,←S_lmul,m,←k,←S_add]
     refine S_congr fun i _=>?_
     by_cases v:i=0 <;> simp [v,V,X,c,advance,plus_zero,add_zero]
   refine S_congr fun i hi=>?_
   rw [e _ (by omega) _ hi,right_distrib]
   simp only [V,X,c,advance,ih _ _ (by omega) u,ih (r-1) _ (by omega) (by omega)]
   by_cases v:i=0 <;> simp [v,zero_mul]

end

def pass (s:Bool)(d e z:Nat):Prop:=if s then (z=0→d=e) else (z=0↔d=e)
def knob (c:Panel)(i w v:Nat)(s:Bool)(j z:Nat):Op:=
 ((if pass s (c.atV w j) (c.atV v j) z then if z=0 then 1 else -1 else 0):σ.K) •
 (c.dir i z j c.P (c.atV w j)*c.dir i z j c.P (c.atV v j))
theorem collect (p:i<c.m)(w v:Nat):
 S (c.whole i w v) c.count=S (c.gift i w v) c.count:=by
 let T:=c.knob i w v
 have a:=affine (L:=c.L) (t:=c.t) (T true) (T false) (by
   intro j l z _
   by_cases h:z=0
   · subst z;simp [T,knob,pass,add_zero]
   by_cases e:c.atV w j=c.atV v j
   · have u (r:Nat):c.dir i r j c.P (c.atV v j)*c.dir i r j c.P (c.atV v j)=1:=by
       refine Bare.H_compare c.n fun X=>funext fun t=>?_
       rw [Op.mul_apply,cross p l _ (letter ..) (letter ..),ite_eq_left rfl,one_mul,same]
     simp only [T,knob,pass,e,h,u]
     simp [←Op.add_smul,add_comm (1:σ.K),neg_add_cancel,Op.zero_smul]
   simp [T,knob,pass,h,e,Op.zero_smul,plus_zero]) c.d 0 (h:=c.t) (le_refl _) (by rw [c.honest.1];omega)
 have r (s:Bool)(x:Nat):
   letters c.L x (T s) c.t=(@ite σ.K (∀j<c.t,pass s (c.atV w j) (c.atV v j) (c.pick x j))
     (Classical.propDecidable _) (c.tax x) 0) • (c.arm i x w c.t*c.arm i x v c.t):=by
   rw [tax,←filter]
   generalize e:c.t=k
   have h:=Nat.le_of_eq e.symm
   clear e
   induction k with
   | zero=>rw [unit,Op.smul_one,arm,one_mul];rfl
   | succ k ih=>
     rw [letters,ih (by omega),times,arm,arm,exchange _ _ (inter p (le_refl _) h ..),
         Op.mul_smul,Op.smul_mul_smul]
     unfold T;rw [knob,Op.smul_mul];rfl
 let K:=Bare.K c.f (c.pos i)
 refine Eq.trans ?_ ((congrArg (K*·) a).trans ?_)
 · unfold mean;rw [S_lmul];refine S_congr fun x _=>?_
   simp only [r,Op.mul_smul,←Op.smul_mul_smul,whole,bill,Walk.share,
     clasp,(armK p ..).eq,mul_assoc,mul_comm];rfl
 unfold mean;rw [S_lmul];refine S_congr fun x _=>?_
 simp only [r,Op.mul_smul,←Op.smul_mul_smul,gift,K]
 change (c.stamp x*(if c.exactSlots x w v then c.tax x else 0)) • _ = _
 by_cases e:c.stamp x=0
 · rw [e,zero_mul,mul_zero,Op.zero_smul,Op.zero_smul]
 split
 · rw [←close p e (by assumption),(armK p ..).eq,mul_assoc,mul_comm]
 rw [zero_mul,mul_zero,Op.zero_smul,Op.zero_smul]

omit σ [Char0] in
theorem blank (c:Panel)(j:Nat):c.pick 0 j=0:=by simp [pick,Hinge.chunk,field]
omit σ [Char0] in
theorem blankS (c:Panel):c.s 0 c.t=0:=
 (Bill.congr_total (b:=fun _=>0) fun j _=>ite_eq_left (blank c j)).trans (Bill.empty _)
omit σ [Char0] in
theorem lowS (l:x<c.count)(e:c.s x c.t=0):x=0:=by
 apply (unpack l (two_pow_pos _)).mp
 intro j hj
 have a:=Walk.part (fun j=>if c.pick x j=0 then 0 else 1) hj
 rw [show Bill.total (fun j=>if c.pick x j=0 then 0 else 1) c.t=0 from e] at a
 change c.pick x j=c.pick 0 j
 rw [blank]
 split at a <;> omega

theorem emptyClasp (c:Panel)(i w v:Nat):c.clasp i 0 w v=Bare.K c.f (c.pos i):=by
 have a (y j:Nat):c.arm i 0 y j=1:=by
   induction j with
   | zero=>rfl
   | succ j ih=>rw [arm,blank,skip,ih,one_mul]
 rw [clasp,a,a,one_mul,mul_one]

theorem balance (p:i<c.m) (hw:w<c.volume)(hv:v<c.volume):
 S (c.rebate i w v) c.count+S (c.gift i w v) c.count=if w=v then Bare.K c.f (c.pos i) else 0:=by
 rw [←collect p,←S_add,S_pick (show 0<c.count from two_pow_pos _)]
 · have h:c.quiet 0 w v↔w=v:=
     ⟨fun e=>(unpack hw hv).mp (fun j hj=>e j hj (blank ..)),fun e _ _ _=>by rw [e]⟩
   have f:c.bill 0=1:=Walk.initial c.honest (blankS c)
   have z:c.tax 0=1:=(P_congr (g:=fun _=>1) (fun j _=>ite_eq_left (blank c j))).trans (P_one _)
   unfold whole rebate
   simp only [blankS,Nat.not_lt_zero,false_and,↓reduceIte,plus_zero,h,z,f,emptyClasp,mul_one]
   split
   · rw [Op.smul_one]
   rw [Op.zero_smul]
 intro b l y
 unfold whole rebate
 by_cases e:c.quiet b w v
 · by_cases h:c.d<c.s b c.t
   · simp only [e,h,true_and,ite_true,refund,←Op.add_smul,neg_add_cancel,Op.zero_smul]
   have u:c.bill b=0:=Walk.swept c.honest (Nat.pos_of_ne_zero fun q=>y (lowS l q)) (Nat.le_of_not_gt h)
   simp only [e,h,false_and,ite_true,ite_false,u,mul_zero,Op.zero_smul,plus_zero]
 simp only [e,and_false,ite_false,zero_mul,Op.zero_smul,plus_zero]
end

section
open Nat (xor_comm xor_assoc xor_self add_le_add_left)
open JordanProduct Resolver
open scoped Classical
set_option maxHeartbeats 1500000
variable (c:Panel)
def top:=c.start+c.r*c.t
def Z:=2^c.t*c.count*c.m
def home (x:Nat):=field (c.r*c.t) c.start x
def place (w x:Nat):=update c.start (c.home x ^^^ w) x
def V (w:Nat):=Bare.pull (c.place w)
def move (w j k:Nat):=update (c.r*j) (c.atV w j ^^^ k) w
def token (j d e:Nat):Digit:=
 ⟨c.r,c.start+c.r*j,e%c.P,d%c.P,mod_lt _ (two_pow_pos _),mod_lt _ (two_pow_pos _)⟩
variable {c} {d e i j k l w v x y z:Nat}
section
omit σ
theorem homeL (c:Panel)(x):c.home x<c.volume:=field_lt ..
theorem pp (c:Panel):0<c.P:=two_pow_pos _
theorem pQ (c:Panel):0<c.q:=Nat.mul_pos c.pp c.pp
theorem pt (h:j<c.t):c.r*j+c.r≤c.r*c.t:=by rw [←mul_succ];exact mul_le_mul_left _ h
theorem away (h:j<c.t):c.start+c.r*j+c.r≤c.top:=by
 rw [Nat.add_assoc];exact add_le_add_left (pt h) _
theorem home_at (h:w<c.volume)(t:Nat):c.home (c.place w t)=w:=by
 rw [place,home,change_here (Nat.xor_lt_two_pow (c.homeL t) h),←home]
 simp [←xor_assoc]
theorem inMove (h:w<c.volume)(p:j<c.t)(l:k<c.P):c.move w j k<c.volume:=
 change_lt h (Nat.xor_lt_two_pow (c.letter w j) l) (pt p)
theorem onMove (c:Panel)(w j:Nat)(l:k<c.P):c.atV (c.move w j k) j=k:=by
 change field c.r (c.r*j) (update (c.r*j) _ w)=_
 rw [change_here (Nat.xor_lt_two_pow (c.letter w j) l)]
 change c.atV w j ^^^ (c.atV w j ^^^ k)=_
 simp [←xor_assoc]
theorem past (l:k<c.P)(a:i≠j)(w:Nat):c.atV (c.move w j k) i=c.atV w i:=by
 refine change_other (n:=c.r) (m:=c.r) (Nat.xor_lt_two_pow (c.letter w j) l) ?_ _
 rw [←mul_succ,←mul_succ]
 exact (Nat.lt_or_gt_of_ne a).elim (fun f=>.inr (mul_le_mul_left _ f)) (fun f=>.inl (mul_le_mul_left _ f))
end
theorem see (c:Panel)(w:Nat)(x:Line)(t:Nat):c.V w x t=x (c.place w t):=rfl
theorem Vlow (h:w<c.volume):Below c.top (c.V w):=by
 refine below_move (fun _ a _=>change_high (Nat.xor_lt_two_pow (c.homeL _) h) a _) ?_
 intro m p u t
 unfold place home
 rw [low_field _ p,change_commute]
theorem peer {A:Op}(h:Below c.start A)(w:Nat):Commute (c.V w) A:=by
 have p:c.V w=upper c.start (fun _=>1) (fun t=>t%c.volume ^^^ w):=Op.point fun _ _=>(one_mul _).symm
 rw [p];exact (h _ (le_refl _) _ _).symm

theorem openToken (h:w<c.volume)(a:j<c.t)(r:d<c.P)(s:e<c.P):
 c.V w*(c.token j d e).gate=if c.atV w j=d then c.V (c.move w j e) else 0:=by
 refine Op.point fun x t=>?_
 have b:field c.r (c.start+c.r*j) (c.place w t)=c.atV w j:=by
   rw [←nest (pt a)]
   change Hinge.chunk c.r (c.home (c.place w t)) j=_
   rw [home_at h];rfl
 change (if field c.r (c.start+c.r*j) (c.place w t)=d%c.P then (1:σ.K) else 0)*
   x (update (c.start+c.r*j) (e%c.P ^^^ d%c.P) (c.place w t))=_
 rw [b,Nat.mod_eq_of_lt r,Nat.mod_eq_of_lt s]
 split
 · rename_i e0
   rw [one_mul,see,move,e0,xor_comm e d]
   apply congrArg x
   unfold place
   rw [show ∀u v,update (c.start+c.r*j) u v=update c.start (u*2^(c.r*j)) v from
     fun u v=>by rw [update,update,Nat.pow_add,Nat.mul_comm (2^c.start),Nat.mul_assoc],
     Bare.change_join,update,update,xor_comm _ (c.home t ^^^ w),xor_assoc];rfl
 rw [zero_mul];rfl

variable (c)
def LHS (p:Route)(d _e:Nat):Nat:=match p with
 |.free=>d
 |.coded _=>c.P
def RHS (p:Route)(d e:Nat):Nat:=match p with
 |.free=>e
 |.coded b=>if b then d else e
variable {c}{p:Route}{a f n r:Nat}
open DigitArith
section
omit σ
theorem lim (p:Route)(u:d<c.P)(v:e<c.P):c.LHS p d e≤c.P ∧ RHS p d e≤c.P:=by
 cases p with
 | free=>exact ⟨le_of_lt u,le_of_lt v⟩
 | coded b=>exact ⟨le_refl _,by rw [RHS];split <;>omega⟩
end

variable [Venue.Char0]

def rest (c:Panel)(j w v:Nat):Prop:=∀d,j≤d→d<c.t→c.atV w d=c.atV v d
omit σ [Venue.Char0] in
theorem after (u:j<c.t)(l:k<c.P):
 c.rest j (c.move w j k) v ↔ c.rest (j+1) w v ∧ k=c.atV v j:=by
 constructor
 · intro f
   refine ⟨fun r h b=>?_,(c.onMove w j l).symm.trans (f _ (le_refl _) u)⟩
   rw [←past l (show r≠j by omega)]
   exact f _ (by omega) b
 rintro ⟨f,g⟩ r a b
 by_cases e:r=j
 · subst r;rw [onMove c w j l,g]
 rw [past l e];exact f r (by omega) b

def unrolled (c:Panel)(p:Route)(i x w v j:Nat):Op:=match p with
 |.free=>c.bridge i x w v j
 |.coded b=>c.arm i x (if b then w else v) j

variable {u:Nat}

omit [Char0] σ in
theorem margin (c:Panel):c.n≤c.start:=
 (show c.n≤c.rack.cap from le_add_right ..).via (le_add_right ..)

end

section
open Resolver JordanProduct DigitArith Path Motion
set_option maxHeartbeats 1500000
variable (c:Panel)
def a0 (r:Nat):=r%c.q/c.P
def a1 (r:Nat):=r%c.q%c.P
def hand (p:Route)(r:Nat):=c.LHS p (c.a0 r) (c.a1 r)
def glove (p:Route)(r:Nat):=RHS p (c.a0 r) (c.a1 r)
def wrist (p:Route)(r:Nat):=if c.hand p r=c.glove p r then c.P else c.hand p r
def shard (r:Nat):=r/c.q
def hook (r:Nat):=c.token (c.shard r) (c.a0 r) (c.a1 r)
def locAt (i l u:Nat):=c.pos i+u*c.f+c.b*(l-1)
def switchOff (p:Route)(r l:Nat):=if l=0 then 1 else if c.hand p r=c.glove p r then 1 else 0
variable {c}{r i j k h d e l v u n:Nat}
section
omit σ
theorem a0L (c:Panel)(r:Nat):c.a0 r<c.P:=(div_lt_iff_lt_mul c.pp).mpr (mod_lt _ c.pQ)
theorem a1L (c:Panel)(r:Nat):c.a1 r<c.P:=mod_lt _ c.pp
theorem shardL (g:r<c.M):c.shard r<c.t:=(div_lt_iff_lt_mul c.pQ).mpr g
theorem handL (c:Panel)(r:Nat)(p:Route):
 c.wrist p r≤c.P ∧ c.glove p r≤c.P ∧ c.wrist p r≠c.glove p r:=by
 have a:=c.a0L r
 have b:=c.a1L r
 unfold wrist hand glove
 cases p with
 |free=>rw [LHS,RHS];split <;>omega
 |coded u=>rw [LHS,RHS];cases u <;>simp <;>omega

def dock (c:Panel)(p:Route):Dock c.rack c.start where
 x r:=c.loc (c.shard r) (c.wrist p r)
 y r:=c.loc (c.shard r) (c.glove p r)
 h r h:=
   let l:=shardL h
   let f:=c.handL r p
   ⟨le_add_right ..,le_add_right ..,ceilL l f.1,ceilL l f.2.1,sep l l (.inr f.2.2)⟩
theorem entryBd (p:i<c.m)(v:l≤c.d)(a:u≤1)(x:0<c.t):c.locAt i l u+c.b≤c.n:=by
 have y:=fit p
 have b:=mul_le_mul_right c.f a
 rw [Nat.one_mul] at b
 have z:c.b*(l-1+1)≤c.f:=by
   rw [f,Nat.mul_comm c.d];exact mul_le_mul_left _ (by unfold t at x;omega)
 rw [mul_succ] at z;unfold locAt;omega
end

def loom (c:Panel)(p:Route):Loom where
 R:=c.rack
 w:=c.start
 e:=c.top
 t:=c.t
 q:=c.q
 Z:=c.Z
 doc:=c.dock p
 B r:=(c.hook r).gate
 room:=le_add_right ..
 top:=le_add_right ..
 qpos:=c.pQ
 m:=rfl
 cutoff _ h:=Digit.below _ (away (shardL h))
 free _ _ _ h:=Digit.free _ (le_add_right ..) _ h
omit σ in
theorem beamAt (g:0<l)(a:l≤c.d)(i u t:Nat):field c.b (c.locAt i l u) t=c.beam i u l t:=by
 rw [beam,ite_eq_right (ne_of_gt g),Hinge.chunk,arg,nest (by
    rw [←mul_succ,f,Nat.mul_comm c.d];exact mul_le_mul_left _ (by omega))]
 rfl
variable [Char0]

end

section
open Resolver Motion MixedLifts PathPaid
set_option maxHeartbeats 1400000
universe v
variable {mode:Bool}{ι:Type u}{b:Bench mode ι}{κ:Type v}{o:Bench mode κ}{φ:κ→ι}
 {C:ι→Panel}{K X Y D:ι→Nat}
def drive (c:Panel)(on:Bool)(m:Nat):Gains:=if on then prefixGain m else fun i x=>chi c.m (x%2^c.m) (2^i)

namespace Stock
theorem eqF {V:ι→Nat} (x:b.FreeWord X)(y:b.FreeWord Y)(u:b.FreeWord D)(v:b.FreeWord V):
 b.FreeWord fun i=>if X i=Y i then D i else V i:=by
  let t:=(x.sub y).add (y.sub x)
  refine ⟨(t.toMoves.branch u.toMoves v.toMoves).toPoly _ |>.congr ?_,
          (u.small.add v.small).mono fun _=>by split <;>omega⟩
  intro i
  by_cases h:X i=Y i
  · simp [h]
  rw [ite_eq_right (by omega),ite_eq_right h]
end Stock
end

end Label.Panel
namespace Label.Rack
open PathPaid MixedLifts Motion
theorem carryK (c:Rack):
 c.base=Bare.pull (Bare.pack c.block (fun _=>c.n))*Bare.T c.m c.b*Bare.pull (Bare.unpack c.block (fun _=>c.n)):=by
 have law:Bare.Choice c.block (c.n+c.block) (fun _=>c.n):=⟨fun _=>le_refl _,fun _ _ _=>rfl⟩
 rw [base,Bare.T,S_lmul,S_mul]
 refine S_congr fun j l=>Op.point fun x t=>?_
 change Bare.K c.b (c.atP j) x t=Bare.K c.b (2*c.b*j)
   (fun u=>x (Bare.unpack c.block (fun _=>c.n) u)) (Bare.pack c.block (fun _=>c.n) t)
 rw [foldedK,foldedK]
 refine congrArg _ (S_congr fun v a=>?_)
 have L:=mul_le_mul_left (2*c.b) l
 rw [mul_succ] at L
 have e:=law.carry (mask_below a L) t
 rw [atP,Nat.add_comm c.n]
 simp only [update,Nat.pow_zero,Nat.mul_one,Nat.pow_add,Nat.mul_assoc] at e ⊢
 rw [e]
end Label.Rack
end Pro8
end
end
end
