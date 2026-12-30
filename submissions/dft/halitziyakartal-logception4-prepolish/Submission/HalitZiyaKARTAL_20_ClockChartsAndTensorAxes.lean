prelude
import Submission.HalitZiyaKARTAL_19_NativeMachineAndWordCosts




section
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
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty
open Pro8 JointSelector MixedLifts Venue SumRing

namespace Pro9.B10.Q64.FiniteRows
noncomputable section
variable [σ:Venue] {mode : Bool} {cl : Paint} {n L : Nat}
universe u



theorem choose {ι : Type u} {r : Port} {bank : Bank r ι} {k W Z : ι → Nat} {s t : Ty}
    {x : ι → s.Cell} {y : ι → t.Cell}
    (index : Can mode bank.B s w x k 0) (cap : ∀ i, k i ≤ L)
    (atValue : ∀ j, (∃ i, k i = j) →
      Able mode (bank.comap (Subtype.val : {a // k a = j} → ι)) s t
        (fun i => x i.val) (fun i => y i.val) (fun i => W i.val) (fun i => Z i.val)) :
    Able mode bank s t x y W Z := by
  have use (j : Nat) :
      Able mode (bank.comap (Subtype.val : {a // k a = j} → ι)) s t
        (fun i => x i.val) (fun i => y i.val) (fun i => W i.val) (fun i => Z i.val) := by
    by_cases h : ∃ i, k i = j
    · exact atValue j h
    exact ⟨Code.inert s t,0,0,fun i => (h ⟨i.val,i.property⟩).elim⟩
  clear atValue
  induction L generalizing ι with
  | zero => exact (use 0).reindex fun i => ⟨i,Nat.eq_zero_of_le_zero (cap i)⟩
  | succ L ih =>
    let flag (i : ι) := if k i < L+1 then 1 else 0
    refine Able.mono (Able.ifz (W:=W) (Z:=Z) (Able.of_can (index.wlt (Can.wc (L+1)))) ?_ ?_)
      (fun _ => Nat.le_of_eq (Nat.zero_add _)) (fun _ => Nat.le_of_eq (Nat.zero_add _))
    · exact (use (L+1)).reindex fun i : {i // flag i = 0} => ⟨i.val,by
        have a := i.property
        have := cap i.val
        unfold flag at a
        split at a <;> omega⟩
    refine ih (bank:=bank.comap Subtype.val) (index.reindex Subtype.val) (fun i => ?_) ?_
    · have a := i.property
      split at a <;> omega
    exact fun j => (use j).reindex fun i : {a : {b // flag b ≠ 0} // k a.val = j} => ⟨i.val.val,i.property⟩

def Entry (mode : Bool) (cl : Paint) (n : Nat) (v : Line → σ.K) :=
  Can mode (fun _ => 0) (ary cl) (c cl) (Tape.tab n) v 0

theorem read {j : Nat} (h : j < n) : Entry mode cl n (fun x => x j) :=
  Can.pick (t:=c cl) id Can.id (Can.wc j) (fun _ => h)

theorem sum {d : Nat} {v : Line → Nat → σ.K}
    (h : ∀ j < d, Entry mode cl n (fun x => v x j)) :
    Entry mode cl n (fun x => S (v x) d) := by
  induction d with
  | zero => exact Can.zero
  | succ d ih => exact Can.add (ih fun j p => h j (Nat.lt_succ_of_lt p)) (h _ (Nat.lt_succ_self _))

theorem sign {v : Line → σ.K} (a : Nat) (h : Entry mode cl n v) :
    Entry mode cl n (fun x => (-1)^a * v x) := by
  induction a with
  | zero => simpa only [pow_zero,one_mul] using h
  | succ a ih => simp only [pow_succ,mul_neg,mul_one,neg_mul]; exact Can.neg ih

theorem chi {v : Line → σ.K} (f i j : Nat) (h : Entry mode cl n v) :
    Entry mode cl n (fun x => Shear.chi f i j * v x) := by
  simp only [Pro9.B10.Sparse.chi_common]
  exact sign _ h

theorem run {ι : Type u} {r : Port} {bank : Bank r ι} {k W : ι → Nat}
    (op : Nat → Line → Line) (cap : ∀ i, k i ≤ L)
    (make : ∀ i, ∀ j < 2^k i, Entry mode cl (2^k i) (fun x => op (k i) x j)) :
    Carries mode cl bank (fun i => 2^k i) (hdr:=w) k (fun i => op (k i)) W 0 := by
  apply Able.of_can
  apply Can.anyCost
  refine choose Can.first (fun i => cap i.1) ?_
  rintro _ ⟨⟨i,_⟩,rfl⟩
  let N := 2^k i
  let b : Bench mode Line := ⟨0,ary cl,Tape.tab N⟩
  have program : b.Now (ary cl) (fun x => Tape.tab N (op (k i) x)) := by
    refine (arrayNow (b:=b) (t:=c cl) (WordIn.wc N) (op (k i)) ?_).weaken
      ⟨N+1,fun _ => by simp⟩
    refine choose Can.second (fun d => Nat.le_of_lt d.hj) ?_
    rintro _ ⟨d,rfl⟩
    let D := During (fun _ : Line => N)
    refine Can.first.then_do ((Can.reindex (make i _ d.hj) fun a : {a : D // a.j = d.j} => a.val.i).congr ?_)
    intro a
    rw [a.property]
  refine Can.second.then_do ?_
  refine Can.ambient (Can.cong (Can.reindex program fun a => a.val.2) ?_ ?_) (Small.const _ 0)
  · intro a; have h : k a.val.1 = k i := a.property; dsimp; rw [h]
  · intro a; have h : k a.val.1 = k i := a.property; dsimp; rw [h]

variable {ι : Type u} {r : Port} {bank : Bank r ι} {k W : ι → Nat}

theorem signed (cap : ∀ i, k i ≤ L) :
    Carries mode cl bank (fun i => 2^k i) (hdr:=w) k
      (fun i => WeightedAdjacency.adj (k i) WeightedAdjacency.signed) W 0 := by
  apply run (fun n => WeightedAdjacency.adj n WeightedAdjacency.signed) cap
  intro i j hj
  apply sum
  intro t ht
  exact sign _ (read (WeightedAdjacency.valid_flip hj ht))

theorem orbit (cap : ∀ i, k i ≤ L) :
    Executes mode cl bank (fun i => 2^k i) (hdr:=w) k (fun i => Orbit.standard (k i)) W 0 := by
  simp only [Orbit.standard,JordanWigner.sum_eq,Executes]
  exact signed cap

theorem walsh (cap : ∀ i, k i ≤ L) :
    Executes mode cl bank (fun i => 2^k i) (hdr:=w) k (fun i => Slab.H (k i) 0) W 0 := by
  apply run (fun n => Slab.H n 0) cap
  intro i j hj
  simp only [Slab.H_delta]
  apply sum
  intro t ht
  exact chi _ _ _ (read (Shear.change_lt hj ht (by omega)))

theorem pencil [Venue.Char0] (m f : Nat → Nat) (cap : ∀ i, k i ≤ L)
    (fits : ∀ i, 2*f (k i)*m (k i) ≤ k i) :
    Executes mode cl bank (fun i => 2^k i) (hdr:=w) k
      (fun i => Bare.T (m (k i)) (f (k i))) W 0 := by
  apply run (fun n => Bare.T (m n) (f n)) cap
  intro i j hj
  simp only [Bare.T,Op.sum_apply,Bare.K_apply]
  apply sum
  intro t ht
  have a := Nat.le_trans (Nat.mul_le_mul_left (2*f (k i)) ht) (fits i)
  rw [Nat.mul_succ] at a
  have z : Can mode (fun _ : Line => 0) (ary cl) sc (Tape.tab (2^k i))
      (fun _ => (2:σ.K)^f (k i)) 0 := by
    induction f (k i) with
    | zero => rw [pow_zero]; exact Can.one
    | succ n ih => simp only [pow_succ,mul_comm _ (2:σ.K),twomul]; exact Can.add ih ih
  apply Can.mul (z.inv fun _ => Pro9.B10.Sparse.square_nz _)
  apply sum
  intro d hd
  apply sum
  intro e he
  exact chi _ _ _ (read (Shear.change_lt (Shear.change_lt hj hd (by omega)) he (by omega)))

end
end Pro9.B10.Q64.FiniteRows
end


section
open Nat (add_le_add_right le_add_right le_max_left le_max_right le_mul_of_pos_right le_of_lt
  le_refl le_trans log2_self_le lt_log2_self lt_of_le_of_lt mul_le_mul_left mul_pos ne_of_gt
  pow_le_pow_left pow_le_pow_right two_pow_pos)

section
namespace Pro9.B10.Q64
open Nat Pro8.SpinBlock Pro8.ListCode64
open Pro8.Label (Panel foot)
noncomputable section
set_option maxHeartbeats 1450000

section
variable {k a b i:Nat}
theorem boundP {n:Nat} (p:0<n):n<2^Y n ∧ 2^Y n≤2*n:=by
 refine ⟨lt_log2_self,?_⟩
 rw [Y,Nat.pow_succ']
 exact mul_le_mul_left _ (log2_self_le (ne_of_gt p))
end

section
structure Fits (k a f:Nat):Prop where
 large:3≤a
 first:4≤f
 four:4∣f
 active:foot a f+a≤k
 space:256*foot a f+k≤256*k
namespace Fits
variable {k a f:Nat}(g:Fits k a f)
include g
theorem nonzero : 0<f := Nat.lt_of_lt_of_le (by decide:0<4) g.first
theorem two : 2≤queries a := by
  have := pow_le_pow_right (by decide : 0<2) g.large
  unfold queries
  omega
theorem count : 0<queries a := Nat.lt_of_lt_of_le (by decide) g.two
theorem fit : 4*f≤k := by
  rw [show 4=2*2 from rfl,Nat.mul_assoc,Nat.mul_comm 2 (2*f)]
  exact (mul_le_mul_left (2*f) g.two).via (Nat.le_of_add_right_le g.active)
theorem use : queries a*f≤k := by
  have := g.active
  rw [foot,Nat.mul_assoc,Nat.mul_comm f] at this
  omega
theorem taken : foot a f<k := by have := g.active; have := g.large; omega
theorem leftover : k-foot a f<k := by
  have : 0<foot a f := mul_pos (mul_pos (by decide) g.nonzero) g.count
  have := g.taken
  omega

end Fits
theorem Wing {a:Nat}(b:16≤a):
 let m:=queries a
 let h:=3*steps a/2
 2*h=3*steps a ∧ Pro8.Halo.Law m (Pro8.Halo.radius m h) h ∧
 Pro8.Halo.card m (Pro8.Halo.radius m h)*9≤2^m:=by
 have h₁:=pow_le_pow_right (by decide:0<2) (by omega:2+(a+1)/2≤a)
 rw [Nat.pow_add] at h₁
 have h₂:∀j:Nat,2≤j→∃v,2^j=4*v:=by
    intro j e;exact ⟨2^(j-2),by rw [show 4=2^2 by rfl,←Nat.pow_add,Nat.add_sub_of_le e]⟩
 obtain ⟨v,hv⟩:=h₂ a (by omega)
 obtain ⟨u,hu⟩:=h₂ ((a+1)/2) (by omega)
 have hv':0<2^a:=two_pow_pos _
 dsimp only [steps,queries,Pro8.Halo.radius]
 refine ⟨by omega,⟨by omega,by omega⟩,Pro8.Halo.countRare (h:=2^((a+1)/2)) (l:=3*2^((a+1)/2)) (by omega) ?_ (by omega)⟩
 rw [←Nat.pow_add]
 exact (Nat.sub_le ..).via (pow_le_pow_right (by decide) (by omega))
end

section
theorem belowSqrt {j t:Nat} (h:j^2≤t):j≤t.sqrt:=Nat.le_of_lt_succ
 ((Nat.pow_lt_pow_iff_left (by decide:(2:Nat)≠0)).mp (lt_of_le_of_lt h (sq_h _)))
end
end
end Pro9.B10.Q64
end

open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Bench Ty

section

section
namespace Pro9.B10.Q64
open Pro8.SpinBlock Pro8.ListCode64 Pro8.JointSelector Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 1300000
universe u
variable [σ:Venue] {mode : Bool} {ι : Type u} {b : Bench mode ι} {k : ι → Nat}
  {cl : Paint} {r : Port} {bank : Bank r ι}

open Pro8.Label (Panel)

theorem yWord {a:ι→Nat} (x:b.PolyWord a):b.PolyWord (fun i=>Y (a i)):=
 (x.logarithm x.small).add (.wc 1)
theorem yPower {a:ι→Nat} (x:b.PolyWord a):b.PolyWord (fun i=>2^Y (a i)):=
 (yWord x).pow2 (((Small.const _ 2).mul (x.small.add (Small.const _ 1))).mono fun i=>
    (pow_le_pow_right (by decide) (ymono (Nat.le_succ _))).via (boundP (Nat.succ_pos _)).2)

abbrev tupleTy:=p (p w w) (p w w)
def tuple (c:Panel):tupleTy.Cell:=((c.a,c.H),(c.L,c.b))

end
end Pro9.B10.Q64
end
end

section
namespace Pro9.B10.Q64
open Nat Pro8.SpinBlock Pro8.ListCode64
section
open Pro8.JordanTape Pro8.WeightedAdjacency Pro8.JordanWigner Pro8.Slab
open Pro8.CliffordCNOT (Row)
noncomputable section
set_option maxHeartbeats 1200000

variable [σ:Venue]
abbrev tagTy := p w w

theorem walsh_image (k : Nat) (x : Row) :
    Tape.tab (2^k) (H k 0 x) = Tape.tab (2^k) (WHT.walshLine k x) := by
  refine Tape.ext_look rfl 0 fun j hj => ?_
  change j<2^k at hj
  rw [Tape.look_tab,Tape.look_tab,ite_eq_left hj,ite_eq_left hj,H_apply,WHT.walshLine]
  simp [Pro8.Shear.field,Pro8.Shear.chi,Pro8.Shear.update,Nat.mod_eq_of_lt hj,←Nat.xor_assoc]

abbrev socket (cl : Paint) := some (p tagTy (TapeTy cl),TapeTy cl)

end
end
end Pro9.B10.Q64
section ScaledStem
namespace Dot.Weave.Stem
open Pro8.JointSelector (Line)
variable [σ:Venue]
open Pro8.JordanTape Pro9.B10 Pro9.B10.Q64 Pro8.MixedLifts
noncomputable section


omit σ in
theorem reserve {p : Nat} (hp : 0<p) (C : Nat) :
    C*(p+1)+(8*(C+1))*(3*p/4)+1 ≤ 8*(C+1)*p := by
  have h := mul_le_mul_left (8*(C+1)) (Nat.div_mul_le_self (3*p) 4)
  have g := le_mul_of_pos_right C hp
  rw [Nat.mul_comm _ 4] at h
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm C 4,Nat.mul_left_comm C 3,Nat.mul_one] at h ⊢
  omega

end
end Dot.Weave.Stem
namespace Dot.Weave.Call
open Pro8.JointSelector (Line Op)
open Pro8.JordanTape Pro9.B10 Pro9.B10.Q64 Pro8.MixedLifts
noncomputable section
set_option maxHeartbeats 2000000
variable [σ : Venue] {κ : Type}


structure Plan (κ : Type) where
  label : κ → Nat
  read : Nat → κ
  bounded : ∀ j, label j ≤ 2
  recover : ∀ j, read (label j) = j
  act : κ × Nat → Op

variable {plan : Plan κ} {P : κ × Nat → Nat} {valid : Nat → Prop}
def Plan.key (plan : Plan κ) (u : κ × Nat) : Nat × Nat := (plan.label u.1,u.2)

structure Frame (plan : Plan κ) (cl : Paint) (P : κ × Nat → Nat) where
  job : κ × Nat
  handle : HandlerV (socket cl)
  scalar : Nat
  room : Nat
  ok : ∀ u : κ × Nat, u.2 < job.2 → ∀ x : Line,
    (handle (plan.key u,Tape.tab (2^u.2) x)).OK
      (Tape.tab (2^u.2) (plan.act u x)) (scalar * P u) room

variable {mode : Bool} {cl : Paint} {ι : Type}
def branch (plan : Plan κ) (cl : Paint) (P : κ × Nat → Nat) : Bank (socket cl) (Frame plan cl P) :=
  ⟨fun t => 2^t.job.2, Frame.room, Frame.handle⟩

theorem use (on : κ) (f : ι → Frame plan cl P) (k : ι → Nat)
    (down : ∀ i, k i < (f i).job.2) :
    Executes mode cl ((branch plan cl P).comap f) (fun i=>2^k i) (hdr:=w) k
      (fun i=>plan.act (on,k i)) 0 (fun i=>(f i).scalar * P (on,k i)) := by
  refine ⟨.comp (.fork (.fork (.atom (.lit (plan.label on))) (.atom .fst)) (.atom .snd)) .call,7,1,?_⟩
  rintro ⟨i,x⟩
  let q:=(f i).handle
  let a:=(plan.key (on,k i),Tape.tab (2^k i) x)
  let F:=(f i).scalar*P (on,k i)
  obtain ⟨e,t,b,v⟩ := (f i).ok (on,k i) (down i) x
  constructor
  · exact e
  · change (q a).work ≤ F at t
    change 5+((q a).work+1)+1 ≤ 7+F;omega
  · change (q a).peak ≤ (f i).room at b
    change max (max (max (max (plan.label on) 0) 0) (max (q a).peak 0)) 0 ≤
      max ((2^(f i).job.2+2)^1) (f i).room
    simp only [Nat.max_zero,Nat.pow_one]
    exact Nat.max_le.mpr ⟨le_trans ((plan.bounded on).via (Nat.le_add_left ..)) (le_max_left ..),
      le_trans b (le_max_right ..)⟩
  · exact ⟨⟨⟨trivial,trivial,trivial⟩,trivial,trivial⟩,v⟩

def Finite (plan : Plan κ) (mode : Bool) (cl : Paint) : Prop :=
  ∀ {ι : Type} {r : Port} {bank : Bank r ι} {k : ι → Nat} {L : Nat} (on : κ),
    (∀ i, k i ≤ L) →
    Executes mode cl bank (fun i=>2^k i) (hdr:=w) k
      (fun i=>plan.act (on,k i)) (fun i=>2^k i) 0

def Body (plan : Plan κ) (mode : Bool) (cl : Paint) (P : κ × Nat → Nat) (valid : Nat → Prop) : Prop :=
  ∀ {ι : Type} {on : κ} (f : ι → Frame plan cl P),
    let k i := (f i).job.2
    (∀ i, valid (k i)) →
    Executes mode cl ((branch plan cl P).comap f) (fun i => 2^k i) (hdr:=w) k
      (fun i => plan.act (on,k i)) (fun i => P (on,k i))
      (fun i => (f i).scalar * (3*P (on,k i)/4))

theorem byKind (base : Finite plan mode cl) (wide:∀u,2^u.2≤P u) (run : Body plan mode cl P valid)
    (on : κ) (good:Tail valid) (f : ι → Frame plan cl P) (e : ∀ i, (f i).job.1=on) :
    Executes mode cl ((branch plan cl P).comap f) (fun i => 2^(f i).job.2) (hdr:=tagTy)
      (fun i => plan.key (f i).job)
      (fun i => plan.act (f i).job) (fun i => P (f i).job)
      (fun i => (f i).scalar*(3*P (f i).job/4)) := by
  obtain ⟨L,ok⟩ := good
  let B := (branch plan cl P).comap f
  let k i := (f i).job.2
  have get : Can mode B.B tagTy w (fun i => plan.key (f i).job) k (fun _ => 0) := Can.second
  have eq (i : ι) : (f i).job = (on,k i) := Prod.rEq (e i) rfl
  have test : Can mode B.B w w k (fun i => L-k i) (fun _ => 0) :=
    (Can.wc L).wsub Can.id ((Small.const _ L).mono fun _ => Nat.sub_le _ _)
  have action : Executes mode cl B (fun i => 2^k i) (hdr:=w) k (fun i => plan.act (on,k i))
      (fun i => P (on,k i)) (fun i => (f i).scalar*(3*P (on,k i)/4)) := by
    refine Carries.test test.anyCost ?_ ?_
    · exact run (on:=on) (fun j : {i // L-k i=0} => f j.val)
        (fun j => ok (Nat.sub_eq_zero_iff_le.mp j.property))
    · let J := {i // L-k i≠0}
      have below (j : J) : k j.val ≤ L := by have := j.property; omega
      exact Able.mono (base (bank:=B.comap (Subtype.val : J → ι)) on below)
        (fun j=>wide (on,k j.1.val)) (fun _ => Nat.zero_le _)
  simp only [eq] at get ⊢
  exact Able.mono (Executes.header (hdr:=tagTy) (head:=fun i=>plan.key (on,k i)) action get)
    (fun _=>by simp) (fun _=>(le_refl _))

theorem solve (base : Finite plan mode cl) (P : κ × Nat → Nat) (wide:∀u,2^u.2≤P u)
    (good : Tail valid) (pay : Body plan mode cl P valid) (on : κ)
    (k : ι → Nat) :
    Can mode (fun i : ι × Line => 2^k i.1) (p w (TapeTy cl)) (TapeTy cl)
      (fun i => (k i.1,Tape.tab (2^k i.1) i.2))
      (fun i => Tape.tab (2^k i.1) (plan.act (on,k i.1) i.2)) (fun i => P (on,k i.1)) := by
  let F := Frame plan cl P
  let key (f : F) := plan.label f.job.1
  have dispatch : Executes mode cl (branch plan cl P) (fun f=>2^f.job.2) (hdr:=tagTy)
      (fun f=>plan.key f.job) (fun f=>plan.act f.job) (fun f=>P f.job)
      (fun f=>f.scalar*(3*P f.job/4)) := by
    refine FiniteRows.choose (k:=fun i : F × Line=>key i.1) Can.first.fst
      (fun i=>plan.bounded i.1.job.1) ?_
    intro j _
    have pick := byKind base wide pay (plan.read j) good
      (fun i : {f : F // key f=j} => i.val)
      (fun i => (plan.recover _).symm.trans (congrArg _ i.property))
    exact Able.reindex pick (fun i : {a : F × Line // key a.1=j} => (⟨i.val.1,i.property⟩,i.val.2))
  obtain ⟨code,C,d,ok⟩ := dispatch
  let S := p tagTy (TapeTy cl)
  let idle := Code.inert (r:=none) (m:=mode) S (TapeTy cl)
  let tree := depthRun (idle.eval ()) code.eval
  let a := 8*(C+1)
  have deep : ∀ N (u : κ × Nat), u.2<N → ∀ x : Line,
      (tree N (plan.key u,Tape.tab (2^u.2) x)).OK (Tape.tab (2^u.2) (plan.act u x))
        (a*P u) (max ((2^u.2+2)^d) N) := by
    intro N
    induction N with
    | zero => intro u h;exact absurd h (Nat.not_lt_zero _)
    | succ N ih =>
      intro u h x
      let t : Frame plan cl P := ⟨u,tree N,a,max ((2^u.2+2)^d) N,fun v hv y =>
        (ih v (by omega) y).mono (le_refl _) (Nat.max_le_of_le_of_le (le_trans (pow_le_pow_left (add_le_add_right
            (pow_le_pow_right (by decide) (le_of_lt hv)) _) _) (le_max_left ..)) (le_max_right ..))⟩
      refine (((ok (t,x)).mono (le_refl _) ?_).pay (t:=1) (le_max_right _ _)).mono
        (Stem.reserve (Nat.lt_of_lt_of_le (two_pow_pos _) (wide u)) C) (le_refl _)
      show max ((2^u.2+2)^d) (max ((2^u.2+2)^d) N) ≤ max ((2^u.2+2)^d) (N+1)
      omega
  let I := ι × Line
  let B (i:I) := 2^k i.1
  let input (i:I) := (k i.1,Tape.tab (2^k i.1) i.2)
  have fuel : Small B (fun i => k i.1+1) := (Small.self B).mono fun _ => Nat.lt_two_pow_self
  have get : Can mode B (p w (TapeTy cl)) (p w S) input
      (fun i => (k i.1+1,plan.key (on,k i.1),Tape.tab (2^k i.1) i.2)) (fun i => P (on,k i.1)) :=
    (Can.first.wadd (Can.wc 1) fuel).pair (((Can.wc (plan.label on)).pair Can.first).pair Can.second)
  obtain ⟨e,he⟩ := fuel
  refine get.then_do ⟨Code.descend idle code,a+1,d+e,fun i => ?_⟩
  have h := deep (k i.1+1) (on,k i.1) (Nat.lt_succ_self _) i.2
  refine ((h.mono (le_refl _) (le_refl _)).pay
    (t:=1) (le_max_right _ _)).mono ?_ ?_
  · show a*P (on,k i.1)+1 ≤ (a+1)*(P (on,k i.1)+1)+0
    rw [Nat.succ_mul,Nat.mul_succ];omega
  · show max ((B i+2)^d) (k i.1+1)≤max ((B i+2)^(d+e)) 0
    exact le_trans (Nat.max_le_of_le_of_le
      (pow_le_pow_right (by omega) (le_add_right _ _))
      (le_trans (he i) (pow_le_pow_right (by omega) (Nat.le_add_left _ _)))) (le_max_left ..)

end
end Dot.Weave.Call
end ScaledStem
end
end


section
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



open Pro8.JordanWigner (generator)
def oddSum (a m:Nat) (u:Nat→Op) := S (fun i=>generator a i*u i) m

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
open Pro8 Pro8.JointSelector Pro8.Bare Pro8.Shear
namespace Pro8.Mark204
variable [σ:Venue]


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
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts
universe u
open Nat (two_pow_pos)

set_option maxHeartbeats 3200000

section
open Nat (le_of_lt le_refl le_trans mod_lt two_pow_pos)


section
open Ty
open Venue hiding cat
namespace Pro8.Match.Arc
abbrev tabType:=Ty.p (Ty.p w w) sc
variable [σ:Venue] (q:Arc)
def row (x:Nat):tabType.Cell:=((q.veil x,q.mark x q.R),q.sourceCount x)

theorem restrict (x:Nat):q.row (x%2^q.R)=q.row x:=by
  have bits (i:Nat) (hi:i<q.R):(x%2^q.R).testBit i=x.testBit i:=by
    simp [Nat.testBit_mod_two_pow,hi]
  have z:q.sourceCount (x%2^q.R)=q.sourceCount x:=
    S_congr fun i hi=>by rw [bits i hi]
  unfold row veil mark
  rw [z,q.agree q.interval (fun i h _=>bits i h),q.agree (fun i=>2^q.p i) (fun i h _=>bits i h)]
end Pro8.Match.Arc
namespace Pro8.Tree
open OAI.PowerSaving.RAM.Bench Pro8.Bare Pro8.Match
noncomputable section
variable [σ:Venue]
theorem countSamples {mode:Bool}{ι:Type u}{b:Bench mode ι}{k x:ι→Nat}
    (g:ι→Arc) (q:SpinBlock.Ready b k)
    (hk:b.FreeWord k)
    (hs:b.FreeWord fun i=>(g i).side) (hz:b.FreeWord fun i=>(g i).z)
    (fit:∀i,(g i).k=k i)
    (hx:b.FreeWord x):
    b.PolyMoves k Arc.tabType (fun i=>(g i).row (x i)):=by
  let n i:=(g i).R
  have calls i:n i≤k i:=by unfold n Arc.R;rw [fit];omega
  have K:b.FreeWord (fun i=>(g i).k):=hk.congr (fun i=>(fit i).symm)
  have R:b.FreeWord n:=(K.add (.wc 3)).div (.wc 4)
  have H:Small k n:=(Small.self _).mono calls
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
  have r:Shear.Ready b k (fun _=>0):=⟨q,fun _=>Nat.zero_le _,.wc 0⟩
  have ask {v:ι→Nat→Nat}(a:(b.scan n).FreeWord fun t=>v t.i t.j)
      (l:∀t:During n,v t.i t.j<2^k t.i):b.PolyMoves k w
       (fun i=>Hinge.comb (x i) ((g i).cut (v i)) (n i)):=by
    refine r.comb R hx calls ?_ (A.branch (a.grain k').dry (Can.wc 0))
    intro i j h;unfold Arc.cut;split;exact l ⟨_,_,h⟩;exact two_pow_pos _
  have base:=Q.power p top
  have M:=ask (v:=fun i j=>2^(g i).p j) base (fun t=>Nat.pow_lt_pow_right (by decide)
    (by rw [←fit];exact (B t).2.1))
  have I:=Q.power (i.add (.wc 1)) (fun d=>(B d).1.via (top d))
  have Wd:=ask (v:=fun i=>(g i).interval)
    ((r.link E).xor (I.sub (.wc 1)) (base.sub (.wc 1)) (fun t=>Arc.fill ((B t).1.via (top _))) (fun t=>Arc.fill (top _)))
    (fun t=>by rw [←fit];exact (g t.i).cap t.hj)
  have P:=Q.power i (fun d=>le_trans (le_of_lt (B d).1) (top d))
  have count:b.PolyMoves k sc (fun i=>(g i).sourceCount (x i)):=by
    have l:=(bitValue ((hx.transfer E).div P)).grain k'
    have one:(b.scan n).PolyMoves k' sc (fun _=>1):=Can.one
    have zero:(b.scan n).PolyMoves k' sc (fun _=>0):=Can.zero
    refine sumScalar (cl:=.scalar) (R.grain k) H _
        ((A.branch (l.dry.branch zero one) zero).congr fun d=>?_)
    by_cases h:(g d.i).A d.j=0 <;>cases b:(x d.i).testBit d.j <;>simp [h]
  exact (Wd.pair M).pair count

section
open Pro8.JointSelector Pro8.MixedLifts Pro8.ChargedChart
variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {N U F : ι → Nat}
variable {k : ι → Nat}
theorem matching_paid (g:ι→Arc)
    (hk:(antimix mode bank head).FreeWord k)
    (hs:(antimix mode bank head).FreeWord fun i=>(g i).side)
    (hz:(antimix mode bank head).FreeWord fun i=>(g i).z)
    (fit:∀i,(g i).k=k i)
    (ready:SpinBlock.Ready (antimix mode bank head) k)

    (adj:Executes mode cl bank (fun i=>2^k i) head (fun i=>Arc.cube (k i)) U F):
    Executes mode cl bank (fun i=>2^k i) head (fun i=>(g i).run)
      (fun i=>2*U i+5*2^k i) (fun i=>2*F i):=by
  have hw:=ready.hw
  let D i:=2^(g i).R
  have K:(antimix mode bank head).FreeWord (fun i=>(g i).k):=hk.congr (fun i=>(fit i).symm)
  have size:(antimix mode bank head).FreeWord D:=
    ready.power ((K.add (.wc 3)).div (.wc 4)) fun i=>by rw [←fit,Arc.R];omega
  let Y:=FreeReads.scan (antimix mode bank head) D
  have prep:=Bare.table (t:=Arc.tabType) (size.grain k)
    (fun i=>by
      unfold D Arc.R
      rw [fit]
      exact Nat.pow_le_pow_right (by decide) (by omega)) (fun i=>(g i).row)
    (countSamples (fun t:During D=>g t.i) (ready.transfer Y) (hk.transfer Y)
      (hs.transfer Y) (hz.transfer Y) (fun t=>fit t.i) (scanIndex size))
  let H:=p hdr (a Arc.tabType)
  let w (i:ι):H.Cell:=(head i,Tape.tab (D i) (g i).row)
  let c:=antimix mode bank w
  let A:=During (fun i=>2^k i)
  let E:=FreeReads.scan c (fun i=>2^k i)
  let G:=E.next (FreeReads.extend (t:=a Arc.tabType) (antimix mode bank head) (fun i=>(w i).2))
  let R:=c.scan (fun i=>2^k i)
  have j:R.FreeWord During.j:=⟨Can.second,hw.during⟩
  have h:Shear.Ready R (fun t=>k t.i) (fun _=>0):=⟨ready.transfer G,fun _=>Nat.zero_le _,.wc 0⟩
  have tab:R.Now Arc.tabType (fun t=>(g t.i).row t.j):=
    (Can.pick (t:=Arc.tabType) (n:=fun t:A=>D t.i) (fun t=>(g t.i).row) Can.first.snd
      (j.residue (size.transfer G)).toMoves (fun _=>mod_lt _ (two_pow_pos _))).congr
      (fun t=>(g t.i).restrict t.j)
  have chip (t:A):(g t.i).veil t.j<2^k t.i:=by rw [←fit];exact (g t.i).veilL _
  have cap (t:A):(g t.i).mark t.j (g t.i).R<2^k t.i:=by rw [←fit];exact (g t.i).secure _
  have ix:R.FreeWord (fun t=>(g t.i).C t.j):=h.xor j
    ⟨tab.fst.snd.toPoly _,(hw.reindex During.i).mono fun t=>le_of_lt (cap t)⟩
    (fun t=>t.hj) cap
  have valid (i:ι) (x:Nat) (hx:x<2^k i):(g i).C x<2^k i:=
    Nat.xor_lt_two_pow hx (cap ⟨i,x,hx⟩)
  have phase {x:A→Nat}(a:R.FreeWord x)(hx:∀ t,x t<2^k t.i)
      (v:∀t,(g t.i).veil t.j=(g t.i).veil (x t)):
      R.Now sc (fun t=>(g t.i).J (x t) (g t.i).R):=by
    have u:=h.chiNow a ⟨tab.fst.fst.toPoly _,(hw.reindex During.i).mono fun t=>le_of_lt (chip t)⟩
      (hk.transfer G) hx chip (fun _=>le_refl _)
    exact u.congr (fun t=>by dsimp only [Arc.row,id_eq];rw [v t,←fit,(g t.i).lit])
  have d (f:ι→JointSelector.Line) (p:ι→Nat→Nat) (op:ι→Op)
      (e:R.Now (Ty.p Ty.w sc) (fun t=>(p t.i t.j,f t.i t.j)))
      (inside:∀i x,x<2^k i→p i x<2^k i)
      (act:∀i x t,op i x t=f i t*x (p i t)):
      Executes mode cl bank (fun i=>2^k i) head op (fun i=>2^k i) 0:=by
    have a:PathPaid.Turn c (fun i=>2^k i) cl (fun i x t=>op i x t):=by
      simp only [act]
      exact PathPaid.Turn.route e inside
    exact ((PathPaid.Turn.toE (A:=op) (head:=w) hw a).header (head:=head)
      (Can.id.pair prep)).weaken (Dom.two _) (fun _=>le_refl _)
  have count:=d (fun i=>(g i).sourceCount) (fun _=>id) (fun i=>diag (g i).sourceCount)
    (Can.second.pair tab.snd) (fun _ _ h=>h) (fun _ _ _=>rfl)
  have enter63:=d (fun i x=>(g i).J ((g i).C x) (g i).R) (fun i=>(g i).C) (fun i=>(g i).enter63)
    (ix.toMoves.pair (phase ix (fun t=>valid _ _ t.hj)
      (fun t=>(g t.i).agree _ (fun i h e=>((g t.i).stable _ h e).symm)))) valid (fun _ _ _=>rfl)
  have leave:=d (fun i x=>(g i).J x (g i).R) (fun i=>(g i).C) (fun i=>(g i).leave)
    (ix.toMoves.pair (phase j (fun t=>t.hj) (fun _=>rfl))) valid (fun _ _ _=>rfl)
  have diff:=PathPaid.diff ready.hw (Bare.chain count adj) (Bare.chain adj count)
  have complete:=Bare.chain (Bare.chain enter63 diff) leave
  simp only [Arc.ordinary_match,fit,Path.ad]
  exact complete.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)
end

section
open Orbit WeightedAdjacency Pro8.JointSelector Pro8.MixedLifts Pro8.ChargedChart
variable {mode : Bool} {cl : Paint} {ι : Type u} {r : Port} {bank : Bank r ι}
  {hdr : Ty} {head : ι → hdr.Cell} {N U F : ι → Nat}
variable {k : ι → Nat}


theorem rootTwo:CliffordCNOT.Signed mode cl bank (fun _=>2) (fun _ _=>0):=
  Pro9.B10.Q64.FiniteRows.signed (bank:=bank) (k:=fun _=>2) (W:=0) (L:=2) (fun _=>Nat.le_refl _)

def depth (k:Nat):=(k.log2+1)/2
omit σ in
theorem depth_bound {k:Nat} (hk:2≤k):4^(depth k-1)*2≤k ∧ k≤4^depth k*2:=by
  have h:1≤k.log2:=by
    apply Nat.le_of_not_lt; intro e
    have w:k.log2<1:=by omega
    have d:=(Nat.log2_lt (by omega:k≠0)).mp w
    omega
  have a:=Nat.log2_self_le (by omega:k≠0)
  have b: k < 2^(k.log2+1):=Nat.lt_log2_self
  rw [show 4=2^2 by rfl,←Nat.pow_mul,←Nat.pow_mul,←Nat.pow_succ,←Nat.pow_succ]
  exact ⟨Nat.le_trans (Nat.pow_le_pow_right (by decide) (by unfold depth;omega)) a,
    Nat.le_trans (Nat.le_of_lt b) (Nat.pow_le_pow_right (by decide) (by unfold depth;omega))⟩

theorem ordinary_to_signed [Venue.Char0] (wide:∀i,8≤k i)
    (hk:(antimix mode bank head).FreeWord k)
    (hw:Small bank.B fun i=>2^k i)
    (adj:Executes mode cl bank (fun i=>2^k i) head (fun i=>Arc.cube (k i)) U F):
    Executes mode cl bank (fun i=>2^k i) head (fun i=>Orbit.standard (k i))
      (fun i=>64*depth (k i)*U i+(220*depth (k i)+30)*2^k i+6*depth (k i))
      (fun i=>64*depth (k i)*F i):=by
  let b:=antimix mode bank head
  let aux:=p w SpinBlock.toolsTy
  let data (i:ι):aux.Cell:=((k i).log2,SpinBlock.tools (k i))
  let H (i:ι):(p hdr aux).Cell:=(head i,data i)
  let c:=antimix mode bank H
  let r:=FreeReads.extend (t:=aux) b data
  have K:c.FreeWord k:=hk.transfer r
  have L:c.FreeWord (fun i=>(k i).log2):=
    ⟨Can.second.fst,((hk.grain k).logarithm (.self _)).small⟩
  have q:SpinBlock.Ready c k:=⟨hw,Can.second.snd⟩
  have a:=adj.header (head:=H) (U:=fun _=>0) Can.first
  simp only [Nat.zero_add] at a
  let n i:=depth (k i)
  have hn:c.FreeWord n:=(L.add (.wc 1)).div (.wc 2)
  have fit (i:ι):2≤k i:=by have:=wide i;omega
  have h (i:ι):=depth_bound (fit i)
  have start:=Slab.signed (head:=H) (a:=fun _=>0) (n:=fun _=>2) (fun i=>fit i)
    hw q.power (.wc 0) (.wc 2) (rootTwo (cl:=cl) (mode:=mode))
  simp only [one_mul] at start
  have mir:=mirrored (head:=H) (cl:=cl) q K
  let g (i:ι):Arc:=⟨k i,0,0,by have:=wide i;omega⟩
  have spokeP (s:Nat):Executes mode cl bank (fun i=>2^k i) H
      (fun i=>spoke {g i with side:=s}) (fun i=>8*U i+24*2^k i) (fun i=>8*F i):=by
    have load (z:Nat):=matching_paid (fun i=>{g i with side:=s,z:=z}) K
      (.wc s) (.wc z) (fun _=>rfl) q a
    have act:=PathPaid.diff hw (Bare.chain mir.1 (PathPaid.diff hw (load 0) (load 1)))
      (PathPaid.plus hw (load 2) (load 3))
    refine act.mono ?_ ?_ <;> intro i <;> dsimp <;> omega
  have act:=PathPaid.plus hw (spokeP 0) (spokeP 1)
  have root':=mir.2 (A:=fun _=>standard 2) start
  have result:=PathPaid.execute (A:=fun i=>aggregate (g i)) hw hn act root'
  have out:=mir.2 (PathPaid.scale hw result (Bare.ratio hn))
  have e:(fun i=>reflect (k i) (((2:σ.K)^n i)⁻¹ • Path.iter (aggregate (g i)) (n i)
        (reflect (k i) (standard 2))))=fun i=>standard (k i):=by
    funext i
    rw [aggregate_eq,(exchange (fit i)).1]
    change reflect (k i) (_ • Path.iter (Tree.bank (k i) (bar (k i))) (n i) _) = _
    rw [tree (legal (k i)) (by decide : 2%2=0) (h i).1 (h i).2,
      ←Op.smul_mul_smul,inv_mul_cancel (Pro9.B10.Sparse.square_nz _),Op.smul_one,(exchange (le_refl _)).2]
  rw [e] at out
  have prep:b.Moves (fun i=>2^k i) (p hdr aux) H:=
    Can.id.pair ((hk.logarithmM.mono (fun _=>le_of_lt Nat.lt_two_pow_self)).pair (SpinBlock.prepare hk hw))
  refine (out.header (head:=head) prep).mono ?_ ?_
  all_goals
    intro i
    simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_zero,n,
      Nat.mul_left_comm (depth (k i.1)) 2,Nat.mul_left_comm (depth (k i.1)) 5,
      Nat.mul_left_comm (depth (k i.1)) 3,Nat.mul_left_comm (depth (k i.1)) 8,
      Nat.mul_left_comm (depth (k i.1)) 24]
    omega
end

end
end Pro8.Tree
end
end

section
open Venue hiding cat
namespace Pro8.CubeReturn
section
open JointSelector ChargedChart Bare
open WeightedAdjacency (flip)
noncomputable section
variable [σ:Venue] {q n i j k:Nat}
def Z (j:Nat):Op:=diag (fun x=>if x.testBit j then -1 else 1)
end
end

section
open JointSelector
open Path (ad)
noncomputable section
variable [σ:Venue] {q n i j k L p:Nat}


theorem adL (M:Nat→Op) (n:Nat) (A:Op):ad (S M n) A=S (fun i=>ad (M i) A) n:=by
  rw [ad,S_mul,S_lmul,←S_sub];rfl

theorem adR (A:Op) (M:Nat→Op) (n:Nat):ad A (S M n)=S (fun i=>ad A (M i)) n:=
  Path.jaw_sum A A M n

theorem scaleL (r:σ.K) (A B:Op):ad (r • A) B=r • ad A B:=by
  rw [ad,Op.smul_mul,Op.mul_smul]
  exact Op.point fun f x=>(mminus _ _ _).symm

theorem scaleR (A:Op) (r:σ.K) (B:Op):ad A (r • B)=r • ad A B:=
  Path.jaw_smul A A r B

theorem scaleSum (c:Nat→σ.K) (n:Nat) (A:Op):S (fun a=>c a • A) n=(S c n) • A:=by
  exact (Ranges.push (fun z:σ.K=>z • A) (Op.zero_smul _) (fun _ _=>Op.add_smul ..) c n).symm

def marker (q:Nat) (b:Nat→Nat→σ.K) (R:Nat→Op) (a:Nat):Op:=
 S (fun i=>b i a • R i) q
def g (L:Nat) (b:Nat→Nat→σ.K) (w:Nat→Nat→σ.K) (h i:Nat):σ.K:=
 S (fun a=>w h a*b i a) L
def middle (n:Nat) (w:Nat→Nat→σ.K) (h:Nat→Nat) (T:Nat→Op) (a b:Nat):Op:=
 S (fun j=>(w (h j) a*w (h j) b) • T j) n
def raw (L:Nat) (M:Nat→Op) (T:Nat→Nat→Op):Op:=
 S (fun a=>S (fun b=>ad (M a) (ad (M b) (T a b))) L) L

theorem regroup (q L:Nat) (b:Nat→Nat→σ.K) (w:Nat→Nat→σ.K) (h:Nat) (R:Nat→Op):
    S (fun a=>w h a • marker q b R a) L=S (fun i=>g L b w h i • R i) q:=by
  simp only [marker,←Op.sum_smul,←Op.smul_mul_smul]
  rw [S_comm]
  simp only [scaleSum,g]

theorem bilinear (L:Nat) (c:Nat→σ.K) (M:Nat→Op) (T:Op):
    S (fun a=>S (fun b=>ad (M a) (ad (M b) ((c a*c b) • T))) L) L=
    ad (S (fun a=>c a • M a) L) (ad (S (fun b=>c b • M b) L) T):=by
  rw [adL,adL]
  refine S_congr fun a _=>?_
  rw [adR]
  exact S_congr fun b _=>by rw [scaleL,scaleL,scaleR,scaleR,scaleR,←Op.smul_mul_smul]

theorem separate (q L n:Nat) (b:Nat→Nat→σ.K) (w:Nat→Nat→σ.K) (h:Nat→Nat)
    (R:Nat→Op) (T:Nat→Op):
    raw L (marker q b R) (middle n w h T)=
    S (fun j=>
       let G:=S (fun i=>g L b w (h j) i • R i) q
       ad G (ad G (T j))) n:=by
  rw [raw]
  dsimp only
  simp only [middle,adR]
  have swap (f:Nat→Nat→Nat→Op):
      S (fun a=>S (fun u=>S (f a u) n) L) L=
        S (fun j=>S (fun a=>S (fun u=>f a u j) L) L) n:=by
    rw [S_comm (fun j a=>S (fun u=>f a u j) L) n L]
    exact S_congr fun a _=>S_comm (f a) L n
  rw [swap]
  exact S_congr fun j _=>by rw [bilinear,regroup]

theorem isolate {G:Nat→σ.K} {R:Nat→Op} {h:Nat} {T:Op}
    (hi:h<q) (comm:∀i<q,Commute (R i) (R h))
    (away:∀i<q,i≠h→G i=0 ∨ Commute (R i) T):
    let M:=S (fun i=>G i • R i) q
    ad M (ad M T)=(G h*G h) • ad (R h) (ad (R h) T):=by
  dsimp only
  have cut (B:Op) (e:∀i<q,i≠h→G i=0 ∨ Commute (R i) B):
      ad (S (fun i=>G i • R i) q) B=G h • ad (R h) B:=by
    rw [adL,S_pick hi,scaleL]
    intro i hx ne
    rcases e i hx ne with z|c
    · rw [z,Op.zero_smul,ad,zero_mul,mul_zero,diagonal]
    rw [scaleL,ad,c.eq,diagonal]
    exact Op.point fun _ _=>mul_zero _
  rw [cut _ away,scaleR,cut (ad (R h) T) (fun i hx ne=>(away i hx ne).imp_right fun e=>
    ((comm i hx).mul_right e).sub_right (e.mul_right (comm i hx))),Op.smul_mul_smul]

theorem twice {R:Op} (h:R*R=1) (T:Op):ad R (ad R T)=(2:σ.K) • (T - R*T*R):=by
  rw [ad,ad,Op.mul_sub,Op.sub_mul,←mul_assoc,h,one_mul,mul_assoc T,h,mul_one,←mul_assoc,
      Op.dbl,sub_eq_add_neg _ (_-_),oppminus]

section


def gain (p:Nat):σ.K:=2*Nat.cast p
def mass (p:Nat):σ.K:=(gain p*gain p)*2
theorem constant (a:σ.K) (n:Nat):S (fun _=>a) n=Nat.cast n*a:=by
  induction n with
  | zero=>rw [start,natCast_zero,zero_mul]
  | succ n ih=>rw [next,ih,natCast_succ,right_distrib,one_mul]

structure Selection (p q L n:Nat) (b:Nat→Nat→σ.K) (w:Nat→Nat→σ.K) (h:Nat→Nat)
    (R:Nat→Op) (T P:Nat→Op):Prop where
  valid : ∀j<n,h j<q
  hit : ∀j<n,g L b w (h j) (h j)=gain p
  unit : ∀i<q,R i*R i=1
  comm : ∀i<q,∀a<q,Commute (R i) (R a)
  away : ∀j<n,∀i<q,i≠h j→g L b w (h j) i=0 ∨ Commute (R i) (T j)
  matched : ∀j<n,R (h j)*T j*R (h j)=P j*T j

variable {b:Nat→Nat→σ.K} {w:Nat→Nat→σ.K} {h:Nat→Nat} {R:Nat→Op} {T P:Nat→Op}

theorem nested (a:Selection p q L n b w h R T P):
    raw L (marker q b R) (middle n w h T)=
      mass p • S (fun j=>T j-P j*T j) n:=by
  rw [separate,←Op.sum_smul]
  refine S_congr fun j hj=>?_
  have u:=a.valid j hj
  dsimp only
  rw [isolate u (fun i hi=>a.comm i hi _ u) (a.away j hj),
       a.hit j hj,twice (a.unit _ u),a.matched j hj,←Op.smul_mul_smul,mass]

end

end
end

noncomputable section
variable {q n i j k L p m Q:Nat} {v:Nat→Bool}


def word (v:Nat→Bool) (n:Nat):=Hinge.pack 1 n (fun i=>if v i then 1 else 0)
private theorem digit (v:Nat→Bool) (i:Nat):(if v i then 1 else 0)<2^1:=by split<;>decide
theorem word_bound (v:Nat→Bool) (n:Nat):word v n<2^n:=by
  simpa only [word,Nat.one_mul] using Hinge.bound (digit v) n
theorem bit_word (v:Nat→Bool) (n i:Nat):
    (word v n).testBit i=(if i<n then v i else false):=by
  by_cases h:i<n
  · have t:=Hinge.take (digit v) h
    simp only [Hinge.chunk,Shear.field,Nat.one_mul,Nat.pow_one] at t
    cases e:v i <;>simp [word,Nat.testBit_eq_decide_div_mod_eq,h,t,e]
  rw [ite_eq_right h]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (word_bound v n)
    (Nat.pow_le_pow_right (by decide) (by omega)))

def distance (m:Nat) (code:Nat→Nat→Nat) (h i:Nat):Nat:=
 Bill.total (fun r=>if code i r=code h r then 0 else 1) m

def count (m Q:Nat):=m*Q+1

variable [σ:Venue]


def choose (miss:σ.K) (m Q:Nat) (code:Nat→Nat→Nat) (h a:Nat):σ.K:=
 if a<m*Q then if a%Q=code h (a/Q) then 1 else miss else 1

theorem blocks (m Q:Nat) (f:Nat→σ.K):S f (m*Q)=S (fun r=>S (fun a=>f (r*Q+a)) Q) m:=by
  induction m with
  | zero=>simp [start]
  | succ m ih=>rw [Nat.succ_mul,Venue.cat,ih,next]

variable {code:Nat→Nat→Nat} {h:Nat}

theorem lane (inside:∀a<q,∀r<m,code a r<Q) (hh:h<q) {r:Nat} (hr:r<m):
    S (fun a=>choose 0 m Q code h (r*Q+a)*choose (-1) m Q code i (r*Q+a)) Q=
      (if code i r=code h r then 1 else -1):=by
  have ok:=inside h hh r hr
  have hQ:0<Q:=Nat.lt_of_le_of_lt (Nat.zero_le _) ok
  have l (a:Nat) (ha:a<Q):r*Q+a<m*Q:=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left ha _)
      (by rw [←Nat.succ_mul];exact Nat.mul_le_mul_right Q hr)
  have d (a:Nat) (ha:a<Q):(r*Q+a)/Q=r:=by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ hQ,Nat.div_eq_of_lt ha,Nat.zero_add]
  have e (a:Nat) (ha:a<Q):(r*Q+a)%Q=a:=by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt ha]
  rw [S_pick ok]
  · rw [choose,ite_eq_left (l _ ok),d _ ok,e _ ok,ite_eq_left rfl,one_mul,
        choose,ite_eq_left (l _ ok),d _ ok,e _ ok]
    by_cases z:code i r=code h r <;>simp [z,Ne.symm]
  intro a ha ne
  rw [choose,ite_eq_left (l _ ha),d _ ha,e _ ha,ite_eq_right ne,zero_mul]

theorem signs_eq (inside:∀a<q,∀r<m,code a r<Q) (hh:h<q):
    g (count m Q) (choose (-1) m Q code) (choose 0 m Q code) h i=
      Nat.cast (m+1)-2*Nat.cast (distance m code h i):=by
  have u:choose 0 m Q code h (m*Q)=1:=by simp [choose]
  have v:choose (-1) m Q code i (m*Q)=1:=by simp [choose]
  rw [g,count,next,u,one_mul,v,blocks]
  rw [S_congr (fun _ hr=>lane inside hh hr),distance,Hinge.liftS,S_lmul,
    natCast_succ,←mul_one (Nat.cast m:σ.K),←constant]
  have d (a b:σ.K):a-b+1=a+1-b:=by rw [sub_eq_add_neg,sub_eq_add_neg,add_assoc,add_comm (-b),add_assoc]
  rw [←d,←S_sub]
  refine congrArg (·+1) (S_congr fun r _=>?_)
  by_cases z:code i r=code h r
  · simp [z,natCast_zero,mul_zero,sub_eq_add_neg,add_zero,Lean.Grind.AddCommGroup.neg_zero]
  simp [z,natCast_one,mul_one,two_add,sub_eq_add_neg,neg_plus,←add_assoc,
    Lean.Grind.AddCommGroup.add_neg_cancel,plus_zero]

theorem labels (hp:1<p) (width:m=2*p-1)
    (inside:∀a<q,∀r<m,code a r<Q) (hh:h<q):
    g (count m Q) (choose (-1) m Q code) (choose 0 m Q code) h i=
      gain p-2*Nat.cast (distance m code h i):=by
  rw [signs_eq inside hh,show m+1=p+p by omega,natCast_add,gain,twomul (Nat.cast p:σ.K)]

omit σ in
theorem self_distance (m:Nat) (code:Nat→Nat→Nat) (h:Nat):distance m code h h=0:=by
  simp [distance]
end

section
open JointSelector ChargedChart Bare Shear
open MarkerBits (move)
noncomputable section
variable [σ:Venue] {q n i j k L p:Nat} {v u:Nat→Nat}



omit σ in
theorem fits (q:Nat) {a:Nat} (h:a<2^n):2^q*a<2^(q+n):=by
  rw [Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_left h (two_pow_pos _)

end
end

noncomputable section
variable {p i j k n a b:Nat}



structure Layout where
  q : Nat
  n : Nat
  p : Nat
  Q : Nat
  code : Nat→Nat→Nat
  home : Nat→Nat
  residue : Nat→Nat→Nat
  large : 1<p
  inside : ∀a<q,∀r<2*p-1,code a r<Q
  valid : ∀j<n,home j<q

namespace Layout
variable (l:Layout)
def m:=2*l.p-1
def L:=count l.m l.Q
def dist:=distance l.m l.code
def masks (i c:Nat):Nat:=
 word (fun j=>decide (l.home j=i) && decide (l.residue c j%2=1)) l.n

theorem capacity (i c:Nat):l.masks i c<2^l.n:=word_bound ..

variable {l} {t u:Nat→Nat→Nat}

structure RowLaw (l:Layout) (t:Nat→Nat→Nat) (i c:Nat):Prop where
  off : ∀j<l.n,j≠i→l.dist (l.home i) (l.home j)≠l.p→l.residue (t i c) j=l.residue c j
  onBit : l.residue (t i c) i=(l.residue c i+1)%2

variable {c:Nat}

theorem RowLaw.unchanged (r:l.RowLaw t i c) (_hi:i<l.n) (ne:j≠l.home i)
    (d:l.dist (l.home i) j≠l.p) :l.masks j (t i c)=l.masks j c:=by
  apply Nat.eq_of_testBit_eq
  intro a
  rw [masks,masks,bit_word,bit_word]
  by_cases ha:a<l.n
  · by_cases h:l.home a=j
    · have z:a≠i:=by intro e;subst a;exact ne h.symm
      rw [r.off a ha z (by rw [h];exact d)]
    simp [h]
  simp [ha]

theorem RowLaw.toggle (r:l.RowLaw t i c) (hi:i<l.n):
    (l.masks (l.home i) c ^^^ l.masks (l.home i) (t i c))=2^i:=by
  have e:(decide (l.residue c i%2=1) ^^ decide (l.residue (t i c) i%2=1))=true:=by
    simp only [r.onBit]
    by_cases a:l.residue c i%2=1 <;>simp [a] <;>omega
  apply Nat.eq_of_testBit_eq
  intro a
  rw [Nat.testBit_xor,masks,masks,bit_word,bit_word]
  by_cases z:a=i
  · subst a
    simp only [ite_eq_left hi,decide_true,Bool.true_and,e]
    simp
  rw [Nat.testBit_two_pow,decide_eq_false (Ne.symm z)]
  by_cases ha:a<l.n
  · by_cases h:l.home a=l.home i
    · have d:l.dist (l.home i) (l.home a)≠l.p:=by
        rw [h,dist,self_distance];exact Nat.ne_of_lt (Nat.lt_trans (by decide) l.large)
      rw [r.off a ha z d,Bool.xor_self]
    simp [h]
  simp [ha]

end Layout
end

end Pro8.CubeReturn

namespace Pro8.CubeReturn.Layout
open JointSelector
noncomputable section
variable [σ:Venue] (l:Layout)
def weights:=choose 0 l.m l.Q l.code
def selector:=choose (-1) l.m l.Q l.code
end
end Pro8.CubeReturn.Layout
end

namespace Pro8.CubeReturn
open JointSelector Bare MixedLifts Bench Ty
open Path (ad)
noncomputable section
variable [σ:Venue] {mode:Bool} {cl:Paint} {ι:Type u} {r:Port} {bank:Bank r ι}
  {hdr:Ty} {head:ι→hdr.Cell} {N U F V₀ G H J p L:ι→Nat} {A B:ι→Op}
  {M D:ι→Nat→Nat→Op}



theorem adPaid (hw:Small bank.B N) (x:Executes mode cl bank N head A U F)
    (y:Executes mode cl bank N head B V₀ G):
    Executes mode cl bank N head (fun i=>ad (A i) (B i))
      (fun i=>2*U i+2*V₀ i+N i) (fun i=>2*F i+2*G i):=by
  exact (PathPaid.diff hw (Bare.chain x y) (Bare.chain y x)).mono
    (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)




theorem sameTape (x:Executes mode cl bank N head A U F)
    (e:∀i f,∀a<N i,A i f a=B i f a):
    Executes mode cl bank N head B U F:=by
  refine x.cong (fun _=>rfl) (fun i=>Tape.ext_look rfl 0 fun a ha=>?_)
  change a<N i.1 at ha
  rw [Tape.look_tab,Tape.look_tab,ite_eq_left ha,ite_eq_left ha]
  exact e _ _ _ ha

end
end Pro8.CubeReturn

namespace Pro8.GrayMask
def bit (a:Bool):Nat := if a then 1 else 0

def count (f:Nat→Bool) (n:Nat):=Bill.total (fun j=>bit (f j)) n
theorem step (f:Nat→Bool) (k:Nat):count f (k+1)=count f k+bit (f k):=rfl

theorem same {f g:Nat→Bool} {k:Nat} (h:∀ j<k,f j=g j) :
    count f k=count g k:=Bill.congr_total fun j hj=>congrArg bit (h j hj)

end Pro8.GrayMask
namespace Pro8.GrayBank
open WeightedAdjacency (flip)
set_option maxHeartbeats 900000
open Bench Ty GrayMask
variable [σ:Venue] {mode:Bool} {ι:Type u} {B:Bench mode ι}
    {k x y b d p e r j:ι→Nat} {f g:ι→Bool}

theorem sameM (hx:B.WordIn k x) (hy:B.WordIn k y) :
    B.WordIn k (fun i=>bit (decide (x i=y i))) := by
  refine ((WordIn.wc 1).sub ((hx.sub hy).add (hy.sub hx))).congr fun i=>?_
  simp only [bit,decide_eq_true_eq]
  split <;> omega
theorem bothM (hf:B.WordIn k (fun i=>bit (f i))) (hg:B.WordIn k (fun i=>bit (g i))) :
    B.WordIn k (fun i=>bit (f i && g i)) := by
  exact (hf.mul hg).congr fun i=>by cases f i <;> cases g i <;> rfl
end Pro8.GrayBank

namespace Pro8.CounterSupport
open Bench Ty GrayMask

def digit (a h i:Nat):Nat:=h/2^(a*i)%2^a

def packed (a h r:Nat):Nat→Nat
 | 0=>0
 | i+1=>if r.testBit i then packed a h r i * 2^a + digit a h i else packed a h r i

def slots (p m a q n:Nat):Nat:=((n/q+1)*2^m)*2^(a*(p-1))
def site (p m a q j r:Nat):Nat:=
 if count r.testBit m < p then
   (j/q*2^m+r)*2^(a*(p-1)) + packed a (j%q) r m
 else 0

theorem digit_lt (a h i:Nat):digit a h i<2^a := Nat.mod_lt _ (Nat.two_pow_pos _)
private theorem append_lt {x v k z:Nat} (hx:x<k) (hv:v<z) : x*z+v<k*z:=by
  apply Nat.lt_of_lt_of_le (Nat.add_lt_add_left hv _)
  rw [←Nat.succ_mul]
  exact Nat.mul_le_mul_right z hx

theorem packed_lt (a h r m:Nat):packed a h r m < 2^(a*count r.testBit m):=by
  induction m with
  | zero=>simp [packed,count,Bill.Prefix.start]
  | succ i ih=>
    rw [packed,GrayMask.step]
    cases z:r.testBit i with
    | false=>simpa [bit] using ih
    | true=>
      simp only [bit,ite_true,Nat.mul_succ,Nat.pow_add]
      exact append_lt ih (digit_lt ..)

theorem count_le (r m:Nat):count r.testBit m ≤ m := by
  induction m with
  | zero=>exact Nat.le_refl _
  | succ i ih=>rw [GrayMask.step,bit];split <;>omega

theorem slots_pos (p m a q n:Nat) : 0<slots p m a q n :=
  Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)

theorem site_lt {p m a q j r n:Nat} (hj:j<n) (hr:r<2^m):site p m a q j r < slots p m a q n:=by
  rw [site]
  split
  next e=>
    have h:j/q<n/q+1:=Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hj))
    refine append_lt (append_lt h hr) (Nat.lt_of_lt_of_le (packed_lt ..) ?_)
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))
  exact slots_pos ..

variable [σ:Venue] {mode:Bool} {ι:Type u} {B:Bench mode ι}
    {k p m a q n j r h t A D:ι→Nat}

noncomputable def weight (m a q A D j:Nat):σ.K:=
 CubeReturn.choose 0 m (2^a) (digit a) (j%q) A *
 CubeReturn.choose 0 m (2^a) (digit a) (j%q) D

theorem digitM (ready:SpinBlock.Ready B k) (ha:B.WordIn k a) (hh:B.WordIn k h)
    (ht:B.WordIn k t) (ca:∀i,a i≤k i) (cat:∀i,a i*t i≤k i) :
    B.WordIn k (fun i=>digit (a i) (h i) (t i)) :=
  (hh.div (ready.power (ha.mul ht) cat)).residue (ready.power ha ca)

theorem countM (ready:SpinBlock.Ready B k) (hm:B.WordIn k m) (hr:B.WordIn k r)
    (cm:∀i,m i≤k i) : B.WordIn k (fun i=>count (r i).testBit (m i)):=by
  let E:=FreeReads.scan B m
  have z:=bitValue ((hr.transfer E).div ((ready.transfer E).power (scanIndex hm)
    fun i=>Nat.le_trans (Nat.le_of_lt i.hj) (cm _)))
  exact sumWord hm ((Small.self k).mono cm) _ z

theorem packedM (ready:SpinBlock.Ready B k) (hm:B.WordIn k m) (ha:B.WordIn k a)
    (hh:B.WordIn k h) (hr:B.WordIn k r) (cm:∀i,m i≤k i) (ca:∀i,a i≤k i)
    (cam:∀i,a i*m i≤k i) : B.WordIn k (fun i=>packed (a i) (h i) (r i) (m i)):=by
  let v (i:ι) (s:Nat):=packed (a i) (h i) (r i) s
  have bound (i:ι) (s:Nat) (hs:s≤m i) : v i s ≤ 2^k i :=
    Nat.le_trans (Nat.le_of_lt (packed_lt ..)) (Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans (count_le ..) hs)) (cam i)))
  refine ⟨loopPoly (t:=w) hm ((Small.self _).mono cm) v (Can.wc 0) ?_,
    ready.hw.mono (fun _=>bound _ _ (Nat.le_refl _))⟩
  let E:=FreeReads.climbs (t:=w) B m v
  have z:(B.climbs m w v).WordIn (fun i=>k i.i) (fun i=>v i.i i.j) :=
    ⟨PolyMoves.token (t:=w) B m k v, (ready.hw.reindex During.i).mono fun i=>bound _ _ (Nat.le_of_lt i.hj)⟩
  have idx:=climbIndex (t:=w) hm v
  have e:=bitValue ((hr.transfer E).div ((ready.transfer E).power idx fun i=>
    Nat.le_trans (Nat.le_of_lt i.hj) (cm _)))
  have d:=digitM (ready.transfer E) (ha.transfer E) (hh.transfer E) idx (fun _=>ca _)
    (fun i=>Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt i.hj)) (cam _))
  refine (e.dry.branch z.dry ((z.mul ((ready.power ha ca).transfer E)).add d).dry).congr fun i=>?_
  cases c:(r i.i).testBit i.j <;>simp [v,packed,c]

theorem siteM (ready:SpinBlock.Ready B k) (hp:B.WordIn k p) (hm:B.WordIn k m) (ha:B.WordIn k a)
    (hq:B.WordIn k q) (hj:B.WordIn k j) (hr:B.WordIn k r) (cm:∀i,m i≤k i) (ca:∀i,a i≤k i)
    (cam:∀i,a i*m i≤k i) (cap:∀i,a i*(p i-1)≤k i) :
    B.WordIn k (fun i=>site (p i) (m i) (a i) (q i) (j i) (r i)):=by
  have live:=(countM ready hm hr cm).cmp hp
  have z:=packedM ready hm ha (hj.residue hq) hr cm ca cam
  have address:=((((hj.div hq).mul (ready.power hm cm)).add hr).mul
    (ready.power (ha.mul (hp.sub (.wc 1))) cap)).add z
  exact (live.mul address).congr fun i=>by simp only [site];split <;>simp

theorem chooseM {miss:σ.K} (outside:B.PolyMoves k sc (fun _=>miss))
    (ready:SpinBlock.Ready B k) (hm:B.WordIn k m) (ha:B.WordIn k a)
    (hh:B.WordIn k h) (hA:B.WordIn k A) (ca:∀i,a i≤k i) (cam:∀i,a i*m i≤k i) :
    B.PolyMoves k sc (fun i=>CubeReturn.choose miss (m i) (2^a i) (digit (a i)) (h i) (A i)):=by
  have Q:=ready.power ha ca
  have z:=digitM ready ha hh ((hA.div Q).minimum hm) ca (fun i=>
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right ..)) (cam i))
  have e:=GrayBank.sameM (hA.residue Q) z
  have one:B.PolyMoves k sc (fun _=>1):=Can.one
  refine ((hA.cmp (hm.mul Q)).dry.branch one (e.dry.branch outside one)).congr fun i=>?_
  by_cases hit:A i < m i * 2^a i
  · have u:=Nat.min_eq_left (Nat.le_of_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hit))
    by_cases y:A i%2^a i=digit (a i) (h i) (A i/2^a i) <;>
      simp [CubeReturn.choose,bit,hit,u,y]
  simp [CubeReturn.choose,hit]

theorem weightM (ready:SpinBlock.Ready B k) (hm:B.WordIn k m) (ha:B.WordIn k a)
    (hq:B.WordIn k q) (hA:B.WordIn k A) (hD:B.WordIn k D) (hj:B.WordIn k j)
    (ca:∀i,a i≤k i) (cam:∀i,a i*m i≤k i) :
    B.PolyMoves k sc (fun i=>weight (m i) (a i) (q i) (A i) (D i) (j i)) :=
  (chooseM Can.zero ready hm ha (hj.residue hq) hA ca cam).mul
    (chooseM Can.zero ready hm ha (hj.residue hq) hD ca cam)
end Pro8.CounterSupport

section
open OAI.PowerSaving.Modulus
namespace Pro8.CounterSupport
open GrayMask


def ways : Nat→Nat→Nat
 | _,0=>0
 | 0,t+1=>if t=0 then 1 else 0
 | d+1,t+1=>ways d (t+1)+ways d t

theorem dyadic_shift (s d t:Nat) :
    ways (d+2^s) t%2=(ways d t+ways d (t-2^s))%2:=by
  induction s generalizing d t with
  | zero=>cases t <;>simp [ways]
  | succ s ih=>
    rw [Nat.pow_succ,Nat.mul_two,←Nat.add_assoc,ih,Nat.add_mod,
      ih,ih,Nat.sub_sub]
    omega

theorem edge {d t:Nat} (h:d<t):ways d t=if d+1=t then 1 else 0:=by
  induction d generalizing t with
  | zero=>cases t <;> simp [ways] at * <;>omega
  | succ d ih=>
    cases t with
    | zero=>omega
    | succ t=>
      rw [ways,ih (by omega),ih (by omega),ite_eq_right (show d+1≠t+1 by omega)]
      simp

theorem parity {p d:Nat} (hp:∃s:Nat,p=2^s) (cap:d≤2*p-1) :
    ways d p%2=if d+1=p ∨ d+1=2*p then 1 else 0:=by
  by_cases h:d<p
  · rw [edge h]
    split <;>split <;>omega
  obtain ⟨s,rfl⟩:=hp
  conv => lhs; arg 1; arg 1; rw [←Nat.sub_add_cancel (show 2^s≤d by omega)]
  have:=Nat.two_pow_pos s
  have small:d-2^s<2^s:=by omega
  rw [dyadic_shift,Nat.sub_self,ways,Nat.add_zero,edge small]
  split <;>split <;>omega

def tap (a i h m t r:Nat):Nat:=
 if count r.testBit m+1=t ∧ packed a i r m=packed a h r m then 1 else 0
private theorem lower {r m j:Nat} (hr:r<2^m) (hj:j<m):
    (2^m+r).testBit j = r.testBit j:=by
  have e:(2^m+r)%2^m=r:=by rw [Nat.add_mod_left,Nat.mod_eq_of_lt hr]
  have u:=congrArg (fun x:Nat=>x.testBit j) e
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and] using u

private theorem top {r m:Nat} (hr:r<2^m) : (2^m+r).testBit m=true:=by
  simp [Nat.testBit_eq_decide_div_mod_eq,Nat.add_div_left _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hr]

theorem pull {k y:Nat} (x:Nat) (h:y<k) :
    (x*k+y)/k=x ∧ (x*k+y)%k=y:=by
  apply (Nat.div_mod_unique (Nat.lt_of_le_of_lt (Nat.zero_le _) h)).mpr
  exact ⟨by rw [Nat.mul_comm k x,Nat.add_comm],h⟩

private theorem packed_same {r u:Nat} (a i m:Nat)
    (eq:∀j<m,r.testBit j=u.testBit j):packed a i r m=packed a i u m:=by
  induction m with
  | zero=>rfl
  | succ m ih=>rw [packed,packed,ih (fun j hj=>eq j (by omega)),eq m (by omega)]

theorem tap_top {r m:Nat} (hr:r<2^m) (a i h t:Nat):
    tap a i h (m+1) t (2^m+r)=if digit a i m=digit a h m then tap a i h m (t-1) r else 0:=by
  have c:=GrayMask.same (f:=(2^m+r).testBit) (g:=r.testBit) (fun _ hj=>lower hr hj)
  have e (j:Nat):=packed_same (r:=2^m+r) (u:=r) a j m (fun _ hj=>lower hr hj)
  have z : packed a i r m*2^a+digit a i m = packed a h r m*2^a+digit a h m ↔
      packed a i r m=packed a h r m ∧ digit a i m=digit a h m:=by
    refine ⟨fun v=>?_,fun g=>by rw [g.1,g.2]⟩
    have x:=pull (packed a i r m) (digit_lt a i m)
    have y:=pull (packed a h r m) (digit_lt a h m)
    rw [v] at x
    exact ⟨x.1.symm.trans y.1,x.2.symm.trans y.2⟩
  simp only [tap,GrayMask.step,bit,top hr,ite_true,packed,c,e,z]
  by_cases d:digit a i m=digit a h m <;>simp [d,show count r.testBit m+1+1=t ↔ count r.testBit m+1=t-1 by omega]

def sameCount (m a i h:Nat):=Bill.total (fun j=>if digit a i j=digit a h j then 1 else 0) m

theorem mask_sum (a i h m t:Nat) :
    Bill.total (tap a i h m t) (2^m)=ways (sameCount m a i h) t:=by
  induction m generalizing t with
  | zero=>cases t <;>simp [sameCount,ways,Bill.Prefix.step,Bill.Prefix.start,tap,count,packed]
  | succ m ih=>
    have lo:Bill.total (tap a i h (m+1) t) (2^m)=Bill.total (tap a i h m t) (2^m):=by
      refine Bill.congr_total fun r hr=>?_
      simp [tap,packed,GrayMask.step,bit,Nat.testBit_lt_two_pow hr]
    have cut:∀(f:Nat→Nat) (n:Nat),Bill.total f (n+n)=Bill.total f n+Bill.total (fun j=>f (n+j)) n:=
      fun f n=>Ranges.cat (e:=(0:Nat)) (m:=(·+·)) f n n
    rw [Nat.pow_succ,Nat.mul_two,cut,lo,ih,Bill.congr_total (fun _ hr=>tap_top hr a i h t)]
    unfold sameCount at *
    rw [Bill.Prefix.step]
    by_cases e:digit a i m=digit a h m
    · simp only [e,ite_true,ih]
      cases t <;>simp [ways]
    simp [e,Bill.empty]
end Pro8.CounterSupport
end

section
open OAI.PowerSaving OAI.PowerSaving.RAM
namespace Pro8.CounterSupport
def observe (p m a q j s:Nat):Nat:=
 let v:=s/2^(a*(p-1))
 let r:=v%2^m
 if v/2^m=j/q ∧ GrayMask.count r.testBit m+1=p ∧ packed a (j%q) r m=s%2^(a*(p-1)) then 1 else 0

def mass (p m a q n c j:Nat):Nat:=
  Bill.total (fun s=>observe p m a q j s * GrayMask.bit (c.testBit s)) (slots p m a q n)

def layout {p q:Nat} (a n:Nat) (hp:1<p) (hq:0<q):CubeReturn.Layout where
  q:=q
  n:=n
  p:=p
  Q:=2^a
  code:=digit a
  home j:=j%q
  residue c j:=mass p (2*p-1) a q n c j%2
  large:=hp
  inside _ _ _ _:=digit_lt ..
  valid j _:=Nat.mod_lt j hq

def toggle (p m a q j:Nat):Nat→Nat
 | 0=>0
 | r+1=>toggle p m a q j r ^^^ (if GrayMask.count r.testBit m+1=p then 2^site p m a q j r else 0)
end Pro8.CounterSupport
end

section
open OAI.PowerSaving.Modulus
namespace Pro8.CounterSupport
open GrayMask


theorem observe_site {p m r:Nat} (a q i j:Nat) (hr:r<2^m):
    (if count r.testBit m+1=p then observe p m a q j (site p m a q i r) else 0)=
      if i/q=j/q then tap a (j%q) (i%q) m p r else 0:=by
  by_cases e:count r.testBit m+1=p
  · have y:=pull (i/q*2^m+r) (Nat.lt_of_lt_of_le (packed_lt a (i%q) r m)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left a (show count r.testBit m≤p-1 by omega))))
    have z:=pull (i/q) hr
    simp [site,e,show count r.testBit m<p by omega,observe,y.1,y.2,z.1,z.2,tap]
    by_cases c:i/q=j/q <;>simp [c]
  simp [e,tap]

def response (p m a q i j:Nat):Nat:=
  Bill.total (fun r=>if count r.testBit m+1=p then observe p m a q j (site p m a q i r) else 0) (2^m)

theorem observed (p m a q i j:Nat):
    response p m a q i j=
      if i/q=j/q then ways (sameCount m a (j%q) (i%q)) p else 0:=by
  rw [response,Bill.congr_total (b:=fun r=>if i/q=j/q then tap a (j%q) (i%q) m p r else 0)
    (fun _ hr=>observe_site _ _ _ _ hr)]
  by_cases e:i/q=j/q
  · simp only [e,ite_true];exact mask_sum ..
  simp only [ite_eq_right e,Bill.empty]

theorem digits_inj {m a h i:Nat} (ht:CubeReturn.distance m (digit a) h i=0):
    h%2^(a*m)=i%2^(a*m):=by
  induction m with
  | zero=>simp [Nat.mod_one]
  | succ m ih=>
    unfold CubeReturn.distance at ht
    rw [Bill.Prefix.step] at ht
    have d:digit a i m=digit a h m:=by split at ht <;>omega
    have r:=ih (Nat.eq_zero_of_add_eq_zero_right ht)
    unfold digit at d
    rw [Nat.mul_succ,Nat.pow_add,Nat.mod_mul,Nat.mod_mul (x:=i),r,d]

theorem distance_same (m a i j:Nat):sameCount m a j i+CubeReturn.distance m (digit a) i j=m:=by
  induction m with
  | zero=>rfl
  | succ m ih=>
    unfold sameCount CubeReturn.distance at *
    rw [Bill.Prefix.step,Bill.Prefix.step]
    split <;>omega

theorem on_response {p:Nat} (a q i:Nat) (hp:∃s:Nat,p=2^s) : response p (2*p-1) a q i i%2=1:=by
  have h:=distance_same (2*p-1) a (i%q) (i%q)
  rw [CubeReturn.self_distance,Nat.add_zero] at h
  rw [observed,ite_eq_left rfl,h,parity hp (Nat.le_refl _)]
  obtain ⟨s,rfl⟩:=hp
  have:=Nat.two_pow_pos s
  split <;>omega

theorem off_response {p m a q:Nat} (hp:∃s:Nat,p=2^s) (hm:m=2*p-1)
    (fit:q≤2^(a*m)) (hq:0<q) {i j:Nat} (ne:j≠i)
    (ok:CubeReturn.distance m (digit a) (i%q) (j%q)≠p) : response p m a q i j%2=0:=by
  rw [observed]
  split
  next e=>
    have h:=distance_same m a (i%q) (j%q)
    rw [parity hp (by omega)]
    split
    · have d:CubeReturn.distance m (digit a) (i%q) (j%q)=0:=by omega
      have v:=digits_inj d
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt i hq) fit),
          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt j hq) fit)] at v
      have y:=Nat.mod_add_div i q
      rw [v,e,Nat.mod_add_div] at y
      exact False.elim (ne y)
    rfl
  rfl
end Pro8.CounterSupport
end
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts
universe u

set_option maxHeartbeats 3200000
section
open Bench Ty
section
open Nat (le_add_right)
namespace Pro8.Label.Panel
open Pro8 JointSelector Bare Shear JordanProduct Resolver DigitArith

section
open MixedLifts Motion
variable [σ:Venue] [Venue.Char0] {c:Panel} {n m:Nat}

def routeWork (t v u:Nat):Nat :=
 let h:=2*t*u+(t+1)*(3*v)+t*(v+2)
 h+11*v+(11*v+h)+(t+1)+v

variable {ι:Type u} {mode:Bool} {cl:Paint} {r:Port} {bank:Bank r ι}
 {hdr:Ty} {head:ι→hdr.Cell} {C:ι→Panel} {K M D F U B sf:ι→Nat}
end

end Pro8.Label.Panel
end

namespace Pro8.Label.Panel
open Pro8 JointSelector Bare Shear JordanProduct Resolver DigitArith Motion Path
open Nat (le_add_right)
variable [σ:Venue] [Venue.Char0] {s:Loom} {u:Pin} {c:Panel} {m:Nat}
omit [Venue.Char0] in
theorem leftSteer (K X:Op)(h:Commute K X)(g:Op):
 Scheme.steer K (X*g)=X*Scheme.steer K g:=by
  change X*g-(2:σ.K)⁻¹ • ad K (ad K (X*g))=_
  rw [ad_l h,ad_l h,Scheme.steer,Op.mul_sub,Op.mul_smul];rfl

theorem focusOne {R:Rack} (hu:R.safe u):R.whorl (R.raw u)=R.placed u:=by
  have X:=Path.pencil R.m R.tile 1 (fun _=>R.raw u) (fun _=>u.p) (fun _ _=>hu.2.2)
    (fun _ _=>K_square ..) (fun _ _ _ _ _=>K_commute ..) (fun _ b _ _ ne=>Rack.other hu b ne)
  have one (f:Nat→Op):S f 1=f 0:=S_pick (by decide :0<1) (by intro i hi hn;omega)
  rw [one,one] at X
  exact X

theorem reassemble (hu:s.R.safe u) (A:Op) (a:∀ X, Below s.e X→Commute X A):
 s.shuttle.couple (s.R.whorl (A*s.R.raw u*s.B u.p))
    (s.R.whorl (((Nat.cast u.p:σ.K) • A)*s.R.raw u*s.B u.p)) =
 A*(s.doc.showAt u.p u*s.B u.p):=by
  have r:=hu.2.2
  have ka:Commute s.R.base A:=Commute.sum_left _ _ _ fun _ h=>a _
    (below_K ((Rack.first h).via ((show s.R.n+s.R.block≤s.R.cap from Nat.add_le_add_left (le_add_right ..) _).via (s.room.via s.top))))
  have kw:Commute s.R.base ((Nat.cast u.p:σ.K) • A):=by
    unfold Commute; rw [Op.mul_smul,Op.smul_mul,ka.eq]
  have E (q)(t:q<s.R.m):Below s.e (s.doc.E q):=(s.doc.below t).mono s.top
  have other (q)(t:q<s.R.m)(n:u.p≠q):Commute (A*s.R.placed u*s.B u.p) (s.doc.E q):=
    ((a _ (E q t)).symm.mul_left (s.doc.other t hu n.symm).symm).mul_left
      (s.free u.p r _ (s.doc.below t)).symm
  have reduce (Y:Op) (h:Commute s.R.base Y):s.R.whorl (Y*s.R.raw u)=Y*s.R.placed u:=
    (leftSteer _ _ h _).trans (congrArg (Y * ·) (focusOne hu))
  rw [Loom.whirl (s:=s) r,Loom.whirl (s:=s) r,reduce A ka,reduce _ kw,Op.smul_mul,Op.smul_mul,
    s.shuttle.extract (X:=A*s.R.placed u*s.B u.p) r (s.doc.square r) other]
  change s.doc.E u.p*(A*s.R.placed u*s.B u.p)*s.doc.E u.p=_
  rw [←mul_assoc,←mul_assoc,(a _ (E u.p r)).eq,mul_assoc A (s.doc.E u.p),s.doc.send r hu rfl,
    mul_assoc,mul_assoc,(s.free u.p r _ (s.doc.below r)).symm.eq,mul_assoc (s.doc.showAt ..),
    ←mul_assoc (s.doc.E u.p),s.doc.square r,one_mul]
end Pro8.Label.Panel

end

namespace Pro8.CounterSupport
section
open Bench Ty GrayMask
section
variable [σ:Venue] {mode:Bool} {ι:Type u} {B:Bench mode ι}
    {k p m a q n j s c:ι→Nat}
theorem observeM (ready:SpinBlock.Ready B k) (hp:B.WordIn k p) (hm:B.WordIn k m)
    (ha:B.WordIn k a) (hq:B.WordIn k q) (hj:B.WordIn k j) (hs:B.WordIn k s)
    (cm:∀i,m i≤k i) (ca:∀i,a i≤k i) (cam:∀i,a i*m i≤k i)
    (cap:∀i,a i*(p i-1)≤k i):
    B.WordIn k (fun i=>observe (p i) (m i) (a i) (q i) (j i) (s i)):=by
  have z:=ready.power (ha.mul (hp.sub (.wc 1))) cap
  have w:=ready.power hm cm
  have v:=hs.div z
  have r:=v.residue w
  have h:=packedM ready hm ha (hj.residue hq) r cm ca cam
  have c:=GrayBank.sameM ((countM ready hm r cm).add (.wc 1)) hp
  have t:=GrayBank.sameM h (hs.residue z)
  have y:=GrayBank.sameM (v.div w) (hj.div hq)
  refine (GrayBank.bothM y (GrayBank.bothM c t)).congr fun i=>?_
  simp [observe,bit]

theorem massM (ready:SpinBlock.Ready B k) (hp:B.WordIn k p) (hm:B.WordIn k m)
    (ha:B.WordIn k a) (hq:B.WordIn k q) (hn:B.WordIn k n)
    (hc:B.WordIn k c) (hj:B.WordIn k j)
    (cm:∀i,m i≤k i) (ca:∀i,a i≤k i) (cam:∀i,a i*m i≤k i)
    (cap:∀i,a i*(p i-1)≤k i)
    (fit:∀i,slots (p i) (m i) (a i) (q i) (n i)≤k i):
    B.WordIn k (fun i=>mass (p i) (m i) (a i) (q i) (n i) (c i) (j i)):=by
  let t (i:ι):=slots (p i) (m i) (a i) (q i) (n i)
  have ht:B.WordIn k t:=(((hn.div hq).add (.wc 1)).mul (ready.power hm cm)).mul
    (ready.power (ha.mul (hp.sub (.wc 1))) cap)
  let E:=FreeReads.scan B t
  have s:=scanIndex ht
  have o:=observeM (ready.transfer E) (hp.transfer E) (hm.transfer E) (ha.transfer E)
    (hq.transfer E) (hj.transfer E) s (fun _=>cm _) (fun _=>ca _) (fun _=>cam _) (fun _=>cap _)
  have off:=(ready.transfer E).power s fun i=>Nat.le_trans (Nat.le_of_lt i.hj) (fit _)
  have r:=bitValue ((hc.transfer E).div off)
  exact sumWord ht ((Small.self k).mono fit)
    (fun i z=>observe (p i) (m i) (a i) (q i) (j i) z * bit ((c i).testBit z)) (o.mul r)
end

section


variable [σ:Venue] {mode:Bool} {ι:Type u} {B:Bench mode ι}
    {k p m a q n j s c A:ι→Nat}

theorem wordM (ready:SpinBlock.Ready B k) (hn:B.WordIn k n) (cn:∀i,n i≤k i)
    (v:ι→Nat→Bool) (get:(B.scan n).WordIn (fun i=>k i.i) (fun i=>bit (v i.i i.j))):
    B.WordIn k (fun i=>CubeReturn.word (v i) (n i)):=by
  have power:=(ready.transfer (FreeReads.scan B n)).power (scanIndex hn) fun i=>
    Nat.le_trans (Nat.le_of_lt i.hj) (cn _)
  simp only [CubeReturn.word,Hinge.pack,Nat.one_mul]
  exact sumWord hn ((Small.self _).mono cn) _ (power.mul get)

theorem masksM (ready:SpinBlock.Ready B k) (hp:B.WordIn k p) (ha:B.WordIn k a)
    (hq:B.WordIn k q) (hn:B.WordIn k n)
    (hc:B.WordIn k c) (hj:B.WordIn k j)
    (cn:∀i,n i≤k i) (cm:∀i,2*p i-1≤k i) (ca:∀i,a i≤k i)
    (cam:∀i,a i*(2*p i-1)≤k i) (large:∀i,1<p i)
    (pos:∀i,0<q i)
    (fit:∀i,slots (p i) (2*p i-1) (a i) (q i) (n i)≤k i):
    B.WordIn k (fun i=>(layout (a i) (n i) (large i) (pos i)).masks (j i) (c i)):=by
  let E:=FreeReads.scan B n
  have z:=scanIndex hn
  have b:=GrayBank.sameM (z.residue (hq.transfer E)) (hj.transfer E)
  have r:=massM (ready.transfer E) (hp.transfer E)
    ((((WordIn.wc 2).mul hp).sub (.wc 1)).transfer E)
    (ha.transfer E) (hq.transfer E) (hn.transfer E) (hc.transfer E) z
    (fun _=>cm _) (fun _=>ca _) (fun _=>cam _)
    (fun i=>Nat.le_trans (Nat.mul_le_mul_left _ (by omega)) (cam i.i))
    (fun _=>fit _)
  have v:=GrayBank.sameM ((r.residue (.wc 2)).residue (.wc 2)) (.wc 1)
  exact wordM ready hn cn _ (GrayBank.bothM b v)
end

end

structure Node where
  k:Nat
  p:Nat
  a:Nat
  q:Nat
  n:Nat
  large:1<p
  dyadic:∃s:Nat,p=2^s
  hq:0<q
  cap:q≤2^(a*(2*p-1))
  digits:a*(2*p-1)≤k
  nk:n≤k
  tk:slots p (2*p-1) a q n≤k

namespace Node
variable (v:Node)
def m:=2*v.p-1
def J:=2^v.m
def t:=slots v.p v.m v.a v.q v.n
def l:=layout v.a v.n v.large v.hq
def h:=site v.p v.m v.a v.q
def toggle (j:Nat):=CounterSupport.toggle v.p v.m v.a v.q j v.J
def T (j c:Nat):=c ^^^ v.toggle j

theorem hits (j:Nat) (hj:j<v.n):∀r<v.J,v.h j r<v.t:=fun _ hr=>site_lt hj hr

theorem Jk:v.J≤v.k:=Nat.le_trans (Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos (v.n/v.q)))
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))) v.tk
theorem mK:v.m≤v.k:=Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self)) v.Jk
theorem ak:v.a≤v.k:=Nat.le_trans (Nat.le_mul_of_pos_right _ (show 0<v.m by
    have:=v.large;unfold m;omega)) v.digits
theorem ck:v.a*(v.p-1)≤v.k:=Nat.le_trans (Nat.mul_le_mul_left v.a
    (show v.p-1≤v.m by unfold m;omega)) v.digits
end Node
end Pro8.CounterSupport

section
section
open OAI.PowerSaving.Modulus
namespace Pro8.CounterSupport
open GrayBank Bench
noncomputable section
universe v
variable [σ:Venue] {mode:Bool} {ι:Type v} {B:Bench mode ι}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {V:ι→Node} {A D U F:ι→Nat}


structure Ready (B:Bench mode ι) (V:ι→Node):Prop where
  tools:SpinBlock.Ready B (fun i=>(V i).k)
  hp:B.FreeWord (fun i=>(V i).p)
  ha:B.FreeWord (fun i=>(V i).a)
  hq:B.FreeWord (fun i=>(V i).q)
  hn:B.FreeWord (fun i=>(V i).n)

namespace Ready
variable (g:Ready B V)
include g

theorem link {κ:Type v} {C:Bench mode κ} {f:κ→ι} (e:C.FreeReads B f):Ready C (V ∘ f):=
  ⟨g.tools.transfer e,g.hp.transfer e,g.ha.transfer e,g.hq.transfer e,
    g.hn.transfer e⟩
theorem hm:B.FreeWord (fun i=>(V i).m):=((WordIn.wc 2).mul g.hp).sub (.wc 1)
theorem hJ:B.FreeWord (fun i=>(V i).J):=g.tools.power g.hm fun i=>(V i).mK
theorem ht:B.FreeWord (fun i=>(V i).t):=
  ((((g.hn.div g.hq).add (.wc 1)).mul g.hJ).mul
    (g.tools.power (g.ha.mul (g.hp.sub (.wc 1))) (fun i=>(V i).ck)))
theorem hL:B.FreeWord (fun i=>(V i).l.L):=
  (g.hm.mul (g.tools.power g.ha (fun i=>(V i).ak))).add (.wc 1)

end Ready
end
end Pro8.CounterSupport
end

namespace Pro8.GrayBank
open WeightedAdjacency (flip)
open Bench GrayMask
variable [σ:Venue] {mode:Bool} {ι:Type u} {B:Bench mode ι}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k a b d p e r x u₀ U F:ι→Nat}
abbrev Child (mode:Bool) (cl:Paint) (bank:Bank port ι) (b U F:ι→Nat) :=
  Executes mode cl bank (fun i=>2^b i) (hdr:=Ty.w) b (fun i=>Match.Arc.cube (b i)) U F

theorem table_paid (q:SpinBlock.Ready (antimix mode bank head) k)
    (ha:(antimix mode bank head).FreeWord a) (hb:(antimix mode bank head).FreeWord b)
    (fit:∀i,a i+b i≤k i) (room:∀i,b i≤k i-k i/4) (f:ι→Line)
    (make:((antimix mode bank head).scan fun i=>2^b i).PolyMoves
      (fun i=>k i.i) sc (fun i=>f i.i i.j)) :
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>diag (fun x=>f i (Slab.col (a i) (b i) x))) (fun i=>2^k i) 0 := by
  let ctx:=antimix mode bank head
  let len i:=2^b i
  let N i:=2^k i
  have L:ctx.FreeWord len:=q.power hb (fun i=>by have:=fit i;omega)
  have prep:=Bare.table (t:=sc) (L.grain k)
    (fun i=>Nat.pow_le_pow_right (by decide) (room i)) f make
  let H:=Ty.p hdr (Ty.a sc)
  let h (i:ι):H.Cell:=(head i,Tape.tab (len i) (f i))
  let C:=antimix mode bank h
  let G:=(FreeReads.scan C N).next (FreeReads.extend (t:=Ty.a sc) ctx (fun i=>(h i).2))
  let R:=C.scan N
  have j:R.FreeWord During.j:=⟨Can.second,q.hw.during⟩
  have A:=q.power ha (fun i=>by have:=fit i;omega)
  have get:R.Now sc (fun t=>f t.i (Slab.col (a t.i) (b t.i) t.j)):=
    Can.pick (t:=sc) (n:=fun t:During N=>len t.i) (fun t=>f t.i) Can.first.snd
      ((j.div (A.transfer G)).residue (L.transfer G)).toMoves (fun _=>Slab.col_lt ..)
  let w i y:=f i (Slab.col (a i) (b i) y)
  have run:Executes mode cl bank N h (fun i=>diag (w i)) N 0:=
    PathPaid.Turn.toE q.hw (.route (pos:=fun _=>id) (gain:=w)
      (Can.second.pair get) (fun _ _ a=>a))
  exact (run.header (head:=head) (Can.id.pair prep)).weaken (Dom.two _) (fun _=>Nat.le_refl _)

theorem flip_paid (q:SpinBlock.Ready (antimix mode bank head) b)
    (hj:(antimix mode bank head).FreeWord r) (fit:∀i,r i<b i) :
    Executes mode cl bank (fun i=>2^b i) head (fun i=>Match.flip (r i)) (fun i=>2^b i) 0 := by
  have Q:Shear.Ready (antimix mode bank head) b (fun _=>0):=⟨q,fun _=>by simp,.wc 0⟩
  let E:=FreeReads.scan (antimix mode bank head) (fun i=>2^b i)
  have j:((antimix mode bank head).scan (fun i=>2^b i)).FreeWord During.j:=
    ⟨Can.second,q.hw.during⟩
  have lim i:2^r i<2^b i:=Nat.pow_lt_pow_right (by decide) (fit i)
  have pos:=(Q.link E).xor j ((q.power hj (fun i=>Nat.le_of_lt (fit i))).transfer E)
    (fun i=>i.hj) (fun _=>lim _)
  exact PathPaid.Turn.toE q.hw (.pull (pos:=fun i x=>flip x (r i)) pos
    (fun i _ h=>Nat.xor_lt_two_pow h (lim i)))

end Pro8.GrayBank

namespace Pro8.CounterSupport
open GrayBank Bench GrayMask
noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u} {B:Bench mode ι}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {V:ι→Node} {A D x j:ι→Nat}


def s (v:Node) (j x:Nat) : Nat→σ.K
 | 0=>1
 | r+1=>s v j x r * (if GrayMask.count r.testBit v.m+1=v.p then if x.testBit (v.h j r) then -1 else 1 else 1)

theorem Ready.signM (g:Ready B V)
    (hx:B.WordIn (fun i=>(V i).k) x) (hj:B.WordIn (fun i=>(V i).k) j)
    (cj:∀i,j i<(V i).n):
    B.PolyMoves (fun i=>(V i).k) sc (fun i=>s (V i) (j i) (x i) (V i).J):=by
  let k i:=(V i).k
  let J i:=(V i).J
  let v (i:ι):=s (V i) (j i) (x i)
  refine loopPoly (t:=sc) (g.hJ.grain k) ((Small.self k).mono (fun i=>(V i).Jk)) v Can.one ?_
  let E:=FreeReads.climbs (t:=sc) B J v
  let C:=B.climbs J sc v
  let r:=climbIndex (t:=sc) (g.hJ.grain k) v
  have ready:=g.tools.transfer E
  have hp:=(g.hp.grain k).transfer E
  have hm:=(g.hm.grain k).transfer E
  have live:=GrayBank.sameM ((countM ready hm r (fun i=>(V i.i).mK)).add (.wc 1)) hp
  have h:=siteM ready hp hm ((g.ha.grain k).transfer E) ((g.hq.grain k).transfer E)
    (hj.transfer E) r (fun i=>(V i.i).mK) (fun i=>(V i.i).ak)
    (fun i=>(V i.i).digits) (fun i=>(V i.i).ck)
  have p:=ready.power h fun i=>Nat.le_trans (Nat.le_of_lt ((V i.i).hits _ (cj i.i) _ i.hj)) (V i.i).tk
  have z:=bitValue ((hx.transfer E).div p)
  have one:C.PolyMoves (fun i=>k i.i) sc (fun _=>1):=Can.one
  have val:=live.dry.branch one (z.dry.branch one one.neg)
  refine ((PolyMoves.token (t:=sc) B J k v).mul val).congr fun i=>?_
  simp only [v,s,Node.h,GrayMask.bit,decide_eq_true_eq]
  split <;>simp [*]
  split <;>simp [*] <;>rfl

end
end Pro8.CounterSupport

namespace Pro8.Binary
open GrayBank Bench CounterSupport
open WeightedAdjacency (flip subset unity)
noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u} {B:Bench mode ι}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {V:ι→Node} {k a b U F:ι→Nat}
def cube (a b:Nat) : Op := S (fun j=>Match.flip (a+j)) b
theorem cube_row (a b:Nat) (v:Line) (y:Nat) :
    Match.Arc.cube b (Slab.slice a b v (Slab.row a b y)) (Slab.col a b y) = cube a b v y := by
  simp only [cube,Match.Arc.cube,Op.sum_apply]
  refine S_congr fun j hj=>?_
  have t:=(Slab.move a b (Slab.row a b y) _ (Slab.col_lt a b y) j hj).1
  rw [Slab.cell_eq] at t
  exact congrArg v t.symm

theorem cube_paid (q:SpinBlock.Ready (antimix mode bank head) k)
    (ha:(antimix mode bank head).FreeWord a) (hb:(antimix mode bank head).FreeWord b)
    (fit:∀i,a i+b i≤k i) (child:Child mode cl bank b U F) :
    Executes mode cl bank (fun i=>2^k i) head (fun i=>cube (a i) (b i))
      (fun i=>3*2^k i+Slab.rows (k i) (b i)*U i) (fun i=>Slab.rows (k i) (b i)*F i) := by
  have t:=Slab.rollingCharged (a:=a) (n:=b) (head:=head) (work:=U) (fee:=F)
    (fun i x=>Match.Arc.cube (b i) x) (fun i x=>cube (a i) (b i) x)
    (fun i=>cube_row (a i) (b i)) (fun i=>Slab.dyadic (fit i))
    (q.power ha (fun i=>by have:=fit i;omega)) hb
    (q.power hb (fun i=>by have:=fit i;omega)) child
  exact (Slab.emit q.hw t (h:=.skip) (q:=.skip)).mono (fun i=>by
    have:=Slab.rows_le (k i.1) (b i.1);dsimp;omega) (fun _=>Nat.le_refl _)




def tone (r b x:Nat):σ.K:=Match.phase (Match.countBits x b+r)
theorem oriented [Venue.Char0] {b j:Nat} (hj:j<b) (a x:Nat):
    tone 3 b (Slab.col a b x) * tone 0 b (Slab.col a b (flip x (a+j)))=
      if x.testBit (a+j) then (1:σ.K) else -1:=by
  have e:Slab.col a b (flip x (a+j))=flip (Slab.col a b x) j:=by
    simp only [Slab.col,WeightedAdjacency.flip,Nat.xor_div_two_pow,Nat.xor_mod_two_pow,
      Nat.pow_add,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _),
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide:1<2) hj)]
  have q:(Slab.col a b x).testBit j=x.testBit (a+j):=by
    simp [Slab.col,Nat.testBit_mod_two_pow,hj,Nat.testBit_div_two_pow,Nat.add_comm]
  have shift (n:Nat):Match.phase (n+3) = -Match.phase (n+1):=by
    rw [show n+3=n+1+2 by omega,Match.phase,Match.phase,Nat.add_div_right _ (by decide:0<2),
      pow_succ,mul_neg,mul_one]
  rw [e,tone,tone,shift,Nat.add_zero (Match.countBits _ _),neg_mul,Match.phase_flip hj,q]
  split <;> simp [opp]

def aim (a b:Nat):Op:=diag (fun x=>tone 3 b (Slab.col a b x))*
  (cube a b*diag (fun x=>tone 0 b (Slab.col a b x)))

theorem aimPaid (g:SpinBlock.Ready (antimix mode bank head) k)
    (ha:(antimix mode bank head).FreeWord a) (hb:(antimix mode bank head).FreeWord b)
    (fit:∀i,a i+b i≤k i) (room:∀i,b i≤k i-k i/4) (child:Child mode cl bank b U F):
    Executes mode cl bank (fun i=>2^k i) head (fun i=>aim (a i) (b i))
      (fun i=>5*2^k i+Slab.rows (k i) (b i)*U i) (fun i=>Slab.rows (k i) (b i)*F i):=by
  let ctx:=antimix mode bank head
  let T i:=2^b i
  have lim (i:ι):b i≤k i:=Nat.le_trans (room i) (Nat.sub_le ..)
  have size:ctx.FreeWord T:=g.power hb lim
  let E:=FreeReads.scan ctx T
  have p:=countM (g.transfer E) ((hb.grain k).transfer E) (scanIndex (size.grain k)) (fun i=>lim i.i)
  have w (r:Nat):=table_paid (cl:=cl) g ha hb fit room (fun i=>tone r (b i))
    (Tree.sign_at ((p.add (.wc r)).div (.wc 2)))
  have t:=Bare.chain (w 3) (Bare.chain (cube_paid g ha hb fit child) (w 0))
  exact t.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;simp)
end
end Pro8.Binary

section
open Pro8 JointSelector Bare ChargedChart MixedLifts ShortMark
namespace Pro8.Binary
variable [σ:Venue]
section
open Pro8.CubeReturn (Z)
open Pro8.WeightedAdjacency (flip same_bit)
noncomputable section

def spin (a b:Nat):Op:=(2:σ.K)⁻¹ • aim a b
def pivot (i:Nat):Op:=Match.flip i * Z i

omit σ in
private theorem changed (x i:Nat):(flip x i).testBit i= !(x.testBit i):=by
  simp [WeightedAdjacency.flip,Nat.testBit_xor]

theorem pivots [Venue.Char0] (a b:Nat):
    aim a b=S (fun i=>pivot (a+i)) b:=by
  rw [aim,cube,S_mul,S_lmul]
  refine S_congr fun i hi=>Op.point fun f x=>?_
  simp only [pivot,Op.mul_apply,Match.flip,Z,Bare.pull,diag_apply,changed]
  rw [←mul_assoc,oriented hi]
  cases x.testBit (a+i) <;>rfl

private theorem rotateAt [Venue.Char0] (a:Nat) {b i:Nat} (hi:i<b) (u v:Op)
    (other:∀j,j≠a+i→Commute (pivot j) u)
    (near:Path.ad (pivot (a+i)) u=v+v):Path.ad (spin a b) u=v:=by
  have h:Path.ad (S (fun j=>pivot (a+j)) b) u=v+v:=by
    rw [Path.ad,S_mul,S_lmul,←S_sub,S_pick hi]
    · exact near
    intro j _ n;rw [(other (a+j) (by omega)).eq,diagonal]
  rw [spin,pivots,CubeReturn.scaleL,h,←Op.dbl,←Op.smul_mul_smul,inv_mul_cancel two_ne_zero,Op.smul_one]

theorem rotateZ [Venue.Char0] (a:Nat) {b i:Nat} (hi:i<b):
    Path.ad (spin a b) (Z (a+i))=Match.flip (a+i):=by
  refine rotateAt a hi _ _ ?_ ?_
  · intro j h
    refine Op.point fun f x=>?_
    simp only [pivot,Z,Op.mul_apply,Match.flip,pull,diag_apply,same_bit x h]
    rw [mul_left_comm]
  refine Op.point fun f x=>?_
  cases e:x.testBit (a+i) <;>
    simp [Path.ad,pivot,Z,Match.flip,pull,diag_apply,changed,e,one_mul,neg_mul,sub_eq_add_neg,opp]

theorem rotateX [Venue.Char0] (a:Nat) {b i:Nat} (hi:i<b):
    Path.ad (spin a b) (Match.flip (a+i))= -Z (a+i):=by
  refine rotateAt a hi _ _ ?_ ?_
  · intro j h
    refine Op.point fun f x=>?_
    simp only [pivot,Z,Op.mul_apply,Match.flip,pull,diag_apply,changed,same_bit x h.symm,
      CliffordCNOT.flip_comm x j (a+i)]
  refine Op.point fun f x=>?_
  have t:flip (flip x (a+i)) (a+i)=x:=by simp [WeightedAdjacency.flip,Nat.xor_assoc]
  cases e:x.testBit (a+i) <;>
    simp [Path.ad,pivot,Z,Match.flip,pull,diag_apply,changed,e,t,one_mul,neg_mul,sub_eq_add_neg,opp]
end

def degree (p m:Nat):Nat→Nat
  | 0=>0
  | n+1=>if GrayMask.count n.testBit m+1=p then degree p m n+1 else degree p m n

omit σ in
set_option maxRecDepth 4000 in
theorem live:degree 4 7 128=35:=by decide

noncomputable section
def translate (a u:Nat):Op:=Bare.pull (fun x=>MarkerBits.move a u x)
theorem translate_zero (a:Nat):translate a 0=1:=by
  refine Op.point fun f x=>congrArg f ?_
  simp [MarkerBits.move]
theorem translate_xor (a u i:Nat):
    translate a (u ^^^ 2^i)=translate a u*Match.flip (a+i):=by
  refine Op.point fun f x=>congrArg f ?_
  simp only [MarkerBits.move,MarkerBits.shiftXor,WeightedAdjacency.flip,Nat.pow_add,Nat.xor_assoc]

end
end

end Pro8.Binary
end

section


open OAI.PowerSaving.Modulus
namespace Pro8.CounterSupport
open GrayMask
set_option maxHeartbeats 1200000

private theorem totalMod {n:Nat} {f g:Nat→Nat} (h:∀s<n,f s%2=g s%2):
    Bill.total f n%2=Bill.total g n%2:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [Bill.Prefix.step,Bill.Prefix.step,Nat.add_mod,Nat.add_mod (Bill.total g n),
      ih (fun s hs=>h s (by omega)),h n (by omega)]

variable {p m a q n c i j y:Nat}
theorem flip_mass (c j:Nat) (hy:y<slots p m a q n):
    mass p m a q n (c ^^^ 2^y) j%2=(mass p m a q n c j+observe p m a q j y)%2:=by
  let f (s:Nat):=if s=y then observe p m a q j s else 0
  have e:Bill.total f (slots p m a q n)=observe p m a q j y:=by
    rw [Bill.total,Ranges.pick (f:=f) hy]
    · simp [f]
    intro s _ ne
    simp [f,ne]
  rw [←e,mass,mass,←Bill.add_total]
  refine totalMod fun s _=>?_
  by_cases h:s=y
  · subst s
    cases z:c.testBit y <;>simp [f,bit,z] <;>omega
  simp [f,h,Ne.symm h]

theorem apply_move (hi:i<n) (c j:Nat):
    mass p m a q n (c ^^^ toggle p m a q i (2^m)) j%2=
    (mass p m a q n c j+response p m a q i j)%2:=by
  unfold response
  suffices h:∀r≤2^m,mass p m a q n (c ^^^ toggle p m a q i r) j%2=
      (mass p m a q n c j+Bill.total (fun u=>if count u.testBit m+1=p then
        observe p m a q j (site p m a q i u) else 0) r)%2 from h _ (Nat.le_refl _)
  intro r hr
  induction r with
  | zero=>simp [toggle,Bill.Prefix.start]
  | succ r ih=>
    rw [toggle,Bill.Prefix.step,←Nat.xor_assoc]
    by_cases h:count r.testBit m+1=p
    · rw [ite_eq_left h,ite_eq_left h,flip_mass _ _ (site_lt hi hr),←Nat.add_assoc,
        Nat.add_mod,ih (by omega),←Nat.add_mod]
    simp [h,ih (by omega)]

theorem rowLaw (v:Node) (hi:i<v.n) (c:Nat):v.l.RowLaw v.T i c:=by
  constructor
  · intro j _ ne ok
    have z:=off_response v.dyadic rfl v.cap v.hq ne ok
    simp only [Node.l,layout,Node.T,Node.toggle,Node.J,Node.m,apply_move hi,
      Nat.add_mod _ (response _ _ _ _ _ _) _,z,Nat.add_zero,Nat.mod_mod]
  simp only [Node.l,layout,Node.T,Node.toggle,Node.J,Node.m,apply_move hi,
    Nat.add_mod _ (response _ _ _ _ _ _) _,on_response _ _ _ v.dyadic]

end Pro8.CounterSupport

end

namespace Pro8.CounterSupport
open GrayBank Bench CubeReturn
namespace Slide



open Slab
def perm (n q r x:Nat):=atCell q n (row r n x) (col r n x)
theorem restore (n q r y:Nat) {t:Nat} (ht:t<2^n):
    perm n r q (atCell q n y t)=atCell r n y t:=by
  have h:=Nat.mod_lt y (Nat.two_pow_pos q)
  simp only [perm,row,col,atCell,cat_div h,cat_mod h,cat_div ht,cat_mod ht,rebuild]

noncomputable section
variable [σ:Venue]
theorem slide (n q r:Nat):Bare.pull (perm n q r) * Binary.cube q n * Bare.pull (perm n r q) = Binary.cube r n:=by
  rw [Binary.cube,Binary.cube,S_lmul,S_mul]
  refine S_congr fun j hj=>Op.point fun f x=>congrArg f ?_
  let y:=row r n x
  let t:=col r n x
  have ht:t<2^n:=col_lt ..
  have h:=(Slab.move r n (row r n x) _ (col_lt r n x) j hj).1
  rw [cell_eq] at h
  change perm n r q (WeightedAdjacency.flip (atCell q n y t) (q+j)) = WeightedAdjacency.flip x (r+j)
  rw [(Slab.move q n y t ht j hj).1,restore _ _ _ _ (WeightedAdjacency.valid_flip ht hj)]
  exact h.symm

variable {mode:Bool} {ι:Type u} {cl:Paint} {port:Port} {bank:Bank port ι}
  {hdr:Ty} {head:ι→hdr.Cell} {k q n r U F:ι→Nat}

theorem route (h:SpinBlock.Ready (antimix mode bank head) k)
    (hq:(antimix mode bank head).FreeWord q)
    (hr:(antimix mode bank head).FreeWord r)
    (hn:(antimix mode bank head).FreeWord n)
    (a:∀i,q i+n i≤k i) (c:∀i,r i+n i≤k i) :
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>Bare.pull (perm (n i) (q i) (r i))) (fun i=>2^k i) 0:=by
  let E:=FreeReads.scan (antimix mode bank head) (fun i=>2^k i)
  have j:((antimix mode bank head).scan (fun i=>2^k i)).FreeWord During.j:=
    ⟨Can.second,h.hw.during⟩
  have xq:=(h.power hq (fun i=>by have:=a i;omega)).transfer E
  have xr:=(h.power hr (fun i=>by have:=c i;omega)).transfer E
  have xn:=(h.power hn (fun i=>by have:=c i;omega)).transfer E
  have y:=(((j.div xr).div xn).mul xr).add (j.residue xr)
  exact PathPaid.Turn.toE h.hw (.pull (pos:=fun i=>perm (n i) (q i) (r i))
    (((((y.div xq).mul xn).add ((j.div xr).residue xn)).mul xq).add (y.residue xq))
    (fun i _ ht=>cell_lt (dyadic (a i)) (row_lt (dyadic (c i)) ht) (col_lt ..)))

theorem move (h:SpinBlock.Ready (antimix mode bank head) k)
    (hq:(antimix mode bank head).FreeWord q)
    (hr:(antimix mode bank head).FreeWord r)
    (hn:(antimix mode bank head).FreeWord n)
    (a:∀i,q i+n i≤k i) (c:∀i,r i+n i≤k i)
    (z:Executes mode cl bank (fun i=>2^k i) head
      (fun i=>Binary.cube (q i) (n i)) U F):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>Binary.cube (r i) (n i)) (fun i=>U i+2*2^k i) F:=by
  have p:=Bare.chain (Bare.chain (route h hq hr hn a c) z) (route h hr hq hn c a)
  simp only [slide] at p
  exact p.mono (fun _=>by dsimp;omega) (fun _=>by dsimp;simp)


end
end Slide
end Pro8.CounterSupport

section
namespace Pro8.CounterSupport
namespace Rank
def before (f:Nat→Bool) (x:Nat):Nat:=Bill.total (fun i=>if f i then 1 else 0) x
def hit (f:Nat→Bool) (j i:Nat):Bool:=f i && decide (before f i=j)
def seek (f:Nat→Bool) (N j:Nat):Nat:=Bill.total (fun i=>if hit f j i then i else 0) N

variable {f:Nat→Bool} {x y N j:Nat}
theorem step (f:Nat→Bool) (x:Nat):before f (x+1)=before f x+if f x then 1 else 0:=rfl
theorem mono (f:Nat→Bool) (h:x≤y):before f x≤before f y:=by
  induction y with
  | zero=>rw [show x=0 by omega];exact Nat.le_refl _
  | succ y ih=>
    by_cases e:x=y+1
    · rw [e];exact Nat.le_refl _
    rw [step];exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

theorem lt (h:x<y) (e:f x=true):before f x<before f y:=by
  have z:=mono f h
  rw [step,ite_eq_left e] at z
  exact z

theorem splitCount (f:Nat→Bool) (x:Nat):before f x+before (fun i=>!(f i)) x=x:=by
  induction x with
  | zero=>rfl
  | succ x ih=>rw [step,step];cases h:f x <;>simp only [Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false] <;> omega

theorem unique (hx:f x=true) (hy:f y=true) (eq:before f x=before f y):x=y:=by
  apply Nat.le_antisymm
  · exact Nat.le_of_not_gt (fun e=>Nat.ne_of_lt (lt e hy) eq.symm)
  exact Nat.le_of_not_gt (fun e=>Nat.ne_of_lt (lt e hx) eq)

theorem recover (h:x<N) (hx:f x=true):seek f N (before f x)=x:=by
  unfold seek
  rw [Bill.total,Ranges.pick h]
  · simp [hit,hx]
  intro y _ ne
  refine ite_eq_right ?_
  intro u
  rw [hit,Bool.and_eq_true,decide_eq_true_eq] at u
  exact ne (unique u.1 hx u.2)

theorem reached (h:j<before f N):∃x<N,f x=true ∧ before f x=j:=by
  induction N with
  | zero=>exact False.elim (Nat.not_lt_zero _ h)
  | succ N ih=>
    rw [step] at h
    by_cases e:j<before f N
    · obtain ⟨x,hx,hf,hj⟩:=ih e
      exact ⟨x,by omega,hf,hj⟩
    split at h
    next z=>exact ⟨N,Nat.lt_succ_self _,z,by omega⟩
    omega

theorem seek_lt (f:Nat→Bool) (pos:0<N) (j:Nat):seek f N j<N:=by
  by_cases e:j<before f N
  · obtain ⟨x,hx,hf,hj⟩:=reached e
    rw [←hj,recover hx hf];exact hx
  suffices seek f N j=0 by rw [this];exact pos
  rw [seek];apply Eq.trans _ (Bill.empty N)
  refine Bill.congr_total fun i hi=>ite_eq_right ?_
  intro u
  rw [hit,Bool.and_eq_true,decide_eq_true_eq] at u
  exact e (u.2 ▸ lt hi u.1)
end Rank
end Pro8.CounterSupport
end

section
open Nat (mul_le_mul_left mul_le_mul_right le_trans le_add_right ne_of_gt)
open Pro8 Pro8.Label Pro8.ListCode64
namespace Pro9.B10.Q64.SquarePanel
def root (k:Nat):=(logK k).sqrt+1

structure Ready (k:Nat):Prop where
 lo:128≤root k
 wide:128*root k≤logK k
 size:256*logK k≤k

theorem eventually:Tail Ready:=by
 refine ((log_growth.lift (far (256^2))).and (log_growth.lift (exponential 256 1))).mono ?_
 intro k ⟨a,b⟩
 have r:256≤(logK k).sqrt:=belowSqrt a
 have s:=sq_l (logK k)
 rw [Nat.pow_two] at s
 have t:=le_trans (mul_le_mul_right _ r) s
 rw [Nat.pow_one] at b
 refine ⟨by unfold root;omega,by unfold root;omega,?_⟩
 have p:0<k:=by by_cases h:k=0;subst k;exact False.elim (by contradiction);omega
 exact le_trans (mul_le_mul_left 256 (Nat.le_succ _)) (le_trans b (Nat.log2_self_le (ne_of_gt p)))

variable {k:Nat} (h:Ready k)
include h

end Pro9.B10.Q64.SquarePanel
end
end
end


section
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



def lit (j x:Nat):σ.K:=if x.testBit j then 1 else 0
def meter (n:Nat) (r s:Nat→Nat) (x:Nat):σ.K:=S (fun i=>lit (r i) x*lit (s i) x) n
def clock (n:Nat) (r s:Nat→Nat):Op:=diag (meter n r s)
def lamp (j:Nat):Op:=diag (lit j)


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
end


section
open Nat (div_add_mod le_add_right le_antisymm le_of_dvd le_of_eq le_of_lt le_of_lt_succ
  le_of_not_lt le_of_succ_le le_refl le_succ le_trans lt_of_le_of_lt lt_of_le_of_ne lt_of_lt_of_le
  lt_of_not_ge lt_succ_self mod_lt mul_le_mul_left mul_pos mul_succ mul_two ne_of_gt ne_of_lt
  not_lt_zero one_pos sub_add_cancel sub_le succ_pos two_mul zero_le)
open OAI.PowerSaving.RAM.SumRing
namespace OAI.PowerSaving.RAM
@[reducible] instance fieldRepeated [F:Venue] : Repeated :=
  ⟨fun x n=>(x:F.K)^n,pow_zero,pow_one,pow_add⟩
end OAI.PowerSaving.RAM

namespace OAI.PowerSaving
open RAM Venue

private theorem plus_cancel [F:Venue] {x y z:F.K} (h:x+y=x+z) : y=z := by
  have e:=congrArg (fun t=> -x+t) h
  simpa only [←add_assoc,neg_add_cancel,add_comm (0:F.K),add_zero] using e
private theorem eq_negative [F:Venue] {x y:F.K} (h:x+y=0) : y= -x :=
  plus_cancel (h.trans (by rw [add_comm,neg_add_cancel]))
private theorem mul_drop [F:Venue] {x y:F.K} (hx:x≠0) (h:x*y=0) : y=0 :=
  cancel hx (h.trans (mul_zero _).symm)
private theorem diff_nz [F:Venue] {x y:F.K} (h:x≠y) : x-y≠0 := fun e=>h (subnull e)
private theorem addNeg [F:Venue] (x:F.K) : x+ -x=0 := by rw [add_comm,neg_add_cancel]
private theorem diff_prod [F:Venue] (B T:F.K) : (B-T)*(B+T)=B*B-T*T := by
  calc
    _ = (-(T*B)+T*B)+(B*B+ -(T*T)) := by
      simp only [sub_eq_add_neg,left_distrib,right_distrib,neg_mul]
      ac0
    _ = _ := by rw [neg_add_cancel,plus_zero,sub_eq_add_neg]
namespace Spectral
variable [F:Venue]
theorem powStride (x:F.K) (m n:Nat) : x^(m*n)=(x^m)^n := by
  induction n with
  | zero => rw [Nat.mul_zero,pow_zero,pow_zero]
  | succ n ih => rw [mul_succ,pow_add,ih,pow_succ]
theorem pow_nz {x:F.K} (hx:x≠0) (n:Nat) : x^n≠0 := by
  induction n with
  | zero=>rw [pow_zero];exact fun e=>zero_ne_one e.symm
  | succ n ih=>rw [pow_succ];exact nonz ih hx
def PrimRoot (z:F.K) (n:Nat) : Prop := ∀ k:Nat,z^k=1 ↔ n∣k
namespace PrimRoot
variable {z:F.K} {n i j:Nat} (h:PrimRoot z n)
include h
theorem pow_eq_one : z^n=1 := (h n).2 (Nat.dvd_refl _)
theorem ne_zero (hn:n≠0) : z≠0 := by
  have t:=h.pow_eq_one
  cases n with
  | zero => contradiction
  | succ n => intro e;rw [pow_succ,e,mul_zero] at t;exact zero_ne_one t
theorem inv : PrimRoot z⁻¹ n := by
  intro k
  rw [invPower,←h,Lean.Grind.Field.inv_eq_iff_eq_iff,inv_one]
theorem pow_inj (hi:i<n) (hj:j<n) (e:z^i=z^j) : i=j := by
  have a {i j:Nat}(hj:j<n)(e:z^i=z^j):j≤i:=by
    have d:n∣n-j+i:=(h _).mp (by rw [pow_add,e,←pow_add,sub_add_cancel (le_of_lt hj),h.pow_eq_one])
    have p:=le_of_dvd (by omega:0<n-j+i) d
    omega
  exact le_antisymm (a hi e.symm) (a hj e)
theorem pow_of_dvd (hi:i≠0) (d:i∣n) : PrimRoot (z^i) (n/i) := by
  intro k;rw [←powStride,h,←Nat.mul_dvd_mul_iff_left (b:=n/i) (Nat.pos_of_ne_zero hi),Nat.mul_div_cancel' d]
omit h in
theorem eq_neg_one_of_two_right {x:F.K} (q:PrimRoot x 2) : x = -1 := by
  have a:=q.pow_eq_one
  rw [pow_two] at a
  have d:x≠1:=fun e=>(by decide:¬2∣1) ((q 1).mp (by rw [pow_one,e]))
  have h:(x-1)*(x+1)=0:=by rw [diff_prod,mul_one,a,diagonal]
  exact eq_negative ((add_comm (1:F.K) x).trans (mul_drop (diff_nz d) h))
end PrimRoot
theorem power_mod {u:F.K} {n:Nat} (hu:u^n=1) (i:Nat) : u^(i%n)=u^i := by
  calc _ = (u^n)^(i/n)*u^(i%n) := by rw [hu,one_pow,one_mul]
       _ = _ := by rw [←powStride,←pow_add,div_add_mod]
def freq (n:Nat) (u:F.K) (x:Line) : Line := fun i=>S (fun j=>u^(i*j)*x j) n
theorem freq_congr {n:Nat} {x y:Line} (h:∀i<n,x i=y i) (u:F.K) :
    freq n u x=freq n u y :=
  funext fun i=>S_congr fun j hj=>congrArg (u^(i*j)*·) (h j hj)
theorem off_grid {n i:Nat}{u v:F.K}(hu:PrimRoot u n)(hi:i<n)(e:u^i≠v)(h:v^n=1):
    S (fun j=>(u⁻¹^i*v)^j) n=0:=by
  let w:=u⁻¹^i*v
  have a:w≠1:=by
    intro q
    have d:=pow_nz (hu.ne_zero (Nat.ne_zero_of_lt hi)) i
    rw [show w=u⁻¹^i*v from rfl,invPower] at q
    exact e (by rw [←mul_one (u^i),←q,←mul_assoc,mul_inv_cancel d,one_mul])
  have b:w^n=1:=by
    unfold w;rw [mul_pow,h,mul_one,←powStride,Nat.mul_comm,powStride,hu.inv.pow_eq_one,one_pow]
  have q:=cat (fun j=>w^j) 1 n
  rw [Nat.add_comm 1,next,b,show (1:Nat)=0+1 from rfl,next,start,pow_zero,add_comm 0,add_zero] at q
  simp only [Nat.zero_add,pow_add,pow_one,←S_lmul] at q
  let T := S (fun j=>w^j) n
  have d:T=w*T:=plus_cancel ((add_comm (1:F.K) T).trans q)
  apply mul_drop (diff_nz a)
  rw [sub_eq_add_neg,right_distrib,neg_mul,one_mul,←d,addNeg]
theorem char_orth {n:Nat} {u:F.K} (hu:PrimRoot u n) {i k:Nat} (hi:i<n) (hk:k<n) :
    S (fun j=>(u⁻¹^i*u^k)^j) n=if k=i then Nat.cast n else 0 := by
  have h:=pow_nz (hu.ne_zero (Nat.ne_zero_of_lt hi)) i
  split
  next e =>
    subst k
    rw [invPower,inv_mul_cancel h]
    simpa only [one_pow,natCast_one,Bill.constant,Nat.mul_one] using
      (Pro8.Hinge.liftS (fun _=>1) n).symm
  next e =>
    apply off_grid hu hi (fun a=>e (hu.pow_inj hk hi a.symm))
    rw [←powStride,Nat.mul_comm,powStride,hu.pow_eq_one,one_pow]
theorem freq_inv [Venue.Char0] {n:Nat} {u:F.K} (hu:PrimRoot u n) (x:Line)
    (i:Nat) (hi:i<n) : (Nat.cast n:F.K)⁻¹*freq n u⁻¹ (freq n u x) i=x i := by
  have swap : freq n u⁻¹ (freq n u x) i =
      S (fun k=>if k=i then x k*Nat.cast n else 0) n := by
    simp only [freq,S_lmul,S_comm (fun j k=>u⁻¹^(i*j)*(u^(j*k)*x k)) n n]
    refine S_congr fun k hk=>?_
    have t:S (fun j=>u⁻¹^(i*j)*(u^(j*k)*x k)) n =
      x k*S (fun j=>(u⁻¹^i*u^k)^j) n := by
      rw [S_lmul]
      exact S_congr fun j _=>by rw [mul_pow,←powStride,←powStride,Nat.mul_comm k j]; ac0
    rw [t,char_orth hu hi hk]; split; rfl; rw [mul_zero]
  rw [swap,S_delta,ite_eq_left hi,mul_comm (x i),←mul_assoc,
    inv_mul_cancel (cast_nz.mpr (Nat.ne_zero_of_lt hi)),one_mul]
end Spectral

noncomputable section
namespace AxisTensor
structure Port (n m : Nat) (q : Nat → Nat) : Prop where
  bd : ∀ j<n, q j<m
  inj : ∀ i<n, ∀ j<n, q i=q j → i=j

namespace Port
variable {n m:Nat} {q:Nat→Nat}
theorem read {α:Type} (h:Port n m q) (z:α) (f:Nat→α) {j:Nat} (hj:j<n) :
    (Tape.sow m n z (fun i=>(q i,f i))).look (q j) z=f j :=
  Tape.sow_look_written (h.bd _ hj) hj rfl fun k e g a=>ne_of_gt e (h.inj k g j hj a)

theorem image (h:Port n n q) {i:Nat} (hi:i<n) : ∃ j,j<n ∧ q j=i := by
  induction n generalizing i q with
  | zero=>omega
  | succ n ih=>
    by_cases s:i=q n
    · exact ⟨n,lt_succ_self _,s.symm⟩
    let g x:=if x=n then q n else x
    have b:=h.bd n (lt_succ_self n)
    have d x (a:x<n+1) (c:x≠q n):g x<n:=by unfold g;split <;> omega
    have u x y (e:x≠q n)(f:y≠q n)(w:g x=g y):x=y:=by
      unfold g at w;split at w <;> split at w <;> omega
    have a j (v:j<n):q j≠q n:=fun t=>ne_of_lt v (h.inj _ (Nat.lt_succ_of_lt v) _ (lt_succ_self _) t)
    have p:Port n n (g ∘ q):=
      ⟨fun j v=>d _ (h.bd j (Nat.lt_succ_of_lt v)) (a j v),fun j v k w t=>
        h.inj _ (Nat.lt_succ_of_lt v) _ (Nat.lt_succ_of_lt w) (u _ _ (a j v) (a k w) t)⟩
    obtain ⟨j,v,w⟩:=ih p (d _ hi s)
    exact ⟨j,Nat.lt_succ_of_lt v,u _ _ (a j v) s w⟩
theorem reorder {X:Type}{e:X}{op:X→X→X}[Ranges.Law e op](a:Port n n q)(x:Nat→X):
    Ranges.fold e op (fun i=>x (q i)) n=Ranges.fold e op x n:=by
  let g i j:=if j=q i then x j else e
  refine Eq.trans ?_ ((Ranges.flip (e:=e) (m:=op) g n n).trans (Ranges.congr fun j hj=>?_))
  · exact Ranges.congr fun i hi=>((Ranges.delta x (q i) n).trans (ite_eq_left (a.bd _ hi))).symm
  obtain ⟨i,hi,rfl⟩:=a.image hj
  exact (Ranges.pick (f:=fun k=>g k (q i)) hi fun _ b d=>ite_eq_right
    (fun w=>d (a.inj _ b _ hi w.symm))).trans (ite_eq_left rfl)
theorem sum [F:Venue] (h:Port n n q) (f:Line) : S (fun i=>f (q i)) n=S f n := h.reorder f
end Port
end AxisTensor
end

namespace Spectral
theorem pad_cut {n N:Nat} (h:2*n-1≤N) : n≤N ∧ ∀ i j:Nat,j<n→¬i+N-j<n := by
  rw [two_mul] at h
  exact ⟨by omega,fun _ _ _=>by omega⟩
variable [F:Venue]
def predAt (n i j:Nat) := if j≤i then i-j else i+n-j
def cyclic (n:Nat) (h x:Line) : Line := fun i=>S (fun j=>h (predAt n i j)*x j) n
theorem cyc_reindex (n j:Nat) (hj:j<n) (f:Line) :
    S (fun i=>f (predAt n i j)) n=S f n := by
  have g (i:Nat) (hi:i<n) : predAt n i j<n ∧ (predAt n i j+j)%n=i := by
    unfold predAt
    split
    · have t : i-j+j=i := by omega
      rw [t,Nat.mod_eq_of_lt hi]; omega
    · have t : i+n-j+j=i+n := by omega
      rw [t,Nat.add_mod_right,Nat.mod_eq_of_lt hi]; omega
  exact AxisTensor.Port.sum (q:=fun i=>predAt n i j)
    ⟨fun i h=>(g i h).1,fun i hi k hk e=>by rw [←(g i hi).2,e,(g k hk).2]⟩ f
theorem pow_predAt {n:Nat} {u:F.K} (hu:u^n=1) (k i j:Nat) (hj:j<n) :
    u^(k*i)=u^(k*predAt n i j)*u^(k*j) := by
  rw [←pow_add,←Nat.mul_add]
  unfold predAt
  split
  · rw [sub_add_cancel ‹_›]
  rw [show i+n-j+j=i+n by omega,Nat.mul_add,pow_add,Nat.mul_comm k n,powStride u n,hu,one_pow,mul_one]
theorem freq_cyclic {n:Nat} {u:F.K} (hu:u^n=1) (h x:Line) (k:Nat) :
    freq n u (cyclic n h x) k=freq n u h k*freq n u x k := by
  simp only [freq,cyclic,S_lmul]
  rw [S_comm]
  refine S_congr fun j hj=>?_
  rw [S_mul,←cyc_reindex n j hj (fun m=>u^(k*m)*h m*(u^(k*j)*x j))]
  exact S_congr fun i _=>by rw [pow_predAt hu k i j hj,mul_assoc,mul_assoc, mul_left_comm (u^(k*j))]
theorem cyc_formula [Venue.Char0] {u:F.K} {n:Nat} (hu:PrimRoot u n) (x h:Line) {i} (hi:i<n) :
    (Nat.cast n:F.K)⁻¹*freq n u⁻¹ (fun j=>freq n u h j*freq n u x j) i=cyclic n h x i := by
  rw [show (fun j=>freq n u h j*freq n u x j)=freq n u (cyclic n h x) from
    funext fun j=>(freq_cyclic hu.pow_eq_one h x j).symm,freq_inv hu _ i hi]
theorem sum_range_pairs (f:Line) (n:Nat) :
    S f (n+n)=S (fun j=>f (2*j)+f (2*j+1)) n := by
  rw [←mul_two,blocks]
  refine S_congr fun j _=>?_
  rw [next _ 1,next _ 0,start,Nat.mul_comm j,Nat.add_zero,add_comm 0,add_zero]
theorem freq_eo (n:Nat) (u:F.K) (i:Nat) (x:Line) :
    freq (n+n) u x i=freq n (u^2) (fun j=>x (2*j)) i+u^i*freq n (u^2) (fun j=>x (2*j+1)) i := by
  unfold freq
  rw [sum_range_pairs,S_lmul,←S_add]
  exact S_congr fun j _=>by
    rw [Nat.mul_add,Nat.mul_one,pow_add,←powStride,Nat.mul_left_comm i 2,
      mul_comm _ (u^i),mul_assoc (u^i)]
theorem even_prim {n:Nat} {u:F.K} (hu:PrimRoot u (n+n)) : PrimRoot (u^2) n := by
  have q:=hu.pow_of_dvd (i:=2) (by decide) ⟨n,(two_mul n).symm⟩
  rw [←two_mul,Nat.mul_div_cancel_left n (by decide)] at q;exact q
theorem freq_period {n:Nat} {v:F.K} (hv:v^n=1) (y:Line) (i:Nat) :
    freq n v y (n+i)=freq n v y i :=
  S_congr fun j _=>by rw [Nat.add_mul,pow_add,powStride,hv,one_pow,one_mul]
theorem freq_eo' {n:Nat} {u:F.K} (hn:0<n) (hu:PrimRoot u (n+n)) (i:Nat) (x:Line) :
    freq (n+n) u x (n+i)=freq n (u^2) (fun j=>x (2*j)) i-u^i*freq n (u^2) (fun j=>x (2*j+1)) i := by
  have q:=hu.pow_of_dvd (ne_of_gt hn) ⟨2,(mul_two n).symm⟩
  rw [←two_mul,Nat.mul_div_cancel 2 hn] at q
  have h2:=(even_prim hu).pow_eq_one
  rw [freq_eo,freq_period h2,freq_period h2,pow_add,q.eq_neg_one_of_two_right,
    neg_mul,one_mul,neg_mul,sub_eq_add_neg]
theorem range_pad (n N:Nat) (h:n≤N) (x:Line) :
    S (fun i=>if i<n then x i else 0) N=S x n := by
  exact S_prefix x h
def chirp (z:F.K) : Line := fun i=>z^(i*i)
def chirpSeed (n:Nat) (z:F.K) (x:Line) : Line := fun i=>if i<n then chirp z i*x i else 0
def chirpDist (n N i:Nat) := if i<n then i else N-i
def chirpFilter (n N:Nat) (z:F.K) : Line := fun i=>(chirp z (chirpDist n N i))⁻¹
theorem chirp_pair {z:F.K} (hz:z≠0) {n N i j:Nat} (hN:2*n≤N) (hi:i<n) (hj:j<n) :
    chirp z i*chirpFilter n N z (predAt N i j)*chirp z j=(z^2)^(i*j) := by
  let d:=chirpDist n N (predAt N i j)
  have t:i*i+j*j=d*d+2*(i*j) := by
    have s (a b:Nat) : (a+b)*(a+b)+a*a=b*b+2*((a+b)*a) := by
      rw [two_mul,Nat.mul_add,Nat.add_mul,Nat.add_mul]; ac0
    have e:j+d=i ∨ i+d=j := by
      unfold d chirpDist predAt
      split <;> split <;> omega
    rcases e with e|e
    · rw [←e]; exact s _ _
    rw [←e,Nat.add_comm (i*i),Nat.mul_comm i (i+d)]; exact s _ _
  change z^(i*i)*(z^(d*d))⁻¹*z^(j*j)=_
  rw [mul_comm (z^(i*i)),mul_assoc,←pow_add,t,pow_add,powStride z 2,
      ←mul_assoc,inv_mul_cancel (pow_nz hz _),one_mul]
theorem chirp_cyclic (z:F.K) (h:z≠0) (x:Line) {n N:Nat} (hn:2*n≤N) (i:Nat) (hi:i<n) :
    chirp z i*cyclic N (chirpFilter n N z) (chirpSeed n z x) i=freq n (z^2) x i := by
  unfold cyclic freq
  rw [S_lmul,←range_pad n N (le_trans (Nat.le_mul_of_pos_left n (by decide)) hn) (fun j=>(z^2)^(i*j)*x j)]
  refine S_congr fun j _=>?_
  unfold chirpSeed
  split
  next hj=>rw [←chirp_pair h hn hi hj,mul_assoc,mul_assoc]
  next=>rw [mul_zero,mul_zero]
def pointC (n:Nat) (u:F.K) (h x:Line) : Line := fun i=>freq n u h i*freq n u x i
def fetchC (n:Nat) (u:F.K) (h x:Line) : Line := freq n u⁻¹ (pointC n u h x)

end Spectral

open Spectral
namespace AxisTensor
structure CoprimeAxes (r : Axes) (l : Nat) : Prop where
  good : Splits r l
  apart : ∀ i<l, (r i).R118Apart (extent r i)

theorem CoprimeAxes.cut {r : Axes} {l : Nat} (h : CoprimeAxes r l) {i : Nat} (hi : i ≤ l) :
    CoprimeAxes r i := ⟨h.good.cut hi, fun j hj => h.apart j (lt_of_lt_of_le hj hi)⟩

def crtJoin (p r a b : Nat) := (a*r+b*p)%(p*r)

def crtIndex (r : Axes) : Nat → Nat → Nat
  | 0 => fun _ => 0
  | l+1 => fun i =>
    crtJoin (extent r l) (r l) (crtIndex r l (i/r l)) (i%r l)

theorem split_axis {r : Axes} {l : Nat} (h : CoprimeAxes r l) :
    ∀ i < l, r i ∣ extent r l ∧ (r i).R118Apart (extent r l / r i) := by
  induction l with
  | zero=>intro i hi; omega
  | succ l ih=>
    intro i hi
    have c:=h.apart l (lt_succ_self _)
    rcases Nat.lt_or_eq_of_le (le_of_lt_succ hi) with p|rfl
    · obtain ⟨d,g⟩:=ih (h.cut (le_succ l)) i p
      refine ⟨Nat.dvd_mul_right_of_dvd d _,?_⟩
      rw [extent,←Nat.div_mul_right_comm d]
      exact g.mul_right (c.coprime_dvd_right d).symm
    exact ⟨Nat.dvd_mul_left _ _,by
      rw [extent,Nat.mul_div_cancel _ (le_of_succ_le (h.good _ (lt_succ_self _)))]; exact c⟩

theorem crtJoin_inj {p r a b a' b' : Nat} (hc : p.R118Apart r) (ha : a < p) (ha' : a' < p) (hb : b < r)
    (hb' : b' < r) (e : crtJoin p r a b = crtJoin p r a' b') : a = a' ∧ b = b' := by
  have one {p r a b a' b':Nat} (h:p.R118Apart r) (ha:a<p) (ha':a'<p)
      (e:crtJoin p r a b=crtJoin p r a' b') : a=a' := by

    have d {x y:Nat} (e:x%p=y%p):p∣x-y := by
      rw [←div_add_mod x p,←div_add_mod y p,e,Nat.add_sub_add_right,←Nat.mul_sub]
      exact Nat.dvd_mul_right ..
    have t:=congrArg (·%p) e
    simp only [crtJoin,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right p r),Nat.add_mul_mod_self_right] at t
    have u:=d t
    have v:=d t.symm
    rw [←Nat.sub_mul] at u v
    have lt {i j:Nat} (a:i<p) (w:p∣(i-j)*r) := Nat.le_of_sub_eq_zero (Nat.eq_zero_of_dvd_of_lt (h.dvd_of_dvd_mul_right w) (lt_of_le_of_lt (sub_le ..) a))
    exact le_antisymm (lt ha u) (lt ha' v)
  exact ⟨one hc ha ha' e,one hc.symm hb hb' (by
    unfold crtJoin at *
    rw [Nat.mul_comm r p,Nat.add_comm (b*p),Nat.add_comm (b'*p),e])⟩

theorem crtIndex_reloc {r : Axes} {l : Nat} (h : CoprimeAxes r l) :
    Port (extent r l) (extent r l) (crtIndex r l) := by
  induction l with
  | zero=>exact ⟨fun _ _=>one_pos,fun _ a _ b _=>by change _<1 at a b; omega⟩
  | succ l ih=>
    let g:=h.good
    have C:=h.cut (le_succ l)
    have R:=ih C
    have pos:=mul_pos C.good.extent_pos (le_of_succ_le (g l (lt_succ_self _)))
    refine ⟨fun _ _=>mod_lt _ pos,fun i hi j hj e=>?_⟩
    have x:=g.div_lt hi
    have y:=g.div_lt hj
    obtain ⟨a,b⟩:=crtJoin_inj (h.apart l (lt_succ_self _)).symm
      (R.bd _ x) (R.bd _ y) (g.mod_lt i) (g.mod_lt j) e
    exact (div_add_mod i (r l)).symm.trans (by rw [R.inj _ x _ y a,b,div_add_mod])

variable [F:Venue]
def axisRoot (Z : F.K) (N q : Nat) := Z^((N/q)*(N/q))

def powMat (Z : F.K) : IdxMat := fun i j => Z^(i*j)

theorem prim_pow_coprime {ζ : F.K} {k m : Nat} (h : PrimRoot ζ k) (hc : m.R118Apart k) :
    PrimRoot (ζ^m) k := by

  intro j
  rw [←powStride,h,Nat.mul_comm]
  exact ⟨hc.symm.dvd_of_dvd_mul_right,fun d=>Nat.dvd_mul_right_of_dvd d _⟩
theorem axisRoot_primitive {Z : F.K} {r : Axes} {l : Nat} (h : CoprimeAxes r l)
    (hh : Spectral.PrimRoot Z (extent r l)) :
    ∀ i<l, Spectral.PrimRoot (axisRoot Z (extent r l) (r i)) (r i) := fun i hi => by
  obtain ⟨d, c⟩ := split_axis h i hi
  have hE := h.good.extent_pos
  have hri : 0 < r i := le_of_succ_le (h.good i hi)
  have hp : 0 < extent r l / r i := Nat.div_pos (le_of_dvd hE d) hri
  have h1 := hh.pow_of_dvd (ne_of_gt hp) (Nat.div_dvd_of_dvd d)
  rw [Nat.div_div_self d (ne_of_gt hE)] at h1
  unfold axisRoot; rw [powStride]
  exact prim_pow_coprime h1 c.symm

theorem pow_eq_of_mod {z : F.K} {N a b : Nat} (hz : z^N = 1) (h : a % N = b % N) : z^a = z^b := by
  rw [← power_mod hz a, h, power_mod hz]

theorem axisKron_powMat {r : Axes} {E : Nat} {z : F.K} (hz : z^E = 1) : ∀ l Q, E = Q * extent r l →
    (∀ j < l, 0 < r j) → ∀ i k, axisKron r (fun j => powMat (axisRoot z E (r j))) l i k =
      z^(Q*Q*(crtIndex r l i * crtIndex r l k)) := by
  intro l Q hE hp i k
  induction l generalizing Q i k with
  | zero=>simp [axisKron,crtIndex,pow_zero]
  | succ l ih=>
    simp only [axisKron,crtIndex]
    have e:E=Q * extent r l * r l:=by simpa only [extent,←Nat.mul_assoc] using hE
    rw [ih (Q*r l) (by rw [e];ac0) (fun j hj=>hp j (by omega))]
    simp only [powMat,axisRoot,crtJoin,show E/r l=Q*extent r l by
      rw [e,Nat.mul_div_cancel _ (hp l (Nat.lt_succ_self l))],←powStride,←pow_add]
    generalize crtIndex r l (i/r l)=a, crtIndex r l (k/r l)=b
    generalize i%r l=c, k%r l=f
    generalize extent r l=P at e ⊢
    generalize r l=R at e ⊢
    have h:(z^(Q*Q))^(P*R)=1:=by rw [←powStride,show Q*Q*(P*R)=E*Q by rw [e];ac0,powStride,hz,one_pow]
    have g (x y:Nat):z^(Q*Q*(x%(P*R)*(y%(P*R))))=z^(Q*Q*(x*y)):=by
      simp only [powStride z (Q*Q)]
      exact pow_eq_of_mod h (Nat.mul_mod ..).symm
    rw [g,show Q*Q*((a*R+c*P)*(b*R+f*P))=Q*R*(Q*R)*(a*b)+Q*P*(Q*P)*(c*f)+E*(Q*(a*f+b*c)) by
      rw [e]; simp only [Nat.add_mul,Nat.mul_add]; ac0,pow_add z _ (E*_),powStride z E,hz,one_pow,mul_one]
theorem crt_freq {r : Axes} {l : Nat} {z : F.K} (h : CoprimeAxes r l)
    (hh : Spectral.PrimRoot z (extent r l)) (x : Line) (i : Nat) (_hi : i<extent r l) :
    idxApply (extent r l) (axisKron r (fun i => powMat (axisRoot z (extent r l) (r i))) l)
      (fun j => x (crtIndex r l j)) i =
    freq (extent r l) z x (crtIndex r l i) := by
  simp only [idxApply, axisKron_powMat hh.pow_eq_one l 1 (Nat.one_mul _).symm fun j hj => le_of_succ_le (h.good j hj), Nat.one_mul]
  exact (crtIndex_reloc h).sum (fun m => z^(crtIndex r l i * m) * x m)

end AxisTensor
variable [F:Venue]

namespace ReelKit
theorem freq_inverse_flip {n:Nat} {w:F.K} (hw:PrimRoot w n) (x:Line)
    (k:Nat) (hk:k<n) : freq n w⁻¹ x (negFiberIndex n k)=freq n w x k := by
  unfold freq
  refine S_congr fun j _=>congrArg (·*x j) ?_
  by_cases h:k=0
  · simp [negFiberIndex,h,pow_zero]
  rw [negFiberIndex,ite_eq_right h,invPower]
  symm
  apply Lean.Grind.Field.eq_inv_of_mul_eq_one
  rw [mul_comm,←pow_add,←Nat.add_mul,sub_add_cancel (le_of_lt hk),powStride,hw.pow_eq_one,one_pow]
theorem freq_add' (n:Nat) (u:F.K) (a b:Line) (i:Nat) :
    freq n u (fun m=>a m+b m) i=freq n u a i+freq n u b i := by
  simp only [freq,left_distrib,S_add]
theorem freq_const_mul (n:Nat) (w c:F.K) (x:Line) (i:Nat) :
    freq n w (fun j=>c*x j) i=c*freq n w x i := by
  rw [freq,freq,S_lmul]
  exact S_congr fun _ _=>mul_left_comm ..
end ReelKit
namespace AxisTensor
structure BatchAxisData (s n d:Nat) (r z:F.K) : Prop where
  size : n≤s
  lower : 2*n≤2^d
  upper : 2^d≤4*s
  root : PrimRoot r (2^d)
  chirp_ne : z≠0
  chirp_root : PrimRoot (z^2) n
end AxisTensor

section
class Quarter where
  I : F.K
  sq : I*I= -1
open Quarter
variable [Quarter]
instance phaseButterfly : ReelKit.Butterfly := ⟨fun _=>one_mul _⟩
end

section
class PhaseLaw [Quarter] where
  knot : Nat→F.K
  knot_primitive : ∀n,0<n→Spectral.PrimRoot (knot n) n
  knot_four : knot 4=Quarter.I
  knot_factor : ∀{n m:Nat},0<n→m∣n→(knot n)^(n/m)=knot m
export PhaseLaw (knot knot_primitive knot_four knot_factor)
namespace Spectral
variable [Quarter] [PhaseLaw]
def signedRoot (r:Bool) (n:Nat) : F.K := bif r then (knot n)⁻¹ else knot n
theorem primitive_pr (n:Nat) (hn:0<n) (r:Bool) : PrimRoot (signedRoot r n) n := by
  cases r
  · exact knot_primitive n hn
  · exact (knot_primitive n hn).inv
theorem signedRoot_sq (n:Nat) (hn:0<n) (r:Bool) : signedRoot r (2*n)^2=signedRoot r n := by
  have e : knot (2*n)^2=knot n := by
    simpa [Nat.mul_div_cancel _ hn] using knot_factor (n:=2*n) (m:=n) (mul_pos (by decide) hn) (Nat.dvd_mul_left n 2)
  cases r
  · exact e
  · exact (invPower _ _).trans (congrArg _ e)
theorem bluestein_freq [Venue.Char0] (n N:Nat) (hn:0<n) (hh:2*n≤N) (ret:Bool) (x:Line)
    (i:Nat) (hi:i<n) :
    let z:=signedRoot ret (2*n)
    chirp z i*((Nat.cast N:F.K)⁻¹*fetchC N (signedRoot false N) (chirpFilter n N z) (chirpSeed n z x) i)
      =freq n (signedRoot ret n) x i := by
  dsimp only
  have h2:=mul_pos (show 0<2 by decide) hn
  have hz:=(primitive_pr (2*n) h2 ret).ne_zero (ne_of_gt h2)
  have conv:=cyc_formula (primitive_pr N (lt_of_lt_of_le h2 hh) false) (chirpSeed n (signedRoot ret (2*n)) x)
    (chirpFilter n N (signedRoot ret (2*n))) (i:=i) (lt_of_lt_of_le hi (le_trans (Nat.le_mul_of_pos_left _ (by decide)) hh))
  rw [←signedRoot_sq n hn ret,←chirp_cyclic _ hz x hh i hi,←conv]
  rfl
end Spectral
end

namespace ReelKit
open Quarter Reel Stroke
variable [Quarter]
private theorem shear_calc [Venue.Char0] (z a x y t:F.K) :
    let b:=I*t+z;let d:=b*t;let g:=b+I*t
    let u:=g*x+2*d*y
    let v:=g*x-2*d*y
    let r:=(b+t)*u+(b-t)*v
    let s:=(b+t)*u-(b-t)*v
    d*g≠0 → d*((b+t)*(b-t))≠0 →
      (a*(2*2*(d*g))⁻¹*(t*r+b*s),
       -(a*(2*2*(d*((b+t)*(b-t))))⁻¹)*(t*r-b*s))=(a*(x+z*y),a*y) := by
  intro b d g u v r s p q
  have cut (c x:F.K) (h:c≠0):a*c⁻¹*(c*x)=a*x:=by rw [←mul_assoc,mul_assoc a,inv_mul_cancel h,mul_one]
  have mix (c e p q:F.K):(c+e)*(p+q)+(c-e)*(p-q)=2*(c*p+e*q):=by
    have lin (a b:F.K):a*(p+q)+b*(p-q)=(a+b)*p+(a-b)*q:=by
      simp only [sub_eq_add_neg,left_distrib,right_distrib,mul_neg,neg_mul]
      ac0
    rw [lin,sub_eq_add_neg c e,rotate,addNeg,add_zero,spread,diagonal,plus_zero,
      sub_eq_add_neg e (-e),opp,←twomul,←twomul,left_distrib,mul_assoc,mul_assoc]
  have r0:r=2*(b*(g*x)+t*(2*d*y)):=mix ..
  have s0:s=2*(t*(g*x)+b*(2*d*y)):=by
    rw [←mix,add_comm t b,←oppminus b t,neg_mul,←sub_eq_add_neg]
  have hi:(I*t)*(I*t)= -(t*t):=by
    rw [mul_assoc,mul_left_comm t I,←mul_assoc,Quarter.sq,neg_mul,one_mul]
  have hbg:b*b+t*t=z*g:=by
    have e:b-I*t=z:=(apart (add_comm z (I*t))).symm
    rw [←e,show g=b+I*t from rfl,diff_prod,hi,sub_eq_add_neg,opp]
  have s1:t*r+b*s=2*2*(d*g)*(x+z*y):=by
    rw [r0,s0,mul_left_comm t 2,mul_left_comm b 2,←left_distrib 2,
      left_distrib t,left_distrib b,rotate,mul_left_comm t b,←twomul,
      ←mul_assoc t t,←mul_assoc b b,←right_distrib,add_comm (t*t),hbg]
    dsimp only [d]
    simp only [left_distrib]
    ac0
  have s2:t*r-b*s= -(2*2*(d*((b+t)*(b-t)))*y):=by
    rw [r0,s0,mul_comm (b+t) (b-t),diff_prod]
    rw [mul_left_comm t 2,mul_left_comm b 2,←mminus 2,left_distrib t,left_distrib b,
      spread,mul_left_comm t b,diagonal,plus_zero,←mul_assoc t t,←mul_assoc b b,
      ←mul_comm (2*d*y) (t*t),←mul_comm (2*d*y) (b*b),←mminus,←oppminus,mul_neg,mul_neg]
    congr 1 <;> ac0
  have nz:=nonz two_ne_zero two_ne_zero
  rw [s1,s2,neg_mul,mul_neg,opp,cut _ _ (nonz nz p),cut _ _ (nonz nz q)]
namespace FourierReel

def wing (p w : Nat) (u : F.K) :=
  gate p p false true (fun _=>(1:F.K)) (fun i=>(u^w)^(i/w))
def ink (d:Nat) (u:F.K):=gloss d (fun _ _=>1) (fun w i=>(u^w)^(i/w))
def fft (d:Nat) (u:F.K) (x:Line):=reach (sweep d) (ink d u) x d
omit [Quarter] in
theorem rows {d : Nat} {u : F.K} (x : Line) {s w k b : Nat} (hs : s≤d)
    (e : w=2^(d-s)) (hu : PrimRoot (u^w) (2^s)) (hk : k<2^s) (hb : b<w) :
    reach (sweep d) (ink d u) x s (k*w+b) =
      freq (2^s) (u^w) (fun j=>x (j*w+b)) k := by
  induction s generalizing w k b with
  | zero =>
    obtain rfl:=Nat.lt_one_iff.mp hk
    simp [reach,freq,next,start,pow_zero,one_mul,add_comm (0:F.K),add_zero]
  | succ s ih =>
    let p:=2^(d-1)
    have ep:p=2^s*w:=by unfold p; rw [e,←Nat.pow_add]; congr 1; omega
    have ws:w+w=2^(d-s):=by rw [←mul_two,e,←Nat.pow_succ]; congr 1; omega
    rw [Nat.pow_succ,mul_two] at hu hk ⊢
    let Y j := reach (sweep d) (ink d u) x s (if j<p+p then route p w j else j)
    rw [show reach (sweep d) (ink d u) x (s+1)=(wing p w u) Y by subst w; rfl]
    have pair (l:Nat) (h:l<2^s) :
        (wing p w u) Y (l*w+b)=freq (2^s+2^s) (u^w) (fun j=>x (j*w+b)) l ∧
        (wing p w u) Y (p+(l*w+b))=freq (2^s+2^s) (u^w) (fun j=>x (j*w+b)) (2^s+l) := by
      have t:l*w+b<p:=ep.symm ▸ DigitArith.lt_join h hb
      have g (j:Nat) (hj:j<w+w) := ih (le_of_succ_le hs) ws
        (by rw [pow_add,←pow_two]; exact even_prim hu) h hj
      have e : Y (l*w+b)=freq (2^s) ((u^w)^2) (fun j=>x (2*j*w+b)) l := by
        simpa only [Y,route,ite_eq_left (by omega:l*w+b<p+p),ite_eq_left t,
          DigitArith.div_join hb,DigitArith.mod_join hb,Nat.add_zero,pow_add,pow_two,
          Nat.mul_add,two_mul,Nat.add_mul] using g b (by omega)
      have o : Y (p+(l*w+b))=freq (2^s) ((u^w)^2) (fun j=>x ((2*j+1)*w+b)) l := by
        simpa only [Y,route,ite_eq_left (by omega:p+(l*w+b)<p+p),
          ite_eq_right (by omega:¬p+(l*w+b)<p),Nat.add_sub_cancel_left,
          DigitArith.div_join hb,DigitArith.mod_join hb,Nat.add_assoc,Nat.add_comm b w,
          pow_add,pow_two,Nat.mul_add,two_mul,Nat.add_mul,Nat.one_mul] using g (w+b) (by omega)
      have q:=gate_read (le_refl p) false true (fun _=>(1:F.K)) (fun i=>(u^w)^(i/w)) Y t
      simp [rail,mix,t,DigitArith.div_join hb,one_mul] at q
      unfold wing
      rw [q.1,q.2,freq_eo' (Nat.two_pow_pos _) hu,freq_eo,e,o]
      exact ⟨rfl,rfl⟩
    by_cases c:k<2^s
    · exact (pair k c).1
    obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le (le_of_not_lt c)
    rw [Nat.add_mul,←ep,Nat.add_assoc]
    exact (pair l (by omega)).2
omit [Quarter] in
theorem fft_correct {d : Nat} {u : F.K} (hu : PrimRoot u (2^d)) (x : Line) {i : Nat} (hi : i < 2^d) :
    fft d u x i = freq (2^d) u x i := by
  simpa [fft,pow_one] using rows (d:=d) (u:=u) x (le_refl _) (w:=1) (by simp) (by simpa [pow_one]) hi one_pos
end FourierReel

class Dual where
  bar : F.K→F.K
  norm : ∀{n:Nat} {u:F.K},0<n→u^n=1→bar u=u⁻¹
  sound : ∀ z:F.K,let t:=1+z*bar z; let b:=I*t+z; let x:=b*t
    x*(b+I*t)≠0 ∧ x*((b+t)*(b-t))≠0
variable [Dual]
def shearT (z:F.K) := 1+z*Dual.bar z
def shearB (z:F.K) := I*shearT z+z
theorem shear_factors_ne (z:F.K) :
    let b:=shearB z;let t:=shearT z;let x:=b*t
    x*(b+I*t)≠0 ∧ x*((b+t)*(b-t))≠0 := Dual.sound z
def side (o:Bool) (x:F.K):=if o then -x else x
omit [Quarter] [Dual] in
private theorem face (o:Bool) (x y:F.K):
    mix o true (side o x) y=x+y ∧ mix (!o) true y (side o x)=side o (x-y) ∧
    side o (x*side o y)=x*y ∧ side o x*y=side o (x*y) := by
  cases o <;>simp [side,mix,sub_eq_add_neg,neg_plus,opp,neg_mul,mul_neg,add_comm]
def addScaledReel (m n:Nat) (o:Bool) (f:Line) (a:Line):Line→Line:=
  let b i:=shearB (f i)
  let t i:=shearT (f i)
  let x i:=b i*t i
  let g i:=b i+I*t i
  let p j y:=(gate m n o true (fun i=>side o (j i)) y)
  (gate m n o false (fun i=>a i*(2*2*(x i*g i))⁻¹)
      (fun i=>side o (-(a i*(2*2*(x i*((b i+t i)*(b i-t i))))⁻¹)))) ∘
    p t (fun i=>side o (b i)) ∘
    p (fun i=>b i+t i) (fun i=>side o (b i-t i)) ∘ p g (fun i=>2*x i)
variable {m n k : Nat}
theorem gain_read [Venue.Char0] (fit:n≤m) (o:Bool) (f a x:Line) (hk:k<m) :
    let y:=(addScaledReel m n o f a) x
    let u:=rail m o x k
    let v:=rail m (!o) x k
    (rail m o y k=if k<n then a k*(u+f k*v) else u) ∧
    (rail m (!o) y k=if k<n then a k*v else v) := by
  have H (r f g x):=gate_read fit o r f g x hk
  by_cases b:k<n <;> simp only [addScaledReel,Function.comp_apply,(H ..).1,(H ..).2,b,show ∀u v:F.K,mix o false u v=u from fun _ _=>rfl,show ∀u v:F.K,mix (!o) false u v=u from fun _ _=>rfl,↓reduceIte,and_self]
  simp only [face]
  obtain ⟨p,q⟩:=shear_factors_ne (f k)
  exact Prod.mk.inj (shear_calc (f k) (a k) (rail m o x k) (rail m (!o) x k) (shearT (f k)) p q)

end ReelKit

namespace RAM.Bench
def padLine (n:Nat) (x:Line) : Line := fun j=>if j<n then x j else 0
theorem freq_mul (n:Nat) (u c:F.K) (f g:Line) (i:Nat) :
    freq n u (fun j=>c*(f j*g j)) i=c*freq n u (fun j=>g j*f j) i := by
  rw [freq,freq,S_lmul];exact S_congr fun j _=>by rw [mul_left_comm,mul_comm (f j)]
theorem freq_pad_sum [Quarter] [PhaseLaw] [Venue.Char0] {n N:Nat} (hN:2*n-1≤N) (x y:Line)
    (k:Nat) (hk:k<N) :
    freq N (signedRoot true N) (fun j=>(Nat.cast N:F.K)⁻¹*
      (freq N (signedRoot false N) (padLine n x) j*freq N (signedRoot false N) (padLine n y) j)) k=
    S (fun r=>S (fun s=>if r+s=k then x r*y s else 0) n) n := by
  have cut:=pad_cut hN
  refine ((freq_mul ..).trans (cyc_formula (primitive_pr _ (Nat.zero_lt_of_lt hk) false) _ _ hk)).trans ?_
  rw [cyclic,←range_pad n N cut.1]
  refine S_congr fun r _=>?_
  by_cases p:r<n
  · by_cases h:r≤k
    · simp only [p,h,S_antidiag,padLine,predAt,true_and,↓reduceIte]
      split <;> simp [mul_comm,mul_zero]
    simp [p,h,S_antidiag,padLine,predAt,cut.2 k r p,zero_mul]
  simp [padLine,p,mul_zero]
end RAM.Bench

namespace ReelKit
open Dual
variable [Quarter] [Dual]
class Reflect : Prop where
  plus : ∀x y:F.K,bar (x+y)=bar x+bar y
  times : ∀x y:F.K,bar (x*y)=bar x*bar y
namespace Dual
@[simp] theorem bar_one : bar 1=1 := by rw [norm (n:=1) (by decide) (one_pow _),inv_one]
variable [Reflect]
@[simp] theorem bar_mul (x y:F.K) : bar (x*y)=bar x*bar y := Reflect.times _ _
@[simp] theorem bar_add (x y:F.K) : bar (x+y)=bar x+bar y := Reflect.plus _ _
@[simp] theorem bar_zero : bar 0=0 := by
  have h:=bar_add 0 0;rw [add_zero] at h
  exact plus_cancel (h.symm.trans (add_zero _).symm)
@[simp] theorem bar_neg (z:F.K) : bar (-z)= -bar z := by
  have h:=bar_add z (-z);rw [addNeg,bar_zero] at h
  exact eq_negative h.symm
@[simp] theorem bar_inv (z:F.K) : bar z⁻¹=(bar z)⁻¹ := by
  by_cases h:z=0
  · rw [h,inv_zero,bar_zero,inv_zero]
  apply Lean.Grind.Field.eq_inv_of_mul_eq_one
  rw [←bar_mul,inv_mul_cancel h,bar_one]
@[simp] theorem bar_pow (z:F.K) (n:Nat) : bar (z^n)=bar z^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,bar_one]
  | succ n h => rw [pow_succ,bar_mul,h,pow_succ]
@[simp] theorem bar_cast (n:Nat) : bar (Nat.cast n)=Nat.cast n := by
  induction n with
  | zero => rw [natCast_zero,bar_zero]
  | succ n h => rw [natCast_succ,bar_add,h,bar_one]
end Dual
end ReelKit
namespace RAM.Bench
open Ty Spectral
universe U
variable {ι:Type U} {m:Bool} {b:Bench m ι} {n k:ι→Nat}
theorem square_pow {z : ι→F.K} {u : ι→Nat}
    (g : b.Now (a sc) fun i => tablePow (z i) (k i)) (hk : b.FreeWord n)
    (hn : ∀ i,0<n i ∧ n i≤2^k i) (hz : ∀ i, z i^n i=1) (hu : b.FreeWord u) :
    b.Now sc fun i => chirp (z i) (u i) := by
  apply (pick_all (n := fun i => 2 ^ k i) (t := sc)
    (fun i j => z i ^ j) g ((hu.mul hu).residue hk)).congr
  intro i
  rw [ite_eq_left (Nat.lt_of_lt_of_le (Nat.mod_lt (u i * u i) (hn i).1) (hn i).2)]
  exact power_mod (hz i) _

end RAM.Bench
open ReelKit
namespace RAM
open Ty AxisTensor PowBlock
universe U V
namespace Bench
variable {cl : Paint} {m : Bool} {ι : Type U} {b : Bench m ι}

abbrev Tables (b : Bench m ι) (W : ι → Nat) (cl : Paint) (N : ι → Nat) (v : ι → Line) : Prop :=
  b.Moves W (a (c cl)) (fun i => Tape.tab (N i) (v i))

def RateTableEngine (b : Bench m ι) (rate : ι → Nat → Nat) : Prop :=
  (∀ i k, 0 < rate i k) ∧ ∀ {κ : Type U} {q : Bench m κ} {f : κ → ι}, q.FreeReads b f →
    ∀ {cl : Paint} {k l n : κ → Nat} {y : κ → Line},
      (∀ i, n i = 2^k i) → (∀ i, k i ≤ l i) → q.FreeWord n → q.FreeWord k →
      ((q.scan n).Now (c cl) fun d=>y d.i d.j) →
      q.Tables (fun i => n i * rate (f i) (l i)) cl n
        (fun i => blockRipple (k i) (y i))

theorem RateTableEngine.transfer {rate : ι → Nat → Nat} {κ : Type U} {q : Bench m κ} {f : κ → ι}
    (engine : b.RateTableEngine rate) (read : q.FreeReads b f) :
    q.RateTableEngine (fun i => rate (f i)) :=
  ⟨fun i => engine.1 (f i), fun access => engine.2 (access.next read)⟩

end Bench
namespace Bench
variable {cl : Paint} {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {rt : ι → Nat → Nat}
variable {l d : ι → Nat} {r : ι → Axes} {x : ι → Line}
abbrev FrameTy (cl:Paint):=p (a (p w w)) (a (a (c cl)))
end Bench
end RAM
end OAI.PowerSaving
namespace OAI.PowerSaving.ReelKit.Dual
open RAM Venue
variable [v:Venue] [Quarter] [Dual] [Reflect]
theorem bar_S (f:Nat→v.K) (n:Nat) : bar (S f n)=S (fun i=>bar (f i)) n := by
  induction n with
  | zero => rw [start,start,bar_zero]
  | succ n ih => rw [next,next,bar_add,ih]
end OAI.PowerSaving.ReelKit.Dual

namespace OAI.PowerSaving.RAM.Bench
open ReelKit ReelKit.Stroke ReelKit.Reel Spectral Ty Quarter Dual Venue
universe U V
variable [v:Venue]
variable {m : Bool} {ι : Type U} {κ : Type V} {b : Bench m ι} {q : Bench m κ}
variable {ν : Type U} {c : Bench m ι} {d : Bench m ν} {x y : ι → Nat} {F G : ι → Line}
namespace LineComputes
theorem congr (h : c.LineComputes F) (e : ∀ k i, F k i = G k i) : c.LineComputes G := fun _ _ _ _ hf hj => (h _ _ _ _ hf hj).congr fun _ => e _ _
theorem const {z : ι → v.K} (h : c.Computes sc z) : c.LineComputes fun k _ => z k := fun _ _ _ _ hf _ => pull hf h
theorem nat (n:Nat) : c.LineComputes fun _ _=>(Nat.cast n:v.K) := fun _ _ _ _ _ _=>⟨0, Can.natC n⟩
theorem on (h : c.LineComputes F) {f : ν → ι} (hf : d.PolyReads c f) : d.LineComputes fun k => F (f k) := fun _ _ _ _ hg => h _ _ _ _ (hg.next hf)
theorem mul : c.LineComputes F → c.LineComputes G → c.LineComputes fun k i => F k i * G k i :=
  fun h g _ _ _ _ hf hj => Can.mul (h _ _ _ _ hf hj) (g _ _ _ _ hf hj)
theorem inv (h : c.LineComputes F) (nz : ∀ k i, F k i ≠ 0) : c.LineComputes fun k i => (F k i)⁻¹ := fun _ _ _ _ hf hj => (h _ _ _ _ hf hj).inv fun _ => nz _ _
end LineComputes
theorem polyTable {D:ι→Nat} {Z:ι→v.K}
    (d:c.PolyWord D) (w:Small c.size fun i=>2^D i) (z:c.Computes sc Z) :
    c.Computes (a sc) fun i=>tablePow (Z i) (D i) :=
  (d.dry.pair z).pipe (PolyCan.of_can (powTable_moves
    (b:=⟨c.size,p Ty.w sc,fun i=>(D i,Z i)⟩) ⟨.first,d.small⟩ w Can.second) w)
variable [Quarter]
abbrev HasIConst (c : Bench m ι) := c.LineComputes fun _ _ => I

def RootData (c:Bench m ι) (D:ι→Nat) (z:ι→v.K):Prop:=
  c.PolyWord D ∧ c.PolyWord (fun i=>2^D i) ∧ (c.LineComputes fun i j=>z i^j) ∧ ∀i,z i≠0
end OAI.PowerSaving.RAM.Bench
namespace OAI.PowerSaving.Modulus
open AxisTensor
def axisBudget (n:Nat) := (2*n).log2+1
theorem logAbove (a:Nat) : a<2^(a.log2+1) := Nat.lt_log2_self
theorem axisBudget_above (n:Nat) : 2*n<2^axisBudget n := logAbove _
theorem axisBudget_pow (n:Nat) (hn:0<n) : 2^axisBudget n≤4*n := by
  unfold axisBudget
  rw [Nat.pow_succ,Nat.mul_comm _ 2,show 4*n=2*(2*n) from Nat.mul_assoc 2 2 n]
  exact mul_le_mul_left _ (Nat.log2_self_le (ne_of_gt (mul_pos (by decide) hn)))
theorem axisBudget_le (n:Nat) (hn:0<n) : axisBudget n≤4*n :=
  le_trans (le_of_lt Nat.lt_two_pow_self) (axisBudget_pow n hn)
structure PrimeList where
  l : Nat
  q : Axes
  vol : Nat

namespace PrimeList

def empty : PrimeList := .mk 0 (fun _ => 0) 1

def pushQ (x : PrimeList) (p : Nat) : PrimeList :=
  .mk (x.l + 1) (fun i => if i = x.l then p else x.q i) (x.vol * p)

structure Square (x : PrimeList) : Prop where
  agrees : x.vol=extent x.q x.l
  isles : CoprimeAxes x.q x.l

variable {x : PrimeList}

theorem extent_congr {r r' : Axes} {l : Nat} (h : ∀ i < l, r i = r' i) : extent r l = extent r' l :=
  le_antisymm (extent_mono_axes _ fun i hi => le_of_eq (h i hi)) (extent_mono_axes _ fun i hi => le_of_eq (h i hi).symm)

theorem Square.pos (h:x.Square) : 0<x.vol := h.agrees.symm ▸ h.isles.good.extent_pos
theorem Square.push (h : x.Square) {p : Nat} (hp : 2 ≤ p) (hc : p.R118Apart x.vol) :
    (x.pushQ p).Square := by
  have e {j:Nat}(h:j≤x.l):extent (x.pushQ p).q j=extent x.q j:=
    extent_congr fun _ ht=>ite_eq_right (ne_of_lt (lt_of_lt_of_le ht h))
  refine ⟨?_,⟨?_,?_⟩⟩
  · change _=extent (x.pushQ p).q x.l*(if x.l=x.l then p else _)
    rw [e (le_refl _),←h.agrees,ite_eq_left rfl]; rfl
  · intro i hi
    change 2≤if i=x.l then p else _
    split
    · exact hp
    exact h.isles.good _ (by change i<x.l+1 at hi; omega)
  · intro i hi
    have hi':i≤x.l:=le_of_lt_succ hi
    rw [e hi']
    change (if i=x.l then p else _).R118Apart _
    split
    · subst i; exact h.agrees ▸ hc
    exact h.isles.apart _ (by omega)

end PrimeList
open PrimeList

def height (n:Nat) := 2*(if axisBudget n<100 then 100 else axisBudget n)
def deck (n:Nat) : Nat→PrimeList
  | 0=>empty
  | i+1=>
    let x:=deck n i
    let p:=i*2+1
    if LargePrime (axisBudget n) p ∧ x.vol*p≤2*n then x.pushQ p else x

structure DeckAt (n j:Nat) (x:PrimeList) : Prop where
  square : x.Square
  odd : x.vol%2=1
  top : x.vol≤2*n
  vars : ∀i<x.l,axisBudget n≤x.q i ∧ x.q i<j*2+1
  more : ∀p,j*2<p→Supply.Bare p→p.R118Apart x.vol
  seen : x.l≤j
  hit : x.vol*(j*2+1)≤2*n→∀i<j,LargePrime (axisBudget n) (i*2+1)→i*2+1∣x.vol

theorem deck_at {n:Nat} (hn:0<n) (j:Nat) : DeckAt n j (deck n j) := by
  induction j with
  | zero =>
    exact ⟨⟨rfl,fun _ h=>absurd h (not_lt_zero _),fun _ h=>absurd h (not_lt_zero _)⟩,
      rfl,mul_pos (by decide) hn,fun _ h=>absurd h (not_lt_zero _),fun q _ _=>q.r118Apart_one_right,
      zero_le _,fun _ _ h=>absurd h (not_lt_zero _)⟩
  | succ j ih =>
    rw [deck]
    generalize deck n j=x at ih
    split <;> rename_i hc
    · obtain ⟨⟨a,d,r⟩,l⟩:=hc
      have t:=le_of_succ_le d
      refine ⟨ih.square.push t (ih.more _ (lt_succ_self _) ⟨t,r⟩),?_,l,?_,?_,
        Nat.succ_le_succ ih.seen,?_⟩
      · change x.vol*(j*2+1)%2=1;rw [Nat.mul_mod,ih.odd];simp [Nat.add_mod]
      · intro i hi
        change axisBudget n≤(if i=x.l then _ else x.q i) ∧ (if i=x.l then _ else x.q i)<_
        split
        · exact ⟨a,by omega⟩
        next e=>
          have u:=ih.vars i (lt_of_le_of_ne (le_of_lt_succ hi) e)
          exact ⟨u.1,by omega⟩
      · intro p hp v
        exact (ih.more p (by omega) v).mul_right (Supply.cop v fun e=>
          Nat.not_le_of_gt (by omega:j*2+1<p) (le_of_dvd (succ_pos _) e))
      · intro _ i h s
        rcases Nat.lt_or_eq_of_le (le_of_lt_succ h) with h|rfl
        · exact Nat.dvd_trans (ih.hit l i h s) (Nat.dvd_mul_right ..)
        exact Nat.dvd_mul_left ..
    refine ⟨ih.square,ih.odd,ih.top,fun i h=>⟨(ih.vars i h).1,by have :=(ih.vars i h).2;omega⟩,
      fun p e=>ih.more p (by omega),Nat.le_succ_of_le ih.seen,?_⟩
    intro e i h s
    have l:=le_trans (mul_le_mul_left _ (show j*2+1≤(j+1)*2+1 by omega)) e
    rcases Nat.lt_or_eq_of_le (le_of_lt_succ h) with h|rfl
    · exact ih.hit l i h s
    exact (hc ⟨s,l⟩).elim

def largeOddPart (n:Nat):=deck n (height n)
def tailPower (n:Nat):=2^(((2*n-1)/(largeOddPart n).vol).log2+1)
def largeModulusAxes (n:Nat):=(largeOddPart n).pushQ (if 0<n then tailPower n else 1)
def largeAxisLogBound (n:Nat):=((axisBudget n+2)^2).log2+13
def batchOrder (n:Nat):=largeAxisLogBound n+2
theorem batchOrder_bound (n:Nat) : 2^batchOrder n≤32768*(axisBudget n+2)^2 := by
  rw [batchOrder,largeAxisLogBound,Nat.add_assoc,Nat.pow_add,Nat.mul_comm]
  exact mul_le_mul_left _ (Nat.log2_self_le (ne_of_gt (Nat.pow_pos (succ_pos _))))

structure AxesSpec (n cap:Nat) (x:PrimeList) : Prop where
  square : x.Square
  lower : 2*n≤x.vol
  upper : x.vol<4*n
  count : x.l≤axisBudget n
  sizes : ∀i<x.l,x.q i≤cap
structure DeckSpec (n:Nat) : Prop extends AxesSpec n (2^largeAxisLogBound n) (largeModulusAxes n) where
  seats : (axisBudget n)^(largeOddPart n).l≤2*n
  broad : ∀i<(largeOddPart n).l,axisBudget n≤(largeModulusAxes n).q i
  last : tailPower n≤2^largeAxisLogBound n
  tight : ∀i<(largeModulusAxes n).l,(largeModulusAxes n).q i≤2*(height n*2+1)


theorem PrimeList.Square.complete {x:PrimeList} {n bound:Nat} (sq:x.Square) (parity:x.vol%2=1)
    (hn:0<n) (lo:x.vol<2*n) (stop:2*n<x.vol*bound) :
    let t:=2^((2*n-1)/x.vol).log2.succ
    (x.pushQ t).Square ∧ 2*n≤x.vol*t ∧ x.vol*t<4*n ∧ t≤2*bound:=by
  let r:=(2*n-1)/x.vol
  have z:=mul_pos (by decide:0<2) hn
  have p:r≠0:=ne_of_gt (Nat.div_pos (Nat.le_pred_of_lt lo) sq.pos)
  have low {s:Nat}:x.vol*s<2*n ↔ s≤r:=by
    rw [Nat.mul_comm,←Nat.le_sub_one_iff_lt z,←Nat.le_div_iff_mul_le sq.pos]
  obtain ⟨a,b⟩:=(Nat.log2_eq_iff p).1 rfl
  have near:=low.2 a
  have done:2*n≤x.vol*2^((2*n-1)/x.vol).log2.succ:=Nat.le_of_not_gt fun h=>Nat.not_le_of_gt b (low.1 h)
  have top:x.vol*2^((2*n-1)/x.vol).log2.succ<4*n:=by
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2,show 4*n=2*(2*n) from Nat.mul_assoc 2 2 n]
    exact Nat.mul_lt_mul_of_pos_left near (by decide)
  have last:2^((2*n-1)/x.vol).log2.succ≤2*(bound):=by
    apply Nat.le_of_mul_le_mul_left _ sq.pos
    rw [Nat.mul_left_comm x.vol 2,Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm _ 2]
    exact mul_le_mul_left _ (le_of_lt (Nat.lt_trans near stop))
  have odd : Nat.R118Apart 2 x.vol:=by unfold Nat.R118Apart;rw [Nat.gcd_rec,parity];rfl
  exact ⟨sq.push (Nat.le_pow (succ_pos _)) (odd.pow_left _),done,top,last⟩

theorem largeAxes_logSpec (n:Nat) (hn:0<n) : DeckSpec n := by
  let x:=largeOddPart n
  let B:=axisBudget n
  let k:=if B<100 then 100 else B
  have spec:DeckAt n (height n) x:=deck_at hn _
  have g:100≤k ∧ B≤k:=by unfold k;split <;>omega
  have stop:2*n<x.vol*(height n*2+1):=by
    apply lt_of_not_ge;intro u
    apply Nat.not_lt_of_ge (le_trans spec.top (le_trans (le_of_lt (axisBudget_above n))
      (Nat.pow_le_pow_right (by decide) g.2)))
    apply Supply.dense g.1 g.2 spec.square.pos
    intro p h s
    have e:p%2≠0:=fun z=>s.2.2 ⟨⟨2,s.2.1⟩,lt_succ_self 1,z⟩
    have t:=spec.hit u (p/2) (show p/2<2*k by omega)
    rw [show p/2*2+1=p by omega] at t
    exact t s
  have cut:2*(height n*2+1)≤2^largeAxisLogBound n:=by
    have e (t:Nat):t+13=t+1+12:=by omega
    rw [largeAxisLogBound,e,Nat.pow_add]
    change 2*(2*k*2+1)≤_
    have h:=logAbove ((axisBudget n+2)^2)
    have v:=Nat.le_mul_self (axisBudget n+2)
    rw [←Nat.pow_two] at v
    unfold k B;split <;>omega
  have lo:x.vol<2*n:=lt_of_le_of_ne spec.top fun e=>by
    have h:=spec.odd;rw [e,Nat.mul_mod_right] at h;exact Nat.noConfusion h
  have z:=mul_pos (by decide:0<2) hn
  obtain ⟨sq,done,top,last⟩:=spec.square.complete spec.odd hn lo stop
  have tight (i:Nat)(hi:i<(largeModulusAxes n).l):(largeModulusAxes n).q i≤2*(height n*2+1):=by
    unfold largeModulusAxes at *
    rw [ite_eq_left hn] at *
    change (if i=x.l then _ else x.q i)≤_
    split
    · exact last
    next e=>exact (le_of_lt (spec.vars i (lt_of_le_of_ne (le_of_lt_succ hi) e)).2).via (Nat.le_mul_of_pos_left _ (by decide:0<2))
  refine ⟨?_,?_,?_,last.via cut,tight⟩
  · unfold largeModulusAxes;rw [ite_eq_left hn]
    refine ⟨sq,done,top,
      Nat.succ_le_succ ((Nat.le_log2 (ne_of_gt z)).2 (le_trans (extent_lower_pow _ _ _ spec.square.isles.good)
        (le_trans (le_of_eq spec.square.agrees.symm) spec.top))),fun i hi=>by simpa only [largeModulusAxes,ite_eq_left hn] using le_trans (tight i hi) cut⟩
  · exact le_trans (extent_lower_pow x.q B _ (fun i h=>(spec.vars i h).1))
      (le_trans (le_of_eq spec.square.agrees.symm) spec.top)
  · intro i hi
    simpa only [largeModulusAxes,PrimeList.pushQ,ite_eq_right (ne_of_lt hi)] using (spec.vars i hi).1

def IsBatchLargeLen (n : Nat) : Prop := 2^batchOrder n≤n
def reduced (s:Nat):=(s-27)/2+11
instance (n : Nat) : Decidable (IsBatchLargeLen n) := inferInstanceAs (Decidable (_≤_))
def batchLargeWorkModulus (n : Nat) : Nat :=
  (2*n)*(largeModulusAxes n).vol*2^batchOrder n
def batchWorkModulus (n : Nat) : Nat :=
  if IsBatchLargeLen n then batchLargeWorkModulus n else n

def batchPlan (fee:Nat→Nat) : RAM.Bench.Plan axisBudget :=
  ⟨fun n=>(largeModulusAxes n).vol,batchOrder,fee,
   fun n hn=>⟨(largeAxes_logSpec n hn).lower,(largeAxes_logSpec n hn).upper⟩⟩
theorem batchWorkModulus_bound (n:Nat) (hn:0<n) :
    0<batchWorkModulus n ∧ batchWorkModulus n<8*n^3 :=
  (batchPlan (fun _=>0)).modulusBound n hn
open RAM Spectral
variable [F:Venue] [Quarter] [PhaseLaw]
def batchChirps (n : Nat) (ret : Bool) : Line := fun i =>
  axisRoot (signedRoot ret (2*(largeModulusAxes n).vol))
    (largeModulusAxes n).vol ((largeModulusAxes n).q i)
theorem batchChirps_sq (n : Nat) (hn : 0<n) (ret : Bool) (i : Nat) :
    (batchChirps n ret i)^2=
      axisRoot (signedRoot ret (largeModulusAxes n).vol) (largeModulusAxes n).vol ((largeModulusAxes n).q i) := by
  unfold batchChirps axisRoot
  rw [←powStride,Nat.mul_comm _ 2,powStride,signedRoot_sq _ (largeAxes_logSpec n hn).square.pos ret]
theorem batchChirps_primitive (n : Nat) (hn : 0<n) (ret : Bool) {i : Nat}
    (hi : i<(largeModulusAxes n).l) :
    PrimRoot (batchChirps n ret i^2) ((largeModulusAxes n).q i) := by
  have H:=largeAxes_logSpec n hn
  rw [batchChirps_sq n hn ret i]
  exact (H.square.agrees.symm ▸ axisRoot_primitive H.square.isles
    (H.square.agrees ▸ primitive_pr _ H.square.pos ret) i hi)
end OAI.PowerSaving.Modulus

namespace OAI.PowerSaving.RAM.Bench
open Ty Modulus AxisTensor
noncomputable section
universe U V
variable [Scalar] {ι : Type U} {κ : Type V} {m : Bool} {b : Bench m ι} {q : Bench m κ}
  {N k S : ι→Nat}

def primeListTy : Ty := (w.p w).p w.a

def primeListT (x : PrimeList) : Cell primeListTy :=
  ((x.l, x.vol), Tape.tab x.l x.q)

structure PrimeListIn (b : Bench m ι) (S : ι → Nat) (x : ι → PrimeList) : Prop where
  tape : b.PolyMoves S primeListTy (fun i => primeListT (x i))
  countB : Small b.size (fun i => (x i).l)
  volume : Small b.size (fun i => (x i).vol)
  countS : Small S (fun i => (x i).l)

namespace PrimeListIn
variable {x : ι→PrimeList}

theorem volL (h : b.PrimeListIn S x) : b.WordIn S fun i => (x i).vol := ⟨h.tape.fst.snd, h.volume⟩

end PrimeListIn

theorem pushQ_kept {x:ι→PrimeList} {r:ι→Nat}
    (hx:b.Now primeListTy fun i=>primeListT (x i)) (hl:Small b.size fun i=>(x i).l)
    (hv:Small b.size fun i=>(x i).vol) (hr:b.FreeWord r) :
    b.Moves (fun i=>(x i).l+1) primeListTy fun i=>primeListT ((x i).pushQ (r i)) := by
  have h:b.FreeWord (fun i=>(x i).l):=⟨hx.fst.fst.toPoly _,hl⟩
  have v:b.FreeWord (fun i=>(x i).vol):=⟨hx.fst.snd.toPoly _,hv⟩
  have l:=h.add (.wc 1)
  refine (l.toMoves.pair (v.mul hr).toMoves).anyCost.pair (arrayNow l _ ?_)
  let I:=FreeReads.scan b fun i=>(x i).l+1
  have j:=scanIndex l
  refine (Can.branch (j.cmp (h.transfer I)).toMoves (hr.transfer I).toMoves
    ((Moves.transfer hx.snd I).look j.toMoves)).congr fun d=>?_
  rcases Nat.lt_or_eq_of_le (le_of_lt_succ d.hj) with u|u
  · simp [u,ne_of_lt u,primeListT,PrimeList.pushQ,Tape.look_tab]
  simp [u,PrimeList.pushQ]

theorem pushQ_moves {c : Bench m ι} {S' : ι → Nat} {x : ι → PrimeList} {r : ι → Nat}
    (hx : c.PolyMoves S' primeListTy fun i => primeListT (x i)) (hl : c.WordIn S' fun i => (x i).l)
    (hlS : Small S' fun i => (x i).l) (hv : c.WordIn S' fun i => (x i).vol) (hr : c.WordIn S' r) :
    c.PolyMoves S' primeListTy fun i => primeListT ((x i).pushQ (r i)) := by
  let B:=Bench.mk (m:=m) c.size (p primeListTy w) fun i=>(primeListT (x i),r i)
  exact (hx.pair hr.dry).pipe (PolyCan.of_can (pushQ_kept (b:=B) .first hl.small hv.small
    ⟨.second,hr.small⟩) (hlS.add (.const _ 1)))

omit [Scalar] in
theorem primeTest {p:Nat} (odd:p%2≠0) :
    OddPrime p ↔ 2<p ∧ ¬∃d:Fin ((p.sqrt+1-2)/2),p%(d.val*2+3)=0 := by
  constructor
  · rintro ⟨a,b⟩
    have t:p.sqrt<p:=Nat.mul_self_lt_mul_self_iff.mp (lt_of_le_of_lt
      (Native2Sqrt.sqrt_le _) (Nat.lt_mul_self_iff.mpr (le_of_succ_le a)))
    refine ⟨a,?_⟩
    rintro ⟨d,e⟩
    exact b ⟨⟨d.val*2+3,by omega⟩,by dsimp only;omega,e⟩
  rintro ⟨a,b⟩
  refine ⟨a,(Supply.bare_of (le_of_succ_le a) (Native2Sqrt.lt_succ_sqrt _) ?_).2⟩
  intro q h u
  have no:q%2≠0:=fun v=>odd (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero v) u))
  apply lt_of_not_ge;intro l
  apply b
  refine ⟨⟨(q-3)/2,by omega⟩,?_⟩
  dsimp only;rw [show (q-3)/2*2+3=q by omega]
  exact Nat.mod_eq_zero_of_dvd u

theorem oddSlots {B p : ι→Nat}
    (hB : b.WordIn S B) (hp : b.WordIn S p) (hs : Small S p)
    (hk:b.WordIn S (fun i=>((p i).sqrt+1-2)/2))
    (notEven:∀i,p i%2≠0) :
    b.WordIn S fun i => if LargePrime (B i) (p i) then 1 else 0 := by
  let k i:=((p i).sqrt+1-2)/2
  let t:Bench m ι:= ⟨p,Ty.p w w,fun i=>(p i,k i)⟩
  have x:t.PolyWord p:=⟨.first,.self _⟩
  have l:t.PolyWord k:=⟨.second,((x.small.mono fun _=>le_trans (Nat.le_mul_self _) (Native2Sqrt.sqrt_le _)).add (.const _ 1)).sub.div⟩
  let J:=scanIndex l
  have bad:=Pro9.B10.Sparse.anyP l (fun i j=>p i%(j.val*2+3)=0)
    (Decides.eq ((x.transfer (.scan t k)).residue ((J.mul (.wc 2)).add (.wc 3))) (.wc 0))
  have y:=iteN ((Decides.lt (.wc 2) x).both bad.neg) (.wc 1) (.wc 0)
  have odd:=(hp.dry.pair hk.dry).pipe (PolyCan.weaken y.dry hp.small hs)
  refine ⟨(PolyCan.branch (hp.cmp hB).dry odd (.wc 0)).congr ?_,
    (Small.const _ 1).mono fun _=>by split <;> decide⟩
  intro i
  rcases Nat.lt_or_ge (p i) (B i) with u|u
  · simp [u,LargePrime,Nat.not_le.mpr u]
  simp [u,LargePrime,primeTest (notEven i),k]

structure LenCtx (b : Bench m ι) (S n : ι→Nat) : Prop where
  num : b.FreeWord n
  budgetFree : b.FreeWord S
  budget_eq : ∀ i, axisBudget (n i)=S i
  pos : ∀ i, 0<n i

namespace LenCtx
variable {n : ι→Nat} {f : ι→κ}

theorem transfer {S n : κ→Nat} (h : q.LenCtx S n) (g : b.FreeReads q f) :
    b.LenCtx (fun i => S (f i)) fun i => n (f i) :=
  ⟨h.num.transfer g, h.budgetFree.transfer g, fun _ => h.budget_eq _, fun _ => h.pos _⟩

theorem budgetPow_small (h : b.LenCtx S n) : Small b.size fun i => 2^S i :=
  (h.num.small.mul (Small.const _ 4)).mono fun i => by
    rw [← h.budget_eq,Nat.mul_comm (n i)]; exact axisBudget_pow (n i) (h.pos i)

theorem batchPowOrderS (h:b.LenCtx S n) : Small S fun i=>2^batchOrder (n i) :=
  ((Small.const S 32768).mul (((Small.self S).add (.const _ 2)).pow 2)).mono fun i=>by
    rw [←h.budget_eq];exact batchOrder_bound _
theorem batchOrderS (h:b.LenCtx S n) : Small S fun i=>batchOrder (n i) :=
  h.batchPowOrderS.mono fun _=>le_of_lt Nat.lt_two_pow_self
theorem batchOrderG (h:b.LenCtx S n) : b.WordIn S fun i=>batchOrder (n i) := by
  have a:=(h.budgetFree.grain S).add (.wc 2)
  have g:=(Small.self S).add (.const _ 2)
  exact (((a.mul a).logarithm (g.mul g)).add (.wc 15)).congr fun i=>by
    rw [batchOrder,largeAxisLogBound,h.budget_eq,Nat.pow_two,Nat.add_assoc]
theorem batchPowOrderG (h : b.LenCtx S n) : b.WordIn S fun i => 2^batchOrder (n i) :=
  WordIn.twoPow h.batchOrderG h.batchOrderS (h.batchPowOrderS.trans h.budgetFree.small)

theorem largeModulusAxes_in (h : b.LenCtx S n) : b.PrimeListIn S fun i => largeModulusAxes (n i) := by
  let H i:=height (n i)
  let X i := largeOddPart (n i)
  let Y i:=tailPower (n i)
  have NG := (WordIn.wc 2).mul (h.num.grain S)
  have bytes := h.budgetFree.congr (fun i => (h.budget_eq i).symm)
  have trialWord := WordIn.branch (bytes.cmp (.wc 100)) bytes (.wc 100)
  have HG:b.WordIn S H:=((WordIn.wc 2).mul trialWord).grain S |>.congr
    fun i=>by unfold H height;split <;>simp_all
  have HS:Small S H:=((Small.const S 2).mul ((Small.self S).max (.const S 100))).mono fun i=>by
    unfold H height;rw [h.budget_eq];split <;>omega
  have stage i j:=deck_at (h.pos i) j
  let gx : ι → Nat → Cell (p primeListTy w) := fun i j =>
    (primeListT (deck (n i) j),(j*2+1).sqrt+1)
  have odd : b.PolyMoves S primeListTy fun i => primeListT (X i) := by
    refine (loopPoly HG HS gx ((((Can.wc 0).pair (Can.wc 1)).pair
      (tabPoly (t:=w) (.wc 0) (.const S 0) (fun _ _=>0) (.wc 0))).pair
      (Can.wc 2)) ?_).fst
    have st:=PolyMoves.token b H S gx
    have jG:=((climbIndex HG gx).mul (.wc 2)).add (.wc 1)
    have eS:=HS.during.mul (.const _ 2)
    let U:=b.climbs H (p primeListTy w) gx
    let E:=FreeReads.climbs b H gx
    have cap:U.WordIn (fun d=>S d.i) (fun d=>(d.j*2+1).sqrt+1):=
      ⟨st.snd,(jG.small.mono fun _=>le_trans (Nat.le_mul_self _) (Native2Sqrt.sqrt_le _)).add (.const _ 1)⟩
    have inc:=(cap.add ((cap.mul cap).cmp (jG.add (.wc 3)))).dry
    have pick:=oddSlots ((bytes.grain S).transfer E) jG (eS.add (.const _ 1))
      ((cap.sub (.wc 2)).div (.wc 2)) (fun _=>by simp [Nat.add_mod])
    have jc:=HS.during.mono fun d=>(stage d.i d.j).seen
    have vG:U.WordIn (fun d=>S d.i) fun d=>(deck (n d.i) d.j).vol :=
      ⟨st.fst.fst.snd, (NG.small.reindex During.i).mono fun d => (stage _ _).top⟩
    have fit:=((vG.mul jG).cmp ((NG.transfer E).add (.wc 1))).dry
    refine ((PolyCan.branch (PolyCan.branch fit (.wc 0) pick.dry) st.fst
      (pushQ_moves st.fst ⟨st.fst.fst.fst,jc.trans (h.budgetFree.small.reindex _)⟩ jc vG jG)).pair inc).congr fun d=>?_
    refine Prod.rEq ?_ (by simp only [gx,Nat.succ_mul d.j 2];exact ProResearch.PaidMetadata.rootBeat (le_add_right _ 2) (le_refl _))
    simp only [gx,deck,Nat.lt_succ_iff]
    split <;> rename_i p <;> simp [p]
    split <;> rfl
  have spec i:=largeAxes_logSpec _ (h.pos i)
  have count:Small S (fun i=>(X i).l+1):=(Small.self S).mono fun i=>h.budget_eq i ▸ (spec i).count
  have span:=count.mono fun _=>le_succ _
  let T i:=primeListT (X i)
  let A:=b.extend primeListTy T
  have ovG:A.WordIn S (fun i=>(X i).vol):=⟨.snd (.fst .second),NG.small.mono fun i=>(stage i _).top⟩
  have bs:Small S Y:=h.batchPowOrderS.mono fun i=>le_trans (spec i).last
    (Nat.pow_le_pow_right (by decide) (le_add_right _ 2))
  have rs:Small S (fun i=>(2*n i-1)/(X i).vol):=bs.mono fun _=>le_of_lt (logAbove _)
  have twoG:A.WordIn S Y:=WordIn.twoPow
    (((((NG.transfer (.extend b T)).sub (.wc 1)).div ovG).logarithm rs).add (.wc 1))
    ((rs.mono fun i=>Nat.log2_le_self _).add (.const _ 1)) (bs.trans h.budgetFree.small)
  have tp:b.PolyMoves S primeListTy fun i=>primeListT ((X i).pushQ (Y i)):=
    PolyCan.lift2 odd (pushQ_moves (c:=A) .second
      ⟨.fst (.fst .second),span.trans h.budgetFree.small⟩
      span ovG twoG) Can.bind
  exact ⟨tp.congr (fun i=>by rw [largeModulusAxes,ite_eq_left (h.pos i)]),count.trans h.budgetFree.small,
    ((Small.const _ 4).mul h.num.small).mono fun i=>le_of_lt (spec i).upper,count⟩

private theorem thresholdWord {t : ι → Nat} (h : b.LenCtx S n) (ht : b.WordIn S t) :
    b.WordIn S fun i => if t i ≤ n i then 0 else 1 :=
  ((h.num.grain S).cmp ht).congr fun i => by split <;> rename_i c <;> simp_all

theorem batchLargeLen_word (h : b.LenCtx S n) :
    b.WordIn S fun i => if IsBatchLargeLen (n i) then 0 else 1 :=
  h.thresholdWord h.batchPowOrderG

theorem chosenModulus_word {v t : ι → Nat} (h : b.LenCtx S n) (vol : b.WordIn S v) (ht : b.WordIn S t) :
    b.WordIn S fun i => if t i ≤ n i then 2*n i*v i*t i else n i := by
  have len := h.num.grain S
  have big := (((WordIn.wc 2).mul len).mul vol).mul ht
  refine ⟨(PolyCan.branch (h.thresholdWord ht).dry big.dry len.dry).congr fun i => ?_,
    (big.small.max len.small).mono fun i => ?_⟩
  · by_cases c : t i ≤ n i <;> simp [c]
  · split
    · exact Nat.le_max_left _ _
    · exact Nat.le_max_right _ _

theorem batchWorkModulus_grain (h : b.LenCtx S n) :
    b.WordIn S fun i => batchWorkModulus (n i) :=
  h.chosenModulus_word h.largeModulusAxes_in.volL h.batchPowOrderG
theorem lower {t:Ty} {x:ι→t.Cell} (h:b.LenCtx S n) (p:b.PolyMoves S t x) : b.Moves n t x :=
  (Pro8.Bare.poly_under p).weaken ⟨4, fun i=>by
    dsimp only;rw [←h.budget_eq];have:=axisBudget_pow (n i) (h.pos i);omega⟩
end LenCtx

theorem FreeWord.axisBudget_moves (h : b.FreeWord N) (g : ∀ i, 0<N i) :
    b.Moves N w (fun i => axisBudget (N i)) ∧
    (b.extend w (fun i => axisBudget (N i))).LenCtx (fun i => axisBudget (N i)) N := by
  have hs : Small b.size fun i => axisBudget (N i) :=
    (h.small.mul (Small.const _ 4)).mono fun i => by rw [Nat.mul_comm (N i)]; exact axisBudget_le (N i) (g i)
  have h2 : b.FreeWord fun i => 2 * N i := (WordIn.wc 2).mul h
  have lm : b.Moves N w fun i => (2*N i).log2 :=
    (FreeWord.logarithmM h2).weaken ⟨2, fun i => show 2 * N i + 1 ≤ 2 * (N i + 1) by rw [mul_succ];exact Nat.add_le_add_left (by decide:1≤2) _⟩
  have mv : b.Moves N w fun i => axisBudget (N i) :=
    Can.wadd lm (Can.wc 1) hs
  refine ⟨mv, ⟨h.transfer (FreeReads.extend b _), ⟨(newestMoves b _).toPoly _, hs⟩, fun _ => rfl, g⟩⟩

theorem FreeWord.batchWorkModulus_moves {N : ι→Nat} (h : b.FreeWord N) (g : ∀ i,0<N i) :
    b.Moves N w fun i => batchWorkModulus (N i) := by
  obtain ⟨mv,ctx⟩ := h.axisBudget_moves g
  exact mv.bind (ctx.lower ctx.batchWorkModulus_grain.dry)

end
end OAI.PowerSaving.RAM.Bench
namespace OAI.PowerSaving
open RAM RAM.Ty RAM.Venue Quarter AxisTensor ReelKit
namespace RAM
abbrev bundle := fun cl => a (c cl)
end RAM
end OAI.PowerSaving
end


section
namespace Pro9.B10.Sparse.Dyad
open OAI.PowerSaving RAM RAM.SumRing Bench Venue Ty Spectral ReelKit ReelKit.FourierReel ReelKit.Reel
open Nat (lt_of_lt_of_le le_of_lt pow_le_pow_right le_refl two_pow_pos)
noncomputable section
universe u
variable [F:Venue]


def plane (d:Nat)(u:F.K)(x:Tape F.K):Nat→Tape F.K
 |0=>x
 |s+1=>Tape.tab (2^(d+1)) (reach (FourierReel.sweep (d+1)) (ink (d+1) u) (fun j=>x.look j 0) (s+1))
theorem plane_read {d i:Nat}(hi:i<2^(d+1))(u:F.K)(x:Tape F.K)(s:Nat):
    (plane d u x s).look i 0=reach (FourierReel.sweep (d+1)) (ink (d+1) u) (fun j=>x.look j 0) s i:=by
  cases s
  · rfl
  rw [plane,Tape.look_tab,ite_eq_left hi]
theorem plane_row {d i s:Nat}(hi:i<2^(d+1))(hs:s<d+1)(u:F.K)(x:Tape F.K):
    let p:=2^d
    let w:=2^(d+1-(s+1))
    let j:=i%p
    let a:=j/w*(w+w)+j%w
    let X k:=(plane d u x s).look k 0
    let y:=u^(w*(j/w))*X (a+w)
    reach (FourierReel.sweep (d+1)) (ink (d+1) u) (fun j=>x.look j 0) (s+1) i=
      if i<p then X a+y else X a-y:=by
  intro p w j a X y
  have h:i<p+p:=by rw [Nat.pow_succ,Nat.mul_two] at hi;exact hi
  have q:j<p:=Nat.mod_lt _ (two_pow_pos _)
  have t:=sound_sweep (d:=d+1) (le_refl _) hs
  have step (k:Nat)(hk:k<p+p):
      reach (FourierReel.sweep (d+1)) (ink (d+1) u) (fun j=>x.look j 0) s ((FourierReel.sweep (d+1) s).ix k)=X (route p w k):=by
    rw [←plane_read (d:=d) (t.bdix k (show k<2^(d+1) by rw [Nat.pow_succ,Nat.mul_two];exact hk))]
    change X (if k<p+p then route p w k else k)=_
    rw [ite_eq_left hk]
  rw [Reel.reach]
  let Y k:=reach (FourierReel.sweep (d+1)) (ink (d+1) u) (fun j=>x.look j 0) s ((FourierReel.sweep (d+1) s).ix k)
  have g:=gate_read (le_refl p) false true (fun _=>(1:F.K)) (fun z=>(u^w)^(z/w)) Y q
  have h1:Y j=X a:=by unfold Y;rw [step j (by omega),route,ite_eq_left q,ite_eq_left q,Nat.add_zero]
  have h2:Y (p+j)=X (a+w):=by
    unfold Y;rw [step (p+j) (by omega),route,ite_eq_right (by omega),Nat.add_sub_cancel_left,ite_eq_right (by omega)]
  simp only [rail,mix,Bool.not_false,Bool.false_eq_true,↓reduceIte,q,one_mul,h1,h2] at g
  rw [←powStride] at g
  by_cases f:i<p
  · rw [ite_eq_left f,←(show j=i from Nat.mod_eq_of_lt f)];exact g.1
  rw [ite_eq_right f]
  have v:p+j=i:=by unfold j;rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)];omega
  rw [←v];exact g.2
abbrev clockTy:=Ty.p w (Ty.p (Ty.a w) (Ty.a sc))
def clock (d:Nat)(u:F.K):Cell clockTy:=(d+1,Tape.tab (d+1) (2^·),Tape.tab (2^(d+1)) (u^·))
variable {m:Bool}{ι:Type u}{b:Bench m ι}{d r n:ι→Nat}{z:ι→F.K}{x:ι→Tape F.K}{cl:Paint}
theorem heat (c:b.Now clockTy fun i=>clock (d i) (z i))(v:Small b.size (fun i=>2^(d i+1)))
    (A:b.Now (vec cl) x):
    b.Moves (fun i=>2^(d i+1)*(d i+2)) (vec cl) fun i=>plane (d i) (z i) (x i) (d i+1):=by
  let D i:=d i+1
  let X i:=plane (d i) (z i) (x i)
  have t:b.FreeWord D:=⟨c.fst.toPoly _,v.mono fun _=>le_of_lt Nat.lt_two_pow_self⟩
  have l:b.FreeWord (fun i=>2^(d i+1)):=⟨(c.snd.snd.len v).toPoly _,v⟩
  refine Can.weaken (repeatM (t:=vec cl) (u:=fun i _=>2^(d i+1)) t X A ?_) ?_
  · let G:=FreeReads.climbs b D (t:=vec cl) X
    refine arrayNow (l.transfer G) _ ?_
    let E:=FreeReads.scan (b.climbs D (vec cl) X) (fun j=>2^(d j.i+1))
    let B:=E.next G
    let I:=scanIndex (l.transfer G)
    let J:=(climbIndex (t:=vec cl) t X).transfer E
    let W:=(t.transfer B).sub (J.add (.wc 1))
    have S:=c.transfer B
    have Y:=(tokenNow (t:=vec cl) b D X).transfer E
    have pw:=Can.pick _ S.snd.fst W.toMoves (fun j=>by change D j.i.i-(j.i.j+1)<D j.i.i;have:=j.i.hj;omega)
    have hp:(b.climbs D (vec cl) X).FreeWord (fun i=>2^d i.i):=
      (((l.transfer G).div (.wc 2)).congr fun i=>by rw [Nat.pow_succ,Nat.mul_two];omega)
    let f:=I.residue (hp.transfer E)
    have R:((b.climbs D (vec cl) X).scan fun j=>2^(d j.i+1)).FreeWord (fun j=>2^(D j.i.i-(j.i.j+1))):=
      ⟨pw.toPoly _,(l.transfer B).small.mono fun _=>pow_le_pow_right (by decide) (Nat.sub_le _ _)⟩
    let K:=f.div R
    let a:=(K.mul (R.add R)).add (f.residue R)
    have m:=Y.look a.toMoves
    have n:=(Can.pick _ S.snd.snd (R.mul K).toMoves (fun j=>lt_of_lt_of_le
      (Nat.lt_of_le_of_lt (Nat.mul_div_le _ _) (Nat.lt_of_le_of_lt (Nat.mod_le _ _) j.hj)) (le_refl _))).mul
      (Y.look (a.add R).toMoves)
    refine (((I.cmp (hp.transfer E)).toMoves.branch (m.sub n) (m.add n))).congr fun j=>?_
    have h:=plane_row j.hj j.i.hj (z j.i.i) (x j.i.i)
    rw [h]
    by_cases u:j.j<2^d j.i.i <;> simp only [u,↓reduceIte,Nat.one_ne_zero] <;> rfl
  refine Dom.of_le fun i=>?_
  dsimp only [D]
  rw [Bill.constant,Nat.mul_comm (d i+1),Nat.mul_succ _ (d i+1),Nat.add_comm (d i+1)]
  exact Nat.add_le_add_left (le_of_lt Nat.lt_two_pow_self) _

theorem clock_paid (a:b.PolyWord d)(v:Small b.size (fun i=>2^(d i+1)))(u:b.Computes sc z):
    b.Computes clockTy fun i=>clock (d i) (z i):=by
  have l:=a.add (.wc 1)
  refine l.dry.pair ((tab (t:=Ty.w) l (fun _ j=>2^j) ?_).pair (polyTable l v u))
  exact ((scanIndex l).pow2 ((v.reindex During.i).mono fun i=>pow_le_pow_right (by decide) (le_of_lt i.hj))).dry
abbrev cellTy:=Ty.p clockTy (Ty.p (Ty.a sc) sc)
end
end Pro9.B10.Sparse.Dyad

namespace Pro9.B10.Sparse
open OAI.PowerSaving RAM RAM.SumRing Bench Venue Ty Spectral ReelKit Dyad
open Nat (lt_of_lt_of_le le_of_lt mul_le_mul_left pow_le_pow_right two_pow_pos)
noncomputable section
universe u
variable [F:Venue]
def height (t:Nat):= t.log2-2
def span (t:Nat):=2^(height t+4)
omit F in
theorem aperture (t:Nat)(p:0<t):2*t≤span t ∧ span t≤16*t:=by
  have e:2^height t≤t:=(pow_le_pow_right (by decide) (Nat.sub_le _ _)).via (Nat.log2_self_le (Nat.ne_of_gt p))
  constructor
  · rw [span,Nat.pow_succ']
    exact mul_le_mul_left _ (le_of_lt (lt_of_lt_of_le Nat.lt_log2_self
      (pow_le_pow_right (by decide) (by unfold height;omega))))
  rw [span,Nat.pow_add,Nat.mul_comm]
  exact mul_le_mul_left _ e
variable {m:Bool}{ι:Type u}{b:Bench m ι}{t L:ι→Nat}{h x:ι→Line}{cl:Paint}
variable [Quarter] [PhaseLaw]
abbrev wheel (t:Nat):=knot (span t)
abbrev rotor (t:Nat)(x:Tape F.K):=plane (height t+3) (wheel t) x (height t+4)


def strip (t:Nat)(h:Line):=Tape.tab (span t) fun j=>h ((j+2*t-span t)%t)
def filterBook (t:Nat)(h:Line):Cell cellTy:=
  (clock (height t+3) (wheel t),rotor t (strip t h),(Nat.cast (span t):F.K)⁻¹)
omit F [Quarter] [PhaseLaw] in
theorem smallWheel {n:ι→Nat} (p:∀i,0<t i)(k:Small n t):Small n (fun i=>span (t i)):=
  ((Small.const _ 16).mul k).mono fun i=>(aperture _ (p i)).2
variable [Venue.Char0]
theorem filter_paid (p:∀i,0<t i)(k:b.WordIn L t)(s:Small L t)(z:b.Now sc fun i=>wheel (t i))
    (g:b.PolyMoves L (a sc) fun i=>Tape.tab (t i) (h i)):
    b.PolyMoves L cellTy (fun i=>filterBook (t i) (h i)):=by
  let C:Bench m ι:=⟨t,Ty.p w (Ty.p sc (a sc)),fun i=>(t i,wheel (t i),Tape.tab (t i) (h i))⟩
  have y:C.PolyWord t:=⟨Can.first,.self _⟩
  have d:=(y.logarithm y.small).sub (.wc 2)
  have v:=smallWheel p y.small
  have n:C.PolyWord (fun i=>span (t i)):=(d.add (.wc 4)).pow2 v
  let R:=PolyReads.scan C (fun i=>span (t i))
  have j:=(((scanIndex n).add (draw R ((WordIn.wc 2).mul y))).sub (draw R n)).residue (draw R y)
  have a:C.Computes (Ty.a sc) fun i=>strip (t i) (h i):=tab n _
    (Can.pick (t:=sc) (n:=fun i=>t i.i) (fun i=>h i.i) Can.first.snd.snd j.dry (fun _=>Nat.mod_lt _ (p _)))
  have c:=clock_paid (d.add (.wc 3)) v (z:=fun i=>wheel (t i)) Can.second.fst
  let B:Bench m ι:=⟨t,Ty.p clockTy (Ty.a sc),fun i=>(clock (height (t i)+3) (wheel (t i)),strip (t i) (h i))⟩
  have u:=(c.pair a).pipe (PolyCan.of_can (heat (b:=B) (cl:=.scalar)
    (d:=fun i=>height (t i)+3) (z:=fun i=>wheel (t i)) (x:=fun i=>strip (t i) (h i)) .first v .second)
    (v.mul (d.small.add (.const _ 5))))
  have r:=(Computes.cast n).inv fun _=>cast_nz.2 (Nat.ne_of_gt (two_pow_pos _))
  exact (k.dry.pair ((z.toPoly _).pair g)).pipe (PolyCan.weaken (c.pair (u.pair r)) k.small s)
def mixTape (t:Nat)(h x:Line):=Tape.tab (span t) fun j=>
  (rotor t (strip t h)).look j 0*(rotor t (Tape.tab t x)).look j 0
theorem unpack {t i:Nat}(h x:Line)(hi:i<t):
    (Nat.cast (span t):F.K)⁻¹*(rotor t (mixTape t h x)).look (t-i) 0=cyclic t h x i:=by
  have p:=(aperture _ (Nat.zero_lt_of_lt hi)).1
  have a:t-i<span t:=by omega
  have r:=knot_primitive (span t) (two_pow_pos _)
  have read (v:Tape F.K){j:Nat}(hj:j<span t):
      (rotor t v).look j 0=freq (span t) (wheel t) (fun k=>v.look k 0) j:=
    (plane_read (d:=height t+3) hj (wheel t) v _).trans (ReelKit.FourierReel.fft_correct r _ hj)
  rw [read _ a,←freq_inverse_flip r _ _ a,freq_congr
    (y:=fun j=>freq (span t) (wheel t) (fun k=>(strip t h).look k 0) j*
      freq (span t) (wheel t) (fun k=>(Tape.tab t x).look k 0) j) (fun j hj=>by
      rw [mixTape,Tape.look_tab,ite_eq_left hj,read _ hj,read _ hj]),
    cyc_formula r _ _ (negFiberIndex_lt a),cyclic,cyclic,←range_pad _ _ (show t≤span t by omega)]
  refine S_congr fun j hj=>?_
  rw [Tape.look_tab]
  split
  next e=>
    rw [strip,Tape.look_tab,negFiberIndex,ite_eq_right (show t-i≠0 by omega),predAt,
      ite_eq_left (show j≤span t-(t-i) by omega),ite_eq_left (by omega),
      show span t-(t-i)-j+2*t-span t=i+t-j by omega,predAt]
    split
    next e=>rw [show i+t-j=i-j+t by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    next e=>rw [Nat.mod_eq_of_lt (by omega)]
  rw [mul_zero]
theorem cyclic_paid (p:∀i,0<t i)(k:b.FreeWord t)
    (U:b.Now cellTy fun i=>filterBook (t i) (h i))
    (g:b.Moves t (vec cl) (fun i=>Tape.tab (t i) (x i))):
    b.Moves (fun i=>t i*(8+height (t i))) (vec cl)
      (fun i=>Tape.tab (t i) (cyclic (t i) (h i) (x i))):=by
  let N i:=span (t i)
  let W i:=t i*(8+height (t i))
  have v:=smallWheel p k.small
  have l:b.FreeWord N:=⟨(U.fst.snd.snd.len v).toPoly _,v⟩
  have u:Dom W t:=Dom.of_le fun _=>Nat.le_mul_of_pos_right _ (by omega)
  have launch {y:ι→Tape F.K}(a:b.Moves W (vec cl) y):b.Moves W (vec cl) fun i=>rotor (t i) (y i):=by
    refine hold a fun e z=>(heat (d:=fun i=>height (t i)+3) (z:=fun i=>wheel (t i))
      (U.transfer e).fst (v.trans e.covers) z).weaken ⟨16,fun i=>?_⟩
    have a:=Nat.mul_le_mul (aperture _ (p i)).2 (show height (t i)+5≤8+height (t i) by omega)
    rw [Nat.mul_assoc] at a
    change span (t i)*(height (t i)+5)+1≤16*(W i+1)
    unfold W;omega
  have Z:b.Moves W (vec cl) (fun i=>mixTape (t i) (h i) (x i)):=by
    refine hold (launch (g.weaken u)) fun {q} e y=>?_
    let B:=FreeReads.scan q N
    have j:=(scanIndex (l.transfer e)).toMoves
    refine Can.weaken (arrayNow (t:=Ty.c cl) (l.transfer e) _ (((U.transfer (B.next e)).snd.fst.look j).mul
      ((y.transfer B).look j))) (u.trans ⟨16,fun i=>?_⟩)
    have a:=(aperture _ (p i)).2
    dsimp only [N,id_eq];omega
  refine hold (launch Z) fun {q} e y=>?_
  let B:=FreeReads.scan q t
  have j:=((k.transfer (B.next e)).sub (scanIndex (k.transfer e))).toMoves
  refine (arrayNow (k.transfer e) _ ?_).weaken u
  exact (((U.transfer (B.next e)).snd.snd).mul ((y.transfer B).look j)).congr fun i=>unpack _ _ i.hj
end
end Pro9.B10.Sparse

namespace OAI.PowerSaving.AxisTensor.PowBlock
open RAM DigitArith
variable {n r a b:Nat} {f g:Nat→PowBlock}
def single (i:Nat):PowBlock:=⟨i,0,0,1,fun _=>i⟩
theorem one (h:0<n):PowBlockCover n 0 single:=
  ⟨h,by simp only [single,Bill.constant,Nat.mul_one],fun _ p=>p,fun _ _=>Nat.one_pos,
   fun _ _=>Nat.le_refl _,fun _ _ _=>rfl,fun _ p _ _=>p⟩
def enlarge (n:Nat) (f:Nat→PowBlock) (i:Nat):=if i<n then f i else single i
theorem PowBlockCover.enlarge (h:PowBlockCover n a f)(w:n≤r):
    PowBlockCover r a (enlarge n f):=by
  refine ⟨h.volume.via w,?_,?_,?_,?_,?_,?_⟩
  · let F i:=(PowBlock.enlarge n f i).load
    change Bill.total F r=r
    rw [←Nat.add_sub_of_le w,Bill.append_total]
    rw [Bill.congr_total (a:=F) (b:=fun i=>(f i).load) (fun i hi=>by simp only [F,PowBlock.enlarge,ite_eq_left hi]),
      h.total,Bill.congr_total (b:=fun _=>1) (fun i _=>by simp [F,PowBlock.enlarge,single,Nat.not_lt.mpr (Nat.le_add_right n i)]),Bill.constant,Nat.mul_one]
  · intro i hi;unfold PowBlock.enlarge;split
    next e=>exact Nat.lt_of_lt_of_le (h.leader _ e) w
    exact hi
  · intro i hi
    by_cases e:i<n
    · simpa only [PowBlock.enlarge,ite_eq_left e,ite_eq_left (h.leader i e)] using h.place i e
    simp [PowBlock.enlarge,e,single]
  · intro i hi;unfold PowBlock.enlarge;split
    next e=>exact h.tall _ e
    exact Nat.zero_le _
  · intro i hi;unfold PowBlock.enlarge;split
    next e=>exact h.size _ e
    exact fun _=>rfl
  · intro i hi;unfold PowBlock.enlarge;split
    next e=>exact fun j hj=>Nat.lt_of_lt_of_le (h.read _ e j hj) w
    exact fun _ _=>hi
def fuse (s u:PowBlock)(r v:Nat):PowBlock:=
  ⟨s.start*r+u.start,s.seat*v+u.seat,s.height+u.height,s.load*u.load,
   fun k=>s.row (k/u.load)*r+u.row (k%u.load)⟩
def tensor (r:Nat)(f g:Nat→PowBlock)(i:Nat):PowBlock:=
  (f (i/r)).fuse (g (i%r)) r (g (g (i%r)).start).load
theorem PowBlockCover.tensor (h:PowBlockCover n a f)(p:PowBlockCover r b g):
    PowBlockCover (n*r) (a+b) (tensor r f g):=by
  have e:0<r:=Nat.lt_of_lt_of_le (Nat.two_pow_pos _) p.volume
  have H {i}:i<n*r→i/r<n:=(Nat.div_lt_iff_lt_mul e).mpr
  have L i:=Nat.mod_lt i e
  refine ⟨by rw [Nat.pow_add];exact Nat.mul_le_mul h.volume p.volume,?_,?_,?_,?_,?_,?_⟩
  · refine Eq.trans (Ranges.blocks (e:=0) (m:=(·+·)) _ _ _) ?_
    refine Eq.trans (Bill.congr_total (b:=fun i=>(f i).load*r) ?_) ?_
    · intro i _
      refine (Bill.congr_total (b:=fun j=>(g j).load*(f i).load) ?_).trans ?_
      · intro j hj;simp only [PowBlock.tensor,div_join hj,mod_join hj,fuse]
        exact Nat.mul_comm ..
      rw [Bill.total_mul,p.total,Nat.mul_comm r]
    rw [Bill.total_mul,h.total]
  · exact fun i hi=>lt_join (h.leader _ (H hi)) (p.leader _ (L i))
  · intro i hi
    simp only [PowBlock.tensor,fuse,div_join (p.leader _ (L i)),mod_join (p.leader _ (L i))]
    exact lt_join (h.place _ (H hi)) (p.place _ (L i))
  · exact fun i hi=>Nat.add_le_add (h.tall _ (H hi)) (p.tall _ (L i))
  · intro i hi u
    simp only [PowBlock.tensor,fuse] at u ⊢
    rw [Nat.pow_add,h.size _ (H hi) (fun z=>u (by rw [z,Nat.zero_mul])),
      p.size _ (L i) (fun z=>u (by rw [z,Nat.mul_zero]))]
  · intro i hi k hk
    have u:=Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) hk:
      0<(f (i/r)).load*(g (i%r)).load)
    exact lt_join (h.read _ (H hi) _ ((Nat.div_lt_iff_lt_mul u).mpr hk)) (p.read _ (L i) _ (Nat.mod_lt _ u))
end OAI.PowerSaving.AxisTensor.PowBlock
namespace OAI.PowerSaving.AxisTensor
open RAM RAM.SumRing Venue PowBlock DigitArith
noncomputable section
variable [F:Venue]
theorem crossRipple (a b i j:Nat){u v:Nat}(h:u<2^b)(p:v<2^b):
    blockRippleMat (a+b) (i*2^b+u) (j*2^b+v)=blockRippleMat a i j*blockRippleMat b u v:=by
  unfold blockRippleMat
  rw [Nat.add_comm a,Pro8.Slab.chi_div,div_join h,div_join p,←Pro8.Slab.chi_trunc,
    mod_join h,Pro8.Shear.chi_swap,←Pro8.Slab.chi_trunc,mod_join p,Pro8.Shear.chi_swap b v,mul_comm]
def act (f:Nat→PowBlock)(x:Line)(i:Nat):=sample (f i) (f (f i).start) x
theorem act_single (x:Line)(i:Nat):act single x i=x i:=by
  simp only [act,single,sample,blockRipple,idxApply,blockRippleMat,Pro8.Shear.chi,unit,Nat.pow_zero,next,Venue.start,one_mul,plus_zero]
theorem act_tensor {n r a b:Nat}{f g:Nat→PowBlock}(h:PowBlockCover n a f)(p:PowBlockCover r b g)
    {i j:Nat}(hi:i<n)(hj:j<r)(x y z:Line)(e:∀u<n,∀v<r,x (u*r+v)=y u*z v):
    act (tensor r f g) x (i*r+j)=act f y i*act g z j:=by
  have l:=h.leader _ hi
  have k:=p.leader _ hj
  have s:=h.place _ hi
  have t:=p.place _ hj
  have m:=h.size _ l (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) s))
  have d:=p.size _ k (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) t))
  rw [d] at t
  simp only [act,sample,blockRipple,idxApply,tensor,div_join hj,mod_join hj,fuse,div_join k,mod_join k,d]
  rw [Nat.pow_add,blocks,S_mul]
  refine S_congr fun u hu=>?_
  rw [S_lmul]
  refine S_congr fun v hv=>?_
  rw [crossRipple _ _ _ _ t hv,div_join hv,mod_join hv,e _ (h.read _ l _ (m.symm ▸ hu)) _ (p.read _ k _ (d.symm ▸ hv))]
  ac0
end
end OAI.PowerSaving.AxisTensor
namespace OAI.PowerSaving.AxisTensor
open RAM RAM.SumRing Venue PowBlock DigitArith Spectral
noncomputable section
variable [F:Venue]
structure Phase where
  src:Nat→Nat
  dye:Nat→Line
  rows:Nat→PowBlock
namespace Phase
variable {n r t a b:Nat}{p q:Phase}{z:F.K}
def val (t:Nat)(z:F.K)(x:Line):=freq t z x 1
def unit (s:F.K)(j:Nat):=if j=0 then s else 0
theorem value (lt:0<t)(z s:F.K):val t z (unit s)=s:=by
  refine Eq.trans (S_congr ?_) ((S_delta (fun _=>s) 0 t).trans (ite_eq_left lt))
  intro i _
  by_cases e:i=0 <;> simp [unit,e,pow_zero,one_mul,mul_zero]
structure Bound (n a:Nat)(p:Phase):Prop where
  index : ∀i<n,p.src i<n
  cover : PowBlockCover n a p.rows
def raw (p:Phase)(t:Nat)(x:Nat→Line)(i j:Nat):=
  act p.rows (fun u=>cyclic t (p.dye u) (x (p.src u)) j) i
def touch (p:Phase)(t:Nat)(z:F.K)(x:Line):=
  act p.rows (fun u=>val t z (p.dye u)*x (p.src u))
theorem at_root (hz:z^t=1)(p:Phase)(x:Nat→Line)(i:Nat):
    val t z (p.raw t x i)=p.touch t z (fun j=>val t z (x j)) i:=by
  simp only [touch,act,sample,blockRipple,idxApply,val,←freq_cyclic hz]
  simp only [freq,raw,act,sample,blockRipple,idxApply,S_lmul]
  rw [S_comm]
  exact S_congr fun _ _=>S_congr fun _ _=>mul_left_comm ..
theorem read {i:Nat}(u:Bound n a p)(hi:i<n){k:Nat}(hk:k<2^(p.rows (p.rows i).start).height):
    (p.rows (p.rows i).start).row k<n:=by
  have h:=u.cover.leader i hi
  exact u.cover.read _ h k (by rw [u.cover.size _ h (Nat.ne_of_gt (Nat.lt_of_le_of_lt
     (Nat.zero_le _) (u.cover.place i hi)))];exact hk)
theorem congr {i:Nat}(u:Bound n a p)(hi:i<n){x y:Line}(e:∀j<n,x j=y j):
    p.touch t z x i=p.touch t z y i:=
  S_congr fun _ h=>by dsimp only;rw [e _ (u.index _ (read u hi h))]
def idle : Phase:=⟨id,fun _=>unit 1,single⟩
theorem hold (lt:0<t)(z:F.K)(x:Line)(i:Nat):idle.touch t z x i=x i:=by
  simp only [touch,idle,act_single,value lt,id_eq,one_mul]
def cross (t r:Nat)(p q:Phase):Phase:=
  ⟨fun i=>p.src (i/r)*r+q.src (i%r),fun i=>cyclic t (p.dye (i/r)) (q.dye (i%r)),tensor r p.rows q.rows⟩
theorem Bound.cross (h:Bound n a p)(k:Bound r b q)(t:Nat):
    Bound (n*r) (a+b) (cross t r p q):=by
  have e:=Nat.lt_of_lt_of_le (Nat.two_pow_pos _) k.cover.volume
  exact ⟨fun _ hi=>lt_join (h.index _ ((Nat.div_lt_iff_lt_mul e).mpr hi)) (k.index _ (Nat.mod_lt _ e)),
    h.cover.tensor k.cover⟩
theorem product (hz:z^t=1)(h:Bound n a p)(k:Bound r b q)
    {i j:Nat}(hi:i<n)(hj:j<r)(x y w:Line)(e:∀u<n,∀v<r,x (u*r+v)=y u*w v):
    (cross t r p q).touch t z x (i*r+j)=p.touch t z y i*q.touch t z w j:=by
  apply act_tensor h.cover k.cover hi hj
  intro u hu v hv
  simp only [cross,div_join hv,mod_join hv,e _ (h.index _ hu) _ (k.index _ hv),val,freq_cyclic hz]
  ac0
def loom (t:Nat)(r:Axes)(p:Nat→Phase):Nat→Phase
  | 0=>idle
  | j+1=>cross t (r j) (loom t r p j) (p j)
theorem bounded (s:Axes)(x:Nat→Phase){l m:Nat}(t:Nat)(h:∀j<l,Bound (s j) m (x j)):
    Bound (extent s l) (l*m) (loom t s x l):=by
  induction l with
  | zero=>rw [Nat.zero_mul];exact ⟨fun _ e=>e,one Nat.one_pos⟩
  | succ l ih=>rw [Nat.succ_mul];exact (ih fun i e=>h _ (Nat.lt_succ_of_lt e)).cross (h _ (Nat.lt_succ_self _)) t
theorem column (lt:0<t)(hz:z^t=1){s:Axes}{x:Nat→Phase}{l m:Nat}(h:Splits s l)(g:∀j<l,Bound (s j) m (x j))
    (X:Nat→IdxMat){i:Nat}(hi:i<extent s l)(k:Nat):
    (loom t s x l).touch t z (fun j=>axisKron s X l j k) i=
      axisKron s (fun j a c=>(x j).touch t z (fun b=>X j b c) a) l i k:=by
  induction l generalizing i k with
  | zero=>simp only [loom,hold lt,axisKron]
  | succ l ih=>
    have a:=fun j e=>g j (Nat.lt_succ_of_lt (b:=l) e)
    simp only [loom,axisKron]
    rw [←ih (h.cut l.le_succ) a (h.div_lt hi)]
    have w:i=i/s l*s l+i%s l:=by rw [Nat.mul_comm];exact (Nat.div_add_mod ..).symm
    refine Eq.trans (congrArg ((loom t s x (l+1)).touch t z (fun j=>axisKron s X (l+1) j k)) w) ?_
    apply product hz (bounded _ _ _ a) (g _ (Nat.lt_succ_self _)) (h.div_lt hi) (h.mod_lt _)
    intro u _ v hv
    simp only [axisKron,div_join hv,mod_join hv]
theorem linear (p:Phase)(t:Nat)(z:F.K)(A:IdxMat)(v:Line)(i n:Nat):
    p.touch t z (idxApply n A v) i=
      S (fun k=>p.touch t z (fun j=>A j k) i*v k) n:=by
  simp only [touch,act,sample,blockRipple,idxApply,S_lmul,S_mul,mul_assoc]
  rw [S_comm]
theorem step (lt:0<t)(hz:z^t=1){s:Axes}{x:Nat→Phase}{l m:Nat}(h:Splits s l)(g:∀j<l,Bound (s j) m (x j))
    (X:Nat→IdxMat)(v:Line){i:Nat}(hi:i<extent s l):
    (loom t s x l).touch t z (idxApply (extent s l) (axisKron s X l) v) i=
    idxApply (extent s l) (axisKron s (fun j a c=>(x j).touch t z (fun b=>X j b c) a) l) v i:=by
  rw [linear]
  exact S_congr fun k _=>congrArg (·*v k) (column lt hz h g X hi k)
end Phase
end
end OAI.PowerSaving.AxisTensor
namespace OAI.PowerSaving.AxisTensor
open RAM RAM.SumRing Venue PowBlock DigitArith Spectral
noncomputable section
variable [F:Venue]
open Phase
structure Festival where
  beats:Nat
  atBeat:Nat→Phase
namespace Festival
variable {n r t a b:Nat}{p q:Festival}{z:F.K}
def sound (n a:Nat)(p:Festival):Prop:=∀j<p.beats,(p.atBeat j).Bound n a
def reach (p:Festival)(t:Nat)(z:F.K)(x:Line):Nat→Line
  |0=>x
  |d+1=>(p.atBeat d).touch t z (p.reach t z x d)
def go (p:Festival)(t:Nat)(z:F.K)(x:Line):=p.reach t z x p.beats
def tick (p:Phase):Festival:=⟨1,fun _=>p⟩
def stack (a b : Festival) : Festival where
  beats := a.beats + b.beats
  atBeat j := if j < a.beats then a.atBeat j else b.atBeat (j - a.beats)

theorem sound.stack (h : sound n a p) (g : sound n a q) : sound n a (p.stack q) := by
  intro j hj
  simp only [Festival.stack] at hj ⊢
  split <;> rename_i hi
  · exact h j hi
  · exact g _ (Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hi) hj)

private theorem reach_segment (q : Festival) {x : Line}
    (agree : ∀ i < b, p.atBeat (a + i) = q.atBeat i) :
    p.reach t z x (a + b) = q.reach t z (p.reach t z x a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, reach, reach, agree b (Nat.lt_succ_self _),
      ih (fun i hi => agree i (Nat.lt_succ_of_lt hi))]

theorem go_stack (a b : Festival) (t : Nat) (z : F.K) (x : Line) :
    (a.stack b).go t z x = b.go t z (a.go t z x) := by
  simp only [go, stack]
  rw [reach_segment b, ← Nat.zero_add a.beats, reach_segment a]
  · simp [reach]
  · intro i hi
    simp [hi]
  · intro i _
    simp [Nat.not_lt_of_ge (Nat.le_add_right a.beats i)]
def weave (t:Nat)(s:Axes)(l d:Nat)(p:Nat→Festival):Festival:=
  ⟨d,fun u=>loom t s (fun j=>(p j).atBeat u) l⟩
def sync (s:Axes)(l d a:Nat)(p:Nat→Festival):Prop:=
  ∀j<l,sound (s j) a (p j) ∧ (p j).beats=d
theorem sync.atStep {s:Axes}{l d a:Nat}{p:Nat→Festival}(g:sync s l d a p){k:Nat}(h:k<d):
    ∀j<l,Bound (s j) a ((p j).atBeat k):=
  fun j hj=>(g j hj).1 k (by rw [(g j hj).2];exact h)
theorem sync.cover {s:Axes}{l d a:Nat}{p:Nat→Festival}(g:sync s l d a p)(t:Nat):
    sound (extent s l) (l*a) (weave t s l d p):=
  fun _ h=>bounded _ _ t (g.atStep h)
def sheet (p:Nat→Festival)(t:Nat)(z:F.K)(d j:Nat):IdxMat:=
  fun a c=>(p j).reach t z (fun b=>idxOne b c) d a
theorem columns (lt:0<t)(hz:z^t=1){s:Axes}{p:Nat→Festival}{l d k a:Nat}(h:Splits s l)(g:sync s l d a p)
    (hk:k≤d)(x:Line){i:Nat}(hi:i<extent s l):
    (weave t s l d p).reach t z x k i=idxApply (extent s l) (axisKron s (sheet p t z k) l) x i:=by
  induction k generalizing i with
  | zero=>
    refine Eq.trans (idxApply_idxOne x hi).symm ?_
    exact S_congr fun j hj=>congrArg (·*x j) (axisKron_idxOne h i hi j hj).symm
  | succ k ih=>
    rw [reach]
    exact (Phase.congr (g.cover t k hk) hi (fun _ e=>ih (Nat.le_of_succ_le hk) e)).trans
      (Phase.step lt hz h (g.atStep hk) _ _ hi)
def smear (p:Phase)(t:Nat)(x:Nat→Line)(e i:Nat):=
  cyclic t (p.dye i) (fun j=>x (e/t*t+j) (p.src i)) (e%t)
def play (p:Festival)(t:Nat)(x:Nat→Line):Nat→Nat→Line
  |0=>x
  |d+1=>fun e=>act (p.atBeat d).rows (smear (p.atBeat d) t (p.play t x d) e)
def atLane (t:Nat)(z:F.K)(x:Nat→Line)(q i:Nat):=val t z (fun j=>x (q*t+j) i)
theorem project (hz:z^t=1)(p:Festival)(x:Nat→Line)(q d:Nat):
    atLane t z (p.play t x d) q=p.reach t z (atLane t z x q) d:=by
  induction d with
  | zero=>rfl
  | succ d ih=>
    rw [reach,←ih]
    funext i
    refine Eq.trans ?_ (at_root hz (p.atBeat d) (fun u j=>p.play t x d (q*t+j) u) i)
    refine S_congr fun j hj=>?_
    simp only [play,smear,raw,act,sample,blockRipple,idxApply,div_join hj,mod_join hj]
end Festival
end
end OAI.PowerSaving.AxisTensor
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor PowBlock Festival Ty DigitArith Pro9.B10.Sparse
open Nat (le_refl lt_of_lt_of_le le_of_lt le_add_left mod_lt)
noncomputable section
universe u
section
variable [F:Venue] {m:Bool} {ι κ:Type u} {b:Bench m ι} {q:Bench m κ} {f:κ→ι}
  {cl:Paint} {n t P d l:ι→Nat} {p:ι→Phase} {x:ι→Nat→Line} {r:ι→Nat→Nat}
def Access (b:Bench m ι)(cl:Paint)(e n:ι→Nat)(x:ι→Nat→Line):Prop:=
  ∀{κ:Type u}{q:Bench m κ}{f:κ→ι}{u v:κ→Nat},q.FreeReads b f→q.FreeWord u→q.FreeWord v→
    (∀i,u i<e (f i))→(∀i,v i<n (f i))→q.Now (c cl) (fun i=>x (f i) (u i) (v i))
theorem Access.transfer {e:ι→Nat}(h:b.Access cl e n x)(r:q.FreeReads b f):
    q.Access cl (fun i=>e (f i)) (fun i=>n (f i)) (fun i=>x (f i)):=
  fun g=>h (g.next r)
abbrev columnTy:=Ty.p (Ty.p w (Ty.a sc)) blockCellTy
def header (t:Nat)(p:Phase)(j:Nat):Cell columnTy:=
  ((p.src j,Tape.tab t (p.dye j)),blockCell (p.rows j))
abbrev matrixTy:=Ty.p (Ty.p w Dyad.cellTy) blockCellTy
def liveCell [Quarter] [PhaseLaw] (t:Nat)(p:Phase)(i:Nat):Cell matrixTy:=
  ((p.src i,filterBook t (p.dye i)),blockCell (p.rows i))
def song (p:Phase)(n t:Nat)(x:Nat→Line)(i:Nat):Line:=
  Spectral.cyclic t (p.dye (i%n)) (fun j=>x (i/n*t+j) (p.src (i%n)))
theorem samples [Quarter] [PhaseLaw] [Venue.Char0] (ok:∀i,(p i).Bound (n i) (l i))
    (k:b.FreeWord t)(pos:∀i,0<t i)(w:b.FreeWord n)(u:b.FreeWord P)
    (ready:b.Now (a matrixTy) fun i=>Tape.tab (n i) (liveCell (t i) (p i)))
    (rd:b.Access cl (fun i=>P i*t i) n x):
    b.Moves (fun i=>P i*n i*(1+t i*(8+height (t i)))) (a (vec cl))
      (fun i=>Tape.tab (P i*n i) fun j=>Tape.tab (t i) (song (p i) (n i) (t i) (x i) j)):=by
  let M i:=P i*n i
  have plus i:=Nat.lt_of_lt_of_le (Nat.two_pow_pos _) (ok i).cover.volume
  let E:=FreeReads.scan b M
  have v:=scanIndex (u.mul w)
  have a:=(ready.transfer E).pick (n:=fun j=>n j.i) _ (v.residue (w.transfer E)).toMoves (fun _=>mod_lt _ (plus _))
  have row:(b.scan M).FreeWord (fun j=>(p j.i).src (j.j%n j.i)):=
    ⟨a.fst.fst.toPoly _,(w.transfer E).small.mono fun j=>le_of_lt ((ok _).index _ (mod_lt _ (plus _)))⟩
  have f:=k.transfer E
  refine Can.mono (arrayM (t:=vec cl) (u:=fun i _=>t i*(8+height (t i))) (u.mul w) _ ?_) ?_
  · refine cyclic_paid (b:=b.scan M) (cl:=cl) (h:=fun j:During M=>(p j.i).dye (j.j%n j.i))
      (x:=fun (j:During M) c=>x j.i (j.j/n j.i*t j.i+c) ((p j.i).src (j.j%n j.i)))
      (fun _=>pos _) f a.fst.snd ?_
    refine arrayNow f _ ?_
    let R:=FreeReads.scan (b.scan M) (fun i=>t i.i)
    exact rd (R.next E) (((v.div (w.transfer E)).mul f).transfer R |>.add (scanIndex f))
      (row.transfer R) (fun j=>lt_join ((Nat.div_lt_iff_lt_mul (plus _)).mpr j.i.hj) j.hj)
      (fun _=>(ok _).index _ (mod_lt _ (plus _)))
  intro i
  rw [Bill.constant,Nat.mul_add (P i*n i),Nat.mul_one]
  exact le_refl _
def showRows (cl:Paint)(p:Phase)(n t:Nat)(x:Nat→Line)(e:Nat):Cell (FrameTy cl):=
  ((if e=0 then Tape.tab n fun j=>((p.rows j).start,(p.rows j).seat) else (a (Ty.p w w)).pad),
   Tape.tab n (headRun blockRipple p.rows (smear p t x e) (a (c cl)).pad))
theorem physical (ok:∀i,(p i).Bound (n i) (l i))

    (k:b.FreeWord t)(w:b.FreeWord n)(u:b.FreeWord P)
    (data:((b.scan (fun i=>P i*t i)).scan fun j=>n j.i).Now (Ty.p blockCellTy (c cl))
      fun j=>(blockCell ((p j.i.i).rows j.j),smear (p j.i.i) (t j.i.i) (x j.i.i) j.i.j j.j))
    (e:b.RateTableEngine r):
    b.Moves (fun i=>P i*t i*(1+blockFee (r i) (n i) (p i).rows)) (a (FrameTy cl))
      (fun i=>Tape.tab (P i*t i) (showRows cl (p i) (n i) (t i) (x i))):=by
  let D i:=P i*t i
  let E:=FreeReads.scan b D
  refine Can.mono (arrayM (t:=FrameTy cl) (u:=fun i _=>blockFee (r i) (n i) (p i).rows) (u.mul k) _ ?_) ?_
  · have addr:=arrayNow (t:=Ty.p Ty.w Ty.w) (w.transfer E)
      (fun i j=>(((p i.i).rows j).start,((p i.i).rows j).seat)) data.fst.fst
    refine (Can.branch (scanIndex (u.mul k)).toMoves.anyCost
      (addr.mono fun i=>blockFee_ge (e.1 i.i) (ok i.i).cover)
      (padNow (b.scan D) _).anyCost).pair ?_
    refine coverRows (b:=b.scan D) (s:=c cl) (t:=c cl) (f:=fun i:During D=>(p i.i).rows)
      (x:=fun i:During D=>smear (p i.i) (t i.i) (x i.i) i.j) (fun _=>blockRipple) (e.transfer E).1 ?_
      (w.transfer E) (fun i=>(ok i.i).cover) data.fst data.snd
    · intro κ q g access k width y hpow len exp source
      exact e.2 (access.next E) (cl:=cl) (k:=k) (l:=k) (y:=y) hpow (fun _=>le_refl _) len exp source
  intro i
  rw [Bill.constant,Nat.mul_add,Nat.mul_one]
  exact le_refl _
end
section
variable [F:Venue] {m:Bool} {ι κ:Type u} {b:Bench m ι} {q:Bench m κ} {f:κ→ι}
  {cl:Paint} {n t P d l N:ι→Nat} {p:ι→Phase} {x:ι→Nat→Line} {r:ι→Nat→Nat}

def phasePrice(n t P:Nat)(p:Phase)(r:Nat→Nat):=
  P*n*(1+t*(8+height t))+P*t*(1+blockFee r n p.rows)
theorem phasePrice_le {n t P l:Nat}{p:Phase}{r:Nat→Nat}(u:0<t)(h:p.Bound n l)
    (mono:∀⦃i j⦄,i≤j→r i≤r j):
    phasePrice n t P p r≤P*t*n*(10+height t+r l):=by
  have v:=Nat.le_mul_of_pos_right (P*n) u
  have w:=Nat.le_mul_of_pos_right (P*t) (lt_of_lt_of_le (Nat.two_pow_pos _) h.cover.volume)
  have g:=Nat.mul_le_mul_left (P*t) (blockFee_le mono h.cover)
  rw [Nat.mul_right_comm] at v
  rw [←Nat.mul_assoc] at g
  dsimp only [phasePrice]
  rw [Nat.mul_add (P*n),Nat.mul_add (P*t),Nat.mul_one,Nat.mul_one,
    ←Nat.mul_assoc (P*n),Nat.mul_right_comm P n t,Nat.mul_add (P*t*n),Nat.mul_add (P*t*n),Nat.mul_add (P*t*n),Nat.mul_comm _ 10,Nat.mul_comm _ 8]
  omega


def Forms [Quarter] [PhaseLaw] (b:Bench m ι)(N n t:ι→Nat)(p:ι→Phase):Prop:=
  (b.Moves N (a columnTy) fun i=>Tape.tab (n i) (header (t i) (p i))) ∧
  b.Moves N (a matrixTy) fun i=>Tape.tab (n i) (liveCell (t i) (p i))
theorem beat [Quarter] [PhaseLaw] [Venue.Char0] (ok:∀i,(p i).Bound (n i) (l i))
    (k:b.FreeWord t)(pos:∀i,0<t i)(w:b.FreeWord n)(u:b.FreeWord P)
    (ready:b.Forms N n t p)
    (rd:b.Access cl (fun i=>P i*t i) n x)(e:b.RateTableEngine r):
    b.Moves (fun i=>N i+phasePrice (n i) (t i) (P i) (p i) (r i)) (a (FrameTy cl))
      (fun i=>Tape.tab (P i*t i) (showRows cl (p i) (n i) (t i) (x i))):=by

  let D i:=P i*t i


  by_cases low:∀i,t i=1
  · refine holdSum ready.1 ?_
    intro B A cols
    refine Can.mono (physical (x:=x) ok (k.transfer A) (w.transfer A) (u.transfer A) ?_ (e.transfer A)) (fun i=>le_add_left ..)
    let E:=FreeReads.scan B D
    let R:=FreeReads.scan (B.scan D) (fun j=>n j.i)
    let G:=R.next E
    have z:=(scanIndex ((u.mul k).transfer A)).transfer R
    have j:=scanIndex (w.transfer (E.next A))
    have m:=(cols.transfer G).pick _ j.toMoves (fun i=>i.hj)
    let src (i:During (fun j:During D=>n j.i)):=(p i.i.i).src i.j
    have bd (i:During (fun j:During D=>n j.i)):src i<n i.i.i:=(ok _).index _ i.hj
    have a:=rd (G.next A) z (v:=src) ⟨m.fst.fst.toPoly _,
      (w.transfer (G.next A)).small.mono fun i=>le_of_lt (bd i)⟩ (fun i=>i.i.hj) bd
    have y:=Can.pick (t:=sc) (n:=fun i:During (fun j:During D=>n j.i)=>t i.i.i)
      (k:=fun _=>0) _ m.fst.snd (Can.wc 0) (fun i=>pos _)
    refine m.snd.pair ((y.mul a).congr fun i=>?_)
    simp only [smear,low,Spectral.cyclic,Spectral.predAt,Nat.div_one,Nat.mod_one,Nat.mul_one,
      Nat.add_zero,Venue.next,Venue.start,SumRing.plus_zero,Nat.zero_le,ite_true,Nat.sub_zero]
    rfl
  refine holdSum ready.2 ?_
  intro B A c
  refine holdSum (samples ok (k.transfer A) pos (w.transfer A) (u.transfer A) c (rd.transfer A)) ?_
  intro J H s
  let U:=H.next A
  refine physical (x:=x) ok (k.transfer U) (w.transfer U) (u.transfer U) ?_ (e.transfer U)
  let E:=FreeReads.scan J D
  let R:=FreeReads.scan (J.scan D) (fun j=>n j.i)
  let G:=R.next E
  have z:=(scanIndex ((u.mul k).transfer U)).transfer R
  have a:=scanIndex (w.transfer (E.next U))
  have h:=w.transfer (G.next U)
  have y:=k.transfer (G.next U)
  have j:=((z.div y).mul h).add a
  have v:=z.residue y
  have m:=(c.transfer (G.next H)).pick _ a.toMoves (fun i=>i.hj)
  have hit:=fun i:During (fun d:During D=>n d.i)=>mod_lt i.i.j (pos i.i.i)
  have tape:=(s.transfer G).pick _ j.toMoves
    (fun i=>lt_join ((Nat.div_lt_iff_lt_mul (pos _)).mpr i.i.hj) i.hj)
  refine m.snd.pair ?_
  refine (Can.pick _ tape v.toMoves hit).congr fun i=>?_
  simp only [song,id_eq,div_join i.hj,mod_join i.hj,smear]

abbrev Rooms (cl:Paint):=a (FrameTy cl)
def stage (cl:Paint)(n E t:Nat)(p:Festival)(x:Nat→Line):Nat→Cell (Rooms cl)
  | 0=>(Rooms cl).pad
  | j+1=>Tape.tab E (showRows cl (p.atBeat j) n t (p.play t x j))
variable {pV:ι→Festival} {E:ι→Nat}
theorem stage_read (ok:∀i,sound (n i) (l i) (pV i))
    (k:b.FreeWord d)(le:∀i,d i≤(pV i).beats)
    (rd:b.Access cl E n x)
    (done:b.Now (Rooms cl) fun i=>stage cl (n i) (E i) (t i) (pV i) (x i) (d i)):
    b.Access cl E n (fun i=>(pV i).play (t i) (x i) (d i)):=by
  intro κ q f u v g a y ha hy
  have table:=(done.transfer g).look a.toMoves
  have tag:=((done.transfer g).look (Can.wc 0)).fst.look y.toMoves
  exact ((k.transfer g).toMoves.branch (rd g a y ha hy)
    ((table.snd.look tag.fst).look tag.snd)).congr fun i=>by
    dsimp only
    generalize z:d (f i)=j
    cases j with
    |zero=>rfl
    |succ j=>
      have h:j<(pV (f i)).beats:=Nat.le_trans (Nat.le_of_eq z.symm) (le _)
      have zE:0<E (f i):=Nat.zero_lt_of_lt (ha i)
      simp only [stage,Tape.look_tab,ite_eq_left zE,ite_eq_left (ha i),showRows,ite_eq_left (hy i),Nat.succ_ne_zero,↓reduceIte]
      exact seat_read (s:=c cl) (t:=c cl) blockRipple _ (ok _ _ h).cover (hy i)
def programFee(N n t P:Nat)(r:Nat→Nat)(p:Festival):=
  p.beats+Bill.total (fun j=>N+phasePrice n t P (p.atBeat j) r) p.beats
theorem programFee_le {N n t P l:Nat}{p:Festival}{r:Nat→Nat}(u:0<t)(h:sound n l p)
    (mono:∀⦃i j⦄,i≤j→r i≤r j):
    programFee N n t P r p≤p.beats+p.beats*(N+P*t*n*(10+height t+r l)):=by
  rw [←Bill.constant]
  exact Nat.add_le_add_left (Bill.total_le fun j hj=>Nat.add_le_add_left (phasePrice_le u (h j hj) mono) _) _
theorem direct [Quarter] [PhaseLaw] [Venue.Char0] (ok:∀i,sound (n i) (l i) (pV i))
    (k:b.FreeWord t)(pos:∀i,0<t i)(w:b.FreeWord n)(u:b.FreeWord P)(d:b.FreeWord fun i=>(pV i).beats)

    (ready:(b.scan fun i=>(pV i).beats).Forms (fun j=>N j.i) (fun j=>n j.i) (fun j=>t j.i)
      (fun j=>(pV j.i).atBeat j.j))
    (rd:b.Access cl (fun i=>P i*t i) n x)(e:b.RateTableEngine r):
    b.Moves (fun i=>programFee (N i) (n i) (t i) (P i) (r i) (pV i)) (Rooms cl)
      (fun i=>stage cl (n i) (P i*t i) (t i) (pV i) (x i) (pV i).beats):=by
  let D i:=(pV i).beats
  let S i:=stage cl (n i) (P i*t i) (t i) (pV i) (x i)
  let A:=FreeReads.climbs b D (t:=Rooms cl) S
  have j:=climbIndex (t:=Rooms cl) d S
  let q:=b.climbs D (Rooms cl) S
  have g:q.FreeReads (b.scan D) id:=⟨Can.first.pair Can.second.fst,Small.self _⟩
  have h:q.Access cl (fun i=>P i.i*t i.i) (fun i=>n i.i) (fun i=>(pV i.i).play (t i.i) (x i.i) i.j):=
    stage_read (t:=fun i:During D=>t i.i) (fun i:During D=>ok i.i) j (fun i=>le_of_lt i.hj)
      (rd.transfer A) (tokenNow (t:=Rooms cl) b D S)
  refine repeatM (u:=fun i j=>N i+phasePrice (n i) (t i) (P i) ((pV i).atBeat j) (r i))
    d S (b.padNow (Rooms cl)) ?_
  exact beat (fun i:During D=>ok i.i i.j i.hj) (k.transfer A) (fun i=>pos i.i)
    (w.transfer A) (u.transfer A) ⟨ready.1.transfer g,ready.2.transfer g⟩ h (e.transfer A)
end
end
end OAI.PowerSaving.RAM.Bench
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor PowBlock Festival Ty DigitArith Spectral Pro9.B10.Sparse
noncomputable section
universe u
section
open Nat (le_of_lt mod_lt)
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {n t L:ι→Nat}
theorem wrapM {x y:ι→Line} (k:b.WordIn L t)(s:Small L t)
    (f:b.PolyMoves L (a sc) fun i=>Tape.tab (t i) (x i))
    (g:b.PolyMoves L (a sc) fun i=>Tape.tab (t i) (y i)):
    b.PolyMoves L (a sc) (fun i=>Tape.tab (t i) (cyclic (t i) (x i) (y i))):=by

  let b:Bench m ι:=⟨b.size,p w (p (a sc) (a sc)),fun i=>
    (t i,Tape.tab (t i) (x i),Tape.tab (t i) (y i))⟩
  refine (k.dry.pair (f.pair g)).pipe ?_
  have k:b.WordIn L t:=⟨Can.first,k.small⟩
  have f:b.PolyMoves L (a sc) (fun i=>Tape.tab (t i) (x i)):=Can.second.fst
  have g:b.PolyMoves L (a sc) (fun i=>Tape.tab (t i) (y i)):=Can.second.snd
  refine tabPoly k s _ ?_
  let E:=FreeReads.scan b t
  let D:=FreeReads.scan (b.scan t) (fun i=>t i.i)
  let G:=D.next E
  have j:=(scanIndex k).transfer D
  have v:=scanIndex (k.transfer E)
  have idx:=((j.add (k.transfer G)).sub v).residue (k.transfer G)
  have u:=(f.transfer G).pick _ idx.dry fun i=>mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.hj)
  have z:=(g.transfer G).pick _ v.dry fun i=>i.hj
  refine Pro8.Bare.sumScalar (k.transfer E) (s.reindex During.i)
    (fun i j=>x i.i (predAt (t i.i) i.j j)*y i.i j) ((u.mul z).congr ?_)
  intro i
  have l:=i.i.hj
  have h:=i.hj
  rw [predAt]
  split
  next e=>rw [show i.i.j+t i.i.i-i.j=i.i.j-i.j+t i.i.i by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  next e=>rw [Nat.mod_eq_of_lt (by omega)]
theorem fields {X:ι→Nat}{f:ι→Nat→PowBlock}
    (h:∀i,PowBlockCover (n i) (L i) (f i))(j:∀i,X i<n i)(cap:Small b.size n)
    (data:b.Now blockCellTy fun i=>blockCell (f i (X i))):
    b.FreeWord (fun i=>(f i (X i)).start) ∧ b.FreeWord (fun i=>(f i (X i)).seat) ∧
    b.FreeWord (fun i=>(f i (X i)).height) ∧ b.FreeWord (fun i=>(f i (X i)).load):=by
  have v:=cap.mono (G:=fun i=>(f i (X i)).load) fun i=>(h _).width (j i)
  exact ⟨⟨data.fst.fst.toPoly _,cap.mono fun i=>le_of_lt ((h i).leader _ (j i))⟩,
    ⟨data.fst.snd.toPoly _,cap.mono fun i=>(le_of_lt ((h i).place _ (j i))).via ((h i).width ((h i).leader _ (j i)))⟩,
    ⟨data.snd.fst.toPoly _,cap.mono fun i=>((h i).tall _ (j i)).via ((le_of_lt Nat.lt_two_pow_self).via (h i).volume)⟩,
    ⟨(data.snd.snd.len v).toPoly _,v⟩⟩
theorem mergeCells {X Y D r:ι→Nat}{f g:ι→Nat→PowBlock}
    (h:∀i,PowBlockCover (n i) (L i) (f i))(j:∀i,X i<n i)(cap:Small b.size n)
    (data:b.Now blockCellTy fun i=>blockCell (f i (X i)))
    (u:∀i,PowBlockCover (r i) (D i) (g i))(v:∀i,Y i<r i)(w:b.FreeWord r)
    (leaf:b.Now blockCellTy fun i=>blockCell (g i (Y i)))
    (lead:b.Now blockCellTy fun i=>blockCell (g i (g i (Y i)).start)):
    let z i:=(f i (X i)).fuse (g i (Y i)) (r i) (g i (g i (Y i)).start).load
    b.Moves (fun i=>(z i).load) blockCellTy fun i=>blockCell (z i):=by
  intro z
  obtain ⟨a,c,d,e⟩:=fields h j cap data
  obtain ⟨A,C,H,U⟩:=fields u v w.small leaf
  have B:=(fields u (fun i=>(u i).leader _ (v i)) w.small lead).2.2.2
  have m:b.FreeWord (fun i=>(z i).load):=e.mul U
  refine (((a.mul w).add A).toMoves.anyCost.pair ((c.mul B).add C).toMoves.anyCost).pair
    ((d.add H).toMoves.anyCost.pair (arrayNow (t:=Ty.w) m (fun i=>(z i).row) ?_))
  let R:=FreeReads.scan b (fun i=>(z i).load)
  have a:=scanIndex m
  have s:=U.transfer R
  have p (i:During (fun i=>(z i).load)):0<(g i.i (Y i.i)).load:=
    Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le _) i.hj:0<(f i.i (X i.i)).load*(g i.i (Y i.i)).load)
  have x i:=(Nat.div_lt_iff_lt_mul (p i)).mpr (show i.j<(f i.i (X i.i)).load*(g i.i (Y i.i)).load from i.hj)
  have y i:=mod_lt i.j (p i)
  have f':=(Moves.transfer data.snd.snd R).pick _ (a.div s).toMoves x
  have g':=(Moves.transfer leaf.snd.snd R).pick _ (a.residue s).toMoves y
  have P:=(cap.reindex During.i).mono fun i=>le_of_lt ((h i.i).read _ (j i.i) _ (x i))
  have Q:=(w.small.reindex During.i).mono fun i=>le_of_lt ((u i.i).read _ (v i.i) _ (y i))
  exact (f'.wmul (w.transfer R).toMoves (P.mul (w.transfer R).small)).wadd g' ((P.mul (w.transfer R).small).add Q)
end
section
open AxisCtx AxisStep
open Nat (lt_of_lt_of_le le_of_lt)
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {n t d N l a:ι→Nat}
  {r:ι→Axes} {p:ι→Phase} {q:ι→Nat→Phase}
def Margin (N n t:ι→Nat):Prop:=∀j:Nat,Dom N (fun i=>n i*(t i+2)^j)
omit F in
theorem Margin.span (h:Margin N n t):Dom N n:=by simpa only [Nat.pow_zero,Nat.mul_one] using h 0
omit F in
theorem Margin.array (h:Margin N n t)(j:Nat):
    Dom N (fun i=>n i+Bill.total (fun _=>(t i+2)^j) (n i)):=by
  simpa only [Bill.constant] using h.span.add (h j)
theorem bookAll [Quarter] [PhaseLaw] [Venue.Char0] (u:b.FreeWord n)(k:b.FreeWord t)(pos:∀i,0<t i)(room:Margin N n t)
    (z:b.Now sc fun i=>wheel (t i))
    (g:b.Now (Ty.a columnTy) fun i=>Tape.tab (n i) (header (t i) (p i))):
    b.Moves N (Ty.a matrixTy) fun i=>Tape.tab (n i) (liveCell (t i) (p i)):=by
  let E:=FreeReads.scan b n
  have s:=scanNow (t:=columnTy) (x:=fun i=>header (t i) (p i)) g
  obtain ⟨j,z⟩:=filter_paid (h:=fun v:During n=>(p v.i).dye v.j)
    (fun _=>pos _) ((k.transfer E).grain _) (Small.self _) (z.transfer E) (s.fst.snd.toPoly _)
  exact (arrayM (u:=fun i _=>(t i+2)^j) u _ ((s.fst.fst.anyCost.pair z).pair s.snd.anyCost)).weaken (room.array _)
def loomRows (t:Nat)(r:Axes)(q:Nat→Phase)(j:Nat):Nat→Cell columnTy:=
  header t (Phase.loom t r q j)
theorem fillCost (axis:b.AxisCtx l r)(ok:∀i j,j<l i→Phase.Bound (r i j) (a i) (q i j))
    (k:b.FreeWord t)
    (localData:(b.scan l).Now (Ty.a columnTy) fun d=>Tape.tab (r d.i d.j) (header (t d.i) (q d.i d.j)))
    (seed:b.Now columnTy fun i=>header (t i) Phase.idle 0):
    ∃j:Nat,b.Moves (fun i=>extent (r i) (l i)+extent (r i) (l i)*(t i+2)^j) (Ty.a columnTy) fun i=>Tape.tab (extent (r i) (l i)) (loomRows (t i) (r i) (q i) (l i)):=by
  let S i:=loomRows (t i) (r i) (q i)
  let U i j v:=((Phase.loom (t i) (r i) (q i) (j+1)).rows v).load
  have H i j (h:j≤l i):=Phase.bounded (r i) (q i) (l:=j) (t i) (fun v e=>ok i v (lt_of_lt_of_le e h))
  let B:=stepBench b l r columnTy S
  let R:=stepBench_reads b l r columnTy S
  let E:=R.next (FreeReads.scan b l)
  have T:=axis.part.transfer R
  have leaf:=axis.low (s:=columnTy) (t:=columnTy) S (F:=fun i j=>header (t i) (q i j)) localData
  have old:=(axis.stepBench_words (s:=columnTy) S).2.2
  have chief:=(localData.transfer R).pick _ leaf.snd.fst.fst
    (fun d=>(ok _ _ d.i.hj).cover.leader _ (axis.lower d))
  let L (d:AxisStep l r):=Phase.loom (t d.i.i) (r d.i.i) (q d.i.i) d.i.j
  have f (d:AxisStep l r):=(H d.i.i _ (le_of_lt d.i.hj))
  have g (d:AxisStep l r):=ok _ _ d.i.hj
  have x:B.FreeWord fun i=>(L i).src (stepHigh i):=⟨old.fst.fst.toPoly _,
    (axis.extent_small.reindex During.i).mono fun i=>le_of_lt ((f i).index _ (axis.smaller i))⟩
  have y:B.FreeWord fun i=>(q i.i.i i.i.j).src (stepLow i):=⟨leaf.fst.fst.toPoly _,
    T.small.mono fun i=>le_of_lt ((g i).index _ (axis.lower i))⟩
  have costs:=mergeCells (b:=B) (X:=stepHigh) (Y:=stepLow) (fun i=>(f i).cover) axis.smaller
    (axis.extent_small.reindex During.i) old.snd (fun i=>(g i).cover) axis.lower T leaf.snd chief.snd
  have ht:=k.transfer E
  obtain ⟨j,c⟩:=wrapM (x:=fun i=>(L i).dye (stepHigh i)) (y:=fun i=>(q i.i.i i.i.j).dye (stepLow i))
    (ht.grain _) (Small.self _) (old.fst.snd.toPoly _) (leaf.fst.snd.toPoly _)
  refine ⟨j,axis.climbPaid 1 (s:=columnTy) (W:=fun i=>(t i+2)^j) (U:=U) S seed
    (fun i v e=>Nat.le_of_eq ((H i _ e).cover.total.trans (Nat.one_mul _).symm)) ?_⟩
  exact ((((x.mul T).add y).toMoves.anyCost.pair c).fork costs)
end
section
open AxisCtx
open Nat (le_add_right)
variable [F:Venue] {m:Bool} {ι κ:Type u} {b:Bench m ι} {n t d N l a:ι→Nat}
  {r:ι→Axes} {p:ι→Nat→Festival} {q:ι→Nat→Phase} {P:ι→Nat} {cl:Paint} {x:ι→Nat→Line} {rt:ι→Nat→Nat}
theorem startHeader (k:b.FreeWord t):
    b.Moves t columnTy fun i=>header (t i) Phase.idle 0:=by
  have h:b.Moves t (Ty.a sc) (fun i=>Tape.tab (t i) (Phase.unit 1)):=
    arrayNow k _ (Can.branch Can.second Can.one Can.zero)
  have g:b.Now (Ty.a w) (fun _=>Tape.tab 1 (fun _=>0)):=
    (arrayNow (t:=w) (.wc 1) (fun _ _=>0) (Can.wc 0)).weaken (Dom.const _ _)
  exact ((Can.wc 0).pair h).pair (((Can.wc 0).pair (Can.wc 0)).pair ((Can.wc 0).pair g.anyCost))
theorem booked [Quarter] [PhaseLaw] [Venue.Char0] (axis:b.AxisCtx l r)(w:b.FreeWord fun i=>extent (r i) (l i))
    (ok:∀i j,j<l i→Phase.Bound (r i j) (a i) (q i j))
    (k:b.FreeWord t)(pos:∀i,0<t i)
    (localData:(b.scan l).Now (Ty.a columnTy) fun d=>Tape.tab (r d.i d.j) (header (t d.i) (q d.i d.j)))
    (room:Margin N (fun i=>extent (r i) (l i)) t)(spin:b.Now sc fun i=>wheel (t i)):
    b.Forms N (fun i=>extent (r i) (l i)) t (fun i=>Phase.loom (t i) (r i) (q i) (l i)):=by
  let Y i:=header (t i) Phase.idle 0
  let E:=FreeReads.extend b (t:=columnTy) Y
  have ht:Dom N t:=(room 1).trans (Dom.of_le fun i=>
    (le_add_right _ _).via (by rw [Nat.pow_one];exact Nat.le_mul_of_pos_left _ (axis.good i).extent_pos))
  obtain ⟨j,h⟩:=fillCost (axis.transfer E) ok (k.transfer E) (localData.transfer (scanInstant E))
    (newestMoves b (t:=columnTy) Y)
  have a:=Can.bind ((startHeader k).weaken ht) (h.weaken (room.span.add (room j)))
  let X i:=Tape.tab (extent (r i) (l i)) (loomRows (t i) (r i) (q i) (l i))
  let G:=FreeReads.extend b (t:=Ty.a columnTy) X
  exact ⟨a,Can.bind a (bookAll (p:=fun i=>Phase.loom (t i) (r i) (q i) (l i)) (w.transfer G) (k.transfer G)
    pos room (spin.transfer G) (newestMoves b (t:=Ty.a columnTy) X))⟩
abbrev rollTy:=Ty.a (Ty.a columnTy)
def roll (t n:Nat)(p:Festival):Cell rollTy:=Tape.tab p.beats fun j=>Tape.tab n (header t (p.atBeat j))
structure Band (b:Bench m ι)(t l d a:ι→Nat)(r:ι→Axes)(p:ι→Nat→Festival):Prop where
  axis:b.AxisCtx l r
  length:b.FreeWord d
  side:b.FreeWord t
  pos:∀i,0<t i
  sound:∀i,sync (r i) (l i) (d i) (a i) (p i)
  stock:(b.scan l).Now rollTy fun j=>roll (t j.i) (r j.i j.j) (p j.i j.j)
theorem Band.transfer {c:Bench m κ} {f:κ→ι}(h:b.Band t l d a r p)(e:c.FreeReads b f):
    c.Band (t∘f) (l∘f) (d∘f) (a∘f) (r∘f) (p∘f):=
  ⟨h.axis.transfer e,h.length.transfer e,h.side.transfer e,fun _=>h.pos _,fun _=>h.sound _,
   h.stock.transfer (scanInstant e)⟩
theorem Band.program [Quarter] [PhaseLaw] [Venue.Char0](h:b.Band t l d a r p)
    (room:Margin N (fun i=>extent (r i) (l i)) t)(w:b.FreeWord fun i=>extent (r i) (l i))
    (u:b.FreeWord P)(rd:b.Access cl (fun i=>P i*t i) (fun i=>extent (r i) (l i)) x)
    (e:b.RateTableEngine rt)(spin:b.Now sc fun i=>wheel (t i)):
    let Q i:=weave (t i) (r i) (l i) (d i) (p i)
    b.Moves (fun i=>programFee (N i) (extent (r i) (l i)) (t i) (P i) (rt i) (Q i)) (Rooms cl)
      (fun i=>stage cl (extent (r i) (l i)) (P i*t i) (t i) (Q i) (x i) (d i)):=by
  intro Q
  let E:=FreeReads.scan b d
  let R:=FreeReads.scan (b.scan d) (fun i=>l i.i)
  have hb:=h.transfer E
  refine direct (pV:=Q) (fun i=>(h.sound i).cover _) h.side h.pos w u h.length ?_ rd e
  have g:(b.scan d).FreeWord (fun i=>extent (r i.i) (l i.i)):=w.transfer E
  refine booked (q:=fun i:During d=>fun j=>(p i.i j).atBeat i.j) hb.axis g
    (fun i=>(h.sound i.i).atStep i.hj) hb.side hb.pos ?_ ?_ (spin.transfer E)
  · exact Can.pick (t:=Ty.a columnTy) (n:=fun i:During (fun i:During d=>l i.i)=>(p i.i.i i.j).beats)
      (fun i j=>Tape.tab (r i.i.i i.j) (header (t i.i.i) ((p i.i.i i.j).atBeat j)))
      hb.stock ((scanIndex h.length).transfer R).toMoves (fun i=>by rw [(h.sound _ _ i.hj).2];exact i.i.hj)
  intro j;obtain ⟨c,h⟩:=room j;exact ⟨c,fun _=>h _⟩
end
end
end OAI.PowerSaving.RAM.Bench
end


section
namespace OAI.PowerSaving.AxisTensor.Notch
open RAM DigitArith Modulus
open Nat (le_refl le_of_lt mod_lt lt_succ_self sub_add_cancel)
def reduced (r:Axes):Axes:=fun i=>r i-1
def count (r:Axes)(l:Nat):=extent (reduced r) l
def slot (q d k:Nat):=if k%2=0 then d%(q-1) else q-1
def tap (r:Axes):Nat→Nat→Nat→Nat
  |0,_,_=>0
  |l+1,d,k=>crtJoin (extent r l) (r l) (tap r l (d/(r l-1)) (k/2)) (slot (r l) d k)
structure Safe (r:Axes)(l:Nat):Prop where
  split:CoprimeAxes r l
  large:∀i<l,4≤r i
  prime:∀i<l,Supply.Bare (r i)
variable {r:Axes}{l d k:Nat}
theorem Safe.cut (h:Safe r (l+1)):Safe r l:=
  ⟨h.split.cut (Nat.le_succ _),fun _ e=>h.large _ (Nat.lt_succ_of_lt e),fun _ e=>h.prime _ (Nat.lt_succ_of_lt e)⟩
theorem Safe.labels (h:Safe r l):Splits (reduced r) l:=by
  intro i e;have:=h.large _ e;unfold reduced;omega
theorem Safe.power (h:Safe r l):4^l≤extent r l:=by
  induction l with
  |zero=>exact le_refl _
  |succ l ih=>rw [Nat.pow_succ,extent];exact Nat.mul_le_mul (ih h.cut) (h.large _ (lt_succ_self _))
theorem Safe.count_le (_h:Safe r l):count r l≤extent r l:=
  extent_mono_axes _ fun _ _=>Nat.sub_le _ _
theorem Safe.density (h:Safe r l){K:Nat}(a:∀i<l,K≤r i):
    K*extent r l≤K*count r l+l*extent r l:=by
  induction l with
  |zero=>simp [count,extent]
  |succ l ih=>
    have y:=Nat.mul_le_mul_right (r l) (ih h.cut fun i e=>a _ (Nat.lt_succ_of_lt e))
    have u:=Nat.mul_le_mul (a l (lt_succ_self _)) h.cut.count_le
    rw [Nat.mul_comm (r l)] at u
    have p:r l=r l-1+1:=(sub_add_cancel (le_of_lt (h.prime l (lt_succ_self _)).1)).symm
    have e:K*count r l*r l=K*(count r l*(r l-1))+K*count r l:=by
      rw [←Nat.mul_assoc,←Nat.mul_succ];exact congrArg (K*count r l*·) p
    rw [Nat.add_mul,e,Nat.mul_assoc K,Nat.mul_assoc l] at y
    change K*(extent r l*r l)≤K*(count r l*(r l-1))+(l+1)*(extent r l*r l)
    rw [Nat.succ_mul];omega
theorem Safe.bd (h:Safe r l)(d k:Nat):tap r l d k<extent r l:=by
  cases l with
  | zero=>exact Nat.one_pos
  | succ=>exact mod_lt _ h.split.good.extent_pos
theorem enter_zero (r:Axes)(l:Nat):tap r l 0 0=0:=by
  induction l with
  | zero=>rfl
  | succ l ih=>simp [tap,slot,crtJoin,ih]
theorem slot_bd {q:Nat}(h:1<q)(d k:Nat):slot q d k<q:=by
  unfold slot;have:=mod_lt d (show 0<q-1 by omega);split <;>omega
theorem Safe.isolate (h:Safe r l){e:Nat}(i:d<count r l)(j:e<count r l)(b:k<2^l)
    (u:tap r l d k=tap r l e 0):d=e ∧ k=0:=by
  induction l generalizing d e k with
  | zero=>exact ⟨(Nat.lt_one_iff.mp i).trans (Nat.lt_one_iff.mp j).symm,Nat.lt_one_iff.mp b⟩
  | succ l ih=>
    have w:1<r l:=(h.prime _ (lt_succ_self _)).1
    rw [tap,tap] at u
    obtain ⟨x,y⟩:=crtJoin_inj (h.split.apart _ (lt_succ_self _)).symm
      (h.cut.bd _ _) (h.cut.bd _ _) (slot_bd w _ _) (slot_bd w _ _) u
    have a:k%2=0 ∧ d%(r l-1)=e%(r l-1):=by
      have:=mod_lt e (show 0<r l-1 by omega);simp only [slot,Nat.zero_mod,↓reduceIte] at y
      split at y <;>omega
    rw [Nat.pow_succ] at b
    obtain ⟨z,v⟩:=ih h.cut (h.labels.div_lt i) (h.labels.div_lt j)
      ((Nat.div_lt_iff_lt_mul (by decide)).mpr b) x
    change d/(r l-1)=e/(r l-1) at z
    exact ⟨by rw [←Nat.div_add_mod d (r l-1),←Nat.div_add_mod e (r l-1),z,a.2],by omega⟩
end OAI.PowerSaving.AxisTensor.Notch
namespace OAI.PowerSaving.AxisTensor.Notch
open RAM RAM.SumRing Venue DigitArith Spectral Modulus
noncomputable section
variable [F:Venue] {r:Axes}{l d k m:Nat}{z:F.K}
def sign : Nat→Nat→F.K
  |0,_=>1
  |j+1,k=>sign j (k/2)*(if k%2=0 then 1 else -1)
theorem sign0 (l:Nat):sign (F:=F) l 0=1:=by
  induction l with
  |zero=>rfl
  |succ l ih=>simp [sign,ih,mul_one]
def decode (r:Axes)(l:Nat)(x:Line)(d:Nat):=
  S (fun k=>sign l k*x (tap r l d k)) (2^l)
theorem clean {x:Line}(h:∀k<2^l,k≠0→x (tap r l d k)=0):
    decode r l x d=x (tap r l d 0):=by
  rw [decode,S_pick (Nat.two_pow_pos l) (fun k a b=>by rw [h _ a b,mul_zero]),sign0,one_mul]
theorem Safe.head (h:Safe r l)(c:F.K):decode r l (Phase.unit c) 0=c:=by
  have e:0<count r l:=h.labels.extent_pos
  rw [clean (x:=Phase.unit c) (fun k a b=>ite_eq_right (fun w=>b
    (h.isolate e e a (w.trans (enter_zero _ _).symm)).2)),enter_zero]
  exact ite_eq_left rfl
def weight (r:Axes)(l:Nat)(z:F.K)(m d:Nat):=
  S (fun k=>sign l k*z^(tap r l d k*m)) (2^l)
theorem join {n q:Nat}(hz:z^(n*q)=1)(a b m:Nat):
    z^(crtJoin n q a b*m)=(z^q)^(a*m)*(z^n)^(b*m):=by
  rw [crtJoin,powStride,power_mod hz,←powStride,Nat.add_mul,pow_add,
    Nat.mul_comm a q,Nat.mul_comm b n,Nat.mul_assoc,Nat.mul_assoc,powStride z q,powStride z n]
theorem next_weight (hz:z^extent r (l+1)=1)(m d:Nat):
    weight r (l+1) z m d=weight r l (z^r l) m (d/(r l-1))*
    ((z^extent r l)^(d%(r l-1)*m)-(z^extent r l)^((r l-1)*m)):=by
  rw [weight,weight,Nat.pow_succ,blocks,S_mul]
  refine S_congr fun k _=>?_
  rw [show 2=1+1 from rfl,next,show 1=0+1 from rfl,next,start,add_comm 0,add_zero]
  simp only [sign,tap,slot,div_join (by decide:0<2),mod_join (by decide:0<2),
    div_join (by decide:1<2),mod_join (by decide:1<2),join hz,show ¬(1:Nat)=0 by decide,↓reduceIte,Nat.zero_add,
    sub_eq_add_neg,left_distrib,mul_one,mul_neg,neg_mul,mul_assoc]
theorem Safe.live (h:Safe r l)(hz:z^extent r l=1)(w:weight r l z m d≠0):
    m.R118Apart (extent r l):=by
  induction l generalizing z d with
  |zero=>exact Nat.r118Apart_one_right _
  |succ l ih=>
    rw [next_weight hz] at w
    have a:=ih (z:=z^r l) (d:=d/(r l-1)) h.cut
      (by rw [←powStride,Nat.mul_comm];exact hz) (by intro e;rw [e,zero_mul] at w;contradiction)
    refine a.mul_right (Supply.cop (h.prime _ (Nat.lt_succ_self _)) ?_).symm
    rintro ⟨u,e⟩
    have s (j:Nat):(z^extent r l)^(j*m)=1:=by
      rw [e,Nat.mul_left_comm,powStride,←powStride z]
      change (z^extent r (l+1))^(j*u)=1
      rw [hz,one_pow]
    rw [s,s,diagonal,mul_zero] at w
    contradiction
end
end OAI.PowerSaving.AxisTensor.Notch
namespace OAI.PowerSaving.AxisTensor.Notch
open RAM RAM.SumRing Venue DigitArith Spectral
noncomputable section
variable [F:Venue] [Venue.Char0] {r:Axes}{l d:Nat}{z:F.K}
theorem Safe.restore (h:Safe r l)(hz:PrimRoot z (extent r l))(x:Line)(d:Nat):
    decode r l x d=(Nat.cast (extent r l):F.K)⁻¹*
      S (fun m=>weight r l z⁻¹ m d*freq (extent r l) z x m) (extent r l):=by
  simp only [weight,decode,S_mul]
  rw [S_comm,S_lmul]
  refine S_congr fun j _=>?_
  have e:=freq_inv hz x _ (h.bd d j)
  rw [←e,mul_left_comm]
  exact congrArg ((Nat.cast (extent r l):F.K)⁻¹*·)
    (by rw [freq,S_lmul];exact S_congr fun _ _=>(mul_assoc ..).symm)
theorem Safe.preserves (h:Safe r l)(hz:PrimRoot z (extent r l)){x y:Line}
    (u:∀v,PrimRoot v (extent r l)→Phase.val (extent r l) v x=Phase.val (extent r l) v y)(d:Nat):
    decode r l x d=decode r l y d:=by
  rw [h.restore hz,h.restore hz]
  apply congrArg ((Nat.cast (extent r l):F.K)⁻¹*·)
  refine S_congr fun m _=>?_
  by_cases b:weight r l z⁻¹ m d=0
  · rw [b,zero_mul,zero_mul]
  have t:=u _ (prim_pow_coprime hz (h.live hz.inv.pow_eq_one b))
  simp only [Phase.val,freq,Nat.one_mul,←powStride] at t
  exact congrArg (weight r l z⁻¹ m d*·) t
end
end OAI.PowerSaving.AxisTensor.Notch
namespace OAI.PowerSaving.AxisTensor.Notch
open RAM RAM.SumRing Venue DigitArith Spectral Modulus PrimeList
theorem deck_prime {n:Nat}(j:Nat):∀i<(deck n j).l, Supply.Bare ((deck n j).q i):=by
  induction j with
  | zero=>exact fun _ h=>absurd h (Nat.not_lt_zero _)
  | succ j ih=>
    rw [deck];generalize deck n j=x at ih;split
    next h=>
      intro i hi
      change i<x.l+1 at hi
      change Supply.Bare (if i=x.l then j*2+1 else x.q i)
      split
      · exact ⟨Nat.le_of_succ_le h.1.2.1,h.1.2.2⟩
      next e=>exact ih _ (by omega)
    · exact ih
end OAI.PowerSaving.AxisTensor.Notch
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor Notch DigitArith Ty
noncomputable section
universe u
section
open Nat (lt_of_lt_of_le le_of_lt)
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {l t:ι→Nat}{r:ι→Axes}
def chip (r:Axes)(l d k:Nat):Cell (p w sc):=(tap r l d k,sign l k)
def taps (t:Nat)(r:Axes)(l:Nat):=Tape.tab t fun d=>Tape.tab t (chip r l d)
def walkTy:=p w (p w (a (a (p w sc))))
def walk (t:Nat)(r:Axes)(l:Nat):Cell walkTy:=(extent r l,count r l,taps t r l)
theorem walk_paid (k:b.PolyWord t)(h:b.AxisCtx l r)(u:∀i,Safe (r i) (l i)):
    b.Computes walkTy (fun i=>walk (t i) (r i) (l i)):=by
  let X:=fun i=>walk (t i) (r i)
  refine loop (h.high.grain _) X ?_ ?_
  · refine (Can.wc 1).pair ((Can.wc 1).pair ?_)
    refine tab (t:=a (p w sc)) k (fun i d=>Tape.tab (t i) (chip (r i) 0 d)) ?_
    exact tab (b:=b.scan t) (t:=p w sc) (k.transfer (FreeReads.scan b t)) (fun i=>chip (r i.i) 0 i.j) ((Can.wc 0).pair Can.one)
  let B:=b.climbs l walkTy X
  let E:=FreeReads.climbs b l X
  let A:B.FreeReads (b.scan l) id:=Pro8.Bare.scanStep ..
  have q:=(h.part.transfer A).grain B.size
  have ext:B.PolyWord fun i=>extent (r i.i) i.j:=⟨Can.second.snd.fst,h.extent_small⟩
  have c:B.PolyWord fun i=>count (r i.i) i.j:=
    ⟨Can.second.snd.snd.fst,h.extent_small.mono fun i=>extent_mono_axes _ fun _ _=>Nat.sub_le _ _⟩
  let v:=k.transfer E
  refine (ext.mul q).dry.pair (((c.mul (q.sub (.wc 1))).dry).pair ?_)
  refine tab (t:=a (p w sc)) v (fun i d=>Tape.tab (t i.i) (chip (r i.i) (i.j+1) d)) ?_
  let R:=FreeReads.scan B (fun i=>t i.i)
  let G:=FreeReads.scan (B.scan (fun i=>t i.i)) (fun i=>t i.i.i)
  let Z:=G.next R
  let Q:=q.transfer Z
  have d:=(scanIndex v).transfer G
  have f:=scanIndex (v.transfer R)
  have prev:B.Computes (a (a (p w sc))) fun i=>taps (t i.i) (r i.i) i.j:=Can.second.snd.snd.snd
  have D:=d.div (Q.sub (.wc 1))
  have y:=Can.pick (graded:=true) (t:=a (p w sc)) (fun i d=>Tape.tab (t i.i.i.i) (chip (r i.i.i.i) i.i.i.j d)) (prev.transfer Z) D.dry
    (fun i=>Nat.lt_of_le_of_lt (Nat.div_le_self ..) i.i.hj)
  have m0:=Can.pick (graded:=true) (t:=p w sc) _ y (f.div (.wc 2)).dry fun i=>Nat.lt_of_le_of_lt (Nat.div_le_self ..) i.hj
  have s:=(ext.transfer Z)
  have j:=f.residue (.wc 2)
  have g:=(Q.sub (.wc 1))
  have e:((B.scan fun i=>t i.i).scan fun i=>t i.i.i).PolyWord
      (fun i=>slot (r i.i.i.i i.i.i.j) i.i.j i.j):=
    ⟨PolyCan.branch j.dry (d.residue g).dry g.dry,Q.small.mono fun i=>le_of_lt (slot_bd
      ((u _).prime _ i.i.i.hj).1 _ _)⟩
  have prevW:((B.scan fun i=>t i.i).scan fun i=>t i.i.i).PolyWord
      (fun i=>tap (r i.i.i.i) i.i.i.j (i.i.j/(r i.i.i.i i.i.i.j-1)) (i.j/2)):=
    ⟨m0.fst,s.small.mono fun i=>le_of_lt (Safe.bd
      ⟨(u _).split.cut (le_of_lt i.i.i.hj),fun _ b=>(u _).large _ (lt_of_lt_of_le b (le_of_lt i.i.i.hj)),
       fun _ b=>(u _).prime _ (lt_of_lt_of_le b (le_of_lt i.i.i.hj))⟩ _ _)⟩
  exact tab (b:=B.scan fun i=>t i.i) (t:=p w sc) (v.transfer R) (fun i=>chip (r i.i.i) (i.i.j+1) i.j) ((((prevW.mul Q).add (e.mul s)).residue (s.mul Q)).dry.pair
    (m0.snd.mul (PolyCan.branch j.dry Can.one (PolyCan.neg Can.one))))
end
section
open SumRing
open Nat (lt_of_lt_of_le le_of_lt)
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {l t d n k:ι→Nat}{r:ι→Axes}
omit F in
theorem width_mask {r:Axes}{l:Nat}(z:Safe r l):2^l≤extent r l:=
  Nat.le_trans (Nat.pow_le_pow_left (by decide:2≤4) _) z.power
theorem chip_paid {W:ι→Nat}{g:Bool}
    (H:Can m b.size b.tray (a (a (p w sc))) b.env (fun i=>taps (t i) (r i) (l i)) W g)
    (D:Can m b.size b.tray w b.env d W g) (K:Can m b.size b.tray w b.env k W g)
    (hd:∀i,d i<t i)(hk:∀i,k i<t i):
    Can m b.size b.tray (p w sc) b.env (fun i=>chip (r i) (l i) (d i) (k i)) W g:=
  Can.pick _ (Can.pick (t:=a (p w sc)) (n:=t) (fun i j=>Tape.tab (t i) (chip (r i) (l i) j)) H D hd) K hk
theorem restore_live {cl:Paint}{P p0 j:ι→Nat}{x:ι→Nat→Line}
    (G:∀i,Safe (r i) (l i)) (T:∀i,t i=extent (r i) (l i))(K:b.FreeWord t)
    (H:b.Now (a (a (p w sc))) fun i=>taps (t i) (r i) (l i))
    (D:b.FreeWord d)(hd:∀i,d i<t i)(M:b.FreeWord fun i=>2^l i)
    (R:b.FreeWord p0)(iR:∀i,p0 i<P i)(J:b.FreeWord j)(iJ:∀i,j i<n i)
    (X:b.Access cl (fun i=>P i*t i) n x):
    b.Moves (fun i=>2^l i) (c cl) (fun i=>decode (r i) (l i) (fun v=>x i (p0 i*t i+v) (j i)) (d i)):=by
  refine sweep M (fun i=>S (fun k=>sign (l i) k*x i (p0 i*t i+tap (r i) (l i) (d i) k) (j i))) Can.zero ?_
  intro C E _ k old
  have y:=chip_paid (b:=C) (H.transfer E) (D.transfer E).toMoves k.toMoves
    (fun _=>hd _) (fun i=>lt_of_lt_of_le i.hj ((width_mask (G _)).via (Nat.le_of_eq (T _).symm)))
  have v (i:During fun i=>2^l i):tap (r i.i) (l i.i) (d i.i) i.j<t i.i:=by rw [T];exact (G _).bd _ _
  have a:C.FreeWord (fun i=>tap (r i.i) (l i.i) (d i.i) i.j):=
    ⟨y.fst.toPoly _,(K.transfer E).small.mono fun i=>le_of_lt (v i)⟩
  exact old.add (y.snd.mul (X E (((R.mul K).transfer E).add a) (J.transfer E) (fun i=>lt_join (iR _) (v i)) (fun _=>iJ _)))
end
end
end OAI.PowerSaving.RAM.Bench

namespace OAI.PowerSaving.AxisTensor.Sheet
open RAM RAM.SumRing Venue Spectral Phase Notch DigitArith ReelKit
open Nat (mod_lt)
noncomputable section
variable [F:Venue] {t l:Nat}{r:Axes}{z w:F.K}
theorem roots [Venue.Char0] (p:0<t)(h:PrimRoot z t)(e:w^t=1):
    ∃j,j<t ∧ z^j=w:=by
  apply Classical.byContradiction
  intro a
  have y (i:Nat)(u:i<t):freq t z⁻¹ (fun j=>w^j) i=0:=by
    exact (S_congr (f:=fun j=>z⁻¹^(i*j)*w^j) (fun j _=>by rw [powStride,←mul_pow])).trans
      (off_grid h u (fun v=>a ⟨i,u,v⟩) e)
  have i:=freq_inv h.inv (fun j=>w^j) 0 p
  have f:=freq_congr (y:=fun _=>0) y (z⁻¹)⁻¹
  rw [f,pow_zero,freq,S_null (fun _ _=>mul_zero _),mul_zero] at i
  exact zero_ne_one i
theorem invariant [Venue.Char0] (p:0<t)(h:PrimRoot z t)(e:PrimRoot w t)(x:F.K→F.K):
    P (fun j=>x (w^j)) t=P (fun j=>x (z^j)) t:=by
  obtain ⟨m,_,rfl⟩:=roots p h e.pow_eq_one
  let f i:=m*i%t
  have u i:z^(f i)=(z^m)^i:=(power_mod h.pow_eq_one _).trans (powStride ..)
  have a:Port t t f:=⟨fun _ _=>mod_lt _ p,fun i b j c d=>e.pow_inj b c
    (by rw [←u,d,u])⟩
  exact (P_congr fun _ _=>congrArg x (u _).symm).trans (a.reorder fun j=>x (z^j))
end
end OAI.PowerSaving.AxisTensor.Sheet
namespace OAI.PowerSaving.AxisTensor.Sheet
open RAM RAM.SumRing Venue Spectral Notch DigitArith ReelKit
open Nat (mod_lt)
noncomputable section
variable [F:Venue] {t l:Nat}{r:Axes}{z:F.K}
def mono (t i:Nat)(c:F.K):Line:=fun j=>if j=i%t then c else 0
def add (x y:Line):Line:=fun j=>x j+y j
def scale (a:F.K)(x:Line):Line:=fun j=>a*x j
def collect (n:Nat)(x:Nat→Line):Line:=fun j=>S (fun i=>x i j) n
def fold (t:Nat)(x:Nat→Line):Nat→Line
  |0=>Phase.unit 1
  |n+1=>cyclic t (fold t x n) (x n)
def scramble (t d:Nat)(x:Line):Line:=collect t fun j=>mono t (d*j) (x j)
def rest (t:Nat)(x:Line):Line:=fold t (fun j=>scramble t (j+2) x) (t-1)
def rem (r:Axes)(l:Nat)(t:Nat)(x:Line):F.K:=decode r l (cyclic t x (rest t x)) 0
open Phase
theorem monomial (p:0<t)(h:z^t=1)(j:Nat)(c:F.K):val t z (mono t j c)=z^j*c:=by
  rw [val,freq,S_pick (mod_lt j p) (fun k _ e=>by rw [mono,ite_eq_right e,mul_zero]),Nat.one_mul,power_mod h,
      mono,ite_eq_left rfl]
theorem plus (t:Nat)(z:F.K)(x y:Line):val t z (add x y)=val t z x+val t z y:=by
  simp only [val,freq,add,left_distrib,S_add]
theorem scalar (t:Nat)(z a:F.K)(x:Line):val t z (scale a x)=a*val t z x:=by
  simp only [val,freq,scale,S_lmul]
  exact S_congr fun _ _=>mul_left_comm ..
theorem timesC (h:z^t=1)(x y:Line):val t z (cyclic t x y)=val t z x*val t z y:=freq_cyclic h x y _
theorem collected (t:Nat)(z:F.K)(n:Nat)(x:Nat→Line):val t z (collect n x)=S (fun i=>val t z (x i)) n:=by
  simp only [val,freq,collect,S_lmul]
  exact S_comm _ _ _
theorem folded (p:0<t)(h:z^t=1)(x:Nat→Line)(n:Nat):
    val t z (fold t x n)=P (fun i=>val t z (x i)) n:=by
  induction n with
  | zero=>exact value p z 1
  | succ n ih=>rw [fold,timesC h,ih];rfl
theorem scrambled (p:0<t)(h:z^t=1)(x:Line)(d:Nat):
    val t z (scramble t d x)=val t (z^d) x:=by
  rw [scramble,collected,val,freq]
  exact S_congr fun j _=>by rw [monomial p h,Nat.one_mul,powStride]
theorem full (p:0<t)(h:z^t=1)(x:Line):
    val t z (cyclic t x (rest t x))=P (fun j=>val t (z^j) x) t:=by
  cases t with
  | zero=>contradiction
  | succ k=>
    rw [timesC h,rest,folded p h,P_front]
    simp only [Nat.succ_sub_one,scrambled p h,pow_zero]
    have v:=P_front (fun j=>val (k+1) (z^(j+1)) x) k
    rw [times,h,pow_one,mul_comm] at v
    exact v.symm
end
end OAI.PowerSaving.AxisTensor.Sheet
namespace OAI.PowerSaving.AxisTensor.Sheet
open RAM RAM.SumRing Venue Spectral Notch DigitArith ReelKit Phase
noncomputable section
variable [F:Venue] [Venue.Char0] {t l:Nat}{r:Axes}{z:F.K}
theorem reduced (a:Safe r l)(e:t=extent r l)(h:PrimRoot z t)(x:Line):
    rem r l t x=val t z (cyclic t x (rest t x)):=by
  subst t
  let p:=a.split.good.extent_pos
  let c:=val (extent r l) z (cyclic (extent r l) x (rest (extent r l) x))
  exact (a.preserves h (y:=Phase.unit c) (fun v u=>by
    rw [value p]
    unfold c
    rw [full p h.pow_eq_one,full p u.pow_eq_one]
    exact invariant p h u (fun w=>val (extent r l) w x)) 0).trans (a.head c)
end
end OAI.PowerSaving.AxisTensor.Sheet
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor Notch Sheet Ty Spectral ReelKit
noncomputable section
universe u
section
variable [F:Venue] {m:Bool} {ι κ:Type u} {b:Bench m ι} {q:Bench m κ}{f:κ→ι}
  {l t n d:ι→Nat}{r:ι→Axes}{x y:ι→Line}{a0:ι→F.K}
def Ink (b:Bench m ι)(t:ι→Nat)(x:ι→Line):Prop:=b.Computes (a sc) fun i=>Tape.tab (t i) (x i)
namespace Ink
theorem keep {s:Ty}{X:ι→Cell s}(u:b.Computes s X)
    (g:∀{c:Bench m ι},c.PolyReads b id→c.Computes s X→c.Ink t y):b.Ink t y:=
  (Can.id.pair u).pipe (g (c:=b.extend s X) ⟨Can.first,Small.self _⟩ Can.second)
theorem move (u:b.Ink t x)(g:q.PolyReads b f):q.Ink (fun i=>t (f i)) (fun i=>x (f i)):=pull g u
theorem cell (u:b.Ink t x)(k:b.PolyWord t):(b.scan t).Computes sc (fun i=>x i.i i.j):=
  Can.pick (n:=fun i:During t=>t i.i) (t:=sc) (fun i=>x i.i) (show (b.scan t).Computes (a sc) _ from u.move (.scan ..)) (scanIndex k).dry During.hj
theorem atom (k:b.PolyWord t)(u:b.Computes sc a0):b.Ink t fun i=>Phase.unit (a0 i):=
  tab k _ (Computes.ite (Decides.eq (scanIndex k) (.wc 0)) (pull (.scan ..) u) Can.zero)
theorem point (k:b.PolyWord t)(j:b.PolyWord d)(u:b.Computes sc a0):b.Ink t fun i=>mono (t i) (d i) (a0 i):=
  tab k _ (Computes.ite (Decides.eq (scanIndex k) (draw (.scan ..) (j.residue k))) (pull (.scan ..) u) Can.zero)
theorem plus (u:b.Ink t x)(k:b.PolyWord t)(v:b.Ink t y):b.Ink t fun i=>Sheet.add (x i) (y i):=by
  refine keep (Can.pair u v) ?_
  intro c E z
  have h:=draw E k
  exact tab h _ ((cell z.fst h).add (cell z.snd h))
theorem times (u:b.Ink t x)(k:b.PolyWord t)(v:b.Ink t y):b.Ink t fun i=>cyclic (t i) (x i) (y i):=
  wrapM k k.small u v
theorem scaled (u:b.Ink t x)(k:b.PolyWord t)(v:b.Computes sc a0):b.Ink t fun i=>scale (a0 i) (x i):=by
  refine keep (Can.pair u v) ?_
  intro c E z
  have h:=draw E k
  exact tab h _ ((pull (.scan ..) z.snd).mul (cell z.fst h))

theorem reduce (k:b.PolyWord t)(j:b.PolyWord n)(X Y:ι→Nat→Line)
    (u:(b.scan n).Ink (fun i=>t i.i) fun i=>X i.i i.j)
    (start:b.Ink t (fun i=>Y i 0))
    (step:∀{c:Bench m (During n)},c.PolyWord (fun i=>t i.i)→
      c.Ink (fun i=>t i.i) (fun i=>Y i.i i.j)→c.Ink (fun i=>t i.i) (fun i=>X i.i i.j)→
      c.Ink (fun i=>t i.i) (fun i=>Y i.i (i.j+1))):
    b.Ink t fun i=>Y i (n i):=by
  let Z i a:=Tape.tab (t i) (Y i a)
  refine loop (t:=a sc) j Z start ?_
  let h:=PolyReads.climbs (t:=a sc) b n Z
  have e:(b.climbs n (a sc) Z).PolyReads (b.scan n) id:=⟨Can.first.pair Can.second.fst,Small.self _⟩
  exact step (draw h k) (tokenNow (t:=a sc) b n Z |>.toPoly _) (u.move e)
theorem sum (k:b.PolyWord t)(j:b.PolyWord n)(X:ι→Nat→Line)
    (u:(b.scan n).Ink (fun i=>t i.i) fun i=>X i.i i.j):b.Ink t fun i=>collect (n i) (X i):=
  reduce k j X (fun i l=>collect l (X i)) u
    (tab (t:=sc) k (fun _ _=>0) Can.zero) (fun h a b=>a.plus h b)
theorem prod (k:b.PolyWord t)(j:b.PolyWord n)(X:ι→Nat→Line)
    (u:(b.scan n).Ink (fun i=>t i.i) fun i=>X i.i i.j):
    b.Ink t fun i=>fold (t i) (X i) (n i):=
  reduce k j X (fun i=>fold (t i) (X i)) u
    (atom k (a0:=fun _=>1) Can.one) (fun h a b=>a.times h b)
theorem choose {P:ι→Prop}[DecidablePred P] (h:b.Decides P)(u:b.Ink t x)(v:b.Ink t y):
    b.Ink t (fun i=>if P i then x i else y i):=
  Can.congr (Computes.ite h (show b.Computes (a sc) _ from u) (show b.Computes (a sc) _ from v))
    fun i=>by dsimp;split <;>rfl
theorem relabel (u:b.Ink t x)(k:b.PolyWord t)(j:b.PolyWord d):
    b.Ink t fun i=>scramble (t i) (d i) (x i):=
  sum k k _ (point (draw (.scan ..) k) ((draw (.scan ..) j).mul (scanIndex k)) (u.cell k))
theorem other (u:b.Ink t x)(k:b.PolyWord t):b.Ink t fun i=>rest (t i) (x i):=by
  refine prod k (k.sub (.wc 1)) (fun i j=>scramble (t i) (j+2) (x i)) ?_
  exact (u.move (.scan ..)).relabel (draw (.scan ..) k) ((scanIndex (k.sub (.wc 1))).add (.wc 2))
end Ink
end
section
variable [F:Venue] {m:Bool} {ι κ:Type u} {b:Bench m ι} {q:Bench m κ}{f:κ→ι}
  {l t n d:ι→Nat}{r:ι→Axes}{x y:ι→Line}
structure Alphabet (b:Bench m ι)(r:ι→Axes)(l t:ι→Nat):Prop where
  safe:∀i,Safe (r i) (l i)
  order:∀i,t i=extent (r i) (l i)
  degree:b.PolyWord t
  mask:b.PolyWord fun i=>2^l i
  taps:b.Computes (a (a (p w sc))) fun i=>Bench.taps (t i) (r i) (l i)
theorem Alphabet.pos (h:b.Alphabet r l t)(i:ι):0<t i:=by rw [h.order];exact (h.safe i).split.good.extent_pos
theorem Alphabet.move (h:b.Alphabet r l t)(g:q.PolyReads b f):
    q.Alphabet (fun i=>r (f i)) (fun i=>l (f i)) (fun i=>t (f i)):=
  ⟨fun _=>h.safe _,fun _=>h.order _,draw g h.degree,draw g h.mask,pull g h.taps⟩
end

section
open SumRing Venue
variable [F:Venue] {m e:Bool} {ι κ:Type u} {b:Bench m ι} {q:Bench m κ}{f:κ→ι}
  {l t n d:ι→Nat}{r:ι→Axes}{x y:ι→F.K→F.K}
def Range (e:Bool)(v:F.K)(t:Nat):Prop:=if e then PrimRoot v t else v^t=1
theorem Range.root {v:F.K}{t:Nat}(h:Range e v t):v^t=1:=by
  cases e
  · exact h
  · exact PrimRoot.pow_eq_one h
structure Spot (b:Bench m ι)(t:ι→Nat)(e:Bool)(x:ι→F.K→F.K):Prop where
  degree:b.PolyWord t
  pos:∀i,0<t i
  supply:∃A:ι→Line,b.Ink t A ∧ ∀i v,Range e v (t i)→Phase.val (t i) v (A i)=x i v
namespace Spot
theorem move (a:b.Spot t e x)(g:q.PolyReads b f):q.Spot (fun i=>t (f i)) e (fun i=>x (f i)):=
  let ⟨_,u,h⟩:=a.supply;⟨draw g a.degree,fun _=>a.pos _,_,u.move g,fun _=>h _⟩
theorem congr (a:b.Spot t e x)(d:∀i v,Range e v (t i)→x i v=y i v):b.Spot t e y:=
  let ⟨_,u,h⟩:=a.supply;⟨a.degree,a.pos,_,u,fun _ _ l=>(h _ _ l).trans (d _ _ l)⟩
theorem restrict (a:b.Spot t false x):b.Spot t true x:=
  let ⟨_,u,h⟩:=a.supply;⟨a.degree,a.pos,_,u,fun _ _ l=>h _ _ l.root⟩
theorem constant (k:b.PolyWord t)(p:∀i,0<t i){c:ι→F.K}(u:b.Computes sc c):b.Spot t e (fun i _=>c i):=
  ⟨k,p,_,Ink.atom k u,fun i v _=>Phase.value (p i) v _⟩
theorem atPower (k:b.PolyWord t)(p:∀i,0<t i)(d:b.PolyWord n):b.Spot t e (fun i v=>v^n i):=
  ⟨k,p,_,Ink.point k d (a0:=fun _=>1) Can.one,fun i _ h=>(monomial (p i) h.root _ _).trans (mul_one _)⟩
theorem add (a:b.Spot t e x)(c:b.Spot t e y):b.Spot t e fun i v=>x i v+y i v:=by
  obtain ⟨_,u,h⟩:=a.supply;obtain ⟨_,w,j⟩:=c.supply
  exact ⟨a.degree,a.pos,_,u.plus a.degree w,fun i v b=>by rw [Sheet.plus,h _ _ b,j _ _ b]⟩
theorem neg (a:b.Spot t e x):b.Spot t e fun i v=> -x i v:=by
  obtain ⟨_,u,h⟩:=a.supply
  exact ⟨a.degree,a.pos,_,u.scaled a.degree (a0:=fun _=> -1) (PolyCan.neg Can.one),
    fun i v b=>by rw [scalar,h _ _ b,neg_mul,one_mul]⟩
theorem sub (a:b.Spot t e x)(c:b.Spot t e y):b.Spot t e fun i v=>x i v-y i v:=
  (a.add c.neg).congr fun _ _ _=>(sub_eq_add_neg ..).symm
theorem mul (a:b.Spot t e x)(c:b.Spot t e y):b.Spot t e fun i v=>x i v*y i v:=by
  obtain ⟨_,u,h⟩:=a.supply;obtain ⟨_,w,j⟩:=c.supply
  exact ⟨a.degree,a.pos,_,u.times a.degree w,fun i v b=>by rw [timesC b.root,h _ _ b,j _ _ b]⟩
theorem ite {P:ι→Prop}[DecidablePred P](z:b.Decides P)(a:b.Spot t e x)(c:b.Spot t e y):
    b.Spot t e fun i v=>if P i then x i v else y i v:=by
  obtain ⟨_,u,h⟩:=a.supply;obtain ⟨_,w,j⟩:=c.supply
  exact ⟨a.degree,a.pos,_,Ink.choose z u w,fun i v b=>by split;exact h _ _ b;exact j _ _ b⟩
theorem sum (k:b.PolyWord t)(p:∀i,0<t i)(d:b.PolyWord n)(X:ι→F.K→Line)
    (a:(b.scan n).Spot (fun i=>t i.i) e fun i v=>X i.i v i.j):
    b.Spot t e fun i v=>S (X i v) (n i):=by
  obtain ⟨x,u,h⟩:=a.supply
  let y i j:=if l:j<n i then x ⟨i,j,l⟩ else fun _=>0
  have w:(b.scan n).Ink (fun i=>t i.i) (fun i=>y i.i i.j):=by
    have e:(fun i:During n=>y i.i i.j)=x:=funext fun i=>dite_eq_left i.hj
    rw [e];exact u
  refine ⟨k,p,_,Ink.sum k d y w,fun i v b=>?_⟩
  rw [collected]
  exact S_congr fun j u=>by rw [show y i j=x ⟨i,j,u⟩ from dite_eq_left u];exact h _ _ b
theorem pow (a:b.Spot t e x)(j:b.PolyWord d):b.Spot t e fun i v=>(x i v)^d i:=by
  obtain ⟨A,u,h⟩:=a.supply
  have tape:b.Ink t (fun i=>fold (t i) (fun _=>A i) (d i)):=by
    refine Ink.keep u ?_
    intro c G r
    exact Ink.prod (draw G a.degree) (draw G j) (fun i _=>A i) (Ink.move r (PolyReads.scan c d))
  refine ⟨a.degree,a.pos,_,tape,fun i v b=>?_⟩
  rw [folded (a.pos i) b.root]
  have g (l:Nat):P (fun _=>Phase.val (t i) v (A i)) l=x i v^l:=by
    induction l with
    | zero=>rw [unit,pow_zero]
    | succ l ih=>rw [times,ih,h _ _ b,pow_succ]
  exact g _
theorem inv [Quarter] [PhaseLaw] [Venue.Char0] (a:b.Spot t false x)(H:b.Alphabet r l t)
    (nz:∀i v,v^t i=1→x i v≠0):b.Spot t true fun i v=>(x i v)⁻¹:=by
  obtain ⟨A,u,h⟩:=a.supply


  let Y i:=rest (t i) (A i)
  let C i:=Sheet.rem (r i) (l i) (t i) (A i)
  have live i:C i≠0:=by
    have p:=a.pos i
    have z:=knot_primitive _ p
    unfold C
    rw [reduced (H.safe i) (H.order i) z,full p z.pow_eq_one]
    refine P_nz fun j _=>?_
    have w:(knot (t i)^j)^(t i)=1:=by rw [←powStride,Nat.mul_comm,powStride,z.pow_eq_one,one_pow]
    rw [h _ _ w]
    exact nz _ _ w
  refine ⟨a.degree,a.pos,fun i=>scale (C i)⁻¹ (Y i),Ink.keep u ?_,?_⟩
  · intro c E z
    refine Ink.keep (Ink.other z (draw E H.degree)) ?_
    intro D e y
    have B:=H.move (e.next E)
    refine Ink.keep (Ink.times (Ink.move z e) B.degree y) ?_
    intro U G X
    have R:U.Alphabet r l t:=B.move G
    have v:U.Computes sc C:=by
      let E:=FreeReads.scan U (fun i=>2^l i)
      have j:=chip_paid (b:=U.scan (fun i=>2^l i)) (R.taps.transfer E) (Can.wc 0) (scanIndex R.mask).dry
        (fun _=>R.pos _) (fun i=>Nat.lt_of_lt_of_le i.hj ((width_mask (R.safe _)).via (Nat.le_of_eq (R.order _).symm)))
      exact Pro8.Bare.sumScalar R.mask R.mask.small _ (j.snd.mul
        ((X.transfer E).pick _ j.fst fun i=>by rw [H.order];exact (R.safe _).bd _ _))
    exact Ink.scaled (Ink.move y G) R.degree (v.inv live)
  intro i v p
  apply Lean.Grind.Field.eq_inv_of_mul_eq_one
  rw [mul_comm,scalar,←h _ _ p.root,mul_left_comm,←timesC p.root]
  unfold Y
  rw [←reduced (H.safe i) (H.order i) p]
  exact inv_mul_cancel (live i)
end Spot
end
section
open Dual SumRing Venue
variable [F:Venue] {m e:Bool} {ι κ:Type u} {b:Bench m ι} {q:Bench m κ}{f:κ→ι}
  {l t n d:ι→Nat}{r:ι→Axes}{x y:ι→F.K→Line}{z:ι→F.K→F.K}
def Rays (b:Bench m ι)(t:ι→Nat)(e:Bool)(X:ι→F.K→Line):Prop:=
  ∀⦃κ:Type u⦄⦃q:Bench m κ⦄⦃f:κ→ι⦄⦃j:κ→Nat⦄,q.PolyReads b f→q.PolyWord j→
    q.Spot (fun i=>t (f i)) e (fun i v=>X (f i) v (j i))
namespace Rays
theorem constant (a:b.Spot t e z):b.Rays t e fun i v _=>z i v:=fun _ _ _ _ g _=>a.move g
theorem scalars (k:b.PolyWord t)(p:∀i,0<t i){c:ι→Line}(a:b.LineComputes c):
    b.Rays t e fun i _=>c i:=fun _ _ _ _ g j=>Spot.constant (draw g k) (fun _=>p _) (a _ _ _ _ g j)
theorem one (k:b.PolyWord t)(p:∀i,0<t i):b.Rays t e fun _ _ _=>1:=constant (Spot.constant k p Can.one)
theorem add (a:b.Rays t e x)(c:b.Rays t e y):b.Rays t e fun i v j=>x i v j+y i v j:=
  fun _ _ _ _ g j=>(a g j).add (c g j)
theorem sub (a:b.Rays t e x)(c:b.Rays t e y):b.Rays t e fun i v j=>x i v j-y i v j:=
  fun _ _ _ _ g j=>(a g j).sub (c g j)
theorem mul (a:b.Rays t e x)(c:b.Rays t e y):b.Rays t e fun i v j=>x i v j*y i v j:=
  fun _ _ _ _ g j=>(a g j).mul (c g j)
theorem neg (a:b.Rays t e x):b.Rays t e fun i v j=> -x i v j:=fun _ _ _ _ g j=>(a g j).neg
theorem restrict (a:b.Rays t false x):b.Rays t true x:=fun _ _ _ _ g j=>(a g j).restrict
theorem inv [Quarter] [PhaseLaw] [Venue.Char0] (a:b.Rays t false x)(H:b.Alphabet r l t)
    (nz:∀i v,v^t i=1→∀j,x i v j≠0):b.Rays t true fun i v j=>(x i v j)⁻¹:=
  fun _ _ _ _ g j=>(a g j).inv (H.move g) fun _ _ h=>nz _ _ h _
theorem reword (a:b.Rays t false x) (h:∀i v,v^t i=1→∀j,x i v j=y i v j):b.Rays t false y:=
  fun _ _ _ _ g j=>(a g j).congr fun _ _ l=>h _ _ l _
theorem powers (a:b.Spot t e z):b.Rays t e fun i v j=>z i v^j:=fun _ _ _ _ g j=>(a.move g).pow j
theorem chirp (a:b.Spot t e z):b.Rays t e fun i v=>Spectral.chirp (z i v):=
  fun _ _ _ _ g j=>(a.move g).pow (j.mul j)
theorem freq (a:b.Rays t false x)(d:b.PolyWord n)(y:b.Spot t false z):
    b.Rays t false fun i v=>Spectral.freq (n i) (z i v) (x i v):=by
  intro κ q f j g h
  let p:=PolyReads.scan q (fun i=>n (f i))
  let e:=p.next g
  have k:=draw g d
  have w:=scanIndex k
  exact Spot.sum (draw g y.degree) (fun _=>y.pos _) k _
    (((y.move e).pow ((draw p h).mul w)).mul (a e w))
end Rays
end
end
end OAI.PowerSaving.RAM.Bench

namespace OAI.PowerSaving.AxisTensor
open RAM DigitArith ReelKit PowBlock SumRing Venue Spectral
open Nat (le_of_lt)
noncomputable section
variable [F:Venue]
def mates (_n:Nat)(s:Stroke)(i:Nat):PowBlock:=
  let j:=s.partner i
  ⟨min i j,less j i,extra i j,seats i j,fun k=>if k=0 then i else j⟩
omit F in
theorem mates_safe {n d:Nat}{s:Stroke}(p:2^d≤n)(u:1≤d)(a:s.Sound n):PowBlockCover n d (mates n s):=by
  refine ⟨p,mass a.bdp a.pair,fun i h=>Nat.lt_of_le_of_lt (Nat.min_le_left ..) h,?_,?_,?_,?_⟩
  · intro i _
    rcases Nat.lt_trichotomy i (s.partner i) with e|e|e
    · simp [mates,less,seats,Nat.min_eq_left (le_of_lt e),e,Nat.not_lt.mpr (le_of_lt e)]
    · simp [mates,less,seats,←e]
    · simp [mates,less,seats,Nat.min_eq_right (le_of_lt e),e,a.pair,Nat.not_lt.mpr (le_of_lt e)]
  · intro i _
    simp only [mates,extra,less]
    split <;> split <;> omega
  · intro i _
    simp only [mates,extra,seats,less]
    split <;> split <;> first|decide|omega
  · intro i h k _
    simp only [mates];split;exact h;exact a.bdp _ h
theorem mate_action {n i:Nat}{s:Stroke}(p:s.Sound n)(_h:i<n)(x:Line):
    act (mates n s) x i=s.applyC x i:=by
  have q (y:Line):
      blockRipple 1 y 0=y 0+y 1 ∧ blockRipple 1 y 1=y 0-y 1:=by
    simp [blockRipple,idxApply,next,Venue.start,plus_zero,blockRippleMat,Pro8.Shear.chi,Venue.times,Venue.unit,
      one_mul,neg_mul,Lean.Grind.Ring.sub_eq_add_neg]
  rcases Nat.lt_trichotomy i (s.partner i) with e|e|e
  · simp [act,mates,sample,less,extra,Stroke.applyC,Nat.min_eq_left (le_of_lt e),e,Ne.symm (Nat.ne_of_lt e),
      Nat.not_lt.mpr (le_of_lt e),fun y=>(q y).1]
  · simp [act,mates,sample,less,extra,Stroke.applyC,←e,blockRipple,idxApply,next,Venue.start,
      plus_zero,blockRippleMat,Pro8.Shear.chi,Venue.unit,one_mul]
  · simp [act,mates,sample,less,extra,Stroke.applyC,p.pair,Nat.min_eq_right (le_of_lt e),e,(Nat.ne_of_lt e),
      Nat.not_lt.mpr (le_of_lt e),fun y=>(q y).2]
end
end OAI.PowerSaving.AxisTensor
namespace OAI.PowerSaving.RAM.Bench
open AxisTensor DigitArith ReelKit PowBlock SumRing Venue Spectral Festival Ty
noncomputable section
universe u
section
variable [F:Venue] {m:Bool} {ι κ:Type u} {b:Bench m ι} {q:Bench m κ}{f:κ→ι}
  {l t n d a j k:ι→Nat}{w v:ι→Festival}{x y:ι→F.K→Line→Line}
structure Stock (b:Bench m ι)(t n:ι→Nat)(w:ι→Festival):Prop where
  time:b.PolyWord fun i=>(w i).beats
  span:b.PolyWord n
  row:(b.scan (fun i=>(w i).beats)).Computes (Ty.a columnTy) fun i=>
    Tape.tab (n i.i) (header (t i.i) ((w i.i).atBeat i.j))
namespace Stock
theorem rows (h:b.Stock t n w):b.Computes rollTy fun i=>roll (t i) (n i) (w i):=
  tab (t:=Ty.a columnTy) h.time (fun i j=>Tape.tab (n i) (header (t i) ((w i).atBeat j))) h.row
theorem read {j:κ→Nat}(h:b.Stock t n w)(g:q.PolyReads b f)(p:q.PolyWord j)(e:∀i,j i<(w (f i)).beats):
    q.Computes (Ty.a columnTy) fun i=>Tape.tab (n (f i)) (header (t (f i)) ((w (f i)).atBeat (j i))):=
  pull (g.select (f:=fun i=>⟨f i,j i,e i⟩) p.dry) h.row
theorem stack (h:b.Stock t n w)(g:b.Stock t n v):
    b.Stock t n (fun i=>(w i).stack (v i)):=by
  have L:=h.time.add g.time
  refine ⟨L,h.span,?_⟩
  let E:=PolyReads.scan b (fun i=>(w i).beats+(v i).beats)
  have p:=scanIndex L
  have d:=Decides.lt p (draw E h.time)
  refine (branchM (t:=Ty.a columnTy)
    (x:=fun i=>Tape.tab (n i.i) (header (t i.i) ((w i.i).atBeat i.j)))
    (y:=fun i=>Tape.tab (n i.i) (header (t i.i) ((v i.i).atBeat (i.j-(w i.i).beats)))) d
    (h.read E.res (draw (restricted _ _) p) fun i=>i.2)
    (g.read E.res (draw (restricted _ _) (p.sub (draw E h.time))) fun i=>
      Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt i.2) i.val.hj)).congr ?_
  intro i
  simp only [Festival.stack]
  split <;>rfl
end Stock
def Staged (b:Bench m ι)(t n d a:ι→Nat)(X:ι→F.K→Line→Line):Prop:=
  ∃w:ι→Festival,b.Stock t n w ∧ (∀i,Festival.sound (n i) (a i) (w i)) ∧ (∀i,(w i).beats=d i) ∧
    ∀i v,PrimRoot v (t i)→∀x y:Line,(∀j<n i,x j=y j)→∀j<n i,(w i).go (t i) v x j=X i v y j
theorem Staged.stack (h:b.Staged t n d a x)(g:b.Staged t n l a y):
    b.Staged t n (fun i=>d i+l i) a fun i v r=>y i v (x i v r):=by
  obtain ⟨p,u,F,H,A⟩:=h;obtain ⟨q,w,G,J,B⟩:=g
  refine ⟨_,u.stack w,fun i=>(F i).stack (G i),fun i=>by simp only [Festival.stack,H,J],?_⟩
  intro i v e X Y k j s;rw [go_stack];exact B _ _ e _ _ (A _ _ e _ _ k) j s
theorem Staged.rewrite (h:b.Staged t n d a x)(e:∀i,d i=l i)
    (r:∀i v,PrimRoot v (t i)→∀X j,j<n i→x i v X j=y i v X j):b.Staged t n l a y:=by
  obtain ⟨p,u,F,H,A⟩:=h
  exact ⟨p,u,F,fun i=>(H i).trans (e i),fun i v g X Y y j w=>(A _ _ g _ _ y j w).trans (r i v g Y j w)⟩
end
section
variable [F:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {s:ι→Stroke}
  {l t n d a j k:ι→Nat}
theorem mates_paid (_w:b.PolyWord n)(x:b.PolyWord j)(y:b.PolyWord fun i=>(s i).partner (j i))
    (_q:∀i,j i<n i):b.Computes blockCellTy fun i=>blockCell (mates (n i) (s i) (j i)):=by
  have p:=x.cmp y
  have r:=y.cmp x
  have l:=((WordIn.wc 1).add p).sub r
  let g:=PolyReads.scan b (fun i=>seats (j i) ((s i).partner (j i)))
  have v:=tab (t:=Ty.w) l (fun i k=>if k=0 then j i else (s i).partner (j i))
    (iteN (Decides.eq (scanIndex l) (.wc 0)) (draw g x) (draw g y)).dry
  exact ((x.minimum y).dry.pair r.dry).pair ((p.add r).dry.pair v)
end
end
end OAI.PowerSaving.RAM.Bench

open Nat (div_lt_iff_lt_mul le_add_right le_of_lt le_of_lt_succ le_refl le_trans lt_of_lt_of_le
  mod_lt mul_two sub_add_cancel)
section
open OAI.PowerSaving.RAM.SumRing
section
open OAI.PowerSaving.RAM Venue Lean.Grind Semiring CommSemiring Field

namespace OAI.PowerSaving.ReelKit.PlainAxis
open ReelKit Reel Stroke Spectral
noncomputable section
variable [F:Venue]
section
set_option maxHeartbeats 1200000
variable {m n d:Nat} {r z c:F.K}
variable {w i j:Nat}
def mark (n i:Nat):F.K:=if i<n then -1 else 1
def heel (n:Nat) (z:F.K):Line:=fun i=>if i<n then (chirp z i)⁻¹ else 0
def wing (w n:Nat) (z:F.K):Line:=fun i=>heel n z (w-i)
def seam (w n:Nat) (r z:F.K):Line:=fun i=>(r^i)⁻¹*(wing w n z i-heel n z i)
def amp (c:F.K) (h:Line):Line:=fun i=>(2:F.K)⁻¹*c*h i
theorem slip (hr:PrimRoot r (w+w)) (hj:j<w) (i:Nat):
    r^i*((r^(predAt w i j))⁻¹*(r⁻¹)^j)=if j≤i then 1 else -1:=by
  have nz:=hr.ne_zero (by omega)
  rw [invPower,←inv_mul,←pow_add,predAt]
  split
  next p=> rw [sub_add_cancel p,mul_inv_cancel (pow_nz nz _)]
  next=>
    have u:=hr.pow_of_dvd (show w≠0 by omega) ⟨2,(mul_two w).symm⟩
    rw [←Nat.two_mul,Nat.mul_div_cancel 2 (by omega:0<w)] at u
    rw [sub_add_cancel (by omega:j≤i+w)]
    rw [pow_add,inv_mul,←mul_assoc,mul_inv_cancel (pow_nz nz _),one_mul,
      u.eq_neg_one_of_two_right,Lean.Grind.Field.inv_neg,inv_one]

theorem trace (hr:PrimRoot r (w+w)) (hn:n≤w) (hi:i<w) (hj:j<w) (z:F.K) :
    let u:=predAt w i j
    heel n z u+mark n i*(r^i*(seam w n r z u*r⁻¹^j))+mark n i*(wing w n z u*mark n j)=
      if i<n ∧ j<n then 2*chirpFilter n (w+w) z (predAt (w+w) i j) else 0:=by
  intro u
  have l (a b:F.K):a+(b-a)=b:=(add_comm ..).trans (minus_plus ..)
  have h (a b:F.K):a+ -(b-a)+b=2*a:=by rw [oppminus,add_assoc,minus_plus,twomul]
  rw [seam,mul_assoc ((r^u)⁻¹),mul_comm (_-_) (r⁻¹^j),←mul_assoc ((r^u)⁻¹),←mul_assoc (r^i),slip hr hj]
  by_cases a:i<n <;> by_cases b:j<n <;> by_cases p:j≤i <;> first | omega |
    simp only [mark,a,b,p,and_self,true_and,false_and,↓reduceIte,neg_mul,mul_neg,one_mul,mul_one,
      opp,h,l,←twomul,AddCommGroup.add_neg_cancel]
  · simp only [u,predAt,ite_eq_left p,heel,chirpFilter,chirpDist,ite_eq_left (by omega:i-j<n)]
  · simp only [u,predAt,ite_eq_right p,wing,heel,chirpFilter,chirpDist,
      ite_eq_right (by omega:¬i+(w+w)-j<n),show w+w-(i+(w+w)-j)=w-(i+w-j) by omega,ite_eq_left (by omega:w-(i+w-j)<n)]
  · simp only [u,predAt,ite_eq_left p,wing,heel,ite_eq_right (by omega:¬w-(i-j)<n),mul_zero]
  · simp only [u,predAt,ite_eq_right p,heel,ite_eq_right (by omega:¬i+w-j<n),mul_zero]
theorem braid [Venue.Char0] (hr:PrimRoot r (w+w)) (hn:n≤w) (hi:i<w) (z c:F.K) (x:Line) :
    cyclic w (amp c (heel n z)) x i+
      mark n i*(r^i*cyclic w (amp c (seam w n r z)) (fun j=>r⁻¹^j*x j) i)+
      mark n i*cyclic w (amp c (wing w n z)) (fun j=>mark n j*x j) i=
    if i<n then c*S (fun j=>chirpFilter n (w+w) z (predAt (w+w) i j)*x j) n else 0:=by
  simp only [cyclic,amp,S_lmul,←S_add]
  let q j:=c*(chirpFilter n (w+w) z (predAt (w+w) i j)*x j)
  let T:=fun j=>if i<n ∧ j<n then q j else 0
  apply Eq.trans (b:=S T w)
  · refine S_congr ?_
    intro j hj
    let u:=predAt w i j
    let G:=heel n z u+mark n i*(r^i*(seam w n r z u*r⁻¹^j))+mark n i*(wing w n z u*mark n j)
    refine Eq.trans (b:=(2:F.K)⁻¹*c*G*x j) ?_ ?_
    · simp only [G,u,left_distrib,right_distrib];congr 1
      · congr 1 <;> ac0
      · ac0
    · have e:G=_:=trace hr hn hi hj z
      rw [e]
      unfold T q;split
      next=>rw [mul_assoc (2⁻¹:F.K),mul_left_comm c,←mul_assoc,inv_mul_cancel two_ne_zero,one_mul,mul_assoc]
      next=>rw [mul_zero,zero_mul]
  · split
    next a=>simpa only [T,a,true_and] using range_pad n w hn q
    next a=>simpa only [T,a,false_and,↓reduceIte] using S_zero w

variable [Quarter] [Dual]
def Layer (m w:Nat)(o:Bool)(T:Line→Line→Line):Prop:=∀f x,∀{k},k<m→
    rail m o (T f x) k=rail m o x k ∧
    (rail m (!o) (T f x) k=if k<w then rail m (!o) x k+cyclic w f (rail m o x) k else rail m (!o) x k)
def sendSail (w:Nat)(r z c:F.K)(m n:Nat)(o:Bool)(A B:Line→Line→Line)(x:Line):Line:=
  let t:=gate m w o false (fun i=>r⁻¹^i) (fun i=>mark n i*r⁻¹^i)
  let u:=gate m w o false (fun i=>mark n i*r^i) (fun i=>r^i)
  B (amp c (wing w n z)) (u (A (amp c (seam w n r z)) (t (A (amp c (heel n z)) x))))
omit [Quarter] [Dual] in
theorem sail_read [Venue.Char0] (hr:PrimRoot r (w+w)) (hn:n≤w)(fit:w≤m)(hx:0<w)
    {D U:Line→Line→Line} {o:Bool} (C:Layer m w o D) (tail:Layer m w o U)
    (z c:F.K)(x:Line)(hi:i<m) :
    let y:=sendSail w r z c m n o D U x
    rail m o y i=mark n i*rail m o x i ∧
    rail m (!o) y i=mark n i*(rail m (!o) x i+
      if i<n then c*S (fun j=>chirpFilter n (w+w) z (predAt (w+w) i j)*rail m o x j) n else 0):=by
  have P (f g X:Line) {k:Nat} (e:k<m):=gate_read fit o false f g X e
  have E (j:Nat):r^j*r⁻¹^j=1:=by
    rw [invPower,mul_inv_cancel (pow_nz (hr.ne_zero (by omega)) _)]
  have A (j:Nat):mark n j*(mark n j:F.K)=1:=by
    unfold mark;split <;>simp only [neg_mul,mul_neg,one_mul,opp]
  simp only [sendSail,(tail _ _ hi).1,(tail _ _ hi).2,(C _ _ hi).1,(C _ _ hi).2,(P _ _ _ hi).1,(P _ _ _ hi).2,mix,Bool.false_eq_true,↓reduceIte]
  by_cases h:i<w
  · rw [←braid hr hn h z c (rail m o x)]
    have u (j:Nat):mark n j*r^j*r⁻¹^j=mark n j:=by rw [mul_assoc,E,mul_one]
    have v:r^i*mark n i*r⁻¹^i=mark n i:=by rw [mul_comm (r^i),u]
    have e {a b f:Line} (g:∀k<w,a k=b k):cyclic (w) f a i=cyclic (w) f b i:=
      S_congr fun k hk=>congrArg (_ * ·) (g _ hk)
    have q (j:Nat) (hj:j<w):=lt_of_lt_of_le hj fit
    simp only [ite_eq_left h,left_distrib,←mul_assoc,u,v,A,one_mul,true_and,←add_assoc]
    congr 1
    · congr 1
      congr 1
      apply e;intro j hj
      simp only [(P _ _ _ (q _ hj)).1,ite_eq_left hj,mix,Bool.false_eq_true,↓reduceIte,(C _ _ (q _ hj)).1]
    · apply e;intro j hj
      simp only [(P _ _ _ (q _ hj)).1,ite_eq_left hj,mix,Bool.false_eq_true,↓reduceIte,(C _ _ (q _ hj)).1,←mul_assoc,u]
  · have v:¬i<n:=by omega
    simp only [h,v,↓reduceIte,mark,one_mul,add_zero,and_self]
def Adds (m n:Nat) (o:Bool) (A:Line→Line) (f:Line→Line):Prop:=∀x k,k<m→
    let y:=A x
    rail m o y k=rail m o x k ∧
    (rail m (!o) y k=if k<n then rail m (!o) x k+f (rail m o x) k else rail m (!o) x k)

def sendPlait (w:Nat)(r z c:F.K)(m n:Nat)(o:Bool)(A B:Line→Line→Line)(x:Line):Line:=
  (gate m n o false (fun i=> -chirp z⁻¹ i) (fun i=> -chirp z i))
    (sendSail w r z c m n o A B ((gate m n o false (chirp z) (chirp z⁻¹)) x))
omit [Quarter] [Dual] in
theorem send_adds [Venue.Char0] (hr:PrimRoot r (w+w)) (hn:n≤w) (fit:w≤m)
    (hx:0<w)(hz:z≠0){o:Bool}{A B:Line→Line→Line}(C:Layer m w o A)(T:Layer m w o B):
    Adds m n o (sendPlait w r z c m n o A B) (fun x i=>c*freq n (z^2) x i):=by
  intro x j hj
  let X:=(gate m n o false (chirp z) (chirp z⁻¹)) x
  have g (f a y:Line) {k:Nat} (e:k<m):=gate_read (le_trans hn fit) o false f a y e
  have t:=sail_read hr hn fit hx C T z c X hj
  unfold X at t
  simp only [sendPlait,(g _ _ _ hj).1,(g _ _ _ hj).2,t.1,t.2,mark,mix,Bool.false_eq_true,↓reduceIte]
  by_cases a:j<n
  · have nz:chirp z j≠0:=pow_nz hz _
    have q:chirp z⁻¹ j=(chirp z j)⁻¹:=invPower ..
    have E : chirp z j * S (fun k=>chirpFilter n (w+w) z (predAt (w+w) j k)*rail m o X k) n=
        freq n (z^2) (rail m o x) j:=by
      rw [S_lmul]
      refine S_congr fun k hk=>?_
      unfold X
      rw [(g _ _ _ (lt_of_lt_of_le hk (le_trans hn fit))).1,ite_eq_left hk,←chirp_pair hz
        (show 2*n≤w+w by omega) a hk]
      simp only [mix,Bool.false_eq_true,↓reduceIte,mul_assoc]
    simp only [a,↓reduceIte,neg_mul,mul_neg,opp,one_mul,q]
    rw [←mul_assoc,inv_mul_cancel nz,one_mul,left_distrib,←mul_assoc,mul_inv_cancel nz,one_mul,mul_left_comm _ c,E]
    exact ⟨rfl,rfl⟩
  · simp only [a,↓reduceIte,one_mul,add_zero,and_self]
def exitIx (m n j:Nat) :=
  if j<n then m+negFiberIndex n j else if m≤j ∧ j<m+n then j-m else j
def exitGain (n j:Nat) : F.K := if j<n then -(Nat.cast n:F.K) else 1
def unwind (m n:Nat) (x:Line) : Line := fun i=>exitGain n i*x (exitIx m n i)

def Pairing (m n:Nat) (z:F.K) (A:Line→Line):Prop:=∀x {b k:Nat},b<2→k<m→
    unwind m n (A x) (b*m+k)=if k<n then freq n (z^2) (fun i=>x (b*m+i)) k else x (b*m+k)

omit [Dual] [Quarter] in
theorem drive_pair [Venue.Char0] {T G:Line→Line}
    (hw:PrimRoot (z^2) n) (fit:n≤m)
    (ff:Adds m n true T (fun x i=>1*freq n (z^2) x i))
    (gg:Adds m n false G (fun x i=>-(Nat.cast n:F.K)⁻¹*freq n (z⁻¹^2) x i)) :
    Pairing m n z (fun x=>T (G (T x))) := by
  intro x b k hb hk
  dsimp only [Adds] at ff gg
  have first (i:Nat) (hi:i<n) :
      rail m false (T x) i=rail m false x i+freq n (z^2) (rail m true x) i := by
    simpa only [Bool.not_true,hi,↓reduceIte,one_mul] using (ff x i (lt_of_lt_of_le hi fit)).2
  have second (i:Nat) (hi:i<n) :
      rail m true (G (T x)) i=-(Nat.cast n:F.K)⁻¹*freq n (z^2)⁻¹ (rail m false x) i := by
    have l:=lt_of_lt_of_le hi fit
    have E:=(gg (T x) i l).2
    rw [Bool.not_false,ite_eq_left hi,(ff x i l).1,invPower,freq_congr first,freq_add'] at E
    simp only [E,left_distrib,Ring.neg_mul,freq_inv hw (rail m true x) i hi]
    rw [add_comm,add_assoc,Ring.neg_add_cancel,add_zero]
  have u:¬m+k<n:=by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (le_of_lt_succ hb) with h|h
  · simp only [h,Nat.zero_mul,Nat.zero_add,unwind,exitGain,exitIx,Nat.not_le.mpr hk,false_and,↓reduceIte]
    split
    next p=>
      have r:=negFiberIndex_lt p
      rw [show (T (G (T x))) (m+negFiberIndex n k)=_ from
        (ff _ _ (lt_of_lt_of_le r fit)).1,second _ r,freq_inverse_flip hw _ _ p]
      have nz:(Nat.cast n:F.K)≠0:=cast_nz.mpr (Nat.ne_zero_of_lt p)
      rw [←mul_assoc,Ring.neg_mul,Ring.mul_neg,AddCommGroup.neg_neg,mul_inv_cancel nz,one_mul];rfl
    next p=>
      exact (one_mul _).trans (((ff _ k hk).2.trans (ite_eq_right p)).trans
        ((gg _ k hk).1.trans ((ff _ k hk).2.trans (ite_eq_right p))))
  simp only [h,Nat.one_mul,unwind,exitGain,exitIx,u,le_add_right,Nat.add_lt_add_iff_left,
    true_and,↓reduceIte,one_mul,Nat.add_sub_cancel_left]
  split
  next p=>
    have inv:=freq_inv hw.inv (rail m false x) k p
    rw [inv_inv] at inv
    have E:=(ff (G (T x)) k hk).2
    rw [Bool.not_true,ite_eq_left p,freq_congr second,freq_const_mul,(gg _ k hk).1,first k p,
      one_mul,Ring.neg_mul,inv,add_comm (rail m false x k),add_assoc,AddCommGroup.add_neg_cancel,add_zero] at E
    exact E
  next p=>exact (ff _ k hk).1.trans (((gg _ k hk).2.trans (ite_eq_right p)).trans (ff _ k hk).1)
end

section

def rowPull (a s j:Nat) := let m:=a*s; j/m*m+(j%m+s)%m

def pulley (a s n:Nat):Stroke:=⟨exitIx (a*s) n ∘ rowPull a s,id⟩
def motor (a s n:Nat):Line→Line:=(pulley a s n).send (exitGain n ∘ rowPull a s)
omit F in
theorem motor_sound {a s n:Nat} (h:n≤s) :
    (pulley a s n).Sound (2*a*s) := by
  refine ⟨?_,fun _ e=>e,fun _=>rfl⟩
  intro j hj
  rw [Nat.mul_assoc] at hj ⊢
  have hm:=Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt hj)
  have hn:=le_trans h (Nat.le_mul_of_pos_left s (Nat.pos_of_mul_pos_right hm))
  have t:rowPull a s j<2*(a*s) :=
    DigitArith.lt_join ((div_lt_iff_lt_mul hm).2 hj) (mod_lt _ hm)
  simp only [pulley,Function.comp_apply,exitIx]
  split
  next p => have e:=negFiberIndex_lt p;omega
  split <;> omega
theorem motor_go {a s n j:Nat} (x:Line) (_hj:j<2*a*s) :
    motor a s n x j=unwind (a*s) n x (rowPull a s j) := by
  simp only [motor,pulley,send,applyC,id_eq,↓reduceIte,Function.comp_apply]; rfl

end
end
end OAI.PowerSaving.ReelKit.PlainAxis

namespace OAI.PowerSaving.AxisTensor
open ReelKit ReelKit.Reel Spectral
noncomputable section
variable [F:Venue]

def groupDepth (D : Nat) := 2*(18*D+31)
open DigitArith
def turn (r:Axes) (l s:Nat) (z x:Line) : Line := fun i=>
  idxApply (extent r l) (axisKron r (fun j=>powMat (z j)) l)
    (fun j=>x (i%s*extent r l+j)) (i/s)
theorem turns (r:Axes) (a b:Nat) (z x:Line) (i:Nat):
    turn r a (extent (shiftedAxes r a) b) z
      (turn (shiftedAxes r a) b (extent r a) (fun j=>z (a+j)) x) i =
    idxApply (extent r (a+b)) (axisKron r (fun j=>powMat (z j)) (a+b)) x i := by
  simp only [turn,idxApply]
  rw [extent_append,Venue.blocks]
  refine S_congr fun j hj=>?_
  simp only [div_join hj,mod_join hj,S_lmul]
  exact S_congr fun k hk=>by simp only [axisKron_split,div_join hk,mod_join hk,mul_assoc]
end
end OAI.PowerSaving.AxisTensor


namespace OAI.PowerSaving.RAM.Bench
open ReelKit ReelKit.Reel ReelKit.Stroke Spectral  Ty
noncomputable section
universe U
section
open Dual
variable [F:Venue]
variable {ι : Type U} {m : Bool} {c : Bench m ι}

open PlainAxis
theorem RootData.flip {D:ι→Nat} {r:ι→F.K} (hr:c.RootData D r):
    c.RootData D fun i=>(r i)⁻¹:=
  ⟨hr.1,hr.2.1,(hr.2.2.1.inv fun i _=>pow_nz (hr.2.2.2 i) _).congr fun _ _=>(invPower ..).symm,
    fun i e=>hr.2.2.2 i (inv_eq_zero_iff.mp e)⟩
theorem RootData.double {D:ι→Nat} {r:ι→F.K} (hr:c.RootData D r):
    c.RootData D fun i=>(r i)^2:=
  ⟨hr.1,hr.2.1,(hr.2.2.1.mul hr.2.2.1).congr fun _ _=>by simp only [pow_two,mul_pow],
    fun i=>pow_nz (hr.2.2.2 i) _⟩
end
end
end OAI.PowerSaving.RAM.Bench
end
end
end
