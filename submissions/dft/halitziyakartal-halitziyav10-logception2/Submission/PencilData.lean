prelude
import Submission.BareRadial
import Submission.Hinge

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
 Slab.H c.n 0 (c.dir i s j d e x) t=c.sign i s j d e t*Slab.H c.n 0 x (c.slide i s j d e t):=by
 have u (X:Line):Slab.H c.n 0 (Slab.H c.n 0 X) t=(2:σ.K)^c.n*X t:=by
   change (Slab.H c.n 0*Slab.H c.n 0) X t=_
   rw [H_square];rfl
 rw [dir,Bare.box,Op.smul_apply,Op.map_smul,Pi.smul_apply,Op.mul_apply,Op.mul_apply,u,←mul_assoc,inv_mul_cancel (Pro9.B10.Sparse.square_nz _),one_mul];rfl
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
 simp only [update,xor_assoc];ac_rfl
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
     rw [show a^^^c^^^(b^^^c)=(a^^^b)^^^(c^^^c) by ac_rfl,xor_self,Nat.xor_zero,xor_self]
   rw [u,chi_zero,one_mul]
 rw [spare p p (.inr z) (beamL ..),ite_eq_right z,←mul_assoc,phase,←chi_xor]
 congr 2
 rw [xor_comm (c.mem j c.P t) (c.mem j d t),xor_assoc _ (c.mem j c.P t),xor_assoc (c.mem j c.P t),←xor_assoc (c.mem j c.P t),xor_self,Nat.zero_xor];ac_rfl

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
  rw [z];unfold spark;ac_rfl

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
 have h:∃i<n,¬p i:=by
   apply Classical.byContradiction;intro z;exact e fun i l=>Classical.byContradiction fun r=>z ⟨i,l,r⟩
 obtain ⟨i,l,u⟩:=h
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
 have h3 (a b:σ.K)(X:Op):(a-b) • X=a • X-b • X:=by
   apply Op.point;intro f j;exact by rw [Op.sub_apply,Op.smul_apply,Op.smul_apply,Op.smul_apply,
    Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,mul_comm (a-b),mminus,mul_comm _ a,mul_comm _ b]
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
 · rw [ite_eq_left e]
   by_cases h:c.d<c.s b c.t
   · rw [ite_eq_left (And.intro h e),refund,←Op.add_smul,neg_add_cancel,Op.zero_smul]
   have u:c.bill b=0:=Walk.swept c.honest (Nat.pos_of_ne_zero fun q=>y (lowS l q)) (Nat.le_of_not_gt h)
   rw [ite_eq_right (show ¬(c.d<c.s b c.t ∧ c.quiet b w v) from fun q=>h q.1),u,mul_zero,Op.zero_smul,plus_zero]
 rw [ite_eq_right e,ite_eq_right (show ¬(c.d<c.s b c.t ∧ c.quiet b w v) from fun q=>e q.2),
   zero_mul,Op.zero_smul,plus_zero]
end

section
open Nat (xor_comm xor_assoc xor_self add_le_add_left)
open JordanProduct Resolver
open scoped Classical
set_option maxHeartbeats 1500000
variable (c:Panel)
def top:=c.start+c.r*c.t
def Z:=2^c.t*c.count*c.m
def N:=c.q*c.Z
def roof:=c.top+c.N*(c.t+1)
def ix (z:Nat):=z%c.m
def lane (z:Nat):=z/c.m%c.count
def extra (z:Nat):=z/c.m/c.count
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
theorem rem(p:i<c.N):i%c.Z<c.Z:=mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p))
theorem boundM (p:z<c.Z):c.ix z<c.m:=mod_lt _ (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt p))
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
theorem extV (c:Panel){A B:Op}(h:∀w,w<c.volume→c.V w*A=c.V w*B):A=B:=by
 refine Op.point fun x t=>?_
 have p:=congrArg (fun z:Op=>z x t) (h _ (c.homeL t))
 simpa only [Op.mul_apply,see,place,xor_self,Nat.zero_mul,Nat.xor_zero,update] using p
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
def check (i x u j y w:Nat):Prop:=
 Hinge.chunk 1 u j=(if c.pick x j=0 then w%2 else 0) ∧ y=c.put i x u w j
def valid (p:Route)(i x u j d e:Nat):Prop:=match p with
 |.free=>(c.pick x j=0 ↔ d=e)
 |.coded false=>c.check i x u j d e
 |.coded true=>c.check i x u j e d
def val (p:Route)(z j d e:Nat):σ.K:=if c.valid p (c.ix z) (c.lane z) (c.extra z) j d e then 1 else 0
def applyD (p:Route)(z j d e:Nat):=c.dir (c.ix z) (c.pick (c.lane z) j) j (c.LHS p d e) (RHS p d e)
def elem (p:Route)(z j d e:Nat):=c.val p z j d e • c.applyD p z j d e
def edge (p:Route)(z j d e:Nat):=c.elem p z j d e*(c.token j d e).gate
def hop (p:Route)(j f a:Nat):=(if f%c.Z=a%c.Z then (1:σ.K) else 0) •
 c.edge p (a%c.Z) j (a/c.Z/c.P) (a/c.Z%c.P)
variable {c}{p:Route}{a f n r:Nat}
open DigitArith
section
omit σ
theorem lim (p:Route)(u:d<c.P)(v:e<c.P):c.LHS p d e≤c.P ∧ RHS p d e≤c.P:=by
 cases p with
 | free=>exact ⟨le_of_lt u,le_of_lt v⟩
 | coded b=>exact ⟨le_refl _,by rw [RHS];split <;>omega⟩
theorem keyL (u:a<c.N):a/c.Z<c.q:=by
 apply (div_lt_iff_lt_mul (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt u))).mpr u
theorem rx (u:a<c.N):a/c.Z/c.P<c.P:=(div_lt_iff_lt_mul c.pp).mpr (keyL u)
theorem tx (c:Panel)(a:Nat):a/c.Z%c.P<c.P:=mod_lt _ c.pp
end

theorem elemL (u:z<c.Z)(h:j<c.t)(r:d<c.P)(s:e<c.P):
 Below c.start (c.elem p z j d e):=
 (signL _ (boundM u) h (lim p r s).1 (lim p r s).2).smul _
theorem hopL (u:a<c.N)(h:j<c.t):Below c.top (c.hop p j f a):=
 (((elemL (rem u) h (rx u) (c.tx a)).mono (le_add_right _ _)).mul (Digit.below _ (away h))).smul _
variable [Venue.Char0]
theorem join (u:a<c.N)(v:f<c.N)(h:j<k)(r:k<c.t)(p:Route):
 Commute (c.hop p j i a) (c.hop p k l f):=by
 have m {A B:Op} {x y:σ.K} (a:Commute A B):Commute (x • A) (y • B):=by
   unfold Commute
   rw [Op.smul_mul,Op.mul_smul,Op.smul_mul,Op.mul_smul,a.eq,←Op.smul_mul_smul,←Op.smul_mul_smul,mul_comm]
 have t:=Nat.lt_trans h r
 have g:=elemL (p:=p) (rem u) t (rx u) (c.tx a)
 have b:=elemL (p:=p) (rem v) r (rx v) (c.tx f)
 apply m
 unfold edge
 exact ((m (other (boundM (rem u)) (boundM (rem v)) t r (Nat.ne_of_lt h) ..)).mul_right
   (Digit.free _ (le_add_right ..) _ g)).mul_left
   ((Digit.free _ (le_add_right ..) _ b).symm.mul_right (Digit.free _ (show c.start+c.r*j+c.r≤c.start+c.r*k by
      rw [Nat.add_assoc,←mul_succ];exact add_le_add_left (mul_le_mul_left _ h) _) _ (Digit.below _ (le_refl _))))

def plan (h:c.roof≤n)(p:Route)(L:Gains):Chart c.N c.top c.t where
 factor:=c.hop p
 weight:=gain n L
 ff _ _ _ _ _ _ b l _ j _ k:=join j k b l _
 fw _ _ _ _ l _ j _:=(hopL j l).gain ((le_add_right ..).via h) _
 tf _ _ _ _ _ _ l _ _ j:=((hopL j l).tag (le_refl _) _).symm
 tw _ _ _ l j _:=tag_gain (lt_of_lt_of_le (Nat.add_lt_add_left (different 0 j (Nat.succ_le_succ l)) _) h) _

def phaseAt (c:Panel)(p:Route)(z j:Nat):=S (fun d=>S (c.edge p z j d) c.P) c.P
def path (c:Panel)(p:Route)(z:Nat):Nat→Op
 |0=>1
 |j+1=>c.phaseAt p z j*path c p z j
omit [Char0] in
theorem openPhase (u:z<c.Z)(h:w<c.volume)(r:j<c.t)(p:Route):
 c.V w*c.phaseAt p z j=S (fun e=>c.elem p z j (c.atV w j) e*c.V (c.move w j e)) c.P:=by
 rw [phaseAt,S_lmul,S_pick (c.letter w j)]
 · rw [S_lmul]
   refine S_congr fun e l=>?_
   rw [edge,←mul_assoc,(peer (elemL u r (c.letter w j) l) w).eq,mul_assoc,openToken h r (c.letter w j) l,ite_eq_left rfl]
 intro d a b
 rw [S_lmul]
 exact S_null fun e l=>by rw [edge,←mul_assoc,(peer (elemL u r a l) w).eq,mul_assoc,
    openToken h r a l,ite_eq_right (Ne.symm b),mul_zero]

theorem mapped (H:c.roof≤n)(p:Route)(L:Gains)(u:a<c.N)(j:Nat):
 word (plan H p L) j a=c.path p (a%c.Z) j:=by
 induction j generalizing a with
 |zero=>rfl
 |succ j ih=>
   rw [word,path,phaseAt,S_mul]
   change S (fun i=>c.hop p j a i*_) (c.q*c.Z)=_
   rw [blocks,q,blocks]
   refine S_congr fun d _=>?_
   rw [S_mul]
   refine S_congr fun e l=>?_
   rw [S_pick (rem u)]
   · rw [ih (lt_join (lt_join (by assumption) l) (rem u)),hop,div_join (rem u),
       mod_join (rem u),div_join l,mod_join l,ite_eq_left rfl,Op.smul_one]
   intro k g b
   rw [hop,mod_join g,ite_eq_right (Ne.symm b),Op.zero_smul,zero_mul]

def rest (c:Panel)(j w v:Nat):Prop:=∀d,j≤d→d<c.t→c.atV w d=c.atV v d
def trace (c:Panel)(p:Route)(z w v:Nat):Nat→Op
 |0=>1
 |j+1=>c.elem p z j (c.atV w j) (c.atV v j)*trace c p z w v j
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
omit [Char0] in
theorem steady (p:Route)(z w v:Nat)(h:j≤r)(l:k<c.P):
 c.trace p z (c.move w r k) v j=c.trace p z w v j:=by
 induction j with
 |zero=>rfl
 |succ j ih=>rw [trace,trace,past l (show j≠r by omega),ih (by omega)]

omit [Char0] in
theorem scan (u:z<c.Z)(h:w<c.volume)(a:j≤c.t)(p:Route):
 c.V w*c.path p z j=S (fun v=>if c.rest j w v then c.trace p z w v j*c.V v else 0) c.volume:=by
 induction j generalizing w with
 |zero=>
   have f {v:Nat}(l:v<c.volume):c.rest 0 w v↔w=v:=
    ⟨fun g=>(unpack h l).mp (fun j hj=>g j (zero_le _) hj),fun e _ _ _=>by rw [e]⟩
   rw [S_pick h,ite_eq_left ((f h).mpr rfl),path,trace,mul_one,one_mul]
   exact fun _ l b=>ite_eq_right fun a=>b ((f l).mp a).symm
 |succ j ih=>
   rw [path,←mul_assoc,openPhase u h a,S_mul]
   simp only [mul_assoc]
   rw [S_congr (fun e l=>congrArg (c.elem p z j (c.atV w j) e * ·)
     (ih (inMove h a l) (le_of_lt a)))]
   simp only [S_lmul];rw [S_comm]
   refine S_congr fun v _=>?_
   rw [S_pick (c.letter v j)]
   · rw [after a (c.letter v j),steady p z w v (le_refl _) (c.letter v j),trace]
     split <;> simp_all only [and_true,↓reduceIte,mul_assoc,mul_zero]
   intro d l g
   rw [after a l,ite_eq_right (fun r=>g r.2),mul_zero]

def unrolled (c:Panel)(p:Route)(i x w v j:Nat):Op:=match p with
 |.free=>c.bridge i x w v j
 |.coded b=>c.arm i x (if b then w else v) j
omit [Char0] in
theorem erase (c:Panel)(p:Route)(z w v j:Nat):
 c.trace p z w v j=if ∀k<j,c.valid p (c.ix z) (c.lane z) (c.extra z) k (c.atV w k) (c.atV v k)
 then c.unrolled p (c.ix z) (c.lane z) w v j else 0:=by
 induction j with
 |zero=>
   rw [ite_eq_left (fun _ k=>by omega)]
   cases p <;>rfl
 |succ j ih=>
   rw [trace,ih,elem,val];simp only [Nat.forall_lt_succ_right]
   split <;>split <;> simp_all only [and_true,and_false,↓reduceIte,Op.smul_one,
     Op.zero_smul,mul_zero,zero_mul]
   rw [ite_eq_left (show ∀k:Nat,k<j→True from fun _ _=>trivial)]
   cases p with
   |free=>rfl
   |coded b=>cases b <;>rfl

omit [Char0] in
theorem lowTrace (u:z<c.Z)(a:j≤c.t)(p:Route)(w v:Nat):
 Below c.start (c.trace p z w v j):=by
 induction j with
 |zero=>exact below_one _
 |succ j ih=>exact (elemL u a (c.letter w _) (c.letter v _)).mul (ih (le_of_lt a))

def scal (c:Panel)(p:Route)(x u:Nat):σ.K:=match p with
 |.free=>if u=0 then c.tax x*c.stamp x else 0
 |.coded false=>1
 |.coded true=>if c.d<c.s x c.t then c.refund x else 0
def reward (c:Panel)(p:Route)(L:Gains)(j k:Nat):σ.K:=
 if j<c.Z then c.scal p (c.lane j) (c.extra j)*(if p=.free then L (c.ix j) k else 1) else 0
def run (H:c.roof≤n)(p:Route)(L:Gains):=(plan H p (c.reward p L)).output
def row (c:Panel)(p:Route)(n:Nat)(L:Gains)(w v z:Nat):=
 c.scal p (c.lane z) (c.extra z) •
  ((if p=.free then gain n L (c.ix z) else 1)*(c.trace p z w v c.t*c.V v))
theorem view (H:c.roof≤n)(p:Route)(L:Gains)(h:w<c.volume):
 c.V w*run H p L=S (fun v=>S (c.row p n L w v) c.Z) c.volume:=by
 rw [run,Chart.output,S_lmul]
 change S _ (c.q*c.Z)=_
 rw [blocks,S_pick c.pQ]
 · simp only [Nat.zero_mul,Nat.zero_add]
   rw [S_comm]
   apply S_congr
   intro j a
   have m:j<c.N:=lt_of_lt_of_le a (le_mul_of_pos_left _ c.pQ)
   have e:gain n (c.reward p L) j=c.scal p (c.lane j) (c.extra j) •
     (if p=.free then gain n L (c.ix j) else 1):=by
     refine Op.point fun x t=>?_
     rw [gain,ChargedChart.diag_apply,reward,ite_eq_left a,Op.smul_apply,Pi.smul_apply]
     split
     · rw [gain,ChargedChart.diag_apply,mul_assoc]
     · rw [mul_one];rfl
   change c.V w*(word (plan H p _) _ _*gain n _ _)=_
   rw [mapped H p _ m,Nat.mod_eq_of_lt a,←mul_assoc,scan a h (le_refl _),e,S_mul]
   refine S_congr fun v l=>?_
   have f:Below n (c.trace p j w v c.t*c.V v):=
    (((lowTrace a (le_refl _) p w v).mono (le_add_right ..)).mul (Vlow l)).mono ((le_add_right ..).via H)
   rw [ite_eq_left (show c.rest c.t w v from fun _ b r=>by omega),Op.mul_smul,row]
   split
   · exact congrArg _ (f.gain (le_refl _) (L (c.ix j))).eq
   rw [one_mul,mul_one]
 intro j _ b
 exact S_null fun i _=>by
   have l:c.Z≤j*c.Z+i:=(le_mul_of_pos_left _ (Nat.pos_of_ne_zero b)).via (le_add_right ..)
   have e:gain n (c.reward p L) (j*c.Z+i)=0:=
    Op.point fun x t=>by rw [gain,ChargedChart.diag_apply,reward,ite_eq_right (Nat.not_lt.mpr l),zero_mul];rfl
   change c.V w*(_*gain n _ _)=_
   rw [e,mul_zero,mul_zero]

def entry (c:Panel)(p:Route)(n:Nat)(L:Gains)(i x u w v:Nat):Op:=
 c.scal p x u • ((if p=.free then gain n L i else 1)*
  ((if ∀k<c.t,c.valid p i x u k (c.atV w k) (c.atV v k) then c.unrolled p i x w v c.t else 0)*c.V v))
theorem grouped (H:c.roof≤n)(p:Route)(L:Gains)(h:w<c.volume):
 c.V w*run H p L=S (fun v=>S (fun i=>S (fun x=>S (fun u=>c.entry p n L i x u w v)
 (2^c.t)) c.count) c.m) c.volume:=by
 rw [view H p L h]
 refine S_congr fun v _=>?_
 rw [Z,blocks,S_comm]
 refine S_congr fun i hi=>?_
 rw [blocks,S_comm]
 refine S_congr fun x l=>S_congr fun u _=>?_
 simp only [row,erase,lane,extra,ix,div_join hi,mod_join hi,div_join l,mod_join l];rfl
theorem freeRead (H:c.roof≤n)(L:Gains)(h:w<c.volume):
 c.V w*run H .free L=S (fun v=>S (fun i=>gain n L i*(S (c.gift i w v) c.count*c.V v)) c.m) c.volume:=by
 rw [grouped H .free L h]
 refine S_congr fun v _=>S_congr fun i _=>?_
 rw [S_mul,S_lmul]
 refine S_congr fun x _=>?_
 rw [S_pick (two_pow_pos c.t)]
 · rw [gift,entry,scal,ite_eq_left rfl,ite_eq_left rfl]
   by_cases b:c.exactSlots x w v
   · rw [ite_eq_left b,ite_eq_left (show ∀k<c.t,c.valid .free i x 0 k (c.atV w k) (c.atV v k) from b),
       Op.smul_mul,Op.mul_smul];rfl
   rw [ite_eq_right b,ite_eq_right (show ¬∀k<c.t,c.valid .free i x 0 k (c.atV w k) (c.atV v k) from b),
     zero_mul,zero_mul,Op.zero_smul,zero_mul,mul_zero]
   exact Op.point fun _ _=>mul_zero _
 intro u _ g;rw [entry,scal,ite_eq_right g,Op.zero_smul]

variable {u:Nat}
omit [Char0] in
theorem front (c:Panel)(n:Nat)(L:Gains)(i x u y v:Nat):
 c.entry (.coded false) n L i x u y v=if c.joins i x u y v then c.arm i x v c.t*c.V v else 0:=by
 rw [entry,scal,Op.smul_one,ite_eq_right (by intro f;cases f),one_mul]
 by_cases h:c.joins i x u y v
 · rw [ite_eq_left h,ite_eq_left (show ∀k<c.t,c.valid (.coded false) i x u k (c.atV y k) (c.atV v k) from h)];rfl
 rw [ite_eq_right h,ite_eq_right (show ¬∀k<c.t,c.valid (.coded false) i x u k (c.atV y k) (c.atV v k) from h),zero_mul]
omit [Char0] in
theorem back (c:Panel)(n:Nat)(L:Gains)(i x u w y:Nat):
 c.entry (.coded true) n L i x u w y=if c.d<c.s x c.t ∧ c.joins i x u y w then
 c.refund x • (c.arm i x w c.t*c.V y) else 0:=by
 rw [entry,scal,ite_eq_right (show Route.coded true≠.free by intro f;cases f),one_mul]
 by_cases h:c.joins i x u y w
 · rw [ite_eq_left (show ∀k<c.t,c.valid (.coded true) i x u k (c.atV w k) (c.atV y k) from h)]
   simp only [h,and_true];split
   · rfl
   rw [Op.zero_smul]
 rw [ite_eq_right (show ¬∀k<c.t,c.valid (.coded true) i x u k (c.atV w k) (c.atV y k) from h),zero_mul,
   ite_eq_right (show ¬(c.d<c.s x c.t ∧ c.joins i x u y w) from fun a=>h a.2)]
 exact Op.point fun _ _=>mul_zero _

theorem select (C:c.Wide)(H:c.roof≤n)(L:Gains)(a:i<c.m)(b:x<c.count)(l:u<2^c.t)(p:y<c.volume)
 (g:c.d<c.s x c.t)(m:c.joins i x u y w):
 c.V y*run H (.coded false) L=S (fun v=>if c.joins i x u y v then c.arm i x v c.t*c.V v else 0) c.volume:=by
 rw [grouped H _ L p]
 refine S_congr fun v _=>?_
 simp only [front]
 rw [S_pick a]
 · rw [S_pick b]
   · rw [S_pick l]
     exact fun _ e r=>ite_eq_right fun f=>r (unique C m b a l g f b a e).2.2.symm
   exact fun _ e r=>S_null fun _ t=>ite_eq_right fun f=>r (unique C m b a l g f e a t).2.1.symm
 exact fun _ d s=>S_null fun _ e=>S_null fun _ t=>ite_eq_right fun f=>s (unique C m b a l g f e d t).1.symm
def aim (c:Panel)(t:Nat):=c.pos (c.site (c.home t))
def boost (c:Panel)(n:Nat)(L:Gains)(t:Nat):=L (c.site (c.home t)) (t/2^n)
def center (c:Panel)(n:Nat)(L:Gains):=ChargedChart.diag (c.boost n L)*Bare.selectK c.f c.aim
omit [Char0] σ in
theorem margin (c:Panel):c.n≤c.start:=
 (show c.n≤c.rack.cap from le_add_right ..).via (le_add_right ..)
omit [Char0] in
theorem pivot (H:c.roof≤n)(L:Gains)(p:y<c.volume)(u:c.site y=i)(a:i<c.m):
 c.V y*c.center n L=gain n L i*(Bare.K c.f (c.pos i)*c.V y):=by
 have A:c.V y*Bare.selectK c.f c.aim=Bare.K c.f (c.pos i)*c.V y:=by
   rw [←(peer (below_K ((fit a).via c.margin)) y).eq]
   refine Op.point fun x t=>?_
   change Bare.K c.f (c.aim (c.place y t)) x (c.place y t)=Bare.K c.f (c.pos i) x (c.place y t)
   rw [aim,home_at p,u]
 have D:c.V y*ChargedChart.diag (c.boost n L)=gain n L i*c.V y:=by
   rw [gain,←((Vlow p).gain ((le_add_right ..).via H) (L i)).eq]
   refine Op.point fun x t=>?_
   rw [Op.mul_apply,see,ChargedChart.diag_apply,boost,home_at p,u];rfl
 rw [center,←mul_assoc,D,mul_assoc,A]

def joint (c:Panel)(n:Nat)(L:Gains)(i x w v:Nat):=gain n L i*(c.refund x • c.clasp i x w v*c.V v)
def crossbar (c:Panel)(n:Nat)(L:Gains)(w y i x u v:Nat):Op:=
 if c.d<c.s x c.t ∧ c.joins i x u y w ∧ c.joins i x u y v then c.joint n L i x w v else 0
theorem fuse (C:c.Wide)(H:c.roof≤n)(L:Gains)(a:i<c.m)(b:x<c.count)(l:u<2^c.t)(p:y<c.volume)(w:Nat):
 c.entry (.coded true) n L i x u w y*(c.center n L*run H (.coded false) L)=
 S (c.crossbar n L w y i x u) c.volume:=by
 rw [back]
 split
 · rename_i e
   have A:Commute (c.arm i x w c.t) (gain n L i):=(armL a (le_refl _) _ _).gain
     ((le_add_right ..).via ((le_add_right ..).via H)) _
   rw [Op.smul_mul,mul_assoc,←mul_assoc (c.V y),pivot H L p (chosen e.2 b a l C e.1) a,
     mul_assoc (gain ..),mul_assoc (Bare.K ..),select C H L a b l p e.1 e.2]
   simp only [S_lmul,←Op.sum_smul]
   refine S_congr fun v _=>?_
   rw [crossbar]
   by_cases m:c.joins i x u y v
   · rw [ite_eq_left m,ite_eq_left (And.intro e.1 (And.intro e.2 m)),joint,Op.smul_mul,Op.mul_smul,clasp,
       ←mul_assoc (c.arm i x w c.t),A.eq]
     simp only [mul_assoc]
   rw [ite_eq_right m,ite_eq_right (fun z=>m z.2.2),mul_zero,mul_zero,mul_zero]
   exact Op.point fun _ _=>mul_zero _
 rename_i b
 rw [zero_mul]
 exact (S_null fun v _=>ite_eq_right (show ¬(c.d<c.s x c.t ∧ c.joins i x u y w ∧ c.joins i x u y v)
   from fun z=>b ⟨z.1,z.2.1⟩)).symm

omit [Char0] in
theorem push (f:Nat→Nat→Nat→Nat→Op)(m n r s:Nat):
 S (fun y=>S (fun i=>S (fun x=>S (f y i x) s) r) n) m=
 S (fun i=>S (fun x=>S (fun u=>S (fun y=>f y i x u) m) s) r) n:=by
 rw [S_comm];refine S_congr fun i _=>?_
 rw [S_comm];exact S_congr fun _ _=>S_comm ..

def solve (H:c.roof≤n)(L:Gains):=run H (.coded true) L*(c.center n L*run H (.coded false) L)
theorem paidRead (C:c.Wide)(H:c.roof≤n)(L:Gains)(h:w<c.volume):
 c.V w*solve H L=S (fun v=>S (fun i=>gain n L i*(S (c.rebate i w v) c.count*c.V v)) c.m) c.volume:=by
 rw [solve,←mul_assoc,grouped H _ L h]
 simp only [S_mul]
 rw [push]
 conv=>rhs;rw [S_comm]
 refine S_congr fun i a=>?_
 simp only [S_lmul]
 conv=>rhs;rw [S_comm]
 refine S_congr fun x b=>?_
 rw [S_congr (fun u l=>S_congr (fun y p=>fuse C H L a b l p w))]
 rw [S_congr (fun u _=>S_comm (fun y v=>c.crossbar n L w y i x u v) c.volume c.volume),S_comm]
 refine S_congr fun v _=>?_
 rw [S_congr (fun u l=>S_congr (fun y p=>show c.crossbar n L w y i x u v=
   if c.d<c.s x c.t ∧ c.quiet x w v ∧ u=c.carry x w ∧ y=c.middle i x u w then c.joint n L i x w v else 0 by
   simp only [crossbar,paired l p]))]
 rw [S_pick (c.carryL x w)]
 · rw [S_pick (c.middleL i x (c.carry x w) w)]
   · simp only [eq_self,and_true,rebate,joint]
     split
     · rfl
     rw [zero_mul,mul_zero]
   exact fun _ _ e=>ite_eq_right fun z=>e z.2.2.2
 exact fun _ _ e=>S_null fun _ _=>ite_eq_right fun z=>e z.2.2.1

def emit (H:c.roof≤n)(L:Gains):=solve H L+run H .free L
theorem works (C:c.Wide)(H:c.roof≤n)(L:Gains):
 emit H L=Bare.weighted c.m c.f (fun i t=>L i (t/2^n)):=by
 apply extV c
 intro w h
 rw [emit,left_distrib,paidRead C H L h,freeRead H L h,←S_add,S_pick h]
 · rw [←S_add,weighted,S_lmul]
   refine S_congr fun i a=>?_
   change _=c.V w*(gain n L i*Bare.K c.f (c.pos i))
   rw [←left_distrib,←right_distrib,balance a h h,ite_eq_left rfl,←mul_assoc (c.V w),gain,
     ((Vlow h).gain ((le_add_right ..).via H) (L i)).eq,mul_assoc,(peer (below_K ((fit a).via c.margin)) w).eq]
 intro v l b
 rw [←S_add]
 exact S_null fun i a=>by rw [←left_distrib,←right_distrib,balance a h l,ite_eq_right (Ne.symm b),zero_mul,mul_zero]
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
def pilot (j i:Nat):=j*c.q+i/c.Z
def slotL (j i:Nat):=c.pick (c.lane (i%c.Z)) j
def locAt (i l u:Nat):=c.pos i+u*c.f+c.b*(l-1)
def switchOff (p:Route)(r l:Nat):=if l=0 then 1 else if c.hand p r=c.glove p r then 1 else 0
def pin (p:Route)(j i:Nat):Pin:=
 ⟨c.locAt (c.ix (i%c.Z)) (c.slotL j i) 0,c.locAt (c.ix (i%c.Z)) (c.slotL j i) 1,c.pilot j i,
 c.switchOff p (c.pilot j i) (c.slotL j i)⟩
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
theorem slotBd (c:Panel)(j i:Nat):c.slotL j i≤c.d:=by
 have a:c.slotL j i<2^c.L:=Walk.inWord ..
 unfold d;omega
theorem entryBd (p:i<c.m)(v:l≤c.d)(a:u≤1)(x:0<c.t):c.locAt i l u+c.b≤c.n:=by
 have y:=fit p
 have b:=mul_le_mul_right c.f a
 rw [Nat.one_mul] at b
 have z:c.b*(l-1+1)≤c.f:=by
   rw [f,Nat.mul_comm c.d];exact mul_le_mul_left _ (by unfold t at x;omega)
 rw [mul_succ] at z;unfold locAt;omega
theorem good (g:j<c.t)(a:i<c.N)(p:Route):c.rack.safe (c.pin p j i):=
 ⟨entryBd (boundM (rem a)) (c.slotBd j i) (by decide) (Nat.zero_lt_of_lt g),
  entryBd (boundM (rem a)) (c.slotBd j i) (by decide) (Nat.zero_lt_of_lt g),
  lt_join g (keyL a)⟩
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
theorem direction (c:Panel)(p:Route)(j i:Nat):
 (c.dock p).showAt (c.pilot j i) (c.pin p j i)=
 c.dir (c.ix (i%c.Z)) (c.slotL j i) (c.shard (c.pilot j i)) (c.hand p (c.pilot j i)) (c.glove p (c.pilot j i)):=by
 rw [Dock.showAt]
 change (if c.switchOff p (c.pilot j i) (c.slotL j i)=0 then _ else _)=_
 by_cases g:c.slotL j i=0
 · rw [g,skip,switchOff,ite_eq_left rfl,ite_eq_right (by decide)]
 by_cases d:c.hand p (c.pilot j i)=c.glove p (c.pilot j i)
 · rw [d,same,switchOff,ite_eq_right g,ite_eq_left d,ite_eq_right (by decide)]
 rw [switchOff,ite_eq_right g,ite_eq_right d,ite_eq_left rfl]
 have h (u t:Nat):=beamAt (Nat.pos_of_ne_zero g) (c.slotBd j i) (c.ix (i%c.Z)) u t
 refine Bare.H_compare c.rack.n fun x=>funext fun t=>?_
 rw [Rack.readDir,show c.rack.n=c.n from rfl,rd]
 simp only [dock,wrist,ite_eq_right d,pin,Rack.light,Rack.shift,rack,h];rfl

def tone (c:Panel)(p:Route)(j i k:Nat):σ.K:=
 -((if k%c.Z=i%c.Z then 1 else 0)*c.val p (i%c.Z) j (i/c.Z/c.P) (i/c.Z%c.P))

theorem loom_eq (H:c.roof≤n)(p:Route)(L:Gains):
 (c.loom p).all (c.pin p) (c.tone p)=(plan H p L).earlier:=by
 rw [Loom.all,Chart.earlier]
 refine S_congr fun j hj=>?_
 rw [stage,S_comm]
 refine S_congr fun i a=>?_
 change slabTag c.top (c.N*j) c.N i (c.tone p j i)*
    ((c.dock p).showAt (c.pilot j i) (c.pin p j i)*(c.hook (c.pilot j i)).gate)=_
 rw [direction,slabTag,S_mul]
 refine S_congr fun k _=>?_
 simp only [JordanProduct.link,show (plan H p L).factor=c.hop p from rfl,hop,elem,edge,Op.mul_smul,Op.smul_mul,←Op.smul_mul_smul]
 unfold JordanProduct.sign
 rw [JordanWigner.skew _ _ _ (Nat.ne_of_gt (different k (show i<c.N from a) (lt_succ_self _)))]
 simp only [JordanProduct.bit,mul_succ,tone,hand,glove,hook,shard,a0,a1,pilot,
  div_join (keyL a),mod_join (keyL a),slotL,applyD,mul_assoc]
 exact Op.point fun _ _=>by simp only [Op.smul_apply,Pi.smul_apply,Op.neg_apply,Pi.neg_apply,
   Op.mul_apply,neg_mul,mul_neg]
end

section
open Resolver Motion MixedLifts PathPaid
set_option maxHeartbeats 1400000
structure Space (c:Panel)(k:Nat):Prop where
 pos:0<c.a
 time:0<c.t
 wide:c.Wide
 dim:c.r*c.t≤18*c.a
 room:c.roof≤k-c.m
 small:4*c.f≤k
 area:c.rack.span+c.N≤k/2
 slots:c.N+c.N≤k/2
 label:c.r*c.t+c.a≤k/2
namespace Space
omit σ
variable {c:Panel}{k:Nat}(s:Space c k)
include s
theorem mp:0<c.m:=by have:=Nat.one_lt_two_pow (ne_of_gt s.pos);unfold m ListCode64.queries;omega
theorem zp:0<c.Z:=Nat.mul_pos (Nat.mul_pos (two_pow_pos _) (two_pow_pos _)) s.mp
theorem np:0<c.N:=Nat.mul_pos c.pQ s.zp
omit s in
theorem bdM (c:Panel):c.m≤c.N:=(le_mul_of_pos_left _ (Nat.mul_pos (two_pow_pos c.t) (two_pow_pos (c.L*c.t)))).via
 (le_mul_of_pos_left _ c.pQ)
theorem bdN:c.N≤k:=by have:=s.slots;omega
theorem key:2^c.a≤k:=by
 have h:2^c.a-1≤c.N:=bdM c
 have:=s.np;have:=s.slots;omega
theorem topK:c.top≤k:=(le_add_right ..).via (s.room.via (sub_le ..))
theorem startK:c.start≤k:=(le_add_right ..).via s.topK
theorem dimK:c.r*c.t≤k:=by have:=s.label;omega
theorem bdT:c.t≤k:=(le_mul_of_pos_left _ (by unfold Panel.r;omega:0<c.r)).via s.dimK
theorem bdR:c.r≤k:=(le_mul_of_pos_right _ s.time).via s.dimK
theorem bdL:c.L≤c.r:=by have:=s.time;unfold Panel.r;omega
theorem bdB:c.b≤c.f:=le_mul_of_pos_left _ (by have:=s.time;unfold t at *;omega:0<c.d)
theorem count:c.M≤k:=by
 have j:=le_mul_of_pos_right c.q s.zp
 rw [M,Nat.mul_comm]
 exact (mul_le_mul j (le_add_right _ 1)).via (le_of_add_left_le (s.room.via (sub_le ..)))
theorem home:c.rack.cap≤k:=(le_add_right ..).via s.startK
theorem bit:c.a≤k:=by have:=s.label;omega
end Space

universe v
variable {mode:Bool}{ι:Type u}{b:Bench mode ι}{κ:Type v}{o:Bench mode κ}{φ:κ→ι}
 {C:ι→Panel}{K X Y D:ι→Nat}
structure Stock (b:Bench mode ι)(K:ι→Nat)(C:ι→Panel):Prop where
 kit:Shear.Ready b K fun i=>(C i).f
 shape:∀i,Space (C i) (K i)
 k:b.FreeWord K
 a:b.FreeWord fun i=>(C i).a
 H:b.FreeWord fun i=>(C i).H
 L:b.FreeWord fun i=>(C i).L
 depth:b.FreeWord fun i=>(C i).b

namespace Stock
variable (q:Stock b K C)
include q
theorem lift (e:o.FreeReads b φ):Stock o (fun i=>K (φ i)) (fun i=>C (φ i)):=
 ⟨q.kit.link e,fun _=>q.shape _,q.k.transfer e,q.a.transfer e,q.H.transfer e,q.L.transfer e,q.depth.transfer e⟩
theorem m:b.FreeWord fun i=>(C i).m:=(q.kit.tools.power q.a fun i=>(q.shape i).bit).sub (.wc 1)
theorem r:b.FreeWord fun i=>(C i).r:=(WordIn.wc 1).add (q.L.add (q.H.add (.wc 3)))
theorem P:b.FreeWord fun i=>(C i).P:=q.kit.tools.power q.r fun i=>(q.shape i).bdR
theorem pairs:b.FreeWord fun i=>(C i).q:=q.P.mul q.P
theorem d:b.FreeWord fun i=>(C i).d:=(q.kit.tools.power q.L fun i=>(q.shape i).bdL.via (q.shape i).bdR).sub (.wc 1)
theorem t:b.FreeWord fun i=>(C i).t:=(WordIn.wc 3).mul q.d
theorem count:b.FreeWord fun i=>(C i).count:=q.kit.tools.power (q.L.mul q.t) fun i=>
 (mul_le_mul_right _ (q.shape i).bdL).via (q.shape i).dimK
theorem z:b.FreeWord fun i=>(C i).Z:=
 ((q.kit.tools.power q.t fun i=>(q.shape i).bdT).mul q.count).mul q.m
theorem N:b.FreeWord fun i=>(C i).N:=q.pairs.mul q.z
theorem rig:Rig b K (fun i=>(C i).rack):=
 ⟨⟨q.kit.tools,fun i=>(mul_le_mul_left _ (q.shape i).bdB).via (q.kit.fit i),q.depth⟩,
   ((WordIn.wc 2).mul q.kit.f).mul q.m,q.t.mul q.pairs,fun i=>(q.shape i).count,
   fun i=>(q.shape i).home,fun i=>(le_add_right ..).via (le_of_add_right_le (q.shape i).area)⟩
theorem start:b.FreeWord fun i=>(C i).start:=q.rig.cap.add (q.depth.mul (q.t.mul (q.P.add (.wc 1))))
theorem top:b.FreeWord fun i=>(C i).top:=q.start.add (q.r.mul q.t)
theorem small (l:∀i,X i<(C i).N):Small K X:=
 (Small.self _).mono fun i=>(le_of_lt (l i)).via (q.shape i).bdN
theorem vol:Small K fun i=>(C i).volume:=by
 refine ((Small.self _).pow 18).mono fun i=>?_
 exact (pow_le_pow_right (by decide:0<2) (q.shape i).dim).via (by
   rw [Nat.mul_comm 18,Nat.pow_mul];exact Nat.pow_le_pow_left (q.shape i).key _)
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

end Stock

def drive (c:Panel)(on:Bool)(m:Nat):Gains:=if on then prefixGain m else fun i x=>chi c.m (x%2^c.m) (2^i)
namespace Gear
open scoped Classical
variable {J I W U A:ι→Nat}(g:Gear b C)
include g
theorem countM:b.PolyWord fun i=>(C i).count:=(g.data.bits.mul g.data.total).pow2 g.data.room
theorem zword:b.PolyWord fun i=>(C i).Z:=
 ((g.data.total.pow2 g.carry).mul g.countM).mul g.mword
theorem mark (B:b.PolyWord X)(V:b.PolyWord U)(F:b.PolyWord I)
 (R:b.PolyWord J)(l:∀i,J i<(C i).t)(y:b.PolyWord Y)(w:b.PolyWord W):
 b.Decides fun i=>(C i).check (I i) (X i) (U i) (J i) (Y i) (W i):=by
 have t:=g.data.word B R l
 have u:=Hinge.ck (WordIn.wc 1) R V (g.carry.mono fun i=>le_of_eq (by rw [Nat.one_mul])) l
 exact (Decides.eq u (iteN (Decides.eq t (.wc 0)) (w.residue (.wc 2)) (.wc 0))).both
    (Decides.eq y (g.writeM F B V w R l))
theorem toneM (p:Route)(i:b.PolyWord I)(k:b.PolyWord Y)(r:b.PolyWord J)(l:∀i,J i<(C i).t):
 b.Computes sc fun s=>(C s).tone p (J s) (I s) (Y s):=by
 have u:=g.Pword (fun i=>Nat.zero_lt_of_lt (l i))
 have f:=i.residue g.zword
 have h:=Decides.eq (k.residue g.zword) f
 have m:=i.div g.zword
 have d:=m.div u
 have e:=m.residue u
 have j:=f.div g.mword
 have x:=j.residue g.countM
 have v:=j.div g.countM
 have y:b.Decides fun a=>(C a).valid p ((C a).ix (I a%(C a).Z)) ((C a).lane (I a%(C a).Z))
     ((C a).extra (I a%(C a).Z)) (J a) (I a/(C a).Z/(C a).P) (I a/(C a).Z%(C a).P):=by
    cases p with
    |free=>
      have A:=iteN (Decides.eq (g.data.word x r l) (.wc 0)) (.wc 0) (.wc 1)
      have B:=iteN (Decides.eq d e) (.wc 0) (.wc 1)
      refine (Decides.eq A B).of_iff ?_
      intro s
      simp only [valid,lane,pick];split <;>split <;>simp_all
    |coded a=>cases a
              · exact g.mark x v (f.residue g.mword) r l d e
              exact g.mark x v (f.residue g.mword) r l e d
 exact PolyCan.neg ((Computes.ite h Can.one Can.zero).mul (Computes.ite y Can.one Can.zero))
theorem taxM (x:b.PolyWord X):b.Computes sc fun i=>(C i).tax (X i):=by
 let e:=PolyReads.scan b (fun i=>(C i).t)
 have j:=(g.moved e).data.word (draw e x) (scanIndex g.data.total) (fun i=>i.hj)
 exact prodScalar g.data.total g.data.total.small _ (Computes.ite (Decides.eq j (.wc 0)) Can.one (PolyCan.neg Can.one))
variable [Char0]
theorem scalM (p:Route)(j:b.PolyWord X):
 b.Computes sc fun i=>(C i).scal p ((C i).lane (X i)) ((C i).extra (X i)):=by
 have f:=j.div g.mword
 have l:=f.residue g.countM
 have u:=f.div g.countM
 cases p with
 |free=>exact Computes.ite (Decides.eq u (.wc 0)) ((g.taxM l).mul (g.data.gradeM false l)) Can.zero
 |coded a=>
    cases a
    · exact Can.one
    exact Computes.ite (Decides.lt g.data.n (g.rank l g.data.total (fun _=>le_refl _)))
                 (PolyCan.neg ((g.taxM l).mul (g.data.gradeM true l))) Can.zero
end Gear

namespace Stock
variable (q:Stock b K C)
theorem eqF {V:ι→Nat} (x:b.FreeWord X)(y:b.FreeWord Y)(u:b.FreeWord D)(v:b.FreeWord V):
 b.FreeWord fun i=>if X i=Y i then D i else V i:=by
  let t:=(x.sub y).add (y.sub x)
  refine ⟨(t.toMoves.branch u.toMoves v.toMoves).toPoly _ |>.congr ?_,
          (u.small.add v.small).mono fun _=>by split <;>omega⟩
  intro i
  by_cases h:X i=Y i
  · simp [h]
  rw [ite_eq_right (by omega),ite_eq_right h]
include q
theorem endpoints (p:Route)(x:b.FreeWord X):
 (b.FreeWord fun i=>(C i).hand p (X i)) ∧ b.FreeWord fun i=>(C i).glove p (X i):=by
 have r:=x.residue q.pairs
 have d:=r.div q.P
 have e:=r.residue q.P
 cases p with
 |free=>exact ⟨d,e⟩
 |coded a=>cases a
           · exact ⟨q.P,e⟩
           exact ⟨q.P,d⟩
theorem pins (p:Route)(x:b.FreeWord X)(l:∀i,X i<(C i).t):
  Pins b (fun i=>(C i).N) (fun i=>(C i).pin p (X i)):=by
 intro κ o φ j E J _
 have h:=q.lift E
 have a:=J.residue h.z
 have y:=x.transfer E
 have t:=h.kit.read h.L (h.L.mul y) (fun i=>(h.shape i).bdL.via (h.shape i).bdR)
    (fun i=>(mul_le_mul (h.shape i).bdL (le_of_lt (l _))).via (h.shape i).dimK)
    ((a.div h.m).residue h.count)
 have g:=(y.mul h.pairs).add (J.div h.z)
 have w:=h.endpoints p g
 have f:=h.kit.f
 have m:=((WordIn.wc 2).mul f).mul (a.residue h.m)
 have v (k:Nat):=(m.add ((WordIn.wc k).mul f)).add (h.depth.mul (t.sub (.wc 1)))
 exact ⟨v 0,v 1,g,eqF t (.wc 0) (.wc 1) (eqF w.1 w.2 (.wc 1) (.wc 0))⟩
theorem tint (p:Route)(x:b.FreeWord X)(l:∀i,X i<(C i).t):
  Motion.Cloth b (fun i=>(C i).N) K (fun i=>(C i).tone p (X i)):=by
 intro κ o φ j k E J W L R
 have h:=q.lift E
 exact h.run J W (x.transfer E) (h.small L) (h.small R)
    ((Small.self _).mono fun i=>(le_of_lt (l _)).via (h.shape i).bdT) (fun g i k r=>g.toneM p i k r (fun _=>l _))
theorem spun (p:Route):Spun b K (fun i=>(C i).loom p) (fun i=>(C i).pin p) (fun i=>(C i).tone p):=by
 let E:=FreeReads.scan b (fun i=>(C i).M)
 have h:=q.lift E
 have u:=scanIndex q.rig.m
 have d:=h.endpoints p u
 have L {a:During (fun i=>(C i).M)→Nat}(x:(b.scan fun i=>(C i).M).FreeWord a):=
    h.rig.cap.add (h.depth.mul ((u.div h.pairs).add (h.t.mul x)))
 have g:=q.lift (FreeReads.scan b (fun i=>(C i).t))
 exact ⟨q.rig,q.t,q.pairs,q.z,q.top,fun i=>(q.shape i).time,
   fun i=>(q.shape i).room.via (sub_le ..),fun i=>(q.shape i).area,fun i=>(q.shape i).slots,
   L (eqF d.1 d.2 h.P d.1),L d.2,g.pins p (scanIndex q.t) (fun i=>i.hj),
   fun _ _ x _ l=>good x l p,fun _ _ _ _ _=>rfl,g.tint p (scanIndex q.t) (fun i=>i.hj)⟩
theorem arm (m:b.FreeWord D)(on:Bool)(j:b.FreeWord X)(y:b.FreeWord Y)(l:∀i,X i<(C i).m):
 b.Now sc fun i=>(C i).drive on (D i) (X i) (Y i):=by
 cases on
 · have bit:=q.kit.bit y j fun i=>(le_of_lt (l i)).via ((Space.bdM _).via (q.shape i).bdN)
   refine (bit.toMoves.branch (Can.neg Can.one) Can.one).congr fun i=>?_
   simp only [drive,Bool.false_eq_true,↓reduceIte,Slab.chi_trunc]
   rw [chi,P_pick (l i) (by intro a _ e;simp [Ne.symm e])]
   split <;> simp_all
 exact ((m.sub j).toMoves.branch Can.zero Can.one).congr fun _=>by
   simp only [drive,↓reduceIte,prefixGain];split <;>split <;>first|rfl|omega
variable [Char0]
theorem signal (p:Route)(m:b.FreeWord D)(on:Bool):
 Signal b (fun i=>(C i).Z) (fun i=>(C i).m) K (fun i=>(C i).reward p ((C i).drive on (D i))):=by
 intro κ o φ j k E J W L _
 have h:=q.lift E
 have a:=h.small (X:=j) fun i=>lt_of_lt_of_le (L i) (le_mul_of_pos_left _ (C (φ i)).pQ)
 have T:=h.run J J J a a a (τ:=sc) (fun g i _ _=>g.scalM p i)
 have d:=h.arm (m.transfer E) on (J.residue h.m) W (fun i=>boundM (L i))
 by_cases e:p=.free
 · exact (T.mul (d.toPoly _)).congr fun i=>by simp only [reward,L i,e,↓reduceIte];rfl
 exact (T.mul Can.one).congr fun i=>by simp only [reward,L i,e,↓reduceIte]
end Stock
end

open Resolver Motion MixedLifts PathPaid
open Nat (le_add_left)
set_option maxHeartbeats 1450000
def scale (c:Panel)(k s:Nat):=Slab.rows k c.N*s
def linkW (c:Panel)(u v:Nat):=u+c.M*(c.M*v)
def routeW (c:Panel)(u v:Nat):=c.t*c.linkW u v
def toll (c:Panel)(u v:Nat):=c.t*(u+c.t*v)
variable {ι:Type u}{mode:Bool}{C:ι→Panel}{K U V Z sf wf:ι→Nat}
 {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
namespace Stock
variable (q:Stock (antimix mode bank head) K C)
include q
theorem privateM [Char0] (wa:Slab.Walsh mode cl bank (fun i=>(C i).f) wf)
 (m:(antimix mode bank head).FreeWord Z)(on:Bool):
 Executes mode cl bank (fun i=>2^K i) head
 (fun i=>(C i).center (K i-(C i).m) ((C i).drive on (Z i))) (fun i=>7*2^K i)
 (fun i=>2*(Slab.rows (K i) (C i).f*wf i)):=by
 let D i:=K i-(C i).m
 have R (i:ι):(C i).start≤K i:=(q.shape i).startK
 obtain ⟨v,pay,g⟩:=keyed (τ:=Ty.w) (y:=fun _ _=>0) q.kit q.start
   (q.r.mul q.t) (.wc 0) R (fun i=>by have:=(q.shape i).label;omega)
   (fun i v _=>(C i).site v) (by
      intro κ t φ S Y f j _ l _
      have r:=q.lift f
      have a:=r.vol.mono fun i=>le_of_lt (l i)
      exact r.run j j j a a a (fun t b _ _=>(t.siteM b).dry))
   (.wc 0) (fun _ _ _=>two_pow_pos _)
 let b:=antimix mode bank (s:=Ty.p hdr (Ty.a Ty.w)) (fun i=>(head i,v i))
 have p:=q.lift (show b.FreeReads (antimix mode bank head) id from ⟨Can.first,Small.self _⟩)
 have li (i:ι)(x:Nat):(C i).site x<(C i).m:=by
    have:=(q.shape i).mp;unfold site;omega
 have law i:Bare.Choice (2*(C i).f) (C i).start (C i).aim:=by
    refine Bare.Choice.above (fun _=>(fit (li _ _)).via (C i).margin) ?_
    intro t s h; simp only [aim,home,field,h]
 have i:b.FreeWord (fun j=>(C j).m):=p.m
 have z:(b.scan (fun i=>2^K i)).FreeWord (fun t=>(C t.i).site ((C t.i).home t.j)):=
    ⟨g.toPoly _,(i.small.reindex During.i).mono fun _=>le_of_lt (li ..)⟩
 have pos:=((WordIn.wc 2).mul (p.kit.f.transfer (FreeReads.scan b (fun i=>2^K i)))).mul z
 obtain ⟨H,x⟩:=p.kit.walk
 have hy:=x.div ((p.kit.link H).tools.power ((p.k.sub p.m).transfer H) (fun _=>sub_le ..))
 have gain:=(p.lift H).arm ((m.transfer (show b.FreeReads _ id from ⟨Can.first,Small.self _⟩)).transfer H)
   on z hy (fun _=>li ..)
 have out:=Bare.chosen_ready (hdr:=Ty.p hdr (Ty.a Ty.w)) (head:=fun i=>(head i,v i))
    (P:=fun i=>(C i).aim) (G:=fun i=>(C i).boost (D i) ((C i).drive on (Z i)))
    p.kit R pos gain law wa
 exact (out.header (Can.id.pair pay)).mono (fun _=>by dsimp;omega) (fun _=>le_refl _)

variable [Char0] (sg:CliffordCNOT.Signed mode cl bank (fun i=>(C i).N) (fun i _=>sf i))
 (sup:Executes mode cl bank (fun i=>2^K i) head (fun i=>(C i).rack.base) U V)
include sg sup in
theorem earlierM (z:Route)(L:ι→Gains):
 Executes mode cl bank (fun i=>2^K i) head (fun i=>(plan (q.shape i).room z (L i)).earlier)
   (fun i=>2^20*(C i).linkW (U i) (2^K i)) (fun i=>2^20*(V i+(C i).t*(C i).scale (K i) (sf i))):=by
 have e i:=loom_eq (q.shape i).room z (L i)
 simp only [←e]
 let E:=FreeReads.scan (antimix mode bank head) (fun i=>(C i).M)
 have h:=q.lift E
 have x:=scanIndex q.rig.m
 have d:=x.residue h.pairs
 exact (q.spun z).physical (D:=fun i=>(C i).hook) (fun i _ l=>(away (shardL l)).via (q.shape i).topK)
   (h.start.add (h.r.mul (x.div h.pairs))) h.r ((d.residue h.P).residue h.P) ((d.div h.P).residue h.P) (fun _=>rfl) sg sup


omit q [Char0] σ in
theorem tariff {d v g:Nat}(a:0<d)(p:v≤g):
 let A:=2*d*(2^20*g)+(d+1)*(3*v)
 let B:=A+d*(v+2)
 (0<v→B+11*v+(11*v+B)+(d+1)+v≤2^24*(d*g)) ∧ A+2*v+(2*v+A)≤2^24*(d*g):=by
 have b:=mul_le_mul_left d p
 have c:=le_mul_of_pos_left v a
 dsimp only
 rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]
 simp only [Nat.mul_assoc,Nat.mul_left_comm d (2^20),Nat.mul_left_comm d 3,Nat.mul_comm d 2]
 exact ⟨fun z=>by have:=le_mul_of_pos_right d z;omega,by omega⟩
omit q [Char0] σ in
theorem marginM (c:Panel)(a:0<c.t)(u v:Nat):v≤c.routeW u v:=by
 have m:=Nat.mul_pos a c.pQ
 have l:v≤c.M*v:=le_mul_of_pos_left v m
 exact (l.via (mul_le_mul_left c.M l)).via ((le_add_left ..).via (le_mul_of_pos_left _ a))
include sg sup
variable (m:(antimix mode bank head).FreeWord Z)(a:∀i,Z i≤(C i).m)(on:Bool)
include m
theorem pathM (z:Route):
 Executes mode cl bank (fun i=>2^K i) head (fun i=>Panel.run (q.shape i).room z ((C i).drive on (Z i)))
   (fun i=>2^24*(C i).routeW (U i) (2^K i)) (fun i=>2^24*(C i).toll (V i) ((C i).scale (K i) (sf i))):=by
 let L i:=(C i).reward z ((C i).drive on (Z i))
 let t i:=plan (q.shape i).room z (L i)
 have fit (i:ι):(C i).top+(C i).N*(C i).t+(C i).N≤K i-(C i).m:=by
    rw [Nat.add_assoc,←mul_succ];exact (q.shape i).room
 have init:Executes mode cl bank (fun i=>2^K i) head (fun i=>(t i).marker)
     (fun i=>3*2^K i) (fun i=>(C i).scale (K i) (sf i)):=by
   have eq (i:ι):(t i).marker=Slab.slab (C i).top (C i).N:=by
     unfold JordanProduct.Chart.marker JordanProduct.layer Slab.slab
     refine S_congr fun j _=>?_
     change JordanWigner.generator (C i).top ((C i).N*0+j) * 1=_
     rw [Nat.mul_zero,Nat.zero_add,mul_one]
   simp only [eq]
   have p:=Slab.signed (head:=head) (n:=fun i=>(C i).N) (a:=fun i=>(C i).top)
     (fun i=>by have:=fit i;omega) q.kit.hw q.kit.tools.power q.top q.N sg
   simp only [one_mul] at p
   exact p
 have h:=PathPaid.execute q.kit.hw q.t (q.earlierM sg sup z L) init
 have f:=Motion.paid (W:=L) q.kit q.top q.N (q.N.mul q.t) q.m q.k fit
    (fun i=>by have a:=Space.bdM (C i);have y:=(q.shape i).slots;omega)
    q.z (fun i=>le_mul_of_pos_left _ (C i).pQ)
    (fun _ _ _ e=>ite_eq_right (Nat.not_lt_of_ge e)) (q.signal z m on) sg
 have x:=Tree.unscalePair (T:=fun i=>(t i).output) q.kit.hw (q.t.add (.wc 1)) (Bare.chain f h) (Bare.chain h f)
    (fun i=>JordanProduct.charge (t i))

 apply x.mono <;> rintro ⟨i,_⟩ <;>dsimp only [routeW,toll]
 · apply (tariff (q.shape i).time _).1 (two_pow_pos _)
   have m:0<(C i).M:=Nat.mul_pos (q.shape i).time (C i).pQ
   exact (le_mul_of_pos_left _ m).via ((le_mul_of_pos_left _ m).via (Nat.le_add_left ..))
 have k:=(tariff (g:=V i+(C i).t*(C i).scale (K i) (sf i)) (q.shape i).time
    (show (C i).scale (K i) (sf i)≤_ from (le_mul_of_pos_left _ (q.shape i).time).via (Nat.le_add_left ..))).2
 dsimp only [scale] at k ⊢;rw [Nat.mul_left_comm _ 3] at k;omega

include a in
theorem invoice (wa:Slab.Walsh mode cl bank (fun i=>(C i).f) wf):
 Executes mode cl bank (fun i=>2^K i) head
   (fun i=>if on then Bare.T (Z i) (C i).f else weighted (C i).m (C i).f (Halo.tune (C i).m (K i-(C i).m)))
   (fun i=>2^30*(C i).routeW (U i) (2^K i)) (fun i=>2^30*((C i).toll (V i) ((C i).scale (K i) (sf i))+
     Slab.rows (K i) (C i).f*wf i)):=by
 have e i:(if on then Bare.T (Z i) (C i).f else weighted (C i).m (C i).f (Halo.tune (C i).m (K i-(C i).m)))=
    emit (q.shape i).room ((C i).drive on (Z i)):=by
    rw [works (q.shape i).wide]
    cases on
    · rfl
    have hm:=a i
    symm
    unfold weighted Bare.T
    have z:ChargedChart.diag (fun _=>0)=0:=Op.point fun _ _=>zero_mul _
    rw [←Op.sum_mask (fun j=>Bare.K (C i).f (2*(C i).f*j)) hm]
    refine S_congr fun j _=>?_
    by_cases u:j<Z i <;>simp [drive,prefixGain,u,z,ChargedChart.diag_one,one_mul,zero_mul]
 simp only [e,emit,solve]
 have p:=q.pathM sg sup m on
 have u:=Bare.chain (p (.coded true)) (Bare.chain (q.privateM wa m on) (p (.coded false)))
 exact (plus q.kit.hw u (p .free)).mono (fun i=>by
   have:=marginM (C i.1) (q.shape i.1).time (U i.1) (2^K i.1);dsimp;omega) (fun _=>by dsimp;omega)
end Stock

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
namespace Label.Panel
variable {ι:Type u}{mode:Bool}{C:ι→Panel}{K U V Z sf wf:ι→Nat}
 {cl:Paint}{r:Port}{bank:Bank r ι}{hdr:Ty}{head:ι→hdr.Cell}
namespace Stock
open PathPaid MixedLifts Motion
variable (q:Stock (antimix mode bank head) K C)
include q
theorem mount
 (h:Executes mode cl bank (fun i=>2^K i) head (fun i=>Bare.T (C i).M (C i).b) U V):
 Executes mode cl bank (fun i=>2^K i) head (fun i=>(C i).rack.base) (fun i=>U i+2*2^K i) V:=by
 obtain ⟨E,ix⟩:=q.kit.walk
 have a (i:ι):(C i).rack.n+(C i).rack.block≤K i:=by
   have u:=(q.shape i).home;unfold Rack.cap Rack.span at u;omega
 have n:=q.kit.tools.power q.rig.block (fun i=>le_of_add_left_le (a i))
 let P i (_:Nat):=(C i).rack.n
 obtain ⟨p,u⟩:=puncture (p:=fun t=>P t.i) (x:=During.j) (N:=fun t=>(C t.i).rack.block) (q.kit.link E).tools (n.transfer E) (q.rig.n.transfer (f:=During.i) E)
    (fun t=>le_of_add_right_le (a t.i)) ix
 have b i t:=Choice.ports (p:=P i) (t:=t) (Slab.dyadic (a i))
 have L:=Turn.toE (mode:=mode) (head:=head) (cl:=cl) (A:=fun i=>Bare.pull (Bare.pack (C i).rack.block (P i)))
   q.kit.hw (Turn.pull (pos:=fun i=>Bare.pack (C i).rack.block (P i)) p (fun i t x=>(b i t x).1))
 have R:=Turn.toE (mode:=mode) (head:=head) (cl:=cl) (A:=fun i=>Bare.pull (Bare.unpack (C i).rack.block (P i)))
   q.kit.hw (Turn.pull (pos:=fun i=>Bare.unpack (C i).rack.block (P i)) u (fun i t x=>(b i t x).2))
 simp only [Rack.carryK]
 exact (Bare.chain (Bare.chain L h) R).mono
   (fun _=>by dsimp;omega) (fun _=>by dsimp;omega)
end Stock

end Label.Panel
end Pro8
end
end
end
