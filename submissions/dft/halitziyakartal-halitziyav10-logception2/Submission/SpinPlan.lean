prelude
import Submission.Hinge
open Nat (add_mul_div_left add_mul_mod_self_left add_sub_of_le div_eq_of_lt div_one le_add_left
  le_add_right le_mul_of_pos_left le_of_eq le_of_lt le_refl le_trans lt_of_lt_of_le lt_succ_of_lt
  lt_trans lt_two_pow_self min_comm mod_add_div mod_eq_of_lt mod_lt mul_le_mul_left mul_pos
  mul_succ pow_le_pow_right sub_le succ_mul succ_pos two_mul two_pow_pos xor_assoc xor_comm
  xor_self xor_zero)
open OAI.PowerSaving.RAM.SumRing
section
open Nat (mod_lt two_pow_pos xor_assoc xor_comm xor_self zero_xor xor_zero le_refl testBit_xor)
open OAI.PowerSaving.RAM
open OAI.PowerSaving.RAM.SumRing Venue
noncomputable section
namespace Pro8.Halo
open Shear Bare JointSelector Slab
open Match (countBits)
open Pro9.B10.Sparse (chi_common common bitBound)
variable [F:Venue] {m d h i j u x y:Nat}
abbrev wt (m x:Nat):=countBits x m
def axis (m w:Nat):F.K:=Nat.cast m-2*Nat.cast w
def tx (m:Nat)(f:Line):Line:=fun x=>S (fun y=>chi m x y*f y) (2^m)
def pick (d p j:Nat):=d+1+(d+1+p)%2+2*j
def dye (m d h p w:Nat):F.K:=P (fun j=>axis m w-axis m (pick d p j)) h
def col (m d h p u:Nat):Line:=fun y=>dye m d h p (wt m y)*chi m u y
def mirror (m u:Nat):=u ^^^ (2^m-1)
omit F in
theorem box (m x:Nat):wt m x≤m:=bitBound (x.testBit ·) m
omit F in
theorem mate (m u:Nat):wt m (mirror m u)+wt m u=m:=by
 have e:=Bill.add_total (fun j=>if (mirror m u).testBit j then 1 else 0) (fun j=>if u.testBit j then 1 else 0) m
 unfold wt countBits
 rw [←e,Bill.congr_total (b:=fun _=>1) (fun i hi=>by
  simp only [mirror,testBit_xor,Nat.testBit_two_pow_sub_one,hi]
  cases u.testBit i <;>rfl),Bill.constant];simp
omit F in
theorem budge (x:Nat)(hi:i<m):wt m x≤wt m (x ^^^ 2^i)+1:=by
 rw [←ite_eq_left (t:=1) (e:=0) hi,←Bill.delta,wt,wt,countBits,countBits,←Bill.add_total]
 refine Bill.total_le fun j _=>?_
 by_cases e:j=i
 · rw [ite_eq_left e];split <;>omega
 simp [e,Ne.symm e]
theorem toggle (hi:i<m) (x:Nat):chi m x (2^i)=if x.testBit i then -1 else 1:=by
 refine Eq.trans ?_ ((P_delta (fun j=>if x.testBit j then -1 else 1) i m).trans (ite_eq_left hi))
 exact P_congr fun j _=>by by_cases e:j=i <;>simp [e,Ne.symm]
theorem sumAxis (m x:Nat): S (fun i=>chi m x (2^i)) m=axis m (wt m x):=by
 rw [S_congr (fun i hi=>toggle hi x)]
 unfold axis wt countBits
 induction m with
 |zero=>rw [start,Bill.Prefix.start,natCast_zero,mul_zero,diagonal]
 |succ m ih=>
   rw [next,Bill.Prefix.step,ih,natCast_succ]
   cases x.testBit m <;>simp [natCast_succ]
   · simp only [sub_eq_add_neg];ac_rfl
   rw [left_distrib,mul_one,sub_eq_add_neg,sub_eq_add_neg,neg_plus,two_add,neg_plus]
   rw [←add_zero (_+ -1),←neg_add_cancel (1:F.K)];ac_rfl
variable [Char0]
theorem quiet (d h p:Nat)(hu:u<2^m)(hx:x<2^m)(a:wt m u+h<wt m x ∨ wt m x+h<wt m u):
  tx m (col m d h p u) x=0:=by
 induction h generalizing x with
 |zero=>
   have e:x≠u:=by intro r;subst x;omega
   simp only [tx,col,dye,unit,one_mul,orthogonal hx hu,ite_eq_right e]
 |succ h ih=>
  let c:=axis m (pick d p h)
  let f:=col m d h p u
  have e:col m d (h+1) p u=fun y=>axis m (wt m y)*f y-c*f y:=by
   funext y;unfold f col dye c;rw [times,mul_comm (P ..),mul_assoc,mul_comm (_-_),mminus];ac_rfl
  rw [e,tx]
  simp only [mminus,mul_left_comm (chi _ _ _) c,←sumAxis,S_mul,S_lmul,S_sub]
  rw [←S_lmul,show S (fun y=>chi m x y*f y) (2^m)=0 from ih hx (by omega),mul_zero,S_comm]
  have u0:=S_null (n:=m) (f:=fun i=>S (fun y=>chi m x y*(chi m y (2^i)*f y)) (2^m)) (by
   intro i hi
   have b:=budge x hi
   have t:=budge (x ^^^ 2^i) hi
   rw [xor_assoc,xor_self,xor_zero] at t
   refine Eq.trans ?_ (ih (Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by decide:1<2) hi)) (by omega))
   exact S_congr fun y _=>by rw [chi_swap _ (_ ^^^ _),chi_xor,chi_swap _ y x,mul_assoc])
  rw [u0,diagonal]
omit [Char0] in
theorem hit {f:Nat→F.K} (x:P f m≠0) (h:j<m):f j≠0:=by
 induction m with
 |zero=>omega
 |succ m ih=>
  rw [times] at x
  by_cases e:j=m
  · subst j; exact fun w=>x (by rw [w,mul_zero])
  exact ih (fun w=>x (by rw [w,zero_mul])) (by omega)
def edge (m x:Nat):F.K:=if 2*wt m x<m then 1 else -1
def red (m d h:Nat):Line:=fun y=>dye m d h (wt m y%2) (wt m y)
def blue (m d h:Nat):Line:=fun y=>dye m d h (1-wt m y%2) (wt m y)
def tail (m d x:Nat):Prop:=wt m x≤d ∨ m≤d+wt m x
omit [Char0] in
theorem other (m u y:Nat):chi m (mirror m u) y=(-1:F.K)^(wt m y%2)*chi m u y:=by
 rw [mirror,chi_swap,chi_xor,chi_swap _ y u,mul_comm,Match.parity,chi_common m y]
 congr 2
 refine Bill.congr_total fun i hi=>?_
 simp [Nat.testBit_two_pow_sub_one,hi]
omit [Char0] in
theorem together (m d h u y:Nat):
  let a p:=col m d h p u y
  let b p:=col m d h p (mirror m u) y
  (2:F.K)*(red m d h y*chi m u y)=(a 0+a 1)+(b 0-b 1) ∧
  (2:F.K)*(blue m d h y*chi m u y)=(a 0+a 1)-(b 0-b 1):=by
 have e (a b:F.K):2*a=a+b+(a-b) ∧ 2*b=a+b-(a-b):=by
    constructor
    · rw [twomul,sub_eq_add_neg];rw [←add_zero (a+a),←neg_add_cancel b];ac_rfl
    rw [twomul,sub_eq_add_neg,oppminus,sub_eq_add_neg,←add_zero (b+b),←neg_add_cancel a];ac_rfl
 simp only [col,red,blue,other]
 rcases (show wt m y%2=0 ∨ wt m y%2=1 by omega) with h|h <;>
  rw [h] <;>simp only [pow_zero,pow_one,Nat.sub_zero,Nat.sub_self,mul_neg,one_mul,neg_mul]
 · exact e .. 
 rw [show ∀a b:F.K,-a- -b=b-a by intros;rw [sub_eq_add_neg,opp,add_comm,sub_eq_add_neg],add_comm (_*chi m u y) (_*chi m u y)]
 exact e ..
theorem half (p:Nat)(eq:m=2*(d+h)+1)(hu:u<2^m)(hz:tail m d u)(hx:x<2^m):
 edge m x*tx m (col m d h p u) x=edge m u*tx m (col m d h p u) x:=by
 unfold edge;unfold tail at hz
 split <;>split <;>first |rfl |rw [quiet d h p hu hx (by omega),mul_zero,mul_zero]
theorem reflected (eq:m=2*(d+h)+1)(hu:u<2^m)(hz:tail m d u)(hx:x<2^m):
 edge m x*tx m (red m d h * chi m u) x=edge m u*tx m (blue m d h * chi m u) x:=by
 have e:=mate m u
 have b:=Nat.xor_lt_two_pow hu (show 2^m-1<2^m by have:=two_pow_pos m;omega)
 have g:edge m (mirror m u)= -edge m u:=by unfold edge;split <;>split <;>first|omega|rfl|exact (opp _).symm
 have c p:=half p eq hu hz hx
 have v p:=half p eq (u:=mirror m u) b (by unfold tail at hz ⊢;omega) hx
 simp only [g] at v
 have l:=together m d h u
 simp only [tx] at c v ⊢
 apply cancel two_ne_zero
 rw [mul_left_comm,mul_left_comm (2:F.K) (edge _ u),S_lmul (2:F.K),S_lmul (2:F.K)]
 simp only [Pi.mul_apply,mul_left_comm (2:F.K) (chi m x _),(fun y=>(l y).1),(fun y=>(l y).2),
   left_distrib,mminus,S_add,S_sub,c,v]
 simp only [neg_mul,sub_eq_add_neg,neg_plus,opp]
theorem apartAxis (m i j:Nat)(h:i≠j):axis m i-axis m j≠(0:F.K):=by
 intro t
 have e:=congrArg (·+axis m j) t
 rw [minus_plus,plus_zero] at e
 apply h;apply cast_inj.mp;apply cancel two_ne_zero
 unfold axis at e
 rw [←minusminus (Nat.cast m) (2*Nat.cast i),e,minusminus]
theorem blueNZ (m d h x:Nat):blue m d h x≠(0:F.K):=by
 apply P_nz
 exact fun i _=>apartAxis _ _ _ (by unfold pick;omega)
omit [Char0] in
theorem redZ (eq:m=2*(d+h)+1)(b:¬tail m d x):red m d h x=(0:F.K):=by
 let i:=(wt m x-(d+1))/2
 unfold tail at b
 let w:=wt m x
 have e:pick d (w%2) i=w:=by unfold w pick i;omega
 unfold red dye
 apply Classical.byContradiction;intro t
 have n:=hit t (show i<h by unfold i;omega)
 apply n
 change axis m w-axis m (pick d (w%2) i)=0
 rw [e,diagonal]
def dot (m:Nat)(f g:Line):F.K:=S (fun y=>f y*g y) (2^m)
omit [Char0] in
theorem cross (m:Nat)(f g:Line):dot m f (tx m g)=dot m (tx m f) g:=by
 simp only [tx,dot,S_lmul,S_mul];rw [S_comm]
 exact S_congr fun y _=>S_congr fun x _=>by rw [chi_swap];ac_rfl
omit [Char0] in
theorem dock (m:Nat)(f g w:Line):dot m f (w*g)=dot m (w*f) g:=
 S_congr fun _ _=>by simp only [Pi.mul_apply];ac_rfl
theorem sq (f:Line)(hx:x<2^m):tx m (tx m f) x=(2:F.K)^m*f x:=by
 change dot m (chi m x) (tx m f)=_
 rw [cross,dot]
 simp only [tx]
 rw [S_congr (fun j hj=>congrArg (·*f j) (orthogonal hj hx)),S_pick hx]
 · rw [ite_eq_left rfl]
 exact fun j _ h=>by rw [ite_eq_right h,zero_mul]
def inv (m d h:Nat):Line:=fun y=>(blue m d h y)⁻¹
def sweep (m d h:Nat)(f:Line):Line:=tx m (inv m d h * tx m (edge m * tx m (red m d h * f)))
def back (m d h:Nat)(f:Line):Line:=red m d h * tx m (edge m * tx m (inv m d h * tx m f))
omit [Char0] in
theorem rotate (m d h:Nat)(f g:Line):dot m f (back m d h g)=dot m (sweep m d h f) g:=by
 rw [back,dock,cross,dock,cross,dock,cross];rfl
theorem flash (eq:m=2*(d+h)+1)(hu:u<2^m)(hz:tail m d u)(hx:x<2^m):
 sweep m d h (chi m u) x=((2:F.K)^m*2^m*edge m u)*(if x=u then 1 else 0):=by
 let A:=red m d h*chi m u
 let B:=blue m d h*chi m u
 have e y (hy:y<2^m):inv m d h y*tx m (edge m*tx m A) y=(2:F.K)^m*edge m u*chi m u y:=by
    change inv m d h y*dot m (chi m y) (edge m*tx m A)=_
    have v:dot m (chi m y) (edge m*tx m A)=edge m u*tx m (tx m B) y:=by
      unfold dot
      change _=edge m u*S (fun j=>chi m y j*tx m B j) (2^m)
      rw [S_lmul];exact S_congr fun j hj=>by rw [Pi.mul_apply,show edge m j * tx m A j=edge m u * tx m B j from reflected eq hu hz hj,mul_left_comm]
    rw [v,sq _ hy]
    dsimp only [inv,B,Pi.mul_apply]
    rw [←one_mul ((2:F.K)^m*edge m u*chi m u y),←inv_mul_cancel (blueNZ m d h y)];ac_rfl
 change S (fun y=>chi m x y*(inv m d h y*tx m (edge m*tx m A) y)) (2^m)=_
 rw [S_congr (fun y hy=>congrArg (chi m x y*·) (e y hy))]
 simp only [mul_left_comm (chi m x _) ((2:F.K)^m*edge m u),←S_lmul,orthogonal hx hu]
 split <;> simp only [mul_one,mul_zero] <;>ac_rfl
def curb (m u:Nat):F.K:=(2:F.K)^m*2^m*edge m u
variable {r:Nat}
theorem outer (eq:m=2*(d+h)+1)(hr:r<2^m)(hu:u<2^m)(hz:tail m d (u ^^^ r))(f:Line):
 tx m (chi m r*back m d h f) u=curb m (u ^^^ r)*f (u ^^^ r):=by
 have v:=Nat.xor_lt_two_pow hu hr
 have a:chi m r*chi m u=chi m (u ^^^ r):=by
  funext i;rw [Pi.mul_apply,chi_swap _ (_ ^^^ _),chi_xor,chi_swap _ i u,chi_swap _ i r,mul_comm]
 change dot m (chi m u) _=_
 rw [dock,a,rotate,dot,S_congr (fun j hj=>congrArg (·*f j) (flash eq v hz hj)),S_pick v]
 · rw [ite_eq_left rfl,mul_one];rfl
 exact fun j _ t=>by rw [ite_eq_right t,mul_zero,zero_mul]
theorem inner (eq:m=2*(d+h)+1)(hr:r<2^m)(hu:u<2^m)(f:Line)
 (h0:∀i<2^m,¬tail m d (i ^^^ r)→f i=0):
 sweep m d h (chi m r*tx m f) (u ^^^ r)=curb m (u ^^^ r)*f u:=by
 let δ:Line:=fun j=>if j=u ^^^ r then 1 else 0
 have v:=Nat.xor_lt_two_pow hu hr
 let g:=chi m r*tx m f
 have t:dot m (sweep m d h g) δ=sweep m d h g (u ^^^ r):=by
  rw [dot,S_pick v]
  · simp [δ,mul_one]
  exact fun i _ z=>by rw [show δ i=0 from ite_eq_right z,mul_zero]
 rw [←t,←rotate,show g=chi m r*tx m f from rfl,
   show dot m (chi m r*tx m f) (back m d h δ)=dot m (tx m f) (chi m r*back m d h δ) from (dock ..).symm,
   ←cross,dot,S_pick hu]
 · by_cases a:tail m d (u ^^^ r)
   · rw [outer eq hr hu a,show δ (u ^^^ r)=1 from ite_eq_left rfl,mul_one,mul_comm]
   rw [h0 u hu a,mul_zero,zero_mul]
 intro i hi e
 by_cases a:tail m d (i ^^^ r)
 · rw [outer eq hr hi a,show δ (i ^^^ r)=0 from ite_eq_right (by exact fun t=>e (by have :=congrArg (· ^^^ r) t;simpa [xor_assoc] using this)),mul_zero,mul_zero]
 rw [h0 i hi a,zero_mul]
open Pro9.B10.Sparse (root residue predict clean residue_at predict_at)
def sig (m i:Nat):F.K:=(-1)^wt m i
def pv (m h i:Nat):F.K:=predict (2*h) (axis m (wt m i))
def qv (m h i:Nat):F.K:=residue (2*h) (axis m (wt m i))
instance (m d i:Nat):Decidable (tail m d i):=by unfold tail;infer_instance
def lag (m d h i:Nat):F.K:=if tail m d i then
 (sig m i-(pv m h i+qv m h i))*((qv m h i*qv m h i)*((2:F.K)^m*2^m)*((2:F.K)^m*2^m))⁻¹ else 0
structure Law (m d h:Nat):Prop where
 eq:m=2*(d+h)+1
 even:(d+1)%2=0
omit [Char0] in
theorem rootAt (p:Law m d h)(j:Nat):
 axis m (d+1+j)=(root (2*h) j:F.K):=by
 rw [axis,root,p.eq]
 simp only [natCast_add,natCast_one,natCast_mul,←ofNat_eq_natCast 2]
 rw [show ∀a b c:F.K,(2*(a+b)+1)-2*(a+1+c)=2*b-1-2*c by
     intro a b c
     rw [show 2*(a+b)+1=2*b+(2*a+1) by rw [left_distrib];ac_rfl,
      show 2*(a+1+c)=1+2*c+(2*a+1) by rw [left_distrib,left_distrib,mul_one,two_add];ac_rfl,add_cut]
     simp only [sub_eq_add_neg,neg_plus,add_assoc]]
theorem free (p:Law m d h)(z:tail m d i):qv m h i≠(0:F.K):=by
 refine clean den (fun j hj=>?_)
 rw [←rootAt p]
 exact fun e=>apartAxis m (wt m i) (d+1+j) (by have:=p.eq;unfold tail at z;omega) (by rw [e,diagonal])
theorem gone (p:Law m d h)(z:¬tail m d i):pv m h i=sig m i ∧ qv m h i=(0:F.K):=by
 have:=p.eq
 unfold tail at z
 obtain ⟨j,a,b⟩:∃j,j<2*h ∧ wt m i=d+1+j:=⟨wt m i-(d+1),by omega,by omega⟩
 rw [pv,sig,qv,b,rootAt p,predict_at a,residue_at a,pow_add,←Match.parity (d+1),p.even,pow_zero,one_mul]
 exact ⟨rfl,rfl⟩
def scar (m d h r:Nat)(f:Line):Line:=tx m (chi m r*back m d h (lag m d h*sweep m d h (chi m r*tx m f)))
theorem finish (w:Law m d h)(hr:r<2^m)(hu:u<2^m)(f:Line):
 let i:=u ^^^ r
 pv m h i*f u+qv m h i*(f u+scar m d h r (fun j=>qv m h (j ^^^ r)*f j) u)=sig m i*f u:=by
 dsimp only
 by_cases a:tail m d (u ^^^ r)
 · rw [scar,outer w.eq hr hu a,Pi.mul_apply,inner w.eq hr hu _ ?_]
   · let i:=u ^^^ r
     have g:(qv m h i*qv m h i)*((2:F.K)^m*2^m)*((2:F.K)^m*2^m)≠0:=by
       have n:=(cast_nz (F:=F)).mpr (Nat.ne_of_gt (two_pow_pos m))
       rw [natCast_pow,←ofNat_eq_natCast 2] at n
       have t:=free w a
       exact nonz (nonz (nonz t t) (nonz n n)) (nonz n n)
     rw [lag,ite_eq_left a,curb]
     have e:edge m i*edge m i=(1:F.K):=by unfold edge;split <;>simp only [neg_mul,mul_neg,one_mul,opp]
     let p:=pv m h i
     let q:=qv m h i
     let s:=sig m i
     rw [left_distrib,←add_assoc,←right_distrib]
     refine Eq.trans ?_ (show (p+q)*f u+(s-(p+q))*f u=s*f u by rw [←right_distrib,add_comm,minus_plus])
     congr 1
     rw [←mul_one ((s-(p+q))*f u),←inv_mul_cancel g]
     conv=>rhs;rw [←mul_one ((_ * _) * _),←e]
     dsimp only [p,q,s,i]
     ac_rfl
   exact fun j _ e=>by rw [(gone w e).2,zero_mul]
 rw [(gone w a).1,(gone w a).2,zero_mul,add_zero]
def gap (m c:Nat):=(m-2*c)+(2*c-m)
def err (m x:Nat):=(gap m (countBits x m))^2
def missed (m d x:Nat):Nat:=if tail m d x then 1 else 0
omit F [Venue.Char0] in
private theorem castGapSquare (m x:Nat) :
    ((↑(gap m x) : Int))^2=((m:Int)-2*(x:Int))^2 := by
  have ij : ((m:Int)-2*(x:Int)).natAbs=gap m x := by
    rw [Int.natAbs_eq_iff]
    unfold gap
    omega
  rw [←ij,Int.natAbs_pow_two]

omit F [Venue.Char0] in
private theorem gapMomentStep (m x:Nat) :
    gap (m+1) x^2+gap (m+1) (x+1)^2=(gap m x)^2*2+2 := by
  have h (y:Int) : (y+1)^2+(y-1)^2=y^2*2+2 := by
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.add_mul,Int.mul_add,Int.sub_mul,
      Int.mul_sub,Int.mul_one,Int.mul_comm _ 2]
    omega
  apply Int.natCast_inj.mp
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,castGapSquare]
  have a : (↑(m+1):Int)-2*x=((m:Int)-2*x)+1 := by simp; omega
  have b : (↑(m+1):Int)-2*(↑(x+1):Int)=((m:Int)-2*x)-1 := by simp; omega
  simp only [Int.natCast_add, Int.natCast_one] at a b
  simp only [Int.natCast_one] 
  rw [a,b]
  exact h _

omit F [Venue.Char0] in
theorem moment (m:Nat):Bill.total (err m) (2^m)=m*2^m:=by
 induction m with
 |zero=>rfl
 |succ m h=>
   have e:Bill.total (err (m+1)) (2^m+2^m)=Bill.total (err (m+1)) (2^m)+
      Bill.total (fun t=>err (m+1) (2^m+t)) (2^m):=Ranges.cat _ _ _
   have a:∀t<2^m,err (m+1) t +err (m+1) (2^m+t)=err m t*2+2:=by
    intro t l
    have v:countBits t m=countBits (2^m+t) m:=by
      have z:=Tree.count_mod (2^m+t) m m
      rw [Nat.add_mod_left,Nat.mod_eq_of_lt l,Nat.min_self] at z;exact z
    have c x:countBits x (m+1)=countBits x m+(if x.testBit m then 1 else 0):=rfl
    simp only [err,c,←v,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow l,Bool.not_false,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
    exact gapMomentStep m (countBits t m)
   rw [Nat.pow_succ,Nat.mul_two,e,←Bill.add_total,Bill.congr_total a,Bill.add_total,Bill.total_mul,h,Bill.constant,Nat.succ_mul,Nat.mul_add];omega
omit F [Venue.Char0] in
theorem countRare {h l:Nat}(p:m=2*d+l+1)(w:m≤h*h)(z:l=3*h):
 Bill.total (missed m d) (2^m) *9≤2^m:=by
 have g:Bill.total (fun i=>missed m d i*(9*m)) (2^m)≤Bill.total (err m) (2^m):=by
  refine Bill.total_le fun i _=>?_
  unfold missed;split
  case isFalse=>rw [Nat.zero_mul];omega
  next j=>
   unfold tail wt at j
   unfold err gap
   rw [Nat.one_mul,Nat.pow_two]
   have e:9*m≤(3*h)*(3*h):=by rw [Nat.mul_mul_mul_comm];exact Nat.mul_le_mul_left _ w
   exact Nat.le_trans e (Nat.mul_le_mul (by omega) (by omega))
 rw [Bill.total_mul,moment,Nat.mul_comm m,←Nat.mul_assoc] at g
 exact Nat.le_of_mul_le_mul_right g (by omega)
open Pro9.B10.Sparse
def mark (m f t:Nat):=Hinge.pack 1 m (fun j=>common f (field f (2*f*j) t) (field f (2*f*j+f) t)%2)
omit F [Char0] in
theorem markL (m f t:Nat):mark m f t<2^m:=by
 simpa only [Nat.one_mul,mark] using Hinge.bound (X:=fun j=>common f (field f (2*f*j) t) (field f (2*f*j+f) t)%2)
   (h:=1) (fun _=>Nat.mod_lt _ (by decide)) m
omit [Char0] in
theorem unitMark (f t:Nat)(hj:j<m): chi m (mark m f t) (2^j)=frequency f (2*f*j) t:=by
 let g l:= common f (field f (2*f*l) t) (field f (2*f*l+f) t)%2
 have a:=Hinge.take (h:=1) (X:=g) (fun _=>Nat.mod_lt _ (by decide)) hj
 simp only [Hinge.chunk,field,Nat.one_mul,Nat.pow_one] at a
 rw [toggle hj, Nat.testBit_eq_decide_div_mod_eq,mark,a,frequency,chi_common,←Match.parity]
 change (if decide (g j=1) then (-1:F.K) else 1)=(-1:F.K)^g j
 rcases (show g j=1 ∨ g j=0 by unfold g;omega) with e|e <;>simp [e,pow_one,pow_zero]
omit [Char0] in
theorem flipSig (m f t y:Nat):sig m (y ^^^ mark m f t)=sig m y*Rails.wave f m t:=by
 have e (z:Nat):sig m z=P (fun j=>chi m z (2^j)) m:=by
   rw [P_congr fun j hj=>toggle hj z]
   generalize m=n
   induction n with
   |zero=>rw [sig,wt,countBits,Bill.Prefix.start,unit,pow_zero]
   |succ n ih=>rw [times,←ih,sig,sig,wt,wt,countBits,countBits,Bill.Prefix.step,pow_add];split <;>simp [pow_zero,pow_one]
 rw [e,e,Rails.wave,←P_mul]
 exact P_congr fun i hi=>by rw [chi_swap _ (_ ^^^ _),chi_xor,chi_swap _ _ y,chi_swap _ _ (mark ..),unitMark _ _ hi]
variable {b f:Nat}
theorem listen (v:2*f*m≤b)(x:Line)(t:Nat):
 H (2*f*m) 0 (weighted m f (tune m b) x) t=
 axis m (wt m (t/2^b ^^^ mark m f (t%2^(2*f*m)))) * H (2*f*m) 0 x t:=by
 rw [weighted_read (le_refl _) _ (fun j _ t u hv=>by rw [tune,tune,change_other hv (Or.inl (by omega))]),←sumAxis]
 congr 1
 refine S_congr fun j hj=>?_
 have l:2*f*j+2*f≤2*f*m:=by rw [←Nat.mul_succ];exact Nat.mul_le_mul_left _ hj
 rw [chi_swap _ (_ ^^^ _),chi_xor,chi_swap _ _ (t/2^b),chi_swap _ _ (mark ..),unitMark _ _ hj,frequency_low l,tune,field,chi_trunc]
open Nat (add_mul_div_left add_mul_mod_self_left)
omit [Char0] in
theorem H_at (R n p i:Nat) (x:Line) :
    column (R*2^n) (H n 0 x) p i =
      S (fun v=>chi n p v * column (R*2^n) x (v+2^n*(p/2^n)) i) (2^n):=by
  unfold column
  rw [H_floor,Nat.mul_assoc R,Nat.mul_left_comm R,add_mul_div_left _ _ (two_pow_pos _)]
  refine S_congr fun v _=>?_
  rw [←chi_trunc n (_+_),add_mul_mod_self_left,chi_trunc,Nat.mul_add,Nat.add_assoc]
variable {R p:Nat}
def sky (m V:Nat):=weave V (fun _=>tx m)
omit [Char0] in
theorem rises (m n:Nat)(o:0<R)(x:Line):
 H n 0 (sky m (R*2^n) x)=sky m (R*2^n) (H n 0 x):=by
 funext t
 obtain ⟨p,i,k,rfl⟩:∃p i,p<R*2^n ∧ t=p+R*2^n*i:=⟨_,_,mod_lt _ (Nat.mul_pos o (two_pow_pos _)),(Nat.mod_add_div ..).symm⟩
 unfold sky
 change column _ (H n 0 _) p i=column _ (weave _ _ _) p i
 rw [H_at,unweave k]
 simp only [tx,H_at,S_lmul]
 rw [S_comm (n:=2^m)]
 refine S_congr fun v hv=>?_
 have e:v+2^n*(p/2^n)<R*2^n:=by
   rw [Nat.add_comm,Nat.mul_comm (2^n)]
   exact OAI.PowerSaving.DigitArith.lt_join ((Nat.div_lt_iff_lt_mul (two_pow_pos _)).2 k) hv
 rw [unweave e,tx,S_lmul]
 exact S_congr fun _ _=>mul_left_comm ..
def middle (m d h r:Nat)(x:Line):Line:=chi m r*back m d h (lag m d h*sweep m d h (chi m r*x))
def portal (m d h f R n:Nat) (x:Line):Line:=
 let V:=R*2^n
 sky m V (H n 0 (weave V (fun p=>middle m d h (mark m f (p%2^n))) (H n 0 (sky m V x))))
theorem risePortal (o:0<R)(n m d h f:Nat)(k:p<R*2^n)(x:Line):
 column (R*2^n) (H n 0 (portal m d h f R n x)) p=
 ((2:F.K)^n) • scar m d h (mark m f (p%2^n)) (column (R*2^n) (H n 0 x) p):=by
 rw [portal,rises m n o,←Op.mul_apply,H_square,Op.smul_apply,Op.one_apply,rises m n o]
 unfold sky
 rw [unweave k]
 have a (V:Nat)(f:Line)(p:Nat):column V (((2:F.K)^n) • f) p=((2:F.K)^n) • column V f p:=rfl
 rw [a,unweave k,unweave k]
 funext i
 rw [scar,Pi.smul_apply,tx,tx,S_lmul]
 exact S_congr fun _ _=>mul_left_comm ..
def joint (m d h f b R:Nat) :=correctedOp (2*h) (weighted m f (tune m b)) (portal m d h f R (2*f*m)) (((2:F.K)^(2*f*m))⁻¹)
theorem jointRead (law:Law m d h)(v:2*f*m≤b)(len:R*2^(2*f*m)=2^b)(o:0<R)(hp:p<R*2^(2*f*m))
 (x:Line)(hi:i<2^m):
 column (R*2^(2*f*m)) (H (2*f*m) 0 (joint m d h f b R x)) p i=
 sig m i*Rails.wave f m (p%2^(2*f*m))*column (R*2^(2*f*m)) (H (2*f*m) 0 x) p i:=by
 let n:=2*f*m
 let l:=mark m f (p%2^n)
 let T:=weighted m f (tune m b)
 let Q:=residueOp (2*h) T
 let C:=portal m d h f R n
 let V y:=column (R*2^n) (H n 0 y) p
 let P i:=pv m h (i ^^^ l)
 let q i:=qv m h (i ^^^ l)
 have fold (y z):V (foldRow (2*h) T y z (2*h))=P*V y+q*V z:=by
  funext j
  refine fold_read _ T (H n 0) (axis m (wt m (j ^^^ l))) (p+R*2^n*j) ?_ y z
  intro t
  have g:(p+R*2^n*j)%2^n=p%2^n:=by rw [Nat.mul_assoc,Nat.mul_left_comm,add_mul_mod_self_left]
  rw [show T=weighted m f (tune m b) from rfl,show n=2*f*m from rfl,listen v,g,len,add_mul_div_left _ _ (two_pow_pos _),Nat.div_eq_of_lt (len ▸ hp),Nat.zero_add]
 have res:V (Q x)=q*V x:=by
  unfold Q residueOp
  rw [fold]
  funext j;simp [V,column,mul_zero,plus_zero]
 have lift:V (C (Q x))=((2:F.K)^n) • scar m d h l (V (Q x)):=risePortal o _ _ _ _ _ hp _
 have a:V (x + ((2:F.K)^n)⁻¹ • C (Q x))=V x+((2:F.K)^n)⁻¹ • V (C (Q x)):=by
  funext j;simp only [V,column,Op.map_add,Op.map_smul,Pi.add_apply,Pi.smul_apply]
 change V (foldRow (2*h) T x (x+((2:F.K)^n)⁻¹ • C (Q x)) (2*h)) i=_
 rw [fold,a,lift,res]
 simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply]
 rw [←mul_assoc _ ((2:F.K)^n),inv_mul_cancel (square_nz n),one_mul,←flipSig]
 exact finish law (markL ..) hi (V x)
def bright (m b:Nat)(x:Line):Line:=fun t=>sig m (field m b t)*x t
theorem sun (law:Law m d h)(v:2*f*m≤b)(len:R*2^(2*f*m)=2^b)(o:0<R)(x:Line){t:Nat}(ht:t<2^m*2^b):
 H (2*f*m) 0 (bright m b (joint m d h f b R x)) t=
   Rails.wave f m (t%2^(2*f*m))*H (2*f*m) 0 x t:=by
 have a(y:Line):H (2*f*m) 0 (bright m b y) t=sig m (field m b t)*H (2*f*m) 0 y t:=by
   rw [H_delta,H_delta,S_lmul]
   exact S_congr fun _ u=>by rw [bright,change_other u (Or.inl (by omega)),mul_left_comm]
 have l:=(Nat.div_lt_iff_lt_mul (two_pow_pos _)).2 ht
 have e:=jointRead law v len o (p:=t%2^b) (by rw [len];exact mod_lt _ (two_pow_pos _)) x l
 simp only [column,len,Nat.mod_add_div,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 v)] at e
 rw [a,e,field,Nat.mod_eq_of_lt l,←mul_assoc,←mul_assoc]
 have u (j:Nat):sig m j*sig m j=(1:F.K):=by
   rw [sig,←Match.parity]
   rcases (show wt m j%2=0 ∨ wt m j%2=1 by omega) with r|r <;>rw [r] <;> simp [pow_zero,pow_one,neg_mul,one_mul,opp]
 rw [u,one_mul]
end Pro8.Halo
end
open Nat (add_mul_div_left add_mul_mod_self_left add_sub_of_le div_eq_of_lt div_one le_add_left
  le_add_right le_mul_of_pos_left le_of_eq le_of_lt le_refl le_trans lt_of_lt_of_le lt_succ_of_lt
  lt_trans lt_two_pow_self min_comm mod_add_div mod_eq_of_lt mod_lt mul_le_mul_left mul_pos
  mul_succ pow_le_pow_right sub_le succ_mul succ_pos two_mul two_pow_pos xor_assoc xor_comm
  xor_self xor_zero)
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM
open OAI.PowerSaving.RAM.SumRing Venue
noncomputable section
namespace Pro8.Halo
open Shear Bare JointSelector Slab Pro9.B10.Sparse
variable {m d h j i t:Nat}
def total (m d:Nat):=Bill.total (missed m d)
def card (m d:Nat):=total m d (2^m)
def index (m d y:Nat):=total m d y%card m d
def lift (m d j:Nat):=lastIndex (fun u=>total m d u≤j) (2^m-1)
theorem live (hy:tail m d i)(l:i<t):total m d i<total m d t:=by
 induction t with
 |zero=>omega
 |succ t ih=>
  unfold total
  rw [Bill.Prefix.step]
  by_cases r:i=t
  · subst t;rw [missed,ite_eq_left hy];omega
  exact Nat.lt_of_lt_of_le (ih (by omega)) (Nat.le_add_right ..)
theorem positive (m d:Nat):0<card m d:=Nat.lt_of_le_of_lt (Nat.zero_le _) (live (i:=0) (by
 left;rw [wt,Match.countBits,Bill.congr_total (b:=fun _=>0) (fun _ _=>by simp),Bill.constant,Nat.mul_zero];omega) (two_pow_pos _))
theorem here (l:i<2^m)(hy:tail m d i):lift m d (index m d i)=i:=by
 rw [lift,index,Nat.mod_eq_of_lt (show total m d i<card m d from live hy l)]
 suffices ∀z,i≤z→lastIndex (fun u=>total m d u≤total m d i) z=i from this _ (by omega)
 intro z
 induction z with
 |zero=>intro e;rw [lastIndex];omega
 |succ z ih=>
  intro e
  rw [lastIndex];split
  next h=>exact Nat.le_antisymm (Nat.le_of_not_gt (fun w=>(Nat.not_le.mpr (live hy w)) h)) e
  next h=>exact ih (by have:i≠z+1:=fun r=>h (by rw [r];exact le_refl _);omega)
variable [F:Venue] {R V n b:Nat}
def move (V:Nat)(q:Nat→Nat)(t:Nat):=t%V+V*q (t/V)
def crop (m d V n:Nat)(x:Line):Line:=fun t=>if tail m d (t/V) then H n 0 x t else 0
theorem deliver (m d:Nat)(hp:0<R)(x:Line)(ht:t<2^m*(R*2^n)):
 let V:=R*2^n
 crop m d V n x t=if tail m d (t/V) then
   H n 0 (fun i=>x (move V (lift m d) i)) (move V (index m d) t) else 0:=by
 intro V
 unfold crop
 split
 next h=>
  let p:=t%V
  have k:p<V:=mod_lt _ (Nat.mul_pos hp (two_pow_pos _))
  conv=>lhs;arg 3;rw [←Nat.mod_add_div t V]
  change column _ (H n 0 x) p (t/V)=column _ (H n 0 _) p (index m d (t/V))
  rw [H_at,H_at]
  refine S_congr fun j hj=>?_
  have w:j+2^n*(p/2^n)<V:=by
   rw [Nat.add_comm,Nat.mul_comm (2^n)]
   exact DigitArith.lt_join ((Nat.div_lt_iff_lt_mul (two_pow_pos _)).2 k) hj
  rw [column,column,move,add_mul_mod_self_left,Nat.mod_eq_of_lt w,
    add_mul_div_left _ _ (Nat.mul_pos hp (two_pow_pos _)),Nat.div_eq_of_lt w,Nat.zero_add,
    here ((Nat.div_lt_iff_lt_mul (Nat.mul_pos hp (two_pow_pos _))).2 ht) h]
 rfl
theorem skyH (l:t<2^m*2^b)(x:Line):sky m (2^b) x t=H m b x t:=by
 have e:t/2^b<2^m:=(Nat.div_lt_iff_lt_mul (two_pow_pos _)).2 l
 have g:=Nat.div_eq_of_lt e
 rw [sky,weave,tx,←H_row,Slab.col,Nat.mod_eq_of_lt e]
 refine S_congr fun v _=>?_
 rw [column,Slab.slice,atCell,Slab.row,g,cat_div (mod_lt _ (two_pow_pos _)),cat_mod (mod_lt _ (two_pow_pos _))]
 simp only [chi,CliffordCNOT.cat,Nat.zero_mul,Nat.add_zero,Nat.add_comm,Nat.mul_comm]
theorem shuttle (o:0<R)(eq:m=2*(d+h)+1)(f:Nat)(x:Line):
 let V:=R*2^n
 portal m d h f R n x=sky m V (crop m d V n
   (weave V (fun p=>middle m d h (mark m f (p%2^n))) (crop m d V n (sky m V x)))):=by
 intro V
 let B:=weave V (fun p=>middle m d h (mark m f (p%2^n)))
 have e q (i:Nat):column V (crop m d V n q) (i%V)=
     fun j=>if tail m d j then column V (H n 0 q) (i%V) j else 0:=by
   funext j
   rw [column,crop,add_mul_div_left _ _ (Nat.mul_pos o (two_pow_pos _)),
     Nat.div_eq_of_lt (mod_lt _ (Nat.mul_pos o (two_pow_pos _))),Nat.zero_add,column]
 have g q:B (crop m d V n q)=B (H n 0 q):=by
   funext i;unfold B weave middle sweep
   rw [e]
   have a y:red m d h*(chi m y* (fun j=>if tail m d j then column V (H n 0 q) (i%V) j else 0))=
        red m d h*(chi m y*column V (H n 0 q) (i%V)):=by
     funext j;simp only [Pi.mul_apply];split
     · rfl
     next l=>rw [redZ eq l,zero_mul,zero_mul]
   dsimp only;rw [a]
 have w q:crop m d V n (B q)=H n 0 (B q):=by
   funext i
   have k:0<V:=Nat.mul_pos o (two_pow_pos _)
   unfold crop;split
   · rfl
   next l=>
    conv=>rhs;arg 3;rw [←Nat.mod_add_div i V]
    change 0=column V (H n 0 _) (i%V) (i/V)
    rw [H_at]
    symm
    refine S_null fun j hj=>?_
    have a:j+2^n*(i%V/2^n)<V:=by
     rw [Nat.add_comm,Nat.mul_comm (2^n)]
     exact DigitArith.lt_join ((Nat.div_lt_iff_lt_mul (two_pow_pos _)).2 (mod_lt i k)) hj
    unfold B
    rw [unweave a,middle,Pi.mul_apply,back,Pi.mul_apply,redZ eq l,zero_mul,mul_zero,mul_zero]
 rw [w,g];rfl
end Pro8.Halo
namespace Pro8.Halo
open Slab PathPaid JointSelector Pro9.B10.Sparse Bench Ty
universe u
variable [F:Venue] {mode:Bool} {ι:Type u} {cl:Paint} {r:Port} {bank:Bank r ι}
 {hdr:Ty} {head:ι→Cell hdr} {N K W Z:ι→Nat} {x y:ι→Line}
theorem ferry (src:Feed mode cl bank head N x W Z)
 (len:(antimix mode bank head).FreeWord K)
 (pos:ι→Nat→Nat)(addr:((antimix mode bank head).scan K).Now w (fun j=>pos j.i j.j))
 (ok:∀j:During K,pos j.i j.j<N j.i)
 (scalar:ι→Line)(val:((antimix mode bank head).scan K).Now sc (fun j=>scalar j.i j.j))
 (law:∀j:During K,scalar j.i j.j*x j.i (pos j.i j.j)=y j.i j.j):
 Feed mode cl bank head K y W Z:=by
 obtain ⟨_,s,v,pay,get⟩:=src
 let b:=antimix mode bank head
 let e:=(FreeReads.scan (b.extend s v) K)
 have a:=e.next (FreeReads.extend (t:=s) b v)
 have q:=a.select (f:=fun j:During K=>j) Can.second
 exact ⟨len,s,v,pay,((val.transfer q).mul (get.transfer
    (e.select (f:=fun j:During K=>⟨j.i,_,ok j⟩) (addr.transfer q)))).congr law⟩
variable {B T U:ι→Nat} {A:ι→Nat→Line→Line}
theorem continueOn {X Y:ι→Nat}
 (H:Stream mode cl bank head N (fun i=>sky (T i) (B i)) X Y)
 (a:Stream mode cl bank head N (fun i=>weave (B i) (A i)) W Z)
 (h:∀i,0<B i):
 Stream mode cl bank head N (fun i=>weave (B i) (fun j f=>tx (T i) (A i j f)))
    (fun i=>W i+X i) (fun i=>Z i+Y i):=by
 intro s v f q d e input
 obtain ⟨t,l,o,pay,get⟩:=H e (a e input)
 refine ⟨t,l,o,pay.mono (fun i=>Nat.le_of_eq (Nat.add_assoc ..)) (fun i=>Nat.le_of_eq (Nat.add_assoc ..)),get.congr ?_⟩
 intro j
 dsimp only [sky,weave]
 rw [unweave (mod_lt _ (h _))]
theorem paintOn
 (a:Stream mode cl bank head N (fun i=>weave (B i) (A i)) W Z)
 (g:ι→Nat→Line)
 (l:((antimix mode bank head).scan N).Now sc (fun t=>g t.i (t.j%B t.i) (t.j/B t.i))):
 Stream mode cl bank head N (fun i=>weave (B i) (fun j f=>g i j*A i j f)) W Z:=by
 intro s v x _ _ e input
 obtain ⟨t,k,o,pay,get⟩:=a e input
 let z:=antimix (s:=s) mode (bank.comap Prod.fst) v
 let q:=(FreeReads.scan (z.extend k o) (N ∘ Prod.fst)).next ((FreeReads.extend (t:=k) z o).next e)
 exact ⟨t,k,o,pay,(l.transfer (q.select (f:=fun j:During (N ∘ (Prod.fst:ι×Line→ι))=>⟨j.i.1,j.j,j.hj⟩) Can.second)).mul get⟩
variable {M D L G:ι→Nat}
theorem startOn :
 Stream mode cl bank head N (fun i=>weave (B i) (fun _ x=>x)) 0 0:=by
 apply Stream.wire
 intro κ a f x _ g
 exact g.congr fun j=>by simp only [weave,column,Nat.mod_add_div]
theorem moving (o:∀i,0<B i) (v:(antimix mode bank head).FreeWord B)
    (g:(antimix mode bank head).FreeWord M) (small:Small bank.B L)
    {u:ι→Nat→Nat} (z:(antimix mode bank head).Now (a w) (fun i=>Tape.tab (M i) (u i)))
    (b:∀i j,j<M i→u i j<L i) :
    let n i:=M i*B i
    ((antimix mode bank head).scan n).Now w (fun t=>move (B t.i) (u t.i) t.j) ∧
      ∀t:During n,move (B t.i) (u t.i) t.j<L t.i*B t.i:=by
 intro n
 let e:=FreeReads.scan (antimix mode bank head) n
 have j:=scanIndex (g.mul v)
 have r (t:During n):t.j/B t.i<M t.i:=(Nat.div_lt_iff_lt_mul (o _)).2 t.hj
 have p:=(Can.pick (t:=w) (n:=fun t:During n=>M t.i) (fun t=>u t.i) (z.transfer e) (j.div (v.transfer e)).toMoves r)
 have sm:Small ((antimix mode bank head).scan n).size (fun t=>u t.i (t.j/B t.i)):=(small.reindex During.i).mono fun t=>Nat.le_of_lt (b _ _ (r t))
 constructor
 · exact ((j.residue (v.transfer e)).add ((v.transfer e).mul ⟨p.toPoly _,sm⟩)).toMoves
 intro t
 rw [move,Nat.add_comm,Nat.mul_comm (B _)]
 exact DigitArith.lt_join (b _ _ (r _)) (mod_lt _ (o _))
abbrev warp (m d:Nat):Line:=fun i=>if tail m d i then 1 else 0
theorem spread (p:∀i,0<B i)(eq:∀i,B i=L i*2^T i)(l:∀i,0<L i)
  (hn:(antimix mode bank head).FreeWord T) (v:(antimix mode bank head).FreeWord B)
  (u:(antimix mode bank head).FreeWord fun i=>2^T i)
  (g:(antimix mode bank head).FreeWord fun i=>2^M i)
  (c:(antimix mode bank head).FreeWord fun i=>card (M i) (D i))
  (addr:(antimix mode bank head).Now (Ty.a w) (fun i=>Tape.tab (card (M i) (D i)) (lift (M i) (D i))))
  (ranks:(antimix mode bank head).Now (Ty.a w) (fun i=>Tape.tab (2^M i) (index (M i) (D i))))
  (live:((antimix mode bank head).scan (fun i=>2^M i*B i)).Now sc (fun j=>warp (M j.i) (D j.i) (j.j/B j.i)))
  (h:Walsh mode cl bank T G):
  let z i:=card (M i) (D i)
  Stream mode cl bank head (fun i=>2^M i*B i) (fun i=>crop (M i) (D i) (B i) (T i))
    (fun i=>z i*B i+z i*L i) (fun i=>z i*L i*G i):=by
 intro z
 have f:=moving p v c g.small addr (fun i j _=>Nat.lt_of_le_of_lt (lastIndex_le _) (by have:=two_pow_pos (M i);omega))
 have b:=moving p v g c.small ranks (fun _ _ _=>mod_lt _ (positive ..))
 have fit i:SpanFit 0 (T i) (z i*L i) (z i*B i):=⟨z i*L i,by simp,by simp [eq i,Nat.mul_assoc]⟩
 have pass:=rolling (hdr:=hdr) (head:=head) (a:=fun _=>0) (n:=T) (fun i=>WHT.walshLine (T i))
    (fun i x=>H (T i) 0 x) (fun _ _ _=>H_row ..) fit (.wc 1) hn u h
 intro s env x W₀ Z₀ e input
 let pull {n:ι→Nat} (j:During (n ∘ (Prod.fst:ι×Line→ι))):During n:=⟨j.i.1,j.j,j.hj⟩
 have d n:=((FreeReads.scan _ (n ∘ Prod.fst)).next e).select (f:=pull (n:=n)) Can.second
 let q i:=move (B i) (lift (M i) (D i))
 have init:=ferry (y:=fun i j=>x i (q i.1 j)) input ((c.mul v).transfer e)
   (fun i=>q i.1) (Moves.transfer f.1 (d _)) (fun j=>f.2 (pull j)) (fun _ _=>1) Can.one (fun _=>one_mul _)
 refine ferry (pass e init) ((g.mul v).transfer e) (fun i=>move (B i.1) (index (M i.1) (D i.1)))
    (Moves.transfer b.1 (d _)) (fun j=>b.2 (pull j)) (fun i j=>warp (M i.1) (D i.1) (j/B i.1))
    (live.transfer (d _)) ?_
 intro j
 let i:=j.i.1
 have a:=j.hj
 change j.j<2^M i*B i at a
 change warp (M i) (D i) (j.j/B i)*H (T i) 0 (fun t=>x j.i (q i t)) (move (B i) (index (M i) (D i)) j.j)=crop (M i) (D i) (B i) (T i) (x j.i) j.j
 unfold q
 rw [eq i] at a ⊢
 rw [deliver _ _ (l i) _ a,warp];split <;>simp only [one_mul,zero_mul]
end Pro8.Halo
end
noncomputable section
namespace Pro8.Halo
open Slab PathPaid JointSelector Pro9.B10.Sparse Bench Ty
universe u
set_option maxHeartbeats 2600000
variable [F:Venue] {mode:Bool} {ι:Type u} {cl:Paint} {r:Port} {bank:Bank r ι}
 {hdr:Ty} {head:ι→Cell hdr} {m n f d h b K H G:ι→Nat}
abbrev colors:=p (p sc sc) (p (p sc sc) (p sc sc))
def colorsAt (m d h i:Nat):Cell colors:=((warp m d i,sig m i),(red m d h i,inv m d h i),edge m i,lag m d h i)
def stage (m d b n:Nat):=card m d*(2^(b-n))
def price (m d b n H G:Nat):=8*(2^b*G)+2*(stage m d b n*H)
theorem waves (hw:Walsh mode cl bank m G)
 (g:(antimix mode bank head).FreeWord m)
 (v:(antimix mode bank head).FreeWord fun i=>2^b i)
 (z:(antimix mode bank head).FreeWord fun i=>2^m i):
 Stream mode cl bank head (fun i=>2^m i*2^b i) (fun i=>sky (m i) (2^b i))
  (fun i=>2^m i*2^b i+2^b i) (fun i=>2^b i*G i):=by
 have fit i:SpanFit (b i) (m i) (2^b i) (2^m i*2^b i):=⟨1,by simp,by simp⟩
 have p:=rolling (hdr:=hdr) (head:=head) (a:=b) (n:=m) (fun i=>WHT.walshLine (m i))
    (fun i x=>Slab.H (m i) (b i) x) (fun _ _ _=>H_row ..) fit v g z hw
 intro s env x U₀ V₀ a input
 obtain ⟨j,k,t,pay,get⟩:=p a input
 exact ⟨j,k,t,pay,get.congr fun l=>(skyH l.hj _).symm⟩
theorem chain (laws:∀i,Law (m i) (d i) (h i)) (ok:∀i,n i≤b i)
 (g:(antimix mode bank head).FreeWord m)
 (j:(antimix mode bank head).FreeWord n)
 (v:(antimix mode bank head).FreeWord fun i=>2^b i)
 (u:(antimix mode bank head).FreeWord fun i=>2^n i)
 (z:(antimix mode bank head).FreeWord fun i=>2^m i)
 (c:(antimix mode bank head).FreeWord fun i=>card (m i) (d i))
 (addr:(antimix mode bank head).Now (a w) (fun i=>Tape.tab (card (m i) (d i)) (lift (m i) (d i))))
 (ranks:(antimix mode bank head).Now (a w) (fun i=>Tape.tab (2^m i) (index (m i) (d i))))
 (tbl:((antimix mode bank head).scan (fun i=>2^m i*2^b i)).Now colors
    (fun t=>colorsAt (m t.i) (d t.i) (h t.i) (t.j/2^b t.i)))
 (masks:((antimix mode bank head).scan (fun i=>2^m i*2^b i)).Now sc
    (fun t=>Shear.chi (m t.i) (mark (m t.i) (f t.i) (t.j%2^b t.i%2^n t.i)) (t.j/2^b t.i)))
 (wl:Walsh mode cl bank n H)(wh:Walsh mode cl bank m G):
 Paid.Release mode cl bank (fun i=>2^m i*2^b i) head
  (fun i=>portal (m i) (d i) (h i) (f i) (2^(b i-n i)) (n i))
  (fun i=>20*(2^m i*2^b i))
  (fun i=>price (m i) (d i) (b i) (n i) (H i) (G i)):=by
 let V i:=2^b i
 let N i:=2^m i*V i
 let R i:=2^(b i-n i)
 have o i:0<V i:=two_pow_pos _
 have eq i:V i=R i*2^n i:=by rw [←Nat.pow_add,Nat.sub_add_cancel (ok i)]
 have small:=spread o eq (fun _=>two_pow_pos _) j v u z c addr ranks tbl.fst.fst wl
 have big:=waves wh g v z
 let y i p:=Shear.chi (m i) (mark (m i) (f i) (p%2^n i))
 have b₀:=paintOn (startOn (cl:=cl) (bank:=bank) (head:=head) (B:=V) (N:=N)) y masks
 have b₁:=continueOn big (paintOn b₀ (fun i _=>red (m i) (d i) (h i)) tbl.snd.fst.fst) o
 have b₂:=continueOn big (paintOn b₁ (fun i _=>edge (m i)) tbl.snd.snd.fst) o
 have b₃:=continueOn big (paintOn b₂ (fun i _=>inv (m i) (d i) (h i)) tbl.snd.fst.snd) o
 have b₄:=continueOn big (paintOn b₃ (fun i _=>lag (m i) (d i) (h i)) tbl.snd.snd.snd) o
 have b₅:=continueOn big (paintOn b₄ (fun i _=>inv (m i) (d i) (h i)) tbl.snd.fst.snd) o
 have b₆:=continueOn big (paintOn b₅ (fun i _=>edge (m i)) tbl.snd.snd.fst) o
 have t:=paintOn (paintOn b₆ (fun i _=>red (m i) (d i) (h i)) tbl.snd.fst.fst) y masks
 intro x C J prior
 let I:=ι×Line
 let env (i:I):Cell (p hdr (ary cl)):=(head i.1,Tape.tab (N i.1) i.2)
 let L:=bank.comap (Prod.fst:I→ι)
 let A:=antimix (s:=p hdr (ary cl)) mode L env
 have q:A.FreeReads (antimix mode bank head) Prod.fst:=⟨Can.first,Small.self _⟩
 have size:=(z.mul v).transfer q
 have read:Feed mode cl L (hdr:=p hdr (ary cl)) env (N ∘ Prod.fst)
   (fun i=>x i.1 i.2) (C ∘ Prod.fst) (J ∘ Prod.fst):=
   ⟨size,ary cl,_,prior,scanNow (t:=Ty.c cl) (n:=N ∘ Prod.fst) (x:=fun i:I=>x i.1 i.2) Can.second⟩
 obtain ⟨ℓ,s,a,pay,get⟩:=big q (small q (t q (small q (big q read))))
 refine ⟨ℓ,s,a,pay.mono ?_ ?_,get.congr ?_⟩
 · intro i
   change _≤C i.1+20*N i.1
   have p:V i.1≤N i.1:=Nat.le_mul_of_pos_left _ (two_pow_pos _)
   have a:R i.1≤V i.1:=by rw [eq];exact Nat.le_mul_of_pos_right _ (two_pow_pos _)
   have e:card (m i.1) (d i.1)≤2^m i.1:=by
    rw [card,total]
    apply le_trans (Bill.total_le (b:=fun _=>1) (fun _ _=>by unfold missed;split <;>omega))
    rw [Bill.constant,Nat.mul_one];exact le_refl _
   have g:=Nat.mul_le_mul e a
   have l:=Nat.mul_le_mul_right (V i.1) e
   simp only [Function.comp_apply,N,V,nil_nat] at p g l ⊢
   omega
 · intro i;simp only [price,stage,Function.comp_apply,R,nil_nat];omega
 intro l
 dsimp only
 rw [shuttle (two_pow_pos _) (laws _).eq]
 rw [←show 2^_ = 2^_ * 2^_ from eq l.i.1]
 rfl
end Pro8.Halo
end
noncomputable section
namespace Pro8.Halo
open Slab Bare PathPaid JointSelector Pro9.B10.Sparse Bench Ty
universe u
set_option maxHeartbeats 1300000
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {m d h y:ι→Nat}
theorem wtM (g:b.PolyWord m)(v:b.PolyWord y):b.PolyWord fun i=>wt (m i) (y i):=
 (commonM g v v g.small).congr fun _=>by simp [wt,Match.countBits,common]
theorem tailM (g:b.PolyWord m)(r:b.PolyWord d)(v:b.PolyWord y):
 b.Decides (fun i=>tail (m i) (d i) (y i)):=by
 have j:=wtM g v
 exact ((Decides.lt r j).both (Decides.lt (r.add j) g)).neg.of_iff fun i=>by dsimp only [tail];omega
theorem totalM (g:b.PolyWord m)(r:b.PolyWord d)(v:b.PolyWord y):
 b.PolyWord fun i=>total (m i) (d i) (y i):=by
 let e:=FreeReads.scan b y
 exact sumWord v v.small (fun i=>missed (m i) (d i))
   (iteN (tailM (g.transfer e) (r.transfer e) (scanIndex v)) (.wc 1) (.wc 0))
open ListCode64 (scalarWord)
theorem axisM (g:b.PolyWord m)(v:b.PolyWord y):
 b.Computes sc fun i=>axis (m i) (y i):=
 ((scalarWord g).sub (scalarWord ((WordIn.wc 2).mul v))).congr fun _=>by rw [axis,natCast_mul,←ofNat_eq_natCast 2]
theorem dyeM (g:b.PolyWord m)(r:b.PolyWord d)(a:b.PolyWord h)
 (o:b.PolyWord y) {k:ι→Nat}(e:b.PolyWord k):
 b.Computes sc fun i=>dye (m i) (d i) (h i) (y i) (k i):=by
 let v:=FreeReads.scan b h
 have t:=(r.add (.wc 1)).transfer v
 have p:=t.add (((t.add (o.transfer v)).residue (.wc 2)).add ((WordIn.wc 2).mul (scanIndex a)))
 refine prodScalar a a.small (fun i j=>axis (m i) (k i)-axis (m i) (pick (d i) (y i) j)) ?_
 exact (axisM (b:=b.scan h) (g.transfer v) (e.transfer v)).sub (axisM (b:=b.scan h) (g.transfer v) (p.congr fun _=>Nat.add_assoc _ _ _ |>.symm))
variable [Char0]
variable {L:ι→Nat} {s:ι→σ.K}
open Pro8.ListCode64 (scalarWord)
theorem pairM (hl : b.PolyWord L) (hs : b.Computes sc s) :
    b.Computes (p sc sc) (fun i => (residue (L i) (s i),predict (L i) (s i))) := by
  let x (i : ι) (j : Nat) := ((term (L i) (s i) j,S (term (L i) (s i)) j),
    (s i+(2*(Nat.cast j:σ.K)+1-Nat.cast (L i)),(Nat.cast j:σ.K)+1))
  let t := p (p sc sc) (p sc sc)
  have a := PolyMoves.token (t:=t) b L b.size x
  have z := a.snd.snd.inv fun i => by exact den i.j
  refine (loop (t:=t) hl x ?_ ?_).fst
  · exact ((Can.one.pair Can.zero).pair
      ((hs.add (Can.one.sub (scalarWord hl))).pair Can.one)).congr fun _ => by simp only [x,term,start,natCast_zero,mul_zero,plus_zero]
  · refine ((((a.snd.fst.mul z).mul a.fst.fst).pair (a.fst.snd.add a.fst.fst)).pair
      (((a.snd.fst.add Can.one).add Can.one).pair (a.snd.snd.add Can.one))).congr ?_
    intro i
    simp only [x,term,gain,div_eq_mul_inv,Venue.next]
    exact Prod.ext rfl (Prod.ext (by
      change s i.i+(2*Nat.cast i.j+1-Nat.cast (L i.i))+1+1 = s i.i+(2*Nat.cast (i.j+1)+1-Nat.cast (L i.i))
      rw [natCast_succ,left_distrib,mul_one,two_add,sub_eq_add_neg,sub_eq_add_neg]
      ac_rfl) (by rw [natCast_succ]))


theorem colorM (g:b.PolyWord m)(r:b.PolyWord d)(a:b.PolyWord h)
 (v:b.PolyWord y)(z:b.PolyWord (fun i=>2^m i))(w:∀i,Law (m i) (d i) (h i)):
 b.Computes colors fun i=>colorsAt (m i) (d i) (h i) (y i):=by
 have k:=wtM g v
 have t:=tailM g r v
 have s:=Tree.sign_at k
 have R:=k.residue (.wc 2)
 have l:=(WordIn.wc 1).sub R
 have u:b.Computes sc (fun i=>(2:σ.K)^m i):=(scalarWord z).congr fun _=>by rw [natCast_pow,←ofNat_eq_natCast 2]
 have p:=pairM ((WordIn.wc 2).mul a) (axisM g k)
 refine ((Computes.ite t Can.one Can.zero).pair s).pair
   (((dyeM g r a R k).pair ((dyeM g r a l k).inv fun _=>blueNZ _ _ _ _)).pair
     ((Computes.ite (Decides.lt ((WordIn.wc 2).mul k) g) Can.one (PolyCan.neg Can.one)).pair ?_))
 unfold lag
 refine branchM t ?_ Can.zero
 let T:=fun i=>tail (m i) (d i) (y i)
 have A:=Bench.pull (restricted b T) (s.pair (p.pair u))
 exact A.pipe ((Can.first.sub (Can.second.fst.snd.add Can.second.fst.fst)).mul
   ((((Can.second.fst.fst.mul Can.second.fst.fst).mul (Can.second.snd.mul Can.second.snd)).mul
     (Can.second.snd.mul Can.second.snd)).inv fun i=>by
     have t:=free (w i.val) i.property
     have x:=nonz (square_nz (m i.val)) (square_nz (m i.val))
     exact nonz (nonz (nonz t t) x) x))
abbrev frame:=p (p w (a w)) (p (a w) (a colors))
def frameAt (m d h:Nat):Cell frame:=((card m d,Tape.tab (card m d) (lift m d)),Tape.tab (2^m) (index m d),Tape.tab (2^m) (colorsAt m d h))
theorem frameM (g:b.PolyWord m)(r:b.PolyWord d)(a:b.PolyWord h)
 (z:b.PolyWord (fun i=>2^m i))(law:∀i,Law (m i) (d i) (h i)):
 b.Computes frame fun i=>frameAt (m i) (d i) (h i):=by
 have p:=totalM g r z
 let e:=FreeReads.scan b (fun i=>2^m i)
 let q:=FreeReads.scan b (fun i=>card (m i) (d i))
 refine (p.dry.pair (tab (t:=w) p (fun i=>lift (m i) (d i)) ?_)).pair
  ((tab (t:=w) z (fun i=>index (m i) (d i)) ((totalM (b:=b.scan fun i=>2^m i) (g.transfer e) (r.transfer e) (scanIndex z)).residue (p.transfer e)).dry).pair
   (tab (t:=colors) z (fun i=>colorsAt (m i) (d i) (h i)) (colorM (b:=b.scan fun i=>2^m i) (g.transfer e) (r.transfer e) (a.transfer e) (scanIndex z) (z.transfer e) (fun _=>law _))))
 have l:=(z.transfer q).sub (.wc 1)
 refine (lastIndexP l (fun j i=>total (m j.i) (d j.i) i≤j.j) ?_).dry
 exact Decides.le (totalM ((g.transfer q).transfer (.scan ..)) ((r.transfer q).transfer (.scan ..))
    ((scanIndex l).add (.wc 1))) ((scanIndex p).transfer (.scan ..))
end Pro8.Halo
end
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty
open OAI.PowerSaving.RAM.Venue hiding cat

noncomputable section
universe u
namespace Pro9.B10.Sparse
open Pro8.Shear Pro8.Slab Pro8.JointSelector
variable [σ:Venue]
namespace Rails
def mass (f m : Nat) := S (wave f m) (2^(2*f*m))

open Pro8
def gust (f m j:Nat):Op:=S (fun u=>wave f m u • Bare.shift j u) (2^(2*f*m))
theorem gust_read {f m j n:Nat} (fit:j+2*f*m≤n) (x:Line) (t:Nat):
    H n 0 (gust f m j x) t=mass f m * (wave f m (field (2*f*m) j t)*H n 0 x t):=by
  simp only [gust,Op.sum_map,Op.smul_apply,Op.map_smul,Pi.smul_apply]
  rw [mass,←Bare.xor_sum (swap_lt f m (field (2*f*m) j t)) (wave f m),S_mul]
  refine S_congr fun u hu=>?_
  rw [shift_read hu fit,xor_comm u,centered]
  conv => lhs; rw [←one_mul (wave f m u),←wave_sq f m (field (2*f*m) j t)]
  ac_rfl
theorem gust_apply (f m :Nat) (x:Line) (t:Nat):
    let n:=2*f*m
    let U:=2^n
    let a:=t%U
    wave f m a * gust f m 0 (fun s=>wave f m (s%U)*x s)
      (swap f m a+U*(t/U))=H n 0 x t:=by
  intro n U a
  let s:=swap f m a
  let v:=s+U*(t/U)
  let y:Line:=fun j=>wave f m (j%U)*x j
  rw [H_floor,gust,Op.sum_apply,←Bare.xor_sum (swap_lt f m a)
    (fun i=>(wave f m i • Bare.shift 0 i) y v),S_lmul]
  refine S_congr fun i hi=>?_
  have hs:s<U:=swap_lt ..
  have e:update 0 (s^^^i) v=i+U*(t/U):=by
    rw [change_formula (Nat.xor_lt_two_pow hs hi),field,Nat.pow_zero,div_one,
      Nat.mod_one,Nat.one_mul,Nat.zero_add]
    change (v%U^^^(s^^^i))+U*(v/U)=_
    unfold v
    rw [add_mul_mod_self_left,mod_eq_of_lt hs,←xor_assoc,xor_self,
      Nat.zero_xor,add_mul_div_left _ _ (two_pow_pos _),div_eq_of_lt hs,Nat.zero_add]
  rw [Op.smul_apply,Pi.smul_apply,xor_comm i]
  have eq:Bare.shift 0 (s^^^i) y v=y (i+U*(t/U)):=congrArg y e
  rw [eq,centered]
  unfold y
  rw [add_mul_mod_self_left,mod_eq_of_lt hi,←chi_trunc n t]
  conv => rhs;rw [←one_mul (chi ..),←wave_sq f m i,←one_mul (chi ..),←wave_sq f m a]
  unfold a U n
  ac_rfl
theorem gust_close [Char0] {f m k:Nat} (fit:2*f*m≤k) (x z:Line)
    (e:∀i,i<2^k→H (2*f*m) 0 z i=wave f m (i%2^(2*f*m))*H (2*f*m) 0 x i)
    {s:Nat} (hs:s<2^k): mass f m*z s=gust f m 0 x s:=by
  let n:=2*f*m
  have hn:0+n≤k:=by rwa [Nat.zero_add]
  apply cancel (square_nz n)
  have t (y:Line): (2:σ.K)^n*y s=H n 0 (H n 0 y) s:=by rw [←Op.mul_apply,H_square];rfl
  rw [mul_left_comm,t,t,H_delta,H_delta,S_lmul]
  refine S_congr fun v hv=>?_
  have h:update 0 v s<2^k:=Nat.xor_lt_two_pow hs (mask_below hv hn)
  rw [e _ h,gust_read (show 0+2*f*m≤n by rw [Nat.zero_add];exact le_refl _),field,field,Nat.pow_zero,div_one,div_one,
    mul_left_comm (mass ..)]
end Rails
open Rails
variable [Char0]
theorem Rails.mass_pow (f m:Nat):mass f m=(2:σ.K)^(f*m):=by
  have t:S (frequency f 0) (2^(2*f))=(2:σ.K)^f:=by
    rw [two_mul,Nat.pow_add,blocks]
    refine Eq.trans (S_congr fun j hj=>Eq.trans (S_congr fun i hi=>?_) (Pro8.Bare.sum_chi hj)) ?_
    · simp [frequency,field,DigitArith.mod_join hi,DigitArith.div_join hi,mod_eq_of_lt hj,chi_swap]
    rw [S_pick (two_pow_pos f) (by intros; simp [*]),ite_eq_left rfl]
  refine Eq.trans (S_congr fun x _=>P_congr fun j _=>?_) ((Pro8.Hinge.tensor (2*f) m (fun _=>frequency f 0)).trans ?_)
  · unfold frequency Pro8.Hinge.chunk
    rw [nest (by omega),nest (by omega),Nat.add_zero,Nat.zero_add]
  simp only [t]
  induction m with
  | zero=>rw [unit,Nat.mul_zero,pow_zero]
  | succ n ih=>rw [times,ih,mul_succ,pow_add]
end Pro9.B10.Sparse
namespace Pro8.Halo
open Shear Bare PathPaid JointSelector Slab Bench Pro9.B10.Sparse Pro9.B10.Sparse.Rails
set_option maxHeartbeats 1400000
variable [σ:Venue]

section
variable {mode : Bool} {ι : Type u} {b : Bench mode ι} {k n x j f i m : ι → Nat}
abbrev slot:=p (p w sc) w
def cargo (m f x:Nat):Cell slot:=((mark m f x,wave f m x),swap f m x)
open Tree in
theorem palette (hw : Small b.size (fun i => 2^n i)) (hx : b.WordIn k x)
    (hm : b.WordIn k m) (hf : b.WordIn k f) (short : Small k m)
    (fit : ∀ i,2*f i*m i≤n i) (hn:Small k n) (mz:Small b.size fun i=>2^m i) :
    b.PolyMoves k slot (fun i=>cargo (m i) (f i) (x i)) := by
  let E := FreeReads.scan b m
  have v := hw.reindex (During.i (n:=m))
  have h := hn.reindex (During.i (n:=m))
  have F := hf.transfer E
  have J := ((WordIn.wc 2).mul F).mul (scanIndex hm)
  have G (j : During m) := le_trans (Tree.block_fit (f:=f j.i) j.hj) (fit j.i)
  have L (j : During m) : f j.i≤n j.i := by have := G j;omega
  have T (j : During m) := le_trans (le_add_right ..) (G j)
  have A := J.twoPow (h.mono T) (v.mono fun j=>pow_le_pow_right (by decide) (T j))
  have u := F.twoPow (h.mono L) (v.mono fun j=>pow_le_pow_right (by decide) (L j))
  let t := hx.transfer E
  have l := (t.div A).residue u
  have r := (t.div ((A.mul u).congr fun _=>(Nat.pow_add ..).symm)).residue u
  have y := commonM F l r (h.mono L)
  have pay := sumWord hm short (fun i j=>2^(2*f i*j)*Rails.cross (f i) (x i) j) (A.mul (r.add (u.mul l)))
  have P := (scanIndex hm).twoPow (short.during) ((mz.reindex During.i).mono fun j=>pow_le_pow_right (by decide) (Nat.le_of_lt j.hj))
  have t:=sumWord hm short (fun i j=>2^(1*j)*(common (f i) (field (f i) (2*f i*j) (x i)) (field (f i) (2*f i*j+f i) (x i))%2))
    ((P.mul (y.residue (.wc 2))).congr fun _=>by rw [Nat.one_mul];rfl)
  exact (t.dry.pair (prodScalar hm short (fun i j=>frequency (f i) (2*f i*j) (x i))
    ((sign_at y).congr fun _=>(chi_common ..).symm))).pair pay.dry
end
def radius (m h:Nat):=(m-2*h)/2
structure Booth where
  m:Nat
  f:Nat
  h:Nat
  law:Law m (radius m h) h
def rent (i:Booth):=max (2^i.m) i.f
def width (m f:Nat):=2^(2*f*m)
def widthU (i:Booth):=width i.m i.f
abbrev pars:=p (p w w) w
def vars (i:Booth):Cell pars:=((i.m,i.f),i.h)
def booth (mode:Bool):Bench mode Booth:=⟨fun i=>widthU i+rent i,pars,vars⟩
abbrev bundles:=p frame (a slot)
def parts (i:Booth):Cell frame:=frameAt i.m (radius i.m i.h) i.h
def rail (m f:Nat):=Tape.tab (width m f) (cargo m f)
abbrev fullTy:=p bundles (p sc sc)
def full (i:Booth):Cell fullTy:=((parts i,rail i.m i.f),(2:σ.K)^(i.f*i.m),((2:σ.K)^(2*i.f*i.m))⁻¹)
variable [Char0]
theorem rack (mode:Bool):
 (booth mode).PolyMoves rent frame parts ∧
 ∃ e,(booth mode).Moves (fun i=>(widthU i+1)*(rent i+2)^e) (a slot)
   (fun i=>rail i.m i.f):=by
 let b:=booth mode
 let c:Bench mode Booth:=⟨rent,pars,vars⟩
 have e:b.FreeReads c id:=⟨Can.id,(Small.self _).mono fun _=>le_add_left ..⟩
 have z:Small rent (fun i=>2^i.m):=(Small.self _).mono fun _=>Nat.le_max_left ..
 have m:c.PolyWord Booth.m:=⟨Can.first.fst,z.mono fun _=>le_of_lt lt_two_pow_self⟩
 have f:c.PolyWord Booth.f:=⟨Can.first.snd,(Small.self _).mono fun _=>Nat.le_max_right ..⟩
 have h:c.PolyWord Booth.h:=⟨Can.second,m.small.mono fun i=>by have:=i.law.eq;omega⟩
 have n:=((WordIn.wc 2).mul f).mul m
 have u:Small b.size widthU:=(Small.self _).mono fun _=>le_add_right ..
 have N:b.WordIn rent widthU:=(n.transfer e).twoPow n.small u
 have head:=frameM m ((m.sub ((WordIn.wc 2).mul h)).div (.wc 2)) h (m.twoPow m.small z) Booth.law
 refine ⟨PolyMoves.transfer head e,pedestal (t:=slot) N (fun i=>cargo i.m i.f) ?_⟩
 let E:=FreeReads.scan b widthU
 exact palette (u.reindex During.i) (scanIndex N) ((m.transfer e).transfer E)
   ((f.transfer e).transfer E) (m.small.reindex During.i) (fun _=>le_refl _) (n.small.reindex During.i)
   ((z.trans e.covers).reindex During.i)

structure Room (A m f h k:Nat):Prop where
 one:1≤A
 setup:A*(m+f+2)+2*f*m≤k
 law:Law m (radius m h) h
 rare:card m (radius m h)*9≤2^m
 pos:0<h
omit σ [Char0] in
theorem Room.fits {A m f h k:Nat} (r:Room A m f h k):2*f*m+m≤k:=by
 have:=le_mul_of_pos_left (m+f+2) r.one
 have:=r.setup
 omega
omit σ [Char0] in
theorem allowance {k A m f h:Nat} (r:Room A m f h k):
 (width m f+1)*(rent ⟨m,f,h,r.law⟩+2)^A≤2^k:=by
 have hr:rent ⟨m,f,h,r.law⟩+2≤2^(m+f+1):=by
   have:=pow_le_pow_right (by decide:0<2) (le_add_right m f)
   have:=lt_two_pow_self (n:=m+f)
   rw [Nat.pow_succ];simp only [rent]; have l:=r.law.eq;have:=Nat.pow_le_pow_right (by decide:0<2) (show 1≤m+f by omega);omega
 have hw:width m f+1≤2^(2*f*m+1):=by
   rw [width,Nat.pow_succ];have:=two_pow_pos (2*f*m);omega
 refine le_trans (Nat.mul_le_mul hw (Nat.pow_le_pow_left hr A)) ?_
 rw [←Nat.pow_mul,←Nat.pow_add,Nat.mul_comm _ A]
 apply pow_le_pow_right (by decide)
 have hh:=r.setup;have:=r.one;rw [Nat.mul_add _ _ 2] at hh;rw [Nat.mul_add _ _ 1];omega
theorem seedAll (mode:Bool):
 ∃ A:Nat,1≤A ∧ ∀ {ι : Type u} (b:Bench mode ι) (m f h k:ι→Nat),
   b.FreeWord m → b.FreeWord f → b.FreeWord h → Small b.size (fun i=>2^k i) →
   ∀r:∀i,Room A (m i) (f i) (h i) (k i),
    b.Moves (fun i=>2^k i) fullTy (fun i=>full ⟨m i,f i,h i,(r i).law⟩):=by
 obtain ⟨⟨v,header⟩,w,pages⟩:=rack mode
 let A:=max 1 (max v w)
 refine ⟨A,by omega,?_⟩
 intro ι b m f h k hm hf hh hs r
 let t (i:ι):Booth:=⟨m i,f i,h i,(r i).law⟩
 let cost i:=2^k i
 have u:Small b.size (fun i=>widthU (t i)):=hs.mono fun i=>
    pow_le_pow_right (by decide) (le_trans (le_add_right ..) (r i).fits)
 have lim (i:ι):=allowance (r i)
 have bound (j:Nat) (hj:j≤A) (i:ι):(rent (t i)+2)^j≤cost i:=
   le_trans (pow_le_pow_right (succ_pos _) hj)
    (le_trans (le_mul_of_pos_left _ (succ_pos _)) (lim i))
 have cover:b.FreeReads (booth mode) t:=
   ⟨(hm.toMoves.pair hf.toMoves).pair hh.toMoves,u.add (hs.mono fun i=>
     le_trans (le_add_right (rent (t i)) 2) (by simpa only [Nat.pow_one] using bound 1 (by omega) i))⟩
 have hdr:=Can.mono (Moves.transfer header cover) (bound v (by omega))
 have tab:b.Moves cost (a slot) (fun i=>rail (m i) (f i)):=
   (Moves.transfer pages cover).mono fun i=>
    le_trans (mul_le_mul_left _ (pow_le_pow_right (succ_pos _) (show w≤A by omega))) (lim i)
 have len (i:ι):2*f i*m i≤cost i:=le_trans (le_trans (le_add_right ..) (r i).fits) (le_of_lt lt_two_pow_self)
 have lo (i:ι):f i*m i≤cost i:=by have t:=len i;rw [Nat.mul_assoc] at t;omega
 exact (hdr.pair tab).pair (((doubling (hf.mul hm)).mono lo).pair
  ((ratio (((WordIn.wc 2).mul hf).mul hm)).mono len))

variable {A m f k h:Nat}
def source (m f t:Nat):=swap f m (t%width m f)+width m f*(t/width m f)
def pre (m f:Nat)(x:Line):Line:=fun t=>wave f m (t%width m f)*x t
theorem rail_sound (r:Room A m f h k){t:Nat}(ht:t<2^k):
 source m f t<2^k ∧ ∀x,
   ((2:σ.K)^(f*m)*wave f m (t%width m f)*sig m (t/2^(k-m))) *
    joint m (radius m h) h f (k-m) (2^(k-m-2*f*m))
     (pre m f (H (k-2*f*m) (2*f*m) x)) (source m f t)=H k 0 x t:=by
 have p:=r.fits
 have l:2*f*m≤k-m:=by omega
 have n:2*f*m≤k:=by omega
 have w:2^(k-2*f*m)*width m f=2^k:=by rw [width,←Nat.pow_add,Nat.sub_add_cancel n]
 have hs:source m f t<2^k:=by
   rw [←w] at ht ⊢
   rw [source,Nat.add_comm,Nat.mul_comm (width m f)]
   exact DigitArith.lt_join ((Nat.div_lt_iff_lt_mul (two_pow_pos _)).2 ht) (swap_lt ..)
 refine ⟨hs,fun x=>?_⟩
 have u:field m (k-m) (source m f t)=t/2^(k-m):=by
   have z:= (Nat.div_lt_iff_lt_mul (two_pow_pos (k-m))).2
      (show source m f t<2^m*2^(k-m) by rw [←Nat.pow_add,add_sub_of_le (by omega)];exact hs)
   rw [field,mod_eq_of_lt z,←Nat.sub_add_cancel l,Nat.pow_add,Nat.mul_comm (2^(_-_)),←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul]
   rw [source,width,add_mul_div_left _ _ (two_pow_pos _),div_eq_of_lt (swap_lt ..),Nat.zero_add]
 rw [←mass_pow,←u,mul_assoc _ (sig ..)]
 change (mass f m*wave f m _)*bright m (k-m) (joint _ _ _ _ _ _ _) (source m f t)=_
 rw [mul_comm (mass ..),mul_assoc,gust_close n
   (pre m f (H (k-2*f*m) (2*f*m) x)) _ _ hs]
 · exact (gust_apply f m _ t).trans (by rw [←Op.mul_apply,H_below,add_sub_of_le n])
 intro s a
 exact sun r.law l (by rw [←Nat.pow_add,Nat.sub_add_cancel l]) (two_pow_pos _) _ (by rw [←Nat.pow_add,add_sub_of_le (by omega)];exact a)
end Pro8.Halo
end
end
section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Ty
open OAI.PowerSaving.RAM.Venue hiding cat

noncomputable section
universe u
namespace Pro8.Halo
open Shear Bare PathPaid JointSelector Slab Bench Pro9.B10.Sparse Pro9.B10.Sparse.Rails
set_option maxHeartbeats 3600000
variable [σ:Venue]

open MixedLifts
variable [Char0]
def invoice (h k U:Nat):=Paid.work (2*h) (2^k) U+25*2^k
def tariff (m f h k T F G S:Nat):=
 2*(2*h)*T+price m (radius m h) (k-m) (2*f*m) F G+width m f*S
def Repair (mode:Bool)(cl:Paint)(A:Nat):Prop:=
 ∀ {ι:Type u} {r:Port} {bank:Bank r ι} {hdr:Ty} {head:ι→Cell hdr}
 {m f h k tw tf rf rg rs:ι→Nat},
 (antimix mode bank head).FreeWord m → (antimix mode bank head).FreeWord h →
 (antimix mode bank head).FreeWord k → Shear.Ready (antimix mode bank head) k f →
 (∀i,Room A (m i) (f i) (h i) (k i)) →
 Executes mode cl bank (fun i=>2^k i) head (fun i=>weighted (m i) (f i) (tune (m i) (k i-m i))) tw tf →
 Walsh mode cl bank (fun i=>2*f i*m i) rf → Walsh mode cl bank m rg →
 Walsh mode cl bank (fun i=>k i-2*f i*m i) rs →
 Executes mode cl bank (fun i=>2^k i) head (fun i=>H (k i) 0)
  (fun i=>invoice (h i) (k i) (tw i)) (fun i=>tariff (m i) (f i) (h i) (k i) (tf i) (rf i) (rg i) (rs i))
theorem repair (mode:Bool)(cl:Paint):∃ A,1≤A ∧ Repair.{u} mode cl A:=by
 obtain ⟨A,one,build⟩:=seedAll.{u} mode
 refine ⟨A,one,?_⟩
 intro ι r bank hdr head m f h k tw tf rf rg rs hm hh hk kit fit ht hr high spare
 let x i:=full ⟨m i,f i,h i,(fit i).law⟩
 let hdr' (i:ι):Cell (p hdr fullTy):=(head i,x i)
 let b:=antimix (s:=p hdr fullTy) mode bank hdr'
 let n i:=2*f i*m i
 let t i:=k i-m i
 let D i:=radius (m i) (h i)
 have M (i):= (fit i).fits
 have lt i:m i≤k i:=by have:=M i;omega
 have room i:n i≤k i:=by unfold n;have:=M i;omega
 have ok i:n i≤t i:=by unfold n t;have:=M i;omega
 have vol i:2^m i*2^t i=2^k i:=by rw [←Nat.pow_add,add_sub_of_le (lt i)]
 have e:b.FreeReads (antimix mode bank head) id:=⟨Can.first,Small.self _⟩
 let g:=kit.link e
 have hs:=kit.tools.hw
 have s:b.Now fullTy x:=Can.second
 have l:b.FreeWord m:=hm.transfer e
 have depth: b.FreeWord (fun i=>2*h i):=(WordIn.wc 2).mul (hh.transfer e)
 have pn:b.FreeWord n:=((WordIn.wc 2).mul g.f).mul l
 have u:=g.tools.power pn room
 have v:b.FreeWord (fun i=>2^t i):=g.tools.power ((hk.transfer e).sub l) (fun _=>sub_le ..)
 have z:=g.tools.power l lt
 have c:b.FreeWord (fun i=>card (m i) (D i)):=⟨s.fst.fst.fst.fst.toPoly _,z.small.mono fun i=>by
   have:= (fit i).rare;unfold D;omega⟩
 have ht':=ht.header (hdr:=p hdr fullTy) (head:=hdr') (U:=fun _=>0) Can.first
 simp only [Nat.zero_add] at ht'
 let N i:=2^k i
 let E:=FreeReads.scan b N
 have ix:(b.scan N).FreeWord During.j:=⟨Can.second,hs.during⟩
 let w:=ix.div (v.transfer E)
 have bounded (j:During N):j.j/2^t j.i<2^m j.i:=
   (Nat.div_lt_iff_lt_mul (two_pow_pos _)).2 (by rw [vol];exact j.hj)
 have gift:=s.transfer E
 have tbl:=Can.pick (t:=colors) (n:=fun j:During N=>2^m j.i) (fun j=>colorsAt (m j.i) (D j.i) (h j.i))
   gift.fst.fst.snd.snd w.toMoves bounded
 have low:=u.transfer E
 have row:=Can.pick (t:=slot) (n:=fun j:During N=>2^n j.i) (fun j=>cargo (m j.i) (f j.i))
    gift.fst.snd (ix.residue low).toMoves (fun _=>mod_lt _ (two_pow_pos _))
 have key:(b.scan N).FreeWord (fun j=>mark (m j.i) (f j.i) (j.j%2^n j.i)):=
   ⟨row.fst.fst.toPoly _,(z.small.reindex During.i).mono fun _=>le_of_lt (markL ..)⟩
 have masks:=(g.link E).chiNow key w (l.transfer E) (fun _=>markL ..) bounded (fun _=>lt _)
 have rep:Paid.Release mode cl bank N hdr'
   (fun i=>portal (m i) (D i) (h i) (f i) (2^(t i-n i)) (n i))
   (fun i=>20*N i) (fun i=>price (m i) (D i) (t i) (n i) (rf i) (rg i)):=by
   have uv: (fun i=>2^m i*2^t i)=N:=funext vol
   have colors':((antimix mode bank hdr').scan (fun i=>2^m i*2^t i)).Now colors
      (fun j=>colorsAt (m j.i) (D j.i) (h j.i) (j.j/2^t j.i)):=by rw [uv];exact tbl
   have tones:((antimix mode bank hdr').scan (fun i=>2^m i*2^t i)).Now sc
      (fun j=>chi (m j.i) (mark (m j.i) (f j.i) (j.j%2^t j.i%2^n j.i)) (j.j/2^t j.i)):=by
     rw [uv]
     exact masks.congr fun j=>by rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (ok j.i))]
   have a:=Halo.chain (fun i=>(fit i).law) ok l pn v u z c s.fst.fst.fst.snd s.fst.fst.snd.fst colors' tones hr high
   simp only [vol] at a
   exact a
 let wave i j:=Rails.wave (f i) (m i) (j%2^n i)
 have gain:=(gift.snd.fst.mul row.fst.snd).mul tbl.fst.snd
 have core:=Paid.corrected hs depth s.snd.snd ht' rep
   (fun i=>mul_pos (by decide) (fit i).pos)
   (.route (pos:=fun i=>source (m i) (f i)) (gain:=fun i j=>(2:σ.K)^(f i*m i)*wave i j*sig (m i) (j/2^t i))
   (Bare.rebase low ix (row.snd.pair gain) (fun _=>swap_lt ..)) (fun i _ a=>(rail_sound (fit i) a).1))
 let hi i:=k i-n i
 let W i:=H (hi i) (n i)
 have wh:=rolling (a:=n) (n:=hi) (hdr:=p hdr fullTy) (head:=hdr')
   (fun i=>WHT.walshLine (hi i)) (fun i y=>W i y) (fun _ _ _=>H_row ..)
   (fun i=>dyadic (le_of_eq (add_sub_of_le (room i)))) u ((hk.transfer e).sub pn)
   (g.tools.power ((hk.transfer e).sub pn) (fun _=>sub_le ..)) spare
 have upper:=emit hs wh (fun i y j=>wave i j*y j)
   (h:=.route (Can.second.pair row.fst.snd) (fun _ _ a=>a))
 have done:=CodedOrbit.follow core upper
 simp only [rows,hi,Nat.sub_sub_self (room _)] at done
 refine Able.mono ((Able.of_can
   (Can.first.then_do (Can.reindex (build _ m f h k hm kit.f hh hs fit) Prod.fst))).save
    ((runAt done Prod.fst (Can.first.fst.pair Can.second) Can.first.snd).cong
      (fun _=>rfl) ?_)) ?_ ?_
 · intro j;unfold Tape.tab;congr 1;exact funext fun u=>(rail_sound (fit j.1) u.isLt).2 _
 · intro j;dsimp only [invoice,N]
   have z:=pow_le_pow_right (n:=2) (by decide) (room j.1);omega
 · intro j;dsimp only [tariff,width,n,t,D];exact le_of_eq (by rw [Nat.zero_add];ac_rfl)
end Pro8.Halo
end
end
