prelude
import Submission.CheckWidth

open Nat (le_of_lt le_trans le_refl two_pow_pos)

set_option maxHeartbeats 3200000
section
open Nat (le_of_lt le_trans mul_le_mul_left mul_le_mul_right le_refl two_pow_pos
  pow_le_pow_left)
open Pro8 Pro8.ListCode64 Pro8.Label.Panel
namespace Pro9.B10.Q64.Fixed.Tight
open SquarePanel

theorem binomial (x e n:Nat):x*(x+e)^n≤x*x^n+n*(e*(x+e)^n):=by
  induction n with
  | zero=>simp
  | succ n ih=>
    have t:=mul_le_mul_right (x+e) ih
    rw [Nat.add_mul, Nat.mul_assoc x, Nat.mul_assoc n,Nat.mul_assoc e,←Nat.pow_succ,
      Nat.mul_add (x*x^n)] at t
    have a:x*x^n≤(x+e)^(n+1):=by
      rw [Nat.pow_succ,Nat.mul_comm]
      exact Nat.mul_le_mul (pow_le_pow_left (Nat.le_add_right ..) _) (Nat.le_add_right ..)
    have b:=mul_le_mul_left e a
    rw [Nat.mul_comm (x*x^n) e] at t
    rw [Nat.pow_succ x,Nat.succ_mul,←Nat.mul_assoc x]
    rw [Nat.succ_eq_add_one] at t
    omega

end Pro9.B10.Q64.Fixed.Tight
end

section
open Nat (mul_le_mul_left mul_le_mul_right le_trans le_of_lt pow_le_pow_left le_refl
  two_pow_pos)
open Pro8 Pro8.ListCode64 Pro8.Label
namespace Pro9.B10.Q64.Fixed
open SquarePanel
/- Price the existing Halo.repair controller with the new panel widths.
   The allowance multiplier is independent of the controller's setup
   constant, scalar coefficient, exponent, paint and mode. -/
def repairB:Nat:=256^2

end Pro9.B10.Q64.Fixed
end

section
open OAI.PowerSaving hiding Line

section
open OAI.PowerSaving.RAM Bench Ty
open Venue hiding cat start
section
open Pro8 Pro8.JointSelector Pro8.JordanTape Pro8.MixedLifts
open Nat (le_of_lt le_refl le_trans two_pow_pos pow_le_pow_left)
namespace Pro9.B10.Q64.Fixed.Joint
open SquarePanel
noncomputable section
/- Three jobs on a single typed RAM socket. The unweighted middle pencil costs one
   panel invocation, not a complete repair. -/
inductive Kind where | walsh | sign | pencil
open Kind
def label:Kind→Nat | walsh=>0 | sign=>1 | pencil=>2
abbrev Job:=Kind×Nat

variable [σ:Venue]

variable {mode:Bool} {cl:Paint} {ι:Type} {d:Nat} {valid:Nat→Prop}
open Dot.Weave
def fromJobs (act:Job→Op) : Call.Plan Kind :=
  ⟨label,fun n=>if n=0 then walsh else if n=1 then sign else pencil,
   fun j=>by cases j <;> decide,fun j=>by cases j <;> rfl,act⟩

end
end Pro9.B10.Q64.Fixed.Joint
end

end

section
open OAI.PowerSaving.RAM OAI.PowerSaving.RAM.SumRing
open Venue hiding cat start
open Pro8.JointSelector Pro8.Bare Pro8.ChargedChart Pro8.MixedLifts
namespace Pro8.Mark204
noncomputable section
section
variable [σ:Venue]
/- The compact tail and the missing low-input to high-output rectangle.
   Only the flag coordinates are transposed. -/
def horner (P U:Op) (c:Nat):Nat→Op
  | 0=>P
  | j+1=>P + (Nat.cast c - Nat.cast j:σ.K)⁻¹ • (P * U * horner P U c j)

def downHit (f i:Nat):Op:=(1-lamp (flag f i))*hit f i
def downSector (f q i:Nat):Op:=S (fun j=>downHit f (i*q+j)) q

def tail (f q i c t:Nat):Op:=horner (ball f q i (c-t)) (sector f q i) c (c-t)

def combo (f q i:Nat):Op:=across (fun j=>hit f (i*q+j)) q
def parityLow (f q i:Nat):Op:=diag fun x=>(-1)^(mass f q i x)

def cross (f q i c _t:Nat):Op:=
  let r:=q-c-1
  let P:=ball f q i r
  combo f q i * horner P (sector f q i) r r * parityLow f q i *
    horner P (downSector f q i) r r

/- Exact triangular tails for the compact sweep. The same coefficient
   chain works on either side of a projection. -/
theorem reverseHorner (P U:Op) (c n:Nat):
    P*U*horner P U c n = horner P U c n*U*P:=by
  induction n with
  |zero=>rw [horner]
  |succ n ih=>
    rw [horner,left_distrib,right_distrib,right_distrib,Op.mul_smul,Op.smul_mul,Op.smul_mul]
    rw [ih,←mul_assoc (P*U) _ P, ←mul_assoc (P*U) _ U,ih]

def term (U:Op) (j:Nat):Op := ShortMark.scale 0 j • U^j
def part (U:Op) (t n:Nat):Op:=S (fun j=>term U (t+j)) n
theorem termZero (U:Op):term U 0=1:=by
  rw [term,ShortMark.scale,pow_zero,Op.smul_one]
theorem stepR (U:Op) (t:Nat):
    (Nat.cast t+1:σ.K)⁻¹ • (term U t * U) = term U (t+1):=by
  rw [term,term,ShortMark.extendScale,Nat.zero_add,pow_succ,Op.smul_mul,←Op.smul_mul_smul,mul_comm _ (ShortMark.scale 0 t)]
theorem stepL (U:Op) (t:Nat):
    (Nat.cast t+1:σ.K)⁻¹ • (U * term U t) = term U (t+1):=by
  rw [←stepR,term,Op.smul_mul,Op.mul_smul,ShortMark.power,pow_succ]
theorem partNext (U:Op)(t n:Nat):part U t (n+1)=term U t+part U (t+1) n:=by
  unfold part
  rw [Nat.add_comm n 1,Venue.cat,Venue.next,Venue.start,plus_zero,Nat.add_zero]
  simp only [Nat.add_assoc]

theorem moveUp {P:Nat→Op}{U:Op} (slide:∀s,P (s+1)*U=U*P s) (s t:Nat):
    term U t*P s=P (s+t)*term U t:=by
  simp only [term,Op.smul_mul,Op.mul_smul]
  apply congrArg (fun v:Op=>ShortMark.scale 0 t • v)
  induction t generalizing s with
  |zero=>rw [pow_zero,one_mul,mul_one,Nat.add_zero]
  |succ t ih=>
    rw [pow_succ,mul_assoc,←slide,←mul_assoc,ih,mul_assoc,
        show s+1+t=s+(t+1) by omega]

theorem moveDown {P:Nat→Op}{V:Op} (slide:∀s,P s*V=V*P (s+1)) (s t:Nat):
    P s*term V t=term V t*P (s+t):=by
  simp only [term,Op.smul_mul,Op.mul_smul]
  apply congrArg (fun v:Op=>ShortMark.scale 0 t • v)
  induction t with
  |zero=>rw [pow_zero,one_mul,mul_one,Nat.add_zero]
  |succ t ih=>
    rw [pow_succ,←mul_assoc,ih,mul_assoc,slide,←mul_assoc,Nat.add_assoc]
theorem tailUp {P:Nat→Op} {U:Op} (slide:∀s,P (s+1)*U=U*P s)
    (nest:∀s,P s*P (s+1)=P s) (s t n:Nat):
    term U t * horner (P s) U (t+n) n=P (s+t)*part U t (n+1):=by
  induction n generalizing t with
  |zero=>
    rw [horner,moveUp slide,part,Venue.next,Venue.start,plus_zero,Nat.add_zero]
  |succ n ih=>
    rw [horner,left_distrib,Op.mul_smul,←mul_assoc,←mul_assoc,moveUp slide,
      ShortMark.stepCoeff,mul_assoc (P (s+t)) _ U,mul_assoc (P (s+t)) _ (horner ..),
      ←Op.mul_smul,←Op.smul_mul,stepR,show t+(n+1)=t+1+n by omega,ih,
      ←mul_assoc,←Nat.add_assoc s t 1,nest,←left_distrib,←partNext]
theorem tailDown {P:Nat→Op} {V:Op} (slide:∀s,P s*V=V*P (s+1))
    (nest:∀s,P (s+1)*P s=P s) (s t n:Nat):
    horner (P s) V (t+n) n * term V t=part V t (n+1)*P (s+t):=by
  induction n generalizing t with
  |zero=>
    rw [horner,moveDown slide,part,Venue.next,Venue.start,plus_zero,Nat.add_zero]
  |succ n ih=>
    rw [horner,reverseHorner,right_distrib,Op.smul_mul,mul_assoc,moveDown slide,
      ShortMark.stepCoeff,←mul_assoc,mul_assoc (horner ..) V (term ..),
      ←Op.smul_mul,←Op.mul_smul,stepL,show t+(n+1)=t+1+n by omega,ih,
      mul_assoc,←Nat.add_assoc s t 1,nest,←right_distrib,←partNext]

end

section
variable [σ:Venue] {f i j n:Nat} {A B C:Op}
/- Single-flag identities for the restricted sweep. -/
theorem commuteAdd (h:Commute A B) (k:Commute A C):Commute A (B+C):=by
  rw [Commute,left_distrib,right_distrib,h.eq,k.eq]

theorem hitLamp (hf:1≤f) (i:Nat):
    hit f i*lamp (flag f i)=void (flag f i)*hit f i:=by
  rw [hit,←show flag f i=2*f*i+f-1 from rfl,mul_assoc,←(flagLow hf i i).eq,←mul_assoc,flipLamp (flag f i),mul_assoc]

theorem returnPair {H:Op} (a:H*lamp i=void i*H) (g:H*H=1):
    lamp i*H*(void i*H)=lamp i ∧ void i*H*(lamp i*H)=void i:=by
  have b: H*void i=lamp i*H:=(Path.turn g a.symm).symm
  rw [←mul_assoc,mul_assoc _ H,b,←mul_assoc,lampSq,mul_assoc,g,mul_one,
    ←mul_assoc,mul_assoc _ H,a,←mul_assoc,voidSq,mul_assoc,g,mul_one]
  exact ⟨rfl,rfl⟩

theorem bitLaw {H:Op} (a:H*lamp i=void i*H) (g:H*H=1):
    let L:=lamp i
    let D:=void i
    let R:=L*H
    let T:=D*H
    let J:=refl i
    (1+R)*J*(1+T)=H*(1+R) ∧ (1+R)*J*(1+R)=J:=by
  dsimp only
  let L:=lamp i
  let D:=void i
  let R:=L*H
  let T:=D*H
  let J:=refl i
  have e:=raising a
  have x:R*J=R:=by
    change lamp i*H*((1-lamp i)-lamp i)=_
    rw [Op.mul_sub,Op.mul_sub,mul_one,e.2,opZero,opZero]
  have y:J*R= -R:=by
    change (void i-lamp i)*(lamp i*H)=_
    rw [←mul_assoc,Op.sub_mul,(litVoid _).2,lampSq,zero_sub,neg_mul]
  have z:J*T=T:=by
    change (void i-lamp i)*(void i*H)=_
    rw [←mul_assoc,Op.sub_mul,voidSq,(litVoid _).1,opZero]
  have u:R*T=L:=(returnPair a g).1
  have nil:R*R=0:=by
    change lamp i*H*(lamp i*H)=_
    rw [←mul_assoc,e.2,zero_mul]
  have w:H*R=D:=by rw [show R=lamp i*H from rfl,←mul_assoc,a,mul_assoc,g,mul_one]
  have p:R+T=H:=by
    change lamp i*H+void i*H=_
    rw [←right_distrib,litPlus,one_mul]
  have d:J+L=D:=minus_plus ..
  change (1+R)*J*(1+T)=H*(1+R) ∧ (1+R)*J*(1+R)=J
  rw [right_distrib,one_mul,x,left_distrib,mul_one,right_distrib,z,u,left_distrib,mul_one,w,
    left_distrib,mul_one,right_distrib,y,nil,add_zero,add_assoc J R (-R),
    add_comm R (-R),neg_add_cancel,add_zero]
  exact ⟨by rw [←p,←d];ac0,rfl⟩
end

end

section
variable [σ:Venue]
def endProduct (m q f r:Nat):Op:=S (fun i=>K r (2*f*(m*q)+2*r*i)*across (fun j=>low f (2*f*(i*q+j))) q) m
end

noncomputable section
section
variable [σ:Venue] {f i j n a:Nat} {A B C:Op}
/- Raise one-bit identities to a whole interval of commuting sites. -/
/-- A site acts inside the algebra generated by its lamp, toggle and hit,
    expressed by preservation of their common commutant. -/
def Site (f i:Nat) (A:Op):Prop:=∀{C:Op},Commute C (lamp (flag f i))→
  Commute C (Match.flip (flag f i))→Commute C (hit f i)→Commute C A

theorem Site.separate (hf:1≤f) (ne:i≠j) (x:Site f i A) (y:Site f j B):Commute A B:=
  y (x (lampLamp ..) (flagFlip hf ne.symm) (flagHit hf ne.symm)).symm
    (x (flagFlip hf ne).symm (flipFlip ..)
      ((flipFlip ..).mul_right (flipLow ..))).symm
    (x (flagHit hf ne).symm ((flipFlip ..).mul_right (flipLow ..)).symm (hitHit ..)).symm

def along (k n:Nat) (x:Nat→Op):Op:=across (fun i=>x (k+i)) n
def Factor (f:Nat) (x:Nat→Op):Prop:=∀i,Site f i (x i)

variable {x y:Nat→Op}

theorem Factor.times (g:Factor f x) (h:Factor f y):Factor f (fun i=>x i*y i):=fun i _ l u v=>
  (g i l u v).mul_right (h i l u v)

theorem acrossComm (h:∀i<n,Commute A (x i)):Commute A (across x n):=by
  induction n with
  | zero=>exact .one_right _
  | succ n ih=>exact (h n (by omega)).mul_right (ih fun _ ht=>h _ (by omega))

theorem alongTimes (hf:1≤f) (g:Factor f x) (h:Factor f y) (a n:Nat):
    along a n x * along a n y=along a n (fun i=>x i*y i):=by
  unfold along
  induction n with
  | zero=>rw [across,across,across,one_mul]
  | succ n ih=>
    have e:Commute (y (a+n)) (across (fun i=>x (a+i)) n):=
      acrossComm fun i hi=>Site.separate hf (show a+n≠a+i by omega) (h _) (g _)
    rw [across,across,across,exchange _ _ e.symm,ih]

theorem alongCongr (a n:Nat) (h:∀i,x i=y i):along a n x=along a n y:=by rw [funext h]
theorem alongOne (a n:Nat):along a n (fun _=>1)=1:=by
  unfold along
  induction n with
  | zero=>rfl
  | succ n ih=>rw [across,ih,one_mul]

def rise (f i:Nat):Op:=1+up f i
def fall (f i:Nat):Op:=1+downHit f i
def invertBit (f i:Nat):Op:=Match.flip (flag f i)
def phaseBit (f i:Nat):Op:=refl (flag f i)
theorem facUp (f:Nat):Factor f (up f):=fun _ _ l _ h=>l.mul_right h
theorem facDown (f:Nat):Factor f (downHit f):=fun _ _ l _ h=>((Commute.one_right _).sub_right l).mul_right h
theorem facRise (f:Nat):Factor f (rise f):=fun _ _ l u h=>commuteAdd (.one_right _) (facUp f _ l u h)
theorem facFall (f:Nat):Factor f (fall f):=fun _ _ l u h=>commuteAdd (.one_right _) (facDown f _ l u h)
theorem facInv (f:Nat):Factor f (invertBit f):=fun _ _ _ u _=>u
theorem facPhase (f:Nat):Factor f (phaseBit f):=fun _ _ l _ _=>((Commute.one_right _).sub_right l).sub_right l
theorem facHit (f:Nat):Factor f (hit f):=fun _ _ _ _ h=>h
def zeta (f q i:Nat):Op:=along (i*q) q (rise f)
def zetaD (f q i:Nat):Op:=along (i*q) q (fall f)
def complement (f q i:Nat):Op:=along (i*q) q (invertBit f)
theorem complementInv (hf:1≤f) (q i:Nat):complement f q i*complement f q i=1:=by
  unfold complement
  rw [alongTimes hf (facInv f) (facInv f)]
  exact (alongCongr _ _ (y:=fun _=>1) (fun _=>flipInv _)).trans (alongOne _ _)

theorem invertUp (f i:Nat):invertBit f i*up f i*invertBit f i=downHit f i:=by
  have h:Commute (Match.flip (flag f i)) (hit f i):=(flipFlip ..).mul_right (flipLow ..)
  unfold up downHit invertBit
  rw [←mul_assoc,flipLamp,mul_assoc,←h.eq,←mul_assoc,mul_assoc (void ..),flipInv,mul_one]
  rfl

theorem invertRise (f i:Nat):invertBit f i*rise f i*invertBit f i=fall f i:=by
  rw [rise,fall,left_distrib,mul_one,right_distrib,invertUp]
  exact congrArg (·+_) (flipInv _)

theorem flipZeta (hf:1≤f) (q i:Nat):complement f q i*zeta f q i*complement f q i=zetaD f q i:=by
  unfold complement zeta zetaD
  rw [alongTimes hf (facInv f) (facRise f),alongTimes hf ((facInv f).times (facRise f)) (facInv f)]
  exact alongCongr _ _ (invertRise f)

theorem phaseValue (g:Nat→Nat) (n t:Nat) (v:Line):
    across (fun i=>refl (g i)) n v t=
    (-1:σ.K)^Bill.total (fun i=>if t.testBit (g i) then 1 else 0) n * v t:=by
  induction n with
  | zero=>rw [across,Op.one_apply,(show ∀f, Bill.total f 0=0 from fun _=>rfl),pow_zero,one_mul]
  | succ n ih=>
    rw [across,Op.mul_apply,refl,void,Op.sub_apply,Op.sub_apply,Op.one_apply,Pi.sub_apply,Pi.sub_apply,
      lamp,diag_apply,lit,ih,(show ∀f,Bill.total f (n+1)=Bill.total f n+f n from fun _=>rfl)]
    cases t.testBit (g n)
    · simp [zero_mul,opZero]
    simp [one_mul,diagonal,sub_eq_add_neg,plus_zero,neg_mul,pow_succ,mul_neg,mul_one]

theorem phaseAlong (f q i:Nat):along (i*q) q (phaseBit f)=parityLow f q i:=
  Op.point fun v t=>phaseValue (fun j=>flag f (i*q+j)) q t v
end

section
variable [σ:Venue]
/- Exponential of a commuting sum of square-zero directions, with
   exact scalar coefficients. -/
theorem termNil (X:Op)(j:Nat)(e:X^j=0):term X j=0:=by
  rw [term,e]
  exact Op.point fun f t=>mul_zero _

private theorem insertPow {X Y:Op}(h:Commute X Y)(nil:Y*Y=0)(j:Nat):
    (X+Y)^(j+1)=X^(j+1)+(Nat.cast j+1:σ.K) • (Y*X^j):=by
  induction j with
  |zero=>rw [pow_succ,pow_succ,pow_zero,pow_zero,one_mul,one_mul,mul_one,natCast_zero,plus_zero,Op.smul_one]
  |succ j ih=>
    have s (d:Nat):X^d*Y=Y*X^d:=by
      induction d with
      |zero=>rw [pow_zero,mul_one,one_mul]
      |succ d g=>rw [pow_succ,mul_assoc,h.eq,←mul_assoc,g,mul_assoc]
    rw [pow_succ (X+Y) (j+1),ih,right_distrib,left_distrib,left_distrib,
        Op.smul_mul,Op.smul_mul,mul_assoc Y (X^j) Y,s j,←mul_assoc Y Y,nil,zero_mul,
        show (Nat.cast j+1:σ.K) • (0:Op)=0 from Op.point fun _ _=>mul_zero _,
        add_zero,s (j+1),mul_assoc Y (X^j) X,←pow_succ,←pow_succ,
        natCast_succ,Op.add_smul,Op.smul_one,add_assoc,add_comm (Y*_)]
    simp only [Op.add_smul,Op.smul_one]

theorem insertTerm [Venue.Char0] {X Y:Op}(h:Commute X Y)(nil:Y*Y=0)(j:Nat):
    term (X+Y) (j+1)=term X (j+1)+Y*term X j:=by
  simp only [term,insertPow h nil]
  rw [show ∀(z:σ.K)(A B:Op), z • (A+B)=z • A+z • B from
    fun _ _ _=>Op.point fun _ _=>left_distrib ..,←Op.smul_mul_smul,Op.mul_smul,
    ShortMark.extendScale,Nat.zero_add,mul_assoc,inv_mul_cancel (den j),mul_one]
theorem products [Venue.Char0] {x:Nat→Op}
    (nil:∀j,x j*x j=0) (comm:∀j l,j≠l→Commute (x j) (x l)) (q:Nat):
    (S x q)^(q+1)=0 ∧ part (S x q) 0 (q+1)=across (fun i=>1+x i) q:=by
  induction q with
  |zero=>
    rw [Venue.start,pow_succ,pow_zero,one_mul,part,Venue.next,Venue.start,plus_zero,termZero]
    exact ⟨rfl,rfl⟩
  |succ q ih=>
    have e:Commute (S x q) (x q):=(Commute.sum_right _ _ _ (fun j h=>comm _ _ (by omega))).symm
    rw [Venue.next,across,insertPow e (nil q),pow_succ (S x q) (q+1),ih.1,zero_mul,mul_zero,
      show (Nat.cast (q+1)+1:σ.K) • (0:Op)=0 from Op.point fun _ _=>mul_zero _,add_zero]
    refine ⟨rfl,?_⟩
    rw [partNext,termZero,←ih.2,right_distrib,one_mul]
    have m:part (S x q+x q) (0+1) (q+1)=part (S x q) 1 (q+1)+x q*part (S x q) 0 (q+1):=by
      unfold part
      rw [S_lmul,←S_add]
      refine S_congr fun j _=>?_
      simp only [Nat.zero_add,Nat.add_comm 1 j,insertTerm e (nil q)]
    have z:part (S x q) 1 (q+1)=part (S x q) 1 q:=by
      rw [part,Venue.next,Nat.add_comm 1 q,termNil _ _ ih.1,add_zero]
      rfl
    rw [m,z,←add_assoc]
    have p:=partNext (S x q) 0 q
    rw [termZero,Nat.zero_add] at p
    rw [←p]

theorem zetaExp [Venue.Char0] {f:Nat} (hf:1≤f) (q i:Nat):
    part (sector f q i) 0 (q+1)=zeta f q i:=by
  have u (j:Nat):up f j*up f j=0:=by
    rw [up,←mul_assoc,(raising (hitLamp hf j)).2,zero_mul]
  exact (products (x:=fun j=>up f (i*q+j)) (fun _=>u _) (fun _ _ e=>
    Site.separate hf (by omega) (facUp f _) (facUp f _)) q).2

end

section
variable [σ:Venue] [Venue.Char0] {f:Nat}
/- The direct flag identity avoids enumeration over incidences.
   The same calculation gives the three-shear return. -/
theorem comboInv (hf:1≤f) (q i:Nat):combo f q i*combo f q i=1:=by
  change along (i*q) q (hit f)*along (i*q) q (hit f)=1
  rw [alongTimes hf (facHit f) (facHit f)]
  exact (alongCongr _ _ (hitInv f)).trans (alongOne _ _)

theorem zetaCombo (hf:1≤f) (q i:Nat):
    zeta f q i*parityLow f q i*zetaD f q i=combo f q i*zeta f q i:=by
  unfold zeta zetaD
  rw [←phaseAlong,alongTimes hf (facRise f) (facPhase f),
    alongTimes hf ((facRise f).times (facPhase f)) (facFall f)]
  exact (alongCongr _ _ (x:=fun j=>rise f j*phaseBit f j*fall f j)
    (y:=fun j=>hit f j*rise f j) (fun j=>
      (bitLaw (hitLamp hf j) (hitInv f j)).1)).trans
        (alongTimes hf (facHit f) (facRise f) _ _).symm

theorem comboZeta (hf:1≤f) (q i:Nat):
    combo f q i*zeta f q i*parityLow f q i*zetaD f q i=zeta f q i:=by
  rw [mul_assoc,mul_assoc,←mul_assoc (zeta ..),zetaCombo hf,←mul_assoc,comboInv hf,one_mul]

theorem zetaCancel (hf:1≤f) (q i:Nat):
    zeta f q i*parityLow f q i*zeta f q i=parityLow f q i:=by
  unfold zeta
  rw [←phaseAlong,alongTimes hf (facRise f) (facPhase f),
    alongTimes hf ((facRise f).times (facPhase f)) (facRise f)]
  exact alongCongr _ _ fun j=>(bitLaw (hitLamp hf j) (hitInv f j)).2

omit [Venue.Char0] in
theorem phaseInv (f q i:Nat):parityLow f q i*parityLow f q i=1:=by
  refine Op.point fun v t=>?_
  rw [parityLow,Op.mul_apply,diag_apply,diag_apply,←mul_assoc,←mul_pow,
    mul_neg,neg_mul,mul_one,opp,one_pow,one_mul,Op.one_apply]

def middle (f q i:Nat):Op:=parityLow f q i*zetaD f q i*parityLow f q i
def garnish (f q i:Nat):Op:=parityLow f q i*complement f q i
def chunksOp (f q i:Nat):Op:=across (fun j=>low f (2*f*(i*q+j))) q

theorem triple (hf:1≤f) (q i:Nat):
    zeta f q i*middle f q i*zeta f q i=combo f q i*parityLow f q i:=by
  rw [middle,←mul_assoc,←mul_assoc,zetaCombo hf,mul_assoc,mul_assoc,←mul_assoc (zeta ..),zetaCancel hf]

omit [Venue.Char0] in
theorem unmask (hf:1≤f) (q i:Nat):complement f q i*combo f q i=chunksOp f q i:=by
  change along (i*q) q (invertBit f)*along (i*q) q (hit f)=along (i*q) q (fun j=>low f (2*f*j))
  rw [alongTimes hf (facInv f) (facHit f)]
  refine alongCongr _ _ fun j=>?_
  unfold hit invertBit flag
  rw [←mul_assoc,flipInv,one_mul]

omit [Venue.Char0] in
theorem fused (hf:1≤f) (q i:Nat):combo f q i=complement f q i*chunksOp f q i:=by
  rw [←unmask hf,←mul_assoc,complementInv hf,one_mul]

theorem finishTriple (hf:1≤f) (q i:Nat):
    zeta f q i*middle f q i*zeta f q i*garnish f q i=chunksOp f q i:=by
  have c:Commute (complement f q i) (chunksOp f q i):=
    acrossComm fun _ _=>(acrossComm fun _ _=>(flipLow ..).symm).symm
  rw [triple hf,garnish,mul_assoc,←mul_assoc (parityLow ..),phaseInv,one_mul,
    fused hf,c.eq,mul_assoc,complementInv hf,mul_one]
end

end

section
open Shear WeightedAdjacency
noncomputable section
variable {f q i j n h:Nat}
section
theorem uniqueFlag (hf:1≤f) {a b:Nat} (ne:a≠b):flag f a≠flag f b:=by
  have:=Match.block_gap ne f
  unfold flag
  omega

def bitN (x a:Nat):Nat:=if x.testBit a then 1 else 0

theorem replaceTotal {n r:Nat} (f g:Nat→Nat) (hr:r<n) (same:∀i,i≠r→f i=g i):
    Bill.total f n+g r=Bill.total g n+f r:=by
  let d (a:Nat) (i:Nat):=if i=r then a else 0
  have one (a:Nat):Bill.total (d a) n=a:=by
    rw [Bill.total,Ranges.pick hr];exact ite_eq_left rfl
    exact fun _ _ h=>ite_eq_right h
  rw [←one (g r),←one (f r),←Bill.add_total,←Bill.add_total]
  refine Bill.congr_total fun i _=>?_
  by_cases h:i=r
  · subst i; simp [d,Nat.add_comm]
  simp [d,h,same i h]

theorem massFlip (hf:1≤f) (hj:j<q) (x:Nat) (i:Nat):
    let a:=flag f (i*q+j)
    mass f q i (flip x a)+bitN x a=mass f q i x+bitN (flip x a) a:=by
  let b l:=flag f (i*q+l)
  let y:=flip x (b j)
  apply replaceTotal (fun l=>bitN y (b l)) (fun l=>bitN x (b l)) hj
  intro l ne
  rw [bitN,bitN,same_bit x (uniqueFlag hf (by omega: i*q+j≠i*q+l))]

variable [σ:Venue]
namespace Slot
def testMass (f q i n:Nat) (w:Nat→σ.K):Op:=
  diag fun x=>w (Bill.total (fun j=>if x.testBit (flag f (i*q+j)) then 1 else 0) n)
theorem testStep (f q i n:Nat) (w:Nat→σ.K):
    testMass f q i (n+1) w=
    (1-lamp (flag f (i*q+n)))*testMass f q i n w +
    lamp (flag f (i*q+n))*testMass f q i n (fun j=>w (j+1)):=by
  refine Op.point fun x t=>?_
  simp only [testMass,lamp,Op.add_apply,Op.mul_apply,Op.sub_apply,Op.one_apply,diag_apply,lit,
    Pi.add_apply,Pi.sub_apply,show ∀v,Bill.total v (n+1)=Bill.total v n+v n from fun _=>rfl]
  cases t.testBit (flag f (i*q+n)) <;>
    simp [zero_mul,one_mul,diagonal,opZero,plus_zero,add_zero]
theorem tests {H:Op} (g:∀j<q,Commute H (lamp (flag f (i*q+j)))) (l:n≤q) (w:Nat→σ.K):Commute H (testMass f q i n w):=by
  induction n generalizing w with
  | zero=>
    have e:testMass f q i 0 w=w 0 • (1:Op):=Op.point fun _ _=>rfl
    rw [e,Commute,Op.smul_mul,Op.mul_smul,mul_one,one_mul]
  | succ n ih=>
    rw [testStep]
    have lamp0:=g n l
    exact commuteAdd (((Commute.one_right _).sub_right lamp0).mul_right (ih (by omega) w))
      (lamp0.mul_right (ih (by omega) _))

end Slot

theorem ballLow (hf:1≤f) (q i s j:Nat):
    Commute (ball f q i s) (low f (2*f*j)):=
  (Slot.tests (f:=f) (i:=i) (fun _ _=>(flagLow hf _ j).symm) (Nat.le_refl q)
    (fun t=>if decide (t≤s) then 1 else 0)).symm

/- Open balls include the empty projection at zero. The same shift
   therefore handles the two end faces as well as the interior. -/
def clip (f q i s:Nat):Op:=diag (fun x=>if mass f q i x<s then 1 else 0)
theorem clipZero (f q i:Nat):clip f q i 0=0:=by
  refine Op.point fun v x=>?_
  simp [clip,diag_apply,zero_mul]
theorem clipNext (f q i s:Nat):clip f q i (s+1)=ball f q i s:=by
  simp only [clip,ball,keepBall,Nat.lt_succ_iff,decide_eq_true_eq]

theorem shiftPair (hf:1≤f) (q i s:Nat):
    clip f q i (s+1)*sector f q i=sector f q i*clip f q i s ∧
    downSector f q i*clip f q i (s+1)=clip f q i s*downSector f q i:=by
  let P:=clip f q i
  have quiet (j n:Nat):Commute (P n) (low f (2*f*j)):=by
    cases n with
    | zero=>rw [show P 0=0 from clipZero ..,Commute,zero_mul,mul_zero]
    | succ n=>rw [show P (n+1)=_ from clipNext ..];exact ballLow hf ..
  have step (j:Nat) (hj:j<q):
      P (s+1)*up f (i*q+j)=up f (i*q+j)*P s ∧
      downHit f (i*q+j)*P (s+1)=P s*downHit f (i*q+j):=by
    let a:=flag f (i*q+j)
    let X:=Match.flip a
    let L:=lamp a
    let Y:=low f (2*f*(i*q+j))
    have eq:downHit f (i*q+j)=X*L*Y:=by
      change void a*(X*Y)=_
      rw [←mul_assoc,←flipLamp]
    change P (s+1)*(L*(X*Y))=L*(X*Y)*P s ∧ _
    rw [eq,←mul_assoc L X Y,mul_assoc (L*X),mul_assoc (X*L),
        ←(quiet (i*q+j) s).eq,←(quiet (i*q+j) (s+1)).eq]
    simp only [←mul_assoc]
    constructor <;>apply congrArg (fun z=>z*Y) <;> refine Op.point fun v x=>?_
    all_goals
      have z:mass f q i (flip x a)+bitN x a=mass f q i x+bitN (flip x a) a:=massFlip hf hj x i
      have d:(flip x a).testBit a= !x.testBit a:=by simp [WeightedAdjacency.flip]
      simp only [P,L,X,clip,lamp,lit,Match.flip,pull,Op.mul_apply,diag_apply,d]
      cases h:x.testBit a <;>simp [bitN,d,h] at z <;>
        simp [z,one_mul,zero_mul,mul_zero]
    simp only [←z,Nat.succ_lt_succ_iff]
  rw [sector,downSector,S_lmul,S_mul,S_mul,S_lmul]
  exact ⟨S_congr (fun j hj=>(step j hj).1),S_congr (fun j hj=>(step j hj).2)⟩

theorem moveU (hf:1≤f)(q i s:Nat):
    ball f q i (s+1)*sector f q i=sector f q i*ball f q i s:=by
  simpa only [clipNext] using (shiftPair hf q i (s+1)).1

theorem moveV (hf:1≤f)(q i s:Nat):
    ball f q i s*downSector f q i=downSector f q i*ball f q i (s+1):=by
  simpa only [clipNext] using (shiftPair hf q i (s+1)).2.symm

theorem nestP (f q i a b:Nat)(p:a≤b):
    ball f q i a*ball f q i b=ball f q i a ∧ ball f q i b*ball f q i a=ball f q i a:=by
  constructor <;> refine Op.point fun u x=>?_
  all_goals
    by_cases e:mass f q i x≤a
    · simp [ball,keepBall,diag_apply,e,Nat.le_trans e p,one_mul]
    simp [ball,keepBall,diag_apply,e,zero_mul,mul_zero]

theorem vanishing (hf:1≤f)(q i:Nat) {s d:Nat} (le:s<d):
    ball f q i s*term (sector f q i) d=0 ∧ term (downSector f q i) d*ball f q i s=0:=by
  have u:=moveUp (fun n=>(shiftPair hf q i n).1) 0 d
  have v:=moveDown (fun n=>(shiftPair hf q i n).2.symm) 0 d
  rw [show 0+d=d-1+1 by omega,clipZero,clipNext,mul_zero] at u
  rw [show 0+d=d-1+1 by omega,clipZero,clipNext,zero_mul] at v
  obtain ⟨p,r⟩:=nestP f q i s (d-1) (by omega)
  rw [←p,mul_assoc,←u,mul_zero,p,←r,←mul_assoc,←v,zero_mul]
  exact ⟨rfl,rfl⟩

theorem partSplit (U:Op) {t q:Nat} (e:t≤q+1):
    part U 0 (q+1)=part U 0 t+part U t (q+1-t):=by
  unfold part
  simp only [Nat.zero_add]
  exact (congrArg (S (term U)) (Nat.add_sub_of_le e).symm).trans (Venue.cat ..)

theorem tailL (hf:1≤f) {s t:Nat} (e:s+t≤q) (i:Nat):
    term (sector f q i) t*horner (ball f q i s) (sector f q i) (t+s) s =
      ball f q i (s+t)*part (sector f q i) t (q+1-t):=by
  rw [tailUp (moveU hf q i) (fun j=>(nestP f q i j _ (Nat.le_succ _)).1)]
  rw [part,part,S_lmul,S_lmul]
  symm
  refine Eq.trans ?_ (S_prefix _ (show s+1≤q+1-t by omega))
  refine S_congr fun j _=>?_
  split
  · rfl
  exact (vanishing hf q i (by omega)).1

theorem tailR (hf:1≤f) {s t:Nat} (e:s+t≤q) (i:Nat):
    horner (ball f q i s) (downSector f q i) (t+s) s * term (downSector f q i) t =
      part (downSector f q i) t (q+1-t)*ball f q i (s+t):=by
  rw [tailDown (moveV hf q i) (fun j=>(nestP f q i j _ (Nat.le_succ _)).2)]
  rw [part,part,S_mul,S_mul]
  symm
  refine Eq.trans ?_ (S_prefix _ (show s+1≤q+1-t by omega))
  refine S_congr fun j _=>?_
  split
  · rfl
  exact (vanishing hf q i (by omega)).2
end

end
end

section
open Bench Ty
noncomputable section
variable [σ:Venue] {f q a m i j n:Nat} {X Y:Nat→Op} {H:Op}
def Guard (f q i:Nat) (H:Op):Prop:=
  ∀r<q,∀{A:Op},Site f (i*q+r) A→Commute H A
def Slot (f q:Nat) (X:Nat→Op):Prop:=
  ∀i,∀{H:Op},Guard f q i H→Commute H (X i)

namespace Slot
theorem localAt (x:Slot f q X) (hf:1≤f) (fit:2*f*(m*q)≤a):Local a m X:=by
  intro i hi j hj
  have u {r:Nat} (h:r<q):i*q+r<m*q:=by
    have:=Nat.mul_le_mul_right q hi;rw [Nat.succ_mul] at this;omega
  have l {r:Nat} (h:r<q):flag f (i*q+r)<j:=by
    have:=Nat.le_trans (Tree.block_fit (u h)) fit;unfold flag;omega
  constructor
  · refine (x _ (fun r h A site=>site (lampLamp ..)
      (lampFlip (Nat.ne_of_gt (l h))) ?_)).symm
    have e:=exteriorHit hf (u h) fit (j-a)
    rw [Nat.add_sub_of_le hj] at e
    exact e
  exact (x _ (fun r h _ site=>site (lampFlip (Nat.ne_of_lt (l h))).symm
    (flipFlip ..) ((flipFlip ..).mul_right (flipLow ..)))).symm

theorem apart (x:Slot f q X) (y:Slot f q Y) (hf:1≤f):Apart m X Y:=by
  intro i _ j _ ne
  apply y
  intro r hr A t
  apply Commute.symm
  apply x
  intro u hu B v
  refine Site.separate hf ?_ t v
  rcases Nat.lt_or_gt_of_ne ne with h|h
  · have z:=Nat.mul_le_mul_right q h;rw [Nat.succ_mul] at z;omega
  have z:=Nat.mul_le_mul_right q h;rw [Nat.succ_mul] at z;omega

theorem mul (x:Slot f q X) (y:Slot f q Y):Slot f q (fun i=>X i*Y i):=
  fun i _ h=>(x i h).mul_right (y i h)
theorem add (x:Slot f q X) (y:Slot f q Y):Slot f q (fun i=>X i+Y i):=
  fun i _ h=>commuteAdd (x i h) (y i h)
theorem scale (x:Slot f q X) (c:σ.K):Slot f q (fun i=>c • X i):=by
  intro i H h
  rw [Commute,Op.smul_mul,Op.mul_smul,(x i h).eq]
theorem pow (x:Slot f q X) (n:Nat):Slot f q (fun i=>X i^n):=by
  induction n with
  | zero=>intro i H h;dsimp only;rw [pow_zero];exact .one_right _
  | succ n ih=>simp only [pow_succ];exact ih.mul x

theorem sequence (z:Factor f X) (q:Nat):Slot f q (fun i=>along (i*q) q X):=
  fun _ _ h=>acrossComm fun _ l=>h _ l (z _)
theorem series (z:Factor f X) (q:Nat):Slot f q (fun i=>S (fun r=>X (i*q+r)) q):=
  fun _ _ h=>Commute.sum_right _ _ _ fun _ l=>h _ l (z _)

theorem sector (f q:Nat):Slot f q (fun i=>Mark204.sector f q i):=
  series (facUp f) q
theorem down (f q:Nat):Slot f q (fun i=>downSector f q i):=
  series (facDown f) q

theorem layer (f q t:Nat):Slot f q (fun i=>ShortMark.scale 0 t • (Mark204.sector f q i)^t):=
  ((sector f q).pow t).scale _

theorem zeta (f q:Nat):Slot f q (fun i=>Mark204.zeta f q i):=sequence (facRise f) q
theorem zetaD (f q:Nat):Slot f q (fun i=>Mark204.zetaD f q i):=sequence (facFall f) q
theorem complement (f q:Nat):Slot f q (fun i=>Mark204.complement f q i):=sequence (facInv f) q
theorem parity (f q:Nat):Slot f q (fun i=>parityLow f q i):=by
  simp only [←phaseAlong]
  exact sequence (facPhase f) q
theorem chunk (f q:Nat):Slot f q (fun i=>across (fun j=>low f (2*f*(i*q+j))) q):=by
  refine sequence (X:=fun i=>low f (2*f*i)) ?_ q
  intro i
  have e:Site f i (Match.flip (flag f i)*hit f i):=fun _ u h=>u.mul_right h
  change Site f i (Match.flip (flag f i)*(Match.flip (flag f i)*low f (2*f*i))) at e
  rw [←mul_assoc,flipInv,one_mul] at e
  exact @e

theorem ball (f q r:Nat):Slot f q (fun i=>Mark204.ball f q i r):=by
  intro i H g
  exact tests (fun _ h=>g _ h (fun l _ _=>l)) (Nat.le_refl q) (fun t=>if decide (t≤r) then 1 else 0)

theorem poly (x:Slot f q X) (y:Slot f q Y) (c n:Nat):
    Slot f q (fun i=>horner (X i) (Y i) c n):=by
  induction n with
  | zero=>exact x
  | succ n ih=>exact x.add (((x.mul y).mul ih).scale _)

theorem tail (f q c t:Nat):Slot f q (fun i=>Mark204.tail f q i c t):=
  (ball f q (c-t)).poly (sector f q) c (c-t)
theorem downTail (f q c t:Nat):
    Slot f q (fun i=>horner (Mark204.ball f q i (c-t)) (downSector f q i) c (c-t)):=
  (ball f q (c-t)).poly (down f q) c (c-t)

end Slot
end
end

section
open Bench Ty Shear
noncomputable section
universe u
variable [σ:Venue] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k n a j:ι→Nat} {r:ι→Nat→Nat}
/- A staggered flag list is tabulated once. Its simultaneous toggle costs
   one pass, even when the list itself is much longer than the degree. -/
theorem acrossFlip (g:Nat→Nat) {n s:Nat} (h:n≤s) (x:Line) (t:Nat):
    across (fun i=>Match.flip (g i)) n x t=
      x (t ^^^ Hinge.comb (2^s-1) (fun i=>2^g i) n):=by
  induction n generalizing t with
  | zero=>simp [across,Hinge.comb]
  | succ n ih=>
    change across _ n x (t ^^^ 2^g n)=_
    rw [ih (by omega),Hinge.comb,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega:n<s),ite_eq_left rfl,
      Nat.xor_assoc,Nat.xor_comm (2^g n)]

theorem maskFlip (g:SpinBlock.Ready (antimix mode bank head) k)
    (hn:(antimix mode bank head).FreeWord n)
    (bound:∀i,n i≤k i)
    (hr:((antimix mode bank head).scan n).FreeWord (fun i=>r i.i i.j))
    (ok:∀i j,j<n i→r i j<k i):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>across (fun j=>Match.flip (r i j)) (n i)) (fun i=>2^k i) 0:=by
  let b:=antimix mode bank head
  have q:Shear.Ready b k (fun _=>0):=⟨g,fun _=>Nat.zero_le _,.wc 0⟩
  let W i j:=2^r i j
  let z i:=Hinge.comb (2^n i-1) (W i) (n i)
  have lim i j (h:j<n i):W i j<2^k i:=Nat.pow_lt_pow_right (by decide) (ok i j h)
  have cap i:z i<2^k i:=Hinge.combL (lim i) _
  have powers:=(g.transfer (FreeReads.scan b n)).power hr (fun i=>Nat.le_of_lt (ok _ _ i.hj))
  have t:=q.comb (W:=W) hn ((g.power hn bound).sub (.wc 1)) bound lim (powers.grain _).dry
  obtain ⟨d,paid⟩:=t
  have setup:b.Moves (fun i=>2^k i) w z:=by
    have c:=roomCost (n:=fun _=>0) (k:=k) d (fun _=>Nat.zero_le _)
    simp only [Nat.zero_add,Nat.one_mul] at c
    exact Can.weaken paid c
  let H i: (p hdr w).Cell := (head i,z i)
  let c:=antimix mode bank H
  let E:=FreeReads.scan c (fun i=>2^k i)
  let G:=E.next (FreeReads.extend (t:=w) b z)
  have j:(c.scan (fun i=>2^k i)).FreeWord During.j:=⟨Can.second,g.hw.during⟩
  have hz:c.FreeWord z:=⟨Can.second,g.hw.mono fun i=>Nat.le_of_lt (cap i)⟩
  have read:=(q.link G).xor j (hz.transfer E) (fun i=>i.hj) (fun i=>cap i.i)
  have x:=PathPaid.Turn.toE (cl:=cl) (head:=H) (mode:=mode) (bank:=bank)
    (A:=fun i=>pull (fun t=>t ^^^ z i)) g.hw
    (.pull (pos:=fun i t=>t ^^^ z i) read (fun i _ h=>Nat.xor_lt_two_pow h (cap i)))
  exact CubeReturn.sameTape (A:=fun i=>pull (fun t=>t ^^^ z i)) ((x.header (head:=head) (Can.id.pair setup)).weaken (Dom.two _)
    (fun _=>Nat.le_refl _)) (fun i y t _=>(acrossFlip (r i) (Nat.le_refl (n i)) y t).symm)

theorem phaseProduct (r:Nat→Nat) (n t:Nat):
    P (fun j=>sign (r j) t) n=
      (-1:σ.K)^Bill.total (fun i=>if t.testBit (r i) then 1 else 0) n:=by
  induction n with
  | zero=>rw [show Bill.total _ 0=0 from rfl,pow_zero];rfl
  | succ n ih=>
    rw [times,ih,(show ∀g,Bill.total g (n+1)=Bill.total g n+g n from fun _=>rfl),sign]
    cases t.testBit (r n) <;>simp [pow_succ,mul_one]

theorem lampPaid (g:SpinBlock.Ready (antimix mode bank head) k)
    (hj:(antimix mode bank head).FreeWord j) (fit:∀i,j i<k i):
    Executes mode cl bank (fun i=>2^k i) head (fun i=>lamp (j i)) (fun i=>2^k i) 0:=by
  let b:=antimix mode bank head
  let e:=FreeReads.scan b (fun i=>2^k i)
  have a:(b.scan (fun i=>2^k i)).FreeWord During.j:=⟨Can.second,g.hw.during⟩
  have u:=litNow (g.transfer e) a (hj.transfer e) (fun i=>Nat.le_of_lt (fit _))
  exact PathPaid.Turn.toE g.hw (.route (pos:=fun _=>id) (gain:=fun i=>lit (j i))
    (Can.second.pair u) (fun _ _ h=>h))

theorem voidPaid (g:SpinBlock.Ready (antimix mode bank head) k)
    (hj:(antimix mode bank head).FreeWord j) (fit:∀i,j i<k i):
    Executes mode cl bank (fun i=>2^k i) head (fun i=>void (j i)) (fun i=>2^k i) 0:=by
  have o:Executes mode cl bank (fun i=>2^k i) head (fun _=>1) (fun i=>2^k i) 0:=
    PathPaid.Turn.toE g.hw .skip
  exact (PathPaid.diff g.hw o (lampPaid g hj fit)).weaken ⟨3,fun _=>by dsimp;omega⟩
    (fun _=>Nat.le_refl _)

theorem gammaPaid (g:SpinBlock.Ready (antimix mode bank head) k)
    (ha:(antimix mode bank head).FreeWord a) (hj:(antimix mode bank head).FreeWord j)
    (fit:∀i,a i+j i<k i):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>JordanWigner.generator (a i) (j i)) (fun i=>2^k i) 0:=by
  let b:=antimix mode bank head
  let e:=FreeReads.scan b (fun i=>2^k i)
  have l:(b.scan (fun i=>2^k i)).FreeWord During.j:=⟨Can.second,g.hw.during⟩
  have s:=(g.transfer e).phase (l.div ((g.power ha fun i=>by have:=fit i;omega).transfer e))
    (hj.transfer e) (fun i=>by have:=fit i.i;omega)
  have h:Executes mode cl bank (fun i=>2^k i) head
      (fun i=>diag (fun t=>WeightedAdjacency.signed (t/2^a i) (j i))) (fun i=>2^k i) 0:=
    PathPaid.Turn.toE g.hw (.route (pos:=fun _=>id)
      (gain:=fun i t=>WeightedAdjacency.signed (t/2^a i) (j i)) (Can.second.pair s) (fun _ _ y=>y))
  exact (Bare.chain h (GrayBank.flip_paid g (ha.add hj) fit)).weaken (Dom.two _) (fun _=>Nat.le_refl _)
end
end

section
open Bench Ty ShortMark
noncomputable section
section
variable [σ:Venue] {m a i j:Nat} {x y:Nat→Op} {A B:Op}
/- A two-state occupied return. The Jordan-Wigner bank is used once
   at the end of the sweep. -/
theorem lowerMark (i:Nat):lower i*mark i=void i:=(returnPair (flipLamp i) (flipInv i)).2
theorem markLower (i:Nat):mark i*lower i=lamp i:=(returnPair (flipLamp i) (flipInv i)).1

theorem voidMark (i:Nat):void i*mark i=0 ∧ mark i*void i=mark i:=by
  rw [void,Op.sub_mul,Op.mul_sub,(lampMark _).1,(lampMark _).2,one_mul,mul_one,diagonal,
    opZero]
  exact ⟨rfl,rfl⟩

theorem pairComm (ne:i≠j):Commute (mark i) (lamp j) ∧ Commute (mark i) (Match.flip j):=
  ⟨(lampLamp ..).mul_left (lampFlip ne.symm).symm,
    (lampFlip ne).mul_left (flipFlip ..)⟩

theorem gammaWord (a j:Nat):
    JordanWigner.generator a j=across (fun r=>refl (a+r)) j*Match.flip (a+j):=by
  refine Op.point fun v t=>?_
  rw [JordanWigner.apply,Op.mul_apply,phaseValue,WeightedAdjacency.signed]
  simp only [Nat.testBit_div_two_pow,Nat.add_comm a];rfl

theorem commGamma {s:Nat} (h:∀j,s≤j→Commute A (lamp j) ∧ Commute A (Match.flip j)) (i:Nat):
    Commute A (JordanWigner.generator s i):=by
  rw [gammaWord]
  exact (acrossComm fun j _=>((Commute.one_right _).sub_right
    (h _ (Nat.le_add_right s j)).1).sub_right (h _ (Nat.le_add_right s j)).1).mul_right
      (h _ (Nat.le_add_right s i)).2

theorem underGamma (hi:i<m) (j:Nat):Commute (lamp (a+i)) (JordanWigner.generator (a+m) j) ∧
    Commute (Match.flip (a+i)) (JordanWigner.generator (a+m) j):=
  ⟨commGamma (fun _ h=>⟨lampLamp ..,lampFlip (by omega)⟩) j,
   commGamma (fun _ h=>⟨(lampFlip (by omega)).symm,flipFlip ..⟩) j⟩

end

section
universe u
variable [σ:Venue] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {N W F G U m a k:ι→Nat} {x:ι→Nat→Op} {A B:ι→Op}
/- Common work envelope for a finite program. Composition preserves that
   envelope via Dom with explicit constant factors. The recursive fee is
   an exact pointwise bound at each composition. -/
structure Budget (mode:Bool) (cl:Paint) (bank:Bank port ι) (N:ι→Nat)
    {hdr:Ty} (head:ι→hdr.Cell) (W:ι→Nat):Prop where
  hw:Small bank.B N
  fit:∀i,N i≤W i

def Budget.Paid (_:Budget mode cl bank N head W) (A:ι→Op) (F:ι→Nat):Prop:=
  Executes mode cl bank N head A W F

namespace Budget
variable {b:Budget mode cl bank N head W}

theorem take (b:Budget mode cl bank N head W)
    (h:Executes mode cl bank N head A U F) (l:∀i,U i≤W i): b.Paid A F:=
  h.mono (fun t=>l t.1) fun _=>Nat.le_refl _

theorem flat (b:Budget mode cl bank N head W)
    (h:Executes mode cl bank N head A N 0):b.Paid A 0:=b.take h b.fit

theorem Paid.program (p:b.Paid A F):Executes mode cl bank N head A W F:=p

theorem Paid.congr (p:b.Paid A F) (e:∀i,A i=B i):b.Paid B F:=by rw [←funext e];exact p

theorem Paid.fee (p:b.Paid A F) (e:∀i,F i≤G i):b.Paid A G:=
  p.program.mono (fun _=>Nat.le_refl _) (fun i=>e i.1)

theorem Paid.chain (p:b.Paid A F) (q:b.Paid B G):
    b.Paid (fun i=>A i*B i) (fun i=>G i+F i):=
  (Bare.chain p.program q.program).weaken (Dom.two _) (fun _=>Nat.le_refl _)

theorem Paid.joint (p:b.Paid A F) (q:b.Paid B G):
    b.Paid (fun i=>A i+B i) (fun i=>F i+G i):=
  (PathPaid.plus b.hw p.program q.program).weaken
    ⟨3,fun t=>by have:=b.fit t.1;dsimp;omega⟩ (fun _=>Nat.le_refl _)

theorem Paid.bracket (p:b.Paid A F) (q:b.Paid B G):
    b.Paid (fun i=>Path.ad (A i) (B i)) (fun i=>2*F i+2*G i):=
  (CubeReturn.adPaid b.hw p.program q.program).weaken
    ⟨5,fun t=>by have:=b.fit t.1;dsimp;omega⟩ (fun _=>Nat.le_refl _)

theorem Paid.wrap (p:b.Paid A 0) (q:b.Paid B G):b.Paid (fun i=>A i*B i*A i) G:=
  ((p.chain q).chain p).fee (fun _=>by simp)

theorem Paid.half [Venue.Char0] (p:b.Paid A F):
    b.Paid (fun i=>(2:σ.K)⁻¹ • A i) F:=by
  exact (PathPaid.scale b.hw p.program halfM).weaken
    ⟨2,fun t=>by have:=b.fit t.1;dsimp;omega⟩ (fun _=>Nat.le_refl _)

theorem fold (b:Budget mode cl bank N head W) (hm:(antimix mode bank head).FreeWord m)
    (u:∀i,1≤U i) (w:∀i,N i≤U i) (l:∀i,m i*U i≤W i)
    (run:Executes mode cl (bank.comap (During.i (n:=m))) (fun t=>N t.i)
      (hdr:=p hdr Ty.w) (fun t=>(head t.i,t.j)) (fun t=>x t.i t.j) (fun t=>U t.i) 0):
    b.Paid (fun i=>S (x i) (m i)) 0:=by
  have p:=Label.dynamic_sum (F:=x) (W:=U) (Z:=0) b.hw hm run
  refine p.weaken ⟨4,?_⟩ (fun _=>by simp)
  rintro ⟨i,_⟩
  have y:=Nat.mul_le_mul_left (m i) (show U i+N i+1≤3*U i by have:=u i;have:=w i;omega)
  rw [Nat.mul_left_comm _ 3] at y
  dsimp
  have:=b.fit i;have:=l i;omega

end Budget
end

end
end

section
open Path (ad)
noncomputable section
variable [σ:Venue] {a m i j:Nat} {x y r s:Nat→Op} {A B:Op}
/- A single occupied bit suffices for each marked slot. The cheap
   factors enter through one projection, and the sandwich through a
   double commutator. -/
theorem adMatch (h:Apart m x y):ad (S x m) (S y m)=S (fun i=>ad (x i) (y i)) m:=by
  rw [ad,S_mul,S_lmul,←S_sub]
  refine S_congr fun i hi=>?_
  rw [S_lmul,S_mul,←S_sub,S_pick hi]
  · rfl
  intro j hj ne
  rw [(h i hi j hj ne.symm).eq,diagonal]

theorem Apart.combo (xr:∀i<m,∀j<m,Commute (x i) (s j))
    (yr:∀i<m,∀j<m,Commute (y i) (r j)) (sep:Apart m r s) (h:Apart m x y):
    Apart m (fun i=>r i*x i) (fun i=>s i*y i):=by
  intro i hi j hj ne
  exact ((sep i hi j hj ne).mul_right (yr j hj i hi).symm).mul_left
    ((xr i hi j hj).mul_right (h i hi j hj ne))

theorem Local.lit (h:Local a m x) (hi:i<m) (j:Nat):Commute (x i) (lamp (a+j)):=
  (h i hi _ (Nat.le_add_right a j)).1
theorem Local.vac (h:Local a m x) (hi:i<m) (j:Nat):Commute (x i) (void (a+j)):=
  (Commute.one_right _).sub_right (h.lit hi j)
theorem Local.raised (h:Local a m x) (hi:i<m) (j:Nat):Commute (x i) (mark (a+j)):=
  (h.lit hi j).mul_right (h i hi _ (Nat.le_add_right a j)).2
theorem Local.fallen (h:Local a m x) (hi:i<m) (j:Nat):Commute (x i) (lower (a+j)):=
  (h.vac hi j).mul_right (h i hi _ (Nat.le_add_right a j)).2

def tracks (m q f a:Nat) (hf:1≤f) (fit:2*f*(m*q)≤a):ShortMark.Slots m where
  x:=machine a f q
  mark:=fun i=>mark (a+i)
  u:=sector f q
  hit i hi:=by
    have g:=((Slot.sector f q).localAt hf fit).raised hi i
    rw [Path.ad,machine,mul_assoc,g.eq,←mul_assoc,(lampMark _).1,
      ←mul_assoc,(lampMark _).2,zero_mul,opZero]
  away i _ j hj e:=((lampLamp ..).mul_right (lampFlip (by omega))).mul_left
    (((Slot.sector f q).localAt hf fit).raised hj i)
  unchanged i hi j hj:=by
    have z:=Slot.sector f q
    refine ((z.localAt hf fit).lit hi j).symm.mul_left ?_
    by_cases e:j=i
    · rw [e];rfl
    exact z.apart z hf j hj i hi e

def pre (a m:Nat) (y:Nat→Op):Op:=S (fun i=>lamp (a+i)*y i) m
def post (a m:Nat) (y:Nat→Op):Op:=S (fun i=>void (a+i)*y i) m
def dipped (a m:Nat) (y:Nat→Op):Op:=S (fun i=>lower (a+i)*y i) m

theorem inkPost (hx:Local a m x) (hy:Local a m y) (sep:Apart m x y):
    ad (ink a m x) (post a m y)=ink a m (fun i=>x i*y i):=by
  have s:Apart m (fun i=>mark (a+i)) (fun i=>void (a+i)):=
    fun i _ j _ ne=>(Commute.one_right _).sub_right (pairComm (by omega:a+i≠a+j)).1
  rw [ink,post,adMatch (s.combo (fun _ hi j _=>hx.vac hi j) (fun _ hi j _=>hy.raised hi j) sep)]
  refine S_congr fun i hi=>?_
  rw [ad,exchange _ _ (hx.vac hi i),exchange _ _ (hy.raised hi i),
    (voidMark _).1,(voidMark _).2,zero_mul,opZero]

theorem preInk (hx:Local a m x) (hy:Local a m y) (sep:Apart m x y):
    ad (pre a m x) (ink a m y)=ink a m (fun i=>x i*y i):=by
  have s:Apart m (fun i=>lamp (a+i)) (fun i=>mark (a+i)):=
    fun i _ j _ ne=>(pairComm (by omega:a+j≠a+i)).1.symm
  rw [pre,ink,adMatch (s.combo (fun _ hi j _=>hx.raised hi j) (fun _ hi j _=>hy.lit hi j) sep)]
  refine S_congr fun i hi=>?_
  rw [ad,exchange _ _ (hx.raised hi i),exchange _ _ (hy.lit hi i),
    (lampMark _).1,(lampMark _).2,zero_mul,opZero]

open JordanWigner (generator)
open ShortMark (oddSum)
theorem Local.gUp (h:Local a m x) (i:Nat) (hi:i<m) (j:Nat):
    Commute (mark (a+i)*x i) (generator (a+m) j):=by
  have p:=underGamma (a:=a) hi j
  exact (p.1.mul_left p.2).mul_left (commGamma (fun l hl=>h i hi l (by omega)) j)

theorem Local.gDown (h:Local a m x) (i:Nat) (hi:i<m) (j:Nat):
    Commute (lower (a+i)*x i) (generator (a+m) j):=by
  have p:=underGamma (a:=a) hi j
  exact ((((Commute.one_right _).sub_right p.1.symm).symm).mul_left p.2).mul_left
    (commGamma (fun l hl=>h i hi l (by omega)) j)

theorem Local.across (h:Local a m x) (k:Local a m y) (s:Apart m x y):
    Apart m (fun i=>mark (a+i)*x i) (fun i=>lower (a+i)*y i):=by
  refine Apart.combo (fun _ hi j _=>h.fallen hi j) (fun _ hi j _=>k.raised hi j) ?_ s
  intro i _ j _ ne
  have u:=pairComm (by omega:a+i≠a+j)
  exact ((Commute.one_right _).sub_right u.1).mul_right u.2

theorem oddAd (h:Apart m x y) (g:∀i<m,∀j,Commute (x i) (generator a j)):
    ad (S x m) (oddSum a m y)=oddSum a m (fun i=>ad (x i) (y i)):=by
  have quiet:Apart m x (fun j=>generator a j*y j):=
    fun i hi j hj ne=>(g i hi j).mul_right (h i hi j hj ne)
  rw [oddSum,adMatch quiet]
  exact S_congr fun i hi=>Label.ad_l (g i hi i) _

theorem tagMark (h:Local a m x):
    ad (ink a m x) (oddSum (a+m) m (fun i=>void (a+i)))=
      oddSum (a+m) m (fun i=>mark (a+i)*x i):=by
  rw [ink,oddAd _ h.gUp]
  · refine S_congr fun i hi=>congrArg (generator (a+m) i*·) ?_
    dsimp only
    rw [ad,mul_assoc,(h.vac hi i).eq,←mul_assoc,←mul_assoc (void ..),
      (voidMark _).2,(voidMark _).1,zero_mul]
    rw [opZero]
  exact fun i hi j _ ne=>(Commute.one_right _).sub_right
    ((pairComm (by omega:a+i≠a+j)).1.mul_left (h.lit hi j))

theorem oddLeft (h:Apart m x y) (g:∀i<m,∀j,Commute (y i) (generator a j)):
    ad (oddSum a m x) (S y m)=oddSum a m (fun i=>ad (x i) (y i)):=by
  have q:Apart m (fun i=>generator a i*x i) y:=
    fun i hi j hj ne=>(g j hj i).symm.mul_left (h i hi j hj ne)
  rw [oddSum,adMatch q]
  refine S_congr fun i hi=>?_
  rw [ad,mul_assoc,←mul_assoc (y i),(g i hi i).eq,mul_assoc,←Op.mul_sub];rfl


end
end

noncomputable section
variable [σ:Venue] {m i j f a:Nat} {g x y:Nat→Op} {A B:Op}
/- Simultaneous conjugation for families of local involutions. -/
theorem acrossInv (h:Apart m g g) (z:∀j<m,g j*g j=1):
    across g m*across g m=1:=by
  induction m with
  | zero=>rw [across,one_mul]
  | succ m ih=>
    have u:=ih (fun i hi j hj=>h i (by omega) j (by omega)) (fun j hj=>z j (by omega))
    exact pairedInv (acrossComm fun j hj=>h m (by omega) j (by omega) (by omega))
      (z _ (by omega)) u

theorem around (h:Apart m g g) (z:∀j<m,g j*g j=1) (hi:i<m)
    (l:∀j<m,j≠i→Commute (g j) A):across g m*A*across g m=g i*A*g i:=by
  induction m with
  | zero=>omega
  | succ m ih=>
    have u:Apart m g g:=fun i hi j hj=>h i (by omega) j (by omega)
    have v:=fun j (hj:j<m)=>z j (by omega)
    have e:=z m (by omega)
    have t:Commute (g m) (across g m):=
      acrossComm fun j hj=>h m (by omega) j (by omega) (by omega)
    rw [across]
    by_cases eq:m=i
    · subst i
      have c:Commute (across g m) A:=(acrossComm fun j hj=>(l j (by omega) (by omega)).symm).symm
      rw [mul_assoc (g m) (across g m) A,c.eq,←mul_assoc (g m) A,exchange _ _ t.symm,acrossInv u v,mul_one]
    have c:=l m (by omega) eq
    rw [t.eq,mul_assoc _ (g m) A,c.eq,←mul_assoc,←mul_assoc,mul_assoc _ (g m) (across g m),t.eq,←mul_assoc,mul_assoc _ (g m) (g m),e,mul_one]
    exact ih u v (by omega) (fun j hj=>l j (by omega))

theorem mirrorSum (h:Apart m g g) (z:∀j<m,g j*g j=1) (sep:Apart m g x)
    (e:∀i<m,g i*x i*g i=y i):
    across g m*S x m*across g m=S y m:=by
  rw [S_lmul,S_mul]
  exact S_congr fun i hi=>(around h z hi fun j hj ne=>sep j hj i hi ne).trans (e i hi)

theorem mirrorInk (h:Apart m g g) (z:∀j<m,g j*g j=1) (out:Local a m g)
    (sep:Apart m g x) (e:∀i<m,g i*x i*g i=y i):
    across g m*ink a m x*across g m=ink a m y:=by
  unfold ink
  refine mirrorSum h z (fun i hi j hj ne=>(out.raised hi j).mul_right (sep i hi j hj ne)) ?_
  intro i hi
  rw [←mul_assoc,(out.raised hi i).eq,mul_assoc,mul_assoc,←mul_assoc (g i),e i hi]

theorem mirrorExt (h:Local a m x):
    let t:=across (fun j=>Match.flip (a+j)) m
    t*ink a m x*t=dipped a m x:=by
  unfold ink dipped
  dsimp only
  refine mirrorSum (fun _ _ _ _ _=>flipFlip ..) (fun _ _=>flipInv ..) ?_ ?_
  · intro i hi j hj ne
    exact (pairComm (by omega:a+j≠a+i)).2.symm.mul_right
      (h j hj _ (Nat.le_add_right a i)).2.symm
  intro i hi
  have t:=(h i hi _ (Nat.le_add_right a i)).2
  rw [←mul_assoc,mul_assoc,t.eq,←mul_assoc,mark,←mul_assoc,flipLamp,mul_assoc (void _),flipInv,mul_one]
  rfl

theorem acrossBlocks (x:Nat→Op) (m q:Nat):
    across (fun i=>along (i*q) q x) m=across x (m*q):=by
  have split (u v:Nat):across x (u+v)=along u v x*across x u:=by
    unfold along
    induction v with
    | zero=>rw [Nat.add_zero,across,one_mul]
    | succ v ih=>rw [←Nat.add_assoc,across,across,ih,mul_assoc]
  induction m with
  | zero=>rw [Nat.zero_mul];rfl
  | succ m ih=>rw [across,ih,Nat.succ_mul,split]
end

section
open Shear WeightedAdjacency
noncomputable section
variable {f q i j n h:Nat}
variable [σ:Venue]
section
def allSwitch (f q i x:Nat):=x ^^^ Hinge.comb (2^q-1) (fun l=>2^flag f (i*q+l)) q

omit σ in
theorem switchMass (hf:1≤f) (q i x:Nat):
    mass f q i x+mass f q i (allSwitch f q i x)=q:=by
  rw [mass,mass,←Bill.add_total]
  refine Eq.trans ?_ (show Bill.total (fun _=>1) q=q from (Bill.constant q 1).trans (Nat.mul_one _))
  refine Bill.congr_total fun j hj=>?_
  let g l:=flag f (i*q+l)
  have bit (n:Nat) (h:n≤q):
      (Hinge.comb (2^q-1) (fun l=>2^g l) n).testBit (g j)=decide (j<n):=by
    induction n with
    | zero=>simp [Hinge.comb]
    | succ n ih=>
      rw [Hinge.comb,Nat.testBit_two_pow_sub_one,decide_eq_true (show n<q from h),ite_eq_left rfl,
        Nat.testBit_xor,ih (by omega),Nat.testBit_two_pow]
      by_cases e:n=j
      · subst n;simp
      have ne:g n≠g j:=uniqueFlag hf (by omega)
      simp [ne,show j<n+1 ↔ j<n by omega]
  unfold allSwitch
  rw [Nat.testBit_xor,bit q (Nat.le_refl _),decide_eq_true hj]
  cases x.testBit (flag f (i*q+j)) <;>rfl

theorem switchValue (f q i:Nat) (u:JointSelector.Line) (x:Nat):
    complement f q i u x=u (allSwitch f q i x):=
  acrossFlip (fun j=>flag f (i*q+j)) (Nat.le_refl q) u x

theorem switchBall (hf:1≤f) {c r:Nat}(e:r+c+1=q) (i:Nat):
    complement f q i*ball f q i r=(1-ball f q i c)*complement f q i:=by
  refine Op.point fun u x=>?_
  have a:=switchMass hf q i x
  have z:mass f q i (allSwitch f q i x)≤r ↔ ¬mass f q i x≤c:=by omega
  simp only [Op.mul_apply,switchValue,ball,diag_apply,keepBall,Op.sub_apply,Pi.sub_apply,
    Op.one_apply,decide_eq_true_eq,z]
  by_cases g:mass f q i x≤c
  · simp [g,one_mul,zero_mul,diagonal]
  simp [g,one_mul,zero_mul,opZero]

theorem comboBall (hf:1≤f) {c r:Nat}(e:r+c+1=q) (i:Nat):
    combo f q i*ball f q i r=(1-ball f q i c)*combo f q i:=by
  have s:Commute (ball f q i r) (chunksOp f q i):=acrossComm fun _ _=>ballLow hf ..
  rw [fused hf,mul_assoc,←s.eq,←mul_assoc,switchBall hf e,mul_assoc]

theorem downByFlip (hf:1≤f)(q i:Nat):
    complement f q i * sector f q i * complement f q i = downSector f q i:=by
  apply mirrorSum (g:=fun j=>invertBit f (i*q+j))
  · exact fun _ _ _ _ _=>flipFlip ..
  · exact fun _ _=>flipInv _
  · intro j _ l _ e
    exact Site.separate hf (by omega) (facInv f (i*q+j)) (facUp f (i*q+l))
  exact fun _ _=>invertUp ..

theorem termMirror (hf:1≤f) (q i t:Nat):
    complement f q i*term (sector f q i) t*complement f q i=term (downSector f q i) t:=by
  let F:=complement f q i
  let X:=sector f q i
  let Y:=downSector f q i
  have u:F*F=1:=complementInv hf ..
  have a:F*X=Y*F:=by
    unfold Y;rw [←downByFlip hf]
    change F*X=F*X*F*F
    rw [mul_assoc,u,mul_one]
  have h (d:Nat):F*X^d=Y^d*F:=by
    induction d with
    | zero=>rw [pow_zero,pow_zero,one_mul,mul_one]
    | succ d ih=>rw [pow_succ,pow_succ,←mul_assoc,ih,mul_assoc,a,mul_assoc]
  change F*term X t*F=term Y t
  rw [term,term,Op.mul_smul,Op.smul_mul,h,mul_assoc,u,mul_one]

theorem partMirror (hf:1≤f)(q i t n:Nat):
    complement f q i*part (sector f q i) t n*complement f q i=part (downSector f q i) t n:=by
  rw [part,part,S_lmul,S_mul]
  exact S_congr fun j _=>termMirror hf q i (t+j)

theorem zetaDExp [Venue.Char0] (hf:1≤f) (q i:Nat):
    part (downSector f q i) 0 (q+1)=zetaD f q i:=by
  rw [←partMirror hf,zetaExp hf,flipZeta hf]

variable [Venue.Char0]
theorem crossValue (hf:1≤f) {c r:Nat}(e:r+c+1=q) (i t:Nat):
    cross f q i c t=(1-ball f q i c)*zeta f q i*ball f q i r:=by
  have a:=tailL (s:=r) (t:=0) hf (q:=q) (by omega) i
  have b:=tailR (s:=r) (t:=0) hf (q:=q) (by omega) i
  rw [termZero,one_mul,Nat.zero_add,Nat.add_zero,Nat.sub_zero,zetaExp hf] at a
  rw [termZero,mul_one,Nat.zero_add,Nat.add_zero,Nat.sub_zero,zetaDExp hf] at b
  dsimp only [cross]
  rw [show q-c-1=r by omega,a,b,←mul_assoc (combo ..),comboBall hf e,←mul_assoc,
      mul_assoc (1-ball ..) (combo ..),mul_assoc (1-ball ..),mul_assoc (1-ball ..)]
  simp only [←mul_assoc]
  rw [mul_assoc (1-ball ..) (combo ..),mul_assoc (1-ball ..) (_*zeta ..),
      mul_assoc (1-ball ..) (_*parityLow ..),comboZeta hf,Nat.add_zero]
end

theorem highValue (hf:1≤f) {c r t:Nat} (e:r+c+1=q) (p:r+t=c) (i:Nat):
    let F:=complement f q i
    let V:=downSector f q i
    F*horner (ball f q i r) V c r*term V t*F=
      part (sector f q i) t (q+1-t)*(1-ball f q i r):=by
  have v:=tailR (q:=q) (s:=r) (t:=t) hf (by omega) i
  rw [show t+r=c by omega,p] at v
  dsimp only
  rw [mul_assoc (complement ..) (horner ..),v,←mul_assoc (complement ..),
    mul_assoc (_*part ..),←partMirror hf q i t (q+1-t),←mul_assoc (complement ..),
    ←mul_assoc (complement ..),complementInv hf,one_mul]
  have a:ball f q i c*complement f q i=complement f q i*(1-ball f q i r):=by
    have b:=switchBall (q:=q) (c:=c) (r:=r) hf e i
    rw [Op.mul_sub,mul_one,b,Op.sub_mul,one_mul,minusminus]
  rw [a,←mul_assoc,mul_assoc (part ..),complementInv hf,mul_one]

theorem prefixBlock (hf:1≤f) {c r t:Nat} (p:r+t=c) (q i:Nat):
    ball f q i c*(part (sector f q i) 0 t * ball f q i r)=
      part (sector f q i) 0 t * ball f q i r:=by
  rw [part,S_mul,S_lmul]
  refine S_congr fun j hj=>?_
  rw [moveUp (moveU hf q i),←mul_assoc,(nestP _ _ _ _ c (by omega)).2]
theorem tailBlock (hf:1≤f) {c r t:Nat} (p:r+t=c) (q i n:Nat):
    ball f q i c*(part (sector f q i) t n * ball f q i r)=
      ball f q i c*part (sector f q i) t n:=by
  rw [part,S_mul,S_lmul,S_lmul]
  refine S_congr fun j _=>?_
  rw [moveUp (moveU hf q i),←mul_assoc,(nestP _ _ _ c _ (by omega)).1]

private theorem assemble (A T P R:Op) (a:P*(A*R)=A*R) (b:P*(T*R)=P*T):
    A+T=A+P*T+T*(1-R)+(1-P)*(A+T)*R:=by
  have c:(1-P)*(A+T)*R=T*R-P*T:=by
    rw [mul_assoc,right_distrib,Op.sub_mul,one_mul,left_distrib,a,b,add_comm (A*R),
      add_comm (A*R),add_cut]
  rw [c,Op.mul_sub,mul_one,add_assoc (A+_),add_assoc A]
  have h (x y z:Op):x+(y-z)+(z-x)=y:=by
    apply subnull
    simp only [sub_eq_add_neg]
    have r (v:Op):v+ -v=0:=by rw [←sub_eq_add_neg,diagonal]
    rw [show x+(y+ -z)+(z+ -x)+ -y=(x+ -x)+(y+ -y)+(z+ -z) by ac0,r,r,r,add_zero,add_zero]
  rw [←add_assoc (P*T),h]

theorem sweep [Venue.Char0] (hf:1≤f) {c r t:Nat} (e:r+c+1=q) (p:r+t=c) (i:Nat):
    let U:=sector f q i
    let V:=downSector f q i
    let F:=complement f q i
    zeta f q i=part U 0 t + term U t*tail f q i c t+
      F*horner (ball f q i r) V c r*term V t*F+cross f q i c t:=by
  have a:=tailL (s:=r) (t:=t) (q:=q) hf (by omega) i
  rw [show t+r=c by omega,p] at a
  dsimp only
  rw [tail,show c-t=r by omega,a,highValue hf e p i,crossValue hf e i t,←zetaExp hf,
    partSplit _ (show t≤q+1 by omega)]
  exact assemble _ _ _ _ (prefixBlock hf p q i) (tailBlock hf p q i _)

end
end

section
open Bench Ty
noncomputable section
universe u
variable [σ:Venue] {mode:Bool} {ι:Type u}
  {cl:Paint} {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
  {k m q f a j h:ι→Nat}
/- Price simultaneous and individual-slot complement and parity,
   including the final operator left by the signed three-shear return. -/
theorem switches (g:SpinBlock.Ready (antimix mode bank head) k)
    (ha:(antimix mode bank head).FreeWord a)
    (hq:(antimix mode bank head).FreeWord q)
    (hf:(antimix mode bank head).FreeWord f)
    (hj:(antimix mode bank head).FreeWord j)
    (room:∀i,a i≤k i-k i/4) (pos:∀i,1≤f i)
    (ok:∀i,2*f i*(j i+q i)≤a i):
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>along (j i) (q i) (invertBit (f i))) (fun i=>2^k i) 0 ∧
    Executes mode cl bank (fun i=>2^k i) head
      (fun i=>along (j i) (q i) (phaseBit (f i))) (fun i=>2^k i) 0:=by
  let b:=antimix mode bank head
  let e:=FreeReads.scan b q
  let r i t:=flag (f i) (j i+t)
  have hr:(b.scan q).FreeWord (fun i=>r i.i i.j):=
    ((((WordIn.wc 2).mul (hf.transfer e)).mul ((hj.transfer e).add
      (scanIndex hq))).add (hf.transfer e)).sub (.wc 1)
  have cap i:a i≤k i:=Nat.le_trans (room i) (Nat.sub_le ..)
  have len i:q i≤k i:=Nat.le_trans (Nat.le_add_left _ (j i))
    (Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide:0<2) (pos i)))
      (Nat.le_trans (ok i) (cap i)))
  have fit i t (ht:t<q i):r i t<a i:=by
    have p:=Nat.le_trans (Tree.block_fit (Nat.add_lt_add_left ht (j i))) (ok i)
    have:=pos i;unfold r flag;omega
  refine ⟨maskFlip (r:=r) g hq len hr (fun i t ht=>Nat.lt_of_lt_of_le (fit i t ht) (cap i)),
    CubeReturn.sameTape (readingsPaid (r:=r) (s:=r) g ha hq len room
      (hr.grain _) (hr.grain _) (fun i j h=>⟨fit i j h,fit i j h⟩)).2 ?_⟩
  intro i x t _
  exact (congrArg (fun z=>z*x t) (phaseProduct (r i) (q i) t)).trans
    (phaseValue (r i) (q i) t x).symm

def fullF (f q m:Nat):Op:=across (complement f q) m
def fullJ (f q m:Nat):Op:=across (parityLow f q) m
def fullE (a m:Nat):Op:=across (fun i=>Match.flip (a+i)) m

theorem Board.switches (v:Board (antimix mode bank head) k m q f a):
    Executes mode cl bank (fun i=>2^k i) head (fun i=>fullF (f i) (q i) (m i))
      (fun i=>2^k i) 0 ∧
    Executes mode cl bank (fun i=>2^k i) head (fun i=>fullJ (f i) (q i) (m i))
      (fun i=>2^k i) 0 ∧
    Executes mode cl bank (fun i=>2^k i) head (fun i=>fullE (a i) (m i))
      (fun i=>2^k i) 0:=by
  have e i:a i+m i≤k i:=Nat.le_trans (v.room i) (Nat.sub_le ..)
  have u:=Mark204.switches (cl:=cl) v.tools v.ha (v.hm.mul v.hq) v.hf (.wc 0)
    (fun i=>by have:=v.room i;omega) v.pos (fun i=>by rw [Nat.zero_add];exact v.fit i)
  have y:=maskFlip (cl:=cl) (r:=fun i j=>a i+j) v.tools v.hm (fun i=>by have:=e i;omega)
    ((v.ha.transfer (.scan _ m)).add (scanIndex v.hm)) (fun i j hj=>by have:=e i;omega)
  have h (f q m:Nat) :fullF f q m=along 0 (m*q) (invertBit f):=by
    rw [along];simp only [Nat.zero_add];exact acrossBlocks (invertBit f) m q
  have b (f q m:Nat) :fullJ f q m=along 0 (m*q) (phaseBit f):=by
    have e:=acrossBlocks (phaseBit f) m q
    simp only [phaseAlong] at e
    simpa [fullJ,along,Nat.zero_add] using e
  simp only [h,b];exact ⟨u.1,u.2,y⟩
end
end

end Pro8.Mark204

section
open Pro8.CounterSupport
namespace Pro8.Mark204
open Bench Ty GrayMask GrayBank
namespace Lot
/- An occupied low list with independent high rows. Ranking is by
   address, and each rank keeps its entire unmodified high suffix. -/
def lim (s:Lot):Nat:=s.k+2^s.a

theorem qk (s:Lot):s.q≤s.k:=by
  have lo:=s.wide
  exact le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos s.i))
    (le_trans (Nat.le_mul_of_pos_left _ (by omega)) (le_trans s.fit s.cap))

universe u
structure Program [σ:Venue] {mode:Bool} {ι:Type u} (b:Bench mode ι) (s:ι→Lot):Prop where
  tools:SpinBlock.Ready b (fun i=>(s i).k)
  hk:b.FreeWord (fun i=>(s i).k)
  ha:b.FreeWord (fun i=>(s i).a)
  hf:b.FreeWord (fun i=>(s i).f)
  hq:b.FreeWord (fun i=>(s i).q)
  hi:b.FreeWord (fun i=>(s i).i)
  hh:b.FreeWord (fun i=>(s i).h)

namespace Program
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {s:ι→Lot}
  {x j:ι→Nat} (g:Program b s)
include g

theorem link {κ:Type u} {d:Bench mode κ} {φ:κ→ι} (e:d.FreeReads b φ):
    Program d (s ∘ φ):=
  ⟨g.tools.transfer e,g.hk.transfer e,g.ha.transfer e,g.hf.transfer e,g.hq.transfer e,
    g.hi.transfer e,g.hh.transfer e⟩

theorem localN:b.FreeWord (fun i=>2^(s i).a):=g.tools.power g.ha (fun i=>(s i).cap)

theorem labels (hj:b.FreeWord j):b.FreeWord (fun i=>flag (s i).f ((s i).i*(s i).q+j i)):=
  ((((WordIn.wc 2).mul g.hf).mul ((g.hi.mul g.hq).add hj)).add g.hf).sub (.wc 1)

theorem keepM (hx:b.FreeWord x):b.WordIn (fun i=>(s i).lim)
    (fun i=>bit ((s i).view.active (x i))):=by
  let k i:=(s i).k
  let E:=FreeReads.scan b (fun i=>(s i).q)
  have p:=(g.tools.transfer E).power ((g.link E).labels (scanIndex g.hq))
    (fun i=>le_trans (le_of_lt ((s i.i).label i.hj)) (s i.i).cap)
  have z:=bitValue ((hx.transfer E).div p)
  have m:b.WordIn k (fun i=>mass (s i).f (s i).q (s i).i (x i)):=
    sumWord (g.hq.grain _) ((Small.self k).mono fun i=>(s i).qk) _ (z.grain _)
  have t:=m.cmp ((g.hh.add (.wc 1)).grain k)
  refine WordIn.congr (x:=fun i=>if mass (s i).f (s i).q (s i).i (x i)<(s i).h+1 then 1 else 0)
    ⟨PolyCan.weaken t.dry (Small.self _) ((Small.self _).mono fun _=>Nat.le_add_right ..),t.small⟩
    fun _=>by simp [bit,view,keepBall,Nat.lt_succ_iff]

end Program
end Lot
end Pro8.Mark204

namespace Pro8.Mark204.Lot
open Bench Ty GrayBank GrayMask
universe u
/- Precompute the two directions of the low rank and membership.
   These three tables never contain a high row. -/
def Thin {ι:Type u} (s:ι→Lot):Prop:=∀d:Nat,∃C:Nat,∀i,d*(s i).a≤(s i).k+C

private theorem scalarDom {ι:Type u} {f g:ι→Nat} (C:Nat) (h:∀i,f i≤C*g i):Dom g f:=by
  refine ⟨C+1,fun i=>?_⟩
  rw [Nat.succ_mul,Nat.mul_succ];have:=h i;omega

theorem price {ι:Type u} {v:ι→Lot} (narrow:Thin v) (d:Nat):
    Dom (fun i=>2^(v i).k) (fun i=>((v i).lim+2)^d):=by
  obtain ⟨C,h⟩:=narrow (2*d)
  let k i:=(v i).k
  have envelope:=roomCost (k:=k) (n:=fun i=>2^(k i-k i/4)) d (fun _=>Nat.le_refl _)
  refine Dom.trans envelope (scalarDom (2^C*2^d) fun i=>?_)
  let L:=2^(v i).a
  have base:(v i).lim+2≤L*(2*(k i+2)):=by
    have u:1≤L:=Nat.two_pow_pos _
    have e:=Nat.le_mul_of_pos_left (k i) u
    dsimp [lim]
    change k i+L+2≤_
    rw [Nat.mul_left_comm,Nat.mul_add,Nat.mul_two]
    omega
  have lim:(v i).a*d≤C+(k i-k i/4):=by
    have s:=h i
    rw [Nat.mul_assoc,Nat.mul_comm d] at s
    unfold k;omega
  have bound:L^d≤2^C*(2^(k i-k i/4)+1):=by
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (Nat.le_succ _))
    rw [←Nat.pow_add]
    unfold L
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) lim
  apply Nat.le_trans (Nat.pow_le_pow_left base _)
  rw [Nat.mul_pow,Nat.mul_pow]
  apply Nat.le_trans (Nat.mul_le_mul_right _ bound)
  exact Nat.le_of_eq (by ac0)

end Pro8.Mark204.Lot
namespace Pro8.CounterSupport.Batch.EdgeFrame
universe u
open Bench Ty GrayBank GrayMask Bare
set_option maxHeartbeats 1000000
/- Shared bounded-rank packing. The same three tables carry either
   a routing anchor or a mask, together with rank and select. -/
structure Catalog (mask:Bool) where
  k:Nat
  bits:Nat
  tags:Nat
  active:Nat→Bool
  anchor:Nat→Nat
  fit:tags+bits≤k
  twoBits:2≤bits
  cardPos:0<Rank.before active (2^bits)
  valid:mask=true→∀x,anchor x=bit (active x)
namespace Catalog
variable {mask:Bool}
section
variable (v:Catalog mask)
def card:=Rank.before v.active (2^v.bits)
def lim:=v.k+2^v.bits
theorem bits_le:v.bits≤v.k:=by have:=v.fit;omega
theorem tags_le:v.tags≤v.k:=by have:=v.fit;omega
theorem cardCap:v.card≤2^v.bits:=
  le_trans (Nat.le_add_right ..) (Nat.le_of_eq (Rank.splitCount v.active _))
end
noncomputable section
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {V:ι→Catalog mask}
structure Plan (b:Bench mode ι) (V:ι→Catalog mask):Prop where
  tools:SpinBlock.Ready b (fun i=>(V i).k)
  hb:b.FreeWord (fun i=>(V i).bits)
  ht:b.FreeWord (fun i=>(V i).tags)
  read:∀{κ:Type u}{d:Bench mode κ}{φ:κ→ι}{x:κ→Nat}, d.FreeReads b φ→d.FreeWord x→
    d.WordIn (fun i=>(V (φ i)).lim) (fun i=>bit ((V (φ i)).active (x i))) ∧
    d.WordIn (fun i=>(V (φ i)).lim) (fun i=>(V (φ i)).anchor (x i))
namespace Plan
variable {x j:ι→Nat} (g:Plan b V)
include g
theorem link {κ:Type u} {c:Bench mode κ} {φ:κ→ι} (e:c.FreeReads b φ):Plan c (V ∘ φ):=
  ⟨g.tools.transfer e,g.hb.transfer e,g.ht.transfer e,fun t y=>g.read (t.next e) y⟩
theorem kit:Shear.Ready b (fun i=>(V i).k) (fun _=>0):=⟨g.tools,fun _=>Nat.zero_le _,.wc 0⟩
theorem sizeM:b.FreeWord (fun i=>2^(V i).bits):=g.tools.power g.hb (fun i=>(V i).bits_le)
theorem beforeM (hx:b.FreeWord x) (l:∀i,x i≤2^(V i).bits):
    b.WordIn (fun i=>(V i).lim) (fun i=>Rank.before (V i).active (x i)):=
  sumWord (hx.grain _) ((Small.self _).mono fun i=>le_trans (l i) (Nat.le_add_left ..))
    _ (g.read (FreeReads.scan b x) (scanIndex hx)).1

theorem seekM (hj:b.FreeWord j):
    b.WordIn (fun i=>(V i).lim)
      (fun i=>Rank.seek (V i).active (2^(V i).bits) (j i)):=by
  let E:=FreeReads.scan b (fun i=>2^(V i).bits)
  have y:=g.link E
  have r:=scanIndex g.sizeM
  have f:=(g.read E r).1
  have m:=y.beforeM r (fun i=>le_of_lt i.hj)
  have hit:=bothM f (sameM m ((hj.transfer E).grain _))
  refine sumWord (g.sizeM.grain _) ((Small.self _).mono fun _=>Nat.le_add_left ..) _ ?_
  refine (hit.mul (r.grain _)).congr fun i=>?_
  simp only [Rank.hit,bit,Function.comp_apply]
  split <;>simp [*]
end Plan
end

def Thin {ι:Type u} (V:ι→Catalog mask):Prop:=∀d:Nat,∃C:Nat,∀i,d*(V i).bits≤(V i).k+C

private theorem price {ι:Type u} {V:ι→Catalog mask} (thin:Thin V) (d:Nat):
    Dom (fun i=>2^(V i).k) (fun i=>((V i).lim+2)^d):=by
  let row i:Mark204.Lot:=⟨(V i).k,(V i).bits,1,1,0,0,(V i).bits_le,by decide,by decide,(V i).twoBits⟩
  exact Mark204.Lot.price (v:=row) thin d
structure Book [σ:Venue] {mode:Bool} {ι:Type u} (b:Bench mode ι) (s:ι→Catalog mask):Prop extends Plan b s where
  card:b.FreeWord fun i=>(s i).card
  rank:b.Now (Ty.a w) (fun i=>Tape.tab (2^(s i).bits) (Rank.before (s i).active))
  seek:b.Now (Ty.a w) (fun i=>Tape.tab (2^(s i).bits) (Rank.seek (s i).active (2^(s i).bits)))
  anchors:b.Now (Ty.a w) (fun i=>Tape.tab (2^(s i).bits) (s i).anchor)

section
variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {s:ι→Catalog mask}

theorem Plan.book {t:Ty} {x:ι→t.Cell}
    (g:Plan b s) (thin:Thin s)
    (go:∀{d:Bench mode ι},d.FreeReads b id→Book d s→d.Moves (fun i=>2^(s i).k) t x):
    b.Moves (fun i=>2^(s i).k) t x:=by
  let S i:=(s i).lim
  let T i:=2^(s i).bits
  let E:=FreeReads.scan b T
  have p:=g.link E
  have y:=scanIndex g.sizeM
  have table (r:ι→Nat→Nat) (u:(b.scan T).WordIn (fun i=>S i.i) (fun i=>r i.i i.j)):
      b.Moves (fun i=>2^(s i).k) (Ty.a w) (fun i=>Tape.tab (T i) (r i)):=by
    obtain ⟨d,z⟩:=tabPoly (t:=w) (g.sizeM.grain S)
      ((Small.self S).mono fun _=>Nat.le_add_left ..) r u.dry
    exact Can.weaken z (price thin d)
  have r:=table (fun i=>Rank.before (s i).active) (p.beforeM y (fun i=>le_of_lt i.hj))
  have q:=table (fun i=>Rank.seek (s i).active (T i)) (p.seekM y)
  have a:=table (fun i=>(s i).anchor) (g.read E y).2
  have c:=g.beforeM g.sizeM (fun _=>le_refl _)
  obtain ⟨d,e⟩:=c.dry
  refine Pro9.B10.Sparse.hold (b:=b) (((r.pair q).pair a).pair (Can.weaken e (price thin d))) ?_
  intro D H B
  exact go H ⟨g.link H,⟨B.snd.toPoly _,(c.small.reindex id).trans H.covers⟩,
    B.fst.fst.fst,B.fst.fst.snd,B.fst.snd⟩

namespace Book
variable {x:ι→Nat} (g:Book b s)
include g

theorem link {κ:Type u} {d:Bench mode κ} {φ:κ→ι} (e:d.FreeReads b φ):
    Book d (s ∘ φ):=
  ⟨g.toPlan.link e,g.card.transfer e,g.rank.transfer e,g.seek.transfer e,g.anchors.transfer e⟩

theorem seekM (h:b.FreeWord x) :
    b.FreeWord (fun i=>Rank.seek (s i).active (2^(s i).bits) (x i%(s i).card)):=by
  have v:=Can.pick (t:=w) (n:=fun i=>2^(s i).bits)
    (fun i=>Rank.seek (s i).active (2^(s i).bits)) g.seek (h.residue g.card).toMoves
    (fun i=>Nat.lt_of_lt_of_le (Nat.mod_lt _ (s i).cardPos) (s i).cardCap)
  exact ⟨v.toPoly _,g.toPlan.sizeM.small.mono fun i=>le_of_lt (Rank.seek_lt _ (two_pow_pos _) _)⟩

theorem rankM (h:b.FreeWord x) (l:∀i,x i<2^(s i).bits):
    b.FreeWord (fun i=>Rank.before (s i).active (x i)):=by
  have v:=Can.pick (t:=w) (n:=fun i=>2^(s i).bits)
    (fun i=>Rank.before (s i).active) g.rank h.toMoves l
  exact ⟨v.toPoly _,g.card.small.mono fun i=>Rank.mono _ (le_of_lt (l i))⟩

theorem maskM (a:mask=true) (h:b.FreeWord x) (l:∀i,x i<2^(s i).bits):
    b.FreeWord (fun i=>bit ((s i).active (x i))):=by
  have v:=Can.pick (t:=w) (n:=fun i=>2^(s i).bits)
    (fun i j=>bit ((s i).active j)) (g.anchors.congr fun i=>by rw [show (s i).anchor=fun j=>bit ((s i).active j) from funext ((s i).valid a)]) h.toMoves l
  exact ⟨v.toPoly _,(Small.const _ 1).mono fun i=>by unfold bit;split<;>decide⟩
end Book
end
end Catalog
end Pro8.CounterSupport.Batch.EdgeFrame
namespace Pro8.Mark204.Lot
universe u
open CounterSupport.Batch.EdgeFrame
open Bench Ty GrayBank GrayMask

def layout (s:Lot):Catalog true:=
  ⟨s.k,s.a,0,s.view.active,fun x=>bit (s.view.active x),by simpa using s.cap,
    by have:=s.bits s.nonzero;have:=s.wide;omega,s.view.pos,fun _ _=>rfl⟩
structure Book [σ:Venue] {mode:Bool} {ι:Type u} (b:Bench mode ι) (s:ι→Lot):Prop extends Program b s where
  index:Catalog.Book b (layout ∘ s)

variable [σ:Venue] {mode:Bool} {ι:Type u} {b:Bench mode ι} {s:ι→Lot}

theorem Program.book {t:Ty} {x:ι→t.Cell}
    (g:Program b s) (thin:Thin s)
    (go:∀{d:Bench mode ι},d.FreeReads b id→Book d s→d.Moves (fun i=>2^(s i).k) t x):
    b.Moves (fun i=>2^(s i).k) t x:=by
  have p:Catalog.Plan b (layout ∘ s):=
    ⟨g.tools,g.ha,.wc 0,fun e x=>let f:=(g.link e).keepM x;⟨f,f⟩⟩
  exact p.book thin (fun e z=>go e ⟨g.link e,z⟩)

namespace Book
variable {x:ι→Nat} (g:Book b s)
include g

theorem link {κ:Type u} {d:Bench mode κ} {φ:κ→ι} (e:d.FreeReads b φ):
    Book d (s ∘ φ):=
  ⟨g.toProgram.link e,g.index.link e⟩

theorem size:b.FreeWord (fun i=>(s i).view.slots):=
  (g.tools.power (g.hk.sub g.ha) (fun _=>Nat.sub_le ..)).mul g.index.card

theorem back (h:b.FreeWord x):b.FreeWord (fun i=>(s i).view.back (x i)):=by
  exact (g.index.seekM h).add (g.toProgram.localN.mul (h.div g.index.card))

theorem down (h:b.FreeWord x):b.FreeWord (fun i=>(s i).view.down (x i)):=by
  have z:=g.index.rankM (h.residue g.toProgram.localN) (fun _=>Nat.mod_lt _ (two_pow_pos _))
  exact (z.residue g.index.card).add (g.index.card.mul (h.div g.toProgram.localN))

theorem active (h:b.FreeWord x):b.Now sc (fun i=>if (s i).view.active (x i) then 1 else 0):=by
  have v:=(g.index.maskM rfl (h.residue g.toProgram.localN) (fun _=>Nat.mod_lt _ (two_pow_pos _))).toMoves
  exact (v.branch Can.zero Can.one).congr fun i=>by
    rw [show ((layout ∘ s) i).active (x i%2^(s i).a)=(s i).view.active (x i) from (s i).view.periodic _];cases (s i).view.active (x i) <;>rfl
end Book
end Pro8.Mark204.Lot

end

namespace Pro8.Mark204
open Bench Ty
noncomputable section
universe u
/- A charged row program with independently specified input and output
   counts. Only the retained length is revisited in a compact loop. -/
def Run [σ:Venue] {m:Bool} {ι:Type u} (b:Bench m ι) (cl:Paint)
    (M N:ι→Nat) (A:ι→Op) (W:ι→Nat):Prop:=
  ∀⦃κ:Type u⦄ ⦃d:Bench m κ⦄ ⦃φ:κ→ι⦄ ⦃x:κ→Line⦄,
    d.FreeReads b φ→d.Now (ary cl) (fun i=>Tape.tab (M (φ i)) (x i))→
    d.Moves (fun i=>W (φ i)) (ary cl) (fun i=>Tape.tab (N (φ i)) (A (φ i) (x i)))
namespace Run
variable [σ:Venue] {m:Bool} {ι:Type u} {b:Bench m ι} {cl:Paint}
  {M N L W V:ι→Nat} {A B:ι→Op}

theorem weak (p:Run b cl M N A W) (h:Dom V W):Run b cl M N A V:=by
  intro κ d φ x e hx
  exact Can.weaken (p e hx) (by obtain ⟨C,y⟩:=h;exact ⟨C,fun i=>y (φ i)⟩)

theorem mono (p:Run b cl M N A W) (h:∀i,W i≤V i):Run b cl M N A V:=
  p.weak (Dom.of_le h)

theorem congr (p:Run b cl M N A W) (h:∀i,A i=B i):Run b cl M N B W:=by
  cases funext h;exact p

theorem chain (p:Run b cl N L A W) (q:Run b cl M N B V):
    Run b cl M L (fun i=>A i*B i) (fun i=>V i+W i):=by
  intro κ d φ x e hx
  refine Pro9.B10.Sparse.holdSum (b:=d) (W':=fun i=>W (φ i)) (q e hx) ?_
  intro C r y
  exact p (r.next e) y

theorem times (p:Run b cl N L A W) (q:Run b cl M N B W):
    Run b cl M L (fun i=>A i*B i) W:=(p.chain q).weak (Dom.two _)

theorem one:Run b cl N N (fun _=>1) W:=fun _ _ _ _ _ h=>h.anyCost

theorem zero (n:b.FreeWord N):Run b cl M N (fun _=>0) N:=by
  intro κ d φ x e _
  exact arrayNow (t:=c cl) (n.transfer e) (fun _ _=>0) Can.zero

theorem add (n:b.FreeWord N) (p:Run b cl M N A N) (q:Run b cl M N B N):
    Run b cl M N (fun i=>A i+B i) N:=by
  intro κ d φ x e hx
  refine Pro9.B10.Sparse.hold (b:=d) ((p e hx).pair (q e hx)) ?_
  intro C r y
  exact arrayNow (t:=c cl) (n.transfer (r.next e)) _
    ((scanNow y.fst).add (scanNow y.snd))

theorem sub (n:b.FreeWord N) (p:Run b cl M N A N) (q:Run b cl M N B N):
    Run b cl M N (fun i=>A i-B i) N:=by
  intro κ d φ x e hx
  refine Pro9.B10.Sparse.hold (b:=d) ((p e hx).pair (q e hx)) ?_
  intro C r y
  exact arrayNow (t:=c cl) (n.transfer (r.next e)) _
    ((scanNow y.fst).sub (scanNow y.snd))

theorem scale {v:ι→σ.K} (n:b.FreeWord N) (p:Run b cl M N A N) (c0:b.Now sc v):
    Run b cl M N (fun i=>v i • A i) N:=by
  intro κ d φ x e hx
  refine Pro9.B10.Sparse.hold (b:=d) (p e hx) ?_
  intro C r y
  exact arrayNow (t:=c cl) (n.transfer (r.next e)) _
    ((c0.transfer ((FreeReads.scan C _).next (r.next e))).mul (scanNow y))

theorem execute {port:Port} {bank:Bank port ι} {hdr:Ty} {head:ι→hdr.Cell}
    (p:Run (antimix m bank head) cl N N A W):Executes m cl bank N head A W 0:=
  Able.of_can (p (d:=⟨fun i:ι×Line=>bank.B i.1,Ty.p hdr (ary cl),
    fun i=>(head i.1,Tape.tab (N i.1) i.2)⟩) (φ:=Prod.fst) (x:=Prod.snd)
      ⟨Can.first,Small.self _⟩ Can.second)
end Run
end
end Pro8.Mark204

end

end
