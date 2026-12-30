prelude
import Submission.HalitZiyaKARTAL_28_SelectedStreamsAndWalkCosts




section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel
variable {X Y : ι→Type} {P : ∀ i,Pack (Y i)}
    {toY : ∀ i, X i → Y i} {u : ∀ i,Nat→X i} {f : ∀ i,X i→Bool × X i}

theorem element (l : Layout b S n (fun i=>(P i).bits))
    (source : b.WordIn S (fun i=>raw (P i) (n i) (fun j=>toY i (u i j)))) :
    Each b S n (fun i j=>(P i).put (toY i (u i j))) :=
  unpack (f:=fun i j=>toY i (u i j)) l source

theorem joint (l : Layout b S n (fun i=>(P i).bits))
    (neg : Each b S n (fun i j=>(f i (u i j)).1.toNat))
    (addr : Each b S n (fun i j=>(P i).put (toY i (f i (u i j)).2))) :
    let t := fun i=>together (List.range' 0 (n i)).reverse (f i) (u i)
    BitIn b S (fun i=>(t i).1) ∧
    b.WordIn S (fun i=>raw (P i) (n i) (fun j=>toY i ((t i).2 j))) := by
  intro t
  refine ⟨(parityCode l.count l.fast (f:=fun i j=>(f i (u i j)).1) neg).congr
    (fun i=>(revCount ..).symm),?_⟩
  refine repack (P:=P) (f:=fun i j=>toY i ((t i).2 j)) l (addr.congr ?_)
  intro j
  exact (congrArg (fun x=>(P j.i).put (toY j.i x)) (eachIndex _ _ _ _ j.hj)).symm

theorem trim {d : ι→Nat} (lim : Size b S (fun i=>1+d i)) : Size b S d :=
  lim.smaller ((lim.raw.sub (.wc 1)).congr (fun _=>Nat.add_sub_cancel_left _ _))
    (fun _=>Nat.le_add_left ..)
#print axioms joint
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel
open EntryClock.Wiring
variable {v : ι→Instance F.K}
abbrev CellFor (v : Instance F.K) := Bool × GuardVector v.forest
def gp (v : Instance F.K) := Pack.bit.pair v.forest.pack
def group (v : Instance F.K) := (gp v).vector v.G
def project (v : Instance F.K) (p₀ : CellFor v) :=
  (p₀.1,fun j:Fin v.G=>p₀.2 j.val)
abbrev Body (v : Instance F.K) := CellFor v → Bool × CellFor v

def LocalCode (b : Bench mode ι) (S : ι→Nat) (v : ι→Instance F.K)
    (f : ∀ i,Body (v i)) : Prop :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} (_ : c.FreeReads b u)
    (x : ∀ j,CellFor (v (u j))),
    BitIn c (fun j=>S (u j)) (fun j=>(x j).1) →
    c.WordIn (fun j=>S (u j)) (fun j=>raw (gp (v (u j))) (v (u j)).G (x j).2) →
    BitIn c (fun j=>S (u j)) (fun j=>(f (u j) (x j)).1) ∧
    BitIn c (fun j=>S (u j)) (fun j=>(f (u j) (x j)).2.1) ∧
    c.WordIn (fun j=>S (u j)) (fun j=>raw (gp (v (u j))) (v (u j)).G (f (u j) (x j)).2.2)

def pagePack (v : Instance F.K) := Pack.bit.pair (group v)

theorem localBatch {f : ∀ i,Body (v i)} (code : LocalCode b S v f)
    (h : Layout b S (fun i=>(v i).U) (fun i=>UpperBits (v i))) :
    Works b S v (fun i=>keepPage (packedPull (v i).forest (v i).U (v i).G (f i))) := by
  intro κ c u t x P R
  let n i := (v (u i)).U
  let a i := unpackAt (v (u i)).forest (n i) (v (u i)).G (x i).2
  let p₀ i := pagePack (v (u i))
  have l := h.lift t
  have y : c.WordIn (fun i=>S (u i)) (fun i=>raw (p₀ i) (n i)
      (fun j=>project (v (u i)) (a i j))) := by
    exact R.congr fun i=>(congrArg Fin.val (put_get _ _ _ (x i).2)).symm
  have pair := unpack (P:=p₀) (f:=fun i j=>project (v (u i)) (a i j)) l y
  have sz : Size c (fun i=>S (u i)) (fun i=>(group (v (u i))).bits) := trim l.unit
  have d := sz.transfer (.scan c n)
  let src (j:During n) := a j.i j.j
  let q (j:During n) := v (u j.i)
  have input := bitSplit (P:=fun j:During n=>group (q j)) (u:=fun j=>(src j).1)
    (x:=fun j=>(project (q j) (src j)).2) d pair
  obtain ⟨neg,p₁,v₁⟩ := code ((FreeReads.scan c n).next t) src input.1 input.2
  let dst (j:During n) := (f (u j.i) (src j)).2
  have payload := bitSame (P:=fun j:During n=>group (q j)) (u:=fun j=>(dst j).1)
    (x:=fun j=>(project (q j) (dst j)).2) d p₁ v₁
  have out := joint (P:=p₀) (f:=fun i=>f (u i)) (u:=a)
    (toY:=fun i=>project (v (u i))) l neg payload
  exact ⟨out.1,P,out.2⟩

#print axioms localBatch
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open Query Emit

def homes (j : Domain) := Meter.height (level j) (heightIndex (level j)) (Rate.lg (level j))
def model [Char0] (j : Domain) (tag : Stage.Tag) :=
  actualInstance (division (F:=F)) (level j) (large j) tag.low

variable [Char0] (j : ι→Domain) (tag : ι→Stage.Tag)
local notation "B" => base mode j tag
local notation "T" => core mode j tag
local notation "U" => fun i=>activeSpan (j i)
local notation "L" => fun i=>level (j i)
local notation "V" => fun i=>model (F:=F) (j i) (tag i)
local notation "G" => fun i=>Meter.g (level (j i))
local notation "H" => fun i=>homes (j i)

theorem actualShape : ShapeFacts (B) (U) (G) (H) (V) := by
  let c : Planner.Axis (T) (L) := keyAxis j tag
  have d := (((c.leaves.mul (.wc 256)).sub (.wc 1)).div (.wc 255))
  refine buildShape (initialSize j tag) ?_ ?_ (intoBase j tag c.homes)
    (intoBase j tag c.pages) (intoBase j tag c.guard) ?_
  · exact fun i=>Track.enough (division (F:=F)) _ (large (j i)) (tag i).low
  · exact fun i=>(dimensions _ (large (j i))).1
  · exact (intoBase j tag d).congr fun i=>(countDigits (halfLaw (division (F:=F)))
      (tag i).low (heightIndex (level (j i)))).symm

theorem liftStep
    (h : Paid (B) (U) (G) (fun i=>(chunk (F:=F) (j i) (tag i)).rows)) :
    Step (F:=F) mode j tag := by
  obtain ⟨d,api⟩ := h
  refine Scaled.of_can api (Small.poly _ d) (fun i=>?_ )
  dsimp only
  rw [dy]
  exact Nat.le_refl _

theorem pageStep (k : Nat) (lt : k≤3) (kind : ∀ i,(tag i).kind=4)
    (slot : ∀ i,(tag i).slot=k) :
    Step (F:=F) mode j tag := by
  let s : ShapeFacts (B) (U) (G) (H) (V) := actualShape j tag
  have pay := pageBox k s.size s.strip s.page s.room
  apply liftStep
  suffices e : (fun i=>(chunk (F:=F) (j i) (tag i)).rows) =
      (fun i=>(Track.signBox ((V) i) ((H) i) ((G) i) (s.strip.positive i) (s.room i)
        (four k (privateSign ((V) i)))).rows) by rw [e]; exact pay
  funext i
  simp only [chunk,Stage.decode,kind,slot]
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;> rfl

#print axioms actualShape
#print axioms liftStep
#print axioms pageStep
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel

variable {v : ι→Instance F.K}
def upperMove (v : Instance F.K) (k : Nat) : Body v :=
  four k (guardParity v.forest v.G)

theorem upperCode (k : Nat)
    (l : Layout b S (fun i=>(v i).G) (fun i=>GuardBits (v i))) :
    LocalCode b S v (fun i=>upperMove (v i) k) := by
  intro κ c u t x P R
  have a := l.lift t
  have bits := (bitBatch (P:=fun i=>(v (u i)).forest.pack)
    (p:=fun i j=>((x i).2 j).1) (x:=fun i j=>((x i).2 j).2) a R).1
  have test : BitIn c (fun i=>S (u i))
      (fun i=>guardParity (v (u i)).forest (v (u i)).G (x i).2) :=
    (parityCode a.count a.fast (f:=fun i j=>((x i).2 j).1) bits).congr fun i=>
      (parityEq (x i).2 _).symm
  obtain ⟨f,h,m⟩ := fourValues k (fun i=>guardParity (v (u i)).forest (v (u i)).G)
    (x:=x) P test
  exact ⟨f,h,R.congr (fun i=>congrArg (raw (gp (v (u i))) (v (u i)).G) (m i).symm)⟩

def upperAct (v : Instance F.K) (k : Nat) :=
  keepPage (packedPull v.forest v.U v.G (upperMove v k))

theorem upperPay {h : ι→Nat} (k : Nat) (s : ShapeFacts b S g h v) :
    Paid b S g (fun i=>(Track.signBox (v i) (h i) (g i) (s.strip.positive i)
      (s.room i) (upperAct (v i) k)).rows) :=
  walk (f:=fun i=>upperAct (v i) k) s.size s.strip
    (localBatch (v:=v) (f:=fun i=>upperMove (v i) k) (upperCode k s.guard) s.page) s.room

open Query Emit
variable [Char0] (j : ι→Domain) (tag : ι→Stage.Tag)
local notation "B" => base mode j tag
local notation "U" => fun i=>activeSpan (j i)
local notation "V" => fun i=>model (F:=F) (j i) (tag i)
local notation "G" => fun i=>Meter.g (level (j i))
local notation "H" => fun i=>homes (j i)

theorem upperStep (k : Nat) (lt : k≤3) (kind : ∀ i,(tag i).kind=3)
    (slot : ∀ i,(tag i).slot=k) :
    Step (F:=F) mode j tag := by
  let s : ShapeFacts (B) (U) (G) (H) (V) := actualShape j tag
  have pay := upperPay k s
  apply liftStep
  suffices e : (fun i=>(chunk (F:=F) (j i) (tag i)).rows) =
      (fun i=>(Track.signBox ((V) i) ((H) i) ((G) i) (s.strip.positive i) (s.room i)
        (upperAct ((V) i) k)).rows) by rw [e]; exact pay
  funext i
  simp only [chunk,Stage.decode,kind,slot]
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;> rfl

#print axioms upperStep
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section

open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
open Query
namespace Emit

variable [Char0]

theorem wrappers (lead : ∀ k, k<4 → Branch (F:=F) mode 0 k)
    (merge : ∀ k,k<4 → Branch (F:=F) mode 1 k)
    (guard : ∀ k,k<7 → Branch (F:=F) mode 2 k) : Wraps (F:=F) mode := by
  intro k hk p hp
  have range : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases range with rfl|rfl|rfl|rfl|rfl
  · exact @lead _ hp
  · exact @merge _ hp
  · exact @guard _ hp
  · intro ι j z _ kind slot _
    exact Wrap.upperStep j z p (Nat.le_of_lt_succ hp) kind slot
  · intro ι j z _ kind slot _
    exact Wrap.pageStep j z p (Nat.le_of_lt_succ hp) kind slot

#print axioms wrappers
end Emit
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel
section
omit F

def dot : Nat→Nat→Nat→Bool
  | 0,_,_=>false
  | i+1,x,y=>(decide (x%2=1 ∧ y%2=1)) ^^ dot i (x/2) (y/2)

theorem divide (a b x y : Nat) :
    dot (a+b) x y = (dot a (x%2^a) (y%2^a) ^^ dot b (x/2^a) (y/2^a)) := by
  induction a generalizing x y with
  | zero=>simp [dot]
  | succ a ih=>
    rw [Nat.succ_add,dot,dot,Nat.pow_succ',Nat.mod_mul_right_mod,
      Nat.mod_mul_right_mod,Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
      ←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,ih,Bool.xor_assoc]
theorem dotNext (n x y : Nat) :
    (dot (n+1) x y).toNat =
      ((dot n x y).toNat+x/2^n%2*(y/2^n%2))%2 := by
  have h := divide n 0 x y
  simp only [dot,Bool.xor_false,Nat.add_zero] at h
  rw [divide,←h,dot,dot,Bool.xor_false]
  rcases (show x/2^n%2=0 ∨ x/2^n%2=1 by omega) with l|l <;>
    rcases (show y/2^n%2=0 ∨ y/2^n%2=1 by omega) with m|m <;>
      rw [l,m] <;> cases dot n x y <;> rfl

theorem dotJoin (s t : Nat) {a b : Nat} (p : a<2^t) (q : b<2^t) (u v : Nat) :
    dot (s+t) (u*2^t+a) (v*2^t+b) = (dot s u v ^^ dot t a b) := by
  rw [Nat.add_comm s t,divide,Port.div_at _ p,Port.div_at _ q,Port.mod_at _ p,
    Port.mod_at _ q,Bool.xor_comm]
theorem dot0 (n y : Nat) : dot n 0 y = false := by
  induction n generalizing y with
  | zero=>rfl
  | succ n ih=>simp [dot,ih]
theorem dotBit (x : Bool) : dot 1 1 x.toNat = x := by cases x <;> rfl

end

theorem dotCode (lim : Size b S n) (Y : b.WordIn S y) (Z : b.WordIn S z) :
    BitIn b S (fun i=>dot (n i) (y i) (z i)) := by
  let v i j := (dot j (y i) (z i)).toNat
  let l := FreeReads.climbs (t:=w) b n v
  have d := (climbIndex (t:=w) lim.raw v).twoPow lim.fast.during
    ((lim.room.reindex During.i).mono fun j=>Nat.pow_le_pow_right (by decide) (Nat.le_of_lt j.hj))
  have a := ((Y.transfer l).div d).residue (.wc 2)
  have c := ((Z.transfer l).div d).residue (.wc 2)
  have bound (i j) : v i j ≤ 1 := by unfold v;cases dot _ _ _ <;> decide
  have r : (b.climbs n w v).WordIn (fun i=>S i.i) (fun i=>v i.i i.j) :=
    ⟨PolyMoves.token (t:=w) b n S v,(Small.const _ 1).mono fun _=>bound _ _⟩
  exact ⟨loopPoly (t:=w) lim.raw lim.fast v (Can.wc 0)
    (((r.add (a.mul c)).residue (.wc 2)).dry.congr (fun _=>(dotNext ..).symm)),
    (Small.const _ 1).mono fun _=>bound _ _⟩
#print axioms dotJoin
#print axioms dotCode
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel

def dup : Nat → Nat → Nat → Nat
  | 0,_,x=>x
  | n+1,d,x=>dup n (d+d) (x*2^d+x)
def mask (low : Low) : Nat → Nat
  | 0=>1
  | m+1=>1*2^(256*bits m)+(if low (m+1) then 0 else dup 8 (bits m) (mask low m))

variable {t s k a : Nat} {u : F.K}
def Reflects (r : Forest F.K t s k) (a : Nat) : Prop :=
  a < 2^r.pack.bits ∧ ∀ x,dot r.pack.bits a (r.pack.put x) = r.p x

theorem Reflects.twice {r : Forest F.K t s (k+1)} (h : Reflects r a) :
    Reflects r.double (a*2^r.pack.bits+a) := by
  constructor
  · change _<2^(r.pack.bits+r.pack.bits)
    rw [Nat.pow_add]
    exact Port.below h.1 h.1
  · intro x
    change dot (r.pack.bits+r.pack.bits) _ (r.pack.put x.2*2^r.pack.bits+r.pack.put x.1) =
      (r.p x.1 ^^ r.p x.2)
    rw [dotJoin _ _ h.1 (r.pack.bound _),h.2,h.2,Bool.xor_comm]

theorem Reflects.parent {r : Forest F.K t s 0} (h : Reflects r a) (e : u+u=1) (l : Bool) :
    Reflects (r.branch e l) (1*2^r.pack.bits+(if l then 0 else a)) := by
  have b : (if l then 0 else a)<2^r.pack.bits := by
    split
    · exact Nat.two_pow_pos _
    · exact h.1
  constructor
  · change _<2^(1+r.pack.bits)
    rw [Nat.pow_add]
    exact Port.below (by decide) b
  · intro x
    change dot (1+r.pack.bits) _ (x.1.toNat*2^r.pack.bits+r.pack.put x.2) =
      (if l then Prod.fst else Bit.raise r.p) x
    rw [dotJoin _ _ b (r.pack.bound _),dotBit]
    cases l <;> simp [dot0,h.2,Bit.raise]

theorem transportMask {t' s' : Nat} (et : t=t') (es : s=s') (r : Forest F.K t' s' 8)
    (eq : Forest F.K t s 8 = Forest F.K t' s' 8) :
    Reflects (eq.mpr r) a ↔ Reflects r a := by
  subst t;subst s;rfl

theorem widthEight (r : Forest F.K t s 8) : (eight r).pack.bits = 256*r.pack.bits := by
  simp only [eight,Forest.double,Pack.double]
  omega

theorem reflected (e : u+u=1) (low : Low) (m : Nat) :
    Reflects (Forest.tree e low m) (mask low m) := by
  induction m with
  | zero=>
    constructor
    · exact Nat.lt_succ_self 1
    · exact dotBit
  | succ m ih=>
    rw [Forest.tree,transportMask (Nat.pow_succ 2 m) rfl,
      transportMask (Nat.mul_comm (2^m) 2) rfl,
      transportMask rfl (congrArg (· + 8) (Nat.mul_succ 8 m))]
    have d : Reflects (eight (Forest.tree e low m))
        (dup 8 (Forest.tree e low m).pack.bits (mask low m)) :=
      ih.twice.twice.twice.twice.twice.twice.twice.twice
    have h := d.parent e (low (m+1))
    rw [widthEight,countDigits] at h
    exact h
#print axioms reflected
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel

theorem dupCode (k : Nat) (lim : Size b S n) (D : b.WordIn S y)
    (R : ∀ i,2^k*y i ≤ n i) (A : b.WordIn S z) :
    b.WordIn S (fun i=>dup k (y i) (z i)) := by
  induction k generalizing y z with
  | zero=>exact A
  | succ k ih=>
    have h := lim.smaller D (fun i=>Nat.le_trans
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) (R i))
    exact ih (D.add D) (fun i=>by rw [←Nat.two_mul,←Nat.mul_assoc,←Nat.pow_succ];exact R i)
      ((A.mul h.capacity).add A)

omit F in
theorem bitsStep (k : Nat) : bits (k+1) = 1+256*bits k := by
  unfold bits
  rw [Nat.mul_succ 8 k,Nat.pow_add,show 2^8=256 by rfl]
  have h : 2^(8*k)*256 % 255 = 1 := by
    induction k with
    | zero=>rfl
    | succ k ih=>
      rw [Nat.mul_succ 8 k,Nat.pow_add,show 2^8=256 by rfl,Nat.mul_mod,ih]
  omega

omit F in
theorem bitsLe {i j : Nat} (h : i≤j) : bits i≤bits j := by
  apply Nat.div_le_div_right
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left 8 h))) 1

theorem bitsCode (N : b.WordIn S n) (sn : Small S n)
    (hs : Small b.size (fun i=>2^(8*n i))) : b.WordIn S (fun i=>bits (n i)) :=
  (((((WordIn.wc 8).mul N).twoPow ((Small.const _ 8).mul sn) hs).mul
    (.wc 256)).sub (.wc 1)).div (.wc 255)

theorem maskCode {t : F.K} (e : t+t=1) (low : ι→Low)
    (lim : Size b S (fun i=>bits (n i)))
    (N : b.WordIn S n) (sn : Small S n)
    (hs : Small b.size (fun i=>2^(8*n i)))
    (pick : Each b S n (fun i j=>(low i (j+1)).toNat)) :
    b.WordIn S (fun i=>mask (low i) (n i)) := by
  let v i j := mask (low i) j
  have bound (i : ι) (k : Nat) (lt : k≤n i) : v i k≤2^bits (n i) := by
    have h := (reflected e (low i) k).1
    rw [countDigits] at h
    exact Nat.le_trans (Nat.le_of_lt h) (Nat.pow_le_pow_right (by decide) (bitsLe lt))
  have trans := FreeReads.climbs (t:=w) b n v
  let c := b.climbs n w v
  let A (i:During n) := S i.i
  have r : c.FreeReads (b.scan n) id :=
    FreeReads.select trans Can.second.fst
  have idx := climbIndex (t:=w) N v
  have D := bitsCode idx sn.during ((hs.reindex During.i).mono (fun j=>
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 (Nat.le_of_lt j.hj))))
  have token : c.WordIn A (fun j=>v j.i j.j) :=
    ⟨PolyMoves.token (t:=w) b n S v,(lim.room.reindex During.i).mono
       (fun j=>bound _ _ (Nat.le_of_lt j.hj))⟩
  have fit (j:During n) : 256*bits j.j ≤ bits (n j.i) := by
    have h := bitsLe j.hj
    rw [bitsStep] at h;omega
  have d := dupCode 8 (lim.transfer trans) D fit token
  have m := ((lim.transfer trans).smaller ((WordIn.wc 256).mul D) fit).capacity
  have sw := PolyCan.branch (pick.transfer r).dry d.dry (Can.wc 0)
  refine ⟨loopPoly (t:=w) N sn v (Can.wc 1) ?_,
    lim.room.mono (fun i=>bound _ _ (Nat.le_refl _))⟩
  have s : c.WordIn A (fun j=>if low j.i (j.j+1) then 0 else dup 8 (bits j.j) (v j.i j.j)) :=
    ⟨sw.congr (fun j=>by simp only [id,Bool.toNat_eq_zero];split <;> rename_i hh <;> simp [hh]),
      d.small.mono (fun j=>by split <;> simp)⟩
  exact (((WordIn.wc 1).mul m).add s).dry

#print axioms maskCode
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel
def ForestTest (b : Bench mode ι) (S : ι→Nat) (v : ι→Instance F.K) : Prop :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} (_ : c.FreeReads b u)
    (x : ∀ j,(v (u j)).forest.X),
    c.WordIn (fun j=>S (u j)) (fun j=>(v (u j)).forest.pack.put (x j)) →
    BitIn c (fun j=>S (u j)) (fun j=>(v (u j)).forest.p (x j))

open Query Emit
variable [Char0] (j : ι→Domain) (tag : ι→Stage.Tag)
local notation "Bn" => base mode j tag
local notation "U" => fun i=>activeSpan (j i)
local notation "V" => fun i=>model (F:=F) (j i) (tag i)
local notation "M" => fun i=>heightIndex (level (j i))

theorem maskPrefix (N : (Bn).WordIn (U) n) (fit : ∀ i,n i≤(M) i) :
    (Bn).WordIn (U) (fun i=>mask (tag i).low (n i)) := by
  let c : Planner.Axis (core mode j tag) _ := keyAxis j tag
  have sn : Small (U) n := c.m.small.mono fit
  have hs := (intoBase j tag c.leaves).small.mono (fun i=>
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 (fit i)))
  have D := bitsCode N sn hs
  have pick : Each (Bn) (U) n (fun i k=>((tag i).low (k+1)).toNat) := by
    refine ⟨(Can.pick (m:=mode) (B:=((Bn).scan n).size) (x:=((Bn).scan n).env) (W:=fun _=>0) (graded:=false) (t:=w) (k:=During.j) (s:=p tray w) (n:=fun k:During n=>(M) k.i)
      (fun k:During n=>fun l=>((tag k.i).low (l+1)).toNat)
      Can.first.snd.snd.snd.snd.snd Can.second
      (fun k=>Nat.lt_of_lt_of_le k.hj (fit k.i))).toPoly _,?_⟩
    exact (Small.const _ 1).mono (fun k=>by dsimp only; cases (tag k.i).low (k.j+1) <;> decide)
  have a := actualShape (F:=F) (mode:=mode) j tag
  have ss : Size (Bn) (U) (fun i=>((V) i).forest.pack.bits) := trim a.guard.unit
  have tall (i:ι) : bits (n i) ≤ ((V) i).forest.pack.bits := by
    rw [show ((V) i).forest.pack.bits = bits ((M) i) from
      countDigits (halfLaw (division (F:=F))) (tag i).low ((M) i)]
    exact bitsLe (fit i)
  exact maskCode (halfLaw (division (F:=F))) (fun i=>(tag i).low) (ss.smaller D tall) N sn hs pick

theorem test : ForestTest (Bn) (U) (V) := by
  intro κ c u t x h
  have a := actualShape (F:=F) (mode:=mode) j tag
  have ss : Size (Bn) (U) (fun i=>((V) i).forest.pack.bits) := trim a.guard.unit
  have m := maskPrefix j tag (intoBase (mode:=mode) j tag (keyAxis j tag).m) (fun _=>Nat.le_refl _)
  refine (dotCode (ss.transfer t) (m.transfer t) h).congr ?_
  intro i
  exact congrArg Bool.toNat ((reflected (halfLaw (division (F:=F)))
    (tag (u i)).low ((M) (u i))).2 (x i))
#print axioms maskPrefix
#print axioms test
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel
variable {v : ι→Instance F.K}
def guardSign {X : Type} (k : Nat) (p : X→Bool) : Bool × X → Bool × Bool × X :=
  if k=5 then afterFore else four k p

theorem guardValue {X : ι→Type} (k : Nat) (p₀ : ∀ i,X i→Bool) {x : ∀ i,Bool × X i}
    (Y : BitIn b S (fun i=>(x i).1)) (U : BitIn b S (fun i=>p₀ i (x i).2)) :
    BitIn b S (fun i=>(guardSign k (p₀ i) (x i)).1) ∧
    BitIn b S (fun i=>(guardSign k (p₀ i) (x i)).2.1) ∧
    (∀ i,(guardSign k (p₀ i) (x i)).2.2=(x i).2) := by
  by_cases e : k=5
  · subst k;exact ⟨bn Y,bn Y,fun _=>rfl⟩
  · simp only [guardSign,ite_eq_right e];exact fourValues k p₀ Y U

def guardLocal (v : Instance F.K) (k : Nat) : Body v :=
  keepPage (together (List.range' 0 v.G).reverse (guardSign k v.forest.p))

theorem guardCode (k : Nat)
    (l : Layout b S (fun i=>(v i).G) (fun i=>GuardBits (v i))) (h : ForestTest b S v) :
    LocalCode b S v (fun i=>guardLocal (v i) k) := by
  intro κ c u t x P R
  let n i := (v (u i)).G
  let q (j:During n) := v (u j.i)
  let z (j:During n) := (x j.i).2 j.j
  have a := l.lift t
  obtain ⟨g₁,word⟩ := bitBatch (P:=fun i=>(v (u i)).forest.pack)
    (p:=fun i j=>((x i).2 j).1) (x:=fun i j=>((x i).2 j).2) a R
  have p₁ := h ((FreeReads.scan c n).next t) (fun j=>(z j).2) word
  obtain ⟨neg,bit,e⟩ := guardValue k (fun j=>(q j).forest.p) (x:=z) g₁ p₁
  have sz : Size c (fun i=>S (u i)) (fun i=>(v (u i)).forest.pack.bits) := trim a.unit
  let dst (j:During n) := (guardSign k (q j).forest.p (z j)).2
  have payload := bitSame (P:=fun j:During n=>(q j).forest.pack) (u:=fun j=>(dst j).1)
    (x:=fun j=>(dst j).2) (sz.transfer (.scan c n)) bit
    (word.congr (fun i=>congrArg (q i).forest.pack.put (e i).symm))
  have out := joint (P:=fun i=>gp (v (u i))) (f:=fun i=>guardSign k (v (u i)).forest.p)
    (u:=fun i=>(x i).2) (toY:=fun _=>id) a neg payload
  exact ⟨out.1,P,out.2⟩

def guardAct (v : Instance F.K) (k : Nat) :=
  guardChange v.forest v.U v.G (guardSign k v.forest.p)

theorem guardPay {h : ι→Nat} (k : Nat) (s : ShapeFacts b S g h v) (t : ForestTest b S v) :
    Paid b S g (fun i=>(Track.signBox (v i) (h i) (g i) (s.strip.positive i)
      (s.room i) (guardAct (v i) k)).rows) :=
  walk (f:=fun i=>guardAct (v i) k) s.size s.strip
    (localBatch (v:=v) (f:=fun i=>guardLocal (v i) k) (guardCode k s.guard t) s.page) s.room

open Query Emit
variable [Char0] (j : ι→Domain) (tag : ι→Stage.Tag)
local notation "B" => base mode j tag
local notation "U" => fun i=>activeSpan (j i)
local notation "V" => fun i=>model (F:=F) (j i) (tag i)
local notation "G" => fun i=>Meter.g (level (j i))
local notation "H" => fun i=>homes (j i)

theorem guardSignStep (k : Nat) (lt : k=0 ∨ k=5 ∨ k=6) (kind : ∀ i,(tag i).kind=2)
    (slot : ∀ i,(tag i).slot=k) :
    Step (F:=F) mode j tag := by
  let s : ShapeFacts (B) (U) (G) (H) (V) := actualShape j tag
  have pay := guardPay k s (test j tag)
  apply liftStep
  suffices e : (fun i=>(chunk (F:=F) (j i) (tag i)).rows) =
      (fun i=>(Track.signBox ((V) i) ((H) i) ((G) i) (s.strip.positive i) (s.room i)
        (guardAct ((V) i) k)).rows) by rw [e]; exact pay
  funext i
  simp only [chunk,Stage.decode,kind,slot]
  rcases lt with rfl|rfl|rfl <;> rfl

#print axioms guardSignStep
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel

def listOf (rev : Bool) (m : Nat) :=
  if rev then (List.range' 0 m).reverse else List.range' 0 m

theorem pullProduct {X : Type} (w₀ : X→F.K) (x : Nat→X) (l : List Nat) (t : F.K) :
    l.foldr (fun i u=>w₀ (x i)*u) t = t * collect w₀ l x := by
  induction l with
  | nil=>simp only [collect,List.foldr_nil,mul_one]
  | cons i l ih=>
    simp only [collect,List.foldr_cons] at *
    rw [ih,←mul_assoc,mul_comm (w₀ _),mul_assoc]

theorem collectNext {X : Type} (w₀ : X→F.K) (x : Nat→X) (rev : Bool) (m : Nat) :
    collect w₀ (listOf rev (m+1)) x = w₀ (x m) * collect w₀ (listOf rev m) x := by
  cases rev <;> simp only [listOf,Bool.false_eq_true,ite_false,ite_true,List.range'_1_concat,
    Nat.zero_add,List.reverse_append,List.reverse_cons,List.reverse_nil,List.cons_append,
    List.nil_append,collect,List.foldr_append,List.foldr_cons,List.foldr_nil,mul_one]
  exact pullProduct _ _ _ _

theorem productCode {X : ι→Type} (w₀ : ∀ i,X i→F.K) (x : ∀ i,Nat→X i)
    (rev : Bool) (N : b.WordIn S n) (sn : Small S n)
    (a : (b.scan n).PolyMoves (fun j=>S j.i) sc (fun j=>w₀ j.i (x j.i j.j))) :
    b.PolyMoves S sc (fun i=>collect (w₀ i) (listOf rev (n i)) (x i)) := by
  let v i k := collect (w₀ i) (listOf rev k) (x i)
  have r : (b.climbs n sc v).FreeReads (b.scan n) id :=
    FreeReads.select (.climbs (t:=sc) b n v) Can.second.fst
  refine loopPoly (t:=sc) N sn v ?_ ?_
  · cases rev <;> exact Can.one
  · exact (Can.mul (a.transfer r) (PolyMoves.token (t:=sc) b n S v)).congr
      fun _=>(collectNext ..).symm

theorem negSwitch {f : ι→Bool} {x : ι→F.K} (a : BitIn b S f) (h : b.PolyMoves S sc x) :
    b.PolyMoves S sc (fun i=>if f i then -x i else 1) := by
  have neg : b.PolyMoves S sc (fun i=>-x i) :=
    (Can.sub Can.zero h).congr fun _=>zero_sub _
  refine (PolyCan.branch a.dry Can.one neg).congr ?_
  intro i; cases f i <;> rfl

theorem invConst [Char0] : b.PolyMoves S sc (fun _=>(division (F:=F)).inv 1) := by
  simp only [half]
  have two : b.PolyMoves S sc (fun _=>(2:F.K)) := by
    rw [ofNat_eq_natCast 2,show (2:Nat)=1+1 by rfl,natCast_succ,natCast_one]
    exact Can.add Can.one Can.one
  exact Can.inv two (fun _=>two_ne_zero)

def weight (v : Instance F.K) (back : Bool) :=
  if back then backWeight v else foreWeight v

variable {v : ι→Instance F.K}
theorem weightCode (back : Bool) (h : ForestTest b S v)
    (s : Layout b S (fun i=>(v i).G) (fun i=>GuardBits (v i)))
    (half : b.PolyMoves S sc (fun i=>(v i).half))
    (x : ∀ i,CellFor (v i))
    (R : b.WordIn S (fun i=>raw (gp (v i)) (v i).G (x i).2)) :
    b.PolyMoves S sc (fun i=>collect (weight (v i) back) (List.range' 0 (v i).G).reverse (x i).2) := by
  let m i := (v i).G
  obtain ⟨flag,word⟩ := bitBatch (P:=fun i=>(v i).forest.pack)
    (p:=fun i j=>((x i).2 j).1) (x:=fun i j=>((x i).2 j).2) s R
  have p₁ := h (FreeReads.scan b m) (fun j=>((x j.i).2 j.j).2) word
  refine productCode (fun i=>weight (v i) back) (fun i=>(x i).2) true s.count s.fast ?_
  cases back
  · exact Can.mul (negSwitch flag (Can.add Can.one Can.one)) (signedGain p₁)
  · exact Can.mul (signedGain p₁) (negSwitch flag (half.transfer (.scan b m)))
#print axioms productCode
#print axioms weightCode
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel
open EntryClock.Wiring
variable {v : ι→Instance F.K}
theorem ForestTest.lift {κ : Type} {c : Bench mode κ} {u : κ→ι}
    (h : ForestTest b S v) (t : c.FreeReads b u) :
    ForestTest c (fun i=>S (u i)) (fun i=>v (u i)) :=
  fun p x a=>h (p.next t) x a

theorem gangCode (back : Bool) (h : ForestTest b S v)
    (s : Layout b S (fun i=>(v i).G) (fun i=>GuardBits (v i)))
    (page : Layout b S (fun i=>(v i).U) (fun i=>UpperBits (v i)))
    (half : b.PolyMoves S sc (fun i=>(v i).half))
    (x : ∀ i,Digit (v i)) (R : b.WordIn S (fun i=>(x i).2.val)) :
    b.PolyMoves S sc (fun i=>gangWeight (v i).forest (v i).U (v i).G (weight (v i) back) (x i).2) := by
  let m i := (v i).U
  let a i := unpackAt (v i).forest (m i) (v i).G (x i).2
  let p₀ i := pagePack (v i)
  have y : b.WordIn S (fun i=>raw (p₀ i) (m i)
      (fun j=>project (v i) (a i j))) :=
    R.congr fun i=>(congrArg Fin.val (put_get _ _ _ (x i).2)).symm
  have pair := unpack (P:=p₀) (f:=fun i j=>project (v i) (a i j)) page y
  have sz : Size b S (fun i=>(group (v i)).bits) := trim page.unit
  let src (j:During m) := a j.i j.j
  let q (j:During m) := v j.i
  have input := bitSplit (P:=fun j:During m=>group (q j)) (u:=fun j=>(src j).1)
    (x:=fun j=>(project (q j) (src j)).2) (sz.transfer (.scan b m)) pair
  exact productCode (X:=fun i=>CellFor (v i)) (b:=b) (n:=m) (S:=S) (fun i y=>collect (weight (v i) back) (List.range' 0 (v i).G).reverse y.2)
    a true page.count page.fast
    (weightCode back (h.lift (.scan b m)) (s.lift (.scan b m))
      (half.transfer (.scan b m)) src input.2)

theorem scalarPay {h : ι→Nat} (back : Bool) (s : ShapeFacts b S g h v) (t : ForestTest b S v)
    (half : b.PolyMoves S sc (fun i=>(v i).half)) :
    Paid b S g (fun i=>(Track.scalarBox (v i) (h i) (g i) (s.strip.positive i)
      (s.room i) (weight (v i) back)).rows) := by
  let n (j:Lane g) := 2^h j.i
  let c := b.scan (fun i=>2^g i)
  let L := FreeReads.scan b (fun i=>2^g i)
  let a (j:Lane g) := read (v j.i) (h j.i) j.j
  have sz := s.strip.lift L
  have W := (sz.source (scanIndex s.size.capacity)).2
  have scan := (FreeReads.scan c n).next L
  have gain := gangCode back (t.lift scan) (s.guard.lift scan) (s.page.lift scan)
    (half.transfer scan) (fun j=>a j.i j.j) W
  exact unitPay (rk:=fun i=>slotFrom (v i) (h i) id)
    (gn:=fun i k=>guardWeight (v i) (h i) (weight (v i) back) (read (v i) (h i) k))
    s.size (.wc 0) (fun _=>Nat.zero_le _)
    ((scanIndex s.size.capacity).congr (fun j=>(unpad _ _ (s.strip.positive j.i) j.j).symm))
    (productCode (X:=fun i:Lane g=>Digit (v i.i)) (b:=c) (S:=fun i=>S i.i) (n:=n) (fun i z=>gangWeight (v i.i).forest (v i.i).U (v i.i).G
       (weight (v i.i) back) z.2) a false sz.page.count sz.page.fast gain)

open Query Emit
variable [Char0] (j : ι→Domain) (tag : ι→Stage.Tag)
local notation "B" => base mode j tag
local notation "U" => fun i=>activeSpan (j i)
local notation "V" => fun i=>model (F:=F) (j i) (tag i)
local notation "G" => fun i=>Meter.g (level (j i))
local notation "H" => fun i=>homes (j i)

theorem guardScaleStep (k : Nat) (lt : k=2 ∨ k=3) (kind : ∀ i,(tag i).kind=2)
    (slot : ∀ i,(tag i).slot=k) :
    Step (F:=F) mode j tag := by
  let s : ShapeFacts (B) (U) (G) (H) (V) := actualShape j tag
  have pay := scalarPay (decide (k=2)) s (test j tag) invConst
  apply liftStep
  suffices e : (fun i=>(chunk (F:=F) (j i) (tag i)).rows) =
      (fun i=>(Track.scalarBox ((V) i) ((H) i) ((G) i) (s.strip.positive i) (s.room i)
        (weight ((V) i) (decide (k=2)))).rows) by rw [e]; exact pay
  funext i
  simp only [chunk,Stage.decode,kind,slot]
  rcases lt with rfl|rfl <;> rfl

#print axioms guardScaleStep
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel
variable {X Y : ι→Type} {P : ∀ i,Pack (X i)} {Q : ∀ i,Pack (Y i)}
    {f : ∀ i,Focus (P i) (n i)}
abbrev Packed (b : Bench mode ι) (S : ι→Nat) {X : ι→Type} (P : ∀ i,Pack (X i)) (x : ∀ i,X i) :=
  b.WordIn S (fun i=>(P i).put (x i))

theorem packedPair (x : ∀ i,X i × Y i) (L : Size b S (fun i=>(Q i).bits)) :
    Packed b S (fun i=>(P i).pair (Q i)) x ↔
      Packed b S P (fun i=>(x i).1) ∧ Packed b S Q (fun i=>(x i).2) := by
  constructor
  · intro a
    exact ⟨(a.div L.capacity).congr fun i=>Port.div_at _ ((Q i).bound _),
      (a.residue L.capacity).congr fun i=>Port.mod_at _ ((Q i).bound _)⟩
  · exact fun h=>(h.1.mul L.capacity).add h.2

def padded {A : Type} (p₀ : Pack A) {k : Nat} (x : Fin k→A) (j : Nat) : A :=
  if h : j<k then x ⟨j,h⟩ else p₀.get 0

def ix {k : ι→Nat} (j : During k) : Fin (k j.i) := ⟨j.j,j.hj⟩

theorem packVector {k : ι→Nat} (x : ∀ i,Fin (k i)→X i)
    (l : Layout b S k (fun i=>(P i).bits)) :
    Packed b S (fun i=>(P i).vector (k i)) x ↔
      Packed (b.scan k) (fun j=>S j.i) (fun j=>P j.i) (fun j=>x j.i (ix j)) := by
  have a (i:ι) : ((P i).vector (k i)).put (x i) =
      raw (P i) (k i) (padded (P i) (x i)) := by
    apply congrArg ((P i).vector (k i)).put
    funext j; simp only [padded,dite_eq_left j.isLt]
  have d (j:During k) : (P j.i).put (padded (P j.i) (x j.i) j.j) = (P j.i).put (x j.i (ix j)) :=
    by simp only [padded,dite_eq_left j.hj,ix]
  constructor
  · exact fun h=>(unpack (P:=P) (f:=fun i=>padded (P i) (x i)) l (h.congr a)).congr d
  · exact fun h=>(repack (P:=P) (f:=fun i=>padded (P i) (x i)) l
      (h.congr (fun j=>(d j).symm))).congr (fun i=>(a i).symm)

structure CutCode (b : Bench mode ι) (S : ι→Nat) {X : ι→Type} {P : ∀ i,Pack (X i)}
    {n : ι→Nat} (s : ∀ i,Focus (P i) (n i)) : Prop where
  size : Size b S (fun i=>(P i).bits)
  ctrl : b.WordIn S n
  cut : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} (_ : c.FreeReads b u)
    (x : ∀ j,X (u j)),
    Packed c (fun j=>S (u j)) (fun j=>P (u j)) x ↔
    Packed c (fun j=>S (u j)) (fun j=>(s (u j)).other) (fun j=>((s (u j)).cut (x j)).1) ∧
    Packed c (fun j=>S (u j)) (fun j=>(s (u j)).controls) (fun j=>((s (u j)).cut (x j)).2)

theorem CutCode.control (h : CutCode b S f) : Size b S (fun i=>(f i).controls.bits) :=
  h.size.smaller (h.ctrl.congr fun i=>(f i).size.symm) fun i=>
    Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_eq (f i).bits)
theorem CutCode.other (h : CutCode b S f) : Size b S (fun i=>(f i).other.bits) :=
  h.size.smaller ((h.size.raw.sub h.control.raw).congr
    fun i=>by rw [←(f i).bits,Nat.add_sub_cancel]) fun i=>
    Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq (f i).bits)

theorem Layout.less {k d r : ι→Nat} (l : Layout b S k d) (z : Size b S r)
    (fit : ∀ i,r i≤d i) : Layout b S k r :=
  ⟨l.count,l.fast,z,l.all.mono fun i=>Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (fit i))⟩
#print axioms packVector
#print axioms CutCode.other
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel
variable {X Y : ι→Type} {P : ∀ i,Pack (X i)} {Q : ∀ i,Pack (Y i)}
    {f : ∀ i,Focus (P i) (n i)}

theorem Size.eq (h : Size b S n) (e : ∀ i,n i=g i) : Size b S g :=
  h.smaller (h.raw.congr e) fun i=>Nat.le_of_eq (e i).symm

theorem cutTop (P : ∀ i,Pack (X i))
    (l : Size b S (fun i=>(Pack.bit.pair (P i)).bits)) :
    CutCode b S (fun i=>Focus.top (P i)) := by
  refine ⟨l,.wc 1,?_⟩
  intro κ c u t x
  have a : Size b S (fun i=>(P i).bits) := trim l
  exact (packedPair (P:=fun _=>Pack.bit) (Q:=fun j=>P (u j)) x
    (a.transfer t)).trans and_comm

theorem CutCode.skip (h : CutCode b S f)
    (l : Size b S (fun i=>(Pack.bit.pair (P i)).bits)) :
    CutCode b S (fun i=>(f i).skip) := by
  refine ⟨l,h.ctrl,?_⟩
  intro κ c u t x
  have i₁ := packedPair (P:=fun _=>Pack.bit) (Q:=fun j=>P (u j)) x (h.size.transfer t)
  have i₂ := packedPair (P:=fun _=>Pack.bit) (Q:=fun j=>(f (u j)).other)
    (fun j=>((f (u j)).skip.cut (x j)).1) (h.other.transfer t)
  exact i₁.trans ((and_congr_right fun _=>h.cut t (fun j=>(x j).2)).trans
    (and_assoc.symm.trans (and_congr_left fun _=>i₂.symm)))

theorem CutCode.many {k : ι→Nat} (h : CutCode b S f)
    (l : Layout b S k (fun i=>(P i).bits)) :
    CutCode b S (fun i=>(f i).many (k i)) := by
  refine ⟨l.size.eq (fun _=>(Pack.width ..).symm),l.count.mul h.ctrl,?_⟩
  intro κ c u t x
  have a := l.less h.other (fun i=>Nat.le_trans (Nat.le_add_right ..) (Nat.le_of_eq (f i).bits))
  have d := l.less h.control (fun i=>Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_eq (f i).bits))
  have r₁ := packVector (P:=fun j=>P (u j)) x (l.lift t)
  have r₂ := packVector (P:=fun j=>(f (u j)).other)
    (fun j=>(((f (u j)).many (k (u j))).cut (x j)).1) (a.lift t)
  have r₃ := packVector (P:=fun j=>(f (u j)).controls)
    (fun j=>(((f (u j)).many (k (u j))).cut (x j)).2) (d.lift t)
  have z := h.cut ((FreeReads.scan c (fun i=>k (u i))).next t) (fun j=>x j.i (ix j))
  exact r₁.trans (z.trans (and_congr r₂.symm r₃.symm))

theorem translate (P Q : ∀ i,Pack (X i)) (L : Size b S (fun i=>(P i).bits))
    (same : ∀ i,(P i).bits=(Q i).bits)
    (change : ∀ x,Packed b S P x → Packed b S Q x) (a : b.WordIn S y) :
    b.WordIn S (fun i=>exchange (P i) (Q i) (y i)) := by
  let z i := (P i).get (y i%2^(P i).bits)
  have valWord : Packed b S P z := (a.residue L.capacity).congr fun i=>
     ((P i).right _ (Nat.mod_lt _ (Nat.two_pow_pos _))).symm
  exact ((a.div L.capacity).mul (L.eq same).capacity).add (change z valWord)

theorem CutCode.order (h : CutCode b S f) (G : Size b S g)
    (room : ∀ i,(P i).bits≤g i) :
    Addressable b S g (fun i=>(f i).order (room i)) := by
  let a := FreeReads.scan b (fun i=>2^g i)
  let p₀ (j:Lane g) := P j.i
  let q (j:Lane g) := (f j.i).chart
  have e (x : ∀ j:Lane g,X j.i) :
      Packed (b.scan (fun i=>2^g i)) (fun j=>S j.i) p₀ x ↔ Packed (b.scan (fun i=>2^g i)) (fun j=>S j.i) q x := by
    exact (h.cut a x).trans (packedPair (P:=fun j:Lane g=>(f j.i).other)
      (Q:=fun j:Lane g=>(f j.i).controls) (fun j=>(f j.i).cut (x j))
      (h.control.transfer a)).symm
  exact ⟨translate q p₀ (h.size.transfer a) (fun _=>rfl) (fun x=>(e x).mpr) G.index,
    translate p₀ q (h.size.transfer a) (fun _=>rfl) (fun x=>(e x).mp) G.index⟩

#print axioms cutTop
#print axioms CutCode.many
#print axioms CutCode.order
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel

omit F in
theorem packSame {X : Type} (a d : Pack X) (h : a.bits=d.bits) (y : a.put=d.put)
    (z : a.get=d.get) : a=d := by
  cases a;cases d;simp only at h y z;subst_vars;rfl

def gFocus {X : Type} (x : Pack X) (q u r : Nat) :=
  ((((Focus.top x).many r).skip.many u).many q)

omit F in
theorem chartEq {X : Type} (x : Pack X) (q u r : Nat) :
    Guards.grouped x q u r = (gFocus x q u r).chart :=
  packSame _ _ (Guards.same ..) rfl rfl

omit F in
theorem guardOrd {X : Type} (x : Pack X) (q u r g : Nat)
    (fit : (Guards.ordinary x q u r).bits ≤ g) :
    Guards.order x q u r fit = (gFocus x q u r).order fit := by
  unfold Guards.order
  simp only [chartEq,Focus.order,Guards.ordinary]

variable {v : ι→Instance F.K} {h : ι→Nat}
theorem guardRank (s : ShapeFacts b S g h v) :
    Addressable b S g (fun i=>Guards.guardOrder (v i) (h i) (s.room i)) := by
  have A := cutTop (fun i=>(v i).forest.pack) s.guard.unit
  have B := A.many s.guard
  have C := B.skip s.page.unit
  have D := C.many s.page
  have E := D.many s.strip.reg
  have p := E.order s.size (fun i=>Guards.room _ _ (s.room i))
  have eq : (fun i=>Guards.guardOrder (v i) (h i) (s.room i)) =
      (fun i=>(gFocus (v i).forest.pack (2^h i) (v i).U (v i).G).order
         (Guards.room _ _ (s.room i))) := by
    funext i; exact guardOrd ..
  rw [eq]
  exact p

open Query Emit
variable [Char0] (j : ι→Domain) (tag : ι→Stage.Tag)
local notation "B" => base mode j tag
local notation "U" => fun i=>activeSpan (j i)
local notation "V" => fun i=>model (F:=F) (j i) (tag i)
local notation "G" => fun i=>Meter.g (level (j i))
local notation "H" => fun i=>homes (j i)
local notation "M" => fun i=>heightIndex (level (j i))
local notation "Inv" => division (F:=F)

theorem guardWalshPay (back : Bool) : Paid (B) (U) (G)
    (fun i=>(terminal (Inv) (level (j i)) (large (j i))
      (Guards.actualOrder (Inv) (level (j i)) (large (j i))) (tag i).low back).rows) := by
  let s : ShapeFacts (B) (U) (G) (H) (V) := actualShape j tag
  have W : (B).WordIn (U) (fun i=>width (level (j i)) ((M) i)) := by
    refine ((s.strip.page.count.mul (s.page.count.mul s.guard.count)).div (.wc 2)).congr ?_
    intro i
    have e : 2*width (level (j i)) ((M) i) = 2^((H) i)*(((V) i).U*((V) i).G) :=
      Guards.actualCount (Inv) _ (large (j i)) (tag i).low
    exact (congrArg (·/2) e.symm).trans (Nat.mul_div_cancel_left _ (by decide))
  exact forward s.size W (fun i=>(actual (level (j i)) (large (j i)) ((M) i)
    (Nat.le_refl _)).1) (guardRank s) (fun i=>2*((G) i)) back

theorem guardWalshStep (k : Nat) (lt : k=1 ∨ k=4) (kind : ∀ i,(tag i).kind=2)
    (slot : ∀ i,(tag i).slot=k) :
    Step (F:=F) mode j tag := by
  apply liftStep
  suffices e : (fun i=>(chunk (F:=F) (j i) (tag i)).rows) =
      (fun i=>(terminal (Inv) (level (j i)) (large (j i))
        (Guards.actualOrder (Inv) (level (j i)) (large (j i))) (tag i).low (decide (k=1))).rows)
      by rw [e];exact guardWalshPay j tag _
  funext i
  simp only [chunk,Stage.decode,kind,slot]
  rcases lt with rfl|rfl <;> rfl

theorem guardStep (k : Nat) (lt : k≤6) (kind : ∀ i,(tag i).kind=2)
    (slot : ∀ i,(tag i).slot=k) : Step (F:=F) mode j tag := by
  rcases (show (k=0 ∨ k=5 ∨ k=6) ∨ (k=2 ∨ k=3) ∨ (k=1 ∨ k=4) by omega) with a|a|a
  · exact guardSignStep j tag k a kind slot
  · exact guardScaleStep j tag k a kind slot
  · exact guardWalshStep j tag k a kind slot

#print axioms guardRank
#print axioms guardWalshPay
#print axioms guardStep
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel
open Start
structure Mapping where
  X : Type
  pack : Pack X
  edit : Edit X

namespace Mapping
def twin (a : Mapping) := mk (a.X × a.X) a.pack.double (pairEdit a.edit)
def keep (a : Mapping) := mk (Bool × a.X) (Pack.bit.pair a.pack) (keepPage a.edit)
def next (a : Mapping) := a.twin.twin.twin.twin.twin.twin.twin.twin.keep
def up (a : Mapping) : Nat→Mapping
  | 0=>a
  | n+1=>(up a n).next

omit F in
theorem upBits (a : Mapping) (i : Nat) (width : a.pack.bits = bits i) (k : Nat) :
    (a.up k).pack.bits=bits (i+k) := by
  induction k with
  | zero=>exact width
  | succ k ih=>
    rw [up,←Nat.add_assoc,bitsStep]
    simp only [next,twin,keep,Pack.pair,Pack.bit,Pack.double]
    omega

def count (a : Mapping) := 2^a.pack.bits
def record (a : Mapping) (x : a.X) :=
  (a.edit x).1.toNat*a.count+a.pack.put (a.edit x).2
def cells (a : Mapping) := Tape.tab a.count (fun j=>a.record (a.pack.get j))

end Mapping

structure EditCode (b : Bench mode ι) (S : ι→Nat) (p₀ : ι→Mapping) : Prop where
  size : Size b S (fun i=>(p₀ i).pack.bits)
  act : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} (_ : c.FreeReads b u)
    (x : ∀ j,(p₀ (u j)).X),
    Packed c (fun j=>S (u j)) (fun j=>(p₀ (u j)).pack) x →
      BitIn c (fun j=>S (u j)) (fun j=>((p₀ (u j)).edit (x j)).1) ∧
      Packed c (fun j=>S (u j)) (fun j=>(p₀ (u j)).pack)
        (fun j=>((p₀ (u j)).edit (x j)).2)

namespace EditCode
variable {d : ι→Mapping}

theorem save (h : EditCode b S d) (sm : Small S (fun i=>(d i).count)) :
    b.PolyMoves S (.a w) (fun i=>(d i).cells) := by
  let n i := (d i).count
  let t := FreeReads.scan b n
  let x (i:During n) := (d i.i).pack.get i.j
  have src : Packed (b.scan n) (fun i=>S i.i) (fun i=>(d i.i).pack) x :=
    (scanIndex h.size.capacity).congr fun i=>((d i.i).pack.right _ i.hj).symm
  obtain ⟨flag,addr⟩ := h.act t x src
  exact tabPoly (t:=w) h.size.capacity sm (fun i j=>(d i).record ((d i).pack.get j))
    ((flag.mul (h.size.capacity.transfer t)).add addr).dry

theorem load (l : Size b S (fun i=>(d i).pack.bits))
    (bank : b.PolyMoves S (.a w) (fun i=>(d i).cells)) :
    EditCode b S d := by
  refine ⟨l,?_⟩
  intro κ c u t x a
  have cap := (l.transfer t).capacity
  have flag : Small c.size (fun j=>((d (u j)).edit (x j)).1.toNat) :=
    (Small.const _ 1).mono fun j=>by cases ((d (u j)).edit (x j)).1 <;> decide
  have dest : Small c.size (fun j=>(d (u j)).pack.put ((d (u j)).edit (x j)).2) :=
    cap.small.mono fun _=>Nat.le_of_lt (Pack.bound _ _)
  have res : c.WordIn (fun j=>S (u j)) (fun j=>(d (u j)).record (x j)) := by
    refine ⟨((bank.transfer t).look a.dry).congr ?_,(flag.mul cap.small).add dest⟩
    intro i; simp only [Mapping.cells,Mapping.count,Tape.look_tab,ite_eq_left ((d (u i)).pack.bound _),Pack.left]
  exact ⟨(res.div cap).congr fun _=>Port.div_at _ (Pack.bound _ _),
    (res.residue cap).congr fun _=>Port.mod_at _ (Pack.bound _ _)⟩

theorem twin (h : EditCode b S d) : EditCode b S (fun i=>(d i).twin) := by
  have l := h.size
  refine ⟨⟨l.raw.add l.raw,l.fast.add l.fast,(l.room.mul l.room).mono
    (fun i=>Nat.le_of_eq (Nat.pow_add ..))⟩,?_⟩
  intro κ c u t x a
  let q j := (d (u j)).pack
  have z := (packedPair (P:=q) (Q:=q) (fun j=>(x j).swap) (l.transfer t)).mp a
  obtain ⟨r,r'⟩ := h.act t (fun j=>(x j).2) z.1
  obtain ⟨f,f'⟩ := h.act t (fun j=>(x j).1) z.2
  exact ⟨bx f r,(r'.mul ((l.transfer t).capacity)).add f'⟩

theorem keep (h : EditCode b S d) : EditCode b S (fun i=>(d i).keep) := by
  have l := h.size
  refine ⟨⟨(WordIn.wc 1).add l.raw,(Small.const _ 1).add l.fast,
    ((Small.const _ 2).mul l.room).mono (fun i=>Nat.le_of_eq (Nat.pow_add 2 1 _))⟩,?_⟩
  intro κ c u t x a
  have z := (packedPair (P:=fun _=>Pack.bit) (Q:=fun j=>(d (u j)).pack) x (l.transfer t)).mp a
  obtain ⟨r,r'⟩ := h.act t (fun j=>(x j).2) z.2
  exact ⟨r,(z.1.mul ((l.transfer t).capacity)).add r'⟩

theorem next (h : EditCode b S d) : EditCode b S (fun i=>(d i).next) :=
  h.twin.twin.twin.twin.twin.twin.twin.twin.keep
#print axioms load
#print axioms save
#print axioms next
end EditCode
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel

structure Tower (b : Bench mode ι) (S r k : ι→Nat) : Prop where
  offset : b.WordIn S r
  steps : b.WordIn S k
  time : Small S (fun i=>r i+k i)
  wide : Small b.size (fun i=>2^(8*(r i+k i)))
  outer : Small b.size (fun i=>2^bits (r i+k i))
  fast : Small S (fun i=>2^bits (r i+k i))

variable {r k : ι→Nat}
theorem Tower.speed (h : Tower b S r k) : Small S k :=
  h.time.mono fun _=>Nat.le_add_left ..
theorem Tower.size {κ : Type} {c : Bench mode κ} {u : κ→ι} {j : κ→Nat}
    (h : Tower b S r k) (t : c.FreeReads b u) (idx : c.WordIn (fun i=>S (u i)) j)
    (lt : ∀ i,j i≤k (u i)) : Size c (fun i=>S (u i)) (fun i=>bits (r (u i)+j i)) := by
  have L (i : κ) := Nat.add_le_add_left (lt i) (r (u i))
  have fit (i : κ) := Nat.pow_le_pow_right (by decide : 0<2) (bitsLe (L i))
  have g := (h.time.reindex u).mono L
  have a := ((h.wide.reindex u).trans t.covers).mono (fun i=>
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 (L i)))
  exact ⟨bitsCode ((h.offset.transfer t).add idx) g a,
    (h.fast.reindex u).mono fun i=>Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (fit i),
    ((h.outer.reindex u).trans t.covers).mono fit⟩

theorem selfReads (b : Bench mode ι) : b.FreeReads b id := ⟨Can.id,Small.self _⟩

theorem EditCode.up {d : ι→Mapping} (h : EditCode b S d)
    (width : ∀ i,(d i).pack.bits=bits (r i)) (t : Tower b S r k) :
    EditCode b S (fun i=>(d i).up (k i)) := by
  let state i j := ((d i).up j).cells
  have sz := t.size (selfReads b) t.steps (fun _=>Nat.le_refl _)
  refine EditCode.load (sz.eq (fun i=>((d i).upBits _ (width i) (k i)).symm)) ?_
  refine loopPoly (t:=.a w) t.steps t.speed state (h.save (t.fast.mono ?_)) ?_
  · intro i;unfold Mapping.count; rw [width]
    exact Nat.pow_le_pow_right (by decide) (bitsLe (Nat.le_add_right ..))
  · let tr := FreeReads.climbs (t:=.a w) b k state
    have j := climbIndex (t:=.a w) t.steps state
    have prev := t.size tr j (fun i=>Nat.le_of_lt i.hj)
    have ob := EditCode.load (d:=fun i:During k=>(d i.i).up i.j)
      (prev.eq (fun i=>((d i.i).upBits _ (width i.i) i.j).symm))
      (PolyMoves.token (t:=.a w) b k S state)
    refine ob.next.save ((t.fast.reindex During.i).mono ?_)
    intro i
    change 2^((d i.i).up (i.j+1)).pack.bits ≤ _
    rw [Mapping.upBits _ _ (width i.i)]
    exact Nat.pow_le_pow_right (by decide) (bitsLe (Nat.add_le_add_left i.hj _))

open Query Emit
variable (j : ι→Domain) (tag : ι→Stage.Tag)
local notation "Bn" => base mode j tag
local notation "U" => fun i=>activeSpan (j i)
local notation "M" => fun i=>heightIndex (level (j i))

theorem tower (R : (Bn).WordIn (U) r) (K : (Bn).WordIn (U) k)
    (eq : ∀ i,r i+k i=(M) i) : Tower (Bn) (U) r k := by
  let a := keyAxis (F:=F) (mode:=mode) j tag
  have d := ((a.leaves.mul (.wc 256)).sub (.wc 1)).div (.wc 255)
  have w : (core mode j tag).PolyWord (fun i=>2^bits ((M) i)) := by
    apply a.power d
    intro i
    have t := (dimensions _ (large (j i))).2.2.1
    have s := ceilAtMost (level (j i))
    omega
  refine ⟨R,K,a.m.small.mono (fun i=>Nat.le_of_eq (eq i)),?_,?_,?_⟩
  · exact (intoBase j tag a.leaves).small.mono (fun i=>by rw [eq];exact Nat.le_refl _)
  · exact (intoBase j tag w).small.mono (fun i=>by rw [eq];exact Nat.le_refl _)
  · exact w.small.mono (fun i=>by rw [eq];exact Nat.le_refl _)
#print axioms tower
#print axioms EditCode.up
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel
open Start
def opMap (a : Atom F.K) (f : Edit a.X) : Mapping := ⟨a.X,a.pack,f⟩
def runMap {a : Atom F.K} {n : Nat} (f : Start.Frame a n) (k : Nat) :=
  opMap a (match k with | 0=>f.f | 1=>f.g | 2=>f.h | _=>f.j)

theorem runMapCast {a : Atom F.K} {m n : Nat} (f : Start.Frame a n) (k : Nat)
    (h : Start.Frame a m = Start.Frame a n) (e : m=n) :
    runMap (h.mpr f) k = runMap f k := by subst m;rfl

theorem runMapUp {a : Atom F.K} {n : Nat} (f : Start.Frame a n) (k : Nat) :
    runMap f.up k = (runMap f k).next := by
  let t := f.double.double.double.double.double.double.double.double.parent
  have change {s u : Nat} (b : Start.Frame a.extend s) (h : s=u) :
      runMap (h ▸ b : Start.Frame a.extend u) k = runMap b k := by subst u;rfl
  unfold Start.Frame.up
  refine Eq.trans (change t (u:=n*256) (by omega)) ?_
  match k with
  | 0 | 1 | 2 | _+3=>rfl

theorem runMapEq (m k : Nat) : runMap (Start.frame (K:=F.K) m) k =
    (runMap (Start.initial (K:=F.K)) k).up m := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    erw [Mapping.up,←ih,Start.frame,runMapCast _ _ _ (congrArg ((2:Nat)^·) (Nat.mul_succ 8 m)),
       runMapCast (Start.frame (K:=F.K) m).up k _ (show 2^(8*m+8)=2^(8*m)*256 from Nat.pow_add 2 (8*m) 8),runMapUp]

theorem leafCode (k : Nat) : EditCode b S (fun _=>runMap (Start.initial (K:=F.K)) k) := by
  refine ⟨⟨.wc 1,Small.const _ 1,Small.const _ 2⟩,?_⟩
  intro κ c u t x y
  have z : BitIn c (fun i=>S (u i)) (fun i=>x i) := y
  match k with
  | 0=>exact ⟨z,z⟩
  | 1=>exact ⟨bn z,bn z⟩
  | 2=>exact ⟨z,bn z⟩
  | _+3=>exact ⟨WordIn.wc 0,bn z⟩

open Query Emit
variable (j : ι→Domain) (tag : ι→Stage.Tag)
local notation "Bn" => base mode j tag
local notation "U" => fun i=>activeSpan (j i)
local notation "M" => fun i=>heightIndex (level (j i))

theorem leadCode (k : Nat) : EditCode (Bn) (U) (fun i=>runMap (Start.frame (K:=F.K) ((M) i)) k) := by
  simp only [runMapEq]
  exact (leafCode k).up (r:=fun _=>0) (fun _=>rfl)
    (tower j tag (.wc 0) (intoBase j tag (keyAxis j tag).m) (fun _=>Nat.zero_add _))
#print axioms leadCode
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel
open Start
structure Pass (b : Bench mode ι) (S : ι→Nat) {X Y : ι→Type} (P : ∀ i,Pack (Y i))
    (proj : ∀ i,X i→Y i) (f : ∀ i,Edit (X i)) : Prop where
  act : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} (_ : c.FreeReads b u)
    (x : ∀ j,X (u j)),
    Packed c (fun j=>S (u j)) (fun j=>P (u j)) (fun j=>proj (u j) (x j)) →
      BitIn c (fun j=>S (u j)) (fun j=>(f (u j) (x j)).1) ∧
      Packed c (fun j=>S (u j)) (fun j=>P (u j))
        (fun j=>proj (u j) (f (u j) (x j)).2)

variable {X Y : ι→Type} {P : ∀ i,Pack (Y i)}
    {proj : ∀ i,X i→Y i} {f : ∀ i,Edit (X i)}

theorem Pass.keep (h : Pass b S P proj f) (l : Size b S (fun i=>(P i).bits)) :
    Pass b S (fun i=>Pack.bit.pair (P i))
      (X:=fun i=>Bool × X i) (fun i x=>(x.1,proj i x.2)) (fun i=>keepPage (f i)) := by
  refine ⟨?_⟩
  intro κ c u t x a
  have z := (packedPair (P:=fun _=>Pack.bit) (Q:=fun j=>P (u j))
    (fun j=>((x j).1,proj (u j) (x j).2)) (l.transfer t)).mp a
  obtain ⟨r,r'⟩ := h.act t (fun j=>(x j).2) z.2
  exact ⟨r,(z.1.mul ((l.transfer t).capacity)).add r'⟩

theorem Pass.many (h : Pass b S P proj f) (l : Layout b S n (fun i=>(P i).bits)) :
    Pass b S (fun i=>(P i).vector (n i))
      (X:=fun i=>Nat→X i) (fun i x j=>proj i (x j.val))
      (fun i=>together (List.range' 0 (n i)).reverse (f i)) := by
  refine ⟨?_⟩
  intro κ c u t x a
  let m i := n (u i)
  let p₀ i := P (u i)
  have z := unpack (P:=p₀) (n:=m) (f:=fun i j=>proj (u i) (x i j)) (l.lift t) a
  obtain ⟨r,r'⟩ := h.act ((FreeReads.scan c m).next t) (fun j=>x j.i j.j) z
  exact joint (P:=p₀) (n:=m) (f:=fun i=>f (u i)) (u:=x) (toY:=fun i=>proj (u i)) (l.lift t) r r'

variable {a : ι→Atom F.K} {U G q : ι→Nat} {edit : ∀ i,Edit (a i).X}
def ag (a : Atom F.K) := Pack.bit.pair a.pack
def ap (a : Atom F.K) (G : Nat) := Pack.bit.pair ((ag a).vector G)
structure Grid (b : Bench mode ι) (S : ι→Nat) (a : ι→Atom F.K) (U G q : ι→Nat) : Prop where
  guard : Layout b S G (fun i=>(ag (a i)).bits)
  page : Layout b S U (fun i=>(ap (a i) (G i)).bits)
  bank : Layout b S q (fun i=>((a i).codec (U i) (G i)).bits)

theorem cell (sz : Grid b S a U G q) (h : EditCode b S (fun i=>opMap (a i) (edit i))) :
    Pass b S (fun i=>(a i).codec (U i) (G i))
      (X:=fun i=>(a i).Index (U i) (G i))
      (fun i x=>((a i).codec (U i) (G i)).get x.val)
      (fun i=>(a i).signedCell (U i) (G i) (edit i)) := by
  have start : Pass b S (fun i=>(a i).pack) (fun _=>id) edit := ⟨h.act⟩
  have first := (start.keep h.size).many sz.guard
  have next := (first.keep (trim sz.page.unit)).many sz.page
  refine ⟨?_⟩
  intro κ c u t x l
  let j i := a (u i)
  let z i := (j i).decode (U (u i)) (G (u i)) (x i)
  let p₀ i := (j i).codec (U (u i)) (G (u i))
  have eq (i:κ) : (p₀ i).put ((p₀ i).get (x i).val) =
      ((j i).encode (U (u i)) (G (u i)) (z i)).val :=
    ((p₀ i).right _ (x i).isLt).trans (congrArg Fin.val ((j i).encodeDecode _ _ (x i))).symm
  obtain ⟨neg,v⟩ := next.act t z (l.congr eq)
  exact ⟨neg,v.congr fun i=>((p₀ i).right _ (((j i).signedCell _ _ (edit (u i)) (x i)).2.isLt)).symm⟩

#print axioms cell
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel
open Start
theorem atomPull (a : Atom F.K) (U G q : Nat) (e : Edit a.X) (j : Nat) :
    a.pull U G q e j = j / 2^(a.chart U G q).bits * 2^(a.chart U G q).bits +
      (a.chart U G q).put (a.registers U G q (a.signs U G q e (a.read U G q j)).2) := by
  let z := a.read U G q j
  let f := keepPage (a.signedCell U G e)
  have pages : (fun i=>((a.signs U G q e z).2 i).1) = fun i=>(z i).1 := by
    funext i
    by_cases p : i∈List.range' 0 q
    · have e₁ := congrArg Prod.fst (byIndex _ (List.nodup_range' 1) f z i p)
      exact e₁
    · exact congrArg Prod.fst (together_out _ f z i p)
  have eq := congrArg (· / 2^(a.chart U G q).bits) (a.unpad U G q j)
  simp only [Atom.slot,Port.div_at _ (Pack.bound _ _)] at eq
  unfold Atom.pull Atom.slot
  rw [pages,eq]

variable {a : ι→Atom F.K} {U G q : ι→Nat} {edit : ∀ i,Edit (a i).X}
theorem atomPay (lim : Size b S g) (sz : Grid b S a U G q)
    (h : EditCode b S (fun i=>opMap (a i) (edit i)))
    (fit : ∀ i,(a i).width (U i) (G i) (q i) ≤ g i) :
    Paid b S g (fun i=>((a i).signBox (U i) (G i) (q i) (edit i) (fit i) (2*g i)).rows) := by
  let t := FreeReads.scan b (fun i=>2^g i)
  let l := sz.bank.lift t
  let A (j:Lane g) := a j.i
  let z (j:Lane g) := (A j).read (U j.i) (G j.i) (q j.i) j.j
  let D (j:Lane g) := (A j).signs (U j.i) (G j.i) (q j.i) (edit j.i) (z j)
  let Y (j:Lane g) := (A j).registers (U j.i) (G j.i) (q j.i) (z j)
  let Z (j:Lane g) := (A j).registers (U j.i) (G j.i) (q j.i) (D j).2
  let P (j:Lane g) := (A j).codec (U j.i) (G j.i)
  let f (j:Lane g) := keepPage ((A j).signedCell (U j.i) (G j.i) (edit j.i))
  have sz₀ : Size (b.scan (fun i=>2^g i)) (fun j=>S j.i)
      (fun j=>(A j).chart (U j.i) (G j.i) (q j.i)|>.bits) :=
    l.size.eq (fun _=>(Pack.width ..).symm)
  have src := (scanIndex lim.capacity).residue sz₀.capacity
  have input := (packVector (P:=P) Y l).mp (src.congr (fun j=>by
    dsimp only [Y,z,Atom.read]
    rw [Atom.registersStrip]
    exact (((A j).chart (U j.i) (G j.i) (q j.i)).right _ (Nat.mod_lt _ (Nat.two_pow_pos _))).symm))
  let m (j:Lane g) := q j.i
  let c := b.scan (fun i=>2^g i)
  obtain ⟨neg,addr⟩ := (cell sz h).act ((FreeReads.scan c m).next t)
    (fun i=>(z i.i i.j).2) input
  have e (j:During m) : (D j.i).2 j.j=(f j.i (z j.i j.j)).2 :=
    byIndex _ (List.nodup_range' 1) _ _ _ (List.mem_range'.mpr ⟨j.j,j.hj,by simp⟩)
  have out := (packVector (P:=P) Z l).mpr (addr.congr fun j=>congrArg
    (fun x=>(P j.i).put ((P j.i).get x.2.val)) (e j).symm)
  have r : Rank b S g (fun i=>(a i).pull (U i) (G i) (q i) (edit i)) :=
    ((((scanIndex lim.capacity).div sz₀.capacity).mul sz₀.capacity).add out).congr
      fun _=>(atomPull ..).symm
  have coeff : BitIn c (fun j=>S j.i) (fun j=>(D j).1) :=
    (parityCode l.count l.fast (f:=fun j u=>(f j (z j u)).1) neg).congr
      (fun _=>(fwdCount ..).symm)
  exact unitPay (gn:=fun i=>(a i).coeff (U i) (G i) (q i) (edit i))
    lim (.wc 0) (fun _=>Nat.zero_le _) r (signedGain coeff)

#print axioms atomPull
#print axioms atomPay
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel
open Start
theorem Layout.eq {d : ι→Nat} (h : Layout b S n y) (e : ∀ i,y i=d i) : Layout b S n d :=
  h.less (h.unit.eq e) fun i=>Nat.le_of_eq (e i).symm

theorem makeGrid {a : ι→Atom F.K} {h : ι→Nat} {v : ι→Instance F.K}
    (s : ShapeFacts b S g h v) (eq : ∀ i,(v i).forest.pack.bits = (a i).pack.bits) :
    Grid b S a (fun i=>(v i).U) (fun i=>(v i).G) (fun i=>2^h i) := by
  have one (i:ι) : GuardBits (v i)=(ag (a i)).bits := congrArg (1+·) (eq i)
  have two (i:ι) : UpperBits (v i)=(ap (a i) (v i).G).bits := by
    simp only [UpperBits,ap,ag,Pack.pair,Pack.width,eq]
  refine ⟨s.guard.eq one,s.page.eq two,s.strip.reg.eq (fun i=>?_)⟩
  change ((pagePack (v i)).vector (v i).U).bits = ((ap (a i) (v i).G).vector (v i).U).bits
  rw [Pack.width,Pack.width]
  exact congrArg (_*·) (two i)

theorem leafSize (m : Nat) : (Start.leaves F.K m).pack.bits = bits m := by
  have e := congrArg (fun p=>p.pack.bits) (runMapEq (F:=F) m 0)
  exact e.trans (((runMap (Start.initial (K:=F.K)) 0).upBits 0 rfl m).trans
    (congrArg bits (Nat.zero_add _)))

def doing {a : Atom F.K} {n : Nat} (s : Start.Frame a n) (k : Nat) :=
  match k with | 0=>s.f | 1=>s.g | 2=>s.h | _=>s.j

open Query Emit
variable [Char0] (j : ι→Domain) (tag : ι→Stage.Tag)
local notation "B" => base mode j tag
local notation "U" => fun i=>activeSpan (j i)
local notation "V" => fun i=>model (F:=F) (j i) (tag i)
local notation "G" => fun i=>Meter.g (level (j i))
local notation "H" => fun i=>homes (j i)
local notation "M" => fun i=>heightIndex (level (j i))
local notation "Inv" => division (F:=F)
local notation "A" => fun i=>Start.leaves F.K ((M) i)

theorem leadStep (k : Nat) (lt : k≤3) (kind : ∀ i,(tag i).kind=0)
    (slot : ∀ i,(tag i).slot=k) : Step (F:=F) mode j tag := by
  let s : ShapeFacts (B) (U) (G) (H) (V) := actualShape j tag
  have eq (i:ι) : ((V) i).forest.pack.bits = ((A) i).pack.bits :=
    (countDigits (halfLaw (Inv)) (tag i).low ((M) i)).trans (leafSize _).symm
  let fit i := fitsSeed (Inv) (level (j i)) (large (j i))
  let edit i := doing (Start.frame (K:=F.K) ((M) i)) k
  have pay := atomPay (a:=A) (edit:=edit) s.size (makeGrid s eq) (leadCode j tag k) fit
  apply liftStep
  suffices e : (fun i=>(chunk (F:=F) (j i) (tag i)).rows) =
      (fun i=>(((A) i).signBox ((V) i).U ((V) i).G (2^((H) i)) (edit i) (fit i)
        (2*((G) i))).rows) by rw [e];exact pay
  funext i
  simp only [chunk,Stage.decode,kind,slot]
  rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl <;> rfl
#print axioms leadStep
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section

open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
open Query
namespace Emit

variable [Char0]
theorem fromMerge (merge : ∀ k,k<4 → Branch (F:=F) mode 1 k) : Wraps (F:=F) mode := by
  refine wrappers ?_ merge ?_
  · intro k hk ι j z _ kind slot _
    exact Wrap.leadStep j z k (Nat.le_of_lt_succ hk) kind slot
  · intro k hk ι j z _ kind slot _
    exact Wrap.guardStep j z k (Nat.le_of_lt_succ hk) kind slot
#print axioms fromMerge
end Emit
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section

open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
open Query
namespace Emit

open AxisTensor Modulus Parcel DigitArith ReelKit Spectral SumRing Festival PlainAxis Dual
open Pro9.B10.Q64
variable [Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]

theorem fromInner (ops : ∀ mode, Wraps (F:=F) mode)
    (inner : ∀ mode, Inner (F:=F) mode) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) :=
  fromRows (fun mode=>rows (ops mode) (live (inner mode)))

theorem fromInnerMerge (merge : ∀ mode k, k<4 → Branch (F:=F) mode 1 k)
    (inner : ∀ mode, Inner (F:=F) mode) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) :=
  fromInner (fun mode=>fromMerge (merge mode)) inner

#print axioms fromInnerMerge
end Emit
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel

structure Slice where
  X : Type
  pack : Pack X
  n : Nat
  focus : Focus pack n

namespace Slice
def twin (p : Slice) : Slice := ⟨p.X × p.X,p.pack.double,2*p.n,p.focus.twin⟩
def keep (p : Slice) : Slice := ⟨Bool × p.X,Pack.bit.pair p.pack,p.n,p.focus.skip⟩
def next (p : Slice) := p.twin.twin.twin.twin.twin.twin.twin.twin.keep
def up (p : Slice) : Nat→Slice
  | 0=>p
  | j+1=>(p.up j).next
end Slice

variable {z₀ : Pattern F.K} {u₀ : F.K} {n₀ m₀ : Nat}
def bandMap (d : Band z₀ u₀ n₀) (sw : Bool) := opMap z₀.goal (d.edit sw)
def bandSlice (d : Band z₀ u₀ n₀) : Slice := ⟨z₀.X,z₀.pack,n₀,d.focus⟩
def both (sw : Bool) (d : Band z₀ u₀ n₀) := (bandMap d sw,bandSlice d)
def nextBoth (x : Mapping × Slice) := (x.1.next,x.2.next)

theorem bothCast (sw : Bool) (d : Band z₀ u₀ n₀) (r : Band z₀ u₀ m₀=Band z₀ u₀ n₀)
    (e : m₀=n₀) : both sw (r.mpr d) = both sw d := by subst m₀;rfl

theorem bothUp (sw : Bool) (d : Band z₀ u₀ n₀) :
    both sw d.extend = nextBoth (both sw d) := by
  unfold Band.extend
  erw [bothCast _ _ _ (show 256*n₀=2*(2*(2*(2*(2*(2*(2*(2*n₀))))))) by omega)]
  rfl

theorem bothOver (sw : Bool) (d : Band z₀ u₀ n₀) (m : Nat) :
    both sw (d.over m) = ((bandMap d sw).up m,(bandSlice d).up m) := by
  induction m with
  | zero=>
    erw [Band.over,bothCast _ _ _ (congrArg (·*n₀) (Nat.pow_zero 256)),bothCast _ _ _ (Nat.one_mul n₀)]
    rfl
  | succ m ih=>
    erw [Band.over,bothCast _ _ _ (congrArg (·*n₀) (show 256^(m+1)=256*256^m from Nat.pow_succ')),
      bothCast _ _ _ (Nat.mul_assoc 256 (256^m) n₀),bothUp,ih]
    rfl

theorem bothParent (sw : Bool) (e : u₀+u₀=1) (low : Low) (i m : Nat) :
    let z := baseBand e (eight (Forest.tree e low i))
    both sw (parentBand e low i m) = ((bandMap z sw).up (m-(i+1)),(bandSlice z).up (m-(i+1))) := by
  intro z
  unfold parentBand
  simp only
  erw [bothCast _ _ _ (Nat.mul_one (256^(m-(i+1)))).symm]
  exact bothOver _ _ _
  rw [Nat.mul_one]
#print axioms bothParent
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel
variable {X Y : ι→Type} {P : ∀ i,Pack (X i)} {Q : ∀ i,Pack (Y i)}
    {f : ∀ i,Focus (P i) (n i)}

theorem CutCode.twin (h : CutCode b S f) : CutCode b S (fun i=>(f i).twin) := by
  have d := h.size
  refine ⟨⟨d.raw.add d.raw,d.fast.add d.fast,(d.room.mul d.room).mono
    (fun i=>Nat.le_of_eq (Nat.pow_add ..))⟩,(WordIn.wc 2).mul h.ctrl,?_⟩
  intro κ c u t x
  let pi j := P (u j)
  let po j := (f (u j)).other
  let pc j := (f (u j)).controls
  have a₀ := packedPair (P:=pi) (Q:=pi) (fun j=>(x j).swap) (h.size.transfer t)
  have a₁ := packedPair (P:=po) (Q:=po) (fun j=>((f (u j)).twin.cut (x j)).1.swap)
    (h.other.transfer t)
  have a₂ := packedPair (P:=pc) (Q:=pc) (fun j=>((f (u j)).twin.cut (x j)).2.swap)
    (h.control.transfer t)
  have l := h.cut t (fun j=>(x j).2)
  have r := h.cut t (fun j=>(x j).1)
  constructor
  · intro z
    obtain ⟨u,v⟩ := a₀.mp z
    obtain ⟨e,h⟩ := l.mp u
    obtain ⟨m,n⟩ := r.mp v
    exact ⟨a₁.mpr ⟨e,m⟩,a₂.mpr ⟨h,n⟩⟩
  · rintro ⟨u,v⟩
    obtain ⟨e,h⟩ := a₁.mp u
    obtain ⟨m,n⟩ := a₂.mp v
    exact a₀.mpr ⟨l.mpr ⟨e,m⟩,r.mpr ⟨h,n⟩⟩

abbrev SliceCode (b : Bench mode ι) (S : ι→Nat) (v : ι→Slice) :=
  CutCode b S (fun i=>(v i).focus)

theorem SliceCode.twin {v : ι→Slice} (h : SliceCode b S v) :
    SliceCode b S (fun i=>(v i).twin) := CutCode.twin h
theorem SliceCode.keep {v : ι→Slice} (h : SliceCode b S v) :
    SliceCode b S (fun i=>(v i).keep) := by
  have l := h.size
  exact h.skip ⟨(WordIn.wc 1).add l.raw,(Small.const _ 1).add l.fast,
    ((Small.const _ 2).mul l.room).mono (fun i=>Nat.le_of_eq (Nat.pow_add 2 1 _))⟩
theorem advance {v : ι→Slice} (h : SliceCode b S v) : SliceCode b S (fun i=>(v i).next) :=
  h.twin.twin.twin.twin.twin.twin.twin.twin.keep

omit F in
theorem Slice.upBits (a : Slice) (i : Nat) (width : a.pack.bits = bits i) (k : Nat) :
    (a.up k).pack.bits=bits (i+k) := by
  induction k with
  | zero=>exact width
  | succ k ih=>
    rw [Slice.up,←Nat.add_assoc,bitsStep]
    simp only [Slice.next,Slice.twin,Slice.keep,Pack.pair,Pack.bit,Pack.double]
    omega

omit F in
theorem Slice.upCount (a : Slice) (width : a.n = 1) (k : Nat) :
    (a.up k).n=2^(8*k) := by
  induction k with
  | zero=>exact width
  | succ k ih=>
    rw [Slice.up,Nat.mul_succ 8 k,Nat.pow_add,show 2^8=256 by rfl]
    simp only [Slice.next,Slice.twin,Slice.keep]
    omega

#print axioms advance
#print axioms Slice.upCount
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel
variable {X Y : ι→Type} {P : ∀ i,Pack (X i)} {Q : ∀ i,Pack (Y i)}
    {f : ∀ i,Focus (P i) (n i)}

def remap {A : Type} (p₀ p₁ : Pack A) :=
  Tape.tab (2^p₀.bits) (fun j=>p₁.put (p₀.get j))

theorem saveMap {R : ∀ i,Pack (X i)} (l : Size b S (fun i=>(P i).bits))
    (sm : Small S (fun i=>2^(P i).bits))
    (op : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} (_ : c.FreeReads b u)
      (x : ∀ j,X (u j)),
      Packed c (fun j=>S (u j)) (fun j=>P (u j)) x →
      Packed c (fun j=>S (u j)) (fun j=>R (u j)) x) :
    b.PolyMoves S (.a w) (fun i=>remap (P i) (R i)) := by
  let n i := 2^(P i).bits
  let x (i:During n) := (P i.i).get i.j
  have a := op (.scan b n) x ((scanIndex l.capacity).congr (fun i=>((P i.i).right _ i.hj).symm))
  exact tabPoly (t:=w) l.capacity sm (fun i j=>(R i).put ((P i).get j)) a.dry

theorem loadMap {R : ∀ i,Pack (X i)} (l : Size b S (fun i=>(R i).bits))
    (bank : b.PolyMoves S (.a w) (fun i=>remap (P i) (R i)))
    {κ : Type} {c : Bench mode κ} {u : κ→ι} (t : c.FreeReads b u) (x : ∀ j,X (u j))
    (a : Packed c (fun j=>S (u j)) (fun j=>P (u j)) x) :
    Packed c (fun j=>S (u j)) (fun j=>R (u j)) x :=
  ⟨((bank.transfer t).look a.dry).congr (fun i=>by
    simp only [remap,Tape.look_tab,ite_eq_left ((P (u i)).bound _),Pack.left]),
    (l.transfer t).room.mono fun _=>Nat.le_of_lt (Pack.bound _ _)⟩

abbrev pairTables := p (.a w) (.a w)
def tables (s : Slice) : pairTables.Cell :=
  (remap s.pack s.focus.chart,remap s.focus.chart s.pack)
variable {v : ι→Slice}
theorem chartPack (h : CutCode b S f)
    {κ : Type} {c : Bench mode κ} {u : κ→ι} (t : c.FreeReads b u) (x : ∀ j,X (u j)) :
    Packed c (fun j=>S (u j)) (fun j=>P (u j)) x ↔
    Packed c (fun j=>S (u j)) (fun j=>(f (u j)).chart) x :=
  (h.cut t x).trans (packedPair (P:=fun j=>(f (u j)).other)
    (Q:=fun j=>(f (u j)).controls) (fun j=>(f (u j)).cut (x j))
    (h.control.transfer t)).symm

theorem sliceSave (h : SliceCode b S v) (sm : Small S (fun i=>2^(v i).pack.bits)) :
    b.PolyMoves S pairTables (fun i=>tables (v i)) :=
  Can.pair (saveMap (P:=fun i=>(v i).pack) (R:=fun i=>(v i).focus.chart)
      h.size sm (fun t x=>(chartPack h t x).mp))
    (saveMap (P:=fun i=>(v i).focus.chart) (R:=fun i=>(v i).pack)
      h.size sm (fun t x=>(chartPack h t x).mpr))

theorem sliceLoad (l : Size b S (fun i=>(v i).pack.bits)) (ctrl : b.WordIn S (fun i=>(v i).n))
    (bank : b.PolyMoves S pairTables (fun i=>tables (v i))) : SliceCode b S v := by
  refine ⟨l,ctrl,?_⟩
  intro κ c u t x
  have cap := l.smaller (ctrl.congr (y:=fun i=>(v i).focus.controls.bits) fun i=>(v i).focus.size.symm)
    fun i=>Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_eq (v i).focus.bits)
  have a := packedPair (P:=fun j=>(v (u j)).focus.other) (Q:=fun j=>(v (u j)).focus.controls)
    (fun j=>(v (u j)).focus.cut (x j)) (cap.transfer t)
  have e := loadMap (P:=fun i=>(v i).pack) (R:=fun i=>(v i).focus.chart) l bank.fst t x
  have g := loadMap (P:=fun i=>(v i).focus.chart) (R:=fun i=>(v i).pack) l bank.snd t x
  exact (Iff.intro e g).trans a
#print axioms sliceSave
#print axioms sliceLoad
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel
open Query Emit
variable (j : ι→Domain) (tag : ι→Stage.Tag)
local notation "Bn" => base mode j tag
local notation "U" => fun i=>activeSpan (j i)
local notation "M" => fun i=>heightIndex (level (j i))
local notation "I" => fun i=>Stage.Tag.depth (tag i)

variable (lt : ∀ i,(tag i).depth<heightIndex (level (j i)))
include lt

theorem depth : (Bn).WordIn (U) (I) :=
  ⟨Can.second.snd.fst,(intoBase j tag (keyAxis j tag).m).small.mono (fun i=>Nat.le_of_lt (lt i))⟩

theorem branchTower : Tower (Bn) (U) (fun i=>(I) i+1) (fun i=>(M) i-((I) i+1)) :=
  let d := (depth (mode:=mode) j tag lt).add (.wc 1)
  tower j tag d ((intoBase j tag (keyAxis j tag).m).sub d)
    (fun i=>Nat.add_sub_of_le (lt i))

variable [Char0]
local notation "V" => fun i=>model (F:=F) (j i) (tag i)
local notation "Inv" => division (F:=F)
local notation "E" => halfLaw (Inv)
local notation "R" => fun i=>eight (Forest.tree (E) (Stage.Tag.low (tag i)) ((I) i))
local notation "Z" => fun i=>baseBand (E) ((R) i)
local notation "D" => fun i=>parentBand (E) (Stage.Tag.low (tag i)) ((I) i) ((M) i)
local notation "PatternAt" => fun i=>Ascent.branch (E) (Stage.Tag.low (tag i)) ((I) i) ((M) i)
omit lt in
theorem branchWidth (i : ι) : 1+((R) i).pack.bits = bits ((I) i+1) := by
  rw [bitsStep,widthEight,countDigits]

theorem branchSize : Size (Bn) (U) (fun i=>1+((R) i).pack.bits) := by
  have t := branchTower (mode:=mode) (F:=F) j tag lt
  have z := t.size (selfReads _) (.wc 0) (fun _=>Nat.zero_le _)
  exact z.eq (fun i=>(branchWidth (F:=F) tag i).symm)

theorem branchMask :
    (Bn).WordIn (U) (fun i=>dup 8 (Forest.tree (E) (tag i).low ((I) i)).pack.bits
      (mask (tag i).low ((I) i))) := by
  have d := depth (F:=F) (mode:=mode) j tag lt
  have l := branchSize (F:=F) (mode:=mode) j tag lt
  have x := (trim l).raw.div (.wc 256)
  have h := x.congr (y:=fun i=>(Forest.tree (E) (tag i).low ((I) i)).pack.bits)
    fun i=>by rw [widthEight,Nat.mul_div_cancel_left _ (by decide)]
  exact dupCode 8 (trim l) h (fun i=>Nat.le_of_eq (widthEight _).symm)
    (maskPrefix j tag d (fun i=>Nat.le_of_lt (lt i)))

theorem initialBand (sw : Bool) : EditCode (Bn) (U) (fun i=>bandMap ((Z) i) sw) := by
  have sz := branchSize (F:=F) (mode:=mode) j tag lt
  refine ⟨sz,?_⟩
  intro κ c u t x a
  have h₀ := (trim sz).transfer t
  obtain ⟨y₁,w₁⟩ := bitSplit (P:=fun i=>((R) (u i)).pack) (u:=fun i=>(x i).1)
    (x:=fun i=>(x i).2) h₀ a
  cases sw
  · have h := dotCode h₀ ((branchMask j tag lt).transfer t) w₁
    have p : BitIn c (fun i=>(U) (u i)) (fun i=>((R) (u i)).p (x i).2) :=
      h.congr fun i=>congrArg Bool.toNat
        ((reflected (E) (tag (u i)).low ((I) (u i))).twice.twice.twice.twice.twice.twice.twice.twice.2 (x i).2)
    exact ⟨ba y₁ p,a⟩
  · exact ⟨.wc 0,((bn y₁).mul h₀.capacity).add w₁⟩

theorem branchCode (sw : Bool) : EditCode (Bn) (U) (fun i=>bandMap ((D) i) sw) := by
  have eq : (fun i=>bandMap ((D) i) sw) =
      (fun i=>(bandMap ((Z) i) sw).up ((M) i-((I) i+1))) :=
    funext fun i=>congrArg Prod.fst (bothParent sw (E) (tag i).low ((I) i) ((M) i))
  rw [eq]
  exact (initialBand j tag lt sw).up (branchWidth (F:=F) tag) (branchTower j tag lt)

theorem branchGrid : Grid (Bn) (U) (fun i=>((PatternAt) i).goal)
    (fun i=>((V) i).U) (fun i=>((V) i).G) (fun i=>2^homes (j i)) := by
  apply makeGrid (actualShape j tag)
  intro i
  rw [branch_goal _ _ _ _ (lt i),stageBits _ _ _ _ (Nat.le_of_lt (lt i))]
  rfl
#print axioms branchCode
#print axioms branchGrid
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Wiring.Parallel

variable {v : ι→Slice} {r k : ι→Nat}

theorem towerCount (t : Tower b S r k) {κ : Type} {c : Bench mode κ} {u : κ→ι} {j : κ→Nat}
    (link : c.FreeReads b u) (idx : c.WordIn (fun i=>S (u i)) j) (lt : ∀ i,j i≤k (u i))
    (ct : ∀ i,(v i).n=1) :
    c.WordIn (fun i=>S (u i)) (fun i=>((v (u i)).up (j i)).n) := by
  have fit (i:κ) := Nat.le_trans (lt i) (Nat.le_add_left (k (u i)) (r (u i)))
  exact (((WordIn.wc 8).mul idx).twoPow ((Small.const _ 8).mul ((t.time.reindex u).mono fit))
    (((t.wide.reindex u).trans link.covers).mono fun i=>
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 (fit i)))).congr
        fun i=>((v (u i)).upCount (ct _) _).symm

theorem sliceUp (h : SliceCode b S v)
    (width : ∀ i,(v i).pack.bits=bits (r i)) (ct : ∀ i,(v i).n=1) (t : Tower b S r k) :
    SliceCode b S (fun i=>(v i).up (k i)) := by
  let state i j := tables ((v i).up j)
  have sz := t.size (selfReads b) t.steps (fun _=>Nat.le_refl _)
  refine sliceLoad (sz.eq (fun i=>((v i).upBits _ (width i) (k i)).symm))
    (towerCount t (selfReads b) t.steps (fun _=>Nat.le_refl _) ct) ?_
  refine loopPoly (t:=pairTables) t.steps t.speed state (sliceSave (v:=v) h (t.fast.mono ?_)) ?_
  · intro i;change 2^(v i).pack.bits ≤ _;rw [width]
    exact Nat.pow_le_pow_right (by decide) (bitsLe (Nat.le_add_right ..))
  · let tr := FreeReads.climbs (t:=pairTables) b k state
    have j := climbIndex (t:=pairTables) t.steps state
    have prev := t.size tr j (fun i=>Nat.le_of_lt i.hj)
    have ob := sliceLoad (v:=fun i:During k=>(v i.i).up i.j)
      (prev.eq (fun i=>((v i.i).upBits _ (width i.i) i.j).symm))
      (towerCount t tr j (fun i=>Nat.le_of_lt i.hj) ct)
      (PolyMoves.token (t:=pairTables) b k S state)
    refine sliceSave (advance ob) ((t.fast.reindex During.i).mono ?_)
    intro i
    change 2^((v i.i).up (i.j+1)).pack.bits ≤ _
    rw [Slice.upBits _ _ (width i.i)]
    exact Nat.pow_le_pow_right (by decide) (bitsLe (Nat.add_le_add_left i.hj _))

open Query Emit
variable (j : ι→Domain) (tag : ι→Stage.Tag)
local notation "Bn" => base mode j tag
local notation "U" => fun i=>activeSpan (j i)
local notation "M" => fun i=>heightIndex (level (j i))
local notation "I" => fun i=>Stage.Tag.depth (tag i)

variable (lt : ∀ i,(tag i).depth<heightIndex (level (j i)))
include lt
variable [Char0]
local notation "V" => fun i=>model (F:=F) (j i) (tag i)
local notation "Inv" => division (F:=F)
local notation "E" => halfLaw (Inv)
local notation "R" => fun i=>eight (Forest.tree (E) (Stage.Tag.low (tag i)) ((I) i))
local notation "Z" => fun i=>baseBand (E) ((R) i)
local notation "D" => fun i=>parentBand (E) (Stage.Tag.low (tag i)) ((I) i) ((M) i)
local notation "PatternAt" => fun i=>Ascent.branch (E) (Stage.Tag.low (tag i)) ((I) i) ((M) i)
local notation "A" => fun i=>Pattern.goal ((PatternAt) i)
local notation "Fit" => fun i=>fitBranch (Stage.Tag.low (tag i)) (Inv) (level (j i)) (large (j i))
  ((I) i) (lt i)

theorem branchSlices : SliceCode (Bn) (U) (fun i=>bandSlice ((D) i)) := by
  have eq : (fun i=>bandSlice ((D) i)) =
      (fun i=>(bandSlice ((Z) i)).up ((M) i-((I) i+1))) :=
    funext fun i=>congrArg Prod.snd (bothParent false (E) (tag i).low ((I) i) ((M) i))
  rw [eq]
  have start : SliceCode (Bn) (U) (fun i=>bandSlice ((Z) i)) :=
    cutTop (fun i=>((R) i).pack) (branchSize j tag lt)
  exact sliceUp start (branchWidth (F:=F) tag) (fun _=>rfl) (branchTower j tag lt)

theorem branchRank : Addressable (Bn) (U) (fun i=>Meter.g (level (j i)))
    (fun i=>((A) i).focusOrder ((V) i).U ((V) i).G (2^homes (j i)) ((D) i).focus
      (((A) i).room _ _ _ ((Fit) i))) := by
  have s := branchGrid (F:=F) (mode:=mode) j tag lt
  have l : CutCode (Bn) (U) (fun i=>((D) i).focus) := branchSlices j tag lt
  have d := l.skip s.guard.unit
  have f := d.many s.guard
  have a := f.skip s.page.unit
  have e := (a.many s.page).many s.bank
  exact e.order (initialSize j tag) (fun i=>by
    change (((A) i).chart ((V) i).U ((V) i).G (2^homes (j i))).bits ≤ _
    rw [Atom.chartBits]
    exact ((A) i).room _ _ _ ((Fit) i))
#print axioms sliceUp
#print axioms branchRank
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge
namespace HalitZiyaKARTALNative71.Wrap
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι}
    {S n y z g : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512
noncomputable section
open Query Emit
variable (j : ι→Domain) (tag : ι→Stage.Tag)
local notation "Bn" => base mode j tag
local notation "U" => fun i=>activeSpan (j i)
local notation "M" => fun i=>heightIndex (level (j i))
local notation "I" => fun i=>Stage.Tag.depth (tag i)

variable (lt : ∀ i,(tag i).depth<heightIndex (level (j i)))
include lt
variable [Char0]
local notation "V" => fun i=>model (F:=F) (j i) (tag i)
local notation "Inv" => division (F:=F)
local notation "E" => halfLaw (Inv)
local notation "R" => fun i=>eight (Forest.tree (E) (Stage.Tag.low (tag i)) ((I) i))
local notation "Z" => fun i=>baseBand (E) ((R) i)
local notation "D" => fun i=>parentBand (E) (Stage.Tag.low (tag i)) ((I) i) ((M) i)
local notation "PatternAt" => fun i=>Ascent.branch (E) (Stage.Tag.low (tag i)) ((I) i) ((M) i)
local notation "A" => fun i=>Pattern.goal ((PatternAt) i)
local notation "Fit" => fun i=>fitBranch (Stage.Tag.low (tag i)) (Inv) (level (j i)) (large (j i))
  ((I) i) (lt i)
local notation "G" => fun i=>Meter.g (level (j i))
local notation "H" => fun i=>homes (j i)
local notation "Ad" => fun i=>And.left (actual (level (j i)) (large (j i)) ((I) i+1) (lt i))
local notation "Sign" => fun i sw=>Band.signedBox (Instance.U ((V) i)) (Instance.G ((V) i)) (2^((H) i))
    ((D) i) ((Fit) i) sw (2*((G) i))
local notation "Wsh" => fun i sw=>Band.walshBox (Instance.U ((V) i)) (Instance.G ((V) i)) (2^((H) i))
    ((D) i) ((Fit) i) ((Ad) i) sw (2*((G) i))

theorem mergePrice (back : Bool) :
    Paid (Bn) (U) (G) (fun i=>((Wsh) i back).rows) := by
  have s := actualShape (mode:=mode) (F:=F) j tag
  have t := (branchSlices (mode:=mode) (F:=F) j tag lt).ctrl
  have W : (Bn).WordIn (U) (fun i=>width (level (j i)) ((I) i+1)) := by
    refine ((s.strip.page.count.mul (s.page.count.mul (s.guard.count.mul t))).div (.wc 2)).congr ?_
    intro i
    have e := Focus.actualCount (Inv) (level (j i)) (large (j i)) (tag i).low ((I) i+1) (lt i)
    exact (congrArg (·/2) e.symm).trans (Nat.mul_div_cancel_left _ (by decide))
  exact forward s.size W (Ad) (branchRank j tag lt) (fun i=>2*((G) i)) back

theorem signPrice (sw : Bool) :
    Paid (Bn) (U) (G) (fun i=>((Sign) i sw).rows) :=
  atomPay (a:=A) (edit:=fun i=>((D) i).edit sw)
    (initialSize j tag) (branchGrid j tag lt) (branchCode j tag lt sw) (Fit)

theorem mergeSignStep (k : Nat) (range : k=0 ∨ k=2) (kind : ∀ i,(tag i).kind=1)
    (slot : ∀ i,(tag i).slot=k) : Step (F:=F) mode j tag := by
  apply liftStep
  suffices e : (fun i=>(chunk (F:=F) (j i) (tag i)).rows) =
      (fun i=>((Sign) i (decide (k=2))).rows) by rw [e];exact signPrice j tag lt _
  funext i
  simp only [chunk,Stage.decode,kind,slot,nextLayer,dite_eq_left (lt i)]
  rcases range with rfl|rfl <;> rfl

theorem mergeWalshStep (k : Nat) (range : k=1 ∨ k=3) (kind : ∀ i,(tag i).kind=1)
    (slot : ∀ i,(tag i).slot=k) : Step (F:=F) mode j tag := by
  apply liftStep
  suffices e : (fun i=>(chunk (F:=F) (j i) (tag i)).rows) =
      (fun i=>((Wsh) i (decide (k=1))).rows) by rw [e];exact mergePrice j tag lt _
  funext i
  simp only [chunk,Stage.decode,kind,slot,nextLayer,dite_eq_left (lt i)]
  rcases range with rfl|rfl <;> rfl

theorem mergeStep (k : Nat) (range : k≤3) (kind : ∀ i,(tag i).kind=1)
    (slot : ∀ i,(tag i).slot=k) : Step (F:=F) mode j tag := by
  rcases (show (k=0 ∨ k=2) ∨ (k=1 ∨ k=3) by omega) with r|r
  · exact mergeSignStep j tag lt k r kind slot
  · exact mergeWalshStep j tag lt k r kind slot
#print axioms mergeStep
end
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving.RAM Venue
namespace HalitZiyaKARTALNative71.Wrap

variable [F : Venue] [Char0]
set_option maxHeartbeats 650000
set_option maxRecDepth 3000
set_option synthInstance.maxSize 512




theorem all (mode : Bool) : Emit.Wraps (F:=F) mode := by
  intro kind k slot s ι j tag _ eq pos depth
  rcases (show kind=0 ∨ kind=1 ∨ kind=2 ∨ kind=3 ∨ kind=4 by omega) with h|h|h|h|h <;> subst kind
  · exact leadStep j tag slot (by simp at s;omega) eq pos
  · exact mergeStep j tag (depth rfl) slot (by simp at s;omega) eq pos
  · exact guardStep j tag slot (by simp at s;omega) eq pos
  · exact upperStep j tag slot (by simp at s;omega) eq pos
  · exact pageStep j tag slot (by simp at s;omega) eq pos

#print axioms all
end HalitZiyaKARTALNative71.Wrap
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section

open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
open Query
namespace Emit

open AxisTensor Modulus Parcel DigitArith ReelKit Spectral SumRing Festival PlainAxis Dual
open Pro9.B10.Q64
variable [Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]
theorem fromWindows (inner : ∀ mode, Inner (F:=F) mode) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) :=
  fromInner (Wrap.all (F:=F)) inner
#print axioms fromWindows
end Emit
end
end HalitZiyaKARTALNative71
end


section
namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Instance.Copies EntryClock.Ascent
open PaperCompact Query Emit
namespace Planner
variable [F : Venue] {ι : Type} {mode : Bool}
set_option maxHeartbeats 900000
set_option maxRecDepth 3200
noncomputable section
variable (j : ι→Domain) (low : ι→Nat→Bool)
    (idx : ∀ i, Fin (plans (level (j i)) (large (j i)) (low i)).length)
local notation "v" => fun i => level (j i)
local notation "m" => fun i => heightIndex (level (j i))
local notation "a" => fun i => Forest.lastLow (low i) ((m) i)
local notation "U" => fun i => activeSpan (j i)
local notation "N0" => fun i => N (j i)
local notation "Live" => liveBench (F:=F) j low idx mode
local notation "Q" => current j low idx

variable [Char0]
local notation "Inv" => division (F:=F)
local notation "R" => fun i => innerBits (Inv) ((v) i) (large (j i)) (low i) (idx i)

open Wrap EntryClock.Instance.Copies.Track
local notation "V" => fun i=>actualInstance (Inv) ((v) i) (large (j i)) (low i)
local notation "H" => fun i=>Meter.height ((v) i) ((m) i) (Rate.lg ((v) i))
local notation "D" => fun i=>dimensions ((v) i) (large (j i))

local notation "X" => liveInput (F:=F) j low idx
local notation "FC" => fun i=>currentFilter (Inv) ((v) i) (large (j i)) (low i) (idx i)
local notation "TC" => fun i=>currentTest (Inv) ((v) i) (large (j i)) (low i) (idx i)

theorem labelAt (i : ι) (outside : Bool) (x : Nat) :
    (TC) i outside x =
      (if outside then !(Score.marked ((V) i) (low i) ((H) i) (idx i).val x)
       else Score.marked ((V) i) (low i) ((H) i) (idx i).val x).toNat := by
  dsimp only
  unfold currentTest
  dsimp only
  rw [Score.centralRead _ _ _ _ _ _ ((D) i).1]
  have rule (b : Bool) : (if b then 1 else 0) = b.toNat := by cases b <;> rfl
  exact rule _

theorem filterCode (outside : Bool) :
    Active.Code mode (N0) (U) liveTy (X) (fun i=>(FC) i outside) := by
  have A := inputs (mode:=mode) (F:=F) j low idx
  have M := currentSize (mode:=mode) (F:=F) j low idx
  let n i := 2^((R) i)
  have flag := (A.scan n).test (Bench.scanIndex M)
  have Y : ((Live).scan n).PolyWord (fun z=>(TC) z.i outside z.j) := by
    cases outside
    · exact flag.congr fun z=>(labelAt j low idx z.i false z.j).symm
    · exact (Wrap.bn flag).congr fun z=>(labelAt j low idx z.i true z.j).symm
  exact PolyCan.weaken (Score.preLabel (g:=fun i=>Meter.g ((v) i))
    (k:=fun i=>2*Meter.g ((v) i)) (fun i=>(TC) i outside) M (fun _=>Nat.two_pow_pos _) Y)
    (smallActive.reindex j) (Small.self _)

#print axioms labelAt
#print axioms filterCode

end
end Planner
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact Query Emit
namespace Active
variable [F : Venue] [Char0] {ι : Type} {mode : Bool}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500
set_option exponentiation.threshold 4660
noncomputable section

variable (j : ι→Domain) (low : ι→Nat→Bool)
    (idx : ∀ i, Fin (plans (level (j i)) (large (j i)) (low i)).length)
local notation "Inv" => division (F:=F)
local notation "u" => level
local notation "Box" => fun i => innerBox (Inv) (u (j i)) (large (j i)) (low i) (idx i)
local notation "D" => fun i => innerPieces (Inv) (u (j i)) (large (j i)) (low i) (idx i)
local notation "U" => fun i => activeSpan (j i)
local notation "N0" => fun i => N (j i)
local notation "S" => fun i => span (j i)
local notation "Input" => Planner.liveInput (F:=F) j low idx
local notation "Ready" => Code mode (N0) (U) Planner.liveTy (Input)


omit [Char0] in
theorem moveCode {B maxSize k m g : ι→Nat} {q : Ty} {x : ι→q.Cell}
    {p r : ∀ i, Port.Box F.K (k i) (m i) (g i)} (a : Code mode B maxSize q x p)
    (eq : ∀ i,r i=p i) : Code mode B maxSize q x r := by
  rw [funext eq];exact a

theorem lowCode : (Ready) (fun i=>((D) i).low) :=
  moveCode (Planner.filterCode (mode:=mode) (F:=F) j low idx false) fun i=>
    (centerLine (Inv) (u (j i)) (large (j i)) (low i) (idx i)).1

theorem highCode : (Ready) (fun i=>((D) i).high) :=
  moveCode (Planner.filterCode (mode:=mode) (F:=F) j low idx true) fun i=>
    (centerLine (Inv) (u (j i)) (large (j i)) (low i) (idx i)).2

theorem afterCenter
    (before : (Ready) (fun i=>((D) i).before))
    (after : (Ready) (fun i=>((D) i).after))
    (sink : (Ready) (fun i=>((D) i).sink))
    (rise : (Ready) (fun i=>((D) i).rise))
    (outer : (Ready) (fun i=>((D) i).outer)) :
    (Ready) (Box) :=
  complete j low idx before after (lowCode j low idx) (highCode j low idx) sink rise outer

#print axioms lowCode
#print axioms highCode
#print axioms afterCenter
end
end Active
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 3100000
set_option maxRecDepth 5000
noncomputable section

open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
open Query
namespace Emit

variable [Char0]
local notation "Inv" => division (F:=F)
def Component (mode : Bool)
    (part : ∀ {k m g},EntryClock.Instance.Ribbon.Pieces F.K k m g → Port.Box F.K k m g) : Prop :=
  ∀ {ι : Type} (j : ι→Domain) (low : ι→Nat→Bool)
    (idx : ∀ i, Fin (plans (level (j i)) (large (j i)) (low i)).length),
    Active.Code mode (fun i=>N (j i)) (fun i=>activeSpan (j i)) Planner.liveTy
      (Planner.liveInput j low idx)
      (fun i=>part (innerPieces (Inv) (level (j i)) (large (j i)) (low i) (idx i)))

theorem innerOfFive
    (before : Component (F:=F) mode (fun d=>d.before))
    (after : Component (F:=F) mode (fun d=>d.after))
    (sink : Component (F:=F) mode (fun d=>d.sink))
    (rise : Component (F:=F) mode (fun d=>d.rise))
    (outer : Component (F:=F) mode (fun d=>d.outer)) :
    Inner (F:=F) mode := by
  intro ι j low idx
  exact Active.afterCenter (F:=F) (mode:=mode) j low idx (before j low idx)
    (after j low idx) (sink j low idx) (rise j low idx) (outer j low idx)
#print axioms innerOfFive
end Emit
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section

open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
open Query
namespace Emit

open AxisTensor Modulus Parcel DigitArith ReelKit Spectral SumRing Festival PlainAxis Dual
open Pro9.B10.Q64
variable [Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]

theorem five
    (before : ∀ mode, Component (F:=F) mode (fun d=>d.before))
    (after : ∀ mode, Component (F:=F) mode (fun d=>d.after))
    (sink : ∀ mode, Component (F:=F) mode (fun d=>d.sink))
    (rise : ∀ mode, Component (F:=F) mode (fun d=>d.rise))
    (outer : ∀ mode, Component (F:=F) mode (fun d=>d.outer)) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) :=
  fromWindows (fun mode=>innerOfFive (@before mode) (@after mode) (@sink mode) (@rise mode) (@outer mode))
#print axioms five
end Emit
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {B U S : ι → Nat} {s t u : Ty} {x : ι → s.Cell} {y : ι → t.Cell} {z : ι → u.Cell}
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
noncomputable section

open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
open Query
namespace Emit

variable [Char0]
local notation "Inv" => division (F:=F)
def Ordinary (mode : Bool) : Prop :=
  ∀ {ι : Type} (j : ι→Domain) (low : ι→Nat→Bool)
    (idx : ∀ i, Fin (plans (level (j i)) (large (j i)) (low i)).length),
    Active.Code mode (fun i=>N (j i)) (fun i=>activeSpan (j i)) Planner.liveTy
      (Planner.liveInput j low idx)
      (fun i=>EntryClock.Instance.Copies.ordinary (Inv) (level (j i)) (large (j i)) (low i) (idx i))

theorem correction (Y : Ordinary (F:=F) mode) :
    Component (F:=F) mode (fun d=>d.before) ∧ Component (F:=F) mode (fun d=>d.after) := by
  constructor
  · intro ι j low idx
    exact (Active.correctionCodes (F:=F) (mode:=mode) j low idx (Y j low idx)).1
  · intro ι j low idx
    exact (Active.correctionCodes (F:=F) (mode:=mode) j low idx (Y j low idx)).2

open AxisTensor Modulus Parcel DigitArith ReelKit Spectral SumRing Festival PlainAxis Dual
open Pro9.B10.Q64
variable [Quarter] [PhaseLaw] [Dual] [Reflect]

theorem four
    (Y : ∀ mode, Ordinary (F:=F) mode)
    (sink : ∀ mode, Component (F:=F) mode (fun d=>d.sink))
    (rise : ∀ mode, Component (F:=F) mode (fun d=>d.rise))
    (outer : ∀ mode, Component (F:=F) mode (fun d=>d.outer)) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) :=
  five (fun mode=>(correction (F:=F) (mode:=mode) (@Y mode)).1)
    (fun mode=>(correction (F:=F) (mode:=mode) (@Y mode)).2) sink rise outer

#print axioms correction
#print axioms four
end Emit
end
end HalitZiyaKARTALNative71
end


section
namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Instance.Copies EntryClock.Ascent
open PaperCompact Query Emit
namespace Planner
variable [F : Venue] {ι : Type} {mode : Bool}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5200
noncomputable section
variable (j : ι→Domain) (low : ι→Nat→Bool)
    (idx : ∀ i, Fin (plans (level (j i)) (large (j i)) (low i)).length)
local notation "v" => fun i => level (j i)
local notation "m" => fun i => heightIndex (level (j i))
local notation "a" => fun i => Forest.lastLow (low i) ((m) i)
local notation "U" => fun i => activeSpan (j i)
local notation "N0" => fun i => N (j i)
local notation "Live" => liveBench (F:=F) j low idx mode
local notation "Q" => current j low idx

variable [Char0]
local notation "Inv" => division (F:=F)
local notation "R" => fun i => innerBits (Inv) ((v) i) (large (j i)) (low i) (idx i)

open Wrap EntryClock.Instance.Copies.Track
local notation "V" => fun i=>actualInstance (Inv) ((v) i) (large (j i)) (low i)
local notation "H" => fun i=>Meter.height ((v) i) ((m) i) (Rate.lg ((v) i))
local notation "D" => fun i=>dimensions ((v) i) (large (j i))

open Graph.Signed Graph.Signed.Stationary PhaseClock KeySpace
local notation "AA" => fun i=>Score.chart ((V) i) ((H) i) (Shared.pool ((Q) i))
local notation "WW" => fun i=>Meter.r (Rate.lg ((v) i)) 10000
local notation "BL" => fun i=>Codec.bank (Twin.digits ((WW) i) 17)
    (fun _=>Twin.blank ((WW) i)) (Shared.ticks ((Q) i))



local notation "Block" => fun i=>bandAt (Inv) ((v) i) (large (j i)) (low i) (idx i)
local notation "Pcs" => fun i=>innerPieces (Inv) ((v) i) (large (j i)) (low i) (idx i)
local notation "Cap" => fun i=>2^((H) i)
local notation "Down" => fun i=>Instance.downWalk ((V) i) ((Q) i) (low i) ((H) i) (Fin.val (idx i)) ((WW) i)
  (ell:=labels ((Q) i)) (Nat.two_pow_pos _) (Inv) ((Block) i) ((Cap) i)
local notation "Up" => fun i=>Instance.upWalk ((V) i) ((Q) i) (low i) ((H) i) (Fin.val (idx i)) ((WW) i)
  (ell:=labels ((Q) i)) (Nat.two_pow_pos _) (Inv) ((Block) i)
local notation "Out" => fun i=>Instance.endWalk ((V) i) ((Q) i) (low i) ((H) i) (Fin.val (idx i)) ((WW) i)
  (ell:=labels ((Q) i)) (Nat.two_pow_pos _)
local notation "Code" => Active.Code mode (N0) (U) liveTy (liveInput j low idx)
open Outer
set_option exponentiation.threshold 4660

def Clocked (mode : Bool) : Prop :=
  ∀ {κ : Type} (u : κ→ι) (clock : κ→Nat), (∀ i,clock i<(Cap) (u i)) →
    Active.Code mode (fun i=>(N0) (u i)) (fun i=>(U) (u i)) (p liveTy Ty.w)
      (fun i=>(liveInput j low idx (u i),clock i)) (fun i=>(Block) (u i) (clock i))

theorem acrossTime (Y : Clocked (F:=F) j low idx mode) :
    Score.Router.Ready (Live) (N0) (Cap) (Block) := by
  intro κ c u access eq x X ok
  have d := (routing (F:=F) (mode:=mode) j low idx).extend access eq
  have lim : Small (fun i=>(N0) (u i)) c.size := by
    rw [eq];exact smallActive.reindex (fun i=>j (u i))
  have cost : Small c.size (fun i=>((Block) (u i) (x i)).fee) := by
    rw [eq]
    exact ((Active.pieceFee (F:=F) j low idx).reindex u).mono fun i=>
      bandBill (Inv) ((v) (u i)) (large (j (u i))) (low (u i)) (idx (u i)) (x i) (ok i)
  have code : RowsCode c (fun i=>(N0) (u i)) (fun i=>((Block) (u i) (x i)).rows) := by
    have y := Y u x ok
    have t0 : c.Computes liveTy (fun i=>liveInput j low idx (u i)) := access.prep.toPoly _
    refine Can.pipe (Can.pair (up lim t0) (up lim X.dry)) ?_
    exact y.weaken (Small.self _) (by rw [eq];exact Small.self _)
  exact launchReady (A:=fun i=>(Block) (u i) (x i)) lim code cost (d.size (d.clock X))

#print axioms acrossTime
end
end Planner
end HalitZiyaKARTALNative71
end
