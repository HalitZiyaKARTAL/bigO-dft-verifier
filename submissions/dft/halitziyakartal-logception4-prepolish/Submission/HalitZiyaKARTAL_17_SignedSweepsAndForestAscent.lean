import Submission.HalitZiyaKARTAL_15_ParallelWalshStripsAndGuards




section
namespace EntryClock.Ascent
open Lean.Grind Lean.Grind.Semiring Graph Merge Instance.Copies.Serial
variable {K : Type} [CommRing K] {t s k : Nat} {h : K}

structure Atom (K : Type) [CommRing K] where
  X : Type
  pack : Pack X
  bits : X → List Bool
  op : Op K X
  cross : Cross op

def image (r : Forest K t s k) : Atom K :=
  ⟨r.X,r.pack,r.bits,1+r.a,Cross.one.add r.valid.2.1⟩

namespace Atom

def twin (a : Atom K) : Atom K :=
  ⟨a.X × a.X,a.pack.double,fun z => a.bits z.1 ++ a.bits z.2,
    prod a.op a.op,a.cross.prod a.cross⟩

def raise (a : Atom K) : Atom K :=
  ⟨Bool × a.X,Pack.bit.pair a.pack,fun z => a.bits z.2,
    Bit.duplicate a.op,Cross.pair a.cross Cross.zero Cross.zero a.cross⟩

def group (a : Atom K) := a.twin.twin.twin.twin.twin.twin.twin.twin
def extend (a : Atom K) := a.group.raise
def «repeat» : Nat → Atom K → Atom K
  | 0, a => a
  | n+1, a => (a.repeat n).extend

theorem repeat_succ (a : Atom K) (n : Nat) : a.repeat (n+1) = a.extend.repeat n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg extend ih

def diagonal (a : Atom K) (q : Phases K) (offset : Nat) : Op K (a.X × Nat) where
  app x y := q.code offset (a.bits y.1) (fun d => x (y.1,d)) y.2
  linear x z y := by
    simpa only [one_mul] using congrFun (q.combo offset (a.bits y.1)
      (fun d => x (y.1,d)) (fun d => z (y.1,d)) 1) y.2

def plain {X : Type} (b : Op K X) : Op K (X × Nat) where
  app x y := b.app (fun j => x (j,y.2)) y.1
  linear _ _ _ := b.linear _ _ _

def phase (a : Atom K) (q : Phases K) (offset : Nat) :=
  a.diagonal q offset * plain a.op * a.diagonal q offset

end Atom

def stage (e : h+h=1) (low : Nat → Bool) (i m : Nat) :=
  (image (Forest.tree e low i)).repeat (m-i)

theorem finalStage (e : h+h=1) (low : Nat → Bool) (m : Nat) :
    stage e low m m = image (Forest.tree e low m) := by
  rw [stage,Nat.sub_self,Atom.repeat]

theorem startStage (e : h+h=1) (low : Nat → Bool) (m : Nat) :
    stage e low 0 m = (image Forest.seed).repeat m := by
  rw [stage,Nat.sub_zero,Forest.tree]

#print axioms startStage
#print axioms finalStage
end EntryClock.Ascent
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind PhaseClock PaperCompact Graph.Signed Wiring.Parallel
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large low
local notation "Hs" => List.range' 0 (2^(H))
local notation "Cost" => Meter.cost 10000
local notation "Stage" => Sum (Port.Box K (2*(G)) (2^(G)) (G)) (Nat → Bool)
local notation "Run" => (fun y s => Serial.execute inv u large s y)

local notation "Same" => Port.Box.Same (2*(G)) (2^(G))



theorem locality (xs : List (Stage)) {x y : Port.Bank K} (e : (Same) x y) :
    (Same) (xs.foldl (Run) x) (xs.foldl (Run) y) := by
  obtain ⟨a,ha,_,_⟩ := Serial.buildScript inv u large xs
  intro l d k hd hk
  exact (ha x l d k hd hk).symm.trans
    ((a.respect (inv.inv 1) e l d k hd hk).trans (ha y l d k hd hk))

def models (xs : List (Stage)) (f : Transform (V)) : Prop :=
  ∀ x, (Same) (xs.foldl (Run) (display (V) (H) x)) (display (V) (H) (along (V) f x))

local notation "OK" => models inv u large low

theorem fromExact (xs : List (Stage)) (f : Transform (V))
    (h : ∀ x, xs.foldl (Run) (display (V) (H) x) = display (V) (H) (along (V) f x)) :
    (OK) xs f := by
  intro x
  rw [h]
  exact fun _ _ _ _ _ => rfl

theorem combine {xs ys : List (Stage)} {f g : Transform (V)}
    (a : (OK) xs f) (b : (OK) ys g) : (OK) (xs ++ ys) (fun z => g (f z)) := by
  intro x l d k hd hk
  rw [List.foldl_append]
  exact (locality inv u large ys (a x) l d k hd hk).trans (b (along (V) f x) l d k hd hk)

theorem executeModel {xs : List (Stage)} {f : Transform (V)} (a : (OK) xs f)
    (src : Port.Bank K) :
    (Same) (xs.foldl (Run) src) (display (V) (H) (along (V) f (extend (V) (H) src))) := by
  have h := a (extend (V) (H) src)
  rw [displayExtend (V) (H) (Pos)] at h
  exact h

#print axioms locality
#print axioms combine
#print axioms executeModel
end EntryClock.Instance.Copies.Track
end


section
namespace EntryClock.EarlyWalsh
open Lean.Grind Lean.Grind.Semiring Lean.Grind.Ring Window Merge
variable {K X Y : Type} [CommRing K] (half : K) (back : Bool)

def transform (p : Pack X) (f : X → K) (x : X) : K :=
  tensor half back p.bits (fun i => f (p.get i)) (p.put x)

theorem transformSum (p : Pack X) (f : X → K) (x : X) :
    transform half back p f x =
      sum (fun j => factor half back p.bits * (sign p.bits (p.put x) j * f (p.get j))) (2^p.bits) := by
  rw [transform,tensorW,W,mulSum]

theorem transformPair (a : Pack X) (b : Pack Y) (f : X × Y → K) (x : X) (y : Y) :
    transform half back (a.pair b) f (x,y) =
      transform half back b (fun j => transform half back a (fun i => f (i,j)) x) y := by
  rw [transformSum,transformSum]
  simp only [Pack.pair]
  rw [Nat.pow_add,Chirp.rectangle,Chirp.swap]
  refine sum_congr fun j hj => ?_
  rw [transformSum,mulSum,mulSum]
  refine sum_congr fun i _ => ?_
  rw [Nat.add_comm a.bits b.bits,splitSign,Port.mod_at _ (b.bound _),Port.mod_at _ hj,
    Port.div_at _ (b.bound _),Port.div_at _ hj]
  cases back <;> simp only [factor,ite_true,Bool.false_eq_true,ite_false,pow_add] <;> grind

theorem transformDouble (p : Pack X) (f : X × X → K) (x y : X) :
    transform half back p.double f (x,y) =
      transform half back p (fun i => transform half back p (fun j => f (i,j)) y) x :=
  transformPair half back p p (fun z => f z.swap) y x

theorem transformVector (p : Pack X) (n : Nat) (f : (Fin (n+1) → X) → K)
    (x : Fin (n+1) → X) :
    transform half back (p.vector (n+1)) f x =
      transform half back p (fun i => transform half back (p.vector n)
        (fun j => f (Fin.cases i j)) (fun t => x t.succ)) (x 0) :=
  transformPair half back (p.vector n) p (fun z => f (Fin.cases (motive:=fun _ => X) z.2 z.1)) (fun t => x t.succ) (x 0)

#print axioms transformPair
#print axioms transformDouble
#print axioms transformVector
end EntryClock.EarlyWalsh
end


section
namespace EntryClock.Ascent.Atom
open Lean.Grind Lean.Grind.Semiring Graph Merge Wiring.Parallel
variable {K : Type} [CommRing K] (a : Atom K) (U G : Nat) {p : Phases K}

abbrev GU := Nat → Bool × a.X
abbrev UP := Nat → Bool × a.GU

def codec := (Pack.bit.pair ((Pack.bit.pair a.pack).vector G)).vector U
abbrev Index := Fin (2^(a.codec U G).bits)

def encode (u : a.UP) : a.Index U G :=
  ⟨(a.codec U G).put (fun i => ((u i).1,fun j => (u i).2 j)),
    (a.codec U G).bound _⟩

def decode (x : a.Index U G) : a.UP :=
  let f := (a.codec U G).get x
  fun i => (if h : i < U then (f ⟨i,h⟩).1 else false,
    fun j => if h : i < U ∧ j < G then (f ⟨i,h.1⟩).2 ⟨j,h.2⟩ else (false,a.pack.get 0))

def compress (f : Local K a.UP) : Local K (a.Index U G) where
  app x z := f.app (fun y => x (a.encode U G y.1,y.2)) (a.decode U G z.1,z.2)
  linear _ _ _ := f.linear _ _ _

def interior (f : Nat → Nat → Local K a.X) : Local K a.UP :=
  wave (fun i => output (wave (fun j => output (f i j)) (List.range' 0 G).reverse))
    (List.range' 0 U).reverse

def agents (f : Nat → Nat → Local K a.X) := a.compress U G (a.interior U G f)
def grid (m : Nat) (q : Phases K) :=
  a.agents U G (fun i j => a.phase q (Wiring.ordinal m i j * 2^(8*m)))

theorem agentsGood {f : Nat → Nat → Local K a.X}
    (hf : ∀ i j, Good p (f i j)) : Good p (a.agents U G f) := by
  have s : Good p (a.interior U G f) :=
    goodWave (fun i => (goodWave (fun j => (hf i j).output) _).output) _
  exact fun j => (s (a.decode U G j)).bind (fun x y => x (a.encode U G y)) (fun _ => .get _)

#print axioms agentsGood
end EntryClock.Ascent.Atom
end


section
namespace EntryClock.Ascent
open Lean.Grind Lean.Grind.Semiring Graph Merge Instance.Copies.Serial
variable {K : Type} [CommRing K] {t s k : Nat} {h : K}
set_option maxHeartbeats 600000

theorem twin_eq (r : Forest K t s (k+1)) : image r.double = (image r).twin := by
  have eq : 1 + r.double.a = prod (1+r.a) (1+r.a) := by
    change 1 + (prod (1+r.a) (1+r.a) - 1) = _
    grind
  have same (x y : Op K r.double.X) (hx : Cross x) (hy : Cross y) (h : x=y) :
      (Atom.mk r.double.X r.double.pack r.double.bits x hx) = (Atom.mk r.double.X r.double.pack r.double.bits y hy) := by subst x;rfl
  exact same _ _ (Cross.one.add r.double.valid.2.1) (image r).twin.cross eq

def eight (r : Forest K t s 8) := r.double.double.double.double.double.double.double.double

theorem group_eq (r : Forest K t s 8) : image (eight r) = (image r).group := by
  unfold eight Atom.group
  simp only [twin_eq]

theorem image_transport {t' s' : Nat} (et : t=t') (es : s=s') (r : Forest K t' s' 8)
    (eq : Forest K t s 8 = Forest K t' s' 8) :
    image (eq.mpr r) = image r := by
  subst t;subst s;rfl

theorem succ_eq (e : h+h=1) (low : Nat → Bool) (i : Nat) :
    image (Forest.tree e low (i+1)) =
      image ((eight (Forest.tree e low i)).branch e (low (i+1))) := by
  rw [Forest.tree]
  rw [image_transport (Nat.pow_succ 2 i) rfl,
      image_transport (Nat.mul_comm (2^i) 2) rfl,
      image_transport rfl (congrArg (· + 8) (Nat.mul_succ 8 i))]
  rfl

theorem mark_older (e : h+h=1) (low : Nat → Bool) (i n : Nat)
    (b : Bool) (lt : i<n) :
    Forest.tree e (markAt n b low) i = Forest.tree e low i := by
  induction i with
  | zero => simp only [Forest.tree]
  | succ i ih =>
    rw [Forest.tree,Forest.tree,ih (by omega)]
    rw [show markAt n b low (i+1) = low (i+1) by simp [markAt,Nat.ne_of_lt lt]]

theorem mark_eq (e : h+h=1) (low : Nat → Bool) (i : Nat) (b : Bool) :
    image (Forest.tree e (markAt (i+1) b low) (i+1)) =
      image ((eight (Forest.tree e low i)).branch e b) := by
  rw [succ_eq,mark_older _ _ _ _ _ (Nat.lt_succ_self i)]
  simp only [markAt,ite_true]

#print axioms group_eq
#print axioms mark_eq
end EntryClock.Ascent
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind PhaseClock PaperCompact Graph.Signed Wiring.Parallel
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large low
local notation "Hs" => List.range' 0 (2^(H))
local notation "Cost" => Meter.cost 10000
local notation "Stage" => Sum (Port.Box K (2*(G)) (2^(G)) (G)) (Nat → Bool)
local notation "Run" => (fun y s => Serial.execute inv u large s y)

open EarlyWalsh Graph.Signed.Stationary.Grid.Wire
local notation "Cap" => enough inv u large low
local notation "Y" => upperScript inv u large low
local notation "Bank" => 2^(G)
local notation "Pay" => (fun b : Port.Box K (2*(G)) (Bank) (G) => Port.Box.cost b 1 (Cost))
local notation "R" => Instance.forest (V)
local notation "Change0" => guardChange (R) (Instance.U (V)) (Instance.G (V))
local notation "Sg" => signBox (V) (H) (G) (Pos) (Cap)
local notation "Sc" => scalarBox (V) (H) (G) (Pos) (Cap)
local notation "Call" => EarlyWalsh.terminal inv u large (Guards.actualOrder inv u large) low


local notation "OK" => models inv u large low
local notation "Ly" => guardLayer (V) (Hs)
local notation "J" => Forest.X (R)
local notation "Z" => guardProgram inv u large low

theorem signedModel (f : Change (V)) :
    (OK) [.inl ((Sg) f)] (applySign (signs (V) (H) f)) :=
  fromExact inv u large low _ _ (signEval (V) (H) (G) (Pos) (Cap) f (inv.inv 1))

theorem upperModel : (OK) (Y) (pageNine (V) (Room) (Hs)) :=
  fromExact inv u large low _ _
    (upperAction (V) (H) (G) (Pos) (Cap) low (Room) (inv.inv 1)
      (idealBranch inv u large) (liveDisplay inv u large low))

theorem backModel :
    (OK) [.inl ((Sc) (backWeight (V)))] ((Ly) (backD (V).half (R).p)) :=
  fromExact inv u large low _ _ (backAction (V) (H) (G) (Pos) (Cap) (inv.inv 1))

theorem foreModel :
    (OK) [.inl ((Sc) (foreWeight (V)))] ((Ly) (foreD K (R).p)) :=
  fromExact inv u large low _ _ (foreAction (V) (H) (G) (Pos) (Cap) (inv.inv 1))

theorem guardFromLayers
    (rev : (OK) [.inl ((Call) true)] ((Ly) (reverseWalsh (V).half (J))))
    (fwd : (OK) [.inl ((Call) false)] ((Ly) (forwardWalsh K (J)))) :
    (OK) (Z) ((Hs).foldr (terminalStep (V) (Room))) := by
  have m := upperModel inv u large low
  have a := signedModel inv u large low ((Change0) (first (R).p))
  have b := signedModel inv u large low ((Change0) afterFore)
  have c := signedModel inv u large low ((Change0) (last (R).p))
  have b1 := combine inv u large low a m
  have b2 := combine inv u large low b1 (combine inv u large low rev (backModel inv u large low))
  have b3 := combine inv u large low b2 m
  have b4 := combine inv u large low b3 (combine inv u large low (foreModel inv u large low)
    (combine inv u large low fwd b))
  have b5 := combine inv u large low (combine inv u large low b4 m) c
  rw [←funext (branchTerminal inv u large low)]
  exact b5

#print axioms signedModel
#print axioms upperModel
#print axioms guardFromLayers
end EntryClock.Instance.Copies.Track
end


section
namespace EntryClock.Ascent.Start
open Lean.Grind Lean.Grind.Semiring Graph Merge Wiring.Parallel
set_option synthInstance.maxSize 512
variable {K X : Type} [CommRing K]

abbrev Edit (X : Type) := X → Bool × X
def flipFor (f : Edit X) : Op K X where
  app x z := if (f z).1 then -x (f z).2 else x (f z).2
  linear _ _ _ := by split <;> grind

theorem flipCross (f : Edit X) : Cross (flipFor (K:=K) f) := by
  intro Y u x z y
  by_cases a : (f z).1
  · simpa only [flipFor,a,ite_true,Op.neg_apply,Op.one_apply] using
      (Cross.one (K:=K) (X:=X)).neg u x (f z).2 y
  · simp [flipFor,a]

def pairEdit (f : Edit X) : Edit (X × X) :=
  fun z => ((f z.1).1 ^^ (f z.2).1,(f z.1).2,(f z.2).2)

theorem pairFlip (f : Edit X) :
    flipFor (K:=K) (pairEdit f) = prod (flipFor f) (flipFor f) := by
  apply Op.point
  intro x z
  cases a : (f z.1).1 <;> cases b : (f z.2).1 <;>
    simp [flipFor,pairEdit,prod,a,b] <;> grind

theorem keepFlip (f : Edit X) :
    flipFor (K:=K) (keepPage f) = Bit.duplicate (flipFor f) := by
  apply Op.point
  rintro x ⟨b,z⟩
  cases b <;> simp [keepPage,flipFor,Bit.duplicate,Bit.pair,add_zero] <;> grind

def schedule (f g h j : Edit X) (u : Op K X) :=
  flipFor j * u * flipFor h * u * flipFor g * u * flipFor f

theorem schedulePair (f g h j : Edit X) (u : Op K X) (cr : Cross u) :
    schedule (pairEdit f) (pairEdit g) (pairEdit h) (pairEdit j) (prod u u) =
      prod (schedule f g h j u) (schedule f g h j u) := by
  unfold schedule
  simp only [pairFlip,mul_assoc]
  simp only [prod_mul (flipCross _),prod_mul cr]

theorem copyMul (a b : Op K X) :
    Bit.duplicate a * Bit.duplicate b = Bit.duplicate (a*b) := by
  apply Op.point
  rintro x ⟨v,z⟩
  cases v <;> simp [Bit.duplicate,Bit.pair,add_zero,AddCommMonoid.zero_add,Op.mul_apply]

theorem scheduleKeep (f g h j : Edit X) (u : Op K X) :
    schedule (keepPage f) (keepPage g) (keepPage h) (keepPage j) (Bit.duplicate u) =
      Bit.duplicate (schedule f g h j u) := by
  simp only [schedule,keepFlip,copyMul]

def plainStart (b : Bool) := (b,b)
def plainBack (b : Bool) := (!b,!b)
def plainFore (b : Bool) := (b,!b)
def plainEnd (b : Bool) := (false,!b)

theorem atSeed :
    schedule plainStart plainBack plainFore plainEnd (image (Forest.seed (K:=K))).op = 1 := by
  have e : (image (Forest.seed (K:=K))).op = Block.lower 1 := by
    change 1 + (Block.lower 1 - 1 : Op K Bool) = _
    grind
  rw [e]
  apply Op.point
  intro x b
  cases b <;> simp [schedule,Op.mul_apply,flipFor,plainStart,plainBack,plainFore,plainEnd,
    Block.lower,Block.mat,zero_mul,one_mul,add_zero] <;> grind

#print axioms schedulePair
#print axioms scheduleKeep
#print axioms atSeed
end EntryClock.Ascent.Start
end


section
namespace EntryClock.EarlyWalsh.Focus
open Lean.Grind Merge
variable {K X : Type} [CommRing K] {n : Nat} {p : Pack X}
    (s : Focus p n) (half : K) (back : Bool)

def hits (f : X → K) (x : X) :=
  transform half back s.controls (fun i => f (s.fuse ((s.cut x).1,i))) (s.cut x).2

theorem hitsSkip (f : Bool × X → K) (b : Bool) (x : X) :
    s.skip.hits half back f (b,x) = s.hits half back (fun i => f (b,i)) x := rfl

theorem hitsTwin (f : X × X → K) (x y : X) :
    s.twin.hits half back f (x,y) =
      s.hits half back (fun i => s.hits half back (fun j => f (i,j)) y) x :=
  transformDouble half back s.controls
    (fun z => f (s.fuse ((s.cut x).1,z.1),s.fuse ((s.cut y).1,z.2))) (s.cut x).2 (s.cut y).2

theorem hitsMany (k : Nat) (f : (Fin k → X) → K) (x : Fin k → X) :
    (s.many k).hits half back f x =
      transform half back (s.controls.vector k)
        (fun i => f (fun t => s.fuse ((s.cut (x t)).1,i t))) (fun t => (s.cut (x t)).2) := rfl

#print axioms hitsSkip
#print axioms hitsTwin
#print axioms hitsMany
end EntryClock.EarlyWalsh.Focus
end


section
namespace EntryClock.EarlyWalsh
open Lean.Grind Lean.Grind.Semiring Graph Merge Wiring.Parallel
variable {K X J : Type} [CommRing K]



def Acts (half : K) (back : Bool) (p : Pack X) (a : Local K J) (embed : X → J) : Prop :=
  ∀ (x : J × Nat → K) (t : X) (d : Nat),
    a.app x (embed t,d) = transform half back p (fun i => x (embed i,d)) t

variable {half : K} {back : Bool} {p : Pack X} {a : Local K J} {embed : X → J}

def choice (half : K) (back : Bool) (J : Type) : Local K (Bool × J) :=
  if back then reverseWalsh half J else forwardWalsh K J

theorem oneBit (half : K) (back : Bool) (j : J) :
    Acts half back Pack.bit (choice half back J) (fun b => (b,j)) := by
  intro x t d
  cases back <;> cases t <;> rfl

theorem Acts.output (h : Acts half back p a embed) (b : Bool) :
    Acts half back p (Wiring.Parallel.output a) (fun i => (b,embed i)) := by
  intro x t d
  rw [output_app]
  exact h _ t d

theorem waveAppend (xs ys : List Nat) (z : Local K J) :
    allSame (xs ++ ys) z = allSame xs z * allSame ys z := by
  unfold allSame
  induction xs with
  | nil => rw [List.nil_append,wave,one_mul]
  | cons x xs ih => rw [List.cons_append,wave,wave,ih,mul_assoc]

theorem waveReverse {q : Phases K} (h : Good q a) {xs : List Nat} (nd : xs.Nodup) :
    allSame xs.reverse a = allSame xs a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hn,hd⟩ := List.nodup_cons.mp nd
    rw [List.reverse_cons,waveAppend,ih hd]
    unfold allSame
    simp only [wave,mul_one]
    exact cross (fun _ => h) h hn



structure Layout (s n : Nat) (slots : Fin n → X → J) (f : (Fin n → X) → Nat → J) : Prop where
  get : ∀ y (i : Fin n), f y (s+i.val) = slots i (y i)
  fixed : ∀ y z i, i<s ∨ s+n≤i → f y i = f z i

namespace Layout
variable {s n : Nat} {slots : Fin (n+1) → X → J} {f : (Fin (n+1) → X) → Nat → J}
  (h : Layout s (n+1) slots f)
include h

theorem head (y : Fin (n+1) → X) : f y s = slots 0 (y 0) := h.get y 0

theorem tail (i : X) :
    Layout (s+1) n (fun k => slots k.succ) (fun z => f (Fin.cases i z)) := by
  constructor
  · intro y j
    rw [show s+1+j.val=s+j.succ.val by simp only [Fin.val_succ];omega,h.get]
    rfl
  · intro y z j bad
    by_cases e : j=s
    · rw [e,h.head,h.head];rfl
    · apply h.fixed;omega

theorem edit (y : Fin (n+1) → X) (i : X) :
    Wiring.Parallel.put (f y) s (slots 0 i) = f (Fin.cases i (fun k => y k.succ)) := by
  funext k
  by_cases e : k=s
  · rw [e,atSelf,h.head];rfl
  · rw [Wiring.Parallel.put,ite_eq_right e]
    by_cases bad : k<s ∨ s+(n+1)≤k
    · exact h.fixed _ _ _ bad
    let j : Fin n := ⟨k-s-1,by omega⟩
    have a : k = s+j.succ.val := by simp only [Fin.val_succ,j];omega
    rw [a,h.get,h.get]
    rfl
end Layout

theorem liftRange (s n : Nat) (slots : Fin n → X → J)
    (h : ∀ i, Acts half back p a (slots i)) (f : (Fin n → X) → Nat → J)
    (hf : Layout s n slots f) :
    Acts half back (p.vector n) (allSame (List.range' s n) a) f := by
  induction n generalizing s with
  | zero =>
    intro x t d
    have e : (p.vector 0).get 0 = t := by funext i;exact Fin.elim0 i
    rw [List.range'_zero,allSame,wave,Op.one_apply]
    change x (f t,d) = x (f ((p.vector 0).get 0),d)
    rw [e]
  | succ n ih =>
    intro x t d
    rw [transformVector,List.range'_succ]
    let tail := allSame (List.range' (s+1) n) a
    change a.app (fun z => tail.app x (Wiring.Parallel.put (f t) s z.1,z.2)) (f t s,d) = _
    rw [hf.head,h 0]
    apply congrArg (fun v => transform half back p v (t 0))
    funext i
    rw [hf.edit]
    exact ih (s+1) (fun k => slots k.succ) (fun k => h k.succ)
      (fun z => f (Fin.cases i z)) (hf.tail i) x _ d

theorem liftReverse {q : Phases K} (good : Good q a) (n : Nat) (slots : Fin n → X → J)
    (h : ∀ i, Acts half back p a (slots i)) (f : (Fin n → X) → Nat → J)
    (hf : Layout 0 n slots f) :
    Acts half back (p.vector n) (allSame (List.range' 0 n).reverse a) f := by
  rw [waveReverse good (List.nodup_range' 1)]
  exact liftRange 0 n slots h f hf

#print axioms oneBit
#print axioms liftRange
#print axioms liftReverse
end EntryClock.EarlyWalsh
end


section
namespace EntryClock.Ascent.Atom
open Lean.Grind Lean.Grind.Semiring Graph Merge Wiring.Parallel
variable {K : Type} [CommRing K] (r : Atom K) (U G : Nat) {p : Phases K}
def inside (v : r.GU) := ∀ b, ¬ b<G → v b = (false,r.pack.get 0)
def valid (u : r.UP) := (∀ a, ¬ a<U → (u a).1 = false) ∧
  (∀ a b, ¬(a<U ∧ b<G) → (u a).2 b = (false,r.pack.get 0))
theorem valid_decode (x : r.Index U G) : r.valid U G (r.decode U G x) := by
  exact ⟨fun i h => by simp [decode,h],fun i j h => by simp [decode,h]⟩

theorem roundTrip (u : r.UP) (h : r.valid U G u) : r.decode U G (r.encode U G u) = u := by
  funext i
  simp only [decode,encode,Pack.left]
  apply Prod.ext
  · split
    · rfl
    · next e => exact (h.1 i e).symm
  · funext j
    dsimp only
    split
    · rfl
    · next e => exact (h.2 i j e).symm

theorem keepGuard (f : Nat → Local K (Bool × r.X)) :
    Respects (inside r G) (wave f (List.range' 0 G).reverse) := by
  apply respectsWave
  intro i hi x y e u hu d
  have eq : (fun z : (Bool × r.X) × Nat => x (put u i z.1,z.2)) =
      (fun z => y (put u i z.1,z.2)) := by
    funext z
    apply e
    intro b bad
    simp [put,show b ≠ i by omega,hu _ bad]
  simp only [mount,eq]

theorem keepGrid (f : Nat → Local K (r.GU)) (h : ∀ i, Respects (inside r G) (f i)) :
    Respects (valid r U G) (wave (fun i => output (f i)) (List.range' 0 U).reverse) := by
  apply respectsWave
  intro i hi x y e u hu d
  simp only [mount,output_app]
  have valid : inside r G (u i).2 := fun b bad => hu.2 i b (fun t => bad t.2)
  apply h i _ _ _ _ valid
  intro z hz n
  apply e
  constructor
  · intro a bad
    simp only [put,show a ≠ i by omega,ite_false]
    exact hu.1 _ bad
  · intro a b bad
    by_cases eq : a=i
    · subst a
      simp only [atSelf]
      exact hz _ (fun lt => bad ⟨hi,lt⟩)
    · simp only [put,eq,ite_false]
      exact hu.2 a b bad

theorem compress_mul {a : Local K r.UP} (h : Respects (r.valid U G) a) (b : Local K r.UP) :
    r.compress U G (a*b) = r.compress U G a * r.compress U G b := by
  apply Op.point
  rintro x ⟨u,d⟩
  simp only [compress,Op.mul_apply]
  apply h _ _ _ (r.decode U G u) (r.valid_decode _ _ u)
  intro y hy n
  rw [roundTrip _ _ _ _ hy]

theorem agentsMul {f g : Nat → Nat → Local K r.X}
    (hf : ∀ i j, Good p (f i j)) (hg : ∀ i j, Good p (g i j)) :
    r.agents U G (fun i j => f i j * g i j) = r.agents U G f * r.agents U G g := by
  have e : Respects (r.valid U G) (r.interior U G f) :=
    keepGrid _ _ _ _ (fun _ => keepGuard _ _ _)
  unfold agents
  rw [← compress_mul _ _ _ e]
  congr 1
  unfold interior
  have step (i : Nat) :
      wave (fun j => output (f i j) * output (g i j)) (List.range' 0 G).reverse =
        wave (fun j => output (f i j)) (List.range' 0 G).reverse *
          wave (fun j => output (g i j)) (List.range' 0 G).reverse :=
    wave_mul (fun j => (hf i j).output) (fun j => (hg i j).output) (reverseND G)
  simp only [output_mul,step]
  exact wave_mul (fun i => (goodWave (fun j => (hf i j).output) _).output)
    (fun i => (goodWave (fun j => (hg i j).output) _).output) (reverseND U)
#print axioms agentsMul
end EntryClock.Ascent.Atom
end


section
namespace EntryClock.Ascent
open Lean.Grind Lean.Grind.Semiring Graph Merge Instance.Copies.Serial
variable {K X : Type} [CommRing K] {h : K}

inductive Site where | ctl | front | back | swap | lo | hi
open Site

def word {A : Type} [Mul A] (f : Site → A) :=
  f ctl * f front * f lo * f back * f hi * f front * f swap * f lo * f swap * f back * f ctl

theorem transfer {A B : Type} [Mul A] [Mul B] {f : Site → A} {g : Site → B}
    (r : A → B → Prop) (base : ∀ j, r (f j) (g j))
    (mul : ∀ {a a' b b'}, r a b → r a' b' → r (a*a') (b*b')) :
    r (word f) (word g) := by
  have h := mul (mul (base ctl) (base front)) (base lo)
  have i := mul (mul (mul h (base back)) (base hi)) (base front)
  have j := mul (mul (mul i (base swap)) (base lo)) (base swap)
  exact mul (mul j (base back)) (base ctl)

theorem wordMap {A B : Type} [Mul A] [Mul B] (q : A → B) (f : Site → A)
    (ok : A → Prop) (base : ∀ j, ok (f j))
    (mul : ∀ {x y}, ok x → ok y → ok (x*y) ∧ q (x*y) = q x * q y) :
    q (word f) = word (fun j => q (f j)) := by
  have e := transfer (f:=f) (g:=fun j => q (f j))
    (fun a b => ok a ∧ q a=b) (fun j => ⟨base j,rfl⟩)
    (by intro x y t u ex ey
        exact ⟨(mul ex.1 ey.1).1,by rw [(mul ex.1 ey.1).2,ex.2,ey.2]⟩)
  exact e.2

structure Pattern (K : Type) [CommRing K] where
  X : Type
  pack : Pack X
  bits : X → List Bool
  op : Site → Op K X
  cross : ∀ j, Cross (op j)

namespace Pattern
variable (z : Pattern K)
def atSite (j : Site) : Atom K := ⟨z.X,z.pack,z.bits,z.op j,z.cross j⟩
theorem wordCross : Cross (word z.op) := by
  have e := transfer (f:=z.op) (g:=z.op) (fun a _ => Cross a) z.cross
    (fun ha hb => Cross.mul ha hb)
  exact e
def goal : Atom K := ⟨z.X,z.pack,z.bits,word z.op,z.wordCross⟩
def twin : Pattern K :=
  ⟨z.X × z.X,z.pack.double,fun x => z.bits x.1 ++ z.bits x.2,
    fun i => prod (z.op i) (z.op i),fun i => (z.cross i).prod (z.cross i)⟩
def raise : Pattern K :=
  ⟨Bool × z.X,Pack.bit.pair z.pack,fun x => z.bits x.2,
    fun i => Bit.duplicate (z.op i),fun i => (z.cross i).pair Cross.zero Cross.zero (z.cross i)⟩
def extend := z.twin.twin.twin.twin.twin.twin.twin.twin.raise

def lift : Nat → Pattern K
  | 0 => z
  | n+1 => (lift n).extend

theorem same {X : Type} (pack : Pack X) (bits : X → List Bool)
    {a b : Op K X} (ha : Cross a) (hb : Cross b) (eq : a=b) :
    Atom.mk X pack bits a ha = Atom.mk X pack bits b hb := by subst a; rfl

theorem twin_goal : z.twin.goal = z.goal.twin := by
  apply same _ _
  exact (wordMap (fun a => prod a a) z.op Cross z.cross
    (fun h g => ⟨h.mul g,(prod_mul h).symm⟩)).symm

theorem duplicate_app (b : Op K X) (x : Bool × X → K) (z : Bool × X) :
    (Bit.duplicate b).app x z = b.app (fun i => x (z.1,i)) z.2 := by
  cases h : z.1 <;> simp [Bit.duplicate,Bit.pair,h,add_zero,AddCommMonoid.zero_add]

theorem duplicate_mul (a b : Op K X) :
    Bit.duplicate (a*b) = Bit.duplicate a * Bit.duplicate b := by
  apply Op.point
  intro x z
  simp only [duplicate_app,Op.mul_apply]

theorem raise_goal : z.raise.goal = z.goal.raise := by
  apply same _ _
  exact (wordMap Bit.duplicate z.op Cross z.cross
    (fun h g => ⟨h.mul g,duplicate_mul _ _⟩)).symm

theorem extend_goal : z.extend.goal = z.goal.extend := by
  simp only [extend,Atom.extend,Atom.group,raise_goal,twin_goal]
theorem lift_goal (n : Nat) : (z.lift n).goal = z.goal.repeat n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lift,Atom.repeat,extend_goal,ih]

theorem twin_at (j : Site) : z.twin.atSite j = (z.atSite j).twin := rfl
theorem raise_at (j : Site) : z.raise.atSite j = (z.atSite j).raise := rfl
theorem lift_at (j : Site) (n : Nat) : (z.lift n).atSite j = (z.atSite j).repeat n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [lift,Atom.repeat,← ih]
    simp only [extend,Atom.extend,Atom.group,raise_at,twin_at]

#print axioms lift_goal
#print axioms lift_at
end Pattern
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent.Atom
open Lean.Grind Merge Graph.Signed
variable {K : Type} [CommRing K] (a : Atom K) (U G q : Nat)

abbrev Strip := Nat → Bool × a.Index U G
abbrev Sections := Nat → Nat → Data (a.Strip U G) K
abbrev Registers := Fin q → Wiring.Fields a.X U G
def chart := (a.codec U G).vector q
local notation "C" => a.codec U G
local notation "V" => a.chart U G q
local notation "P" => Codec.word q

def stripOk (z : a.Strip U G) :=
  ∀ i, q ≤ i → (z i).1 = false ∧ (z i).2.val = 0

def strip (page : Nat → Bool) (y : a.Registers U G q) : a.Strip U G :=
  fun i => (page i,if hi : i < q then ⟨(C).put (y ⟨i,hi⟩),(C).bound _⟩ else 0)

def registers (z : a.Strip U G) : a.Registers U G q :=
  fun i => (C).get (z i).2.val

def slot (high : Nat) (z : a.Strip U G) :=
  (high*(P).size + ((P).rank (fun i => (z i).1)).val)*2^(V).bits +
    (V).put (a.registers U G q z)

def size := (P).size*2^(V).bits

def read (k : Nat) : a.Strip U G :=
  a.strip U G q ((P).read ((k/2^(V).bits)%(P).size)) ((V).get (k%2^(V).bits))

def display (x : a.Sections U G) : Port.Bank K :=
  fun l d k => x l (k/a.size U G q) (a.read U G q k) d

def extendBank (x : Port.Bank K) : a.Sections U G :=
  fun l i z d => x l d (a.slot U G q i z)

theorem registersStrip (page : Nat → Bool) (y : a.Registers U G q) :
    a.registers U G q (a.strip U G q page y) = y := by
  funext i
  simp only [registers,strip,dite_eq_left i.isLt,Pack.left]

theorem stripValid (page : Nat → Bool) (clean : ∀ i, q≤i → page i = false)
    (y : a.Registers U G q) : a.stripOk U G q (a.strip U G q page y) := by
  intro i hi
  simp only [strip,dite_eq_right (Nat.not_lt.mpr hi),clean _ hi,Fin.val_zero,and_self]

theorem stripSlot (high : Nat) (page : Nat → Bool) (y : a.Registers U G q) :
    a.slot U G q high (a.strip U G q page y) =
      (high*(P).size + ((P).rank page).val)*2^(V).bits + (V).put y := by
  rw [slot,registersStrip]
  rfl

theorem stripBack (z : a.Strip U G) (ok : a.stripOk U G q z) :
    a.strip U G q (fun i => (z i).1) (a.registers U G q z) = z := by
  funext i
  refine Prod.ext rfl (Fin.ext ?_)
  by_cases hi : i < q
  · simp only [strip,dite_eq_left hi,registers,(C).right _ (z i).2.isLt]
  · simpa only [strip,dite_eq_right hi,Fin.val_zero] using (ok i (Nat.le_of_not_lt hi)).2.symm

theorem goodRead (k : Nat) : a.stripOk U G q (a.read U G q k) :=
  a.stripValid U G q _ ((Codec.word_ok ..).1 ((P).valid _ (Nat.mod_lt _ (P).pos))) _

theorem unpad (k : Nat) :
    a.slot U G q (k/a.size U G q) (a.read U G q k) = k := by
  rw [read,stripSlot,(V).right _ (Nat.mod_lt _ (Nat.two_pow_pos _)),
    (P).rank_read _ (Nat.mod_lt _ (P).pos),size,Nat.mul_comm (P).size,
    ← Nat.div_div_eq_div_mul,Nat.div_add_mod',Nat.div_add_mod']

theorem atSlot (i : Nat) (z : a.Strip U G) (ok : a.stripOk U G q z) :
    a.read U G q (a.slot U G q i z) = z := by
  have hz : (P).ok (fun k => (z k).1) := (Codec.word_ok ..).2 (fun k hk => (ok k hk).1)
  rw [read,slot,Port.div_at _ (Pack.bound _ _),Port.mod_at _ (Pack.bound _ _),
    Port.mod_at _ (Fin.isLt _),(P).read_rank _ hz,Pack.left,stripBack a U G q z ok]

theorem highSlot (i : Nat) (z : a.Strip U G) :
    a.slot U G q i z / a.size U G q = i := by
  rw [size,Nat.mul_comm,← Nat.div_div_eq_div_mul,slot,
    Port.div_at _ (Pack.bound _ _),Port.div_at _ (Fin.isLt _)]

theorem displaySlot (x : a.Sections U G) (l d high : Nat) (z : a.Strip U G)
    (ok : a.stripOk U G q z) :
    a.display U G q x l d (a.slot U G q high z) = x l high z d := by
  rw [display,highSlot,atSlot a U G q _ z ok]

theorem displayExtend (x : Port.Bank K) : a.display U G q (a.extendBank U G q x) = x := by
  funext l d k
  rw [display,extendBank,unpad]

#print axioms stripSlot
#print axioms displaySlot
#print axioms displayExtend
end EntryClock.Ascent.Atom
end


section
namespace EntryClock.Ascent.Start
open Lean.Grind Lean.Grind.Semiring Graph Merge Wiring.Parallel
set_option synthInstance.maxSize 512
variable {K X : Type} [CommRing K]

structure Frame (a : Atom K) (n : Nat) where
  f : Edit a.X
  g : Edit a.X
  h : Edit a.X
  j : Edit a.X
  scalar : schedule f g h j a.op = 1
  width : ∀ z, (a.bits z).length = n
  still : ∀ z, a.bits (f z).2 = a.bits z
  shiftG : ∀ z, a.bits (g z).2 = (a.bits z).map Bool.not
  shiftH : ∀ z, a.bits (h z).2 = (a.bits z).map Bool.not
  shiftJ : ∀ z, a.bits (j z).2 = (a.bits z).map Bool.not

def initial : Frame (image (Forest.seed (K:=K))) 1 where
  f := plainStart
  g := plainBack
  h := plainFore
  j := plainEnd
  scalar := atSeed
  width _ := rfl
  still _ := rfl
  shiftG _ := rfl
  shiftH _ := rfl
  shiftJ _ := rfl

namespace Frame
variable {a : Atom K} {n : Nat} (s : Frame a n)

def double : Frame a.twin (n+n) where
  f := pairEdit s.f
  g := pairEdit s.g
  h := pairEdit s.h
  j := pairEdit s.j
  scalar := by
    change schedule _ _ _ _ (prod a.op a.op) = (1 : Op K (a.X × a.X))
    rw [schedulePair _ _ _ _ _ a.cross,s.scalar]
    apply Op.point;intro x z
    simp only [prod,Op.one_apply]
  width _ := by simp only [Atom.twin,List.length_append,s.width]
  still _ := by simp only [Atom.twin,pairEdit,s.still]
  shiftG _ := by simp only [Atom.twin,pairEdit,s.shiftG,List.map_append]
  shiftH _ := by simp only [Atom.twin,pairEdit,s.shiftH,List.map_append]
  shiftJ _ := by simp only [Atom.twin,pairEdit,s.shiftJ,List.map_append]

def parent : Frame a.raise n where
  f := keepPage s.f
  g := keepPage s.g
  h := keepPage s.h
  j := keepPage s.j
  scalar := by
    change schedule _ _ _ _ (Bit.duplicate a.op) = (1 : Op K (Bool × a.X))
    rw [scheduleKeep,s.scalar]
    apply Op.point;rintro x ⟨b,z⟩
    cases b <;> simp [Bit.duplicate,Bit.pair,add_zero] <;> grind
  width z := s.width z.2
  still z := s.still z.2
  shiftG z := s.shiftG z.2
  shiftH z := s.shiftH z.2
  shiftJ z := s.shiftJ z.2

def up : Frame a.extend (n*256) := by
  have e := s.double.double.double.double.double.double.double.double.parent
  exact (show ∀ {i : Nat}, Frame a.extend i → i=n*256 → Frame a.extend (n*256) from
    fun x h => h ▸ x) e (by omega)

end Frame

def leaves (K : Type) [CommRing K] (m : Nat) := (image (Forest.seed (K:=K))).repeat m
def frame : (m : Nat) → Frame (leaves K m) (2^(8*m))
  | 0 => initial
  | m+1 => by
    rw [Nat.mul_succ,Nat.pow_add]
    exact (frame m).up

#print axioms initial
#print axioms frame
end EntryClock.Ascent.Start
end


section
namespace EntryClock.EarlyWalsh
open Lean.Grind Merge Wiring Wiring.Parallel
variable {K X : Type} [CommRing K] {m : Nat}
  (r : Forest K (2^m) (8*m+8) 8) (U G : Nat)
  {half : K} {back : Bool} {p : Pack X} {q : Phases K}
  {a : Local K (Bool × r.X)}
  (upper : Fin U → Bool) (slots : Fin U → Fin G → X → Bool × r.X)

def cell (y : Fin U → Fin G → X) : Addr r U G :=
  let z : Fields r.X U G := fun i => (upper i,fun j => slots i j (y i j))
  ⟨(codec r U G).put z,(codec r U G).bound z⟩

def groupAt (i : Fin U) (y : Fin G → X) : GuardVector r :=
  fun j => if hj : j < G then slots i ⟨j,hj⟩ (y ⟨j,hj⟩) else (false,r.pack.get 0)

theorem groupLayout (i : Fin U) :
    Layout 0 G (slots i) (groupAt r U G slots i) := by
  constructor
  · intro y j
    simp only [Nat.zero_add,groupAt,dite_eq_left j.isLt]
  · intro y z j bad
    have no : ¬j < G := by omega
    simp only [groupAt,dite_eq_right no]

theorem cellLayout :
    Layout 0 U (fun i y => (upper i,groupAt r U G slots i y))
      (fun z => unpackAt r U G (cell r U G upper slots z)) := by
  constructor
  · intro y i
    simp only [Nat.zero_add,unpackAt,packVector,Wiring.get,cell,Pack.left,dite_eq_left i.isLt]
    refine Prod.ext rfl ?_
    funext j
    by_cases hj : j < G
    · simp only [groupAt,dite_eq_left hj,dite_eq_left (And.intro i.isLt hj)]
    · simp only [groupAt,dite_eq_right hj,dite_eq_right (show ¬(i.val<U ∧ j<G) by omega)]
  · intro y z i bad
    have no : ¬i < U := by omega
    simp only [unpackAt,packVector,Wiring.get,cell,Pack.left,dite_eq_right no]
    refine Prod.ext rfl ?_
    funext j
    simp only [dite_eq_right (show ¬(i<U ∧ j<G) by omega)]

theorem packedLift (good : Good q a) (hs : ∀ i j, Acts half back p a (slots i j)) :
    Acts half back ((p.vector G).vector U) (packedGang r U G a) (cell r U G upper slots) := by
  have z (i : Fin U) := (liftReverse good G (slots i) (hs i)
    (groupAt r U G slots i) (groupLayout r U G slots i)).output (upper i)
  have u := liftReverse (goodWave (fun _ => good) (List.range' 0 G).reverse).output
    U _ z _ (cellLayout r U G upper slots)
  intro x t d
  let h := u (fun y => x (repack r U G y.1,y.2)) t d
  have e (j : Addr r U G) : repack r U G (unpackAt r U G j) = j := put_get r U G j
  simp only [e] at h
  exact h

#print axioms packedLift
end EntryClock.EarlyWalsh
end


section
namespace EntryClock.Ascent
open Lean.Grind Lean.Grind.Semiring Graph Merge Instance.Copies.Serial Site
variable {K : Type} [CommRing K] {t s : Nat} {h : K} (e : h+h=1)

def splitOp (r : Forest K t s 0) : Site → Op K (Bool × r.X)
  | ctl => Bit.control (sign r.p)
  | front => Bit.walsh
  | back => Bit.invWalsh h
  | swap => Bit.switch
  | lo => (image (r.branch e true)).op
  | hi => (image (r.branch e false)).op

def splitAt (r : Forest K t s 0) : Pattern K where
  X := Bool × r.X
  pack := Pack.bit.pair r.pack
  bits x := r.bits x.2
  op := splitOp e r
  cross := by
    intro j
    cases j
    · exact Cross.pair Cross.one Cross.zero Cross.zero (Cross.parity r.p)
    · exact Cross.pair Cross.one Cross.one Cross.one Cross.one.neg
    · exact Cross.pair (Cross.half e) (Cross.half e) (Cross.half e) (Cross.half e).neg
    · exact Cross.pair Cross.zero Cross.one Cross.one Cross.zero
    · exact (image (r.branch e true)).cross
    · exact (image (r.branch e false)).cross

theorem splitGoal (r : Forest K t s 0) : (splitAt e r).goal = (image r).raise := by
  apply Pattern.same _ _
  exact Forest.branchEval r e

def branch (low : Nat → Bool) (i m : Nat) :=
  (splitAt e (eight (Forest.tree e low i))).lift (m-(i+1))

theorem branch_goal (low : Nat → Bool) (i m : Nat) (lt : i<m) :
    (branch e low i m).goal = stage e low i m := by
  rw [branch,Pattern.lift_goal,splitGoal,group_eq,stage,
    show m-i=m-(i+1)+1 by omega,Atom.repeat_succ]
  rfl

theorem selected (low : Nat → Bool) (i m : Nat) (b : Bool) :
    (branch e low i m).atSite (if b then lo else hi) =
      stage e (markAt (i+1) b low) (i+1) m := by
  rw [branch,Pattern.lift_at,stage,mark_eq]
  cases b <;> rfl

#print axioms branch_goal
#print axioms selected
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent
open Lean.Grind Lean.Grind.Semiring Graph Merge Wiring Wiring.Parallel
variable {K X : Type} [CommRing K] {p q : Phases K}

theorem coded {f : Data X K → Nat → K} (sub : ∀ i, ∃ j, q.T i = p.T j)
    (hf : Piece p f) (n : Nat) (bs : List Bool) : Piece p (fun x => q.code n bs (f x)) := by
  induction bs generalizing f n with
  | nil => exact hf
  | cons b bs ih =>
    cases b
    · exact ih hf _
    · obtain ⟨j,h⟩ := sub n
      simp only [Phases.code,ite_true,h]
      exact ih (.call j hf) _

namespace Atom
variable (a : Atom K)

theorem plainGood (p : Phases K) : Good p (plain a.op) := by
  intro j
  unfold Parallel.read
  simp only [plain,← Pack.eval a.pack a.op a.cross]
  generalize 2^a.pack.bits = n
  induction n with
  | zero => exact .zero
  | succ n ih => exact .plus ih (.scale _ (.get _))

theorem diagonalGood (sub : ∀ i, ∃ j, q.T i = p.T j) (offset : Nat) :
    Good p (a.diagonal q offset) :=
  fun i => coded sub (.get i) offset (a.bits i)

theorem phaseGood (sub : ∀ i, ∃ j, q.T i = p.T j) (offset : Nat) :
    Good p (a.phase q offset) :=
  ((a.diagonalGood sub offset).mul (a.plainGood p)).mul (a.diagonalGood sub offset)

theorem diagonal_sq (q : Phases K) (offset : Nat) :
    a.diagonal q offset * a.diagonal q offset = 1 := by
  apply Op.point
  intro x y
  simp only [Op.mul_apply,diagonal,Op.one_apply]
  exact congrFun (q.cancel offset (a.bits y.1) (fun d => x (y.1,d))) y.2

def embed (q : Phases K) (offset : Nat) (f : Op K a.X) :=
  a.diagonal q offset * plain f * a.diagonal q offset

theorem embed_mul (q : Phases K) (offset : Nat) (f g : Op K a.X) :
    a.embed q offset (f*g) = a.embed q offset f * a.embed q offset g := by
  have e : plain (f*g) = plain f * plain g := by apply Op.point;intro x y;rfl
  unfold embed
  rw [e]
  simp only [mul_assoc]
  rw [← mul_assoc (a.diagonal q offset) (a.diagonal q offset),diagonal_sq,one_mul]

theorem gridGood (U G m : Nat) (sub : ∀ i, ∃ j, q.T i = p.T j) :
    Good p (a.grid U G m q) := a.agentsGood U G (fun _ _ => a.phaseGood sub _)

#print axioms phaseGood
#print axioms gridGood
end Atom

namespace Pattern
variable (z : Pattern K)
theorem phaseWord (q : Phases K) (o : Nat) :
    z.goal.phase q o = word (fun j => (z.atSite j).phase q o) :=
  wordMap (z.goal.embed q o) z.op Cross z.cross
    (fun h g => ⟨h.mul g,z.goal.embed_mul q o _ _⟩)

#print axioms phaseWord
end Pattern
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent.Atom
open Lean.Grind Graph Merge Wiring Wiring.Parallel EarlyWalsh
variable {K X : Type} [CommRing K] (a : Atom K) (U G q : Nat)
  {half : K} {back : Bool} {p : Pack X} {ph : Phases K}
  {op : Local K a.X}
  (embed : Fin U → Fin G → X → Bool × a.X)
  (upper : Fin U → Bool)
local notation "C" => a.codec U G

def coded (y : Fin U → Fin G → X) : a.Index U G :=
  let z : Wiring.Fields a.X U G := fun i => (upper i,fun j => embed i j (y i j))
  ⟨(C).put z,(C).bound z⟩

def fields (i : Fin U) (y : Fin G → X) : a.GU :=
  fun j => if hj : j < G then embed i ⟨j,hj⟩ (y ⟨j,hj⟩) else (false,a.pack.get 0)

theorem innerLayout (i : Fin U) :
    EarlyWalsh.Layout 0 G (embed i) (a.fields U G embed i) := by
  constructor
  · intro y j
    simp only [Nat.zero_add,fields,dite_eq_left j.isLt]
  · intro y z j bad
    have no : ¬j < G := by omega
    simp only [fields,dite_eq_right no]

theorem outerLayout :
    EarlyWalsh.Layout 0 U (fun i y => (upper i,a.fields U G embed i y))
      (fun z => a.decode U G (a.coded U G embed upper z)) := by
  constructor
  · intro y i
    simp only [Nat.zero_add,decode,coded,Pack.left,dite_eq_left i.isLt]
    refine Prod.ext rfl ?_
    funext j
    by_cases hj : j < G
    · simp only [fields,dite_eq_left hj,dite_eq_left (And.intro i.isLt hj)]
    · simp only [fields,dite_eq_right hj,dite_eq_right (show ¬(i.val<U ∧ j<G) by omega)]
  · intro y z i bad
    have no : ¬i < U := by omega
    simp only [decode,coded,Pack.left,dite_eq_right no]
    refine Prod.ext rfl ?_
    funext j
    simp only [dite_eq_right (show ¬(i<U ∧ j<G) by omega)]

theorem encodeDecode (j : a.Index U G) : a.encode U G (a.decode U G j) = j := by
  apply Fin.ext
  refine Eq.trans (congrArg (C).put ?_) ((C).right j.val j.isLt)
  funext i
  simp only [decode,dite_eq_left i.isLt]
  refine Prod.ext rfl ?_
  funext k
  simp only [dite_eq_left (And.intro i.isLt k.isLt)]

theorem liftAgent (good : Good ph op)
    (hs : ∀ i j, Acts half back p (output op) (embed i j)) :
    Acts half back ((p.vector G).vector U)
      (a.agents U G (fun _ _ => op)) (a.coded U G embed upper) := by
  have z (i : Fin U) := (liftReverse good.output G (embed i) (hs i)
    (a.fields U G embed i) (a.innerLayout U G embed i)).output (upper i)
  have u := liftReverse (goodWave (fun _ => good.output) (List.range' 0 G).reverse).output
    U _ z _ (a.outerLayout U G embed upper)
  intro x t d
  have h := u (fun y => x (a.encode U G y.1,y.2)) t d
  simp only [encodeDecode] at h
  exact h

variable (page : Nat → Bool) (up : Fin q → Fin U → Bool)
  (slots : Fin q → Fin U → Fin G → X → Bool × a.X)

def filled (y : Fin q → Fin U → Fin G → X) : a.Registers U G q :=
  fun i j => (up i j,fun k => slots i j k (y i j k))

theorem acrossLayout :
    EarlyWalsh.Layout 0 q (fun i y => (page i,a.coded U G (slots i) (up i) y))
      (fun z => a.strip U G q page (a.filled U G q up slots z)) := by
  constructor
  · intro y i
    simp only [Nat.zero_add,strip,dite_eq_left i.isLt];rfl
  · intro y z i bad
    have no : ¬i < q := by omega
    simp only [strip,dite_eq_right no]

def action (z : Local K a.X) :=
  allSame (List.range' 0 q) (output (a.agents U G (fun _ _ => z)))

theorem liftHomes (good : Good ph op)
    (hs : ∀ i j k, Acts half back p (output op) (slots i j k))
    (x : Data (a.Strip U G) K) (t : Fin q → Fin U → Fin G → X) (d : Nat) :
    Wiring.Parallel.read (a.action U G q op) x
      (a.strip U G q page (a.filled U G q up slots t)) d =
    transform half back (((p.vector G).vector U).vector q)
      (fun y => x (a.strip U G q page (a.filled U G q up slots y)) d) t := by
  have e (i : Fin q) := (a.liftAgent U G (slots i) (up i) good (hs i)).output (page i)
  have z := liftRange 0 q _ e _ (a.acrossLayout U G q page up slots)
  exact z (fun y => x y.1 y.2) t d

#print axioms encodeDecode
#print axioms liftAgent
#print axioms liftHomes
end EntryClock.Ascent.Atom
end


section
namespace EntryClock.Ascent.Start
open Lean.Grind Lean.Grind.Semiring Graph Merge Wiring.Parallel
set_option synthInstance.maxSize 512
variable {K X : Type} [CommRing K]

variable (q : Phases K) (i : Nat)

theorem codeSwap (bs cs : List Bool) (x : Nat → K) :
    q.code i bs (q.code i cs x) = q.code i cs (q.code i bs x) := by
  suffices ∀ j y, q.code j bs (q.code i cs y) = q.code i cs (q.code j bs y) from this i x
  induction bs with
  | nil => intro j y;rfl
  | cons b bs ih =>
    intro j y
    cases b <;> simp only [Phases.code,Bool.false_eq_true,ite_true,ite_false,q.through,ih]

theorem complement (bs : List Bool) (x : Nat → K) :
    q.code i bs (q.code i (bs.map Bool.not) x) =
      q.code i (List.replicate bs.length true) x := by
  induction bs generalizing i x with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp only [List.map_cons,List.length_cons,List.replicate_succ,Phases.code,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_false,ite_true,q.through,ih]

def sweep (X : Type) (n : Nat) : Local K X where
  app x z := q.code i (List.replicate n true) (fun d => x (z.1,d)) z.2
  linear x y z := by
    simpa only [one_mul] using congrFun (q.combo i (List.replicate n true)
      (fun d => x (z.1,d)) (fun d => y (z.1,d)) 1) z.2

theorem sweepSquare (n : Nat) :
    sweep q i X n * sweep q i X n = 1 := by
  apply Op.point;intro x z
  simp only [sweep,Op.mul_apply,q.cancel,Op.one_apply]

theorem sweepPlain (n : Nat) {u : Op K X} (hu : Cross u) :
    Atom.plain u * sweep q i X n = sweep q i X n * Atom.plain u := by
  let a : Op K Nat := ⟨q.code i (List.replicate n true),fun x y d => by
    simpa only [one_mul] using congrFun (q.combo i (List.replicate n true) x y 1) d⟩
  apply Op.point;intro x z
  exact hu a (fun j d => x (j,d)) z.1 z.2

theorem plainMul (a b : Op K X) : Atom.plain a * Atom.plain b = Atom.plain (a*b) := rfl
theorem plainOne : Atom.plain (1 : Op K X) = 1 := by
  apply Op.point;intro x z
  simp only [Atom.plain,Op.one_apply]

#print axioms complement
#print axioms sweepPlain
end EntryClock.Ascent.Start
end


section
namespace EntryClock.EarlyWalsh
open Lean.Grind Merge Wiring Wiring.Parallel Instance.Copies Guards
set_option synthInstance.maxSize 512
variable {K X : Type} [CommRing K] (v : Instance K) (h : Nat)
  {half : K} {back : Bool} {p : Pack X} {q : Phases K}
  {a : Local K (Bool × v.forest.X)}
  (page : Nat → Bool) (upper : Fin (2^h) → Fin v.U → Bool)
  (slots : Fin (2^h) → Fin v.U → Fin v.G → X → Bool × v.forest.X)
local notation "Q" => 2^h
local notation "Cells" => cell v.forest v.U v.G

def grid (y : Fin (Q) → Fin v.U → Fin v.G → X) : Private v.forest.X (Q) v.U v.G :=
  fun i j => (upper i j,fun k => slots i j k (y i j k))

theorem homeLayout :
    Layout 0 (Q) (fun i y => (page i,(Cells) (upper i) (slots i) y))
      (fun z => strip v h page (grid v h upper slots z)) := by
  constructor
  · intro y i
    simp only [Nat.zero_add,strip,dite_eq_left i.isLt];rfl
  · intro y z i bad
    have no : ¬i < Q := by omega
    simp only [strip,dite_eq_right no]

theorem homeLift (good : Good q a)
    (hs : ∀ i j k, Acts half back p a (slots i j k))
    (x : Data v.Strip K) (t : Fin (Q) → Fin v.U → Fin v.G → X) (d : Nat) :
    guardLayer v (List.range' 0 (Q)) a x (strip v h page (grid v h upper slots t)) d =
    transform half back (((p.vector v.G).vector v.U).vector (Q))
      (fun y => x (strip v h page (grid v h upper slots y)) d) t := by
  have e (i : Fin (Q)) := (packedLift v.forest v.U v.G
    (upper i) (slots i) good (hs i)).output (page i)
  have z := liftRange 0 (Q) _ e _ (homeLayout v h page upper slots)
  exact z (fun y => x y.1 y.2) t d

def guardBit (i : Bool) (j : v.forest.X) : Bool × v.forest.X := (i,j)

theorem choiceGood (q : Phases K) (half : K) (back : Bool) (J : Type) :
    Good q (choice half back J) := by
  cases back
  · exact goodForwardWalsh q J
  · exact goodReverseWalsh q half J

theorem logicalGuard (half : K) (back : Bool) (a : Other v.forest.X (Q) v.U v.G)
    (x : Data v.Strip K) (t : Controls (Q) v.U v.G) (d : Nat) :
    guardLayer v (List.range' 0 (Q)) (choice half back v.forest.X) x
      (strip v h page (merge (Q) v.U v.G a t)) d =
    tensor half back ((Q)*(v.U*v.G))
      (fun j => x (strip v h page (merge (Q) v.U v.G a ((bits (Q) v.U v.G).get j))) d)
      ((bits (Q) v.U v.G).put t) := by
  have e := homeLift v h page (fun i j => (a i j).1)
    (fun i j k b => (b,(a i j).2 k)) (choiceGood v.ops half back v.forest.X)
    (fun i j k => oneBit half back ((a i j).2 k)) x t d
  rw [transform] at e
  rw [← liveBits (Q) v.U v.G]
  exact e

#print axioms homeLift
#print axioms logicalGuard
end EntryClock.EarlyWalsh
end


section
namespace EntryClock.Ascent.Atom
open Lean.Grind Graph Merge Wiring Wiring.Parallel EarlyWalsh
variable {K : Type} [CommRing K] (a : Atom K) (U G q : Nat)
    {n g : Nat} (s : Focus a.pack n) {half : K} {back : Bool}
    {ph : Phases K} {op : Local K a.X}


def pointwise (half : K) (back : Bool) (z : Local K a.X) :=
  ∀ (x : a.X × Nat → K) (t : a.X) (d : Nat),
    z.app x (t,d) = s.hits half back (fun j => x (j,d)) t

theorem onFiber (h : a.pointwise s half back op) (r : s.Y) :
    Acts half back s.controls op (fun z => s.fuse (r,z)) := by
  intro x t d
  rw [h,Focus.hits,s.right]

def allFocus : Focus (a.chart U G q) (q*(U*(G*n))) :=
  (((s.skip.many G).skip.many U).many q)

theorem chartBits : (a.chart U G q).bits = (a.codec U G).bits * q := by
  rw [chart,Pack.width,Nat.mul_comm]

def focusOrder (room : (a.codec U G).bits * q ≤ g) : Order g :=
  (a.allFocus U G q s).order (by rwa [chartBits])

theorem logical (good : Good ph op) (h : a.pointwise s half back op)
    (page : Nat → Bool) (t : a.Registers U G q) (x : Data (a.Strip U G) K) (d : Nat) :
    Wiring.Parallel.read (a.action U G q op) x (a.strip U G q page t) d =
      (a.allFocus U G q s).hits half back (fun y => x (a.strip U G q page y) d) t := by
  let y (i : Fin q) (j : Fin U) (k : Fin G) := (t i j).2 k
  let slots (i : Fin q) (j : Fin U) (k : Fin G) (b : s.Z) :=
    ((y i j k).1,s.fuse ((s.cut (y i j k).2).1,b))
  let controls (i : Fin q) (j : Fin U) (k : Fin G) := (s.cut (y i j k).2).2
  let up (i : Fin q) (j : Fin U) := (t i j).1
  have e (i : Fin q) (j : Fin U) (k : Fin G) :
      Acts half back s.controls (output op) (slots i j k) :=
    (a.onFiber s h (s.cut (y i j k).2).1).output (y i j k).1
  have z := a.liftHomes U G q page up slots good e x controls d
  have r : a.filled U G q up slots controls = t := by
    funext i j
    refine Prod.ext rfl ?_
    funext k
    exact Prod.ext rfl (s.left _)
  rw [r] at z
  exact z

#print axioms focusOrder
#print axioms logical
end EntryClock.Ascent.Atom
end


section
namespace EntryClock.Ascent.Start
open Lean.Grind Lean.Grind.Semiring Graph Merge Wiring.Parallel
set_option synthInstance.maxSize 512
variable {K X : Type} [CommRing K]

variable (a : Atom K) (q : Phases K) (i n : Nat)
local notation "D" => Atom.diagonal a q i
local notation "T" => sweep q i a.X n

theorem diagSq : (D)*(D) = 1 := by
  apply Op.point;intro x z
  simp only [Op.mul_apply,Atom.diagonal,Phases.cancel,Op.one_apply]

theorem matrixPass : (D)*(T) = (T)*(D) := by
  apply Op.point;intro x z
  exact congrFun (codeSwap q i _ _ (fun d => x (z.1,d))) z.2

theorem negCode (bs : List Bool) (x : Nat → K) :
    q.code i bs (fun d => -x d) = fun d => -q.code i bs x d := by
  have r := q.combo i bs (fun _ => 0) x (-1)
  simpa only [Ring.neg_mul,one_mul,AddCommMonoid.zero_add,q.zero] using r

theorem moveStill (f : Edit a.X) (hs : ∀ z, a.bits (f z).2 = a.bits z) :
    (D) * twist f * (D) = Atom.plain (flipFor f) := by
  apply Op.point;rintro x ⟨z,d⟩
  cases h : (f z).1 <;>
    simp [Op.mul_apply,Atom.diagonal,twist,applySign,Atom.plain,flipFor,h,hs,negCode,q.cancel]

theorem moveAll (f : Edit a.X) (hw : ∀ z, (a.bits z).length=n)
    (hs : ∀ z, a.bits (f z).2 = (a.bits z).map Bool.not) :
    (D) * twist f * (D) = (T) * Atom.plain (flipFor f) := by
  apply Op.point;rintro x ⟨z,d⟩
  cases h : (f z).1 <;>
    simp [Op.mul_apply,Atom.diagonal,twist,applySign,Atom.plain,flipFor,h,hs,negCode,
      sweep,complement,hw]

theorem transport {A : Type} [Ring A] (d t x f g h j : A) (dd : d*d=1) (tt : t*t=1)
    (dt : d*t=t*d) (xt : x*t=t*x) (jt : j*t=t*j) (ht : h*t=t*h)
    (one : j*x*h*x*g*x*f=1) :
    (d*(t*j)*d)*(d*x*d)*(d*(t*h)*d)*(d*x*d)*(d*(t*g)*d)*(d*x*d)*(d*f*d)=t := by
  have rd (y : A) : d*(d*y)=y := by rw [←mul_assoc,dd,one_mul]
  have rt (y : A) : t*(t*y)=y := by rw [←mul_assoc,tt,one_mul]
  have rx (y : A) : x*(t*y)=t*(x*y) := by rw [←mul_assoc,xt,mul_assoc]
  have rj (y : A) : j*(t*y)=t*(j*y) := by rw [←mul_assoc,jt,mul_assoc]
  have rh (y : A) : h*(t*y)=t*(h*y) := by rw [←mul_assoc,ht,mul_assoc]
  have ro (y : A) : j*(x*(h*(x*(g*(x*(f*y))))))=y := by
    simpa only [mul_assoc,one_mul] using congrArg (· * y) one
  simp only [mul_assoc,rd,rx,rj,rh,rt,ro]
  rw [←mul_assoc,dt,mul_assoc,dd,mul_one]

#print axioms moveAll
#print axioms transport
end EntryClock.Ascent.Start
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind EarlyWalsh EarlyWalsh.Guards Wiring.Parallel
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (h : Nat)
local notation "Q" => 2^h
local notation "C" => Wiring.codec v.forest v.U v.G

def pagesOf (z : v.Strip) (i : Nat) := (z i).1
def fieldsOf (z : v.Strip) : Private v.forest.X (Q) v.U v.G :=
  fun i => (C).get (z i).2.val

theorem stripValid (hp : 0<v.b) {page : Nat → Bool} (clean : ∀ i, (Q)≤i → page i = false)
    (y : Private v.forest.X (Q) v.U v.G) :
    valid v h (Guards.strip v h page y) := by
  apply (validIff v h hp _).2
  intro i hi
  simp only [Guards.strip,dite_eq_right (Nat.not_lt.mpr hi),clean _ hi,Fin.val_zero,and_self]

theorem splitStrip (hp : 0<v.b) (z : v.Strip) (ok : valid v h z) :
    Guards.strip v h (pagesOf v z) (fieldsOf v h z) = z := by
  funext i
  refine Prod.ext rfl (Fin.ext ?_)
  by_cases hi : i < (Q)
  · simp only [Guards.strip,dite_eq_left hi,fieldsOf,(C).right _ (z i).2.isLt]
  · simpa only [Guards.strip,dite_eq_right hi,Fin.val_zero] using
      ((validIff v h hp z).1 ok i (Nat.le_of_not_lt hi)).2.symm

theorem completeStrip (hp : 0<v.b) (z : v.Strip) (ok : valid v h z) :
    ∃ (page : Nat → Bool) (a : Other v.forest.X (Q) v.U v.G) (t : Controls (Q) v.U v.G),
      (∀ i, (Q)≤i → page i = false) ∧ z = Guards.strip v h page (merge (Q) v.U v.G a t) :=
  ⟨pagesOf v z,other _ _ _ (fieldsOf v h z),flags _ _ _ (fieldsOf v h z),
    fun i hi => ((validIff v h hp z).1 ok i hi).1,(splitStrip v h hp z ok).symm⟩

variable {g w : Nat} (hp : 0<v.b) (fit : trackBits v h ≤ g)
    (ad : Admitted g w) (num : 2*w = (2^h)*(v.U*v.G))

include hp num in
theorem allGuard (half : K) (hh : half+half=1) (back : Bool)
    (x : Sections v) (k : Nat) :
    Port.Box.Same k (2^g)
      ((box ad (guardOrder v h fit) k (factor half back (2*w))).eval half (display v h x))
      (display v h (along v (guardLayer v (List.range' 0 (Q))
        (choice half back v.forest.X)) x)) := by
  intro l d i _ hi
  let high := i / (fixedChart v h).size
  have hhg := highBound v h g hp fit hi
  obtain ⟨page,a,t,clean,hz⟩ := completeStrip v h hp _ (goodRead v h hp i)
  have slotEq : i = slot v h high page a t := by
    have e := unpad v h hp i
    rw [hz] at e
    exact e.symm
  rw [slotEq,guardEval v h k hp ad fit num half hh back (display v h x) l d high hhg]
  simp only [slot,displaySlot v h _ _ _ _ _ (stripValid v h hp clean _),along,
    logicalGuard v h page half back]

#print axioms completeStrip
#print axioms allGuard
end EntryClock.Instance.Copies.Track
end


section
namespace EntryClock.Ascent
open Lean.Grind Lean.Grind.Semiring Graph Merge Wiring.Parallel
variable {K X : Type} [CommRing K] {p : Phases K}

structure Family (I A : Type) where
  get : I → A
instance {I A : Type} [Mul A] : Mul (Family I A) := ⟨fun f g => ⟨fun i => f.get i * g.get i⟩⟩

namespace Atom
variable (a : Atom K) (U G m : Nat)
def all (q : Nat → Phases K) (hs : List Nat) :=
  wave (fun k => output (a.grid U G m (q k))) hs

theorem agentsWord {f : Site → Nat → Nat → Local K a.X}
    (hf : ∀ j x y, Good p (f j x y)) :
    a.agents U G (fun x y => word (fun j => f j x y)) =
      word (fun j => a.agents U G (f j)) := by
  let s : Site → Family (Nat × Nat) (Local K a.X) := fun j => ⟨fun z => f j z.1 z.2⟩
  let go := fun v : Family (Nat × Nat) (Local K a.X) =>
    a.agents U G (fun x y => v.get (x,y))
  exact wordMap go s (fun v => ∀ x y, Good p (v.get (x,y))) hf
    (fun h g => ⟨fun x y => (h x y).mul (g x y),a.agentsMul U G h g⟩)

theorem homesWord {f : Site → Nat → Local K X}
    (hf : ∀ j k, Good p (f j k)) {hs : List Nat} (nd : hs.Nodup) :
    wave (fun k => output (word (fun j => f j k))) hs =
      word (fun j => wave (fun k => output (f j k)) hs) := by
  let s : Site → Family Nat (Local K X) := fun j => ⟨f j⟩
  let go := fun v : Family Nat (Local K X) => wave (fun k => output (v.get k)) hs
  apply wordMap go s (fun v => ∀ k, Good p (v.get k)) hf
  intro b c hb hc
  refine ⟨fun k => (hb k).mul (hc k),?_⟩
  change wave (fun k => output (b.get k*c.get k)) hs = _
  simp only [output_mul]
  exact wave_mul (fun k => (hb k).output) (fun k => (hc k).output) nd

#print axioms agentsWord
#print axioms homesWord
end Atom

namespace Pattern
variable (z : Pattern K) (U G m : Nat)
theorem gridWord (q : Phases K) :
    z.goal.grid U G m q = word (fun j => (z.atSite j).grid U G m q) := by
  unfold Atom.grid
  simp only [phaseWord]
  exact z.goal.agentsWord U G (f:=fun j x y =>
    (z.atSite j).phase q (Wiring.ordinal m x y * 2^(8*m)))
    (fun j _ _ => (z.atSite j).phaseGood (p:=q) (fun i => ⟨i,rfl⟩) _)

theorem allWord {q : Nat → Phases K} (sub : ∀ k i, ∃ j, (q k).T i = p.T j)
    {hs : List Nat} (nd : hs.Nodup) :
    z.goal.all U G m q hs = word (fun j => (z.atSite j).all U G m q hs) := by
  unfold Atom.all
  simp only [gridWord]
  exact Atom.homesWord (K:=K) (p:=p) (X:=z.goal.Index U G) (f:=fun j k => (z.atSite j).grid U G m (q k))
    (fun j k => (z.atSite j).gridGood U G m (sub k)) nd

#print axioms gridWord
#print axioms allWord
end Pattern
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent.Atom
open Lean.Grind Graph.Signed Merge Wiring Wiring.Parallel EarlyWalsh
variable {K : Type} [CommRing K] (a : Atom K) (U G q : Nat)
    {n g w : Nat} (s : Focus a.pack n) {half : K} {back : Bool}
    {ph : Phases K} {op : Local K a.X}
local notation "V" => a.chart U G q
local notation "P" => Codec.word q
local notation "S" => a.allFocus U G q s

def width := q+(a.codec U G).bits*q
theorem sizePow : a.size U G q = 2^(a.width U G q) := by
  rw [size,Codec.word,Codec.bank_size,chartBits,width,Nat.pow_add];rfl

theorem room (fit : a.width U G q ≤ g) : (a.codec U G).bits*q ≤ g :=
  Nat.le_trans (Nat.le_add_left ..) fit

theorem highBound (fit : a.width U G q ≤ g) {k : Nat} (hk : k < 2^g) :
    k/a.size U G q < 2^(g-a.width U G q) := by
  rw [sizePow,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
    ←Nat.pow_add,Nat.sub_add_cancel fit]
  exact hk

theorem registerBound (fit : a.width U G q ≤ g)
    (page : Nat → Bool) (high : Nat) (hi : high < 2^(g-a.width U G q)) :
    high*(P).size + ((P).rank page).val < 2^(g-(V).bits) := by
  have bound := Port.below hi ((P).rank page).isLt
  have eq : 2^(g-a.width U G q)*(P).size = 2^(g-(V).bits) := by
    rw [Codec.word,Codec.bank_size,chartBits]
    change 2^(g-a.width U G q)*2^q = _
    rw [←Nat.pow_add]
    apply congrArg (fun i => (2:Nat)^i)
    unfold width at *
    omega
  rwa [eq] at bound

theorem readFocus (fit : a.width U G q ≤ g)
    (ad : Admitted g w) (num : 2*w = q*(U*(G*n))) (half : K) (hh : half+half=1)
    (back : Bool) (x : a.Sections U G) (k l d high : Nat) (hi : high < 2^(g-a.width U G q))
    (page : Nat → Bool) (clean : ∀ i, q≤i → page i=false) (t : a.Registers U G q) :
    (box ad (a.focusOrder U G q s (a.room U G q fit)) k (factor half back (2*w))).eval half
      (a.display U G q x) l d (a.slot U G q high (a.strip U G q page t)) =
    (S).hits half back (fun y => x l high (a.strip U G q page y) d) t := by
  have bound := a.registerBound U G q fit page high hi
  have fit' : (V).bits ≤ g := by rw [chartBits];exact a.room U G q fit
  have z := (S).atRank fit' ad num half hh back (a.display U G q x)
    k l d _ bound ((S).cut t).1 ((S).cut t).2
  have e (b : (S).Y) (c : (S).Z) :
      (S).rank (high*(P).size + ((P).rank page).val) b c =
      a.slot U G q high (a.strip U G q page ((S).fuse (b,c))) := by
    rw [stripSlot];rfl
  simp only [e,show (S).fuse (((S).cut t).1,((S).cut t).2) = t from (S).left t,displaySlot a U G q _ _ _ _ _ (a.stripValid U G q page clean _)] at z
  rw [Focus.hits,transform,Focus.size]
  exact z

def along (z : Local K a.X) (x : a.Sections U G) : a.Sections U G :=
  fun l i => Wiring.Parallel.read (a.action U G q z) (x l i)



theorem walsh (fit : a.width U G q ≤ g) (ad : Admitted g w)
    (num : 2*w = q*(U*(G*n))) (hh : half+half=1)
    (good : Good ph op) (h : a.pointwise s half back op)
    (x : a.Sections U G) (k : Nat) :
    Port.Box.Same k (2^g)
      ((box ad (a.focusOrder U G q s (a.room U G q fit)) k (factor half back (2*w))).eval half
        (a.display U G q x))
      (a.display U G q (a.along U G q op x)) := by
  intro l d i _ hi
  let high := i / a.size U G q
  have hhg := a.highBound U G q fit hi
  let z := a.read U G q i
  let page : Nat → Bool := fun j => (z j).1
  have ok := a.goodRead U G q i
  have clean : ∀ j, q ≤ j → page j = false := fun j hj => (ok j hj).1
  let t := a.registers U G q z
  have slotEq : i = a.slot U G q high (a.strip U G q page t) := by
    change i = a.slot U G q high (a.strip U G q (fun j => (z j).1) (a.registers U G q z))
    rw [a.stripBack U G q z ok]
    exact (a.unpad U G q i).symm
  rw [slotEq,a.readFocus U G q s fit ad num half hh back x k l d high hhg page clean,
    displaySlot a U G q _ _ _ _ _ (a.stripValid U G q page clean _)]
  exact (a.logical U G q s good h page t (x l high) d).symm

#print axioms readFocus
#print axioms walsh
end EntryClock.Ascent.Atom
end


section
namespace EntryClock.Ascent.Start
open Lean.Grind Lean.Grind.Semiring Graph Merge Wiring.Parallel
set_option synthInstance.maxSize 512
variable {K X : Type} [CommRing K]

theorem reflect {A : Type} [Ring A] (d x y : A) (sq : d*d=1) (e : d*x*d=y) :
    x=d*y*d := by
  rw [←e,←mul_assoc,←mul_assoc,sq,one_mul,mul_assoc,sq,mul_one]

variable {a : Atom K} {n : Nat} (s : Frame a n) (q : Phases K) (i : Nat)
local notation "D" => Atom.diagonal a q i
local notation "T" => sweep q i a.X n
local notation "P" => Atom.phase a q i
theorem restoreLeaf :
    twist s.j * (P) * twist s.h * (P) * twist s.g * (P) * twist s.f = (T) := by
  have sq := diagSq a q i
  have j := reflect _ _ _ sq (moveAll a q i n s.j s.width s.shiftJ)
  have h := reflect _ _ _ sq (moveAll a q i n s.h s.width s.shiftH)
  have g := reflect _ _ _ sq (moveAll a q i n s.g s.width s.shiftG)
  have f := reflect _ _ _ sq (moveStill a q i s.f s.still)
  rw [j,h,g,f]
  apply transport _ _ (Atom.plain a.op) _ _ _ _ sq (sweepSquare q i n)
    (matrixPass a q i n) (sweepPlain q i n a.cross) (sweepPlain q i n (flipCross s.j))
    (sweepPlain q i n (flipCross s.h))
  simp only [plainMul]
  exact (congrArg Atom.plain s.scalar).trans plainOne

#print axioms restoreLeaf
end EntryClock.Ascent.Start
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind EarlyWalsh Wiring.Parallel PaperCompact
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u
local notation "H" => Meter.height u (M) (B)
local notation "V" => actualInstance inv u large low
local notation "Hs" => List.range' 0 (2^(H))



theorem guardWalsh (x : Sections (V)) (b : Bool) :
    Port.Box.Same (2*(G)) (2^(G))
      ((EarlyWalsh.terminal inv u large (Guards.actualOrder inv u large) low b).eval
        (inv.inv 1) (display (V) (H) x))
      (display (V) (H) (along (V) (guardLayer (V) (Hs)
        (if b then reverseWalsh (V).half (V).forest.X else forwardWalsh K (V).forest.X)) x)) :=
  allGuard (V) (H) (dimensions u large).1 (Guards.enough inv u large low)
    (actual u large _ (Nat.le_refl (M))).1 (Guards.actualCount inv u large low)
    (inv.inv 1) (halfLaw inv) b x (2*(G))

#print axioms guardWalsh
end EntryClock.Instance.Copies.Track
end


section
namespace EntryClock.Ascent
open Lean.Grind Lean.Grind.Semiring Graph Merge EarlyWalsh Site Start Wiring.Parallel
variable {K : Type} [CommRing K] {t s n : Nat} {h : K} {z : Pattern K}

def direction (b : Bool) := if b then Site.back else front
def signPos (b : Bool) := if b then swap else ctl

structure Band (z : Pattern K) (h : K) (n : Nat) where
  focus : Focus z.pack n
  fixed : ∀ x b, z.bits (focus.fuse ((focus.cut x).1,b)) = z.bits x
  hit : ∀ b x u, (z.op (direction b)).app x u = focus.hits h b x u
  edit : Bool → Edit z.X
  signs : ∀ b, z.op (signPos b) = flipFor (edit b)
  keep : ∀ b x, z.bits (edit b x).2 = z.bits x

def baseBand (e : h+h=1) (r : Forest K t s 0) : Band (splitAt e r) h 1 where
  focus := Focus.top r.pack
  fixed _ _ := rfl
  hit b x u := by
    change (splitOp e r (direction b)).app x u = (Focus.top r.pack).hits h b x u
    obtain ⟨i,j⟩ := u
    cases b <;> cases i <;> rfl
  edit b := if b then fun x => (false,!x.1,x.2) else fun x => (x.1 && r.p x.2,x)
  signs b := by
    apply Op.point
    rintro x ⟨i,j⟩
    cases b <;> cases i <;> simp [splitAt,splitOp,signPos,Bit.control,Bit.switch,Bit.pair,
      sign,flipFor,add_zero,AddCommMonoid.zero_add]
  keep b x := by cases b <;> rfl

namespace Band
theorem append_eq {a b c d : List Bool} (h : a=b) (g : c=d) : a ++ c = b ++ d := by rw [h,g]
variable (a : Band z h n)
def twin : Band z.twin h (2*n) where
  focus := a.focus.twin
  fixed x b := append_eq (a.fixed x.1 b.1) (a.fixed x.2 b.2)
  hit b x u := by
    change (prod (z.op _) (z.op _)).app x u = a.focus.twin.hits h b x (u.1,u.2)
    simp only [prod,a.hit]
    exact (a.focus.hitsTwin h b x u.1 u.2).symm
  edit b := pairEdit (a.edit b)
  signs b := by
    change prod (z.op (signPos b)) (z.op (signPos b)) = _
    rw [a.signs];exact (pairFlip _).symm
  keep b x := append_eq (a.keep b x.1) (a.keep b x.2)

def raise : Band z.raise h n where
  focus := a.focus.skip
  fixed x b := a.fixed x.2 b
  hit b x u := by
    change (Bit.duplicate (z.op (direction b))).app x (u.1,u.2) = _
    exact (Pattern.duplicate_app _ x (u.1,u.2)).trans (a.hit b _ _)
  edit b := keepPage (a.edit b)
  signs b := by
    change Bit.duplicate (z.op (signPos b)) = _
    rw [a.signs];exact (keepFlip _).symm
  keep b x := a.keep b x.2

def extend : Band z.extend h (256*n) := by
  rw [show 256*n=2*(2*(2*(2*(2*(2*(2*(2*n))))))) by omega]
  exact a.twin.twin.twin.twin.twin.twin.twin.twin.raise
#print axioms extend
end Band
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent.Atom
open Lean.Grind Lean.Grind.Semiring Merge Wiring.Parallel
variable {K : Type} [CommRing K] (a : Atom K) (U G q : Nat)
    (f : a.X → Bool × a.X)

def signedGrid :=
  together (List.range' 0 U).reverse
    (keepPage (together (List.range' 0 G).reverse (keepPage f)))

def signedCell (i : a.Index U G) : Bool × a.Index U G :=
  let z := a.signedGrid U G f (a.decode U G i)
  (z.1,a.encode U G z.2)

def signs := together (List.range' 0 q) (keepPage (a.signedCell U G f))

theorem signedInner :
    a.interior U G (fun _ _ => twist f) = twist (a.signedGrid U G f) := by
  simp only [interior,output_twist,signedWave,signedGrid,together]

theorem signedAgent :
    a.agents U G (fun _ _ => twist f) = twist (a.signedCell U G f) := by
  rw [agents,signedInner]
  rfl

theorem signedAction :
    a.action U G q (twist f) = twist (a.signs U G q f) := by
  rw [action,signedAgent,output_twist,allSameTwist];rfl

theorem signsClosed {z : a.Strip U G} (ok : a.stripOk U G q z) :
    a.stripOk U G q (a.signs U G q f z).2 := by
  intro i hi
  have no : i ∉ List.range' 0 q := by
    intro e;have := List.mem_range'.mp e;omega
  rw [signs,together_out _ _ _ _ no]
  exact ok _ hi

theorem bound {g : Nat} (fit : a.width U G q ≤ g) {high : Nat}
    (hh : high < 2^(g-a.width U G q)) (z : a.Strip U G) :
    a.slot U G q high z < 2^g := by
  have e := a.registerBound U G q fit (fun i => (z i).1) high hh
  have b := Port.below e ((a.chart U G q).bound (a.registers U G q z))
  have le : (a.chart U G q).bits ≤ g := by rw [chartBits];exact a.room U G q fit
  rw [←Nat.pow_add,Nat.sub_add_cancel le] at b
  exact b

def pull (i : Nat) :=
  a.slot U G q (i/a.size U G q) (a.signs U G q f (a.read U G q i)).2
def coeff (i : Nat) : K :=
  if (a.signs U G q f (a.read U G q i)).1 then -1 else 1

variable {g : Nat} (fit : a.width U G q ≤ g)



def signBox (k : Nat) : Port.Box K k (2^g) g where
  rows := [⟨0,2^g,fun i => [⟨0,a.pull U G q f i,a.coeff U G q f i,0⟩],
    Nat.two_pow_pos _,Nat.one_dvd _⟩]
  good := by
    refine ⟨⟨.inl rfl,?_⟩,trivial⟩
    intro i hi e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨Nat.le_refl _,a.bound U G q fit (a.highBound U G q fit hi) _,Nat.two_pow_pos _⟩
  square := rfl

theorem signPrice (k j : Nat) (rate : Nat → Nat) :
    (a.signBox U G q f fit k).fee = 2*2^g ∧
      (a.signBox U G q f fit k).cost j rate = 0 := by
  simp only [Port.Box.fee,Port.Box.cost,signBox,Port.bill,Port.price,Port.scans,ite_true,
    Port.Row.count,List.length_cons,List.length_nil,Port.total_const,Nat.one_mul,
    Nat.zero_add,Nat.add_zero,Nat.mul_one,Nat.two_mul,and_self]

theorem signDisplay (k : Nat) (c : K) (x : a.Sections U G) :
    (a.signBox U G q f fit k).eval c (a.display U G q x) =
      a.display U G q (a.along U G q (twist f) x) := by
  funext l d i
  simp only [Port.Box.eval,signBox,List.length_cons,List.length_nil,Port.newest,
    Port.Row.eval,ite_true,Port.sumEdges,Window.arithmetic,Nat.xor_zero,add_zero,pull,
    displaySlot a U G q x _ _ _ _ (a.signsClosed U G q f (a.goodRead U G q i))]
  simp only [display,along,signedAction]
  simp only [Wiring.Parallel.read,twist,applySign,coeff]
  split <;> simp only [Ring.neg_mul,one_mul]

theorem signSame (k : Nat) (c : K) (x : a.Sections U G) :
    Port.Box.Same k (2^g)
      ((a.signBox U G q f fit k).eval c (a.display U G q x))
      (a.display U G q (a.along U G q (twist f) x)) := by
  rw [signDisplay]
  exact fun _ _ _ _ _ => rfl

#print axioms signPrice
#print axioms signDisplay
#print axioms signSame
end EntryClock.Ascent.Atom
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind PhaseClock PaperCompact Graph.Signed Wiring.Parallel
set_option synthInstance.maxSize 512
set_option maxHeartbeats 120000
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large low
local notation "Hs" => List.range' 0 (2^(H))
local notation "Cost" => Meter.cost 10000
local notation "Stage" => Sum (Port.Box K (2*(G)) (2^(G)) (G)) (Nat → Bool)
local notation "Run" => (fun y s => Serial.execute inv u large s y)

open EarlyWalsh Graph.Signed.Stationary.Grid.Wire
local notation "Cap" => enough inv u large low
local notation "Y" => upperScript inv u large low
local notation "Bank" => 2^(G)
local notation "Pay" => (fun b : Port.Box K (2*(G)) (Bank) (G) => Port.Box.cost b 1 (Cost))
local notation "R" => Instance.forest (V)
local notation "Change0" => guardChange (R) (Instance.U (V)) (Instance.G (V))
local notation "Sg" => signBox (V) (H) (G) (Pos) (Cap)
local notation "Sc" => scalarBox (V) (H) (G) (Pos) (Cap)
local notation "Call" => EarlyWalsh.terminal inv u large (Guards.actualOrder inv u large) low


local notation "OK" => models inv u large low
local notation "Ly" => guardLayer (V) (Hs)
local notation "J" => Forest.X (R)
local notation "Z" => guardProgram inv u large low

local notation "End" => (fun z => List.foldr (terminalStep (V) (Room)) z (Hs))
theorem guardDisplay : (OK) (Z) (End) :=
  guardFromLayers inv u large low
    (by
      intro x
      have a := guardWalsh inv u large low x true
      simp only [ite_true] at a
      exact a)
    (by
      intro x
      have a := guardWalsh inv u large low x false
      simp only [Bool.false_eq_true,ite_false] at a
      exact a)


theorem payHomogeneous (xs : List (Stage)) (f : Transform (V))
    (n a b : Nat) (tag : live xs = List.replicate n low)
    (bills : bill Port.Box.fee xs = a ∧ bill (Pay) xs = b) (act : (OK) xs f) :
    Serial.Implements (2*(G)) (Bank) (G) (inv.inv 1) 1 (Cost) id
      (fun src => display (V) (H) (along (V) f (extend (V) (H) src)))
      (a+n*Serial.costScan u large low) (b+n*Serial.costChild u large low) := by
  obtain ⟨p,e,s,t⟩ := Serial.buildScript inv u large xs
  refine ⟨p,?_,?_,?_⟩
  · intro src l d k hd hk
    have z := executeModel inv u large low act src l d k hd hk
    exact (e src l d k hd hk).trans z
  · unfold live at tag
    unfold bill at bills
    rw [Serial.separate,bills.1,tag,List.map_replicate,List.sum_replicate_nat] at s
    exact s
  · unfold live at tag
    unfold bill at bills
    rw [Serial.separate,bills.2,tag,List.map_replicate,List.sum_replicate_nat] at t
    exact t


theorem paidGuard :
    Serial.Implements (2*(G)) (Bank) (G) (inv.inv 1) 1 (Cost) id
      (fun src => display (V) (H) (along (V) (End) (extend (V) (H) src)))
      (114*(Bank)+27*Serial.costScan u large low)
      (2*((Bank)*Meter.cost 10000 (EarlyWalsh.width u (M)))+27*Serial.costChild u large low) :=
  payHomogeneous inv u large low (Z) (End) 27 _ _ (guardSelectors inv u large low)
    (guardPrice inv u large low) (guardDisplay inv u large low)

#print axioms guardDisplay
#print axioms paidGuard
end EntryClock.Instance.Copies.Track
end


section
namespace EntryClock.Ascent
open Lean.Grind Lean.Grind.Semiring Graph Merge EarlyWalsh Site Start Wiring.Parallel
variable {K : Type} [CommRing K] {n : Nat} {h : K} {z : Pattern K}

def only (a : Atom K) := ∀ (x y : a.X → K) (t : a.X),
  (∀ u, a.bits u = a.bits t → x u = y u) → a.op.app x t = a.op.app y t

def codeOp (q : Phases K) (offset : Nat) (bs : List Bool) : Op K Nat where
  app := q.code offset bs
  linear x y d := by simpa only [one_mul] using congrFun (q.combo offset bs x y 1) d

theorem freeze (a : Atom K) (ok : only a) (q : Phases K) (i : Nat) :
    a.phase q i = Atom.plain a.op := by
  have co : Atom.plain a.op * a.diagonal q i = a.diagonal q i * Atom.plain a.op := by
    apply Op.point
    rintro x ⟨t,d⟩
    have e := a.cross (codeOp q i (a.bits t)) (fun u j => x (u,j)) t d
    refine Eq.trans ?_ e
    apply ok _ _ t
    intro v h
    simp only [Atom.diagonal,codeOp,h]
  rw [Atom.phase,mul_assoc,co,← mul_assoc,a.diagonal_sq,one_mul]

namespace Band
variable (b : Band z h n)

def over : (r : Nat) → Band (z.lift r) h (256^r*n)
  | 0 => by rw [Nat.pow_zero,Nat.one_mul];exact b
  | r+1 => by rw [Nat.pow_succ',Nat.mul_assoc];exact (over r).extend

theorem signed (d : Bool) (q : Phases K) (i : Nat) :
    (z.atSite (signPos d)).phase q i = twist (b.edit d) := by
  have ok : only (z.atSite (signPos d)) := by
    intro x y t eq
    change (z.op _).app x t = (z.op _).app y t
    rw [b.signs]
    exact congrArg (fun m => if (b.edit d t).1 then -m else m) (eq _ (b.keep d t))
  rw [freeze _ ok]
  change Atom.plain (z.op _) = _
  rw [b.signs]
  rfl

include b in
theorem focused (d : Bool) (q : Phases K) (i : Nat) :
    (z.atSite (direction d)).phase q i = Atom.plain (z.op (direction d)) := by
  apply freeze
  intro x y t eq
  change (z.op _).app x t = (z.op _).app y t
  refine (b.hit d x t).trans (Eq.trans ?_ (b.hit d y t).symm)
  exact congrArg (fun f => transform h d b.focus.controls f (b.focus.cut t).2)
    (funext (fun v => eq _ (b.fixed t v)))

theorem pointwise (d : Bool) :
    z.goal.pointwise b.focus h d (Atom.plain (z.op (direction d))) :=
  fun x t n => b.hit d (fun j => x (j,n)) t

#print axioms signed
#print axioms focused
end Band

def parentBand (e : h+h=1) (low : Nat → Bool) (i m : Nat) :
    Band (branch e low i m) h (256^(m-(i+1))) := by
  have a := (baseBand e (eight (Forest.tree e low i))).over (m-(i+1))
  rw [Nat.mul_one] at a
  exact a

#print axioms parentBand
end EntryClock.Ascent
end


section
namespace EntryClock.Instance.Copies.Track
open Lean.Grind Wiring.Parallel Ascent EarlyWalsh
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (h : Nat)
local notation "A" => image (Instance.forest v)
local notation "U" => Instance.U v
local notation "G" => Instance.G v
local notation "Q" => 2^h

theorem atomSlot (hp : 0<v.b) (high : Nat) (z : v.Strip) (hz : valid v h z) :
    (A).slot (U) (G) (Q) high z = physicalSlot v h high z := by
  have hs := (A).stripBack (U) (G) (Q) z ((validIff v h hp z).mp hz)
  have eq := (A).stripSlot (U) (G) (Q) high (fun i => (z i).1)
    ((A).registers (U) (G) (Q) z)
  rw [hs] at eq
  refine eq.trans ?_
  exact (Guards.atSlot v h hp high (fun i => (z i).1)
    ((A).registers (U) (G) (Q) z)).symm.trans (congrArg (physicalSlot v h high) hs)

theorem atomView (hp : 0<v.b) (x : Sections v) :
    (A).display (U) (G) (Q) x = display v h x := by
  funext l d k
  let z := read v h k
  have ok : valid v h z := goodRead v h hp k
  let b := k/(fixedChart v h).size
  have e := (A).displaySlot (U) (G) (Q) x l d b z ((validIff v h hp z).mp ok)
  rw [atomSlot v h hp b z ok,show physicalSlot v h b z = k from unpad v h hp k] at e
  exact e

theorem gridIdentity (p : Phases K) :
    (A).grid (U) (G) v.m p = packedReady v.forest (U) (G) p := by
  have e (i j : Nat) :
      (A).phase p (Wiring.ordinal v.m i j * 2^(8*v.m)) =
        (1 : Local K v.forest.X) + p.onData v.forest (Wiring.ordinal v.m i j) v.forest.a := by
    rw [←p.onOne v.forest (Wiring.ordinal v.m i j),←p.onAdd]
    exact congrArg (fun n => (A).phase p (Wiring.ordinal v.m i j * 2^n))
      (show 8*v.m = 8*v.m+8-8 by omega)
  unfold Atom.grid
  have b := funext (fun i => funext (e i))
  exact congrArg ((A).agents (U) (G)) b

theorem atomBody {w g : Nat} (fit : w ≤ g) (hs : List Nat) (x : EntryClock.Data v.Strip K) :
    Wiring.Parallel.read ((A).all (U) (G) v.m (packedHomePhases v fit) hs) x =
      hs.foldr (terminalStep v fit) x := by
  unfold Atom.all
  simp only [gridIdentity]
  rw [←terminalStep_eq]
  exact read_restored (terminalHome v fit) hs x

#print axioms atomView
#print axioms gridIdentity
#print axioms atomBody
end EntryClock.Instance.Copies.Track
end


section
namespace EntryClock.Ascent.Start
open Lean.Grind Lean.Grind.Semiring Graph Wiring.Parallel
variable {K X : Type} [CommRing K] {half : K} {g : Nat}


def OnData (a : Local K X) (f : (Nat → K) → Nat → K) : Prop :=
  ∀ (x : X × Nat → K) (i : X) (d : Nat), a.app x (i,d) = f (fun j => x (i,j)) d

namespace OnData
variable {a b : Local K X} {f t : (Nat → K) → Nat → K}
theorem mul (ha : OnData a f) (hb : OnData b t) :
    OnData (a*b) (fun y => f (t y)) := by
  intro x i d
  unfold OnData at ha hb
  simp only [Op.mul_apply,ha,hb]

theorem output (h : OnData a f) : OnData (Wiring.Parallel.output a) f := by
  intro x i d
  rw [output_app,h]

theorem mount (h : OnData a f) (k : Nat) : OnData (Wiring.Parallel.mount k a) f := by
  intro x i d
  unfold OnData at h
  simp only [Wiring.Parallel.mount,h,restore]

theorem compress (r : Atom K) (U G : Nat) {z : Local K r.UP} (h : OnData z f) :
    OnData (r.compress U G z) f := by
  intro x i d
  unfold OnData at h
  simp only [Atom.compress,h,Atom.encodeDecode]

theorem commute (half : K) (g a b n m : Nat) (hn : n ≤ g) (hm : m ≤ g) (x : Nat → K) :
    Pair.part half g a n (Pair.part half g b m x) =
    Pair.part half g b m (Pair.part half g a n x) := by
  induction m generalizing b x with
  | zero => simp only [funext (Pair.unit half g b _)]
  | succ m ih =>
    have eq (y : Nat → K) := funext (fun i => Pair.factor half g b m y i hm)
    rw [eq,eq,ih _ (by omega),Pair.passStep _ _ _ _ _ _ _ hn]

theorem appendWave (z : Nat → Local K X) (xs ys : List Nat) :
    wave z (xs ++ ys) = wave z xs * wave z ys := by
  induction xs with
  | nil => rw [List.nil_append,wave,one_mul]
  | cons x xs ih => rw [List.cons_append,wave,wave,ih,mul_assoc]

theorem reverse (z : Nat → Local K X) (k w n : Nat) (len : n*w ≤ g)
    (h : ∀ i, OnData (z i) (Pair.part half g (k+i*w) w)) :
    OnData (wave z (List.range' 0 n).reverse) (Pair.part half g k (n*w)) := by
  induction n with
  | zero =>
    intro x i d
    rw [Nat.zero_mul,Pair.unit,List.range'_zero,List.reverse_nil,wave,Op.one_apply]
  | succ n ih =>
    rw [Nat.succ_mul] at len
    rw [List.range'_1_concat,List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.singleton_append,Nat.zero_add,wave,Nat.succ_mul]
    have e := ((h n).mount n).mul (ih (by omega))
    intro x i d
    rw [e,Pair.chain _ _ _ _ _ len]

theorem forward (z : Nat → Local K X) (k w n : Nat) (len : n*w ≤ g)
    (h : ∀ i, OnData (z i) (Pair.part half g (k+i*w) w)) :
    OnData (wave z (List.range' 0 n)) (Pair.part half g k (n*w)) := by
  induction n with
  | zero =>
    intro x i d
    rw [Nat.zero_mul,Pair.unit,List.range'_zero,wave,Op.one_apply]
  | succ n ih =>
    rw [Nat.succ_mul] at len
    rw [List.range'_1_concat,appendWave,Nat.zero_add,wave,wave,mul_one,Nat.succ_mul]
    have e := (ih (by omega)).mul ((h n).mount n)
    intro x i d
    rw [e,Pair.chain _ _ _ _ _ len]
    exact congrFun (commute _ _ _ _ _ _ (by omega) (by omega) _) d

#print axioms reverse
#print axioms forward
end OnData

theorem consecutive (half : K) (hh : half+half=1) (g w : Nat) (fit : w ≤ g)
    (base i n : Nat) (length : n*w ≤ g) (x : Nat → K) :
    (Phases.paired half hh g w fit (fun j => w*(base+j))).code i (List.replicate n true) x =
      Pair.part half g (w*(base+i)) (n*w) x := by
  induction n generalizing i x with
  | zero => rw [List.replicate_zero,Phases.code,Nat.zero_mul];exact (funext (Pair.unit half g _ x)).symm
  | succ n ih =>
    rw [Nat.succ_mul] at length
    have h : w+n*w≤g := by omega
    rw [List.replicate_succ,Phases.code,ite_eq_left rfl,ih _ (by omega),Nat.succ_mul,Nat.add_comm (n*w),
      Pair.chain _ _ _ _ _ h,←Nat.add_assoc,Nat.mul_add _ _ 1,Nat.mul_one]
    rfl

#print axioms consecutive
end EntryClock.Ascent.Start
end


section
namespace EntryClock.Ascent
open Lean.Grind Lean.Grind.Semiring Graph Merge EarlyWalsh Site Start Wiring.Parallel
variable {K : Type} [CommRing K] {n g w : Nat} {h : K} {z : Pattern K}
    (U G m count : Nat) (q : Nat → Phases K)
local notation "Homes" => List.range' 0 count

theorem Pattern.still (z : Pattern K) (j : Site)
    {op : Local K z.X} (eq : ∀ q i, (z.atSite j).phase q i = op) :
    (z.atSite j).all U G m q (Homes) = z.goal.action U G count op := by
  unfold Atom.all Atom.grid
  have e (k : Nat) :
      (fun i b => (z.atSite j).phase (q k) (Wiring.ordinal m i b * 2^(8*m))) =
        (fun _ _ => op) := funext fun _ => funext fun _ => eq _ _
  simp only [e]
  rfl

namespace Band
variable (b : Band z h n) (fit : z.goal.width U G count ≤ g) (ad : Admitted g w)

def signedBox (d : Bool) (k : Nat) :=
  z.goal.signBox U G count (b.edit d) fit k
def walshBox (d : Bool) (k : Nat) :=
  box ad (z.goal.focusOrder U G count b.focus (z.goal.room U G count fit)) k (factor h d (2*w))

theorem signedPrice (d : Bool) (k : Nat) (rate : Nat → Nat) :
    (b.signedBox U G count fit d k).fee = 2*2^g ∧ (b.signedBox U G count fit d k).cost 1 rate = 0 :=
  z.goal.signPrice U G count (b.edit d) fit k 1 rate

theorem walshPrice (d : Bool) (k : Nat) (rate : Nat → Nat) :
    (b.walshBox U G count fit ad d k).fee = 4*2^g ∧
    (b.walshBox U G count fit ad d k).cost 1 rate = 2^g*rate w := by
  unfold walshBox
  simpa only [Nat.one_mul] using
    charges ad (z.goal.focusOrder U G count b.focus (z.goal.room U G count fit)) k (factor h d (2*w)) 1 rate

theorem signedEval (d : Bool) (k : Nat) (x : z.goal.Sections U G) :
    Port.Box.Same k (2^g)
      ((b.signedBox U G count fit d k).eval h (z.goal.display U G count x))
      (z.goal.display U G count (fun l i =>
        Wiring.Parallel.read ((z.atSite (signPos d)).all U G m q (Homes)) (x l i))) := by
  rw [Pattern.still U G m count q z (signPos d) (b.signed d)]
  exact z.goal.signSame U G count (b.edit d) fit k h x

theorem walshEval (num : 2*w=count*(U*(G*n))) (hh : h+h=1) (d : Bool) (k : Nat)
    (x : z.goal.Sections U G) :
    Port.Box.Same k (2^g)
      ((b.walshBox U G count fit ad d k).eval h (z.goal.display U G count x))
      (z.goal.display U G count (fun l i =>
        Wiring.Parallel.read ((z.atSite (direction d)).all U G m q (Homes)) (x l i))) := by
  rw [Pattern.still U G m count q z (direction d) (b.focused d)]
  exact z.goal.walsh U G count b.focus fit ad num hh
    ((z.atSite (direction d)).plainGood (q 0)) (b.pointwise d) x k

#print axioms signedPrice
#print axioms walshPrice
#print axioms signedEval
#print axioms walshEval
end Band
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent.Start
open Lean.Grind Graph Wiring.Parallel
variable {K : Type} [CommRing K] (a : Atom K) (half : K) (hh : half+half=1)
    (g w : Nat) (fit : w ≤ g)

theorem singleSweep (base i n : Nat) (len : n*w≤g) :
    OnData (sweep (Phases.paired half hh g w fit (fun j => w*(base+j))) i a.X n)
      (Pair.part half g (w*(base+i)) (n*w)) := by
  intro x z d
  exact congrFun (consecutive half hh g w fit base i n len (fun j => x (z,j))) d

theorem agentsSweep (base U G n : Nat) (len : U*(G*(n*w)) ≤ g)
    (posU : 0<U) (posG : 0<G) :
    OnData (a.agents U G (fun i j =>
      sweep (Phases.paired half hh g w fit (fun t => w*(base+t))) ((i*G+j)*n) a.X n))
      (Pair.part half g (w*base) (U*(G*(n*w)))) := by
  have guardLen := Nat.le_trans (Nat.le_mul_of_pos_left _ posU) len
  have pieceLen := Nat.le_trans (Nat.le_mul_of_pos_left _ posG) guardLen
  apply OnData.compress
  apply OnData.reverse _ _ _ _ len
  intro i
  apply OnData.output
  apply OnData.reverse _ _ _ _ guardLen
  intro j
  apply OnData.output
  have address : w*base + i*(G*(n*w)) + j*(n*w) = w*(base+(i*G+j)*n) := by
    rw [Nat.add_mul,Nat.mul_add w base,Nat.mul_add w (i*G*n)]
    ac_rfl
  rw [address]
  exact singleSweep a half hh g w fit base _ n pieceLen

theorem completeSweep (H U G n : Nat) (len : g = H*(U*(G*n))*w)
    (posH : 0<H) (posU : 0<U) (posG : 0<G) :
    OnData (wave (fun k => output (a.agents U G (fun i j =>
      sweep (Phases.paired half hh g w fit (fun t => w*(k*(U*(G*n))+t)))
        ((i*G+j)*n) a.X n))) (List.range' 0 H))
      (Window.kernel half g) := by
  have eq : H*(U*(G*(n*w))) = g := by rw [len];ac_rfl
  have homeLen := Nat.le_trans (Nat.le_mul_of_pos_left _ posH) (Nat.le_of_eq eq)
  have e : Window.kernel half g = Pair.part half g 0 (H*(U*(G*(n*w)))) := by
    rw [eq]
    exact funext fun x => (funext (Pair.original half g x)).symm
  rw [e]
  apply OnData.forward _ _ _ _ (Nat.le_of_eq eq)
  intro k
  apply OnData.output
  rw [Nat.zero_add,show k*(U*(G*(n*w)))=w*(k*(U*(G*n))) by ac_rfl]
  exact agentsSweep a half hh g w fit _ U G n homeLen posU posG



theorem finalSweep (m b h : Nat)
    (len : g = 2^h*(2^(2*b)*(2^(56*m)*2^(8*m)))*w) :
    OnData (wave (fun k => output (a.agents (2^(2*b)) (2^(56*m)) (fun i j =>
      sweep (Phases.paired half hh g w fit (fun t => w*(k*2^(2*b+64*m)+t)))
        (Wiring.ordinal m i j * 2^(8*m)) a.X (2^(8*m))))) (List.range' 0 (2^h)))
      (Window.kernel half g) := by
  rw [show (2:Nat)^(2*b+64*m)=2^(2*b)*(2^(56*m)*2^(8*m)) by
    rw [←Nat.pow_add,←Nat.pow_add,show 2*b+(56*m+8*m)=2*b+64*m by omega]]
  exact completeSweep a half hh g w fit _ _ _ _ len
    (Nat.two_pow_pos _) (Nat.two_pow_pos _) (Nat.two_pow_pos _)

#print axioms agentsSweep
#print axioms completeSweep
#print axioms finalSweep
end EntryClock.Ascent.Start
end


section
namespace EntryClock.Ascent
open Lean.Grind Merge Instance.Copies Instance.Copies.Serial EarlyWalsh PaperCompact
variable {K : Type} [CommRing K] {h : K} (e : h+h=1) (low : Nat → Bool)

theorem markSame (i : Nat) : markAt i (low i) low = low := by
  funext j
  by_cases eq : j=i <;> simp [markAt,eq]

theorem stageBits (i m : Nat) (le : i≤m) :
    (stage e low i m).pack.bits = (image (Forest.tree e low m)).pack.bits := by
  induction d : m-i generalizing i with
  | zero => rw [show i=m by omega,finalStage]
  | succ d ih =>
    have next := selected e low i m (low (i+1))
    rw [markSame] at next
    rw [←branch_goal _ _ _ _ (by omega),←ih (i+1) (by omega) (by omega),←next]
    rfl

theorem stageWidth (i m : Nat) (le : i≤m) (U G count : Nat) :
    (stage e low i m).width U G count = (image (Forest.tree e low m)).width U G count := by
  simp only [Atom.width,Atom.codec,Pack.width,Pack.pair,stageBits e low i m le]

variable (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "H" => Meter.height u (M) (B)
local notation "V" => actualInstance inv u large low

theorem fitStage (i : Nat) (le : i≤M) :
    (stage (halfLaw inv) low i (M)).width (V).U (V).G (2^(H)) ≤ Meter.g u := by
  rw [stageWidth _ _ _ _ le]
  have t := Guards.enough inv u large low
  rw [trackBits,Nat.mul_add,Nat.mul_one,Nat.mul_comm (2^(H))] at t
  exact t

theorem fitBranch (i : Nat) (lt : i<M) :
    (branch (halfLaw inv) low i (M)).goal.width (V).U (V).G (2^(H)) ≤ Meter.g u := by
  rw [branch_goal _ _ _ _ lt]
  exact fitStage low inv u large i (Nat.le_of_lt lt)

#print axioms stageBits
#print axioms fitStage
#print axioms fitBranch
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent.Start
open Lean.Grind Graph Wiring.Parallel
variable {K : Type} [CommRing K] (a : Atom K) (half : K) (hh : half+half=1)
    (g w : Nat) (fit : w ≤ g)
    (m b h : Nat) (len : g = 2^h*(2^(2*b)*(2^(56*m)*2^(8*m)))*w)
local notation "U" => 2^(2*b)
local notation "G" => 2^(56*m)
local notation "H" => 2^h
local notation "Z" => wave (fun k => output (Atom.agents a (U) (G) (fun i j =>
      sweep (Phases.paired half hh g w fit (fun t => w*(k*2^(2*b+64*m)+t)))
        (Wiring.ordinal m i j * 2^(8*m)) (Atom.X a) (2^(8*m))))) (List.range' 0 (H))

include len in
theorem displaySweep (x : a.Sections (U) (G)) :
    a.display (U) (G) (H) (fun l j => Wiring.Parallel.read (Z) (x l j)) =
      (fun l d i => Window.kernel half g (fun r => a.display (U) (G) (H) x l r i) d) := by
  funext l d i
  exact finalSweep a half hh g w fit m b h len
    (fun z => x l (i/a.size (U) (G) (H)) z.1 z.2) (a.read (U) (G) (H) i) d

include len in
theorem bankSweep (x : Port.Bank K) :
    a.display (U) (G) (H)
      (fun l j => Wiring.Parallel.read (Z) (a.extendBank (U) (G) (H) x l j)) =
      (fun l d i => Window.kernel half g (fun r => x l r i) d) := by
  rw [displaySweep a half hh g w fit m b h len,Atom.displayExtend]

#print axioms displaySweep
#print axioms bankSweep
end EntryClock.Ascent.Start
end


section
namespace EntryClock.Ascent.Start
open Lean.Grind Lean.Grind.Semiring Graph Wiring.Parallel
variable {K : Type} [CommRing K] (a : Atom K) (U G homes : Nat)
  {p : Phases K} {n : Nat}

abbrev Field := Nat → Nat → Nat → Local K a.X
def flood (f : Field a) :=
  wave (fun k => output (a.agents U G (f k))) (List.range' 0 homes)

def validField (p : Phases K) (f : Field a) := ∀ k i j, Good p (f k i j)

theorem combine {f g : Field a} (hf : validField a p f) (hg : validField a p g) :
    validField a p (fun k i j => f k i j * g k i j) ∧
    flood a U G homes f * flood a U G homes g =
      flood a U G homes (fun k i j => f k i j * g k i j) := by
  refine ⟨fun k i j => (hf k i j).mul (hg k i j),?_⟩
  have e (k : Nat) := a.agentsMul U G (hf k) (hg k)
  simp only [flood,e,output_mul]
  exact (wave_mul (fun k => (a.agentsGood U G (hf k)).output)
    (fun k => (a.agentsGood U G (hg k)).output) (List.nodup_range' 1)).symm

variable (m : Nat) (q : Nat → Phases K)

def phaseField : Field a :=
  fun k i j => a.phase (q k) (Wiring.ordinal m i j * 2^(8*m))
def steady (f : a.X → Bool × a.X) : Field a := fun _ _ _ => twist f

def finalWave :=
  wave (fun k => output (a.agents U G (fun i j =>
    sweep (q k) (Wiring.ordinal m i j * 2^(8*m)) a.X (2^(8*m)))))
      (List.range' 0 homes)

theorem restoreAll (s : Frame a (2^(8*m))) (sub : ∀ k i, ∃ j, (q k).T i = p.T j) :
    let run := a.all U G m q (List.range' 0 homes)
    let row := fun f => a.action U G homes (twist f)
    row s.j * run * row s.h * run * row s.g * run * row s.f =
      finalWave a U G homes m q := by
  have phaseOK : validField a p (phaseField a m q) :=
    fun k _ _ => a.phaseGood (sub k) _
  have editOK (f : a.X → Bool × a.X) : validField a p (steady a f) :=
    fun _ _ _ => goodTwist p f
  have c1 := combine a U G homes (editOK s.j) phaseOK
  have c2 := combine a U G homes c1.1 (editOK s.h)
  have c3 := combine a U G homes c2.1 phaseOK
  have c4 := combine a U G homes c3.1 (editOK s.g)
  have c5 := combine a U G homes c4.1 phaseOK
  have c6 := combine a U G homes c5.1 (editOK s.f)
  let run := flood a U G homes (phaseField a m q)
  let row := fun f => flood a U G homes (steady a f)
  change row s.j * run * row s.h * run * row s.g * run * row s.f = _
  unfold row run
  rw [c1.2,c2.2,c3.2,c4.2,c5.2,c6.2]
  simp only [steady,phaseField,restoreLeaf s]
  rfl

#print axioms combine
#print axioms restoreAll
end EntryClock.Ascent.Start
end


section
namespace EntryClock.Ascent
open Lean.Grind Lean.Grind.Semiring Graph Merge EarlyWalsh Site Wiring.Parallel Instance.Copies PaperCompact
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u)
    (U G m count : Nat) (q : Nat → Phases K)
local notation "g0" => Meter.g u
abbrev Listing (K : Type) [CommRing K] (u : Nat) :=
  List (Sum (Port.Box K (2*Meter.g u) (2^Meter.g u) (Meter.g u)) (Nat → Bool))

def checks (a : Atom K) (xs : Listing K u) (f : Local K (a.Strip U G)) : Prop :=
  ∀ x, Port.Box.Same (2*(g0)) (2^(g0))
    (xs.foldl (fun y s => Serial.execute inv u large s y) (a.display U G count x))
    (a.display U G count (fun l i => Wiring.Parallel.read f (x l i)))

def performs (a : Atom K) (xs : Listing K u) : Prop :=
  checks inv u large U G count a xs (a.all U G m q (List.range' 0 count))

theorem combine (a : Atom K) {xs ys : Listing K u} {f g : Local K (a.Strip U G)}
    (s : checks inv u large U G count a xs f) (t : checks inv u large U G count a ys g) :
    checks inv u large U G count a (ys ++ xs) (f*g) := by
  intro x l d i hd hi
  rw [List.foldl_append]
  exact (Track.locality inv u large xs (t x) l d i hd hi).trans
    (s (fun l i => Wiring.Parallel.read g (x l i)) l d i hd hi)

def splice {X : Type} (v : Site → List X) :=
  v ctl ++ v Site.back ++ v swap ++ v lo ++ v swap ++ v front ++ v hi ++ v Site.back ++
    v lo ++ v front ++ v ctl

theorem modelWord (z : Pattern K) (v : Site → Listing K u) {p : Phases K}
    (sub : ∀ k i, ∃ j, (q k).T i = p.T j)
    (ok : ∀ j, performs inv u large U G m count q (z.atSite j) (v j)) :
    performs inv u large U G m count q z.goal (splice v) := by
  unfold performs
  rw [z.allWord U G m sub (List.nodup_range' 1)]
  have c (j : Site) : checks inv u large U G count z.goal (v j)
      ((z.atSite j).all U G m q (List.range' 0 count)) := ok j
  have a {xs ys f g} (s : checks inv u large U G count z.goal xs f)
      (t : checks inv u large U G count z.goal ys g) := combine inv u large U G count z.goal s t
  have s := a (a (c ctl) (c front)) (c lo)
  have t := a (a (a s (c Site.back)) (c hi)) (c front)
  have r := a (a (a t (c swap)) (c lo)) (c swap)
  have y := a (a r (c Site.back)) (c ctl)
  simp only [splice,List.append_assoc,word] at y ⊢
  exact y

#print axioms combine
#print axioms modelWord
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent.Start
open Lean.Grind Graph Wiring.Parallel
variable {K : Type} [CommRing K] (a : Atom K) (half : K) (hh : half+half=1)
    (g w : Nat) (fit : w ≤ g)
    (m b h : Nat) (len : g = 2^h*(2^(2*b)*(2^(56*m)*2^(8*m)))*w)
    (s : Frame a (2^(8*m)))
local notation "U" => 2^(2*b)
local notation "G" => 2^(56*m)
local notation "H" => 2^h
local notation "Q" => (fun k => Phases.paired half hh g w fit (fun t => w*(k*2^(2*b+64*m)+t)))
local notation "Run" => Atom.all a (U) (G) m (Q) (List.range' 0 (H))
local notation "Row" => (fun f => Atom.action a (U) (G) (H) (twist f))

def initialProduct :=
  (Row) s.j * (Run) * (Row) s.h * (Run) * (Row) s.g * (Run) * (Row) s.f

theorem initialEq :
    initialProduct a half hh g w fit m b h s = finalWave a (U) (G) (H) m (Q) :=
  restoreAll a (U) (G) (H) m (Q) s (p:=Phases.paired half hh g w fit id)
    (fun k i => ⟨w*(k*2^(2*b+64*m)+i),rfl⟩)

include len in
theorem initialKernel :
    OnData (initialProduct a half hh g w fit m b h s) (Window.kernel half g) := by
  rw [initialEq]
  exact finalSweep a half hh g w fit m b h len

include len in
theorem initialBank (x : Port.Bank K) :
    a.display (U) (G) (H) (fun l j => Wiring.Parallel.read
      ((Row) s.j * (Run) * (Row) s.h * (Run) * (Row) s.g * (Run) * (Row) s.f)
      (a.extendBank (U) (G) (H) x l j)) =
      (fun l d i => Window.kernel half g (fun r => x l r i) d) := by
  have e := initialEq a half hh g w fit m b h s
  unfold initialProduct at e
  rw [e]
  exact bankSweep a half hh g w fit m b h len x

include len in
theorem initialDisplay (x : a.Sections (U) (G)) :
    a.display (U) (G) (H) (fun l j => Wiring.Parallel.read
      ((Row) s.j * (Run) * (Row) s.h * (Run) * (Row) s.g * (Run) * (Row) s.f)
      (x l j)) =
      (fun l d i => Window.kernel half g (fun r => a.display (U) (G) (H) x l r i) d) := by
  have e := initialEq a half hh g w fit m b h s
  unfold initialProduct at e
  rw [e]
  exact displaySweep a half hh g w fit m b h len x

#print axioms initialEq
#print axioms initialKernel
#print axioms initialBank
#print axioms initialDisplay
end EntryClock.Ascent.Start
end


section
namespace EntryClock.Ascent.Band
open Lean.Grind Lean.Grind.Semiring Graph Merge EarlyWalsh Site Wiring.Parallel Instance.Copies PaperCompact
variable {K : Type} [CommRing K] {n w : Nat} {z : Pattern K}
    (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u)
    (U G m count : Nat) (q : Nat → Phases K)
    (b : Band z (inv.inv 1) n) (fit : z.goal.width U G count ≤ Meter.g u)
    (ad : Admitted (Meter.g u) w)
local notation "g0" => Meter.g u
local notation "k0" => 2*(g0)

def select (xs ys : Listing K u) : Site → Listing K u
  | ctl => [.inl (b.signedBox U G count fit false (k0))]
  | swap => [.inl (b.signedBox U G count fit true (k0))]
  | front => [.inl (b.walshBox U G count fit ad false (k0))]
  | Site.back => [.inl (b.walshBox U G count fit ad true (k0))]
  | lo => xs
  | hi => ys

def join (xs ys : Listing K u) := splice (b.select inv u U G count fit ad xs ys)

theorem joins (num : 2*w=count*(U*(G*n))) {p : Phases K}
    (sub : ∀ k i, ∃ j, (q k).T i = p.T j) {xs ys : Listing K u}
    (hx : performs inv u large U G m count q (z.atSite lo) xs)
    (hy : performs inv u large U G m count q (z.atSite hi) ys) :
    performs inv u large U G m count q z.goal (b.join inv u U G count fit ad xs ys) := by
  apply modelWord inv u large U G m count q z _ sub
  intro j
  cases j
  · exact fun x => b.signedEval U G m count q fit false (k0) x
  · exact fun x => b.walshEval U G m count q fit ad num (halfLaw inv) false (k0) x
  · exact fun x => b.walshEval U G m count q fit ad num (halfLaw inv) true (k0) x
  · exact fun x => b.signedEval U G m count q fit true (k0) x
  · exact hx
  · exact hy

#print axioms joins
end EntryClock.Ascent.Band
end


section
namespace EntryClock.Ascent
open Lean.Grind Graph Instance.Copies Instance.Copies.Track EarlyWalsh PhaseClock PaperCompact Graph.Signed Wiring.Parallel
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "Room" => And.left (Meter.homeRoom (Base) (Fit) (eq:=rfl) (Nat.le_refl (H)))
local notation "V" => actualInstance inv u large (fun _ => false)
local notation "Hs" => List.range' 0 (2^(H))
local notation "Cost" => Meter.cost 10000
local notation "Stage" => Sum (Port.Box K (2*(G)) (2^(G)) (G)) (Nat → Bool)
local notation "Run" => (fun y s => Serial.execute inv u large s y)

local notation "Q" => 2^(H)
local notation "U" => 2^(2*(B))
local notation "N" => 2^(56*(M))
local notation "W" => Meter.r (B) 10000
local notation "Bank" => 2^(G)
local notation "Box" => Port.Box K (2*(G)) (Bank) (G)
local notation "Script" => Listing K u
local notation "Pay" => (fun b : (Box) => Port.Box.cost b 1 (Meter.cost 10000))
local notation "Half" => halfLaw inv
local notation "Qp" => packedHomePhases (V) (Room)
local notation "Plays" => performs inv u large (U) (N) (M) (Q) (Qp)
local notation "Check" => checks inv u large (U) (N) (Q)
local notation "A" => Start.leaves K (M)
local notation "F" => Start.frame (K:=K) (M)
local notation "Z" => (fun _ : Nat => false)

theorem guardLeaf (low : Low) :
    (Plays) (stage (Half) low (M) (M)) (guardProgram inv u large low) := by
  rw [finalStage]
  let v := actualInstance inv u large low
  change checks inv u large v.U v.G (Q) (image v.forest) _ ((image v.forest).all v.U v.G v.m
    (packedHomePhases v (Room)) (Hs))
  intro x
  have h := guardDisplay inv u large low x
  have e := atomView v (H) (Pos)
  rw [funext e]
  have h₂ := atomBody v (Room) (Hs)
  rw [funext h₂]
  exact h

#print axioms guardLeaf
end EntryClock.Ascent
end


section
namespace EntryClock.Ascent.Band
open Lean.Grind Lean.Grind.Semiring Graph Merge EarlyWalsh Site Wiring.Parallel Instance.Copies PaperCompact
variable {K : Type} [CommRing K] {n w : Nat} {z : Pattern K}
    (inv : Division K) (u : Nat) (large : 2^80 ≤ Rate.lg u)
    (U G m count : Nat) (q : Nat → Phases K)
    (b : Band z (inv.inv 1) n) (fit : z.goal.width U G count ≤ Meter.g u)
    (ad : Admitted (Meter.g u) w)
local notation "g0" => Meter.g u
local notation "k0" => 2*(g0)

variable (xs ys : Listing K u)
local notation "S" => b.join inv u U G count fit ad xs ys
local notation "B" => 2^(g0)
local notation "P" => fun x : Port.Box K (k0) (B) (g0) => Port.Box.cost x 1 (Meter.cost 10000)

theorem joinLive : live (S) = live xs ++ live ys ++ live xs := by
  simp only [EarlyWalsh.live,join,splice,select,List.filterMap_append,List.filterMap_cons,Sum.getRight?,
    List.filterMap_nil,List.nil_append,List.append_nil,List.append_assoc]

theorem joinPaid :
    bill Port.Box.fee (S) = 24*(B) + bill Port.Box.fee xs + bill Port.Box.fee ys + bill Port.Box.fee xs ∧
    bill (P) (S) = 4*((B)*Meter.cost 10000 w) + bill (P) xs + bill (P) ys + bill (P) xs := by
  have s (d : Bool) := b.signedPrice U G count fit d (k0) (Meter.cost 10000)
  have t (d : Bool) := b.walshPrice U G count fit ad d (k0) (Meter.cost 10000)
  simp only [bill,join,splice,select,List.filterMap_append,List.filterMap_cons,Sum.getLeft?,
    List.filterMap_nil,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,
    List.sum_nil,(s _).1,(s _).2,(t _).1,(t _).2]
  omega

#print axioms joinLive
#print axioms joinPaid
end EntryClock.Ascent.Band
end
