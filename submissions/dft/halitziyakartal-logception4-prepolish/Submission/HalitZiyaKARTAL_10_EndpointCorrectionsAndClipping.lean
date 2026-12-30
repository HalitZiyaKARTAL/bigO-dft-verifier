import Submission.HalitZiyaKARTAL_09_ExternalBandBounds




section
namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private
variable {F X Y : Type} [Ring F]
theorem distributeSign (xs : List X) (ys : List Y) (f : X → F) (g : Y → F) (n : Bool)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, f x * g y = (if n then -(g y * f x) else g y * f x)) :
    Threshold.sum xs f * Threshold.sum ys g =
      (if n then -(Threshold.sum ys g * Threshold.sum xs f) else Threshold.sum ys g * Threshold.sum xs f) := by
  induction xs with
  | nil => simp only [Threshold.sum,zero_mul,mul_zero];grind
  | cons x xs ih =>
    have e : f x * Threshold.sum ys g =
        (if n then -(Threshold.sum ys g * f x) else Threshold.sum ys g * f x) := by
      have r := h x (List.mem_cons_self ..)
      clear ih h
      induction ys with
      | nil => simp only [Threshold.sum,zero_mul,mul_zero];grind
      | cons y ys step =>
        have c := r y (List.mem_cons_self ..)
        have u := step (fun z hz => r _ (List.mem_cons_of_mem _ hz))
        rw [Threshold.sum,left_distrib,right_distrib,c,u]
        split <;> grind
    have z := ih (fun y hy => h _ (List.mem_cons_of_mem _ hy))
    rw [Threshold.sum,right_distrib,left_distrib,e,z]
    split <;> grind

theorem diagonal (xs : List Nat) (f g : Nat → F) (once : xs.Nodup)
    (rule : ∀ i j, f i * g j = if i=j then -(g j*f i) else g j*f i) :
    Graph.ad (Threshold.sum xs f) (Threshold.sum xs g) =
      Threshold.sum xs (fun i => f i*g i) + Threshold.sum xs (fun i => f i*g i) := by
  induction xs with
  | nil => simp only [Graph.ad,Threshold.sum];grind
  | cons x xs ih =>
    obtain ⟨no,nod⟩ := List.nodup_cons.mp once
    have c := rule x x
    rw [ite_eq_left rfl] at c
    have e := distributeSign [x] xs f g false (by
      intro i hi j hj
      obtain rfl := List.mem_singleton.mp hi
      exact (rule i j).trans (ite_eq_right (by grind)))
    have r := distributeSign xs [x] f g false (by
      intro i hi j hj
      obtain rfl := List.mem_singleton.mp hj
      exact (rule i j).trans (ite_eq_right (by grind)))
    simp only [Threshold.single,Bool.false_eq_true,↓reduceIte] at e r
    have n := ih nod
    simp only [Graph.ad,Threshold.sum] at n ⊢
    simp only [left_distrib,right_distrib,e,r,c]
    grind

variable {K : Type} [CommRing K] (q : PhaseClock.Plan) (j : Fin q.B) {w : Nat}
   (d : Capped q.D (4*q.b+1)) (back : Bool) (h : Fin (q.B+1)) (u : Fin (C q))
local notation "OP" => raw (K:=K) (w:=w) q j
local notation "work" => fun i => duo q j d i back h u
local notation "V0" => value (K:=K) (w:=w) q j
def hiSum (i : Nat) := Threshold.sum (duo q j d i back h u).1 (OP)
def loSum (i : Nat) := Threshold.sum (duo q j d i back h u).2 (OP)
local notation "H" => hiSum (K:=K) (w:=w) q j d back h u
local notation "L" => loSum (K:=K) (w:=w) q j d back h u

theorem crossRule (i k : Nat) :
    (H) i * (L) k = if i=k then -((L) k*(H) i) else (L) k*(H) i := by
  unfold hiSum loSum
  refine Eq.trans (distributeSign _ _ _ _ (decide (i=k)) ?_) ?_
  case refine_2 => simp only [decide_eq_true_eq]
  intro x hx y hy
  obtain ⟨a,ha⟩ := Shared.every _ _ hx
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨b,hb⟩ := Shared.every _ _ hy
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hb
  simp only [raw,decide_eq_true_eq]
  rw [mul_assoc,Contact.commutes,←mul_assoc,←mul_assoc]
  by_cases same : i=k
  · rw [ite_eq_left same,Graph.Signed.alt _ _ same, Ring.neg_mul]
    intro e
    have p := congrArg (depth q) e
    rw [depth_eq d _ (patch q j).isLt,depth_eq d _ (Nat.le_of_lt (patch q j).isLt)] at p
    omega
  · rw [ite_eq_right same,Graph.Signed.apart _ _ same]

theorem release (hs : List Nat) (once : hs.Nodup) :
    Graph.ad (Threshold.sum hs (H)) (Threshold.sum hs (L)) =
      Threshold.sum hs (fun i => (V0) ((work) i)) + Threshold.sum hs (fun i => (V0) ((work) i)) :=
  diagonal hs (H) (L) once (crossRule q j d back h u)
#print axioms release
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private
variable {F X Y : Type} [Ring F]

theorem columns (xs : List X) (ys : List Y) (f : X → Y → F) :
    Threshold.sum xs (fun x => Threshold.sum ys (f x)) =
    Threshold.sum ys (fun y => Threshold.sum xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (Threshold.zeroes ys).symm
  | cons x xs ih => rw [Threshold.sum,ih,Threshold.add];rfl

variable {K : Type} [CommRing K] (q : PhaseClock.Plan) (j : Fin q.B) {w : Nat}
   (d : Capped q.D (4*q.b+1)) (back : Bool) (hs : List Nat) (half : K)
local notation "V0" => value (K:=K) (w:=w) q j
abbrev SliceId (q : PhaseClock.Plan) := Fin (q.B+1) × Fin (C q)
def slices := Shared.spread (q.B+1) (fun h => (cursors q back).map (Prod.mk h))
def factor (high : Bool) (p : SliceId q) : Graph.Signed.A K (Bank q w) :=
  if high then Threshold.sum hs (hiSum q j d back p.1 p.2)
  else Threshold.sum hs (loSum q j d back p.1 p.2)

local notation "G" => factor (K:=K) (w:=w) q j d back hs
def signedSlice (p : SliceId q) : Graph.Signed.A K (Bank q w) :=
  Op.scalar half * Graph.ad ((G) true p) ((G) false p)

theorem shared (once : hs.Nodup) (ok : half+half = 1) :
    Threshold.sum (slices q back) (signedSlice (w:=w) q j d back hs half) =
    Threshold.sum (jobs q j d back hs) (V0) := by
  have e (p : SliceId q) :
      signedSlice (w:=w) q j d back hs half p =
      Threshold.sum hs (fun i => (V0) (duo q j d i back p.1 p.2)) := by
    simp only [signedSlice,factor,Bool.false_eq_true,ite_false,ite_true]
    rw [release q j d back p.1 p.2 hs once,left_distrib,←right_distrib,Op.half ok,one_mul]
  rw [funext e,columns]
  simp only [slices,jobs,atHome,Shared.spread,Threshold.bind_sum,Threshold.mapped]
theorem sliceCount :
    (slices q back).length = (q.B+1)*(if back then 1 else C q) := by
  apply spreadLen;intro l;rw [List.length_map,cursors];split <;>simp
#print axioms shared
#print axioms sliceCount
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program
open Shared Private OccupiedCube OccupiedCube.Substitute OccupiedCube.Price
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] {H m W k : Nat} (U : Route.Set)
local notation "AL" => Codec.all H m H W
variable (nz : 0 < Route.size (Codec.all H m H W) U) (neutral : Sheet.neutral U)
   (hm : 2≤m) (hs : List Nat) (once : hs.Nodup) (bound : ∀ i ∈ hs, i<H)
   (p : Fin m)
local notation "A" => retain (AL) U nz

def addr (i : Nat) := if h : i<hs.length then hs[i] else 0
def pinAt (i : Nat) : Wire m :=
  ⟨(addr hs i,p),.start .decoder,by simp,fun _ => 0⟩
local notation "Z" => pinAt hs p
theorem pinMove (i : Nat) (x : Control) :
    ((Z) i).move x = (mark (addr hs i,p) x.1,x.2) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext j;simp [Wire.move,Wire.page,Wire.localPage,pinAt]
  · funext j;simp [Wire.move,Wire.shift,pinAt]
include bound in
theorem addrLt (i : Nat) (h : i<hs.length) : addr hs i < H := by
  rw [addr,dite_eq_left h];exact bound _ (List.getElem_mem h)
include once in
theorem addrInj (i j : Nat) (hi : i<hs.length) (hj : j<hs.length) (ne : i≠j) :
    addr hs i ≠ addr hs j := by
  rw [addr,addr,dite_eq_left hi,dite_eq_left hj]
  have s := List.pairwise_iff_getElem.mp once
  by_cases a : i<j
  · exact s i j hi hj a
  exact Ne.symm (s j i hj hi (by omega))

include nz neutral once hm bound in
theorem gammaRoom : Wire.Room (A) hs.length (Z) := by
  refine ⟨hm,fun i hi j hj ne => addrInj hs once i j hi hj ne,?_,?_⟩
  · intro i hi x hx
    rw [pinMove]
    exact ⟨⟨Codec.mark_ok (addr hs i,p) (addrLt hs bound i hi) hx.1.1,hx.1.2⟩,(neutral (Graph.Signed.mark (addr hs i,p) x.1,x.2) x rfl).trans hx.2⟩
  · intro i hi x hx
    exact ⟨((Z) i).legalSwap hm (addrLt hs bound i hi) hx.1,(neutral (((Z) i).swap hm x) x rfl).trans hx.2⟩
#print axioms gammaRoom
def lines (i : Nat) : Line K := Graph.Signed.G (addr hs i,p)
def gammaBlock (k : Nat) (cap : hs.length ≤ H) : Phase.Block K k H (AL) U where
  n := hs.length
  fits := cap
  lines := lines hs p
  pos := nz
  column := by
    let room := gammaRoom U nz neutral hm hs once bound p
    refine Pivot.build room.main room.spare (fun _ _ => 0) (fun _ _ _ _ => Nat.two_pow_pos _)
      (fun _ _ _ _ _ _ => rfl) ?_
    intro i hi x _;constructor
    · intro j hj ne
      change _ = (lines (K:=K) hs p j).c (((Z) i).move x)
      rw [pinMove]
      simp only [lines,Graph.Signed.G,Graph.Signed.mark,addrInj hs once j i hj hi ne,ite_false]
    · intro _
      exact ⟨pinMove hs p i x,rfl⟩
#print axioms gammaBlock
#check gammaBlock
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program
open Shared Private OccupiedCube OccupiedCube.Substitute OccupiedCube.Price
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] {H m W k : Nat} (U : Route.Set)
local notation "AL" => Codec.all H m H W
variable (nz : 0 < Route.size (Codec.all H m H W) U) (neutral : Sheet.neutral U)
   (hm : 2≤m) (hs : List Nat) (once : hs.Nodup) (bound : ∀ i ∈ hs, i<H)
   (p : Fin m)
local notation "A" => retain (AL) U nz
variable (cap : hs.length ≤ H) (s : Scalars K)
local notation "Q" => gammaBlock (K:=K) U nz neutral hm hs once bound p k cap
local notation "packet" => Phase.bake s (Q)
local notation "col" => Graph.Signed.Stationary.Packet.emit [packet]

theorem lineTable : (packet).raw = hs.map (fun i => (Graph.Signed.G (K:=K) (i,p))) := by
  change (List.range hs.length).map (lines hs p) = _
  apply List.ext_getElem (by simp)
  intro i a b
  have u : i<hs.length := by simpa using b
  rw [List.getElem_map,List.getElem_map,List.getElem_range,lines,addr,dite_eq_left u]

def light (k g0 : Nat) := (Graph.Signed.Stationary.Packet.emit
  [Phase.bake s (gammaBlock U nz neutral hm hs once bound p k cap)]).liftTo g0
local notation "Body" => light U nz neutral hm hs once bound p cap s k
theorem lightPrice (g0 J : Nat) (rate : Nat → Nat) :
    ((Body) g0).fee ≤ (4*(constant 22875 * vol H+1)+1)*Route.size (AL) U ∧
    ((Body) g0).cost J rate = 0 := by
  refine ⟨?_,Port.Box.free (col) J rate⟩
  have e := Graph.Signed.Stationary.Packet.cap [packet] (constant 22875 * vol H) 1 (Nat.le_refl _) (by
    intro u h
    obtain rfl := List.mem_singleton.mp h
    exact (Phase.baking s (Q)).2.2)
  rw [Nat.one_mul] at e
  exact e

theorem lineSum :
    Graph.Signed.run (hs.map (fun i => (Graph.Signed.G (K:=K) (i,p)))) =
      Threshold.sum hs (fun i => (g (i,p) : Graph.Signed.A K Graph.Signed.Data)) := by
  induction hs with
  | nil => rfl
  | cons i hs ih => rw [List.map_cons,Graph.Signed.cons,G_eq,ih,Threshold.sum]

theorem lightRun (g0 : Nat) (src : Port.Bank K) (f : Vec K)
    (r : Holds (AL) k U src f) : Holds (AL) k U (((Body) g0).eval s.c src)
        (fun l => (Threshold.sum hs (fun i => (g (i,p) : Graph.Signed.A K Graph.Signed.Data))).app (f l)) := by
  have e := Graph.Signed.Stationary.Packet.reads (AL) U [packet] s.c (by
    intro u h
    obtain rfl := List.mem_singleton.mp h
    have b := Phase.baking s (Q)
    exact ⟨b.1,b.2.1⟩) r
  have eq : Graph.Signed.run ([packet].flatMap Graph.Signed.Stationary.Packet.raw) =
      Threshold.sum hs (fun i => (g (i,p) : Graph.Signed.A K Graph.Signed.Data)) := by
    rw [List.flatMap_cons,List.flatMap_nil,List.append_nil,lineTable]
    exact lineSum hs p
  rw [eq] at e
  exact e
#print axioms lightRun
#print axioms lightPrice
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute OccupiedCube.Price
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w g0 : Nat}
   (bH stage : Nat) (low : Nat → Bool) (rad : Nat)
   (live : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH stage rad))
   (hm : 2 ≤ pool q) (hs : List Nat) (once : hs.Nodup) (bound : ∀ i ∈ hs, i<2^bH)
   (cap : hs.length ≤ 2^bH) (s : Scalars K) (p : Fin (pool q))
   (src : Port.Bank K)
   (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "CU" => v.retained low bH stage rad
local notation "A" => retain (AL) (CU) live
local notation "N" => Route.size (AL) (CU)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Grid" => Codec.pair (rankChart q) (Codec.pair (All) (A))
local notation "Whole" => Codec.size (rankChart q) * (Codec.size (All)*(N))
local notation "X" => Ranks q × AllKeys w × Control
local notation "Aop" => Graph.Signed.A K (Bank q w)
local notation "FL" => lift (w:=w) v q
local notation "LH" => light (CU) live (v.stillRetained bH stage low rad) hm hs once bound p cap s (2*g0) g0
local notation "S" => Threshold.sum hs (fun i => (g (i,p) : Aop))
def lanes : Port.Box K (2*g0) (Whole) g0 :=
  (((LH).across (All).pos).across (rankChart q).pos)
local notation "LB" => lanes (w:=w) (g0:=g0) v q bH stage low rad live hm hs once bound cap s p
theorem lanesRun (r0 : v.ranked q bH stage f src low rad (2*g0)) :
    v.ranked q bH stage (fun l => ((FL) (S)).app (f l)) ((LB).eval s.c src) low rad (2*g0) := by
  refine v.rankedCopies q bH stage s f src low rad ((LH).across (All).pos) _ r0 ?_
  intro r y hy b hb x ok hx l n hn
  let z : Port.Bank K := fun l n i => y l n (((All).rank b).val*(N)+i)
  have e := lightRun (k:=2*g0) (CU) live (v.stillRetained bH stage low rad) hm hs once bound p cap s g0
    z (fun l => v.unfoldView q (f l) r b) (hy b hb)
  refine (((LH).acrossEval (All).pos s.c z y _ ((All).rank b).isLt
      (fun _ _ _ _ => rfl) l n _ (Route.below _ ok hx)).trans (e x ok hx l n hn)).trans ?_
  simp only [lift,Private.pull,Private.sumApp]
  rfl

def colRate (H : Nat) := 4*(constant 22875 * vol H+1)+1
theorem lanesPrice (J : Nat) (rate : Nat → Nat) :
    (LB).fee ≤ colRate (2^bH)*(Whole) ∧ (LB).cost J rate = 0 := by
  have u := lightPrice (k:=2*g0) (CU) live (v.stillRetained bH stage low rad) hm hs once bound p cap s g0 J rate
  have x := (LH).acrossFee (All).pos J rate
  have y := ((LH).across (All).pos).acrossFee (rankChart q).pos J rate
  rw [lanes,y.1,y.2,x.1,x.2,u.2,Nat.mul_zero,Nat.mul_zero]
  refine ⟨?_,rfl⟩
  rw [Nat.mul_left_comm (colRate _),Nat.mul_left_comm (colRate _)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ u.1)
#print axioms lanesRun
#print axioms lanesPrice
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute OccupiedCube.Price
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w g0 : Nat}
   (bH stage : Nat) (low : Nat → Bool) (rad : Nat)
   (live : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH stage rad))
   (hm : 2 ≤ pool q) (hs : List Nat) (once : hs.Nodup) (bound : ∀ i ∈ hs, i<2^bH)
   (cap : hs.length ≤ 2^bH) (s : Scalars K) (p : Fin (pool q))
   (src : Port.Bank K)
   (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "CU" => v.retained low bH stage rad
local notation "A" => retain (AL) (CU) live
local notation "N" => Route.size (AL) (CU)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Grid" => Codec.pair (rankChart q) (Codec.pair (All) (A))
local notation "Whole" => Codec.size (rankChart q) * (Codec.size (All)*(N))
local notation "X" => Ranks q × AllKeys w × Control
local notation "Aop" => Graph.Signed.A K (Bank q w)
local notation "FL" => lift (w:=w) v q
local notation "LH" => light (CU) live (v.stillRetained bH stage low rad) hm hs once bound p cap s (2*g0) g0
local notation "S" => Threshold.sum hs (fun i => (g (i,p) : Aop))
local notation "LB" => lanes (w:=w) (g0:=g0) v q bH stage low rad live hm hs once bound cap s p
abbrev Digits (q : PhaseClock.Plan) := Option (Fin (R q) × Fin (R q))
variable (j : Fin q.B) (r : Digits q)
local notation "H0" => matchesAt v q bH (CU) (rankChart q) live
local notation "I" => (2*g0)
local notation "o" => raw (K:=K) (w:=w) q j
def atDigit (x : X) : X :=
  (match r with | none => x.1 | some b => Shared.update x.1 j b.1,x.2)
def onDigit (x : X) (K : Type) [CommRing K] : K :=
  match r with | none => 1 | some b => if x.1 j=b.2 then 1 else 0

def digitFeed : Port.Box.Feed K (Grid).size where
  weight i := onDigit q j r ((Grid).read i) K
  rank i := ((Grid).rank (atDigit q j r ((Grid).read i))).val
  safe _ _ := ((Grid).rank _).isLt
local notation "DF" => digitFeed (K:=K) (w:=w) v q bH stage low rad live j r
local notation "OP" => fun i => (o) (Letter.mk (i,p) r)

theorem joinEval (x : X) (l n : Nat) :
    onDigit q j r x K * ((FL) (S)).app (f l) (point q v (atDigit q j r x) n) =
      ((FL) (Threshold.sum hs (OP))).app (f l) (point q v x n) := by
  simp only [lift,Private.pull,Private.sumApp,←Threshold.left]
  apply Ghost.sameSum
  intro i _
  cases r with
  | none => exact one_mul _
  | some r =>
    simp only [raw,onDigit,atDigit,point,Op.mul_apply,g,Contact.spectator,Shared.unit,LocalStep.cell]
    split
    · exact one_mul _
    · rw [zero_mul];simp only [twist];split <;>grind

theorem joinRead (x : X) (hx : (Grid).ok x) (l n : Nat)
    (hn : n<2^(I)) (r0 : (H0) src f (I)) :
    (DF).weight ((Grid).rank x).val *
      (LB).eval s.c src l n ((DF).rank ((Grid).rank x).val) =
      ((FL) (Threshold.sum hs (OP))).app (f l) (point q v x n) := by
  have start := (bridge v q bH src f stage low rad live).mp r0
  have e := lanesRun v q bH stage low rad live hm hs once bound cap s p src f start
  have z := (bridge v q bH _ _ stage low rad live).mpr e
  simp only [digitFeed,(Grid).read_rank x hx]
  rw [z (atDigit q j r x) ⟨rankReady q _,hx.2⟩ l n hn]
  exact joinEval v q hs p f j r x l n
#print axioms joinRead
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Port.Box
variable {K X : Type} {m g k : Nat}
variable (xs : List X) (F : X → Port.Box.Term K k m g)

theorem maxFee (hm : 0<m) (J : Nat) (rate : Nat → Nat) (u : Nat)
    (ok : ∀ x ∈ xs, (F x).2.fee ≤ u*m ∧ (F x).2.cost J rate=0) :
    (mix (xs.map F)).fee ≤ (1+xs.length*(1+u))*m ∧ (mix (xs.map F)).cost J rate=0 := by
  have e : expense (xs.map F)≤xs.length*(u*m) ∧
      ((xs.map F).map (fun x => x.2.cost J rate)).sum=0 := by
    induction xs with
    | nil => simp [expense]
    | cons x xs ih =>
      have hy := ok x (by simp)
      have it := ih (fun y h => ok y (List.mem_cons_of_mem _ h))
      rw [List.map_cons,expense,List.map_cons,List.sum_cons,hy.2,it.2,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact ⟨Nat.add_le_add it.1 hy.1,rfl⟩
  rw [mix_fee _ hm,mix_cost _ _ _ hm,e.2,List.length_map]
  refine ⟨Nat.le_trans (Nat.add_le_add_right e.1 _) (Nat.le_of_eq ?_),rfl⟩
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one]
  ac_rfl
#print axioms maxFee
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute OccupiedCube.Price
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w g0 : Nat}
   (bH stage : Nat) (low : Nat → Bool) (rad : Nat)
   (live : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH stage rad))
   (hm : 2 ≤ pool q) (hs : List Nat) (once : hs.Nodup) (bound : ∀ i ∈ hs, i<2^bH)
   (cap : hs.length ≤ 2^bH) (s : Scalars K) (p : Fin (pool q))
   (src : Port.Bank K)
   (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "CU" => v.retained low bH stage rad
local notation "A" => retain (AL) (CU) live
local notation "N" => Route.size (AL) (CU)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Grid" => Codec.pair (rankChart q) (Codec.pair (All) (A))
local notation "Whole" => Codec.size (rankChart q) * (Codec.size (All)*(N))
local notation "X" => Ranks q × AllKeys w × Control
local notation "Aop" => Graph.Signed.A K (Bank q w)
local notation "FL" => lift (w:=w) v q
local notation "LH" => light (CU) live (v.stillRetained bH stage low rad) hm hs once bound p cap s (2*g0) g0
local notation "S" => Threshold.sum hs (fun i => (g (i,p) : Aop))
local notation "LB" => lanes (w:=w) (g0:=g0) v q bH stage low rad live hm hs once bound cap s p
variable (j : Fin q.B) (r : Digits q)
local notation "H0" => matchesAt v q bH (CU) (rankChart q) live
local notation "I" => (2*g0)
local notation "o" => raw (K:=K) (w:=w) q j
variable (d : Capped q.D (4*q.b+1)) (back high : Bool) (a : SliceId q)
abbrev Pixel (q : PhaseClock.Plan) := Fin (Y q) × Fin (R q)

def pixels := Shared.spread (Y q) fun y => (List.finRange (R q)).map (Prod.mk y)
def pin (x : Pixel q) : Fin (pool q) :=
  if high then Shared.index q d ((patch q j).val+1) (a.2,newTail (a.1,x.1,x.2) x.1 x.2)
  else Shared.index q d (patch q j) (a.2,a.1,x.1,x.2)
def units (x : Pixel q) : Digits q :=
  if high then some (if back then (x.2,embedRank q x.1) else (embedRank q x.1,x.2)) else none
local notation "Name" => pin q j d high a
local notation "Unit" => units q back high
local notation "F" => factor (K:=K) (w:=w) q j d back hs high a
local notation "letterAt" => fun x i => (o) (Letter.mk (i,(Name) x) ((Unit) x))

theorem pixelCount : (pixels q).length = Y q*R q := by
  apply spreadLen;intro l;rw [List.length_map,List.length_finRange]
theorem eachFactor :
    (F) = Threshold.sum (pixels q) (fun x => Threshold.sum hs ((letterAt) x)) := by
  rw [columns (pixels q) hs]
  cases high <;> simp only [factor,Bool.false_eq_true,ite_false,ite_true] <;> apply Ghost.sameSum <;> intro i _ <;> simp only [hiSum,loSum,duo,pin,units,assemble,Bool.false_eq_true,ite_true,ite_false,
    Shared.spread,pixels,Threshold.bind_sum,Threshold.mapped]

def tint (x : Pixel q) : Port.Box.Term K (I) (Whole) g0 :=
  (digitFeed (w:=w) v q bH stage low rad live j ((Unit) x),
   lanes (w:=w) v q bH stage low rad live hm hs once bound cap s ((Name) x))
local notation "Emit" => tint (g0:=g0) (w:=w) v q bH stage low rad live hm hs once bound cap s j d back high a

def paint : Port.Box K (I) (Whole) g0 := Port.Box.mix ((pixels q).map (Emit))
local notation "Paint" => paint (g0:=g0) (w:=w) v q bH stage low rad live hm hs once bound cap s j d back high a

theorem paintRead (r0 : (H0) src f (I)) :
    (H0) ((Paint).eval s.c src) (fun l => ((FL) (F)).app (f l)) (I) := by
  intro y hy l n hn
  rw [eachFactor]
  simp only [lift,Private.pull]
  rw [Private.sumApp]
  exact sumAction (pixels q) (Emit) s.c src l n _ ((Grid).rank y).isLt _
    (fun x _ => joinRead v q bH stage low rad live hm hs once bound cap s ((Name) x) src f j
      ((Unit) x) y hy l n hn r0)

def shadeCost (H : Nat) := 1+(Y q*R q)*(1+colRate H)
theorem paintPrice (J : Nat) (rate : Nat → Nat) :
    (Paint).fee ≤ shadeCost q (2^bH)*(Whole) ∧ (Paint).cost J rate = 0 := by
  rw [shadeCost,←pixelCount]
  exact maxFee (pixels q) (Emit) (Grid).pos J rate (colRate (2^bH))
    (fun x _ => lanesPrice (g0:=g0) (w:=w) v q bH stage low rad live hm hs once bound cap s ((Name) x) J rate)

#print axioms paintRead
#print axioms paintPrice
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute OccupiedCube.Price
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w g0 : Nat}
   (bH stage : Nat) (low : Nat → Bool) (rad : Nat)
   (live : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH stage rad))
   (hm : 2 ≤ pool q) (hs : List Nat) (once : hs.Nodup) (bound : ∀ i ∈ hs, i<2^bH)
   (cap : hs.length ≤ 2^bH) (s : Scalars K) (p : Fin (pool q))
   (src : Port.Bank K)
   (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "CU" => v.retained low bH stage rad
local notation "A" => retain (AL) (CU) live
local notation "N" => Route.size (AL) (CU)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Grid" => Codec.pair (rankChart q) (Codec.pair (All) (A))
local notation "Whole" => Codec.size (rankChart q) * (Codec.size (All)*(N))
local notation "X" => Ranks q × AllKeys w × Control
local notation "Aop" => Graph.Signed.A K (Bank q w)
local notation "FL" => lift (w:=w) v q
local notation "LH" => light (CU) live (v.stillRetained bH stage low rad) hm hs once bound p cap s (2*g0) g0
local notation "S" => Threshold.sum hs (fun i => (g (i,p) : Aop))
local notation "LB" => lanes (w:=w) (g0:=g0) v q bH stage low rad live hm hs once bound cap s p
variable (j : Fin q.B) (r : Digits q)
local notation "H0" => matchesAt v q bH (CU) (rankChart q) live
local notation "I" => (2*g0)
local notation "o" => raw (K:=K) (w:=w) q j
variable (d : Capped q.D (4*q.b+1)) (back high : Bool) (a : SliceId q)
local notation "BR" => paint (g0:=g0) (w:=w) v q bH stage low rad live hm hs once bound cap s j d back
local notation "G" => factor (K:=K) (w:=w) q j d back hs
local notation "rateH" => shadeCost q (2^bH)
local notation "R" => (H0) src f (I)
def orderPair : Port.Box K (I) (Whole) g0 :=
  ((BR) (!high) a).serial ((BR) high a)
local notation "order" => orderPair (g0:=g0) (w:=w) v q bH stage low rad live hm hs once bound cap s j d back
def pairOp := (G) high a * (G) (!high) a
theorem orderEval (r0 : R) :
    (H0) (((order) high a).eval s.c src)
      (fun l => ((FL) (pairOp q hs j d back high a)).app (f l)) (I) := by
  intro y hy l n hn
  refine Eq.trans (Port.Box.serial_eval ((BR) (!high) a) ((BR) high a) s.c src l n _ ((Grid).rank y).isLt) ?_
  exact paintRead v q bH stage low rad live hm hs once bound cap s _ _ j d back high a
    (paintRead v q bH stage low rad live hm hs once bound cap s src f j d back (!high) a r0) y hy l n hn
theorem orderPrice (J : Nat) (rate : Nat → Nat) :
    ((order) high a).fee ≤ ((rateH)+(rateH))*(Whole) ∧ ((order) high a).cost J rate = 0 := by
  have u (h : Bool) := paintPrice (w:=w) (g0:=g0) v q bH stage low rad live hm hs once bound cap s j d back h a J rate
  rw [orderPair,Port.Box.serial_fee,Port.Box.serial_cost,(u _).2,(u high).2,Nat.add_mul]
  exact ⟨Nat.add_le_add (u _).1 (u high).1,rfl⟩
#print axioms orderEval
#print axioms orderPrice
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute OccupiedCube.Price
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w g0 : Nat}
   (bH stage : Nat) (low : Nat → Bool) (rad : Nat)
   (live : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH stage rad))
   (hm : 2 ≤ pool q) (hs : List Nat) (once : hs.Nodup) (bound : ∀ i ∈ hs, i<2^bH)
   (cap : hs.length ≤ 2^bH) (s : Scalars K) (p : Fin (pool q))
   (src : Port.Bank K)
   (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "CU" => v.retained low bH stage rad
local notation "A" => retain (AL) (CU) live
local notation "N" => Route.size (AL) (CU)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Grid" => Codec.pair (rankChart q) (Codec.pair (All) (A))
local notation "Whole" => Codec.size (rankChart q) * (Codec.size (All)*(N))
local notation "X" => Ranks q × AllKeys w × Control
local notation "Aop" => Graph.Signed.A K (Bank q w)
local notation "FL" => lift (w:=w) v q
local notation "LH" => light (CU) live (v.stillRetained bH stage low rad) hm hs once bound p cap s (2*g0) g0
local notation "S" => Threshold.sum hs (fun i => (g (i,p) : Aop))
local notation "LB" => lanes (w:=w) (g0:=g0) v q bH stage low rad live hm hs once bound cap s p
variable (j : Fin q.B) (r : Digits q)
local notation "H0" => matchesAt v q bH (CU) (rankChart q) live
local notation "I" => (2*g0)
local notation "o" => raw (K:=K) (w:=w) q j
variable (d : Capped q.D (4*q.b+1)) (back high : Bool) (a : SliceId q)
local notation "BR" => paint (g0:=g0) (w:=w) v q bH stage low rad live hm hs once bound cap s j d back
local notation "G" => factor (K:=K) (w:=w) q j d back hs
local notation "rateH" => shadeCost q (2^bH)
local notation "R" => (H0) src f (I)
local notation "order" => orderPair (g0:=g0) (w:=w) v q bH stage low rad live hm hs once bound cap s j d back
local notation "P0" => pairOp (K:=K) (w:=w) q hs j d back
abbrev BranchId (q : PhaseClock.Plan) := Bool × SliceId q
def pairIndex := (slices q back).flatMap (fun a => [(true,a),(false,a)])
def sign (c : K) (b : Bool) := if b then c else -c
def twoWays (c : K) (b : BranchId q) := Op.scalar (sign c b.1) * ((P0) b.1 b.2)
local notation "Way" => twoWays (w:=w) q hs j d back

theorem halves (c : K) (hc : c+c=1) (once : hs.Nodup) :
    Threshold.sum (pairIndex q back) ((Way) c) =
      Threshold.sum (jobs q j d back hs) (value (K:=K) (w:=w) q j) := by
  rw [←shared q j d back hs c once hc,pairIndex,Threshold.bind_sum]
  apply Ghost.sameSum
  intro b _
  apply Op.point;intro g x
  simp only [Threshold.sum,twoWays,pairOp,sign,ite_true,Bool.false_eq_true,ite_false,Bool.not_false,
    Bool.not_true,Op.add_apply,Op.mul_apply,Op.scalar_apply,signedSlice,Graph.ad,
    Op.sub_apply,add_zero]
  grind

theorem twoCount :
    (pairIndex q back).length = (q.B+1)*(if back then 1 else C q)*2 := by
  rw [←sliceCount,pairIndex]
  generalize slices q back = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.length_append,ih];simp only [List.length_cons,List.length_nil];omega
#print axioms halves
#print axioms twoCount
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute OccupiedCube.Price
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w g0 : Nat}
   (bH stage : Nat) (low : Nat → Bool) (rad : Nat)
   (live : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH stage rad))
   (hm : 2 ≤ pool q) (hs : List Nat) (once : hs.Nodup) (bound : ∀ i ∈ hs, i<2^bH)
   (cap : hs.length ≤ 2^bH) (s : Scalars K) (p : Fin (pool q))
   (src : Port.Bank K)
   (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "CU" => v.retained low bH stage rad
local notation "A" => retain (AL) (CU) live
local notation "N" => Route.size (AL) (CU)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Grid" => Codec.pair (rankChart q) (Codec.pair (All) (A))
local notation "Whole" => Codec.size (rankChart q) * (Codec.size (All)*(N))
local notation "X" => Ranks q × AllKeys w × Control
local notation "Aop" => Graph.Signed.A K (Bank q w)
local notation "FL" => lift (w:=w) v q
local notation "LH" => light (CU) live (v.stillRetained bH stage low rad) hm hs once bound p cap s (2*g0) g0
local notation "S" => Threshold.sum hs (fun i => (g (i,p) : Aop))
local notation "LB" => lanes (w:=w) (g0:=g0) v q bH stage low rad live hm hs once bound cap s p
variable (j : Fin q.B) (r : Digits q)
local notation "H0" => matchesAt v q bH (CU) (rankChart q) live
local notation "I" => (2*g0)
local notation "o" => raw (K:=K) (w:=w) q j
variable (d : Capped q.D (4*q.b+1)) (back high : Bool) (a : SliceId q)
local notation "BR" => paint (g0:=g0) (w:=w) v q bH stage low rad live hm hs once bound cap s j d back
local notation "G" => factor (K:=K) (w:=w) q j d back hs
local notation "rateH" => shadeCost q (2^bH)
local notation "R" => (H0) src f (I)
local notation "order" => orderPair (g0:=g0) (w:=w) v q bH stage low rad live hm hs once bound cap s j d back
local notation "Way" => twoWays (w:=w) q hs j d back

def mixPair (b : BranchId q) : Port.Box.Term K (I) (Whole) g0 :=
  (⟨fun _ => sign s.c b.1,id,fun _ h => h⟩,(order) b.1 b.2)
local notation "Term" => mixPair (g0:=g0) (w:=w) v q bH stage low rad live hm hs once bound cap s j d back
def united : Port.Box K (I) (Whole) g0 := Port.Box.mix ((pairIndex q back).map (Term))
local notation "B" => united (g0:=g0) (w:=w) v q bH stage low rad live hm hs once bound cap s j d back
local notation "Result" => Threshold.sum (jobs q j d back hs) (value (K:=K) (w:=w) q j)
theorem unitedRead (r0 : R) :
    (H0) ((B).eval s.c src) (fun l => ((FL) (Result)).app (f l)) (I) := by
  intro y hy l n hn
  rw [←halves q hs j d back s.c s.hc once]
  simp only [lift,Private.pull,Private.sumApp]
  refine sumAction (pairIndex q back) (Term) s.c src l n _ ((Grid).rank y).isLt _ ?_
  intro b _
  have e := orderEval v q bH stage low rad live hm hs once bound cap s src f j d back b.1 b.2 r0 y hy l n hn
  exact congrArg (sign s.c b.1 * ·) e

def fastCap := 1+(q.B+1)*(if back then 1 else C q)*2*(1+((rateH)+(rateH)))
theorem unitedFee (J : Nat) (rate : Nat → Nat) :
    (B).fee ≤ fastCap q bH back*(Whole) ∧ (B).cost J rate=0 := by
  rw [fastCap,←twoCount]
  exact maxFee (pairIndex q back) (Term) (Grid).pos J rate ((rateH)+(rateH))
     (fun b _ => orderPrice (g0:=g0) (w:=w) v q bH stage low rad live hm hs once bound cap s j d back b.1 b.2 J rate)
#print axioms unitedRead
#print axioms unitedFee
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute OccupiedCube.Price
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w g0 : Nat}
   (bH stage : Nat) (low : Nat → Bool) (rad : Nat)
   (live : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH stage rad))
   (hm : 2 ≤ pool q) (hs : List Nat) (once : hs.Nodup) (bound : ∀ i ∈ hs, i<2^bH)
   (cap : hs.length ≤ 2^bH) (s : Scalars K) (p : Fin (pool q))
   (src : Port.Bank K)
   (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "CU" => v.retained low bH stage rad
local notation "A" => retain (AL) (CU) live
local notation "N" => Route.size (AL) (CU)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Grid" => Codec.pair (rankChart q) (Codec.pair (All) (A))
local notation "Whole" => Codec.size (rankChart q) * (Codec.size (All)*(N))
local notation "X" => Ranks q × AllKeys w × Control
local notation "Aop" => Graph.Signed.A K (Bank q w)
local notation "FL" => lift (w:=w) v q
local notation "LH" => light (CU) live (v.stillRetained bH stage low rad) hm hs once bound p cap s (2*g0) g0
local notation "S" => Threshold.sum hs (fun i => (g (i,p) : Aop))
local notation "LB" => lanes (w:=w) (g0:=g0) v q bH stage low rad live hm hs once bound cap s p
variable (j : Fin q.B) (r : Digits q)
local notation "H0" => matchesAt v q bH (CU) (rankChart q) live
local notation "I" => (2*g0)
local notation "o" => raw (K:=K) (w:=w) q j
variable (d : Capped q.D (4*q.b+1)) (back high : Bool) (a : SliceId q)
local notation "BR" => paint (g0:=g0) (w:=w) v q bH stage low rad live hm hs once bound cap s j d back
local notation "G" => factor (K:=K) (w:=w) q j d back hs
local notation "rateH" => shadeCost q (2^bH)
local notation "R" => (H0) src f (I)
local notation "homes" => List.map Raw.number (leaves [] bH)
local notation "Arg" => united (w:=w) (g0:=g0) v q bH stage low rad
def swift : Port.Box K (I) (Whole) g0 :=
  if h : 0<(N) then (Arg) h (markerRoom q) (homes) (distinctHomes bH) (insideHomes bH)
    (Nat.le_of_eq (countHomes bH)) s j d back else Port.Box.skip
variable (width : Nat) (fit : w ≤ g0) (cut : v.markers q width ≤ C q)
local notation "Fast" => swift (w:=w) (g0:=g0) v q bH stage low rad s j d back
local notation "OP0" => Threshold.sum (homes) (fun i => target v q j d i back width fit cut)
theorem swiftAction (r0 : v.ranked q bH stage f src low rad (I)) :
    v.ranked q bH stage (fun l => (OP0).app (f l)) ((Fast).eval s.c src) low rad (I) := by
  by_cases h : 0<(N)
  · unfold swift;erw [dite_eq_left h]
    rw [←bridge v q bH _ _ stage low rad h,←joint]
    exact unitedRead v q bH stage low rad h (markerRoom q) (homes) (distinctHomes bH)
      (insideHomes bH) (Nat.le_of_eq (countHomes bH)) s src f j d back
      ((bridge v q bH src f stage low rad h).mpr r0)
  intro r p hp x ok hx
  exact False.elim (h (Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below _ ok hx)))

theorem swiftFee (J : Nat) (rate : Nat → Nat) :
    (Fast).fee ≤ fastCap q bH back*(Whole) ∧ (Fast).cost J rate = 0 := by
  by_cases h : 0<(N)
  · unfold swift;erw [dite_eq_left h]
    exact unitedFee v q bH stage low rad h (markerRoom q) (homes) (distinctHomes bH)
      (insideHomes bH) (Nat.le_of_eq (countHomes bH)) s j d back J rate
  unfold swift;erw [dite_eq_right h]
  exact ⟨Nat.zero_le _,rfl⟩
#print axioms swiftAction
#print axioms swiftFee
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open EntryClock.Shared PhaseClock OccupiedCube.Price
variable (q : Plan) (d : Capped q.D (4*q.b+1)) (h : Nat) (back : Bool)
theorem compressed (a b c : Nat) (ha : 1≤a) (hb : 1≤b) :
    1+a*2*(1+((1+b*(1+c))+(1+b*(1+c)))) ≤ a*b*(11+4*c) := by
  have mul := Nat.mul_le_mul ha hb
  have z := Nat.mul_le_mul_left a hb
  rw [Nat.mul_one] at z
  simp only [Nat.mul_add,Nat.mul_one]
  have eq : a*2*(b*c) = a*b*c*2 := by ac_rfl
  have eq2 : a*2*b = a*b*2 := by ac_rfl
  have eq3 : a*b*(4*c) = a*b*c*4 := by ac_rfl
  rw [eq,eq2,eq3];omega

theorem columnRate (hh : h ≤ 2^q.b) :
    Capped (11+4*colRate (2^h)) (139+42*q.b) := by
  have f : F (2^h) ≤ 2^q.b := by
    unfold F
    rw [Nat.log2_two_pow]
    have z : 0<2^q.b := Nat.two_pow_pos _
    omega
  have v : Capped (vol (2^h)) (42*q.b) := by
    unfold Capped vol
    rw [Nat.mul_comm 42,Nat.pow_mul]
    exact Nat.pow_le_pow_left f _
  have big : Capped (constant 22875) 133 := by decide
  have small : 1≤constant 22875 := by decide
  have pos := Nat.mul_le_mul small (vol_pos (2^h))
  have c := (show Capped 64 6 by decide).mul (big.mul v)
  refine Nat.le_trans ?_ (c.widen (by omega))
  unfold colRate
  omega

include d in
theorem fastBound (hh : h ≤ 2^q.b) :
    Capped (fastCap q h back) (148+690*q.b) := by
  let c := if back then 1 else C q
  have u : Capped c (128*q.b) := by
    unfold c;split
    · exact Capped.one.widen (Nat.zero_le _)
    · exact Capped.self _
  have a : 1 ≤ (q.B+1)*c := by
    apply Nat.mul_pos (Nat.zero_lt_succ _)
    unfold c;split
    · exact Nat.zero_lt_one
    · exact Nat.two_pow_pos _
  have b : 1 ≤ Y q * R q := Nat.mul_pos (Nat.pow_pos (by decide)) (hasRank q)
  unfold fastCap shadeCost
  refine Nat.le_trans (compressed _ _ _ a b) ?_
  rw [show (q.B+1)*c*(Y q*R q) = tails q*c by unfold tails;ac_rfl]
  have := q.pos
  exact (((trailerCap q d).mul u).mul (columnRate q h hh)).widen (by omega)
#print axioms fastBound
end EntryClock.Instance.Stamp

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Signed PhaseClock KeySpace KeySpace.Contact Shared Private
open Graph.Signed.Stationary Graph.Signed.Stationary.Grid Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K)
   (q : PhaseClock.Plan) (low : Nat → Bool) (h j : Nat) {w : Nat}
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "D" => v.allGrade q (w:=w) low h j
local notation "B" => Family.radius h j
theorem cutoffSize (lg : 484 ≤ 2^h) (wide : Series.density j ^ 7 ≤ 2^h) :
    2 ≤ (B) ∧ (B) ≤ 2^h ∧ 484 * 2^h ≤ Series.density j * (B)^2 := by
  obtain ⟨base, small, pos⟩ := Series.exact_cut (Series.positive j) wide
  refine ⟨pos,?_,base⟩
  apply Nat.le_of_not_lt
  intro e
  have u := Nat.mul_le_mul_right (2^h) lg
  rw [← Nat.pow_two] at u
  have t := Nat.le_trans u (Nat.pow_le_pow_left (show 2^h ≤ (B)-1 by omega) 2)
  exact Nat.not_lt_of_ge (Nat.le_trans t (Nat.le_mul_of_pos_left _ (Series.positive j))) small

def CutAt.depth (d : CutAt) (b : Nat) := if d.free then 0 else d.k-(b+d.margin)
theorem depths (mid b : Nat) (d : CutAt)
    (dl : d.low+b=mid) (dh : d.high=mid+b) (n : Nat) :
    (d.free || decide (n+d.k ≤ d.high+d.margin ∨ d.low+d.k ≤ n+d.margin)) =
      decide (d.depth b ≤ n-mid+(mid-n)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  unfold CutAt.depth
  by_cases u : d.free = true
  · rw [ite_eq_left u]
    exact iff_of_true (Or.inl u) (Nat.zero_le _)
  · rw [ite_eq_right u,or_iff_right u]
    omega

theorem appliedMask (b : Nat) (d : CutAt) (dl : d.low+b=2^h) (dh : d.high=2^h+b)
    (f : (X) → K) :
    (d.T (D)).app f = v.admitted q h low j (d.depth b) f := by
  funext x
  simp only [CutAt.T,Native.read,admitted,liveCell,retained]
  rw [depths _ b d dl dh,allGrade,v.absolute]
  have eq : v.measure low h j (fun _ _ => false,x.2.2.1,fun i => (x.1 i).val) =
      v.measure low h j (x.2.1,x.2.2.1,fun i => (x.1 i).val) := by
    cases j <;> rfl
  rw [eq]
  rfl

def usedRadius (t : Nat) := if t < 2*(B) then 0 else t-(B)

theorem maskAt (lg : 484 ≤ 2^h) (wide : Series.density j ^ 7 ≤ 2^h)
    (t : Nat) (f : (X) → K) :
    (usedRadius h j t=0 ∨ 2≤usedRadius h j t) ∧
    ((realCut h j t).T (D)).app f = v.admitted q h low j (usedRadius h j t) f := by
  have hs := cutoffSize h j lg wide
  constructor
  · unfold usedRadius
    split <;> omega
  · rw [v.appliedMask q low h j (B) _ (Nat.sub_add_cancel hs.2.1) rfl]
    simp only [realCut,CutAt.depth,usedRadius,Nat.add_zero,decide_eq_true_eq]

#print axioms maskAt
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.swift (w:=w) (g0:=g0) v q bH j low rad s pidx d back
local notation "Cov" => v.ranked q bH j
def layerAt (i k : Nat) :=
  atSite i (if back then v.returnArcs q fit d i k else v.forwardArcs q a fit cut d i k)
def layerSum (k : Nat) := Threshold.sum (hs) (fun i => v.layerAt q a fit cut d back i k)

def layerBox : Port.Box K (2*g0) (Whole) g0 :=
  runAt q (fun pidx => Stamp.swift (w:=w) (g0:=g0) v q bH j low rad s pidx d back)
    (fun t => if back then
      (v.backTick q d t bH j room useRow z s low rad).across (RR).pos
    else (v.frontTick q a fit cut d t bH j room useRow z s low rad).across (RR).pos)
    Port.Box.skip ix.val

theorem maskInput (r : (Cov) f src low rad (2*g0)) :
    (Cov) (AF) src low rad (2*g0) := by
  intro b p hp x ok hx l n hn
  rw [r b p hp x ok hx l n hn]
  change _ = v.admitted q bH low j rad (f l) (LocalStep.cell x b p n)
  rw [admitted,v.liveOnCell,ite_eq_left hx];rfl

theorem patchChoice :
    v.layerSum q a fit cut d bH back (patch q pidx) =
      Threshold.sum (hs) (fun i => Stamp.target v q pidx d i back a fit cut) := by
  apply Ghost.sameSum
  intro i _
  cases back
  · simp only [layerAt,Stamp.target,Bool.false_eq_true,ite_false,v.frontArcEq q a fit cut d i _ (patch q pidx).isLt]
  · simp only [layerAt,Stamp.target,ite_true]
    rw [←v.rearArcEq q fit d i _ (patch q pidx).isLt,Private.sitePull];rfl

theorem tickChoice : v.layerSum q a fit cut d bH back (Shared.tick q t) =
    if back then v.fullReturn q fit d t (hs) else v.frontSum q a fit cut d t bH := by
  cases back
  · rfl
  simp only [layerSum,layerAt,returnArcs,onTick,ite_true,fullReturn]

#print axioms patchChoice
#print axioms tickChoice
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.swift (w:=w) (g0:=g0) v q bH j low rad s pidx d back
local notation "Run" => v.layerBox q a fit cut d bH j room useRow z s low rad
local notation "Act" => v.layerSum q a fit cut d bH
local notation "ActAt" => v.layerAt q a fit cut d
local notation "Cov" => v.ranked q bH j
local notation "DRun" => (Run) back
local notation "DAct" => (Act) back
local notation "RB" => v.ranked q bH j
variable (hb : 0<bH) (hd : rad=0 ∨ 2≤rad) (hc : s.c=v.half)
include hb hd hc in
theorem layerRead (r : (RB) f src low rad (2*g0)) :
    (RB) (fun l => ((DAct) ix.val).app ((AF) l))
      (((DRun) ix).eval s.c src) low rad (2*g0) := by
  rcases totalOrder q ix with ⟨pidx,rfl⟩|⟨t,rfl⟩
  · rw [layerBox,onPatch,v.patchChoice]
    exact Stamp.swiftAction v q bH j low rad s src (AF) pidx d back a fit cut
      (v.maskInput q bH j f src low rad r)
  rw [layerBox,onTick,v.tickChoice]
  split
  · exact v.rankedReturn q fit d t bH j room useRow z s (AF) src low rad hc
      (v.maskInput q bH j f src low rad r)
  exact v.rankedForward q a fit cut d t bH j room useRow z s f src low rad hb hd hc r

abbrev Command (q : PhaseClock.Plan) := Bool × Fin (Shared.count q)
variable (xs : List (Command q))
def tapeBox := Port.Box.chain (xs.map (fun b => (Run) b.1 b.2))
def tapeAction (F : (X) → K) :=
  xs.foldl (fun p b => ((Act) b.1 b.2).app (v.admitted q bH low j rad p)) F
local notation "BX" => v.tapeBox q a fit cut d bH j room useRow z s low rad
local notation "AX" => v.tapeAction q a fit cut d bH j low rad

include hb hd hc in
theorem tapeRead (r : (RB) f src low rad (2*g0)) :
    (RB) (fun l => (AX) xs (f l)) (((BX) xs).eval s.c src) low rad (2*g0) := by
  induction xs generalizing f src with
  | nil => exact r
  | cons x xs ih =>
    have e := ih _ _ (v.layerRead q a fit cut d bH j room useRow z s f src low rad x.1 x.2 hb hd hc r)
    intro b p hp y ok hy l n hn
    have hi := Port.below ((RR).rank b).isLt
      (Port.below ((All).rank p).isLt (Route.below (AL) ok hy))
    exact (Port.Box.serial_eval ((Run) x.1 x.2) ((BX) xs) s.c src l n _ hi).trans
      (e b p hp y ok hy l n hn)
#print axioms layerRead
#print axioms tapeRead
end EntryClock.Instance

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
abbrev FamilyT (K X : Type) := Nat → X → K
structure View (K X : Type) [CommRing K] (m : Nat) where
  rep : Port.Bank K → FamilyT K X → Prop
  combine : ∀ {u v : Port.Bank K} {x y : FamilyT K X} {z : Port.Bank K} (b : Bool), rep u x → rep v y →
    (∀ h n i, i<m → z h n i = u h n i + (if b then -(v h n i) else v h n i)) →
    rep z (fun h p => x h p + if b then -(y h p) else y h p)
variable (c : K) (D : View K X m) (B : Port.Box K k m g) (b : Bool)
structure Frame (K : Type) where
  p : Nat
  s : Port.Shape
  data : Port.Store K
variable (r : Frame K)
def move (rs : List (Port.Row K)) : Frame K :=
  ⟨r.p+rs.length, finalSize rs r.p r.s, Port.run (Window.arithmetic c) rs r.p r.data⟩

def holds (i : Nat) (f : FamilyT K X) :=
  i≤r.p ∧ r.s i=m ∧ D.rep (r.data i) f
def live (src : Nat → Nat) (f : Nat → FamilyT K X) (N : Nat) :=
  ∀ i, i≤N → holds D r (src i) (f i)
def embeds (a : Op K X) :=
  ∀ f src, D.rep src f → D.rep (B.eval c src) (fun h => a.app (f h))
variable {i j : Nat} {u v : FamilyT K X}
theorem oldH (p : holds D r i u) (rs : List (Port.Row K)) :
    holds D (move c r rs) i u := by
  unfold holds move;dsimp only
  rw [Port.Box.earlier _ _ _ p.1,Port.old _ _ _ _ i p.1]
  exact ⟨Nat.le_trans p.1 (Nat.le_add_right ..),p.2⟩

theorem compose (rs ts : List (Port.Row K)) :
    move c r (rs++ts) = move c (move c r rs) ts := by
  simp only [move,List.length_append,append_size,Port.run_append,Nat.add_assoc]

variable (pos : 0<m)
def augment (p i j : Nat) : List (Port.Row K) :=
  B.place p j ++ [⟨0,m,fun r => [⟨i,r,1,0⟩,⟨B.dest p j,r,if b then -1 else 1,0⟩],
    pos,Nat.one_dvd _⟩]
theorem augmentGood (hi : holds D r i u) (hj : holds D r j v) :
    Good g (2^k) (augment B b pos r.p i j) r.p r.s := by
  have e := B.place_ok hj.1 hj.2.1
  refine append_good e.1 ⟨⟨.inl rfl,?_⟩,trivial⟩
  intro a ha y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · refine ⟨Nat.le_trans hi.1 (Nat.le_add_right ..),?_,Nat.pow_pos (by decide)⟩
    dsimp only;rw [Port.Box.earlier _ _ _ hi.1,hi.2.1];exact ha
  obtain rfl := List.mem_singleton.mp hy
  refine ⟨B.dest_le hj.1,?_,Nat.pow_pos (by decide)⟩
  dsimp only;rw [e.2];exact ha
#print axioms augmentGood
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable (c : K) (D : View K X m) (B : Port.Box K k m g) (b : Bool) (r : Frame K)
variable {i j : Nat} {u v : FamilyT K X} (pos : 0<m)
variable (A : Op K X)
def step (u v : FamilyT K X) : FamilyT K X :=
  fun h x => u h x + if b then -(A.app (v h) x) else A.app (v h) x
theorem augmentRead (emb : embeds c D B A) (hi : holds D r i u) (hj : holds D r j v) :
    let z := move c r (augment B b pos r.p i j)
    holds D z z.p (step b A u v) := by
  intro z
  refine ⟨Nat.le_refl _,?_,D.combine b hi.2.2 (emb _ _ hj.2.2) ?_⟩
  · simp only [z,move,augment,append_size,List.length_append,List.length_cons,List.length_nil,
      finalSize,put,←Nat.add_assoc,ite_true]
  intro h n t ht
  simp only [z,move,augment,List.length_append,List.length_cons,List.length_nil,Port.run_append,
    ←Nat.add_assoc,Port.newest,Port.Row.eval,ite_true,Port.sumEdges,Window.arithmetic,Nat.xor_zero,
    add_zero,one_mul]
  erw [Port.old _ _ _ _ i hi.1,B.place_eval c hj.1 _ _ _ _ ht]
  split <;>grind


theorem augmentCost (J : Nat) (rate : Nat → Nat) (p i j : Nat) :
    bill (scans 1) (augment B b pos p i j) = B.fee+3*m ∧
    bill (price J rate) (augment B b pos p i j) = B.cost J rate := by
  rw [augment,append_fee,append_fee,B.place_fee,B.place_cost]
  simp only [bill,price,scans,ite_true,Row.count,List.length_cons,List.length_nil,total_const,Nat.one_mul,
    Nat.zero_add,Nat.add_zero,and_true]
  omega
#print axioms augmentRead
#print axioms augmentCost
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable (c : K) (D : View K X m) (B : Port.Box K k m g) (b : Bool) (r : Frame K)
variable {i j : Nat} {u v : FamilyT K X} (pos : 0<m)
variable (A : Op K X)

variable (src : Nat → Nat) (F : Nat → FamilyT K X)
structure Batch (K : Type) where
  rows : List (Port.Row K)
  ptr : Nat → Nat
def roll (p : Nat) : Nat → Batch K
  | 0 => ⟨[],src⟩
  | i+1 =>
    let z := roll p i
    let w := augment B b pos (p+z.rows.length) (src (i+1)) (if b then z.ptr i else src i)
    let rs := z.rows ++ w
    ⟨rs,Port.put z.ptr (i+1) (p+rs.length)⟩
def scan : Nat → FamilyT K X
  | 0 => F 0
  | i+1 => step b A (F (i+1)) (if b then scan i else F i)
local notation "Out" => roll B b pos src r.p
local notation "Res" => scan b A F

theorem rollAction (emb : embeds c D B A) (N : Nat) (h : live D r src F N) :
    let z := (Out) N
    Good g (2^k) z.rows r.p r.s ∧ live D (move c r z.rows) z.ptr (Res) N := by
  induction N with
  | zero =>
    refine ⟨trivial,?_⟩
    intro i hi
    obtain rfl := Nat.eq_zero_of_le_zero hi
    exact h 0 hi
  | succ j ih =>
    let z := (Out) j
    let r' := move c r z.rows
    let y := if b then z.ptr j else src j
    let w := augment B b pos r'.p (src (j+1)) y
    have old := ih (fun i hi => h i (by omega))
    have u : holds D r' (src (j+1)) (F (j+1)) := oldH c D r (h _ (Nat.le_refl _)) z.rows
    have v : holds D r' y (if b then (Res) j else F j) := by
      unfold y;split
      · exact old.2 j (Nat.le_refl _)
      exact oldH c D r (h j (by omega)) z.rows
    refine ⟨append_good old.1 (augmentGood D B b r' pos u v),?_⟩
    intro i hi
    change holds D (move c r (z.rows++w)) (Port.put z.ptr (j+1) (move c r (z.rows++w)).p i)
      ((Res) i)
    rw [compose]
    by_cases e : i=j+1
    · subst i;rw [Port.put,ite_eq_left rfl,scan]
      exact augmentRead c D B b r' pos A emb u v
    rw [Port.put,ite_eq_right e]
    exact oldH c D r' (old.2 i (by omega)) w

theorem rollPrice (J : Nat) (rate : Nat → Nat) (p N : Nat) :
    bill (scans 1) (roll B b pos src p N).rows = N*(B.fee+3*m) ∧
    bill (price J rate) (roll B b pos src p N).rows = N*B.cost J rate := by
  induction N with
  | zero => simp [roll,bill]
  | succ j ih =>
    simp only [roll,append_fee,ih.1,ih.2,(augmentCost B b pos J rate _ _ _).1,
      (augmentCost B b pos J rate _ _ _).2,Nat.succ_mul,and_self]
#print axioms rollAction
#print axioms rollPrice
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable (c : K) (D : View K X m) (B : Port.Box K k m g) (b : Bool) (r : Frame K)
variable {i j : Nat} {u v : FamilyT K X} (pos : 0<m)
variable (A : Op K X)

variable (src : Nat → Nat) (F : Nat → FamilyT K X)
variable {T : Type} (Q : T → Port.Box K k m g) (Y : T → Op K X)
variable (xs : List T) (N : Nat)
def cascade (p : Nat) (start : Nat → Nat) : List T → Batch K
  | [] => ⟨[],start⟩
  | t::ts =>
    let u := roll (Q t) b pos start p N
    let v := cascade (p+u.rows.length) u.ptr ts
    ⟨u.rows++v.rows,v.ptr⟩

def stream (b : Bool) (Y : T → Op K X) (F : Nat → FamilyT K X) (xs : List T) :=
  xs.foldl (fun H t => scan b (Y t) H) F

theorem cascadeAction (emb : ∀ t, embeds c D (Q t) (Y t)) (h : live D r src F N) :
    let z := cascade b pos Q N r.p src xs
    Good g (2^k) z.rows r.p r.s ∧ live D (move c r z.rows) z.ptr (stream b Y F xs) N := by
  induction xs generalizing r src F with
  | nil => exact ⟨trivial,h⟩
  | cons t ts ih =>
    have x := rollAction c D (Q t) b r pos (Y t) src F (emb t) N h
    have y := ih _ _ _ x.2
    simp only [cascade,compose]
    exact ⟨append_good x.1 y.1,y.2⟩

theorem cascadePrice (J : Nat) (rate : Nat → Nat) (p : Nat) :
    bill (scans 1) (cascade b pos Q N p src xs).rows =
      N*((xs.map (fun t => (Q t).fee)).sum + xs.length*(3*m)) ∧
    bill (price J rate) (cascade b pos Q N p src xs).rows =
      N*(xs.map (fun t => (Q t).cost J rate)).sum := by
  induction xs generalizing p src with
  | nil => simp [cascade,bill]
  | cons t ts ih =>
    simp only [cascade,append_fee,(rollPrice (Q t) b pos src J rate p N).1,
      (rollPrice (Q t) b pos src J rate p N).2,(ih _ _).1,(ih _ _).2,
      List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,← Nat.mul_add]
    exact ⟨congrArg _ (by ac_rfl),trivial⟩
#print axioms cascadeAction
#print axioms cascadePrice
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable (c : K) (D : View K X m) (B : Port.Box K k m g) (b : Bool) (r : Frame K)
variable {i j : Nat} {u v : FamilyT K X} (pos : 0<m)
variable (A : Op K X)

variable (F : FamilyT K X) (a : Nat → Op K X)
def exhibit (i : Nat) (l : Nat) := (a i).app (F l)
def shift (b : Bool) (G : Op K X) (a : Nat → Op K X) :=
  if b then Slices.pull G a else Slices.push G 0 a
theorem scanEq :
    scan b A (exhibit F a) = exhibit F (shift b A a) := by
  funext n l x
  cases b with
  | false =>
    cases n with
    | zero => simp [scan,exhibit,shift,Slices.push,mul_zero,add_zero]
    | succ n => simp [scan,step,exhibit,shift,Slices.push,Op.add_apply,Op.mul_apply]
  | true =>
    have h (n : Nat) : scan true A (exhibit F a) n = exhibit F (shift true A a) n := by
      induction n with
      | zero => rfl
      | succ n ih =>
        funext g y
        rw [scan,ite_eq_left rfl,ih]
        simp only [step,exhibit,shift,ite_true,Slices.pull,Op.sub_apply,Op.mul_apply];grind
    rw [h]
variable {T : Type} (Y : T → Op K X) (xs : List T)
theorem streamEq :
    stream b Y (exhibit F a) xs =
      exhibit F (xs.foldl (fun u t => shift b (Y t) u) a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons t ts ih =>
    change stream b Y (scan b (Y t) (exhibit F a)) ts = _
    rw [scanEq,ih];rfl
#print axioms scanEq
#print axioms streamEq
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable (c : K) (D : View K X m) (B : Port.Box K k m g) (b : Bool) (r : Frame K)
variable {i j : Nat} {u v : FamilyT K X} (pos : 0<m)
variable (A : Op K X)

variable (src : Nat → Nat) (F : Nat → FamilyT K X)
variable {T : Type} (Q : T → Port.Box K k m g) (Y : T → Op K X)
variable (xs : List T) (N : Nat)

def chain (p : Nat) :=
  if h : 0<m then cascade b h Q N p src xs else (⟨[],src⟩ : Batch K)
theorem chainAction (emb : ∀ t, embeds c D (Q t) (Y t)) (h : live D r src F N)
    (empty : m=0 → ∀ u f, D.rep u f) :
    let z := chain b src Q xs N r.p
    Good g (2^k) z.rows r.p r.s ∧ live D (move c r z.rows) z.ptr (stream b Y F xs) N := by
  unfold chain
  split
  · exact cascadeAction c D b r _ src F Q Y xs N emb h
  · next no =>
      refine ⟨trivial,?_⟩
      intro i hi
      exact ⟨(h i hi).1,(h i hi).2.1,empty (Nat.eq_zero_of_not_pos no) _ _⟩

theorem chainPrice (J : Nat) (rate : Nat → Nat) (p : Nat)
    (empty : m=0 → ∀ t,(Q t).fee=0 ∧ (Q t).cost J rate=0) :
    bill (scans 1) (chain b src Q xs N p).rows =
      N*((xs.map (fun t => (Q t).fee)).sum + xs.length*(3*m)) ∧
    bill (price J rate) (chain b src Q xs N p).rows =
      N*(xs.map (fun t => (Q t).cost J rate)).sum := by
  unfold chain;split
  · exact cascadePrice b _ src Q xs N J rate p
  · next no =>
      have eq := Nat.eq_zero_of_not_pos no
      have z : (xs.map (fun t => (Q t).fee)).sum=0 ∧ (xs.map (fun t => (Q t).cost J rate)).sum=0 := by
        induction xs with
        | nil => exact ⟨rfl,rfl⟩
        | cons t ts ih => simp only [List.map_cons,List.sum_cons,(empty eq t).1,(empty eq t).2,
            ih,Nat.zero_add,and_self]
      simp only [bill,z,show 3*m=0 by omega,Nat.mul_zero,Nat.add_zero,and_self]
#print axioms chainAction
#print axioms chainPrice
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.swift (w:=w) (g0:=g0) v q bH j low rad s pidx d back
local notation "Run" => v.layerBox q a fit cut d bH j room useRow z s low rad
local notation "Act" => v.layerSum q a fit cut d bH
local notation "ActAt" => v.layerAt q a fit cut d
local notation "Cov" => v.ranked q bH j
local notation "DRun" => (Run) back
local notation "DAct" => (Act) back
local notation "RB" => v.ranked q bH j
variable (hb : 0<bH) (hd : rad=0 ∨ 2≤rad) (hc : s.c=v.half)
variable (xs : List (Command q)) (J : Nat) (rate : Nat → Nat)
local notation "BX" => v.tapeBox q a fit cut d bH j room useRow z s low rad
local notation "AX" => v.tapeAction q a fit cut d bH j low rad
local notation "VOL" => J*(Whole)*rate w
def childUnits (q : PhaseClock.Plan) (b : Command q) : Nat :=
  runAt q (fun _ => 0) (fun _ => if b.1 then 32 else 272) 0 b.2.val

def unitScans (b : Command q) :=
  runAt q (fun pidx => (Stamp.swift (w:=w) (g0:=g0) v q bH j low rad s pidx d b.1).fee) (fun t =>
    (RR).size * (if b.1 then (v.backTick q d t bH j room useRow z s low rad).fee
      else (v.frontTick q a fit cut d t bH j room useRow z s low rad).fee)) 0 b.2.val
local notation "U0" => v.unitScans q a fit cut d bH j room useRow z s low rad

theorem layerPrice : ((DRun) ix).fee = (U0) (back,ix) ∧
    ((DRun) ix).cost J rate = childUnits q (back,ix)*(VOL) := by
  rcases totalOrder q ix with ⟨pidx,rfl⟩|⟨t,rfl⟩
  · have e := Stamp.swiftFee (w:=w) (g0:=g0) v q bH j low rad s pidx d back J rate
    simp only [layerBox,childUnits,unitScans,onPatch,Nat.zero_mul]
    exact ⟨True.intro,e.2⟩
  simp only [layerBox,childUnits,unitScans,onTick]
  split
  · rw [((v.backTick q d t bH j room useRow z s low rad).acrossFee (RR).pos J rate).1,((v.backTick q d t bH j room useRow z s low rad).acrossFee (RR).pos J rate).2,
      (v.tickBackPrice q d t bH j room useRow z s low rad J rate).2]
    exact ⟨rfl,by ac_rfl⟩
  rw [((v.frontTick q a fit cut d t bH j room useRow z s low rad).acrossFee (RR).pos J rate).1,((v.frontTick q a fit cut d t bH j room useRow z s low rad).acrossFee (RR).pos J rate).2,
      (v.tickPrice q a fit cut d t bH j room useRow z s low rad J rate).2]
  exact ⟨rfl,by ac_rfl⟩

theorem tapePrice :
    ((BX) xs).fee=(xs.map (U0)).sum ∧
    ((BX) xs).cost J rate=(xs.map (childUnits q)).sum*(VOL) := by
  induction xs with
  | nil => exact ⟨rfl,(Nat.zero_mul _).symm⟩
  | cons x xs ih =>
    have e := v.layerPrice q a fit cut d bH j room useRow z s low rad x.1 x.2 J rate
    unfold tapeBox at ih ⊢
    rw [List.map_cons,Port.Box.chain,Port.Box.serial_fee,Port.Box.serial_cost,e.1,e.2,ih.1,ih.2,
      List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,Nat.add_mul]
    trivial
#print axioms layerPrice
#print axioms tapePrice
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Shared
variable (q : Plan)
private theorem phasesUnique {A B : Type} (f : A → B) (inj : ∀ x y, f x=f y → x=y)
    {xs : List A} (h : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih h.2⟩
    intro e
    obtain ⟨y,m,r⟩ := List.mem_map.mp e
    exact h.1 (inj _ _ r ▸ m)

private theorem phaseSum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons];omega
  | trans _ _ h g => exact h.trans g

theorem phases (f : Fin (count q) → Nat) :
    ((List.finRange (count q)).map f).sum =
    ((List.finRange q.B).map (fun p => f (patch q p))).sum +
    ((List.finRange (ticks q)).map (fun t => f (Shared.tick q t))).sum := by
  let p := (List.finRange q.B).map (patch q)
  let t := (List.finRange (ticks q)).map (Shared.tick q)
  let back (i : Fin (count q)) : Option (Fin q.B ⊕ Fin (ticks q)) :=
    runAt q (fun x => some (.inl x)) (fun x => some (.inr x)) none i
  have one (x : Fin q.B) : back (patch q x)=some (.inl x) := onPatch ..
  have two (x : Fin (ticks q)) : back (Shared.tick q x)=some (.inr x) := onTick ..
  have nd : (p++t).Nodup := by
    rw [List.nodup_append]
    refine ⟨phasesUnique _ ?_ (List.nodup_finRange _),phasesUnique _ ?_ (List.nodup_finRange _),?_⟩
    · intro x y e; have h := congrArg back e;rw [one,one] at h;exact Sum.inl.inj (Option.some.inj h)
    · intro x y e; have h := congrArg back e;rw [two,two] at h;exact Sum.inr.inj (Option.some.inj h)
    intro x hx y hy e
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hy
    have h := congrArg back e
    rw [one,two] at h;cases Option.some.inj h
  have perm : (List.finRange (count q)).Perm (p++t) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) nd).mpr
    intro i; refine ⟨fun _ => ?_,fun _ => List.mem_finRange _⟩
    rcases totalOrder q i with ⟨x,rfl⟩|⟨x,rfl⟩
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩))
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,List.mem_finRange _,rfl⟩))
  rw [phaseSum (perm.map f),List.map_append,List.sum_append]
  simp only [p,t,List.map_map,Function.comp_def]
#print axioms phases
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.swift (w:=w) (g0:=g0) v q bH j low rad s pidx d back
local notation "Run" => v.layerBox q a fit cut d bH j room useRow z s low rad
local notation "Act" => v.layerSum q a fit cut d bH
local notation "ActAt" => v.layerAt q a fit cut d
local notation "Cov" => v.ranked q bH j
local notation "DRun" => (Run) back
local notation "DAct" => (Act) back
local notation "RB" => v.ranked q bH j
variable (hb : 0<bH) (hd : rad=0 ∨ 2≤rad) (hc : s.c=v.half)
variable (xs : List (Command q)) (J : Nat) (rate : Nat → Nat)
local notation "BX" => v.tapeBox q a fit cut d bH j room useRow z s low rad
local notation "AX" => v.tapeAction q a fit cut d bH j low rad
local notation "VOL" => J*(Whole)*rate w
local notation "U0" => v.unitScans q a fit cut d bH j room useRow z s low rad
def orderedPass (q : PhaseClock.Plan) (back : Bool) : List (Command q) :=
  (List.finRange (Shared.count q)).map (fun i => (back,i))
theorem passUnits (q : PhaseClock.Plan) (back : Bool) :
    ((orderedPass q back).map (childUnits q)).sum = Shared.ticks q*(if back then 32 else 272) := by
  rw [orderedPass,List.map_map,phases]
  simp only [Function.comp_apply,childUnits,onPatch,onTick,List.map_const',List.sum_replicate_nat,
    List.length_finRange,Nat.mul_zero,Nat.zero_add]
  cases back <;> simp [List.map_const',List.sum_replicate_nat]

def trackFee :=
  let ef := fun t => if back then (v.backTick q d t bH j room useRow z s low rad).fee
    else (v.frontTick q a fit cut d t bH j room useRow z s low rad).fee
  ((List.finRange q.B).map (fun pidx => (Stamp.swift (w:=w) (g0:=g0) v q bH j low rad s pidx d back).fee)).sum +
    ((List.finRange (Shared.ticks q)).map (fun t => (RR).size*ef t)).sum

theorem passScans :
    ((orderedPass q back).map (U0)).sum = v.trackFee q a fit cut d bH j room useRow z s low rad back := by
  rw [orderedPass,List.map_map,phases]
  simp only [Function.comp_apply,unitScans,onPatch,onTick,trackFee]
theorem passPrice :
    ((BX) (orderedPass q back)).fee = v.trackFee q a fit cut d bH j room useRow z s low rad back ∧
    ((BX) (orderedPass q back)).cost J rate =
      Shared.ticks q*(if back then 32 else 272)*(J*(Whole)*rate w) := by
  have e := v.tapePrice q a fit cut d bH j room useRow z s low rad (orderedPass q back) J rate
  rw [e.1,e.2,passUnits,v.passScans];trivial
#print axioms passPrice
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.code (w:=w) v q bH pidx d back (hs) j low rad (2*g0) g0
local notation "Run" => v.layerBox q a fit cut d bH j room useRow z s low rad
local notation "Act" => v.layerSum q a fit cut d bH
local notation "ActAt" => v.layerAt q a fit cut d
local notation "Cov" => v.ranked q bH j
local notation "DRun" => (Run) back
local notation "DAct" => (Act) back
local notation "RB" => v.ranked q bH j
variable (hb : 0<bH) (hd : rad=0 ∨ 2≤rad) (hc : s.c=v.half)
variable (xs : List (Command q)) (J : Nat) (rate : Nat → Nat)
local notation "BX" => v.tapeBox q a fit cut d bH j room useRow z s low rad
local notation "AX" => v.tapeAction q a fit cut d bH j low rad
local notation "VOL" => J*(Whole)*rate w
def readView (k : Nat) : Ribbon.View K (X) (Whole) where
  rep u x := v.ranked q bH j x u low rad k
  combine := by
    intro u v' x y z b hx hy h r p hp w ok hw l n hn
    let i := ((RR).rank r).val*(V0)+(((All).rank p).val*(N)+Route.rank (AL) (G0) w)
    have hi : i < (Whole) := Port.below ((RR).rank r).isLt
      (Port.below ((All).rank p).isLt (Route.below (AL) ok hw))
    change z l n i = _
    rw [h _ _ _ hi]
    have a : u l n i = x l (LocalStep.cell w r p n) := hx r p hp w ok hw l n hn
    have t : v' l n i = y l (LocalStep.cell w r p n) := hy r p hp w ok hw l n hn
    rw [a,t];rfl

open Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
variable (clock : Nat)
local notation "Rad" => usedRadius bH j clock
local notation "Mask" => realCut bH j clock
local notation "G" => v.allGrade q (w:=w) low bH j
local notation "Cut" => CutAt.T (K:=K) (Mask) (G)
local notation "Total" => v.resident q (w:=w) bH j low (Rad)
local notation "BV" => v.layerBox q a fit cut d bH j room useRow z s low (Rad)
local notation "Obs" => v.readView q bH j (w:=w) low (Rad) (2*g0)
variable (lg : 484 ≤ 2^bH) (wide : Series.density j ^ 7 ≤ 2^bH)
include lg wide hc in
theorem visible :
    Ribbon.embeds s.c (Obs) ((BV) back ix)
      ((Cut) * ((Act) back ix) * (Cut)) := by
  intro F y hy
  have hg : 0<bH := by cases bH with
                          | zero => simp at lg
                          | succ _ => omega
  have ok := (v.maskAt q (w:=w) low bH j lg wide clock (F 0)).1
  have r := v.layerRead q a fit cut d bH j room useRow z s F y low (Rad) back ix hg ok hc hy
  simp only [Op.mul_apply,(v.maskAt q low bH j lg wide clock _).2]
  exact v.maskInput q bH j _ _ low (Rad) r
#print axioms visible
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.code (w:=w) v q bH pidx d back (hs) j low rad (2*g0) g0
local notation "Run" => v.layerBox q a fit cut d bH j room useRow z s low rad
local notation "Act" => v.layerSum q a fit cut d bH
local notation "ActAt" => v.layerAt q a fit cut d
local notation "Cov" => v.ranked q bH j
local notation "DRun" => (Run) back
local notation "DAct" => (Act) back
local notation "RB" => v.ranked q bH j
variable (hb : 0<bH) (hd : rad=0 ∨ 2≤rad) (hc : s.c=v.half)
variable (xs : List (Command q)) (J : Nat) (rate : Nat → Nat)
local notation "BX" => v.tapeBox q a fit cut d bH j room useRow z s low rad
local notation "AX" => v.tapeAction q a fit cut d bH j low rad
local notation "VOL" => J*(Whole)*rate w
open Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
variable (clock : Nat)
local notation "Rad" => usedRadius bH j clock
local notation "Mask" => realCut bH j clock
local notation "G" => v.allGrade q (w:=w) low bH j
local notation "Cut" => CutAt.T (K:=K) (Mask) (G)
local notation "Total" => v.resident q (w:=w) bH j low (Rad)
local notation "BV" => v.layerBox q a fit cut d bH j room useRow z s low (Rad)
local notation "Obs" => v.readView q bH j (w:=w) low (Rad) (2*g0)
variable (lg : 484 ≤ 2^bH) (wide : Series.density j ^ 7 ≤ 2^bH)
variable (inverse : Bool) (ptr : Nat → Nat) (Lmax : Nat)
local notation "Order" => fun t : Command q => (BV) (Prod.fst t) (Prod.snd t)
local notation "Charged" => fun t : Command q => (Cut) * ((Act) (Prod.fst t) (Fin.val (Prod.snd t))) * (Cut)
local notation "Shader" => Ribbon.chain inverse ptr (Order) xs Lmax
local notation "US" => v.unitScans q a fit cut d bH j room useRow z s low (Rad)
theorem noRank (h : (Total)=0) (u : Port.Bank K) (F : Ribbon.FamilyT K (X)) : (Obs).rep u F := by
  intro b p hp x ok hx
  have h1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below _ ok hx)
  have h2 : 0<(Total) := Nat.mul_pos (RR).pos (Nat.mul_pos (All).pos h1)
  omega

include lg wide hc in
theorem doLayers (r : Ribbon.Frame K) (a0 : Nat → Op K (X))
    (hr : Ribbon.live (Obs) r ptr (Ribbon.exhibit f a0) Lmax) :
    let out := (Shader) r.p
    Port.Good g0 (2^(2*g0)) out.rows r.p r.s ∧
    Ribbon.live (Obs) (Ribbon.move s.c r out.rows) out.ptr
      (Ribbon.exhibit f (xs.foldl (fun a b => Ribbon.shift inverse ((Charged) b) a) a0)) Lmax := by
  have e := Ribbon.chainAction s.c (Obs) inverse r ptr (Ribbon.exhibit f a0)
    (Order) (Charged) xs Lmax
    (fun t => v.visible q a fit cut d bH j room useRow z s low t.1 t.2 hc clock lg wide) hr
    (v.noRank q bH j (g0:=g0) low clock)
  rw [Ribbon.streamEq] at e
  exact e
#print axioms noRank
#print axioms doLayers
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.swift (w:=w) (g0:=g0) v q bH j low rad s pidx d back
local notation "Run" => v.layerBox q a fit cut d bH j room useRow z s low rad
local notation "Act" => v.layerSum q a fit cut d bH
local notation "ActAt" => v.layerAt q a fit cut d
local notation "Cov" => v.ranked q bH j
local notation "DRun" => (Run) back
local notation "DAct" => (Act) back
local notation "RB" => v.ranked q bH j
variable (hb : 0<bH) (hd : rad=0 ∨ 2≤rad) (hc : s.c=v.half)
variable (xs : List (Command q)) (J : Nat) (rate : Nat → Nat)
local notation "BX" => v.tapeBox q a fit cut d bH j room useRow z s low rad
local notation "AX" => v.tapeAction q a fit cut d bH j low rad
local notation "VOL" => J*(Whole)*rate w
open Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
variable (clock : Nat)
local notation "Rad" => usedRadius bH j clock
local notation "Mask" => realCut bH j clock
local notation "G" => v.allGrade q (w:=w) low bH j
local notation "Cut" => CutAt.T (K:=K) (Mask) (G)
local notation "Total" => v.resident q (w:=w) bH j low (Rad)
local notation "BV" => v.layerBox q a fit cut d bH j room useRow z s low (Rad)
local notation "Obs" => v.readView q bH j (w:=w) low (Rad) (2*g0)
variable (lg : 484 ≤ 2^bH) (wide : Series.density j ^ 7 ≤ 2^bH)
variable (inverse : Bool) (ptr : Nat → Nat) (Lmax : Nat)
local notation "Order" => fun t : Command q => (BV) (Prod.fst t) (Prod.snd t)
local notation "Charged" => fun t : Command q => (Cut) * ((Act) (Prod.fst t) (Prod.snd t)) * (Cut)
local notation "Shader" => Ribbon.chain inverse ptr (Order) xs Lmax
local notation "US" => v.unitScans q a fit cut d bH j room useRow z s low (Rad)
theorem freeEmpty (u : (Total)=0) (b : Command q) :
    ((Order) b).fee=0 ∧ ((Order) b).cost J rate=0 := by
  have no : ¬0<Route.size (AL) (v.retained low bH j (Rad)) := by
    intro h
    have l : 0<(Total) := Nat.mul_pos (RR).pos (Nat.mul_pos (All).pos h)
    exact Nat.ne_of_gt l u
  have e := v.layerPrice q a fit cut d bH j room useRow z s low (Rad) b.1 b.2 J rate
  constructor
  · rw [e.1]
    rcases b with ⟨m,x⟩
    rcases totalOrder q x with ⟨pidx,rfl⟩|⟨t,rfl⟩
    · simp only [unitScans,onPatch]
      unfold Stamp.swift;erw [dite_eq_right no];rfl
    simp only [unitScans,onTick,frontTick,backTick,dite_eq_right no,ite_self]
    exact Nat.mul_zero _
  rw [e.2]
  unfold resident at u
  rw [u,Nat.mul_zero,Nat.zero_mul,Nat.mul_zero]

theorem doPrice (p : Nat) :
    Port.bill (Port.scans 1) ((Shader) p).rows =
      Lmax*((xs.map (US)).sum+xs.length*(3*(Total))) ∧
    Port.bill (Port.price J rate) ((Shader) p).rows =
      Lmax*((xs.map (childUnits q)).sum*(J*(Total)*rate w)) := by
  have t := Ribbon.chainPrice inverse ptr (Order) xs Lmax J rate p
    (v.freeEmpty q a fit cut d bH j room useRow z s low J rate clock)
  have u := v.tapePrice q a fit cut d bH j room useRow z s low (Rad) xs J rate
  have exactFee : (xs.map (fun i => ((Order) i).fee)).sum = (xs.map (US)).sum := by
    rw [←u.1,tapeBox,Port.Box.chain_fee,List.map_map];rfl
  have exactCost : (xs.map (fun i => ((Order) i).cost J rate)).sum =
      (xs.map (childUnits q)).sum*(J*(Total)*rate w) := by
    rw [show v.resident q (w:=w) bH j low (Rad) = (RR).size*((All).size*Route.size (AL) (v.retained low bH j (Rad))) from rfl,←u.2]
    unfold tapeBox
    clear t u exactFee
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [List.map_cons,List.sum_cons,List.map_cons,Port.Box.chain,Port.Box.serial_cost,ih]
  rw [exactFee,exactCost] at t
  exact t
#print axioms doPrice
end EntryClock.Instance

namespace EntryClock.Instance.Ribbon
open Graph Lean.Grind
variable {A : Type} [Ring A] (link : Nat → A)
def direct (d : Nat) (u : Nat → A) : Nat → A :=
  (List.finRange d).foldl (fun y (i : Fin d) => Slices.push (link i) 0 y) u
def inverse (d : Nat) (u : Nat → A) : Nat → A :=
  (List.finRange d).reverse.foldl (fun y (i : Fin d) => Slices.pull (link i) y) u

theorem passEq (m : A) (d : Nat) (u : Nat → A) :
    direct link d (fun i => m * inverse link d u i)=Slices.applyLayers m link d u := by
  induction d generalizing u with
  | zero => rfl
  | succ d ih =>
    rw [Slices.applyLayers,←ih]
    simp only [direct,inverse,List.finRange_succ_last,List.foldl_append,List.foldl_map,
      List.reverse_append,List.reverse_singleton,List.foldl_cons,List.foldl_nil,←List.map_reverse]
    rfl
#print axioms passEq
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.code (w:=w) v q bH pidx d back (hs) j low rad (2*g0) g0
local notation "Run" => v.layerBox q a fit cut d bH j room useRow z s low rad
local notation "Act" => v.layerSum q a fit cut d bH
local notation "ActAt" => v.layerAt q a fit cut d
local notation "Cov" => v.ranked q bH j
local notation "DRun" => (Run) back
local notation "DAct" => (Act) back
local notation "RB" => v.ranked q bH j
variable (hb : 0<bH) (hd : rad=0 ∨ 2≤rad) (hc : s.c=v.half)
variable (xs : List (Command q)) (J : Nat) (rate : Nat → Nat)
local notation "BX" => v.tapeBox q a fit cut d bH j room useRow z s low rad
local notation "AX" => v.tapeAction q a fit cut d bH j low rad
local notation "VOL" => J*(Whole)*rate w
open Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
variable (clock : Nat)
local notation "Rad" => usedRadius bH j clock
local notation "Mask" => realCut bH j clock
local notation "G" => v.allGrade q (w:=w) low bH j
local notation "Cut" => CutAt.T (K:=K) (Mask) (G)
local notation "Total" => v.resident q (w:=w) bH j low (Rad)
local notation "BV" => v.layerBox q a fit cut d bH j room useRow z s low (Rad)
local notation "Obs" => v.readView q bH j (w:=w) low (Rad) (2*g0)
variable (lg : 484 ≤ 2^bH) (wide : Series.density j ^ 7 ≤ 2^bH)
variable (inverse : Bool) (ptr : Nat → Nat) (Lmax : Nat)
local notation "Order" => fun t : Command q => (BV) (Prod.fst t) (Prod.snd t)
local notation "Charged" => fun t : Command q => (Cut) * ((Act) (Prod.fst t) (Fin.val (Prod.snd t))) * (Cut)
local notation "Shader" => Ribbon.chain inverse ptr (Order) xs Lmax
local notation "US" => v.unitScans q a fit cut d bH j room useRow z s low (Rad)
def direction (q : PhaseClock.Plan) (back inverse : Bool) :=
  if inverse then (orderedPass q back).reverse else orderedPass q back

def ribbonCode (p : Nat) := Ribbon.chain inverse ptr (Order) (direction q back inverse) Lmax p
def chargedLink (i : Nat) := (Cut) * ((Act) back i) * (Cut)
local notation "RC" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock inverse ptr Lmax
local notation "CL" => v.chargedLink q a fit cut d bH j low back clock

include lg wide hc in
theorem ribbonRead (r : Ribbon.Frame K) (a0 : Nat → Op K (X))
    (hr : Ribbon.live (Obs) r ptr (Ribbon.exhibit f a0) Lmax) :
    let out := (RC) r.p
    Port.Good g0 (2^(2*g0)) out.rows r.p r.s ∧
    Ribbon.live (Obs) (Ribbon.move s.c r out.rows) out.ptr
      (Ribbon.exhibit f (if inverse then Ribbon.inverse (CL) (Shared.count q) a0
        else Ribbon.direct (CL) (Shared.count q) a0)) Lmax := by
  have e := v.doLayers q a fit cut d bH j room useRow z s f low hc (direction q back inverse)
    clock lg wide inverse ptr Lmax r a0 hr
  unfold ribbonCode
  cases inverse <;>
    simp only [direction,orderedPass,Bool.false_eq_true,ite_false,ite_true,
      Ribbon.shift,←List.map_reverse,List.foldl_map,Ribbon.inverse,Ribbon.direct,chargedLink] at e ⊢ <;>
    exact e
#print axioms ribbonRead
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.code (w:=w) v q bH pidx d back (hs) j low rad (2*g0) g0
local notation "Run" => v.layerBox q a fit cut d bH j room useRow z s low rad
local notation "Act" => v.layerSum q a fit cut d bH
local notation "ActAt" => v.layerAt q a fit cut d
local notation "Cov" => v.ranked q bH j
local notation "DRun" => (Run) back
local notation "DAct" => (Act) back
local notation "RB" => v.ranked q bH j
variable (hb : 0<bH) (hd : rad=0 ∨ 2≤rad) (hc : s.c=v.half)
variable (xs : List (Command q)) (J : Nat) (rate : Nat → Nat)
local notation "BX" => v.tapeBox q a fit cut d bH j room useRow z s low rad
local notation "AX" => v.tapeAction q a fit cut d bH j low rad
local notation "VOL" => J*(Whole)*rate w
open Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
variable (clock : Nat)
local notation "Rad" => usedRadius bH j clock
local notation "Mask" => realCut bH j clock
local notation "G" => v.allGrade q (w:=w) low bH j
local notation "Cut" => CutAt.T (K:=K) (Mask) (G)
local notation "Total" => v.resident q (w:=w) bH j low (Rad)
local notation "BV" => v.layerBox q a fit cut d bH j room useRow z s low (Rad)
local notation "Obs" => v.readView q bH j (w:=w) low (Rad) (2*g0)
variable (lg : 484 ≤ 2^bH) (wide : Series.density j ^ 7 ≤ 2^bH)
variable (inverse : Bool) (ptr : Nat → Nat) (Lmax : Nat)
local notation "Order" => fun t : Command q => (BV) (Prod.fst t) (Prod.snd t)
local notation "Charged" => fun t : Command q => (Cut) * ((Act) (Prod.fst t) (Fin.val (Prod.snd t))) * (Cut)
local notation "Shader" => Ribbon.chain inverse ptr (Order) xs Lmax
local notation "US" => v.unitScans q a fit cut d bH j room useRow z s low (Rad)
local notation "RC" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock inverse ptr Lmax
local notation "CL" => v.chargedLink q a fit cut d bH j low back clock

local notation "TF" => v.trackFee q a fit cut d bH j room useRow z s low (Rad) back
theorem ribbonPrice (p : Nat) :
    Port.bill (Port.scans 1) ((RC) p).rows =
      Lmax*((TF)+Shared.count q*(3*(Total))) ∧
    Port.bill (Port.price J rate) ((RC) p).rows =
      Lmax*(Shared.ticks q*(if back then 32 else 272)*(J*(Total)*rate w)) := by
  have e := v.doPrice q a fit cut d bH j room useRow z s low (direction q back inverse)
    J rate clock inverse ptr Lmax p
  have len : (orderedPass q back).length=Shared.count q := by
    rw [orderedPass,List.length_map,List.length_finRange]
  have x := v.passScans q a fit cut d bH j room useRow z s low (Rad) back
  cases inverse <;>
    simp only [ribbonCode,direction,Bool.false_eq_true,ite_false,ite_true,List.map_reverse,
      List.sum_reverse,List.length_reverse,len,x,passUnits] at e ⊢ <;> exact e
#print axioms ribbonPrice
end EntryClock.Instance

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable (c : K) (D : View K X m) (B : Port.Box K k m g) (b : Bool) (r : Frame K)
variable {i j : Nat} {u v : FamilyT K X} (pos : 0<m)
variable (A : Op K X)

variable (src : Nat → Nat) (F : Nat → FamilyT K X)
def stable := ∀ {u v : Port.Bank K} {f}, D.rep u f → (∀ h d i, i<m → u h d i = v h d i) → D.rep v f
def each (p : Nat) : Nat → Batch K
  | 0 => ⟨B.place p (src 0),Port.put src 0 (B.dest p (src 0))⟩
  | i+1 =>
    let z := each p i
    let p' := p+z.rows.length
    ⟨z.rows++B.place p' (src (i+1)),Port.put z.ptr (i+1) (B.dest p' (src (i+1)))⟩
local notation "To" => each B src r.p
theorem point (st : stable D) (emb : embeds c D B A) (h : holds D r i u) :
    Good g (2^k) (B.place r.p i) r.p r.s ∧
    holds D (move c r (B.place r.p i)) (B.dest r.p i) (fun l => A.app (u l)) := by
  have a := B.place_ok h.1 h.2.1
  exact ⟨a.1,B.dest_le h.1,a.2,st (emb _ _ h.2.2) (fun l d j hj =>
    (B.place_eval c h.1 r.data l d j hj).symm)⟩

theorem eachAction (st : stable D) (emb : embeds c D B A) (N : Nat) (h : live D r src F N) :
    let z := (To) N
    Good g (2^k) z.rows r.p r.s ∧
      live D (move c r z.rows) z.ptr (fun i l => A.app (F i l)) N := by
  induction N with
  | zero =>
    have e := point c D B r A st emb (h 0 (Nat.le_refl _))
    refine ⟨e.1,?_⟩
    intro j hj;obtain rfl := Nat.eq_zero_of_le_zero hj
    exact e.2
  | succ i ih =>
    have e := ih (fun j hj => h j (by omega))
    let z := (To) i
    let q := move c r z.rows
    have u := point c D B q A st emb (oldH c D r (h (i+1) (Nat.le_refl _)) z.rows)
    refine ⟨append_good e.1 u.1,?_⟩
    intro j hj
    simp only [each,compose]
    by_cases v : j=i+1
    · subst j;rw [Port.put,ite_eq_left rfl];exact u.2
    rw [Port.put,ite_eq_right v]
    exact oldH c D q (e.2 j (by omega)) _

omit [CommRing K] in
theorem eachPrice (J : Nat) (rate : Nat → Nat) (p N : Nat) :
    bill (scans 1) (each B src p N).rows = (N+1)*B.fee ∧
    bill (price J rate) (each B src p N).rows = (N+1)*B.cost J rate := by
  induction N with
  | zero => simp [each,place_fee,place_cost]
  | succ i ih => simp only [each,append_fee,place_fee,place_cost,ih,Nat.succ_mul,and_self]
#print axioms eachAction
#print axioms eachPrice
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable {c : K} {D : View K X m} {J N : Nat} {rate : Nat → Nat}
abbrev Run (K : Type) := (Nat → Nat) → Nat → Batch K
abbrev Seq (K X : Type) [CommRing K] := Nat → Op K X
def runs (c : K) (D : View K X m) (g k N : Nat) (W : Run K)
    (F : Seq K X → Seq K X) :=
  ∀ (r : Frame K) (x : FamilyT K X) (src : Nat → Nat) (a : Seq K X),
    live D r src (exhibit x a) N →
    let u := W src r.p
    Good g (2^k) u.rows r.p r.s ∧
      live D (move c r u.rows) u.ptr (exhibit x (F a)) N
def spends (J : Nat) (rate : Nat → Nat) (W : Run K) (s b : Nat) :=
  ∀ (src : Nat → Nat) (p : Nat), bill (scans 1) (W src p).rows=s ∧
    bill (price J rate) (W src p).rows=b
variable {W U : Run K} {F G : Seq K X → Seq K X} {s u b v : Nat}
def after (W U : Run K) : Run K :=
  fun src p =>
    let w := W src p
    let u := U w.ptr (p+w.rows.length)
    ⟨w.rows++u.rows,u.ptr⟩
theorem runs.thenDo (h : runs c D g k N W F) (j : runs c D g k N U G) :
    runs c D g k N (after W U) (fun a => G (F a)) := by
  intro r x src a ok
  have l := h r x src a ok
  have y := j _ _ _ _ l.2
  simp only [after,compose]
  exact ⟨append_good l.1 y.1,y.2⟩

omit [CommRing K] in
theorem spends.thenDo (h : spends J rate W s b) (j : spends J rate U u v) :
    spends J rate (after W U) (s+u) (b+v) := by
  intro src p
  simp only [after,append_fee,(h _ _).1,(h _ _).2,(j _ _).1,(j _ _).2,and_self]

variable (B : Port.Box K k m g) (A : Op K X)
def pointwise (N : Nat) : Run K := fun src p => each B src p N

theorem pointwiseRuns (st : stable D) (he : embeds c D B A) :
    runs c D g k N (pointwise B N) (fun a i => A*a i) := by
  intro r x src a ok
  exact eachAction c D B r A src (exhibit x a) st he N ok

omit [CommRing K] in
theorem pointwisePrice (J : Nat) (rate : Nat → Nat) (N : Nat) :
    spends J rate (pointwise B N) ((N+1)*B.fee) ((N+1)*B.cost J rate) :=
  fun src p => eachPrice B src J rate p N

#print axioms runs.thenDo
#print axioms pointwiseRuns
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable {c : K} {D : View K X m} {J N : Nat} {rate : Nat → Nat}
variable {W U : Run K} {F G : Seq K X → Seq K X} {s u b v : Nat}
variable (left right : Nat → Nat) (pos : 0<m)
local notation "Minus" => augment (Port.Box.skip (K:=K) (k:=0) (g:=0)) true pos
def subtract (K : Type) [CommRing K] (p : Nat) : Nat → Batch K
  | 0 => ⟨augment (Port.Box.skip (K:=K) (k:=0) (g:=0)) true pos p (left 0) (right 0),
           Port.put left 0 (p+1)⟩
  | i+1 =>
    let z := subtract K p i
    let q := p+z.rows.length
    ⟨z.rows++augment (Port.Box.skip (K:=K) (k:=0) (g:=0)) true pos q (left (i+1)) (right (i+1)),
      Port.put z.ptr (i+1) (q+1)⟩
variable (r : Frame K) (x : FamilyT K X) (a d : Seq K X)
theorem subAction (h : live D r left (exhibit x a) N) (j : live D r right (exhibit x d) N) :
    let z := subtract left right pos K r.p N
    Good g (2^k) z.rows r.p r.s ∧ live D (move c r z.rows) z.ptr (exhibit x (fun i => a i-d i)) N := by
  have t : embeds c D (Port.Box.skip (k:=k) (g:=g)) 1 := by
    intro f u h
    have a : (fun l => (1 : Op K X).app (f l))=f := by funext i y;rw [Op.one_apply]
    rw [a];exact h
  have one (q : Frame K) (i : Nat) (l : holds D q (left i) (exhibit x a i))
      (u : holds D q (right i) (exhibit x d i)) :
      let w := (Minus) q.p (left i) (right i)
      Good g (2^k) w q.p q.s ∧ holds D (move c q w) (q.p+1) (exhibit x (fun i => a i-d i) i) := by
    have e : step true (1 : Op K X) (exhibit x a i) (exhibit x d i)=exhibit x (fun i => a i-d i) i := by
      funext j y
      simp only [step,ite_true,exhibit,Op.sub_apply,Op.one_apply];grind
    rw [←e]
    exact ⟨augmentGood D (Port.Box.skip (k:=k) (g:=g)) true q pos l u,
      augmentRead c D _ true q pos 1 t l u⟩
  induction N with
  | zero =>
    have e := one r 0 (h 0 (by omega)) (j 0 (by omega))
    refine ⟨e.1,?_⟩
    intro i hi;obtain rfl := Nat.eq_zero_of_le_zero hi;exact e.2
  | succ i ih =>
    let z := subtract left right pos K r.p i
    have e := ih (fun v hv => h v (by omega)) (fun v hv => j v (by omega))
    have y := one _ (i+1) (oldH c D r (h _ (Nat.le_refl _)) z.rows)
      (oldH c D r (j _ (Nat.le_refl _)) z.rows)
    refine ⟨append_good e.1 y.1,?_⟩
    intro t ht
    simp only [subtract,compose]
    by_cases le : t=i+1
    · subst t;rw [Port.put,ite_eq_left rfl];exact y.2
    rw [Port.put,ite_eq_right le]
    exact oldH c D _ (e.2 t (by omega)) _
#print axioms subAction
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable {c : K} {D : View K X m} {J N : Nat} {rate : Nat → Nat}
variable {W U : Run K} {F G : Seq K X → Seq K X} {s u b v : Nat}

def minus (m N : Nat) (W U : Run K) : Run K := fun src p =>
  let w := W src p
  let u := U src (p+w.rows.length)
  let p' := p+w.rows.length+u.rows.length
  let res := if pos : 0<m then subtract w.ptr u.ptr pos K p' N
             else (⟨[],w.ptr⟩ : Batch K)
  ⟨w.rows++(u.rows++res.rows),res.ptr⟩
theorem runs.minusPair (h : runs c D g k N W F) (j : runs c D g k N U G)
    (empty : m=0 → ∀ y f, D.rep y f) :
    runs c D g k N (minus m N W U) (fun a i => F a i-G a i) := by
  intro r x src a ok
  let w := W src r.p
  let r1 := move c r w.rows
  let u := U src r1.p
  let r2 := move c r1 u.rows
  have l := h r x src a ok
  have y := j r1 x src a (fun i hi => oldH c D r (ok i hi) w.rows)
  have z : live D r2 w.ptr (exhibit x (F a)) N :=
    fun i hi => oldH c D r1 (l.2 i hi) u.rows
  simp only [minus,compose]
  split
  · next pos =>
    have f := subAction (g:=g) (k:=k) (c:=c) (D:=D) w.ptr u.ptr pos r2 x (F a) (G a) z y.2
    exact ⟨append_good l.1 (append_good y.1 f.1),f.2⟩
  · next no =>
    refine ⟨append_good l.1 (append_good y.1 trivial),?_⟩
    intro i hi
    exact ⟨(z i hi).1,(z i hi).2.1,empty (Nat.eq_zero_of_not_pos no) _ _⟩

theorem subPrice (left right : Nat → Nat) (pos : 0<m) (p N J : Nat) (rate : Nat → Nat) :
    bill (scans 1) (subtract left right pos K p N).rows=(N+1)*(3*m) ∧
    bill (price J rate) (subtract left right pos K p N).rows=0 := by
  have e := augmentCost (Port.Box.skip (K:=K) (g:=0) (k:=0)) true pos J rate
  induction N with
  | zero =>
    simp only [subtract,(e _ _ _).1,(e _ _ _).2]
    change 0+3*m=(0+1)*(3*m) ∧ (0:Nat)=0
    omega
  | succ i ih =>
    simp only [subtract,append_fee,(e _ _ _).1,(e _ _ _).2,ih]
    change _+(0+3*m)=_ ∧ 0+0=0
    rw [Nat.succ_mul (i+1)];omega

theorem spends.minusPair (h : spends J rate W s b) (j : spends J rate U u v) :
    spends J rate (minus m N W U) (s+(u+(N+1)*(3*m))) (b+(v+0)) := by
  intro src p
  simp only [minus,append_fee,(h _ _).1,(h _ _).2,(j _ _).1,(j _ _).2]
  split
  · next pos =>
    rw [(subPrice (K:=K) _ _ pos _ _ J rate).1,(subPrice (K:=K) _ _ pos _ _ _ _).2];trivial
  · next no => simp [bill,Nat.eq_zero_of_not_pos no]
#print axioms runs.minusPair
#print axioms spends.minusPair
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable {c : K} {D : View K X m} {J N : Nat} {rate : Nat → Nat}
variable {W U : Run K} {F G : Seq K X → Seq K X} {s u b v : Nat}


variable (L : Nat) (link : Nat → Op K X) (M E : Op K X)
def bracket (m N : Nat) (inv start dir stop : Run K) : Run K :=
  let core := after (after inv start) dir
  minus m N (after core stop) (after stop core)
theorem bracketAction {start stop : Run K}
    (hin : runs c D g k N W (inverse link L))
    (hm : runs c D g k N start (fun a i => M*a i))
    (hout : runs c D g k N U (direct link L))
    (he : runs c D g k N stop (fun a i => E*a i))
    (empty : m=0 → ∀ y f, D.rep y f) :
    runs c D g k N (bracket m N W start U stop) (Slices.bracket M link L E) := by
  have core := (hin.thenDo hm).thenDo hout
  have main : runs c D g k N (after (after W start) U) (Slices.applyLayers M link L) := by
    simpa only [passEq] using core
  exact (main.thenDo he).minusPair (he.thenDo main) empty

theorem bracketPrice {start stop : Run K} {a e l d : Nat}
    (hin : spends J rate W s b)
    (hm : spends J rate start a l)
    (hout : spends J rate U u v)
    (he : spends J rate stop e d) :
    spends J rate (bracket m N W start U stop)
      (2*(s+u+a+e)+(N+1)*(3*m)) (2*(b+v+l+d)) := by
  have core := (hin.thenDo hm).thenDo hout
  have w := (core.thenDo he).minusPair (m:=m) (N:=N) (he.thenDo core)
  rw [show s+a+u+e+(e+(s+a+u)+(N+1)*(3*m))=2*(s+u+a+e)+(N+1)*(3*m) by omega,
      show b+l+v+d+(d+(b+l+v)+0)=2*(b+v+l+d) by omega] at w
  exact w
#print axioms bracketAction
#print axioms bracketPrice
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.code (w:=w) v q bH pidx d back (hs) j low rad (2*g0) g0
local notation "Run" => v.layerBox q a fit cut d bH j room useRow z s low rad
local notation "Act" => v.layerSum q a fit cut d bH
local notation "ActAt" => v.layerAt q a fit cut d
local notation "Cov" => v.ranked q bH j
local notation "DRun" => (Run) back
local notation "DAct" => (Act) back
local notation "RB" => v.ranked q bH j
variable (hb : 0<bH) (hd : rad=0 ∨ 2≤rad) (hc : s.c=v.half)
variable (xs : List (Command q)) (J : Nat) (rate : Nat → Nat)
local notation "BX" => v.tapeBox q a fit cut d bH j room useRow z s low rad
local notation "AX" => v.tapeAction q a fit cut d bH j low rad
local notation "VOL" => J*(Whole)*rate w
open Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
variable (clock : Nat)
local notation "Rad" => usedRadius bH j clock
local notation "Mask" => realCut bH j clock
local notation "G" => v.allGrade q (w:=w) low bH j
local notation "Cut" => CutAt.T (K:=K) (Mask) (G)
local notation "Total" => v.resident q (w:=w) bH j low (Rad)
local notation "BV" => v.layerBox q a fit cut d bH j room useRow z s low (Rad)
local notation "Obs" => v.readView q bH j (w:=w) low (Rad) (2*g0)
variable (lg : 484 ≤ 2^bH) (wide : Series.density j ^ 7 ≤ 2^bH)
variable (inverse : Bool) (ptr : Nat → Nat) (Lmax : Nat)
local notation "Order" => fun t : Command q => (BV) (Prod.fst t) (Prod.snd t)
local notation "Charged" => fun t : Command q => (Cut) * ((Act) (Prod.fst t) (Fin.val (Prod.snd t))) * (Cut)
local notation "Shader" => Ribbon.chain inverse ptr (Order) xs Lmax
local notation "US" => v.unitScans q a fit cut d bH j room useRow z s low (Rad)
local notation "RC" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock inverse ptr Lmax
local notation "CL" => v.chargedLink q a fit cut d bH j low back clock
local notation "Rib" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock
variable (start stop : Port.Box K (2*g0) (v.resident q (w:=w) bH j low (usedRadius bH j clock)) g0)
variable (M0 E0 : Op K ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)))

theorem readStable : Ribbon.stable (Obs) := by
  intro y z f h he b p hp x ok hx l n hn
  have hi := Port.below ((RR).rank b).isLt
      (Port.below ((All).rank p).isLt (Route.below (AL) ok hx))
  exact (he l n _ hi).symm.trans (h b p hp x ok hx l n hn)

def arm : Ribbon.Run K :=
  Ribbon.bracket (Total) Lmax (fun ptr => (Rib) true ptr Lmax)
    (Ribbon.pointwise start Lmax) (fun ptr => (Rib) false ptr Lmax)
    (Ribbon.pointwise stop Lmax)
local notation "Arm" => v.arm q a fit cut d bH j room useRow z s low back clock Lmax start stop
include hc lg wide in
theorem armRuns (st : Ribbon.embeds s.c (Obs) start M0) (en : Ribbon.embeds s.c (Obs) stop E0) :
    Ribbon.runs s.c (Obs) g0 (2*g0) Lmax (Arm) (Slices.bracket M0 (CL) (Shared.count q) E0) := by
  have stable : Ribbon.stable (Obs) := v.readStable q (w:=w) (g0:=g0) bH j low clock
  refine Ribbon.bracketAction (Shared.count q) (CL) M0 E0 ?_
    (Ribbon.pointwiseRuns start M0 stable st) ?_ (Ribbon.pointwiseRuns stop E0 stable en)
    (v.noRank q bH j low clock)
  · intro r f ptr a0 hr
    exact v.ribbonRead q a fit cut d bH j room useRow z s f low back hc clock lg wide true ptr Lmax r a0 hr
  intro r f ptr a0 hr
  exact v.ribbonRead q a fit cut d bH j room useRow z s f low back hc clock lg wide false ptr Lmax r a0 hr
#print axioms armRuns
local notation "TF" => v.trackFee q a fit cut d bH j room useRow z s low (Rad) back
theorem armPrice :
    let scans := Lmax*((TF)+Shared.count q*(3*(Total)))
    let charge := Lmax*(Shared.ticks q*(if back then 32 else 272)*(J*(Total)*rate w))
    Ribbon.spends J rate (Arm)
      (2*(scans+scans+(Lmax+1)*start.fee+(Lmax+1)*stop.fee)+(Lmax+1)*(3*(Total)))
      (2*(charge+charge+(Lmax+1)*start.cost J rate+(Lmax+1)*stop.cost J rate)) := by
  exact Ribbon.bracketPrice
    (fun ptr p => v.ribbonPrice q a fit cut d bH j room useRow z s low back J rate clock true ptr Lmax p)
    (Ribbon.pointwisePrice start J rate Lmax)
    (fun ptr p => v.ribbonPrice q a fit cut d bH j room useRow z s low back J rate clock false ptr Lmax p)
    (Ribbon.pointwisePrice stop J rate Lmax)
#print axioms armPrice
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Signed PhaseClock KeySpace KeySpace.Contact Shared Private
open Graph.Signed.Stationary Graph.Signed.Stationary.Grid Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K)
   (q : PhaseClock.Plan) (low : Nat → Bool) (h j : Nat) {w : Nat}
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "D" => v.allGrade q (w:=w) low h j
local notation "B" => Family.radius h j

def windowCut (h j m t : Nat) : CutAt :=
  let a := Family.radius h j
  ⟨2^h-a,2^h+a,m,t,decide (t<2*a+m)⟩

def radiusAt (h j m t : Nat) := (windowCut h j m t).depth (Family.radius h j)

theorem fullRadius (m t : Nat) (u : t < 2*(B)+m) : radiusAt h j m t = 0 := by
  simp only [radiusAt,windowCut,CutAt.depth,decide_eq_true_eq,ite_eq_left u]

theorem paidRadius (m i : Nat) : radiusAt h j m (2*(B)+m+i) = (B)+i := by
  simp only [radiusAt,windowCut,CutAt.depth,decide_eq_true_eq]
  split <;> omega

variable (lg : 484 ≤ 2^h) (wide : Series.density j ^ 7 ≤ 2^h)
include lg wide in
theorem pricedWindow (m t : Nat) (f : (X) → K) :
    (radiusAt h j m t=0 ∨ 2 ≤ radiusAt h j m t) ∧
    ((windowCut h j m t).T (D)).app f = v.admitted q h low j (radiusAt h j m t) f := by
  have hs := cutoffSize h j lg wide
  constructor
  · by_cases e : t<2*(B)+m
    · exact Or.inl (fullRadius h j m t e)
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt e)
      rw [paidRadius]
      omega
  · exact v.appliedMask q low h j (B) _ (Nat.sub_add_cancel hs.2.1) rfl _

#print axioms pricedWindow
end EntryClock.Instance

namespace EntryClock.Instance.Mid
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock KeySpace KeySpace.Contact Shared Private
open Patch.Clock Patch.Clock.Record Chirp
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan)
    {w g : Nat} (fit : w ≤ g) (i : Nat) (r : Book K q w)

theorem number {X : Type} (t m : Nat) (x : X → K) (y : X) :
    (Threshold.u (Op K X) t m).app x y = Threshold.u K t m * x y := by
  induction m generalizing t with
  | zero => cases t <;> simp only [Threshold.u,Op.one_apply,Op.zero_apply,one_mul,zero_mul]
  | succ m ih =>
    cases t with
    | zero => rw [Threshold.u,Threshold.u,Op.zero_apply,zero_mul]
    | succ t =>
      rw [Threshold.u,Threshold.u,Op.sub_apply,ih,ih]
      grind

theorem tariff {X : Type} (t : Nat) (ns : List Nat) (x : X → K) (y : X) :
    (invoice (Op K X) t ns).app x y = invoice K t ns * x y := by
  induction ns with
  | nil => rw [invoice,invoice,Op.one_apply,one_mul]
  | cons n ns ih =>
    rw [invoice,invoice]
    split
    · exact ih
    · rw [Op.mul_apply,number,ih,mul_assoc]

theorem coefficient {X : Type} (z : Deck q) (x : X → K) (y : X) :
    (z.scale (Op K X)).app x y = z.scale K * x y := by
  unfold Deck.scale
  dsimp only
  split
  · rw [Op.one_apply,one_mul]
  · rw [Op.neg_apply,Op.mul_apply,tariff,number,Ring.neg_mul,mul_assoc]
#print axioms coefficient
end EntryClock.Instance.Mid

namespace EntryClock.Instance.Mid
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock KeySpace KeySpace.Contact Shared Private
open Patch.Clock Patch.Clock.Record Chirp
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan)
    {w g : Nat} (fit : w ≤ g) (i : Nat) (r : Book K q w)

local notation "T" => Shared.ticks q
local notation "leaf" => 2^(2*v.b+64*v.m)
local notation "part" => rebook q r (v.decoderJob q fit i)
local notation "px" => AllKeys w
variable (t : Fin (Shared.ticks q)) (p : AllKeys w) (room : w*((i+1)*2^(2*v.b+64*v.m)) ≤ g)

def entry (g : Nat) (p : AllKeys w) (t : Fin (Shared.ticks q)) :
    K × Nat :=
  let u := (readData q t (r.vertex (Shared.tick q t)).2).1
  if u.isSome then (-1, place g (origin v.m v.b w i (u.getD 0 % (leaf))) w (p t 0).val)
  else (1,0)

local notation "E" => entry v q i r g p

theorem restored (s : Nat) : replace p s (p s) = p := by
  funext k; unfold replace;split <;> grind

theorem clock (x : px × Nat → K) (n : Nat) :
    (bankAt t ((part).piece t).m).app x (p,n) =
      ((E) t).1 * x (p,n ^^^ ((E) t).2) := by
  simp only [bankAt,rebook,decoderJob,backRead,rearValue,Tick.m,entry]
  split
  · simp only [Op.neg_apply,Dk,KeySpace.row,id_eq,restored,one_mul,Ring.neg_mul]
  · simp only [Op.one_apply,restored,Nat.xor_zero,one_mul]
include room in
theorem safe : ((E) t).2 < 2^(2*g) := by
  unfold entry
  dsimp only
  split
  · exact AuxProof.placed (v.newRoom i room _) (p t 0).isLt
  · exact Nat.pow_pos (by decide)
#print axioms clock
#print axioms safe
end EntryClock.Instance.Mid

namespace EntryClock.Instance.Mid
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock KeySpace KeySpace.Contact Shared Private
open Patch.Clock Patch.Clock.Record Chirp
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan)
    {w g : Nat} (fit : w ≤ g) (i : Nat) (r : Book K q w)

local notation "T" => Shared.ticks q
local notation "leaf" => 2^(2*v.b+64*v.m)
local notation "part" => rebook q r (v.decoderJob q fit i)
local notation "px" => AllKeys w
variable (t : Fin (Shared.ticks q)) (p : AllKeys w) (room : w*((i+1)*2^(2*v.b+64*v.m)) ≤ g)


local notation "E" => entry v q i r g p

def fold (g : Nat) (p : AllKeys w) : Nat → K × Nat
  | 0 => (1,0)
  | n+1 =>
    let u := fold g p n
    if h : n<Shared.ticks q then
      let z := entry v q i r g p ⟨n,h⟩
      (z.1*u.1,z.2 ^^^ u.2)
    else u
local notation "acc" => fold v q i r g p

theorem whole (n : Nat) (x : px × Nat → K) (d : Nat) :
    (product (fun t => bankAt t ((part).piece t).m) n).app x (p,d) =
      ((acc) n).1 * x (p,d ^^^ ((acc) n).2) := by
  induction n generalizing d with
  | zero => simp only [product,Op.one_apply,fold,Nat.xor_zero,one_mul]
  | succ n ih =>
    rw [product,fold]
    dsimp only
    split
    · rename_i h
      rw [Op.mul_apply, clock v q fit i r ⟨n,h⟩,ih]
      dsimp only
      rw [mul_assoc,Nat.xor_assoc]
    · exact ih _

include room in
theorem fits (n : Nat) : ((acc) n).2 < 2^(2*g) := by
  induction n with
  | zero => exact Nat.pow_pos (by decide)
  | succ n ih =>
    rw [fold]
    dsimp only
    split
    · exact Nat.xor_lt_two_pow (safe v q i r _ p room) ih
    · exact ih

theorem block (x : px × Nat → K) (d : Nat) :
    (v.perBlock q fit i r Piece.m).app x (p,d) =
      ((acc) (T)).1 * x (p,d ^^^ ((acc) (T)).2) := whole v q fit i r p _ x d
#print axioms block
#print axioms fits
end EntryClock.Instance.Mid

namespace EntryClock.Instance.Mid
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock KeySpace KeySpace.Contact Shared Private
open Patch.Clock Patch.Clock.Record Chirp
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan)
    {w g : Nat} (fit : w ≤ g) (i : Nat) (r : Book K q w)


variable (d : Capped q.D (4*q.b+1)) (z : Deck q)
local notation "W" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "X" => Fin (2^v.bits) × Graph.Signed.Index (Bank q w)
local notation "code" => bookOf q (K:=K) (w:=w) i z (fun _ => 0)
local notation "qty" => Shared.ticks q
variable (p : AllKeys w) (room : w*((i+1)*2^(2*v.b+64*v.m)) ≤ g)

def signal (g : Nat) (i : Nat) (z : Deck q) (m : Bits.Word) (p : AllKeys w) :=
  let row := fold v q i (bookOf q i z (fun _ => 0)) g p (qty)
  (twist (Bits.beforeBit m (pool q)) (z.scale K * row.1),row.2)
theorem inside (bound : w*((i+1)*2^(2*v.b+64*v.m)) ≤ g) (m : Bits.Word) :
    (signal v q g i z m p).2 < 2^(2*g) := fits v q i (code) p bound _
theorem read (f : (X) → K) (x : (X)) :
    let y := signal v q g i z (x.2.1 i) x.2.2.2.2.1
    (v.actionAtRank q (fun _ => 0) fit d i z).app f x =
      y.1*f (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2 ^^^ y.2) := by
  rcases x with ⟨a,b,c,t,p,n⟩
  simp only [actionAtRank,Private.pull,id_eq,atMiddle,Op.mul_apply,Graph.Signed.b,
    Contact.spectator,widen,coefficient,block,signal]
  rw [←mul_assoc]
  change twist (Bits.beforeBit (b i) (pool q)) _ = _
  unfold twist
  split
  · rw [Ring.neg_mul]
  · rfl
#print axioms read
end EntryClock.Instance.Mid

namespace EntryClock.Instance.Mid
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock KeySpace KeySpace.Contact Shared Private
open Patch.Clock Patch.Clock.Record Chirp
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan)
    {w g : Nat} (fit : w ≤ g) (i : Nat) (r : Book K q w)


variable (d : Capped q.D (4*q.b+1)) (z : Deck q)
local notation "W" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "X" => Fin (2^v.bits) × Graph.Signed.Index (Bank q w)
local notation "code" => bookOf q (K:=K) (w:=w) i z (fun _ => 0)
local notation "qty" => Shared.ticks q
variable (p : AllKeys w) (room : w*((i+1)*2^(2*v.b+64*v.m)) ≤ g)

variable (hs : List Nat) {H : Nat} (once : hs.Nodup) (small : ∀ i ∈ hs, i<2^H)
  (size : 64*H ≤ q.D) (wide : w*(2^H*2^(2*v.b+64*v.m)) ≤ g)
local notation "L" => Patch.flags z.frags
local notation "S" => v.selector q (w:=w) z
local notation "M" => v.middleFor q fit d hs
local notation "B" => v.bypassFor (w:=w) q

def gate (g : Nat) (hs : List Nat) (z : Deck q) (m : Nat → Bits.Word) (p : AllKeys w) : K × Nat :=
  if Patch.flags z.frags=0 then (0,0)
  else if q.threshold≤Patch.flags z.frags then
    match hs.find? (fun i => owns i z) with
    | none => (0,0)
    | some i => if guardWord i (visibleDest z) z then signal v q g i z (m i) p else (0,0)
  else (0,0)

include once small size in
theorem narrow (many : q.threshold≤(L)) :
    v.grouped q fit d hs z =
      match hs.find? (fun i => owns i z) with
      | none => 0
      | some j => v.ownerBlock q fit d j z := by
  split
  · rename_i no
    have h := List.find?_eq_none.mp no
    rw [grouped]
    apply Eq.trans _ (Threshold.zeroes hs)
    apply Ghost.sameSum
    intro k hk
    exact ite_eq_right (by have := h k hk;grind)
  · rename_i j e
    have own := List.find?_some e
    have mem := List.mem_of_find?_eq_some e
    exact (v.owned q (fun _ => 0) fit size d z hs once small mem own many 0).1

include small wide in
theorem valid (m : Nat → Bits.Word) :
    (gate v q g hs z m p).2 < 2^(2*g) := by
  have pos : 0 < 2^(2*g) := Nat.pow_pos (by decide)
  unfold gate
  split
  · exact pos
  split
  · split
    · exact pos
    · rename_i t e
      split
      · apply inside
        exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (small t (List.mem_of_find?_eq_some e)))) wide
      · exact pos
  · exact pos
#print axioms narrow
#print axioms valid
end EntryClock.Instance.Mid

namespace EntryClock.Instance.Mid
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock KeySpace KeySpace.Contact Shared Private
open Patch.Clock Patch.Clock.Record Chirp
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan)
    {w g : Nat} (fit : w ≤ g) (i : Nat) (r : Book K q w)


variable (d : Capped q.D (4*q.b+1)) (z : Deck q)
local notation "W" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "X" => Fin (2^v.bits) × Graph.Signed.Index (Bank q w)
local notation "code" => bookOf q (K:=K) (w:=w) i z (fun _ => 0)
local notation "qty" => Shared.ticks q
variable (p : AllKeys w) (room : w*((i+1)*2^(2*v.b+64*v.m)) ≤ g)

variable (hs : List Nat) {H : Nat} (once : hs.Nodup) (small : ∀ i ∈ hs, i<2^H)
  (size : 64*H ≤ q.D) (wide : w*(2^H*2^(2*v.b+64*v.m)) ≤ g)
local notation "L" => Patch.flags z.frags
local notation "S" => v.selector q (w:=w) z
local notation "M" => v.middleFor q fit d hs
local notation "B" => v.bypassFor (w:=w) q

def adjust (x : (X)) (n : Nat) : (X) :=
  (x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2 ^^^ n)
variable (f : (Fin (2^v.bits) × Graph.Signed.Index (Bank q w)) → K)
    (x : Fin (2^v.bits) × Graph.Signed.Index (Bank q w))
local notation "dest" => fromRank q (Prod.fst (Prod.snd (Prod.snd (Prod.snd x))))

def step (g : Nat) (hs : List Nat) (z : Deck q) (f : (X) → K) (x : (X)) :=
  let e := gate v q g hs z x.2.1 x.2.2.2.2.1
  e.1 * f (adjust v q x e.2)

include once small size in
theorem rankedGate :
    ((M) z).app f x =
      if z.data=(dest).data then step v q g hs z f x else 0 := by
  unfold middleFor step
  dsimp only
  unfold gate
  split
  · simp only [Op.zero_apply,zero_mul,ite_self]
  split
  · rename_i many
    rw [narrow v q fit d z hs once small size many]
    split
    · simp only [Op.zero_apply,zero_mul,ite_self]
    · unfold ownerBlock
      split
      · rw [Op.mul_apply,v.oneRank]
        simp only [read,adjust]
      · simp only [Op.zero_apply,zero_mul,ite_self]
  · simp only [Op.zero_apply,zero_mul,ite_self]

theorem deckTerms (a : Deck q → K) :
    Threshold.sum (candidates q) (fun z => if z.data=(dest).data then a z else 0) = a (dest) := by
  refine Eq.trans ?_ (onceDeck q (dest) (a (dest)))
  apply Ghost.sameSum
  intro y _
  split
  · rename_i eq
    exact congrArg a (by cases y;generalize (dest)=z at *;cases z;simp_all)
  · rfl

include once small size in
theorem getMiddle :
    (Threshold.sum (candidates q) (M)).app f x = step v q g hs (dest) f x := by
  rw [Private.sumApp]
  simp only [rankedGate v q fit d _ hs once small size]
  exact deckTerms v q x (fun t => step v q g hs t f x)

theorem getPlain :
    (Threshold.sum (candidates q) (B)).app f x =
      if Patch.flags (dest).frags = 0 then f x else 0 := by
  rw [Private.sumApp]
  refine Eq.trans ?_ (deckTerms v q x (fun t => if Patch.flags t.frags=0 then f x else 0))
  apply Ghost.sameSum
  intro y _
  unfold bypassFor
  split
  · rw [v.oneRank]
  · simp only [Op.zero_apply];split <;> grind
#print axioms getMiddle
#print axioms getPlain
end EntryClock.Instance.Mid

namespace EntryClock.Instance.Mid
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w : Nat}
   (bH : Nat)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "X" => Ranks q × AllKeys w × Control
local notation "T" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
variable {k g0 : Nat} (c : K) (src : Port.Bank K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "Aop" => Graph.Signed.A K (Bank q w)
variable (stage : Nat) (low : Nat → Bool) (rad : Nat)
variable (live : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits))
  (v.retained low bH stage rad))
local notation "G0" => v.retained low bH stage rad
variable (d : Capped q.D (4*q.b+1)) (hs : List Nat)
    (fit : w ≤ g0) (once : hs.Nodup) (small : ∀ i ∈ hs, i<2^bH)
    (size : 64*bH ≤ q.D) (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
local notation "N" => Route.size (AL) (G0)
local notation "Whole" => Codec.size (rankChart q) * (Codec.size (All)*(N))
local notation "M" => v.middleFor q fit d hs
local notation "B" => v.bypassFor (w:=w) q
local notation "Grid" => Codec.pair (rankChart q) (Codec.pair (All) (retain (AL) (G0) live))

def tables (g : Nat) (bypass : Bool) (y : (X)) : K × Nat :=
  let z := fromRank q y.1
  if bypass then ((if Patch.flags z.frags=0 then 1 else 0),0)
  else gate v q g hs z y.2.2.1 y.2.1

variable (bypass : Bool)
local notation "entryAt" => tables (w:=w) v q hs g0 bypass

def rowCode (g : Nat) (bypass : Bool) : Port.Box K (2*g) (Grid).size g where
  rows := [⟨0,(Grid).size,fun i =>
    let a := tables (w:=w) v q hs g bypass ((Grid).read i)
    [⟨0,i,a.1,a.2 % 2^(2*g)⟩],(Grid).pos,Nat.one_dvd _⟩]
  good := by
    refine ⟨⟨.inl rfl,?_⟩,trivial⟩
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    exact ⟨Nat.le_refl _,hx,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  square := rfl
local notation "RC" => rowCode (w:=w) v q bH stage low rad live hs g0 bypass

theorem rowBill (J : Nat) (rate : Nat → Nat) :
    (RC).fee=(Whole)+(Whole) ∧ (RC).cost J rate = 0 := by
  simp only [Port.Box.fee,Port.Box.cost,rowCode,Port.bill,Port.price,Port.scans,ite_true,Port.Row.count,
    List.length_cons,List.length_nil,Port.total_const,Nat.one_mul,Nat.zero_add,Nat.add_zero,Nat.mul_one]
  exact ⟨rfl,trivial⟩

include small room in
theorem bounded (y : X) :
    ((entryAt) y).2 < 2^(2*g0) := by
  unfold tables
  dsimp only
  split
  · exact Nat.pow_pos (by decide)
  · exact valid v q _ _ hs small room _
#print axioms rowBill
#print axioms bounded
end EntryClock.Instance.Mid

namespace EntryClock.Instance.Mid
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w : Nat}
   (bH : Nat)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "X" => Ranks q × AllKeys w × Control
local notation "T" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
variable {k g0 : Nat} (c : K) (src : Port.Bank K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "Aop" => Graph.Signed.A K (Bank q w)
variable (stage : Nat) (low : Nat → Bool) (rad : Nat)
variable (live : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits))
  (v.retained low bH stage rad))
local notation "G0" => v.retained low bH stage rad
variable (d : Capped q.D (4*q.b+1)) (hs : List Nat)
    (fit : w ≤ g0) (once : hs.Nodup) (small : ∀ i ∈ hs, i<2^bH)
    (size : 64*bH ≤ q.D) (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
local notation "N" => Route.size (AL) (G0)
local notation "Whole" => Codec.size (rankChart q) * (Codec.size (All)*(N))
local notation "M" => v.middleFor q fit d hs
local notation "B" => v.bypassFor (w:=w) q
local notation "Grid" => Codec.pair (rankChart q) (Codec.pair (All) (retain (AL) (G0) live))

variable (bypass : Bool)
local notation "entryAt" => tables (w:=w) v q hs g0 bypass

local notation "RC" => rowCode (w:=w) v q bH stage low rad live hs g0 bypass
def go (bypass : Bool) := atSite 0 (if bypass then Threshold.sum (candidates q) (B) else Threshold.sum (candidates q) (M))
local notation "result" => go v q d hs fit bypass
theorem eqEdit {α : Type} (x : Nat → α) : edit 0 x (x 0) = x := by
  funext n;unfold edit;split <;> grind
include once small size in
theorem factored (y : X) (n l : Nat) :
    (result).app (f l) (Stamp.point q v y n) =
      ((entryAt) y).1 * f l (Stamp.point q v y (n ^^^ ((entryAt) y).2)) := by
  rcases y with ⟨r,p,x⟩
  cases bypass
  · simp only [go, Bool.false_eq_true,↓reduceIte,atSite,Stamp.point,LocalStep.cell,
      getMiddle v q fit d hs once small size,step,adjust,eqEdit,tables]
  · simp only [go,ite_true,atSite,Stamp.point,LocalStep.cell,getPlain,eqEdit,tables,Nat.xor_zero]
    split <;> simp only [one_mul,zero_mul]

include once small size room in
theorem rowReads (r : v.ranked q bH stage f src low rad (2*g0)) :
    v.ranked q bH stage (fun l => (result).app (f l)) ((RC).eval c src) low rad (2*g0) := by
  rw [←Stamp.bridge v q bH _ _ stage low rad live] at r ⊢
  intro y hy l n hn
  simp only [Port.Box.eval,rowCode,List.length_cons,List.length_nil,Port.newest,Port.Row.eval,
    ite_true,Port.sumEdges,Window.arithmetic,add_zero,(Grid).read_rank _ hy]
  have e := bounded v q bH hs small room bypass y
  rw [Nat.mod_eq_of_lt e,r y hy _ _ (Nat.xor_lt_two_pow hn e)]
  exact (factored v q bH f d hs fit once small size bypass y n l).symm
#print axioms rowReads
end EntryClock.Instance.Mid

namespace EntryClock.Instance.Mid
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w : Nat}
   (bH : Nat)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "X" => Ranks q × AllKeys w × Control
local notation "T" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
variable {k g0 : Nat} (c : K) (src : Port.Bank K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "Aop" => Graph.Signed.A K (Bank q w)
variable (stage : Nat) (low : Nat → Bool) (rad : Nat)
variable (live : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits))
  (v.retained low bH stage rad))
local notation "G0" => v.retained low bH stage rad
variable (d : Capped q.D (4*q.b+1)) (hs : List Nat)
    (fit : w ≤ g0) (once : hs.Nodup) (small : ∀ i ∈ hs, i<2^bH)
    (size : 64*bH ≤ q.D) (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
local notation "N" => Route.size (AL) (G0)
local notation "Whole" => Codec.size (rankChart q) * (Codec.size (All)*(N))
local notation "M" => v.middleFor q fit d hs
local notation "B" => v.bypassFor (w:=w) q
local notation "Grid" => Codec.pair (rankChart q) (Codec.pair (All) (retain (AL) (G0) live))

variable (bypass : Bool)
local notation "entryAt" => tables (w:=w) v q hs g0 bypass

local notation "RC" => rowCode (w:=w) v q bH stage low rad live hs g0 bypass

local notation "result" => go v q d hs fit bypass

def program (g : Nat) (bypass : Bool) : Port.Box K (2*g) (Whole) g :=
  if e : 0<(N) then rowCode (w:=w) v q bH stage low rad e hs g bypass else Port.Box.skip
local notation "P" => program (w:=w) v q bH stage low rad hs g0 bypass
include once small size room in
theorem runs (r : v.ranked q bH stage f src low rad (2*g0)) :
    v.ranked q bH stage (fun l => (result).app (f l)) ((P).eval c src) low rad (2*g0) := by
  by_cases e : 0<(N)
  · unfold program;erw [dite_eq_left e]
    exact rowReads v q bH c src f stage low rad e d hs fit once small size room bypass r
  intro r p hp x ok hx
  exact False.elim (e (Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below _ ok hx)))

theorem price (J : Nat) (rate : Nat → Nat) :
    (P).fee=(Whole)+(Whole) ∧ (P).cost J rate = 0 := by
  by_cases e : 0<(N)
  · unfold program;erw [dite_eq_left e]
    exact rowBill v q bH stage low rad e hs bypass J rate
  unfold program
  erw [dite_eq_right e]
  refine ⟨?_,rfl⟩
  change 0 = _
  simp only [Nat.eq_zero_of_not_pos e,Nat.mul_zero,Nat.add_zero]

#print axioms runs
#print axioms price
end EntryClock.Instance.Mid

namespace Port.Translate
variable {K : Type} (f : Nat → Nat) (b : Nat) (op : Ops K)
def edge (e : Edge K) : Edge K := {e with mask := f e.mask}
def row (r : Row K) : Row K := {r with edges := fun j => (r.edges j).map (edge f)}
def bind (x : Store K) : Store K := fun j h d i => x j h (b ^^^ f d) i
variable (lin : ∀ x y : Nat, f (x ^^^ y) = f x ^^^ f y)
include lin in
theorem sum (x : Store K) (h d : Nat) (es : List (Edge K)) :
    sumEdges op x h (b ^^^ f d) (es.map (edge f)) =
    sumEdges op (bind f b x) h d es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons,sumEdges,sumEdges,ih]
    simp only [edge,bind,lin,Nat.xor_assoc]

include lin in
theorem get (x : Store K) (r : Row K) (h d i : Nat) :
    (row f r).eval op x h (b ^^^ f d) i = r.eval op (bind f b x) h d i := by
  simp only [Row.eval,row,sum f b op lin]
  rfl

include lin in
theorem runRows (x : Store K) (rs : List (Row K)) (n : Nat) :
    bind f b (run op (rs.map (row f)) n x) = run op rs n (bind f b x) := by
  induction rs generalizing x n with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,run,run,ih]
    apply congrArg (run op rs (n+1))
    funext i h d j
    by_cases hi : i=n+1
    · simp only [bind,put,hi,ite_true]
      exact get f b op lin x r h d j
    · simp only [bind,put,ite_eq_right hi]

theorem sizes (rs : List (Row K)) (n : Nat) (s : Shape) :
    finalSize (rs.map (row f)) n s = finalSize rs n s := by
  induction rs generalizing n s with
  | nil => rfl
  | cons r rs ih => exact ih _ _

theorem legal {D g : Nat} (bound : ∀ x, x < D → f x < D) (rs : List (Row K))
    (n : Nat) (s : Shape) (h : Good g D rs n s) : Good g D (rs.map (row f)) n s := by
  induction rs generalizing n s with
  | nil => trivial
  | cons r rs ih =>
    refine ⟨⟨h.1.1,?_⟩,ih _ _ h.2⟩
    intro i hi e he
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp he
    obtain ⟨u,v,w⟩ := h.1.2 i hi _ ha
    exact ⟨u,v,bound _ w⟩

theorem keeps (rs : List (Row K)) (J : Nat) (rate : Nat → Nat) :
    bill (scans J) (rs.map (row f)) = bill (scans J) rs ∧
    bill (price J rate) (rs.map (row f)) = bill (price J rate) rs := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    simp only [List.map_cons,bill,ih.1,ih.2]
    have c : (row f r).count = r.count := by simp only [Row.count,row,List.length_map]
    constructor
    · simp only [scans,c];rfl
    · rfl
#print axioms runRows
#print axioms keeps
end Port.Translate

namespace Port.Translate
open Lean.Grind EntryClock EntryClock.Instance Chirp
variable {K : Type} [CommRing K] (g a : Nat)

def slide (g a n : Nat) := (n * 2^a) % 2^(2*g)
theorem linear (x y : Nat) : slide g a (x ^^^ y) = (slide g a x ^^^ slide g a y) := by
  rw [slide,Pair.lifted,Nat.xor_mod_two_pow];rfl

theorem inside (x : Nat) : slide g a x < 2^(2*g) := Nat.mod_lt _ (Nat.pow_pos (by decide))

theorem exactMask {k w u v : Nat} (room : k+a+w ≤ g) (hu : u<2^w) (hv : v<2^w) :
    slide g a (Pair.code g k u v) = Pair.code g (k+a) u v := by
  have small : v*2^w+u < M w := by
    have z := Port.below hv hu
    rw [←Nat.pow_add,←Nat.two_mul] at z
    exact z
  have bound := AuxProof.placed room small
  rw [place,Port.mod_at v hu,Port.div_at v hu] at bound
  unfold slide
  rw [show Pair.code g k u v*2^a=Pair.code g (k+a) u v by
    rw [Pair.code,Pair.code,Nat.mul_assoc,Nat.pow_add]]
  exact Nat.mod_eq_of_lt bound

theorem shiftedPart {w k : Nat} (room : k+a+w ≤ g) (c : K) (x : Nat → K) (b d : Nat) :
    Pair.part c g k w (fun n => x (b ^^^ slide g a n)) d =
      Pair.part c g (k+a) w x (b ^^^ slide g a d) := by
  unfold Pair.part
  apply congrArg (c^w * ·)
  refine Window.sum_congr fun u hu => Window.sum_congr fun v hv => ?_
  dsimp only
  rw [linear,exactMask _ _ room hu hv,Nat.xor_assoc]

theorem region {m p w base i j : Nat} (room : w*((base+i+1)*2^(2*p+64*m)) ≤ g)
    (hj : j<2^(2*p+64*m)) (c : K) (x : Nat → K) (b d : Nat) :
    let r := w*(base*2^(2*p+64*m))
    Pair.part c g (origin m p w i j) w (fun n => x (b ^^^ slide g r n)) d =
      Pair.part c g (origin m p w (base+i) j) w x (b ^^^ slide g r d) := by
  intro r
  have e : origin m p w (base+i) j = origin m p w i j + r := by
    unfold origin r
    rw [Nat.add_mul,Nat.add_assoc,Nat.mul_add w (base*_)]
    exact Nat.add_comm _ _
  rw [e]
  apply shiftedPart
  rw [←e,origin,←Nat.mul_succ]
  apply Nat.le_trans _ room
  rw [Nat.succ_mul (base+i)]
  exact Nat.mul_le_mul_left w (Nat.add_le_add_left hj _)
#print axioms region
end Port.Translate

namespace Port.Translate
open Lean.Grind
variable {K : Type} {g n : Nat} (a : Nat) (p : Box K (2*g) n g)

def placeBox : Box K (2*g) n g where
  rows := p.rows.map (row (slide g a))
  good := legal _ (fun i _ => inside g a i) p.rows 0 _ p.good
  square := by rw [List.length_map,sizes]; exact p.square

theorem billSame (J : Nat) (rate : Nat → Nat) :
    (placeBox a p).fee=p.fee ∧ (placeBox a p).cost J rate=p.cost J rate :=
  ⟨(keeps (slide g a) p.rows 1 rate).1,(keeps (slide g a) p.rows J rate).2⟩

variable [Ring K]
theorem readBox (c : K) (x : Bank K) (b h d i : Nat) :
    (placeBox a p).eval c x h (b ^^^ slide g a d) i =
      p.eval c (fun l j r => x l (b ^^^ slide g a j) r) h d i := by
  have e := runRows (slide g a) b (Window.arithmetic c) (linear g a) (fun _ => x) p.rows 0
  unfold Box.eval placeBox
  simp only [List.length_map]
  exact congrArg (fun s : Store K => s p.rows.length h d i) e

theorem atZero (c : K) (x : Bank K) (b h i : Nat) :
    (placeBox a p).eval c x h b i =
      p.eval c (fun l j r => x l (b ^^^ slide g a j) r) h 0 i := by
  simpa only [slide,Nat.zero_mul,Nat.zero_mod,Nat.xor_zero] using readBox a p c x b h 0 i
#print axioms billSame
#print axioms atZero
end Port.Translate
end


section
namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (back stop : Bool) (h k : Nat) (low : Nat → Bool) (j rad : Nat)
variable (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (r : Ranks q) (b : AllKeys w) (n : Nat) (i : Nat) (y : Tag q)
local notation "hs" => List.map Raw.number (leaves [] h)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)

local notation "U" => v.retained low h j rad
local notation "Adr" => Fin (2^v.bits)
local notation "SideX" => Fin (2^v.bits) × Bank q w
def endTags : List (Tag q) :=
  if stop then branch fun r => (Stamp.cursors q back).map (fun c => (c,r))
  else [Deck.init q (if back then nul q else v.shortId q a cut 0 (v.z q))]

def endMode : Mode := if back then .decoder else .forward
def endVertex := Shared.index q d (if stop then Shared.count q else 0) y

def endWire : Wire (pool q) where
  atHome := (i,endVertex q d stop y)
  side := if stop then .finish (endMode back) else .start (endMode back)
  distinct _ eq := by split at eq <;>contradiction
  chip _ := 0

def endDeck : Wire.Deck K (Tag q) (2^h) (pool q) (2^h) (Raw.width v.bits) k where
  height := h
  ids := Raw.number
  inject p q a c ne := by
    intro eq;apply ne
    rw [← (Raw.named p).1,← (Raw.named q).1,a,c,eq]
  fits p a := a ▸ (Raw.named p).2
  two := markerRoom q
  owner j := some (Raw.owner h j)
  labels := v.endTags q a cut back stop
  wire p y := endWire q d back stop (Raw.number p) y
  whereAt _ _ := rfl
  chip p y := by
    rw [Codec.regs,Codec.bank_ok]
    exact ⟨fun _ _ => Nat.pow_pos (by decide),fun _ _ => rfl⟩
  privateBit _ _ _ _ := rfl
  atom _ _ := ⟨id,fun _ => 1,fun _ => 0⟩
  localRead _ _ := ⟨fun _ _ _ => rfl,fun _ _ h => ⟨rfl,rfl,h⟩⟩
  source p y x _ := by funext i;simp only [Wire.shift,endWire,Nat.xor_zero,id_eq]
  data _ _ _ := 0
  matchesData _ _ _ _ := rfl
  safe _ _ _ := Nat.pow_pos (by decide)
  keys _ _ _ _ _ := rfl
  grade _ _ f _ := if f then 1 else -1
  unit _ _ _ _ := by split <;> exact Nat.le_refl 1

theorem tagsFor (i : Nat) : (v.endTags q a cut back true).map (fun y => (i,y)) =
    if back then rearOut q i else allOut q i := by
  cases back <;>simp only [endTags,branch,Shared.spread,Stamp.cursors,ite_true,Bool.false_eq_true,ite_false,
    rearOut,allOut,List.map_flatMap,List.map_map,Function.comp_def,List.map_cons,List.map_nil]
#print axioms endDeck
#print axioms tagsFor
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (back stop : Bool) (h k : Nat) (low : Nat → Bool) (j rad : Nat)
variable (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (r : Ranks q) (b : AllKeys w) (n : Nat) (i : Nat) (y : Tag q)
local notation "hs" => List.map Raw.number (leaves [] h)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "T" => v.endTags q a cut back stop
local notation "U" => v.retained low h j rad
local notation "Adr" => Fin (2^v.bits)
local notation "SideX" => Fin (2^v.bits) × Bank q w
local notation "RawDeck" => v.endDeck q a cut d back stop h k
local notation "Pin" => (i,endVertex q d stop y)
local notation "Mde" => endMode back
local notation "Pt" => (i,endVertex q d stop y)
def endBase {A : Type} : Graph.Signed.A K A :=
  if stop then Graph.Signed.b (Mde) (Pt) * Graph.Signed.g (Pt)
  else Graph.Signed.g (Pt) * Graph.Signed.a (Mde) (Pt)
theorem endCarrier (p : PaperCompact.Cross.Path) :
    Graph.Signed.execute ((RawDeck).entry p y) = endBase q d back stop (Raw.number p) y := by
  have e : Graph.Signed.execute (Graph.Signed.lift (⟨id,fun _ => 1,fun _ => 0⟩ : Atom K))=1 := by
    apply Op.point
    intro f x
    simp only [Graph.Signed.execute,Graph.Signed.lift,Nat.xor_zero,Op.one_apply,one_mul,id_eq]
    rfl
  change Graph.Signed.execute (Graph.Signed.after ((endWire q d back stop (Raw.number p) y).head : Graph.Signed.Line K)
      (Graph.Signed.lift (⟨id,fun _ => 1,fun _ => 0⟩ : Atom K))) = _
  rw [Graph.Signed.chain,e,mul_one]
  cases stop <;>simp only [Wire.head,endWire,ite_true,Bool.false_eq_true,ite_false,
    Graph.Signed.chain,G_eq,S_eq,B_eq,endBase]

theorem endShuffle :
    v.shuffle q (endBase q d back stop i y (A:=SideX)) =
    v.fixedBank q (endBase q d back stop i y (A:=Bank q w)) := by
  apply Op.point
  intro f z
  cases stop <;>cases back <;>rfl

local notation "Lift" => Stamp.lift (w:=w) v q
theorem endPoint (F : (X) → K) :
    ((Lift) (endBase q d back stop i y)).app F (LocalStep.cell x r b n) =
    (endBase q d back stop i y).app (v.unfoldView q F r b) (bundle x n) := by
  cases stop <;>cases back <;>rfl
#print axioms endCarrier
#print axioms endShuffle
#print axioms endPoint
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (back stop : Bool) (h k : Nat) (low : Nat → Bool) (j rad : Nat)
variable (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (r : Ranks q) (b : AllKeys w) (n : Nat) (i : Nat) (y : Tag q)
local notation "hs" => List.map Raw.number (leaves [] h)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "T" => v.endTags q a cut back stop
local notation "U" => v.retained low h j rad
local notation "Adr" => Fin (2^v.bits)
local notation "SideX" => Fin (2^v.bits) × Bank q w
local notation "RawDeck" => v.endDeck q a cut d back stop h k
local notation "Pin" => (i,endVertex q d stop y)
local notation "Mde" => endMode back
local notation "Pt" => (i,endVertex q d stop y)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "Ib" => [(i,Deck.init q (nul q))]
local notation "Mout" => M g (Graph.Signed.a Mode.forward) (I)
local notation "Jout" => J g (Graph.Signed.b Mode.forward) (O)
local notation "Min" => M g (Graph.Signed.a Mode.decoder) (List.map (pin d 0) (Ib))
local notation "Jin" => J g (Graph.Signed.b Mode.decoder) (List.map (pin d (Shared.count q)) (rearOut q i))
local notation "Lift" => Stamp.lift (w:=w) v q
def endGraph : Op K (Adr × Graph.Signed.Index (Bank q w)) :=
  if back then v.fixedBank q (if stop then (Jin) else (Min))
  else v.shuffle q (if stop then (Jout) else (Mout))

theorem shuffleEndSum (ys : List (Tag q)) :
    v.shuffle q (Threshold.sum ys (endBase q (A:=SideX) d back stop i)) =
    v.fixedBank q (Threshold.sum ys (endBase q (A:=Bank q w) d back stop i)) := by
  rw [v.shuffleSum]
  apply Op.point
  intro f z
  rw [Private.sumApp]
  change _ = (Threshold.sum ys (endBase q (A:=Bank q w) d back stop i)).app _ _
  rw [Private.sumApp]
  apply Ghost.sameSum
  intro t _
  rw [v.endShuffle];rfl

theorem endMatches :
    atSite i (v.endGraph q (w:=w) a cut d back stop i) =
    (Lift) (Threshold.sum (T) (endBase (A:=Bank q w) q d back stop i)) := by
  suffices e : v.endGraph q (w:=w) a cut d back stop i =
      v.fixedBank q (Threshold.sum (T) (endBase (A:=Bank q w) q d back stop i)) by
    rw [e,fixedBank,sitePull];rfl
  have tf := v.tagsFor q a cut false i
  have tb := v.tagsFor q a cut true i
  simp only [Bool.false_eq_true,ite_false] at tf
  simp only [ite_true] at tb
  cases back <;>cases stop
  · rw [←v.shuffleEndSum]
    simp only [endGraph,Bool.false_eq_true,ite_false,endTags,M,total,startOp,carrier,openPrivate,
      add_zero,mul_one,Threshold.single,endBase,endMode,endVertex]
  · rw [←v.shuffleEndSum]
    simp only [endGraph,Bool.false_eq_true,ite_false,ite_true,J,toSum,←tf,Threshold.mapped,
      endOp,privateEnd,mul_one,endBase,endMode,endVertex]
  · simp only [endGraph,Bool.false_eq_true,ite_false,ite_true,endTags,M,toSum,startOp,carrier,pin,
      mul_one,Threshold.single,endBase,endMode,endVertex]
  · simp only [endGraph,ite_true,J,toSum,←tb,Threshold.mapped,endOp,pin,mul_one,endBase,endMode,endVertex]
#print axioms endMatches
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (back stop : Bool) (h k : Nat) (low : Nat → Bool) (j rad : Nat)
variable (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (r : Ranks q) (b : AllKeys w) (n : Nat) (i : Nat) (y : Tag q)
local notation "hs" => List.map Raw.number (leaves [] h)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "T" => v.endTags q a cut back stop
local notation "U" => v.retained low h j rad
local notation "Adr" => Fin (2^v.bits)
local notation "SideX" => Fin (2^v.bits) × Bank q w
local notation "RawDeck" => v.endDeck q a cut d back stop h k

local notation "Mde" => endMode back
local notation "Pt" => (i,endVertex q d stop y)
def endSum := Threshold.sum (hs) fun i => atSite i (v.endGraph q (w:=w) a cut d back stop i)
local notation "End" => v.endSum q (w:=w) a cut d back stop h

theorem endRead (F : (X) → K) :
    (End).app F (LocalStep.cell x r b n) =
    (Graph.Signed.run (RawDeck).graph).app (v.unfoldView q F r b) (bundle x n) := by
  have eq (l : Graph.Signed.Table K) :
      Graph.Signed.run l = Threshold.sum l Graph.Signed.execute := by
    induction l with
    | nil => rfl
    | cons y ys ih => rw [Graph.Signed.cons,ih,Threshold.sum]
  rw [endSum,Threshold.mapped,eq,Wire.Deck.graph,Threshold.bind_sum,Private.sumApp,Private.sumApp]
  apply Ghost.sameSum
  intro p _
  rw [v.endMatches,Threshold.bind_sum,Private.sumApp]
  change (Threshold.sum (T) (endBase (A:=Bank q w) q d back stop (Raw.number p))).app _ _ =
    Threshold.sum (T) _
  rw [Private.sumApp]
  apply Ghost.sameSum
  intro z _
  rw [Wire.singleton,Threshold.single]
  change _ = (Graph.Signed.execute ((RawDeck).entry p z)).app _ _
  rw [v.endCarrier]
  exact v.endPoint q d back stop x r b n (Raw.number p) z F
#print axioms endRead
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (back stop : Bool) (h k : Nat) (low : Nat → Bool) (j rad : Nat)
variable (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (r : Ranks q) (b : AllKeys w) (n : Nat) (i : Nat) (y : Tag q)
local notation "hs" => List.map Raw.number (leaves [] h)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "T" => v.endTags q a cut back stop
local notation "U" => v.retained low h j rad
local notation "Adr" => Fin (2^v.bits)
local notation "SideX" => Fin (2^v.bits) × Bank q w
local notation "RawDeck" => v.endDeck q a cut d back stop h k
local notation "Pin" => (i,endVertex q d stop y)
local notation "Mde" => endMode back
local notation "Pt" => (i,endVertex q d stop y)

def edgeGraded : Wire.Deck K (Tag q) (2^h) (pool q) (2^h) (Raw.width v.bits) k :=
  match j with
  | 0 => (RawDeck)
  | i+1 => {(RawDeck) with
    grade := fun p _ page r => Home.grade v.massAt v.ceilingAt (v.lower low i) page (r (Raw.number p))
    unit := by intros;unfold Home.grade;split <;> split <;> decide}
local notation "GDeck" => v.edgeGraded q a cut d back stop h k low j
def edgeSelected := if rad=0 then (RawDeck).allPlus else (GDeck)
local notation "VDeck" => v.edgeSelected q a cut d back stop h k low j rad
local notation "R0" => launchRadius h rad

theorem endScore (p : PaperCompact.Cross.Path) (hp : p.length=h) :
    (GDeck).score p x = v.scale low j p x := by
  cases j with
  | zero =>
    rw [Wire.Deck.score,ite_eq_left (show p.length =
      (v.edgeGraded q a cut d back stop h k low 0).height from hp)]
    rfl
  | succ n => exact v.clipped_eq q low h k (.link 0) n p hp x

theorem endZone : (VDeck).homes.zone [] (R0)=(U) := by
  by_cases e : rad=0
  · subst rad
    change (RawDeck).allPlus.homes.zone [] (2^(RawDeck).height) = _
    rw [Wire.Deck.fullZone]
    funext i
    exact (decide_eq_true (Nat.zero_le _)).symm
  rw [edgeSelected,launchRadius,ite_eq_right e,ite_eq_right e]
  have height : (GDeck).height=h := by cases j <;>rfl
  funext x
  change decide (rad ≤ ((leaves [] ((GDeck).height - 0)).map (fun p => (GDeck).score p x)).sum.natAbs) = _
  rw [height,Nat.sub_zero]
  exact congrArg (fun xs : List Int => decide (rad ≤ xs.sum.natAbs)) (List.map_congr_left fun p hp =>
    v.endScore q a cut d back stop h k low j x p (by simpa using (Single.depth [] h).2 p hp))

theorem endSame : (VDeck).graph=(RawDeck).graph := by
  rw [edgeSelected];split
  · rfl
  cases j <;>rfl
#print axioms endZone
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (back stop : Bool) (h k : Nat) (low : Nat → Bool) (j rad : Nat)
variable (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (r : Ranks q) (b : AllKeys w) (n : Nat) (i : Nat) (y : Tag q)
local notation "hs" => List.map Raw.number (leaves [] h)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "T" => v.endTags q a cut back stop
local notation "U" => v.retained low h j rad
local notation "Adr" => Fin (2^v.bits)
local notation "SideX" => Fin (2^v.bits) × Bank q w
local notation "RawDeck" => v.endDeck q a cut d back stop h k
local notation "Pin" => (i,endVertex q d stop y)
local notation "Mde" => endMode back
local notation "Pt" => (i,endVertex q d stop y)
local notation "GDeck" => v.edgeGraded q a cut d back stop h k low j
local notation "VDeck" => v.edgeSelected q a cut d back stop h k low j rad
local notation "R0" => launchRadius h rad
local notation "End" => v.endSum q (w:=w) a cut d back stop h
variable (src : Port.Bank K)
variable (hb : 0<h) (hd : rad=0 ∨ 2≤rad)
local notation "N" => Route.size (AL) (U)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Whole" => Codec.size (rankChart q) * (Codec.size (All)*(N))
local notation "AF" => fun l => v.admitted q h low j rad (f l)
local notation "TV" => v.edgeSelected q a cut d back stop h (2*g0) low j rad

def endBody : Port.Box K (2*g0) (N) g0 :=
  Sheet.resize (((TV).block s (R0)).liftTo g0) (by rw [v.endZone])
local notation "EndBody" => v.endBody q (g0:=g0) a cut d back stop h low j rad s
def endBox : Port.Box K (2*g0) (Whole) g0 :=
  (((EndBody).across (All).pos).across (rankChart q).pos)
local notation "EndBox" => v.endBox q (g0:=g0) (w:=w) a cut d back stop h low j rad s

include hb hd in
theorem endBodyRead (r0 : Holds (AL) (2*g0) (U) src (fun l => v.unfoldView q (f l) r b)) :
    Holds (AL) (2*g0) (U) ((EndBody).eval s.c src)
      (fun l z => (End).app ((AF) l) (LocalStep.cell (Graph.Signed.index z) r b z.2.2.2)) := by
  have zone := v.endZone q a cut d back stop h (2*g0) low j rad
  rw [←zone] at r0
  have hr : 2≤(R0) := by
    rw [launchRadius]
    split
    · exact Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤h from hb)
    · exact hd.resolve_left (by assumption)
  have m := (TV).result s (R0) hr r0
  rw [zone,v.endSame] at m
  rw [endBody,Sheet.resized]
  intro y ok live l n hn
  refine Eq.trans (m y ok live l n hn) ?_
  refine Eq.trans ?_ (v.endRead q a cut d back stop h (2*g0) y r b n ((AF) l)).symm
  apply congrFun
  apply congrArg
  funext z
  rw [PaperCompact.LocalSum.test]
  simp only [unfoldView,admitted,v.liveOnCell]
  rw [← zone]
  rfl
#print axioms endBodyRead
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (back stop : Bool) (h k : Nat) (low : Nat → Bool) (j rad : Nat)
variable (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (r : Ranks q) (b : AllKeys w) (n : Nat) (i : Nat) (y : Tag q)
local notation "hs" => List.map Raw.number (leaves [] h)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "T" => v.endTags q a cut back stop
local notation "U" => v.retained low h j rad
local notation "Adr" => Fin (2^v.bits)
local notation "SideX" => Fin (2^v.bits) × Bank q w
local notation "RawDeck" => v.endDeck q a cut d back stop h k
local notation "Pin" => (i,endVertex q d stop y)
local notation "Mde" => endMode back
local notation "Pt" => (i,endVertex q d stop y)
local notation "GDeck" => v.edgeGraded q a cut d back stop h k low j
local notation "VDeck" => v.edgeSelected q a cut d back stop h k low j rad
local notation "R0" => launchRadius h rad
local notation "End" => v.endSum q (w:=w) a cut d back stop h
variable (src : Port.Bank K)
variable (hb : 0<h) (hd : rad=0 ∨ 2≤rad)
local notation "N" => Route.size (AL) (U)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Whole" => Codec.size (rankChart q) * (Codec.size (All)*(N))
local notation "AF" => fun l => v.admitted q h low j rad (f l)
local notation "TV" => v.edgeSelected q a cut d back stop h (2*g0) low j rad
local notation "EndBody" => v.endBody q (g0:=g0) a cut d back stop h low j rad s
local notation "EndBox" => v.endBox q (g0:=g0) (w:=w) a cut d back stop h low j rad s
include hb hd in
theorem endRanked (r0 : v.ranked q h j f src low rad (2*g0)) :
    v.ranked q h j (fun l => (End).app ((AF) l)) ((EndBox).eval s.c src) low rad (2*g0) := by
  refine v.rankedCopies q h j s f src low rad ((EndBody).across (All).pos) _ r0 ?_
  intro r y hy b hb' x ok hx l n hn
  let z : Port.Bank K := fun l n i => y l n (((All).rank b).val*(N)+i)
  have e := v.endBodyRead q a cut d back stop h low j rad s f r b z hb hd (hy b hb')
  exact ((EndBody).acrossEval (All).pos s.c z y _ ((All).rank b).isLt
      (fun _ _ _ _ => rfl) l n _ (Route.below _ ok hx)).trans (e x ok hx l n hn)

theorem endPrice (J : Nat) (rate : Nat → Nat) :
    (EndBox).fee = (rankChart q).size*((All).size*Port.bill (Port.scans 1) ((TV).charge s (R0))) ∧
    (EndBox).cost J rate = 0 := by
  have p := (EndBody).acrossFee (All).pos J rate
  have y := ((EndBody).across (All).pos).acrossFee (rankChart q).pos J rate
  rw [endBox,y.1,y.2,p.1,p.2]
  unfold endBody
  rw [(Sheet.sameFee _ _ J rate).1,(Sheet.sameFee _ _ J rate).2]
  have n : Port.bill (Port.price J rate) ((TV).charge s (R0)) = 0 := ((TV).block s (R0)).free J rate
  change _ ∧ (rankChart q).size*((All).size*Port.bill (Port.price J rate) ((TV).charge s (R0)))=0
  rw [n,Nat.mul_zero,Nat.mul_zero]
  exact ⟨rfl,rfl⟩
#print axioms endRanked
#print axioms endPrice
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (back stop : Bool) (h k : Nat) (low : Nat → Bool) (j rad : Nat)
variable (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (r : Ranks q) (b : AllKeys w) (n : Nat) (i : Nat) (y : Tag q)
local notation "hs" => List.map Raw.number (leaves [] h)
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "T" => v.endTags q a cut back stop
local notation "U" => v.retained low h j rad
local notation "Adr" => Fin (2^v.bits)
local notation "SideX" => Fin (2^v.bits) × Bank q w
local notation "RawDeck" => v.endDeck q a cut d back stop h k
local notation "Pin" => (i,endVertex q d stop y)
local notation "Mde" => endMode back
local notation "Pt" => (i,endVertex q d stop y)
local notation "GDeck" => v.edgeGraded q a cut d back stop h k low j
local notation "VDeck" => v.edgeSelected q a cut d back stop h k low j rad
local notation "R0" => launchRadius h rad
local notation "End" => v.endSum q (w:=w) a cut d back stop h
variable (src : Port.Bank K)
variable (hb : 0<h) (hd : rad=0 ∨ 2≤rad)
local notation "N" => Route.size (AL) (U)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Whole" => Codec.size (rankChart q) * (Codec.size (All)*(N))
local notation "AF" => fun l => v.admitted q h low j rad (f l)
local notation "TV" => v.edgeSelected q a cut d back stop h (2*g0) low j rad
local notation "EndBody" => v.endBody q (g0:=g0) a cut d back stop h low j rad s
local notation "EndBox" => v.endBox q (g0:=g0) (w:=w) a cut d back stop h low j rad s
open PaperCompact.Cross PaperCompact
theorem endRated (en : v.Encoded low) (p : PaperCompact.Cross.Path) (hp : p.length=h) :
    (GDeck).Interval p (Series.density j) := by
  cases j with
  | zero =>
    apply Wire.Deck.Interval.initial
    intro x
    rw [v.endScore q a cut d back stop h k low 0 x p hp]
    rfl
  | succ n =>
    obtain ⟨ks,sep,cap,sq,read,ceil⟩ := v.field low en h (pool q) p hp
    obtain ⟨pos,fits,upper⟩ := Forest.calibrated low v.b v.large
    rw [← sq] at fits upper
    refine .difference ks _ _ n sep cap pos fits upper ?_
    funext x
    rw [v.endScore q a cut d back stop h k low (n+1) x p hp,Wire.Deck.threshold,read,ceil]
    rfl

theorem endBudget (en : v.Encoded low) (A B len : Nat) (wide : (Series.density j)^7 ≤ 2^h)
    (big : 484*2^h ≤ Series.density j*B^2) (hb : 2≤B) :
    750*Port.bill (Port.scans A) ((GDeck).accounting s B len) ≤ (GDeck).allowance A*(5+B) := by
  have height : (GDeck).height=h := by cases j <;>rfl
  refine (GDeck).stream s (C:=Series.density j) ?_ A B len (Series.positive j) ?_ ?_ hb
  · rw [height];exact v.endRated q a cut d back stop h k low j en
  · rwa [height]
  · rwa [height]

theorem endLabels :
    (T).length = if stop then tails q*(if back then 1 else C q) else 1 := by
  unfold endTags
  split
  · apply branchLen
    intro y;rw [List.length_map,Stamp.cursors]
    split <;>simp
  rfl
#print axioms endBudget
#print axioms endLabels
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.code (w:=w) v q bH pidx d back (hs) j low rad (2*g0) g0
local notation "Run" => v.layerBox q a fit cut d bH j room useRow z s low rad
local notation "Act" => v.layerSum q a fit cut d bH
local notation "ActAt" => v.layerAt q a fit cut d
local notation "Cov" => v.ranked q bH j
local notation "DRun" => (Run) back
local notation "DAct" => (Act) back
local notation "RB" => v.ranked q bH j
variable (hb : 0<bH) (hd : rad=0 ∨ 2≤rad) (hc : s.c=v.half)
variable (xs : List (Command q)) (J : Nat) (rate : Nat → Nat)
local notation "BX" => v.tapeBox q a fit cut d bH j room useRow z s low rad
local notation "AX" => v.tapeAction q a fit cut d bH j low rad
local notation "VOL" => J*(Whole)*rate w
open Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
variable (clock : Nat)
local notation "Rad" => usedRadius bH j clock
local notation "Mask" => realCut bH j clock
local notation "G" => v.allGrade q (w:=w) low bH j
local notation "Cut" => CutAt.T (K:=K) (Mask) (G)
local notation "Total" => v.resident q (w:=w) bH j low (Rad)
local notation "BV" => v.layerBox q a fit cut d bH j room useRow z s low (Rad)
local notation "Obs" => v.readView q bH j (w:=w) low (Rad) (2*g0)
variable (lg : 484 ≤ 2^bH) (wide : Series.density j ^ 7 ≤ 2^bH)
variable (inverse : Bool) (ptr : Nat → Nat) (Lmax : Nat)
local notation "Order" => fun t : Command q => (BV) (Prod.fst t) (Prod.snd t)
local notation "Charged" => fun t : Command q => (Cut) * ((Act) (Prod.fst t) (Fin.val (Prod.snd t))) * (Cut)
local notation "Shader" => Ribbon.chain inverse ptr (Order) xs Lmax
local notation "US" => v.unitScans q a fit cut d bH j room useRow z s low (Rad)
local notation "RC" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock inverse ptr Lmax
local notation "CL" => v.chargedLink q a fit cut d bH j low back clock
variable (last : Bool)
local notation "End" => v.endBox q (w:=w) (g0:=g0) a cut d back
local notation "Start" => (End) false bH low j (Rad) s
local notation "Stop" => (End) true bH low j (Rad) s
local notation "Sum" => v.endSum q (w:=w) a cut d back
def chargedEnd := (Cut) * ((Sum) last bH) * (Cut)
local notation "CE" => v.chargedEnd q (w:=w) a cut d bH j low back clock
include lg wide in
theorem endVisible :
    Ribbon.embeds s.c (Obs) ((End) last bH low j (Rad) s) ((CE) last) := by
  intro F y hy
  have hg : 0<bH := by cases bH with
                          | zero => simp at lg
                          | succ _ => omega
  have ok := (v.maskAt q (w:=w) low bH j lg wide clock (F 0)).1
  have r := v.endRanked q a cut d back last bH low j (Rad) s F y hg ok hy
  simp only [chargedEnd,Op.mul_apply,(v.maskAt q low bH j lg wide clock _).2]
  exact v.maskInput q bH j _ _ low (Rad) r

def closedArm := v.arm q a fit cut d bH j room useRow z s low back clock Lmax (Start) (Stop)
local notation "Closed" => v.closedArm q a fit cut d bH j room useRow z s low back clock Lmax
def signedArm := Slices.bracket ((CE) false) (CL) (Shared.count q) ((CE) true)

include lg wide hc in
theorem closedRuns :
    Ribbon.runs s.c (Obs) g0 (2*g0) Lmax (Closed)
      (v.signedArm q a fit cut d bH j low back clock) :=
  v.armRuns q a fit cut d bH j room useRow z s low back hc clock lg wide Lmax
    (Start) (Stop) ((CE) false) ((CE) true)
    (v.endVisible q a cut d bH j s low back clock lg wide false)
    (v.endVisible q a cut d bH j s low back clock lg wide true)
#print axioms endVisible
#print axioms closedRuns
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.code (w:=w) v q bH pidx d back (hs) j low rad (2*g0) g0
local notation "Run" => v.layerBox q a fit cut d bH j room useRow z s low rad
local notation "Act" => v.layerSum q a fit cut d bH
local notation "ActAt" => v.layerAt q a fit cut d
local notation "Cov" => v.ranked q bH j
local notation "DRun" => (Run) back
local notation "DAct" => (Act) back
local notation "RB" => v.ranked q bH j
variable (hb : 0<bH) (hd : rad=0 ∨ 2≤rad) (hc : s.c=v.half)
variable (xs : List (Command q)) (J : Nat) (rate : Nat → Nat)
local notation "BX" => v.tapeBox q a fit cut d bH j room useRow z s low rad
local notation "AX" => v.tapeAction q a fit cut d bH j low rad
local notation "VOL" => J*(Whole)*rate w
open Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
variable (clock : Nat)
local notation "Rad" => usedRadius bH j clock
local notation "Mask" => realCut bH j clock
local notation "G" => v.allGrade q (w:=w) low bH j
local notation "Cut" => CutAt.T (K:=K) (Mask) (G)
local notation "Total" => v.resident q (w:=w) bH j low (Rad)
local notation "BV" => v.layerBox q a fit cut d bH j room useRow z s low (Rad)
local notation "Obs" => v.readView q bH j (w:=w) low (Rad) (2*g0)
variable (lg : 484 ≤ 2^bH) (wide : Series.density j ^ 7 ≤ 2^bH)
variable (inverse : Bool) (ptr : Nat → Nat) (Lmax : Nat)
local notation "Order" => fun t : Command q => (BV) (Prod.fst t) (Prod.snd t)
local notation "Charged" => fun t : Command q => (Cut) * ((Act) (Prod.fst t) (Fin.val (Prod.snd t))) * (Cut)
local notation "Shader" => Ribbon.chain inverse ptr (Order) xs Lmax
local notation "US" => v.unitScans q a fit cut d bH j room useRow z s low (Rad)
local notation "RC" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock inverse ptr Lmax
local notation "CL" => v.chargedLink q a fit cut d bH j low back clock
variable (last : Bool)
local notation "End" => v.endBox q (w:=w) (g0:=g0) a cut d back
local notation "Start" => (End) false bH low j (Rad) s
local notation "Stop" => (End) true bH low j (Rad) s
local notation "Sum" => v.endSum q (w:=w) a cut d back
local notation "Closed" => v.closedArm q a fit cut d bH j room useRow z s low back clock Lmax
local notation "TF" => v.trackFee q a fit cut d bH j room useRow z s low (Rad) back
private theorem noEnds {K : Type} {J num s a b c : Nat} {rate : Nat → Nat} {program : Ribbon.Run K}
    (h : Ribbon.spends J rate program s (2*(c+c+num*a+num*b))) (ha : a=0) (hb : b=0) :
    Ribbon.spends J rate program s (4*c) := by
  simp only [ha,hb,Nat.mul_zero,Nat.add_zero] at h
  rw [show ∀ y:Nat,2*(y+y)=4*y by intro y;omega] at h
  exact h
theorem closedPrice :
    let scans := Lmax*((TF)+Shared.count q*(3*(Total)))
    let charge := Lmax*(Shared.ticks q*(if back then 32 else 272)*(J*(Total)*rate w))
    Ribbon.spends J rate (Closed)
      (2*(scans+scans+(Lmax+1)*(Start).fee+(Lmax+1)*(Stop).fee)+(Lmax+1)*(3*(Total)))
      (4*charge) := by
  have h := v.armPrice q a fit cut d bH j room useRow z s low back J rate clock Lmax (Start) (Stop)
  have c (last : Bool) := (v.endPrice (w:=w) (g0:=g0) q a cut d back last bH low j (Rad) s J rate).2
  exact noEnds h (c false) (c true)
#print axioms closedPrice
end EntryClock.Instance

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Slices
variable {A : Type} [Ring A] {ell : Nat}
def load (u : Fin ell → A) (i : Nat) :=
  Threshold.sum (List.finRange ell) (fun j => pulse j.val (u j) i)
theorem vanish (u : Fin ell → A) {i : Nat} (hi : ell ≤ i) :
    load u i=0 := by
  have zero : (fun j : Fin ell => pulse j.val (u j) i) = fun _ => 0 := by
    funext j;unfold pulse;rw [ite_eq_right (by omega)]
  rw [load,zero,Threshold.zeroes]
theorem loaded (u : Fin ell → A) (j : Fin ell) : load u j.val = u j := by
  have e (xs : List (Fin ell)) (h : xs.Nodup) :
      Threshold.sum xs (fun i => pulse i.val (u i) j.val) = if j ∈ xs then u j else 0 := by
    induction xs with
    | nil => simp [Threshold.sum]
    | cons i xs ih =>
      rw [List.nodup_cons] at h
      rw [Threshold.sum,ih h.2,pulse]
      by_cases m : j=i
      · subst i; simp [h.1,add_zero]
      simp only [ite_eq_right (show j.val≠i.val from fun p => m (Fin.ext p)),List.mem_cons,
        or_iff_right m,AddCommMonoid.zero_add]
  rw [load,e _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange _)]

theorem bracketDot (M E : A) (L : Nat → A) (d : Nat) (x : Nat → A) (n : Nat) :
    Slices.bracket M L d E x n = dot (fun i => ad E (levels M L d i)) x n := by
  rw [Slices.bracket,passes,passes]
  induction n generalizing x with
  | zero => rw [dot,dot,dot,ad];grind (ematch := 0)
  | succ n ih =>
    rw [dot,dot,dot,←ih (tail x),ad]
    rw [show tail (fun i => E*x i) = fun i => E*tail x i from rfl]
    grind (ematch := 0)

theorem dotSum {T : Type} (ys : List T) (f : T → Nat → A) (a : Nat → A) (n : Nat) :
    dot a (fun i => Threshold.sum ys (fun j => f j i)) n =
      Threshold.sum ys (fun j => dot a (f j) n) := by
  induction n generalizing f with
  | zero => simp only [dot,Threshold.left]
  | succ i ih =>
    rw [dot,←Threshold.left]
    have e := ih (fun j => tail (f j))
    unfold tail at e
    rw [show tail (fun i => Threshold.sum ys (fun j => f j i)) =
       (fun i => Threshold.sum ys (fun j => f j (i+1))) from rfl,e,Threshold.add]
    rfl

theorem sumNorm {T : Type} (ys : List T) (f : T → A) (c : A) (n : Nat) :
    normalize c n (Threshold.sum ys f) = Threshold.sum ys (fun j => normalize c n (f j)) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [normalize,←Threshold.left,ih];rfl

theorem normalRight (c x y : A) (n : Nat) :
    normalize c n (x*y) = normalize c n x * y := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [normalize,normalize,←mul_assoc,ih]

theorem allInputs (M E : A) (L : Nat → A) (d : Nat) (u : Fin ell → A) (t : Nat) (c : A) :
    normalize c (d+1) (Slices.bracket M L d E (load u) (d+t)) =
      Threshold.sum (List.finRange ell) (fun j =>
        normalize c (d+1) (Slices.bracket M L d E (pulse j.val 1) (d+t)) * u j) := by
  rw [bracketDot]
  unfold load
  rw [dotSum _ (fun j => pulse j.val (u j)),sumNorm]
  apply Ghost.sameSum
  intro j _
  rw [bracketDot,impulse,impulse,← normalRight]
  split <;>simp only [mul_one,zero_mul]
#print axioms allInputs
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Slices Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable {c : K} {D : View K X m} {J N ell : Nat} {rate : Nat → Nat}
variable {W U : Run K} {F G : Seq K X → Seq K X} {s u b v : Nat}
variable (r : Frame K) (x : FamilyT K X)
def weightedRead (D : View K X m) :=
  ∀ {u : Port.Bank K} {f : FamilyT K X} (w : K), D.rep u f →
    D.rep (fun h d i => w*u h d i) (fun l y => w*f l y)
def emptyRead (D : View K X m) := m=0 → ∀ y f, D.rep y f
def zeros (D : View K X m) := D.rep (fun _ _ _ => 0) (fun _ _ => 0)
def labels (D : View K X m) (r : Frame K) (ptr : Nat → Nat)
    (x : FamilyT K X) (a : Fin ell → Op K X) :=
  ∀ i : Fin ell, holds D r (ptr i.val) (fun l => (a i).app (x l))
variable (src : Nat → Nat) (a : Fin ell → Op K X) (L : Nat)
def depth (L ell : Nat) := L+ell-1
def zeroRow (h : 0<m) : Port.Row K := ⟨0,m,fun _ => [],h,Nat.one_dvd _⟩
def pad (K : Type) (m ell p : Nat) : Batch K :=
  if h : 0<m then ⟨[zeroRow h],fun i => if i<ell then src i else p+1⟩
  else ⟨[],fun i => if i<ell then src i else src 0⟩

theorem padded (z : zeros D) (empty : emptyRead D) (he : 0<ell)
    (h : labels D r src x a) :
    let w := pad src K m ell r.p
    Good g (2^k) w.rows r.p r.s ∧
    live D (move c r w.rows) w.ptr (exhibit x (load a)) (depth L ell) := by
  by_cases p : 0<m
  · rw [pad,dite_eq_left p]
    refine ⟨⟨⟨.inl rfl,fun i _ e he => False.elim (List.not_mem_nil he)⟩,trivial⟩,?_⟩
    intro i _
    by_cases e : i<ell
    · have u : exhibit x (load a) i = fun l => (a ⟨i,e⟩).app (x l) := by
        unfold exhibit;rw [loaded a ⟨i,e⟩]
      simp only [e,ite_true,u]
      exact oldH c D r (h ⟨i,e⟩) _
    simp only [ite_eq_right e]
    refine ⟨Nat.le_refl _,?_,?_⟩
    · simp only [move,finalSize,put,ite_true,zeroRow]
    have u : exhibit x (load a) i=fun _ _ => 0 := by
      funext l y;rw [exhibit,vanish a (by omega),Op.zero_apply]
    rw [u]
    change D.rep (Port.run _ [zeroRow p] r.p r.data (r.p+1)) _
    rw [Port.newest];exact z
  rw [pad,dite_eq_right p]
  refine ⟨trivial,?_⟩
  intro i _
  have w := h ⟨if i<ell then i else 0,by split <;>omega⟩
  have e : src (if i<ell then i else 0)=(if i<ell then src i else src 0) := by split <;>rfl
  simp only
  refine ⟨?_,?_,empty (Nat.eq_zero_of_not_pos p) _ _⟩
  · rw [←e];exact w.1
  rw [←e];exact w.2.1

omit [CommRing K] in
theorem padPrice (K : Type) (ell p m J : Nat) (rate : Nat → Nat) :
    bill (scans 1) (pad src K m ell p).rows=m ∧ bill (price J rate) (pad src K m ell p).rows=0 := by
  unfold pad;split
  · simp [zeroRow,scans,price,bill,Row.count,total_const]
  · next e => simp [bill,Nat.eq_zero_of_not_pos e]
#print axioms padded
#print axioms padPrice
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Slices Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable {c : K} {D : View K X m} {J N ell : Nat} {rate : Nat → Nat}
variable {W U : Run K} {F G : Seq K X → Seq K X} {s u b v : Nat}
variable (r : Frame K) (x : FamilyT K X)

variable (left right : Nat → Nat) (L : Nat) (h : 0<m) (u0 v0 : Seq K X) (beta : K)
def shrunk (w : K) (L : Nat) : K :=
  match L with
  | 0 => 1
  | k+1 => shrunk w k * w
theorem normCell (w : K) (i : Nat) (A : Op K X) (f : X → K) (y : X) :
    (normalize (Op.scalar w) i A).app f y = shrunk w i * A.app f y := by
  induction i generalizing A with
  | zero => rw [normalize,shrunk,one_mul]
  | succ i ih => rw [normalize,ih,Op.mul_apply,Op.scalar_apply,shrunk,mul_assoc]

def diff (i : Nat) : Port.Row K :=
  ⟨0,m,fun j => [⟨left (L+i),j,shrunk beta (L+1),0⟩,⟨right (L+i),j,-shrunk beta (L+1),0⟩],
    h,Nat.one_dvd _⟩
local notation "Dif" => diff left right L h beta
def cropped (i : Nat) := normalize (Op.scalar beta) (L+1) (u0 (L+i)-v0 (L+i))
theorem diffOk (scale : weightedRead D) (i : Nat)
    (p : holds D r (left (L+i)) (exhibit x u0 (L+i)))
    (q : holds D r (right (L+i)) (exhibit x v0 (L+i))) :
    Good g (2^k) [(Dif) i] r.p r.s ∧
      holds D (move c r [(Dif) i]) (r.p+1) (exhibit x (cropped L u0 v0 beta) i) := by
  constructor
  · refine ⟨⟨.inl rfl,?_⟩,trivial⟩
    intro a ha e he
    rcases List.mem_cons.mp he with rfl|u
    · exact ⟨p.1,Nat.lt_of_lt_of_eq ha p.2.1.symm,Nat.pow_pos (by decide)⟩
    obtain rfl := List.mem_singleton.mp u
    exact ⟨q.1,Nat.lt_of_lt_of_eq ha q.2.1.symm,Nat.pow_pos (by decide)⟩
  refine ⟨Nat.le_refl _,?_,?_⟩
  · simp only [move,finalSize,put,ite_true,diff]
  let a := shrunk beta (L+1)
  have e : exhibit x (cropped L u0 v0 beta) i =
      fun l y => a*(exhibit x u0 (L+i) l y) +
       (if true=true then -(a*(exhibit x v0 (L+i) l y)) else a*(exhibit x v0 (L+i) l y)) := by
    funext l y;rw [exhibit,cropped,normCell,Op.sub_apply];unfold exhibit a;grind
  rw [e]
  refine D.combine true (scale a p.2.2) (scale a q.2.2) ?_
  intro l d j _
  simp only [move,Port.newest,diff,Port.Row.eval,ite_true,Port.sumEdges,Window.arithmetic,Nat.xor_zero,
    add_zero,a]
  grind
#print axioms diffOk
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Slices Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable {c : K} {D : View K X m} {J N ell : Nat} {rate : Nat → Nat}
variable {W U : Run K} {F G : Seq K X → Seq K X} {s u b v : Nat}
variable (r : Frame K) (x : FamilyT K X)

variable (left right : Nat → Nat) (L : Nat) (h : 0<m) (u0 v0 : Seq K X) (beta : K)

local notation "Dif" => diff left right L h beta
def extract (ell : Nat) := (List.range ell).map (Dif)
def outAt (p i : Nat) := p+i+1
local notation "Rows" => extract left right L h beta
theorem extractOk (scale : weightedRead D)
    (p : live D r left (exhibit x u0) (depth L ell))
    (q : live D r right (exhibit x v0) (depth L ell)) :
    Good g (2^k) ((Rows) ell) r.p r.s ∧
      ∀ i, i<ell → holds D (move c r ((Rows) ell)) (outAt r.p i)
        (exhibit x (cropped L u0 v0 beta) i) := by
  induction ell with
  | zero => exact ⟨trivial,fun _ he => by omega⟩
  | succ n ih =>
    have a := ih (fun i hi => p i (by unfold depth at *;omega))
      (fun i hi => q i (by unfold depth at *;omega))
    let z := (Rows) n
    let y := move c r z
    have ht : L+n ≤ depth L (n+1) := by unfold depth;omega
    have b := diffOk (k:=k) (g:=g) (c:=c) y x left right L h u0 v0 beta scale n
      (oldH c D r (p _ ht) z) (oldH c D r (q _ ht) z)
    have e : (Rows) (n+1) = z++[(Dif) n] := by
      rw [extract,List.range_succ,List.map_append];rfl
    rw [e,compose]
    refine ⟨append_good a.1 b.1,?_⟩
    intro i hi
    by_cases lt : i<n
    · exact oldH c D y (a.2 _ lt) _
    have eq : outAt r.p i=y.p+1 := by
      have l : z.length=n := by simp [z,extract]
      change r.p+i+1=r.p+z.length+1
      omega
    rw [eq];exact (show i=n by omega).symm ▸ b.2

theorem extractPrice (ell J : Nat) (rate : Nat → Nat) :
    bill (scans 1) ((Rows) ell)=ell*(3*m) ∧
    bill (price J rate) ((Rows) ell)=0 := by
  induction ell with
  | zero => exact ⟨(Nat.zero_mul _).symm,rfl⟩
  | succ n ih =>
    unfold extract at *
    rw [List.range_succ,List.map_append,List.map_singleton,append_fee,append_fee,ih.1,ih.2,Nat.succ_mul n]
    simp only [bill,diff,price,scans,Row.count,ite_true,List.length_cons,List.length_nil,total_const,
      Nat.one_mul,Nat.add_zero,Nat.zero_add]
    constructor <;>first|trivial|omega
#print axioms extractOk
#print axioms extractPrice
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Slices Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable {c : K} {D : View K X m} {J N ell : Nat} {rate : Nat → Nat}
variable {W U : Run K} {F G : Seq K X → Seq K X} {s u b v : Nat}
variable (r : Frame K) (x : FamilyT K X)

variable (L : Nat) (beta : K) (src : Nat → Nat) (a : Fin ell → Op K X)
def packRun (m ell : Nat) (W U : Run K) : Run K := fun src p =>
  let z := pad src K m ell p
  let p' := p+z.rows.length
  let w := W z.ptr p'
  let u := U z.ptr (p'+w.rows.length)
  let p1 := p'+w.rows.length+u.rows.length
  let out : Batch K := if h : 0<m then ⟨extract w.ptr u.ptr L h beta ell,outAt p1⟩
                       else ⟨[],z.ptr⟩
  ⟨z.rows++(w.rows++(u.rows++out.rows)),out.ptr⟩
def acts (c : K) (D : View K X m) (g k : Nat) (ell : Nat) (W : Run K)
    (F : (Fin ell → Op K X) → Fin ell → Op K X) :=
  ∀ (r : Frame K) (x : FamilyT K X) (src : Nat → Nat) (a : Fin ell → Op K X),
    labels D r src x a →
    let z := W src r.p
    Good g (2^k) z.rows r.p r.s ∧ labels D (move c r z.rows) z.ptr x (F a)
theorem packAction (h : runs c D g k (depth L ell) W F) (j : runs c D g k (depth L ell) U G)
    (scale : weightedRead D) (empty : emptyRead D) (z : zeros D) (he : 0<ell) :
    acts c D g k ell (packRun L beta m ell W U)
      (fun a i => cropped L (F (load a)) (G (load a)) beta i.val) := by
  intro r x src a ok
  let a0 := pad src K m ell r.p
  let r0 := move c r a0.rows
  let a1 := W a0.ptr r0.p
  let r1 := move c r0 a1.rows
  let a2 := U a0.ptr r1.p
  let r2 := move c r1 a2.rows
  have init := padded (g:=g) (k:=k) (c:=c) r x src a L z empty he ok
  have w := h r0 x a0.ptr (load a) init.2
  have u := j r1 x a0.ptr (load a) (fun i hi => oldH c D r0 (init.2 i hi) a1.rows)
  have t : live D r2 a1.ptr (exhibit x (F (load a))) (depth L ell) :=
    fun i hi => oldH c D r1 (w.2 i hi) a2.rows
  simp only [packRun,compose]
  split
  · next pos =>
    have f := extractOk (g:=g) (k:=k) (ell:=ell) (c:=c) r2 x a1.ptr a2.ptr L pos
      (F (load a)) (G (load a)) beta scale t u.2
    exact ⟨append_good init.1 (append_good w.1 (append_good u.1 f.1)),fun i => f.2 i.val i.isLt⟩
  · next no =>
    refine ⟨append_good init.1 (append_good w.1 (append_good u.1 trivial)),?_⟩
    intro i
    have o := oldH c D r1 (oldH c D r0 (init.2 i.val (by unfold depth;omega)) a1.rows) a2.rows
    exact ⟨o.1,o.2.1,empty (Nat.eq_zero_of_not_pos no) _ _⟩
theorem packSpend (h : spends J rate W s b) (j : spends J rate U u v) :
    spends J rate (packRun L beta m ell W U) (m+(s+(u+ell*(3*m)))) (0+(b+(v+0))) := by
  intro src p
  simp only [packRun,append_fee,(h _ _).1,(h _ _).2,(j _ _).1,(j _ _).2,
    (padPrice _ K _ _ _ J rate).1,(padPrice _ K _ _ _ J rate).2]
  split
  · next pos =>
    rw [(extractPrice _ _ _ pos beta _ J rate).1,(extractPrice _ _ _ pos beta _ J rate).2];trivial
  · next no => simp [bill,Nat.eq_zero_of_not_pos no]
#print axioms packAction
#print axioms packSpend
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Slices Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable {c : K} {D : View K X m} {J N ell : Nat} {rate : Nat → Nat}
variable {W U : Run K} {F G : Seq K X → Seq K X} {s u b v : Nat}
variable (r : Frame K) (x : FamilyT K X)

variable (L : Nat) (beta : K)
variable (link : Nat → Op K X) (M E : Op K X)
def occupy (m ell : Nat) (inv start dir stop : Run K) : Run K :=
  let core := after (after inv start) dir
  packRun L beta m ell (after core stop) (after stop core)
theorem occupyAction {start stop : Run K}
    (hin : runs c D g k (depth L ell) W (inverse link L))
    (hm : runs c D g k (depth L ell) start (fun a i => M*a i))
    (hout : runs c D g k (depth L ell) U (direct link L))
    (he : runs c D g k (depth L ell) stop (fun a i => E*a i))
    (scale : weightedRead D) (empty : emptyRead D) (z : zeros D) (hel : 0<ell) :
    acts c D g k ell (occupy L beta m ell W start U stop)
      (fun a i => Threshold.sum (List.finRange ell) (fun j =>
        normalize (Op.scalar beta) (L+1) (Slices.bracket M link L E (pulse j.val 1) (L+i.val)) * a j)) := by
  have core := (hin.thenDo hm).thenDo hout
  have main : runs c D g k (depth L ell) (after (after W start) U) (Slices.applyLayers M link L) := by
    simpa only [passEq] using core
  have t := packAction L beta (main.thenDo he) (he.thenDo main) scale empty z hel
  simp only [← allInputs]
  exact t

theorem occupyPrice {start stop : Run K} {a e l d : Nat}
    (hin : spends J rate W s b)
    (hm : spends J rate start a l)
    (hout : spends J rate U u v)
    (he : spends J rate stop e d) :
    spends J rate (occupy L beta m ell W start U stop)
      (m+2*(s+u+a+e)+ell*(3*m)) (2*(b+v+l+d)) := by
  have core := (hin.thenDo hm).thenDo hout
  have w := packSpend (m:=m) (ell:=ell) L beta (core.thenDo he) (he.thenDo core)
  rw [show m+(s+a+u+e+(e+(s+a+u)+ell*(3*m)))=m+2*(s+u+a+e)+ell*(3*m) by omega,
      show 0+(b+l+v+d+(d+(b+l+v)+0))=2*(b+v+l+d) by omega] at w
  exact w
#print axioms occupyAction
#print axioms occupyPrice
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.code (w:=w) v q bH pidx d back (hs) j low rad (2*g0) g0
local notation "Run" => v.layerBox q a fit cut d bH j room useRow z s low rad
local notation "Act" => v.layerSum q a fit cut d bH
local notation "ActAt" => v.layerAt q a fit cut d
local notation "Cov" => v.ranked q bH j
local notation "DRun" => (Run) back
local notation "DAct" => (Act) back
local notation "RB" => v.ranked q bH j
variable (hb : 0<bH) (hd : rad=0 ∨ 2≤rad) (hc : s.c=v.half)
variable (xs : List (Command q)) (J : Nat) (rate : Nat → Nat)
local notation "BX" => v.tapeBox q a fit cut d bH j room useRow z s low rad
local notation "AX" => v.tapeAction q a fit cut d bH j low rad
local notation "VOL" => J*(Whole)*rate w
open Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
variable (clock : Nat)
local notation "Rad" => usedRadius bH j clock
local notation "Mask" => realCut bH j clock
local notation "G" => v.allGrade q (w:=w) low bH j
local notation "Cut" => CutAt.T (K:=K) (Mask) (G)
local notation "Total" => v.resident q (w:=w) bH j low (Rad)
local notation "BV" => v.layerBox q a fit cut d bH j room useRow z s low (Rad)
local notation "Obs" => v.readView q bH j (w:=w) low (Rad) (2*g0)
variable (lg : 484 ≤ 2^bH) (wide : Series.density j ^ 7 ≤ 2^bH)
variable (inverse : Bool) (ptr : Nat → Nat) (Lmax : Nat)
local notation "Order" => fun t : Command q => (BV) (Prod.fst t) (Prod.snd t)
local notation "Charged" => fun t : Command q => (Cut) * ((Act) (Prod.fst t) (Fin.val (Prod.snd t))) * (Cut)
local notation "Shader" => Ribbon.chain inverse ptr (Order) xs Lmax
local notation "US" => v.unitScans q a fit cut d bH j room useRow z s low (Rad)
local notation "RC" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock inverse ptr Lmax
local notation "CL" => v.chargedLink q a fit cut d bH j low back clock
variable (last : Bool)
local notation "End" => v.endBox q (w:=w) (g0:=g0) a cut d back
local notation "Start" => (End) false bH low j (Rad) s
local notation "Stop" => (End) true bH low j (Rad) s
local notation "Sum" => v.endSum q (w:=w) a cut d back
variable (ell : Nat)
local notation "ellN" => Ribbon.depth (Shared.count q) ell
local notation "Rib" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock
local notation "CE" => v.chargedEnd q (w:=w) a cut d bH j low back clock
theorem zeroView : Ribbon.zeros (Obs) := fun _ _ _ _ _ _ _ _ _ => rfl
theorem scaleView : Ribbon.weightedRead (Obs) := by
  intro y f w h b p hp x ok hx l n hn
  exact congrArg (w * ·) (h b p hp x ok hx l n hn)

def bandRun := Ribbon.occupy (Shared.count q) v.half (Total) ell
  (fun ptr => (Rib) true ptr (ellN)) (Ribbon.pointwise (Start) (ellN))
  (fun ptr => (Rib) false ptr (ellN)) (Ribbon.pointwise (Stop) (ellN))

def paidEnd (u t : Nat) := Paths.normalize (Op.scalar v.half) (Shared.count q+1)
  (v.signedArm q a fit cut d bH j low back clock (Slices.pulse u 1) (Shared.count q+t))

local notation "BRun" => v.bandRun q a fit cut d bH j room useRow z s low back clock ell
local notation "PE" => v.paidEnd q a fit cut d bH j low back clock
include lg wide hc in
theorem bandActs (hel : 0<ell) :
    Ribbon.acts s.c (Obs) g0 (2*g0) ell (BRun)
      (fun a t => Threshold.sum (List.finRange ell) (fun u => (PE) u.val t.val * a u)) := by
  have stable : Ribbon.stable (Obs) := v.readStable q (w:=w) (g0:=g0) bH j low clock
  refine Ribbon.occupyAction (Shared.count q) v.half (CL) ((CE) false) ((CE) true) ?_
    (Ribbon.pointwiseRuns (Start) ((CE) false) stable
      (v.endVisible q a cut d bH j s low back clock lg wide false)) ?_
    (Ribbon.pointwiseRuns (Stop) ((CE) true) stable
      (v.endVisible q a cut d bH j s low back clock lg wide true))
    (v.scaleView q bH j low clock) (v.noRank q bH j low clock) (v.zeroView q bH j low clock) hel
  · intro r f ptr a0 hr
    exact v.ribbonRead q a fit cut d bH j room useRow z s f low back hc clock lg wide true ptr (ellN) r a0 hr
  intro r f ptr a0 hr
  exact v.ribbonRead q a fit cut d bH j room useRow z s f low back hc clock lg wide false ptr (ellN) r a0 hr
#print axioms bandActs
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.code (w:=w) v q bH pidx d back (hs) j low rad (2*g0) g0
local notation "Run" => v.layerBox q a fit cut d bH j room useRow z s low rad
local notation "Act" => v.layerSum q a fit cut d bH
local notation "ActAt" => v.layerAt q a fit cut d
local notation "Cov" => v.ranked q bH j
local notation "DRun" => (Run) back
local notation "DAct" => (Act) back
local notation "RB" => v.ranked q bH j
variable (hb : 0<bH) (hd : rad=0 ∨ 2≤rad) (hc : s.c=v.half)
variable (xs : List (Command q)) (J : Nat) (rate : Nat → Nat)
local notation "BX" => v.tapeBox q a fit cut d bH j room useRow z s low rad
local notation "AX" => v.tapeAction q a fit cut d bH j low rad
local notation "VOL" => J*(Whole)*rate w
open Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
variable (clock : Nat)
local notation "Rad" => usedRadius bH j clock
local notation "Mask" => realCut bH j clock
local notation "G" => v.allGrade q (w:=w) low bH j
local notation "Cut" => CutAt.T (K:=K) (Mask) (G)
local notation "Total" => v.resident q (w:=w) bH j low (Rad)
local notation "BV" => v.layerBox q a fit cut d bH j room useRow z s low (Rad)
local notation "Obs" => v.readView q bH j (w:=w) low (Rad) (2*g0)
variable (lg : 484 ≤ 2^bH) (wide : Series.density j ^ 7 ≤ 2^bH)
variable (inverse : Bool) (ptr : Nat → Nat) (Lmax : Nat)
local notation "Order" => fun t : Command q => (BV) (Prod.fst t) (Prod.snd t)
local notation "Charged" => fun t : Command q => (Cut) * ((Act) (Prod.fst t) (Fin.val (Prod.snd t))) * (Cut)
local notation "Shader" => Ribbon.chain inverse ptr (Order) xs Lmax
local notation "US" => v.unitScans q a fit cut d bH j room useRow z s low (Rad)
local notation "RC" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock inverse ptr Lmax
local notation "CL" => v.chargedLink q a fit cut d bH j low back clock
variable (last : Bool)
local notation "End" => v.endBox q (w:=w) (g0:=g0) a cut d back
local notation "Start" => (End) false bH low j (Rad) s
local notation "Stop" => (End) true bH low j (Rad) s
local notation "Sum" => v.endSum q (w:=w) a cut d back
variable (ell : Nat)
local notation "ellN" => Ribbon.depth (Shared.count q) ell
local notation "Rib" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock
local notation "CE" => v.chargedEnd q (w:=w) a cut d bH j low back clock
local notation "TF" => v.trackFee q a fit cut d bH j room useRow z s low (Rad) back
private theorem clearEnds {K : Type} {J num s a b c : Nat} {rate : Nat → Nat} {program : Ribbon.Run K}
    (h : Ribbon.spends J rate program s (2*(c+c+num*a+num*b))) (ha : a=0) (hb : b=0) :
    Ribbon.spends J rate program s (4*c) := by
  simp only [ha,hb,Nat.mul_zero,Nat.add_zero] at h
  rw [show ∀ y:Nat,2*(y+y)=4*y by intro y;omega] at h
  exact h
theorem bandPrice :
    let scans := (ellN)*((TF)+Shared.count q*(3*(Total)))
    let charge := (ellN)*(Shared.ticks q*(if back then 32 else 272)*(J*(Total)*rate w))
    Ribbon.spends J rate (v.bandRun q a fit cut d bH j room useRow z s low back clock ell)
      ((Total)+2*(scans+scans+((ellN)+1)*(Start).fee+((ellN)+1)*(Stop).fee)+ell*(3*(Total)))
      (4*charge) := by
  have h := Ribbon.occupyPrice (m:=(Total)) (ell:=ell) (Shared.count q) v.half
    (fun ptr p => v.ribbonPrice q a fit cut d bH j room useRow z s low back J rate clock true ptr (ellN) p)
    (Ribbon.pointwisePrice (Start) J rate (ellN))
    (fun ptr p => v.ribbonPrice q a fit cut d bH j room useRow z s low back J rate clock false ptr (ellN) p)
    (Ribbon.pointwisePrice (Stop) J rate (ellN))
  have c (last : Bool) := (v.endPrice (w:=w) (g0:=g0) q a cut d back last bH low j (Rad) s J rate).2
  exact clearEnds h (c false) (c true)
#print axioms bandPrice
end EntryClock.Instance

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable {c : K} {D : View K X m} {J N : Nat} {rate : Nat → Nat}
variable {W U : Run K} {F G : Seq K X → Seq K X} {s u b v : Nat}
variable (left right : Nat → Nat) (pos : 0<m)
local notation "Plus" => augment (Port.Box.skip (K:=K) (k:=0) (g:=0)) false pos
def addPairs (K : Type) [CommRing K] (p : Nat) : Nat → Batch K
  | 0 => ⟨augment (Port.Box.skip (K:=K) (k:=0) (g:=0)) false pos p (left 0) (right 0),
           Port.put left 0 (p+1)⟩
  | i+1 =>
    let z := addPairs K p i
    let q := p+z.rows.length
    ⟨z.rows++augment (Port.Box.skip (K:=K) (k:=0) (g:=0)) false pos q (left (i+1)) (right (i+1)),
      Port.put z.ptr (i+1) (q+1)⟩
variable (r : Frame K) (x : FamilyT K X) (a d : Seq K X)
theorem addAction (h : live D r left (exhibit x a) N) (j : live D r right (exhibit x d) N) :
    let z := addPairs left right pos K r.p N
    Good g (2^k) z.rows r.p r.s ∧ live D (move c r z.rows) z.ptr (exhibit x (fun i => a i+d i)) N := by
  have t : embeds c D (Port.Box.skip (k:=k) (g:=g)) 1 := by
    intro f u h
    have a : (fun l => (1 : Op K X).app (f l))=f := by funext i y;rw [Op.one_apply]
    rw [a];exact h
  have one (q : Frame K) (i : Nat) (l : holds D q (left i) (exhibit x a i))
      (u : holds D q (right i) (exhibit x d i)) :
      let w := (Plus) q.p (left i) (right i)
      Good g (2^k) w q.p q.s ∧ holds D (move c q w) (q.p+1) (exhibit x (fun i => a i+d i) i) := by
    have e : step false (1 : Op K X) (exhibit x a i) (exhibit x d i)=exhibit x (fun i => a i+d i) i := by
      funext j y
      simp only [step,exhibit,Op.add_apply,Op.one_apply];grind
    rw [←e]
    exact ⟨augmentGood D (Port.Box.skip (k:=k) (g:=g)) false q pos l u,
      augmentRead c D _ false q pos 1 t l u⟩
  induction N with
  | zero =>
    have e := one r 0 (h 0 (by omega)) (j 0 (by omega))
    refine ⟨e.1,?_⟩
    intro i hi;obtain rfl := Nat.eq_zero_of_le_zero hi;exact e.2
  | succ i ih =>
    let z := addPairs left right pos K r.p i
    have e := ih (fun v hv => h v (by omega)) (fun v hv => j v (by omega))
    have y := one _ (i+1) (oldH c D r (h _ (Nat.le_refl _)) z.rows)
      (oldH c D r (j _ (Nat.le_refl _)) z.rows)
    refine ⟨append_good e.1 y.1,?_⟩
    intro t ht
    simp only [addPairs,compose]
    by_cases le : t=i+1
    · subst t;rw [Port.put,ite_eq_left rfl];exact y.2
    rw [Port.put,ite_eq_right le]
    exact oldH c D _ (e.2 t (by omega)) _
#print axioms addAction
def plus (m N : Nat) (W U : Run K) : Run K := fun src p =>
  let w := W src p
  let u := U src (p+w.rows.length)
  let p' := p+w.rows.length+u.rows.length
  let res := if pos : 0<m then addPairs w.ptr u.ptr pos K p' N
             else (⟨[],w.ptr⟩ : Batch K)
  ⟨w.rows++(u.rows++res.rows),res.ptr⟩
theorem runs.plusPair (h : runs c D g k N W F) (j : runs c D g k N U G)
    (empty : m=0 → ∀ y f, D.rep y f) :
    runs c D g k N (plus m N W U) (fun a i => F a i+G a i) := by
  intro r x src a ok
  let w := W src r.p
  let r1 := move c r w.rows
  let u := U src r1.p
  let r2 := move c r1 u.rows
  have l := h r x src a ok
  have y := j r1 x src a (fun i hi => oldH c D r (ok i hi) w.rows)
  have z : live D r2 w.ptr (exhibit x (F a)) N :=
    fun i hi => oldH c D r1 (l.2 i hi) u.rows
  simp only [plus,compose]
  split
  · next pos =>
    have f := addAction (g:=g) (k:=k) (c:=c) (D:=D) w.ptr u.ptr pos r2 x (F a) (G a) z y.2
    exact ⟨append_good l.1 (append_good y.1 f.1),f.2⟩
  · next no =>
    refine ⟨append_good l.1 (append_good y.1 trivial),?_⟩
    intro i hi
    exact ⟨(z i hi).1,(z i hi).2.1,empty (Nat.eq_zero_of_not_pos no) _ _⟩

theorem addPrice (left right : Nat → Nat) (pos : 0<m) (p N J : Nat) (rate : Nat → Nat) :
    bill (scans 1) (addPairs left right pos K p N).rows=(N+1)*(3*m) ∧
    bill (price J rate) (addPairs left right pos K p N).rows=0 := by
  have e := augmentCost (Port.Box.skip (K:=K) (g:=0) (k:=0)) false pos J rate
  induction N with
  | zero =>
    simp only [addPairs,(e _ _ _).1,(e _ _ _).2]
    change 0+3*m=(0+1)*(3*m) ∧ (0:Nat)=0
    omega
  | succ i ih =>
    simp only [addPairs,append_fee,(e _ _ _).1,(e _ _ _).2,ih]
    change _+(0+3*m)=_ ∧ 0+0=0
    rw [Nat.succ_mul (i+1)];omega

theorem spends.plusPair (h : spends J rate W s b) (j : spends J rate U u v) :
    spends J rate (plus m N W U) (s+(u+(N+1)*(3*m))) (b+(v+0)) := by
  intro src p
  simp only [plus,append_fee,(h _ _).1,(h _ _).2,(j _ _).1,(j _ _).2]
  split
  · next pos =>
    rw [(addPrice (K:=K) _ _ pos _ _ J rate).1,(addPrice (K:=K) _ _ pos _ _ _ _).2];trivial
  · next no => simp [bill,Nat.eq_zero_of_not_pos no]
#print axioms runs.plusPair
#print axioms spends.plusPair
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Slices Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable {c : K} {D : View K X m} {J N ell : Nat} {rate : Nat → Nat}
variable {W U : Run K} {F G : (Fin ell → Op K X) → Fin ell → Op K X}
theorem labels.asLive {src : Nat → Nat} {r : Frame K} {x : FamilyT K X} {a : Fin ell → Op K X}
    (h : labels D r src x a) (he : 0<ell) :
    live D r src (exhibit x (load a)) (ell-1) := by
  intro i hi
  have j : i<ell := by omega
  change holds D r (src i) (fun l => (load a i).app (x l))
  rw [loaded a (⟨i,j⟩ : Fin ell)]
  exact h ⟨i,j⟩
theorem acts.thenDo (h : acts c D g k ell W F) (j : acts c D g k ell U G) :
    acts c D g k ell (after W U) (fun a => G (F a)) := by
  intro r x src a ok
  have l := h r x src a ok
  have y := j _ _ _ _ l.2
  simp only [after,compose]
  exact ⟨append_good l.1 y.1,y.2⟩
theorem pointLabels (B : Port.Box K k m g) (A : Op K X)
    (st : stable D) (he : embeds c D B A) (hel : 0<ell) :
    acts c D g k ell (pointwise B (ell-1)) (fun a i => A*a i) := by
  intro r x src a ok
  have e := pointwiseRuns B A st he r x src (load a) (ok.asLive hel)
  refine ⟨e.1,?_⟩
  intro i
  have v := e.2 i.val (by omega)
  change holds D _ _ (fun l => (A * load a i.val).app (x l)) at v
  rw [loaded] at v
  exact v
theorem acts.plusPair (h : acts c D g k ell W F) (j : acts c D g k ell U G)
    (empty : emptyRead D) (hel : 0<ell) :
    acts c D g k ell (plus m (ell-1) W U) (fun a i => F a i+G a i) := by
  intro r x src a ok
  let w := W src r.p
  let r1 := move c r w.rows
  let u := U src r1.p
  let r2 := move c r1 u.rows
  have l := h r x src a ok
  have y := j r1 x src a (fun i => oldH c D r (ok i) w.rows)
  have z : labels D r2 w.ptr x (F a) := fun i => oldH c D r1 (l.2 i) u.rows
  simp only [plus,compose]
  split
  · next pos =>
    have f := addAction (g:=g) (k:=k) (c:=c) (D:=D) w.ptr u.ptr pos r2 x
      (load (F a)) (load (G a)) (z.asLive hel) (y.2.asLive hel)
    refine ⟨append_good l.1 (append_good y.1 f.1),?_⟩
    intro i
    have v := f.2 i.val (by omega)
    change holds D _ _ (fun l => (load (F a) i.val + load (G a) i.val).app (x l)) at v
    rw [loaded, loaded] at v
    exact v
  · next no =>
    refine ⟨append_good l.1 (append_good y.1 trivial),?_⟩
    intro i
    exact ⟨(z i).1,(z i).2.1,empty (Nat.eq_zero_of_not_pos no) _ _⟩
#print axioms acts.plusPair
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Slices Threshold
variable {A : Type} [Ring A] {ell : Nat}
theorem exchangeSum {M T : Type} (xs : List M) (ys : List T) (f : M → T → A) :
    sum xs (fun i => sum ys (f i)) = sum ys (fun j => sum xs (fun i => f i j)) := by
  induction xs with
  | nil => simp only [sum,Threshold.zeroes]
  | cons i is ih => simp only [sum,ih,Threshold.add]
local notation "all" => List.finRange ell
def pipe (M B : A) (front rear : Nat → Nat → A) (j t k : Nat) :=
  ((if t=k then B else 0) + rear t k * M) * front j t
def linkSum (front : Nat → Nat → A) (a : Fin ell → A) (t : Fin ell) :=
  sum (all) (fun i => front i.val t.val * a i)
theorem pipeSum (M B : A) (front rear : Nat → Nat → A) (a : Fin ell → A) (k : Fin ell) :
    B * linkSum front a k + linkSum rear (fun t => M * linkSum front a t) k =
      sum (all) (fun j => sum (all) (fun t => pipe M B front rear j.val t.val k.val * a j)) := by
  have bypass (j : Fin ell) :
      sum (all) (fun t => (if t.val=k.val then B else 0) * (front j.val t.val * a j)) =
        B*(front j.val k.val * a j) := by
    have e (t : Fin ell) :
        (if t.val=k.val then B else 0) * (front j.val t.val * a j) =
        pulse t.val (B * (front j.val t.val * a j)) k.val := by
      unfold pulse;split <;> split <;> first | rfl | omega | rw [zero_mul]
    simp only [e]
    exact loaded (fun t : Fin ell => B*(front j.val t.val * a j)) k
  have dist (x y z : A) : (x+y)*z=x*z+y*z := by grind
  simp only [linkSum,pipe,mul_assoc,dist,←Threshold.add,←Threshold.left,bypass]
  rw [exchangeSum (all) (all) (fun t j => rear t.val k.val * (M*(front j.val t.val * a j)))]
#print axioms pipeSum
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance.Ribbon
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Slices Port Port.Box
variable {K X : Type} [CommRing K] {k m g : Nat}
variable {c : K} {D : View K X m} {J N ell : Nat} {rate : Nat → Nat}
def flow (m ell : Nat) (front bypass middle rear : Run K) :=
  after front (plus m (ell-1) bypass (after middle rear))
variable {front bypass middle rear : Run K}
theorem flowActs {M B : Op K X} {f r : Nat → Nat → Op K X}
    (hf : acts c D g k ell front (linkSum f))
    (hb : acts c D g k ell bypass (fun a i => B*a i))
    (hm : acts c D g k ell middle (fun a i => M*a i))
    (hr : acts c D g k ell rear (linkSum r))
    (em : emptyRead D) (hel : 0<ell) :
    acts c D g k ell (flow m ell front bypass middle rear)
      (fun a k' => Threshold.sum (List.finRange ell) (fun j => Threshold.sum (List.finRange ell)
        (fun t => pipe M B f r j.val t.val k'.val * a j))) := by
  simp only [←pipeSum]
  exact hf.thenDo (hb.plusPair (hm.thenDo hr) em hel)

variable {f r l d : Nat}
theorem flowBill (hf : spends J rate front f l) (hr : spends J rate rear r d)
    (hb : spends J rate bypass (ell*(m+m)) 0)
    (hm : spends J rate middle (ell*(m+m)) 0) (he : 0<ell) :
    spends J rate (flow m ell front bypass middle rear) (f+r+ell*(7*m)) (l+d) := by
  have a := hf.thenDo (hb.plusPair (m:=m) (N:=ell-1) (hm.thenDo hr))
  rw [show ell-1+1=ell by omega,show f+(ell*(m+m)+(ell*(m+m)+r+ell*(3*m)))=f+r+ell*(7*m) by
      rw [Nat.mul_add ell m m,Nat.mul_left_comm ell 3 m,Nat.mul_left_comm ell 7 m]
      omega] at a
  simpa only [flow,Nat.zero_add,Nat.add_zero] using a
#print axioms flowActs
#print axioms flowBill
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.code (w:=w) v q bH pidx d back (hs) j low rad (2*g0) g0
local notation "Run" => v.layerBox q a fit cut d bH j room useRow z s low rad
local notation "Act" => v.layerSum q a fit cut d bH
local notation "ActAt" => v.layerAt q a fit cut d
local notation "Cov" => v.ranked q bH j
local notation "DRun" => (Run) back
local notation "DAct" => (Act) back
local notation "RB" => v.ranked q bH j
variable (hb : 0<bH) (hd : rad=0 ∨ 2≤rad) (hc : s.c=v.half)
variable (xs : List (Command q)) (J : Nat) (rate : Nat → Nat)
local notation "BX" => v.tapeBox q a fit cut d bH j room useRow z s low rad
local notation "AX" => v.tapeAction q a fit cut d bH j low rad
local notation "VOL" => J*(Whole)*rate w
open Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
variable (clock : Nat)
local notation "Rad" => usedRadius bH j clock
local notation "Mask" => realCut bH j clock
local notation "G" => v.allGrade q (w:=w) low bH j
local notation "Cut" => CutAt.T (K:=K) (Mask) (G)
local notation "Total" => v.resident q (w:=w) bH j low (Rad)
local notation "BV" => v.layerBox q a fit cut d bH j room useRow z s low (Rad)
local notation "Obs" => v.readView q bH j (w:=w) low (Rad) (2*g0)
variable (lg : 484 ≤ 2^bH) (wide : Series.density j ^ 7 ≤ 2^bH)
variable (inverse : Bool) (ptr : Nat → Nat) (Lmax : Nat)
local notation "Order" => fun t : Command q => (BV) (Prod.fst t) (Prod.snd t)
local notation "Charged" => fun t : Command q => (Cut) * ((Act) (Prod.fst t) (Fin.val (Prod.snd t))) * (Cut)
local notation "Shader" => Ribbon.chain inverse ptr (Order) xs Lmax
local notation "US" => v.unitScans q a fit cut d bH j room useRow z s low (Rad)
local notation "RC" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock inverse ptr Lmax
local notation "CL" => v.chargedLink q a fit cut d bH j low back clock
variable (last : Bool)
local notation "End" => v.endBox q (w:=w) (g0:=g0) a cut d back
local notation "Start" => (End) false bH low j (Rad) s
local notation "Stop" => (End) true bH low j (Rad) s
local notation "Sum" => v.endSum q (w:=w) a cut d back
variable (ell : Nat)
local notation "ellN" => Ribbon.depth (Shared.count q) ell
local notation "Rib" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock
local notation "CE" => v.chargedEnd q (w:=w) a cut d bH j low back clock
local notation "Front" => v.bandRun q a fit cut d bH j room useRow z s low false clock ell
local notation "Rear" => v.bandRun q a fit cut d bH j room useRow z s low true clock ell
local notation "Side" => Mid.program (w:=w) v q bH j low (Rad) (homeList bH) g0
local notation "Oper" => Mid.go v q d (homeList bH) fit
local notation "Paid" => v.paidEnd q a fit cut d bH j low
variable (size : 64*bH ≤ q.D)
def duet := Ribbon.flow (Total) ell (Front) (Ribbon.pointwise ((Side) true) (ell-1))
    (Ribbon.pointwise ((Side) false) (ell-1)) (Rear)
local notation "Pair" => v.duet q a fit cut d bH j room useRow z s low clock ell
include lg wide hc size in
theorem duetActs (hel : 0<ell) :
    Ribbon.acts s.c (Obs) g0 (2*g0) ell (Pair)
      (fun a k' => Threshold.sum (List.finRange ell) (fun j' => Threshold.sum (List.finRange ell)
        (fun t => Ribbon.pipe ((Oper) false) ((Oper) true) ((Paid) false clock) ((Paid) true clock)
          j'.val t.val k'.val * a j'))) := by
  have st : Ribbon.stable (Obs) := v.readStable q (w:=w) (g0:=g0) bH j low clock
  have mid (flag : Bool) : Ribbon.embeds s.c (Obs) ((Side) flag) ((Oper) flag) :=
    fun x src h => Mid.runs v q bH s.c src x j low (Rad) d (homeList bH) fit
      (distinctHomes bH) (insideHomes bH) size room flag h
  exact Ribbon.flowActs (f:=(Paid) false clock) (r:=(Paid) true clock)
    (v.bandActs q a fit cut d bH j room useRow z s low false hc clock lg wide ell hel)
    (Ribbon.pointLabels ((Side) true) ((Oper) true) st (mid true) hel)
    (Ribbon.pointLabels ((Side) false) ((Oper) false) st (mid false) hel)
    (v.bandActs q a fit cut d bH j room useRow z s low true hc clock lg wide ell hel)
    (v.noRank q bH j low clock) hel
#print axioms duetActs
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.code (w:=w) v q bH pidx d back (hs) j low rad (2*g0) g0
local notation "Run" => v.layerBox q a fit cut d bH j room useRow z s low rad
local notation "Act" => v.layerSum q a fit cut d bH
local notation "ActAt" => v.layerAt q a fit cut d
local notation "Cov" => v.ranked q bH j
local notation "DRun" => (Run) back
local notation "DAct" => (Act) back
local notation "RB" => v.ranked q bH j
variable (hb : 0<bH) (hd : rad=0 ∨ 2≤rad) (hc : s.c=v.half)
variable (xs : List (Command q)) (J : Nat) (rate : Nat → Nat)
local notation "BX" => v.tapeBox q a fit cut d bH j room useRow z s low rad
local notation "AX" => v.tapeAction q a fit cut d bH j low rad
local notation "VOL" => J*(Whole)*rate w
open Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
variable (clock : Nat)
local notation "Rad" => usedRadius bH j clock
local notation "Mask" => realCut bH j clock
local notation "G" => v.allGrade q (w:=w) low bH j
local notation "Cut" => CutAt.T (K:=K) (Mask) (G)
local notation "Total" => v.resident q (w:=w) bH j low (Rad)
local notation "BV" => v.layerBox q a fit cut d bH j room useRow z s low (Rad)
local notation "Obs" => v.readView q bH j (w:=w) low (Rad) (2*g0)
variable (lg : 484 ≤ 2^bH) (wide : Series.density j ^ 7 ≤ 2^bH)
variable (inverse : Bool) (ptr : Nat → Nat) (Lmax : Nat)
local notation "Order" => fun t : Command q => (BV) (Prod.fst t) (Prod.snd t)
local notation "Charged" => fun t : Command q => (Cut) * ((Act) (Prod.fst t) (Fin.val (Prod.snd t))) * (Cut)
local notation "Shader" => Ribbon.chain inverse ptr (Order) xs Lmax
local notation "US" => v.unitScans q a fit cut d bH j room useRow z s low (Rad)
local notation "RC" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock inverse ptr Lmax
local notation "CL" => v.chargedLink q a fit cut d bH j low back clock
variable (last : Bool)
local notation "End" => v.endBox q (w:=w) (g0:=g0) a cut d back
local notation "Start" => (End) false bH low j (Rad) s
local notation "Stop" => (End) true bH low j (Rad) s
local notation "Sum" => v.endSum q (w:=w) a cut d back
variable (ell : Nat)
local notation "ellN" => Ribbon.depth (Shared.count q) ell
local notation "Rib" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock
local notation "CE" => v.chargedEnd q (w:=w) a cut d bH j low back clock
local notation "Front" => v.bandRun q a fit cut d bH j room useRow z s low false clock ell
local notation "Rear" => v.bandRun q a fit cut d bH j room useRow z s low true clock ell
local notation "Side" => Mid.program (w:=w) v q bH j low (Rad) (homeList bH) g0
local notation "Oper" => Mid.go v q d (homeList bH) fit
local notation "Paid" => v.paidEnd q a fit cut d bH j low
local notation "Pair" => v.duet q a fit cut d bH j room useRow z s low clock ell
local notation "TF" => v.trackFee q a fit cut d bH j room useRow z s low (Rad) back
def labelScans :=
  let scans := (ellN)*((TF)+Shared.count q*(3*(Total)))
  (Total)+2*(scans+scans+((ellN)+1)*(Start).fee+((ellN)+1)*(Stop).fee)+ell*(3*(Total))
local notation "Sc" => v.labelScans q a fit cut d bH j room useRow z s low
theorem duetPrice (hel : 0<ell) :
    Ribbon.spends J rate (Pair)
      ((Sc) false clock ell+(Sc) true clock ell+ell*(7*(Total)))
      (4*((ellN)*(Shared.ticks q*272*(J*(Total)*rate w)))+
       4*((ellN)*(Shared.ticks q*32*(J*(Total)*rate w)))) := by
  have mid (flag : Bool) :
      Ribbon.spends J rate (Ribbon.pointwise ((Side) flag) (ell-1)) (ell*((Total)+(Total))) 0 := by
    have pr := Mid.price (w:=w) (g0:=g0) v q bH j low (Rad) (homeList bH) flag J rate
    have p := Ribbon.pointwisePrice ((Side) flag) J rate (ell-1)
    rw [show ell-1+1=ell by omega,pr.1,pr.2,Nat.mul_zero] at p
    exact p
  exact Ribbon.flowBill (v.bandPrice q a fit cut d bH j room useRow z s low false J rate clock ell)
    (v.bandPrice q a fit cut d bH j room useRow z s low true J rate clock ell) (mid true) (mid false) hel
#print axioms duetPrice
end EntryClock.Instance

namespace EntryClock.Instance.Ribbon
def actual (V N L ell F e : Nat) := V+4*(N*(F+L*(3*V)))+2*((N+1)*e)+ell*(3*V)
def allowance (V N L ell F e : Nat) := L*V+4*(N*F+L*((2+3*N)*V))+2*((N+1)*e)+ell*(3*V)
theorem credits (V N L ell F e : Nat) (hl : 0<L) :
    actual V N L ell F e+8*(L*V) ≤ allowance V N L ell F e := by
  have h : V ≤ L*V := Nat.le_mul_of_pos_left V hl
  unfold actual allowance
  rw [Nat.mul_add N, Nat.add_mul 2, Nat.mul_add L, Nat.mul_left_comm L 2 V,
     Nat.mul_assoc 3 N, Nat.mul_left_comm L 3 V, Nat.mul_left_comm L 3 (N * V),
     Nat.mul_left_comm L N, Nat.mul_left_comm N 3]
  omega

theorem slack (V E N L ell Ff Fr ef er : Nat) (hl : 0<L) (bound : ell≤2*L) :
    actual V N L ell Ff ef + actual V N L ell Fr er + ell*(7*V) + ell*(V+E) + ell*(2*E) ≤
    allowance V N L ell Ff ef + allowance V N L ell Fr er + ell*(3*V+4*E) := by
  have f := credits V N L ell Ff ef hl
  have r := credits V N L ell Fr er hl
  have b := Nat.mul_le_mul_right V bound
  rw [Nat.mul_assoc] at b
  rw [Nat.mul_left_comm ell 7,Nat.mul_add ell V,Nat.mul_left_comm ell 2,Nat.mul_add ell,
    Nat.mul_left_comm ell 3,Nat.mul_left_comm ell 4]
  omega
#print axioms slack
end EntryClock.Instance.Ribbon

namespace EntryClock.Instance
open Lean.Grind Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) (a : Nat)
   {w g0 : Nat} (fit : w ≤ g0) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
   (t : Fin (Shared.ticks q)) (bH j : Nat)
   (room : w*(2^bH*2^(2*v.b+64*v.m)) ≤ g0)
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^bH) (pool q)) w).size)
   (z : Twin.Source (Static.chart (2^bH) (pool q)) w) (s : Scalars K)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (x : Control) (b : Ranks q) (p : AllKeys w)
local notation "hs" => List.map Raw.number (leaves [] bH)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "DD" => Wire.Pattern.deck (v.patternAt q a fit cut d t bH (2*g0))
local notation "Gate" => Homes.zone (Wire.Deck.homes (DD)) [] j
local notation "D" => Twin.digits w 17
variable (U : Route.Set) (src : Port.Bank K)
variable (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH j rad
local notation "GD" => v.gradedRow q a fit cut d t bH (2*g0) low j
local notation "AF" => fun l => v.admitted q bH low j rad (f l)

local notation "N" => Route.size (AL) (G0)
local notation "M" => Sheet.body (2^bH) (2^bH) (Raw.width v.bits)
local notation "L" => List.length (indices (M) (Sheet.keep (G0)))
local notation "BB" => v.stationaryAt q a cut d t bH room useRow z s
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep (v.retained low bH j rad))).length) (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) (v.retained low bH j rad))
local notation "E" => Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)
local notation "W" => Codec.size (D)*(N)
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad
local notation "i0" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) (G0) x
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "V0" => Codec.size (All)*(N)
local notation "S0" => v.stillRetained bH j low rad

local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad
local notation "RR" => rankChart q
local notation "Whole" => Codec.size (RR) * (V0)
local notation "X" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
local notation "K0" => 2*g0
local notation "Fo" => Port.Box.across (FT) (Codec.pos (RR))
local notation "Ba" => Port.Box.across (BT) (Codec.pos (RR))

variable (back : Bool) (pidx : Fin q.B) (ix : Fin (Shared.count q))
local notation "SP" => Stamp.code (w:=w) v q bH pidx d back (hs) j low rad (2*g0) g0
local notation "Run" => v.layerBox q a fit cut d bH j room useRow z s low rad
local notation "Act" => v.layerSum q a fit cut d bH
local notation "ActAt" => v.layerAt q a fit cut d
local notation "Cov" => v.ranked q bH j
local notation "DRun" => (Run) back
local notation "DAct" => (Act) back
local notation "RB" => v.ranked q bH j
variable (hb : 0<bH) (hd : rad=0 ∨ 2≤rad) (hc : s.c=v.half)
variable (xs : List (Command q)) (J : Nat) (rate : Nat → Nat)
local notation "BX" => v.tapeBox q a fit cut d bH j room useRow z s low rad
local notation "AX" => v.tapeAction q a fit cut d bH j low rad
local notation "VOL" => J*(Whole)*rate w
open Graph.Signed.Stationary.Grid.Wire PaperCompact PaperCompact.Cross PaperCutoff
variable (clock : Nat)
local notation "Rad" => usedRadius bH j clock
local notation "Mask" => realCut bH j clock
local notation "G" => v.allGrade q (w:=w) low bH j
local notation "Cut" => CutAt.T (K:=K) (Mask) (G)
local notation "Total" => v.resident q (w:=w) bH j low (Rad)
local notation "BV" => v.layerBox q a fit cut d bH j room useRow z s low (Rad)
local notation "Obs" => v.readView q bH j (w:=w) low (Rad) (2*g0)
variable (lg : 484 ≤ 2^bH) (wide : Series.density j ^ 7 ≤ 2^bH)
variable (inverse : Bool) (ptr : Nat → Nat) (Lmax : Nat)
local notation "Order" => fun t : Command q => (BV) (Prod.fst t) (Prod.snd t)
local notation "Charged" => fun t : Command q => (Cut) * ((Act) (Prod.fst t) (Fin.val (Prod.snd t))) * (Cut)
local notation "Shader" => Ribbon.chain inverse ptr (Order) xs Lmax
local notation "US" => v.unitScans q a fit cut d bH j room useRow z s low (Rad)
local notation "RC" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock inverse ptr Lmax
local notation "CL" => v.chargedLink q a fit cut d bH j low back clock
variable (last : Bool)
local notation "End" => v.endBox q (w:=w) (g0:=g0) a cut d back
local notation "Start" => (End) false bH low j (Rad) s
local notation "Stop" => (End) true bH low j (Rad) s
local notation "Sum" => v.endSum q (w:=w) a cut d back
variable (ell : Nat)
local notation "ellN" => Ribbon.depth (Shared.count q) ell
local notation "Rib" => v.ribbonCode q a fit cut d bH j room useRow z s low back clock
local notation "CE" => v.chargedEnd q (w:=w) a cut d bH j low back clock
local notation "Front" => v.bandRun q a fit cut d bH j room useRow z s low false clock ell
local notation "Rear" => v.bandRun q a fit cut d bH j room useRow z s low true clock ell
local notation "Side" => Mid.program (w:=w) v q bH j low (Rad) (homeList bH) g0
local notation "Oper" => Mid.go v q d (homeList bH) fit
local notation "Paid" => v.paidEnd q a fit cut d bH j low
local notation "Pair" => v.duet q a fit cut d bH j room useRow z s low clock ell
local notation "TF" => v.trackFee q a fit cut d bH j room useRow z s low (Rad) back
local notation "Sc" => v.labelScans q a fit cut d bH j room useRow z s low
def labelAllowance :=
  Ribbon.allowance (Total) (ellN) (Shared.count q) ell (TF) ((Start).fee+(Stop).fee)
local notation "Allowance" => v.labelAllowance q a fit cut d bH j room useRow z s low
theorem labelIdentity :
    (Sc) back clock ell =
    Ribbon.actual (Total) (ellN) (Shared.count q) ell (TF) ((Start).fee+(Stop).fee) := by
  simp only [labelScans,Ribbon.actual]
  rw [Nat.mul_add ((ellN)+1)]
  omega
theorem duetEnvelope (outside : Nat) (hl : 0<Shared.count q) (bd : ell≤2*Shared.count q) :
    (Sc) false clock ell+(Sc) true clock ell+ell*(7*(Total))+
       ell*((Total)+outside)+ell*(2*outside) ≤
    (Allowance) false clock ell+(Allowance) true clock ell+ell*(3*(Total)+4*outside) := by
  rw [labelIdentity,labelIdentity]
  exact Ribbon.slack (Total) outside (ellN) (Shared.count q) ell _ _ _ _ hl bd
#print axioms duetEnvelope
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact.Cross PaperCompact PaperCutoff Family
set_option synthInstance.maxSize 512
variable {K S T : Type} [CommRing K] {v : Instance K}
structure Portal (S T : Type) where
  output : S → T
  input : S → T → Option S
namespace Portal
variable (p : Portal S T)
def feed (s : S) (x : Space S → K) (z : Space T) : K :=
  match p.input s z.2 with
  | some y => x (z.1,y)
  | none => 0
def transfer (X : ProgramOp K T) : ProgramOp K S where
  app f z := X.app (p.feed z.2 f) (z.1,p.output z.2)
  linear f g z := by
    have eq : p.feed z.2 (fun i => f i+g i) = fun i => p.feed z.2 f i+p.feed z.2 g i := by
      funext i;unfold feed;split <;>simp only [add_zero]
    rw [eq,X.linear]
theorem keeps (grade : Index Graph.Signed.Data → Nat) (k : Nat) {X : ProgramOp K T}
    (a : PaperSupport.Gap (fun i => grade i.1) Op.app k X) :
    PaperSupport.Gap (fun i => grade i.1) Op.app k (p.transfer X) := by
  intro t f hf i hi
  apply a _ (p.feed i.2 f) _ (i.1,p.output i.2) hi
  intro z hz
  unfold feed;split
  · exact hf _ hz
  · rfl

variable (q : PhaseClock.Plan) (low : Nat → Bool) (h n : Nat) (f : Family v S) (g : Family v T)
def Agree (f : Family v S) (g : Family v T) := ∀ i q low n, (f.atHome i).evaluation q low n = (g.atHome i).evaluation q low n
variable (ok : Agree f g)
local notation "DS" => pageSum (f.list q low h n)
local notation "DT" => pageSum (g.list q low h n)
include ok in
theorem sameSlice (x : Space S → K) (y : Space T → K) (s : S) (t : T)
    (equal : ∀ z, x (z,s)=y (z,t)) (z : Index Graph.Signed.Data) :
    (DS).app x (z,s) = (DT).app y (z,t) := by
  unfold Family.list
  induction Stationary.leaves [] h with
  | nil => simp only [List.map_nil,pageSum,Op.zero_apply]
  | cons u us ih =>
    rw [List.map_cons,List.map_cons,pageSum,pageSum,Op.add_apply,Op.add_apply,ih]
    apply congrArg (fun a => a+_)
    let c := Graph.Signed.index z
    let d := z.2.2.2
    change ((f.atHome u).directed q low n (f.bank u) u).app x (bundle c d,s) =
      ((g.atHome u).directed q low n (g.bank u) u).app y (bundle c d,t)
    erw [(f.atHome u).localAt q low n (f.bank u) u x c s d, (g.atHome u).localAt q low n (g.bank u) u y c t d]
    have eq : (fun a b => x (bundle (v.replaceAt u c a) b,s)) = (fun a b => y (bundle (v.replaceAt u c a) b,t)) := funext fun _ => funext fun _ => equal _
    erw [eq,ok u q low n];rfl
#print axioms sameSlice
end Portal
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact.Cross PaperCompact PaperCutoff Family
set_option synthInstance.maxSize 512
variable {K S T : Type} [CommRing K] {v : Instance K}
namespace Portal
variable (p : Portal S T)
variable (q : PhaseClock.Plan) (low : Nat → Bool) (h n : Nat) (f : Family v S) (g : Family v T)
variable (ok : Agree f g)
local notation "DS" => pageSum (f.list q low h n)
local notation "DT" => pageSum (g.list q low h n)
include ok
theorem feedPage (s : S) (x : Space S → K) :
    p.feed s ((DS).app x)=(DT).app (p.feed s x) := by
  funext z
  rcases z with ⟨i,t⟩
  cases e : p.input s t with
  | none =>
    have u := sameSlice q low h n f g ok (fun _ => 0) (p.feed s x) s t
      (fun i => by simp only [feed,e]) i
    rw [Op.app_zero] at u
    simp only [feed,e] at *
    exact u
  | some y =>
    simp only [feed,e]
    exact sameSlice q low h n f g ok x (p.feed s x) y t (fun i => by simp only [feed,e]) i

theorem passes (X : ProgramOp K T) :
    delta (DS) (p.transfer X) = p.transfer (delta (DT) X) := by
  apply Op.point
  intro x z
  have u := sameSlice q low h n f g ok ((p.transfer X).app x) (X.app (p.feed z.2 x)) z.2 (p.output z.2)
    (fun _ => rfl) z.1
  rw [delta,Op.sub_apply,Op.mul_apply,Op.mul_apply]
  change X.app (p.feed z.2 ((DS).app x)) (z.1,p.output z.2) - (DS).app ((p.transfer X).app x) (z.1,z.2) = _
  rw [u,p.feedPage q low h n f g ok]
  simp only [transfer,delta,Op.sub_apply,Op.mul_apply]

theorem second (X : ProgramOp K T) (zero : delta (DT) (delta (DT) X)=0) :
    delta (DS) (delta (DS) (p.transfer X))=0 := by
  rw [p.passes q low _ n f g ok,p.passes q low _ n f g ok,zero]
  apply Op.point;intros;simp only [transfer,Op.zero_apply]
#print axioms second
end Portal
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Graph Graph.Signed Shared KeySpace.Contact Family Private
open Patch.Clock.Record
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) {w g0 : Nat} (fit : w ≤ g0)
variable (i : Nat) (low : Nat → Bool) (h n : Nat)
local notation "Adr" => Fin (2^v.bits)
local notation "W" => (Nat → Adr) × Index (Bank q w)
local notation "S" => Holding q w
local notation "C0" => singleLane q (w:=w)
local notation "F0" => v.slotNet q fit
local notation "Q0" => Family.Quiet (F0) q low h n (C0)
local notation "V0" => v.paddedGate q fit i
open PaperCompact.Cross PaperCompact
variable (a : Nat) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "A0" => Graph.Signed.A K (Adr × Bank q w)
local notation "N0" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "Fr" => Family.Front (F0) q low h n (C0)
open AuxStage PaperCutoff
local notation "N" => 256*q.D
local notation "B0" => Aux w (N) (delay q)
local notation "D0" => pageSum (Family.list (v.network g0 w (N) (delay q) fit) q low h n)
def externalPort : Portal (B0) (S) where
  output z := (shortRank q (nowTape q z),currentKeys q z)
  input z x := if plainDeck q (fromRank q x.1) then
    some (layout (digitTape q (fromRank q x.1)) x.2 (storedTail q z x.1)) else none

theorem throughExternal (x : Op K (W)) :
    (externalPort q).transfer (v.installed q x) = v.worldOp (v.throughFull q x) := by
  apply Op.point;intro f z
  simp only [Portal.transfer,installed,worldOp,v.chartRead]
  apply congrArg (fun y => x.app y _)
  funext u
  simp only [Portal.feed,Function.comp_def,worldWrite,packW,externalPort,sourceCell,worldRead]
  by_cases p : plainDeck q (fromRank q u.2.2.2.1)=true <;> simp only [p,ite_true,Bool.false_eq_true,ite_false]

def outsideMass (j t l k : Nat) :=
  v.worldOp (v.throughFull q (v.allMass q fit h a cut d j t l k))
variable (j t l k : Nat)
local notation "O0" => v.outsideMass q fit h a cut d j t l k
theorem outerSecond :
    delta (D0) (delta (D0) (O0)) = 0 := by
  rw [outsideMass,←v.throughExternal]
  exact (externalPort q).second q low h n (v.network g0 w (N) (delay q) fit) (F0)
    (fun _ _ _ _ => rfl) _ (v.mixedSecond q fit low h n a cut d j t l k)
theorem outdoorLift :
    Family.Lift (v:=v) low h n (fun _ _ => (0 : Fin 1)) (O0) 1 := by
  rw [outsideMass,←v.throughExternal]
  have z := (v.massFront q fit low h n a cut d j t l k).1
  exact ⟨(externalPort q).keeps (fun _ => 0) _ z.label,
    (externalPort q).keeps (fun i => v.offset low h n (Graph.Signed.index i)) _ z.grade,
    (externalPort q).keeps (fun i => occupancy (Stationary.leaves [] h) (Graph.Signed.index i)) _ z.pages⟩
#print axioms outerSecond
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Graph Graph.Signed Shared KeySpace.Contact Family Private
open Patch.Clock.Record
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) {w g0 : Nat} (fit : w ≤ g0)
variable (i : Nat) (low : Nat → Bool) (h n : Nat)
local notation "Adr" => Fin (2^v.bits)
local notation "W" => (Nat → Adr) × Index (Bank q w)
local notation "S" => Holding q w
local notation "C0" => singleLane q (w:=w)
local notation "F0" => v.slotNet q fit
local notation "Q0" => Family.Quiet (F0) q low h n (C0)
local notation "V0" => v.paddedGate q fit i
open PaperCompact.Cross PaperCompact PaperCutoff
variable (a : Nat) (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
local notation "A0" => Graph.Signed.A K (Adr × Bank q w)
local notation "N0" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "Fr" => Family.Front (F0) q low h n (C0)
local notation "V1" => atSite 0 (Threshold.sum (candidates q) (v.bypassFor (w:=w) q))
local notation "R1" => atSite 0 (Threshold.sum (candidates q) (v.middleFor q fit d (homeList h)))
local notation "B1" => Concurrent.Arm.map (atSite 0) (v.rearAll q fit d (homeList h))
local notation "F1" => v.frontAll q a fit cut d (homeList h)
local notation "Norm" => Paths.normalize (Op.scalar v.half) (count q+1)
variable (j t k : Nat)
def bandMass :=
  ((if t=k then (V1) else 0) + (Norm) ((B1).out (count q) t k) * (R1)) * (Norm) ((F1).out (count q) j t)
theorem bandFront :
    (Fr) (v.installed q (v.bandMass q fit h a cut d j t k)) 1 := by
  have u : Still (C0) (v.installed q (if t=k then (V1) else 0)) := by
    split
    · exact v.bypassStill q
    · simpa only [siteNull] using v.inactiveStill q (w:=w)
  rw [bandMass,v.installMul,show ∀ x y : Op K (W), v.installed q (x+y) = v.installed q x+v.installed q y from fun _ _ => rfl,
    v.installMul]
  exact (v.normalFront q fit low h n (v.mixedFront q fit low h n a cut d j t) _).left
    ((u.add ((v.normalStill q (v.mixedRear q fit d (homeList h) t k) _).mul
      (v.middleStill q fit d (homeList h)))).quiet _ _ _ _ _ (v.slotShift q fit))

theorem bandEarly (small : k≤j) (different : ¬(j=t ∧ t=k)) :
    v.bandMass q fit h a cut d j t k = 0 := by
  have z (m : Nat) : Paths.normalize (Op.scalar v.half) m (0 : Op K (W)) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Paths.normalize,mul_zero,ih]
  unfold bandMass
  by_cases y : t<j
  · have e : (F1).out (count q) j t = 0 := ((v.frontApart q a fit cut d (homeList h)).top j).1 t y
    rw [e,z,mul_zero]
  have lt : k<t := by omega
  have e : (B1).out (count q) t k = 0 := by
    have eq : (B1) = Concurrent.combined (homeList h) (fun i => (v.rearArm q fit d i).map (atSite 0)) := by
      simp only [rearAll,Concurrent.combined,Concurrent.Arm.map,siteSum]
    rw [eq]
    exact (((v.rearApart q fit d (homeList h)).map (atSite 0) (siteMul 0)).top t).1 k lt
  rw [ite_eq_right (by omega : t≠k),e,z,zero_mul,add_zero,zero_mul]
open PaperSupport
variable (b : CutAt)
local notation "D" => v.allGrade q (w:=w) low h n
def bandPaid :=
  ((if t=k then (V1) else 0) + (Norm) (((B1).map (b.clips (D))).out (count q) t k) * (R1)) *
    (Norm) (((F1).map (b.clips (D))).out (count q) j t)
theorem bandClip :
    b.agrees (D) (v.bandMass q fit h a cut d j t k)
      (v.bandPaid q fit low h n a cut d j t k b) := by
  have u : b.agrees (D) (if t=k then (V1) else 0) (if t=k then (V1) else 0) := by
    split
    · exact v.bypassSelf q b low h n
    · exact .zero
  exact (u.add (((v.rearSafe q fit d low h n (homeList h)).cropped b v.half t k).mul
    (v.middleSelf q fit d b low h n (homeList h)))).mul
      ((v.frontSafe q a fit cut d low h n (homeList h)).cropped b v.half j t)
#print axioms bandClip
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact.Cross PaperCompact PaperCutoff Family
set_option synthInstance.maxSize 512
variable {K S T : Type} [CommRing K] {v : Instance K}
open PaperSupport
variable {ell : Nat} (p : BankSlice S (Fin ell × T))
def BankSlice.channel (j k : Fin ell) : Portal S T where
  output s := (p.read s).2
  input s t := if (p.read s).1=k then some (p.set s (j,t)) else none

theorem BankSlice.widens (j k : Fin ell) (X : ProgramOp K T) (e : j.val < k.val) :
    Gap (fun i : Space S => (p.read i.2).1.val) Op.app 1 ((p.channel j k).transfer X) := by
  intro d x hx i hi
  have z : (p.channel j k).feed i.2 x = fun _ => 0 := by
    funext r
    unfold Portal.feed channel
    by_cases w : (p.read i.2).1=k <;>simp only [w,ite_true,ite_false]
    · have a := w
      apply hx
      change (p.read (p.set i.2 (j,r.2))).1.val < d
      rw [p.update]
      change (p.read i.2).1.val < d+1 at hi
      rw [a] at hi
      exact Nat.lt_of_lt_of_le e (Nat.le_of_lt_succ hi)
  simp only [Portal.transfer,z,Op.app_zero]

theorem Portal.clip (r : Portal S T) (b : CutAt) (v : Instance K) (low : Nat → Bool) (h n : Nat)
    (X Y : ProgramOp K T) (ok : b.agrees (v.worldGrade low h n) X Y) :
    b.agrees (v.worldGrade low h n) (r.transfer X) (r.transfer Y) := by
  constructor
  all_goals
    apply Op.point
    intro f z
    let rd := fun a : ProgramOp K T => a.app (r.feed z.2 f) (z.1,r.output z.2)
    have lo := congrArg rd ok.low
    have hi := congrArg rd ok.high
    have dn := congrArg rd ok.down
    have up := congrArg rd ok.up
    have m (g : Index Graph.Signed.Data → Bool) :
        r.feed z.2 ((Native.filter K (fun i => g i.1)).app f) =
        (Native.filter K (fun i => g i.1)).app (r.feed z.2 f) := by
      funext i
      cases a : r.input z.2 i.2 <;>simp only [Portal.feed,a,Native.read,ite_self]
    simp only [rd,transfer,Op.mul_apply,CutAt.L,CutAt.A,Native.read,worldGrade] at lo hi dn up ⊢
    try erw [m (fun i => decide (v.offset low h n (index i)+b.k ≤ b.high+b.margin))]
    try erw [m (fun i => decide (b.low+b.k ≤ v.offset low h n (index i)+b.margin))]
    first | exact lo | exact hi | exact dn | exact up
#print axioms Portal.clip
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact.Cross PaperCompact PaperCutoff Family
set_option synthInstance.maxSize 512
variable {K S T : Type} [CommRing K] {v : Instance K}
open PaperSupport Graph.Signed.Stationary.Grid.Wire
variable {ell : Nat} (p : BankSlice S (Fin ell × T))
variable (q : Plan) (low : Nat → Bool) (h n : Nat) (f : Family v S) (b : CutAt)
local notation "D0" => pageSum (f.list q low h n)
structure BandFact (X Y D : ProgramOp K S) : Prop where
  strict : Gap (fun i => (p.read i.2).1.val) Op.app 1 (X-D)
  grade : Gap (v.worldGrade low h n) Op.app 0 X
  pages : Gap (fun i => occupancy (Stationary.leaves [] h) (Graph.Signed.index i.1)) Op.app 1 X
  second : delta (D0) (delta (D0) X)=0
  links : b.agrees (v.worldGrade low h n) X Y

local notation "E" => BandFact p q low h n f b
theorem bandSum (r : Nat) (x y d : Fin r → ProgramOp K S)
    (ok : ∀ i, (E) (x i) (y i) (d i)) :
    (E) (Threshold.sum (List.finRange r) x) (Threshold.sum (List.finRange r) y)
      (Threshold.sum (List.finRange r) d) := by
  induction List.finRange r with
  | nil =>
    simp only [Threshold.sum]
    constructor
    · rw [AddCommGroup.sub_self];exact fun _ _ _ _ _ => Op.zero_apply _ _
    · exact fun _ _ _ _ _ => Op.zero_apply _ _
    · exact fun _ _ _ _ _ => Op.zero_apply _ _
    · simp only [delta,mul_zero,zero_mul,AddCommGroup.sub_self]
    · exact .zero
  | cons i is ih =>
    simp only [Threshold.sum]
    have e := ok i
    constructor
    · rw [show ∀ a c u w : ProgramOp K S, a+c-(u+w)=(a-u)+(c-w) by intros;grind (ematch := 0)]
      exact combine e.strict ih.strict
    · exact combine e.grade ih.grade
    · exact combine e.pages ih.pages
    · rw [show ∀ a c u : ProgramOp K S, delta a (delta a (c+u)) =
          delta a (delta a c) + delta a (delta a u) by intros;unfold delta;grind (ematch := 0),
          e.second,ih.second,add_zero]
    · exact e.links.add ih.links

def fullBand {R : Type} [Ring R] (fn : Fin ell → Fin ell → Fin ell → R) :=
  Threshold.sum (List.finRange ell) fun j =>
  Threshold.sum (List.finRange ell) fun t =>
  Threshold.sum (List.finRange ell) fun k => fn j t k

theorem bandTotal (x y d : Fin ell → Fin ell → Fin ell → ProgramOp K S)
    (ok : ∀ j t k, (E) (x j t k) (y j t k) (d j t k)) :
    (E) (fullBand x) (fullBand y) (fullBand d) :=
  bandSum p q low h n f b _ _ _ _ (fun j =>
    bandSum p q low h n f b _ _ _ _ (fun t =>
      bandSum p q low h n f b _ _ _ _ (ok j t)))
#print axioms bandTotal
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PaperCompact.Cross PaperCompact PaperCutoff Family
set_option synthInstance.maxSize 512
variable {K S T : Type} [CommRing K] {v : Instance K}
open PaperSupport Graph.Signed.Stationary.Grid.Wire
variable {ell : Nat} (p : BankSlice S (Fin ell × T))
variable (q : Plan) (low : Nat → Bool) (h n : Nat) (f : Family v S) (b : CutAt)
local notation "D0" => pageSum (f.list q low h n)
def diagBand (D : ProgramOp K T) (j t k : Fin ell) : ProgramOp K S :=
  if k=t then if t=j then (p.channel j j).transfer D else 0 else 0

theorem readBand (l : List (Fin ell)) (x : Space S → K) (i : Space S)
    (a : Fin ell → ProgramOp K S) :
    (Threshold.sum l a).app x i = Threshold.sum l (fun j => (a j).app x i) := by
  induction l with
  | nil => simp only [Threshold.sum,Op.zero_apply]
  | cons u us ih => rw [Threshold.sum,Threshold.sum,Op.add_apply,ih]

theorem diagonalBand (g : Family v T) (ok : Portal.Agree f g) :
    fullBand (diagBand p (pageSum (g.list q low h n))) = (D0) := by
  let D := pageSum (g.list q low h n)
  have one (j : Fin ell) :
      Threshold.sum (List.finRange ell) (fun t =>
      Threshold.sum (List.finRange ell) (fun k => diagBand p D j t k)) = (p.channel j j).transfer D := by
    have u (t : Fin ell) : Threshold.sum (List.finRange ell) (fun k => diagBand p D j t k) =
        if t=j then (p.channel j j).transfer D else 0 :=
      onceSum t (fun _ => if t=j then (p.channel j j).transfer D else 0)
    simp only [u]
    exact onceSum j (fun _ => (p.channel j j).transfer D)
  change fullBand (diagBand p D) = _
  unfold fullBand
  simp only [one]
  apply Op.point
  intro x i
  rw [readBand]
  refine Eq.trans ?_ (onceSum (p.read i.2).1 (fun _ => (D0).app x i))
  apply Ghost.sameSum
  intro j _
  by_cases e : j=(p.read i.2).1
  · rw [ite_eq_left e]
    exact (Portal.sameSlice q low h n f g ok x ((p.channel j j).feed i.2 x) i.2 (p.read i.2).2
      (fun u => by simp only [Portal.feed,BankSlice.channel,ite_eq_left e.symm];
                   rw [e];simp only [p.recover]) i.1).symm
  · rw [ite_eq_right e]
    have z : (p.channel j j).feed i.2 x = fun _ => 0 := by
      funext y
      simp only [Portal.feed,BankSlice.channel,ite_eq_right (Ne.symm e)]
    simp only [Portal.transfer,z,Op.app_zero]
#print axioms diagonalBand
end EntryClock.Instance
end
