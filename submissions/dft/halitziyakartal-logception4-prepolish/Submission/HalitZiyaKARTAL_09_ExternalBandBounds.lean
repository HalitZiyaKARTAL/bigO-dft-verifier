import Submission.HalitZiyaKARTAL_08_StaticContactsAndEdgeSchedules




section
namespace EntryClock.Instance.Sheet
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock KeySpace Shared Graph.Signed.Stationary
open EntryClock.Contact.Phase
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] {H m R r w k : Nat}
  (a : Codec Control) (U : Route.Set) (z : Twin.Source (Static.chart H m) w)
  (x : Control)
local notation "D" => Twin.digits w 17
local notation "N" => Route.size a U
local notation "AL" => Codec.all H m R r

def neutral := ∀ (u y : Control), u.2=y.2 → U u = U y
def read (src : Port.Bank K) (key : Keys w) : Port.Bank K :=
  fun h n j => src h n (((D).rank key).val*(N)+j)
def lookupSlot (b : Nat) :=
  let p := z.chart.read b
  ((D).rank p.2).val*(N) + Route.rank a U (p.1.1,x.2)
def gather : Port.Row K where
  width := 0
  size := z.chart.size
  positive := z.chart.pos
  aligned := Nat.one_dvd _
  edges b := [⟨0,lookupSlot a U z x b,1,0⟩]

theorem known (b : Nat) (hb : b<z.chart.size) :
    (Codec.marks H m).ok (z.chart.read b).1.1 ∧
    Static.put (z.chart.read b).1.1=(z.chart.read b).1 ∧
    (D).ok (z.chart.read b).2 := by
  have e := (z.fits _).mp (z.chart.valid b hb)
  exact ⟨e.1.1,e.1.2,e.2⟩

theorem legal (s : neutral U) (ok : (AL).ok x) (live : U x=true)
    (G : Nat) : (gather (K:=K) (AL) U z x).Valid 0 (fun _ => (D).size*Route.size (AL) U) G (2^k) := by
  refine ⟨.inl rfl,?_⟩
  intro b hb e he
  obtain rfl := List.mem_singleton.mp he
  refine ⟨Nat.le_refl _,Port.below ((D).rank (z.chart.read b).2).isLt ?_,Nat.pow_pos (by decide)⟩
  exact Route.below _ ⟨(known z b hb).1,ok.2⟩ ((s ((z.chart.read b).1.1,x.2) x rfl).trans live)

theorem charge (B : Nat) (rate : Nat → Nat) :
    Port.price B rate (gather (K:=K) a U z x)=0 ∧
    Port.scans B (gather (K:=K) a U z x)=B*(z.chart.size+z.chart.size) := by
  simp only [Port.price,Port.scans,gather,ite_true,Port.Row.count,List.length_cons,List.length_nil,
    Port.total_const,Nat.zero_add,Nat.mul_one,true_and]

theorem outputs (src : Port.Bank K) (c : K) (h n b : Nat) :
    (gather a U z x).eval (Window.arithmetic c) (fun _ => src) h n b =
      read a U src (z.chart.read b).2 h n (Route.rank a U ((z.chart.read b).1.1,x.2)) := by
  simp only [Port.Row.eval,gather,ite_true,Port.sumEdges,Window.arithmetic,Nat.xor_zero,one_mul,add_zero]
  rfl
#print axioms legal
#print axioms charge
#print axioms outputs
end EntryClock.Instance.Sheet

namespace EntryClock.Instance.Sheet
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock KeySpace Shared Graph.Signed.Stationary
open EntryClock.Contact.Phase
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] {H m R r w k : Nat}
  (a : Codec Control) (U : Route.Set) (z : Twin.Source (Static.chart H m) w)
  (x : Control)
local notation "D" => Twin.digits w 17
local notation "N" => Route.size a U
local notation "AL" => Codec.all H m R r

open Graph.Signed.Stationary.Grid
variable (s : neutral U)
def body (H R r : Nat) := (Codec.word H).pair (Codec.regs R r)
def keep (U : Route.Set) := fun y : Bits.Word × Reg => U (fun _ _ => false,y)
local notation "M" => body H R r
variable (pos : 0 < (indices (body H R r) (keep U)).length)
variable (live : 0 < Route.size (Codec.all H m R r) U)
local notation "Out" => Codec.pair (retain (M) (keep U) pos) z.chart
local notation "In" => Codec.pair (D) (retain (AL) U live)

def exchange (s : neutral U) : Recode (In) (Out) where
  put u := (u.2.2,Static.put u.2.1,u.1)
  get v := (v.2.2,v.2.1.1,v.1)
  forward u h := by
    obtain ⟨a,b,c⟩ := h
    exact ⟨⟨b.2,(s (fun _ _ => false,u.2.2) u.2 rfl).trans c⟩,(z.fits _).mpr ⟨⟨b.1,rfl⟩,a⟩⟩
  backward v h := by
    have t := (z.fits _).mp h.2
    exact ⟨t.2,⟨t.1.1,h.1.1⟩,(s (v.2.1.1,v.1) (fun _ _ => false,v.1) rfl).trans h.1.2⟩
  left _ _ := rfl
  right v h := by
    have b := ((z.fits _).mp h.2).1.2
    exact Prod.ext rfl (Prod.ext b rfl)

include s in
theorem card : (D).size*Route.size (AL) U =
    (indices (M) (keep U)).length*z.chart.size := by
  by_cases l : 0 < Route.size (AL) U
  · have n := (retain (AL) U l).valid 0 l
    let x := (retain (AL) U l).read 0
    have e : (M).ok x.2 := n.1.2
    have g : keep U x.2=true := (s (fun _ _ => false,x.2) x rfl).trans n.2
    have o : 0 < (indices (M) (keep U)).length := by
      apply List.length_pos_of_mem
      exact List.mem_filter.mpr ⟨List.mem_finRange ((M).rank x.2),by rw [(M).read_rank _ e,g]⟩
    exact (exchange U z o l s).equal
  · have o : (indices (M) (keep U)).length = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro g
      let y := (retain (M) (keep U) g).read 0
      have e := (retain (M) (keep U) g).valid 0 g
      let x : Control := ((Codec.marks H m).read 0,y)
      have a : (AL).ok x := ⟨(Codec.marks H m).valid _ (Codec.marks H m).pos,e.1⟩
      have b : U x=true := (s x (fun _ _ => false,y) rfl).trans e.2
      exact l (Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below _ a b))
    rw [o,Nat.zero_mul,Nat.eq_zero_of_not_pos l,Nat.mul_zero]
#print axioms card
end EntryClock.Instance.Sheet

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
def commonBank (k : Nat) :=
  ∀ u, (D).ok u → Holds (AL) k U (Sheet.read (AL) U src u)
    (fun l => v.unfoldView q (f l) b (KeySpace.Contact.replace p t u))
theorem readActive {k : Nat} (h : v.commonBank q t bH f b p U src k) (key : (D).ok (p t)) :
    Holds (AL) k U (Sheet.read (AL) U src (p t)) (fun l => v.unfoldView q (f l) b p) := by
  have e := h _ key
  have same : KeySpace.Contact.replace p t (p t)=p := by
    funext u;change (if u=t.val then p t else p u)=p u
    split
    · next l => rw [l]
    · rfl
  rw [same] at e;exact e

theorem readStatic {k : Nat} (h : v.commonBank q t bH f b p U src k)
    (neut : Sheet.neutral U) (ok : (AL).ok x) (live : U x=true) (c : K) :
    Twin.Slot.Matches z k
      ((Sheet.gather (AL) U z x).eval (Window.arithmetic c) (fun _ => src))
      (fun l y u => v.restrictAt q t (f l) x b p (y,u)) := by
  intro l n i hn hi
  have hb := Nat.lt_of_lt_of_eq hi z.size.symm
  obtain ⟨v0,_,v1⟩ := Sheet.known z i hb
  let y : Control := ((z.chart.read i).1.1,x.2)
  rw [Sheet.outputs]
  exact h _ v1 y ⟨v0,ok.2⟩ ((neut y x rfl).trans live) l n hn
#print axioms readStatic
#print axioms readActive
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
def staticInput (c : K) := (Sheet.gather (AL) U z x).eval (Window.arithmetic c) (fun _ => src)

theorem staticValid {n k : Nat}
    (h : v.commonBank q t bH f b p U src k) (neut : Sheet.neutral U)
    (ok : (AL).ok x) (live : U x=true) (hn : n<2^(2*g0)) (hc : s.c=v.half)
    (key : (D).ok (p t)) (hk : k=2*g0) (l : Nat) :
    (v.stationaryAt q a cut d t bH room useRow z s).eval s.c (v.staticInput q bH z x U src s.c)
      l n (z.chart.rank (Static.put x.1,p t)).val =
    (v.staticMass q a fit cut d t (hs)).app (f l) (LocalStep.cell x b p n) := by
  subst k
  exact v.nativeForward q a fit cut d t (hs) (distinctHomes bH) (insideHomes bH)
    (Nat.le_of_eq (countHomes bH)) room (markerRoom q) useRow z s f x b p _
    (v.readStatic q t bH z f x b p U src h neut ok live _) _ _ hn hc
    ((z.fits _).mpr ⟨⟨ok.1,rfl⟩,key⟩)

theorem joinedFromOne
    (h : v.commonBank q t bH f b p (Gate) src (2*g0))
    (hd : 2≤j) (l n : Nat) (hn : n<2^(2*g0)) (hc : s.c=v.half)
    (ok : (AL).ok x) (live : (Gate) x=true) (key : (D).ok (p t)) :
    (DD).read s j (Sheet.read (AL) (Gate) src (p t)) l n (Route.rank (AL) (Gate) x) +
    (v.stationaryAt q a cut d t bH room useRow z s).eval s.c (v.staticInput q bH z x (Gate) src s.c)
      l n (z.chart.rank (Static.put x.1,p t)).val =
    (Threshold.sum (hs) (fun i => atSite i (v.forwardArcs q a fit cut d i (Shared.tick q t)))).app
      (f l) (LocalStep.cell x b p n) := by
  have same : Sheet.neutral (Gate) :=
    fun _ _ e => v.movingZone q a fit cut d t bH (2*g0) j (congrArg Prod.fst e)
  exact v.nativeTogether q a fit cut d t bH j room useRow z s f x b p _ _
    (v.readStatic q t bH z f x b p _ src h same ok live s.c) hd
    (v.readActive q t bH f b p _ src h key) l n hn hc
    ((z.fits _).mpr ⟨⟨ok.1,rfl⟩,key⟩) ok live
#print axioms staticValid
#print axioms joinedFromOne
end EntryClock.Instance

namespace EntryClock.Instance.Sheet
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock KeySpace Shared Graph.Signed.Stationary
open EntryClock.Contact.Phase
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] {H m R r w k : Nat}
  (a : Codec Control) (U : Route.Set) (z : Twin.Source (Static.chart H m) w)
  (x : Control)
local notation "D" => Twin.digits w 17
local notation "N" => Route.size a U
local notation "AL" => Codec.all H m R r

open Graph.Signed.Stationary.Grid
variable (s : neutral U)
local notation "M" => body H R r
variable (pos : 0 < (indices (body H R r) (keep U)).length)
variable (live : 0 < Route.size (Codec.all H m R r) U)
local notation "Out" => Codec.pair (retain (M) (keep U) pos) z.chart
local notation "In" => Codec.pair (D) (retain (AL) U live)
local notation "E" => EntryClock.Instance.Sheet.exchange U z pos live s


theorem canonical (ok : (AL).ok x) (hx : U x=true)
    (b : Nat) (hb : b<z.chart.size) :
    (E).src (((retain (M) (keep U) pos).rank x.2).val*z.chart.size+b) =
      lookupSlot (AL) U z x b := by
  have u : (retain (M) (keep U) pos).ok x.2 :=
    ⟨ok.2,(s (fun _ _ => false,x.2) x rfl).trans hx⟩
  have k : Route.rank (AL) U ((z.chart.read b).1.1,x.2) < Route.size (AL) U :=
    Route.below _ ⟨(known z b hb).1,ok.2⟩ ((s ((z.chart.read b).1.1,x.2) x rfl).trans hx)
  simp only [Recode.src,EntryClock.Instance.Sheet.exchange,Codec.pair,Port.div_at _ hb,Port.mod_at _ hb,
    (retain (M) (keep U) pos).read_rank _ u]
  unfold lookupSlot;dsimp only
  exact congrArg (_ + ·) (Nat.mod_eq_of_lt k)

theorem destination (ok : (AL).ok x) (hx : U x=true)
    (u : Keys w) (hu : (D).ok u) :
    (E).dst (((D).rank u).val*Route.size (AL) U + Route.rank (AL) U x) =
      ((retain (M) (keep U) pos).rank x.2).val*z.chart.size+
        (z.chart.rank (Static.put x.1,u)).val := by
  have k := Route.below _ ok hx
  have l : Route.rank (AL) U x < (retain (AL) U live).size := k
  rw [show Route.size (AL) U=(retain (AL) U live).size from rfl]
  simp only [Recode.dst,EntryClock.Instance.Sheet.exchange,Codec.pair,Port.div_at _ l,Port.mod_at _ l,
    (D).read_rank _ hu,Route.back _ ok hx live]
#print axioms canonical
#print axioms destination
end EntryClock.Instance.Sheet

namespace EntryClock.Instance.Sheet
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed Graph.Signed.Stationary.Grid
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] {X Y : Type} {a : Codec X} {b : Codec Y}
   (e : Recode a b) (k g : Nat) (h d i : Nat)
def permute : Port.Box K k a.size g where
  rows := [⟨0,a.size,fun i => [⟨0,e.src i,1,0⟩],a.pos,Nat.one_dvd _⟩]
  good := by
    refine ⟨⟨.inl rfl,?_⟩,trivial⟩
    intro x hx y hy
    obtain rfl := List.mem_singleton.mp hy
    exact ⟨Nat.le_refl _,(a.rank _).isLt,Nat.pow_pos (by decide)⟩
  square := rfl

theorem permuted (c : K) (f : Port.Bank K) :
    (permute e k g).eval c f h d i = f h d (e.src i) := by
  simp only [Port.Box.eval,permute,List.length_cons,List.length_nil,Port.newest,Port.Row.eval,
    ite_true,Port.sumEdges,Window.arithmetic,Nat.xor_zero,one_mul,add_zero]

theorem permuteCost (B : Nat) (rate : Nat → Nat) :
    (permute (K:=K) e k g).fee = a.size+a.size ∧ (permute (K:=K) e k g).cost B rate = 0 := by
  simp only [Port.Box.fee,Port.Box.cost,permute,Port.bill,Port.price,Port.scans,ite_true,Port.Row.count,
    List.length_cons,List.length_nil,Port.total_const,Nat.one_mul,Nat.zero_add,Nat.add_zero,Nat.mul_one,and_self]

def combine : Port.Row K :=
  ⟨0,a.size,fun i => [⟨0,i,1,0⟩,⟨1,e.dst i,1,0⟩],a.pos,Nat.one_dvd _⟩

theorem combineValid : (combine (K:=K) e).Valid 1 (fun _ => a.size) g (2^k) := by
  refine ⟨.inl rfl,?_⟩
  intro j hj y hy
  rcases List.mem_cons.mp hy with rfl|r
  · exact ⟨Nat.zero_le _,hj,Nat.pow_pos (by decide)⟩
  · obtain rfl := List.mem_singleton.mp r
    exact ⟨Nat.le_refl _,Nat.lt_of_lt_of_eq (b.rank _).isLt e.equal.symm,Nat.pow_pos (by decide)⟩

theorem combined (c : K) (f : Port.Store K) :
    (combine e).eval (Window.arithmetic c) f h d i = f 0 h d i + f 1 h d (e.dst i) := by
  simp only [combine,Port.Row.eval,ite_true,Port.sumEdges,Window.arithmetic,Nat.xor_zero,one_mul,add_zero]

theorem combineCost (B : Nat) (rate : Nat → Nat) :
    Port.scans B (combine (K:=K) e) = B*(a.size+a.size*2) ∧ Port.price B rate (combine (K:=K) e) = 0 := by
  simp only [combine,Port.price,Port.scans,ite_true,Port.Row.count,List.length_cons,List.length_nil,
    Port.total_const,Nat.zero_add,and_self]
#print axioms permuted
#print axioms permuteCost
#print axioms combineValid
#print axioms combined
#print axioms combineCost
end EntryClock.Instance.Sheet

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

theorem stillRetained : Sheet.neutral (G0) := by
  intro u y e
  have same : ∀ t, v.scale low j t u = v.scale low j t y := by
    intro t;cases j <;> simp only [scale,e]
  unfold retained measure
  rw [funext same]
theorem commonAdmitted (k : Nat) (h : v.commonBank q t bH f b p (G0) src k) :
    v.commonBank q t bH (AF) b p (G0) src k := by
  intro key use x ok live l n hn
  rw [h key use x ok live l n hn]
  change _=v.admitted q bH low j rad (f l) (LocalStep.cell x b (KeySpace.Contact.replace p t key) n)
  rw [admitted,v.liveOnCell,ite_eq_left live]
  rfl

theorem weightedForward
    (h : v.commonBank q t bH f b p (G0) src (2*g0))
    (hd : 2≤rad) (l n : Nat) (hn : n<2^(2*g0)) (hc : s.c=v.half)
    (ok : (AL).ok x) (live : (G0) x=true) (key : (D).ok (p t)) :
    (GD).read s rad (Sheet.read (AL) (G0) src (p t)) l n (Route.rank (AL) (G0) x) +
    (v.stationaryAt q a cut d t bH room useRow z s).eval s.c (v.staticInput q bH z x (G0) src s.c)
      l n (z.chart.rank (Static.put x.1,p t)).val =
    (Threshold.sum (hs) (fun i => atSite i (v.forwardArcs q a fit cut d i (Shared.tick q t)))).app
      ((AF) l) (LocalStep.cell x b p n) := by
  rw [v.separate,Op.add_apply]
  have eq := v.movingWeighted q a fit cut d t bH (2*g0) low j s rad b p hd f
    (v.readActive q t bH f b p _ src h key) x ok live l n hn
  have eq' := v.staticValid q a fit cut d t bH room useRow z s (AF) x b p _ src
    (v.commonAdmitted q t bH j f b p src low rad _ h)
    (v.stillRetained bH j low rad) ok live hn hc key rfl l
  rw [eq'];exact congrArg (· + _) eq
#print axioms weightedForward
end EntryClock.Instance

namespace Port.Box
open Lean.Grind
variable {K : Type} [CommRing K] {g k m L : Nat}
  (b : Box K k m g) (hL : 0<L)
theorem originFits (m L : Nat) : Fits 0 0 0 L (fun _ => m) (fun _ => L*m) := fun _ _ => rfl
def across (hL : 0<L) : Box K k (L*m) g where
  rows := splice 0 0 L hL b.rows 0 (fun _ => m)
  good := splice_good hL (Nat.le_refl _) b.rows b.good (originFits _ _)
  square := by
    have t := splice_shape hL (Nat.le_refl 0) b.rows (originFits m L) b.rows.length
      (by omega)
    have e : tau 0 0 b.rows.length=b.rows.length := by unfold tau;split <;> omega
    rw [e,b.square] at t
    rw [splice_length];exact t

theorem acrossEval (c : K) (x y : Bank K) (j : Nat) (hj : j<L)
    (r : ∀ l n i, i<m → y l n (j*m+i)=x l n i)
    (l n i : Nat) (hi : i<m) :
    (b.across hL).eval c y l n (j*m+i)=b.eval c x l n i := by
  have z := copied_output (s:=fun _ => m) (t:=fun _ => L*m) (x:=fun _ => x)
    (y:=fun _ => y) (Nat.le_refl 0) (Window.arithmetic c) b.rows b.good rfl
    j hj r _ (Nat.le_refl _)
  have e : result 0 0 L b.rows.length=b.rows.length := by
    rw [result,ite_eq_right (Nat.ne_of_gt hL)];unfold tau;split <;> omega
  dsimp only at z
  rw [e,b.square] at z
  simp only [eval,across,splice_length]
  rw [copies,dite_eq_left hL] at z
  exact (z.2.2 l n i hi).2

omit [CommRing K] in
theorem acrossFee (J : Nat) (rate : Nat → Nat) :
    (b.across hL).fee=L*b.fee ∧ (b.across hL).cost J rate=L*b.cost J rate :=
  ⟨(copy_bill 0 0 _ hL 1 rate b.rows 0 (fun _ => m)).1,
   (copy_bill 0 0 _ hL J rate b.rows 0 (fun _ => m)).2⟩
#print axioms acrossEval
#print axioms acrossFee
end Port.Box

namespace EntryClock.Instance.Sheet
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock KeySpace Shared Graph.Signed.Stationary
open EntryClock.Contact.Phase
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] {H m R r w k : Nat}
  (a : Codec Control) (U : Route.Set) (z : Twin.Source (Static.chart H m) w)
  (x : Control)
local notation "D" => Twin.digits w 17
local notation "N" => Route.size a U
local notation "AL" => Codec.all H m R r

open Graph.Signed.Stationary.Grid
variable (s : neutral U)
local notation "M" => body H R r
variable (pos : 0 < (indices (body H R r) (keep U)).length)
variable (live : 0 < Route.size (Codec.all H m R r) U)
local notation "Out" => Codec.pair (retain (M) (keep U) pos) z.chart
local notation "In" => Codec.pair (D) (retain (AL) U live)
local notation "E" => EntryClock.Instance.Sheet.exchange U z pos live s
variable {g m0 : Nat} (B : Port.Box K k m0 g) (len : m0=z.chart.size)
variable (c : K) (src : Port.Bank K)
include len in
theorem parallelEval (ok : (AL).ok x) (hx : U x=true)
   (l n i : Nat) (hi : i<z.chart.size) :
   (B.across pos).eval c ((permute (E) k g).eval c src) l n
     (((retain (M) (keep U) pos).rank x.2).val*z.chart.size+i) =
   B.eval c ((gather (AL) U z x).eval (Window.arithmetic c) (fun _ => src)) l n i := by
  subst m0
  refine B.acrossEval pos c _ _ _ ((retain (M) (keep U) pos).rank x.2).isLt ?_ l n i hi
  intro l' n' b hb
  rw [permuted,canonical U z x s pos live ok hx b hb,outputs]
  rfl
#print axioms parallelEval
end EntryClock.Instance.Sheet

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
local notation "F" => Codec.rank (D) (p t)
local notation "i0" => Fin.val (F)*(N)+Route.rank (AL) (G0) x
def packetMove : Port.Bank K := fun l n i =>
  (GD).read s rad (Sheet.read (AL) (G0) src ((D).read (i/(N)))) l n (i%(N))
local notation "moving" => v.packetMove q a fit cut d t bH j s src low rad

def packetStore : Port.Store K := fun b =>
  if b=0 then v.packetMove q a fit cut d t bH j s src low rad else (Port.Box.across (v.stationaryAt q a cut d t bH room useRow z s) pos).eval s.c
    ((Sheet.permute (K:=K) (Sheet.exchange (G0) z pos nz (v.stillRetained bH j low rad)) (2*g0) g0).eval s.c src)
local notation "ST" => v.packetStore q a fit cut d t bH j room useRow z s src low rad pos nz
theorem packetForward
    (h : v.commonBank q t bH f b p (G0) src (2*g0))
    (hd : 2≤rad) (l n : Nat) (hn : n<2^(2*g0)) (hc : s.c=v.half)
    (ok : (AL).ok x) (live : (G0) x=true) (key : (D).ok (p t)) :
    (Sheet.combine (E)).eval (Window.arithmetic s.c) (ST) l n (i0) =
    (Threshold.sum (hs) (fun i => atSite i (v.forwardArcs q a fit cut d i (Shared.tick q t)))).app
      ((AF) l) (LocalStep.cell x b p n) := by
  have lt := Route.below (AL) ok live
  rw [Sheet.combined, Sheet.destination (G0) z x (v.stillRetained bH j low rad) pos nz ok live _ key]
  simp only [packetStore,ite_true,ite_false,Nat.one_ne_zero]
  unfold packetMove
  rw [Port.div_at _ lt,Port.mod_at _ lt,(D).read_rank _ key]
  rw [Sheet.parallelEval _ z x _ pos nz _ z.size.symm _ _ ok live _ _ _ (z.chart.rank _).isLt]
  exact v.weightedForward q a fit cut d t bH j room useRow z s f x b p src low rad h hd l n hn hc ok live key
#print axioms packetForward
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
local notation "P" => Sheet.permute (K:=K) (E) (2*g0) g0
local notation "C0" => Sheet.combine (K:=K) (E)
theorem packetPrice (J : Nat) (rate : Nat → Nat) :
    let n := tails q * ((v.linksAt q a t).filter (fun e => calls e.weight)).length
    (P).fee + ((BB).across pos).fee + Port.scans 1 (C0) ≤
      (5+effort (2^bH) 136 (138*n))*(W) ∧
    (P).cost J rate + ((BB).across pos).cost J rate + Port.price J rate (C0) =
      272*(J*(W)*rate w) := by
  let V := (2^pool q)^(2^bH) * (Chirp.M w)^17
  have equal : (W) = (L)*V := by
    rw [Sheet.card (G0) z (v.stillRetained bH j low rad),z.size,← Twin.size]
    change _ * ((Static.chart _ _).size * (D).size) = _
    simp only [Static.chart,Codec.marks,Codec.word,Twin.digits,Codec.bank_size]
    rfl
  have hp := Sheet.permuteCost (K:=K) (E) (2*g0) g0 J rate
  have hb := (BB).acrossFee pos J rate
  have hc := Sheet.combineCost (K:=K) (E) 1 rate
  have hz := v.staticInvoice q a cut d t bH room useRow z s J rate
  rw [hp.1,hb.1,hc.1,hp.2,hb.2,(Sheet.combineCost (K:=K) (E) J rate).2,hz.2]
  constructor
  · rw [Nat.add_mul]
    have bound := Nat.mul_le_mul_left (L) hz.1
    rw [Nat.mul_left_comm,← equal] at bound
    change ((W)+(W))+_+1*((W)+(W)*2) ≤ _
    omega
  · rw [Nat.zero_add,Nat.add_zero,equal]
    unfold V
    ac_rfl
#print axioms packetPrice
end EntryClock.Instance

namespace EntryClock.Instance.Sheet
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary.Grid
variable {K : Type} [CommRing K] {X Y : Type} {a : Codec X} {b : Codec Y}
   (e : Recode a b) {k g m n : Nat} (B : Port.Box K k m g)

def reverse : Recode b a := ⟨e.get,e.put,e.backward,e.forward,e.right,e.left⟩

def resize (h : m=n) : Port.Box K k n g := h ▸ B
theorem resized (h : m=n) : (resize B h).eval = B.eval := by subst n;rfl
omit [CommRing K] in
theorem sameFee (h : m=n) (J : Nat) (rate : Nat → Nat) :
    (resize B h).fee=B.fee ∧ (resize B h).cost J rate=B.cost J rate := by subst n;exact ⟨rfl,rfl⟩

def sandwich (s : b.size=m) : Port.Box K k a.size g :=
  ((permute e k g).serial (resize B (e.equal.trans s).symm)).serial
    (resize (permute (reverse e) k g) e.equal.symm)
theorem sandEval (s : b.size=m) (c : K) (f : Port.Bank K) (l d i : Nat) (hi : i<a.size) :
    (sandwich e B s).eval c f l d i =
    B.eval c ((permute e k g).eval c f) l d (e.dst i) := by
  have ht : (reverse e).src i < a.size := Nat.lt_of_lt_of_eq (b.rank _).isLt e.equal.symm
  rw [sandwich,Port.Box.serial_eval _ _ _ _ _ _ _ hi,resized,permuted,
      Port.Box.serial_eval _ _ _ _ _ _ _ ht,resized]
  rfl

theorem sandCost (s : b.size=m) (J : Nat) (rate : Nat → Nat) :
    (sandwich e B s).fee=4*a.size+B.fee ∧
    (sandwich e B s).cost J rate=B.cost J rate := by
  have h1 := sameFee B (e.equal.trans s).symm J rate
  have h2 := sameFee (permute (K:=K) (reverse e) k g) e.equal.symm J rate
  have p := permuteCost (K:=K) e k g J rate
  have q := permuteCost (K:=K) (reverse e) k g J rate
  rw [sandwich,Port.Box.serial_fee,Port.Box.serial_fee,h1.1,h2.1,p.1,q.1,
      Port.Box.serial_cost,Port.Box.serial_cost,h1.2,h2.2,p.2,q.2,e.equal]
  omega
#print axioms sandEval
#print axioms sandCost
end EntryClock.Instance.Sheet

namespace Graph.Signed.Stationary.Grid.Wire.Deck
open Lean.Grind Graph Graph.Signed PaperCompact PaperCompact.Cross PaperCompact.LocalSum
open OccupiedCube.Substitute OccupiedCube.Price
set_option synthInstance.maxSize 512
variable {K Y : Type} [CommRing K] {m H R w k : Nat}
  (v : Deck K Y H m R w k)

def allPlus : Deck K Y H m R w k :=
  {v with grade := fun _ _ _ _ => 1, unit := fun _ _ _ _ => Nat.le_refl 1}

theorem fullGrade (x : Control) :
    v.allPlus.homes.gradeAt [] x = 2^v.height := by
  have eq : (leaves [] v.height).map (fun p => v.allPlus.score p x) =
      (leaves [] v.height).map (fun _ => (1:Int)) := by
    apply List.map_congr_left
    intro p hp
    have l : p.length=v.allPlus.height := by change p.length=v.height;simpa using (Single.depth [] v.height).2 p hp
    rw [score,ite_eq_left l];rfl
  have sum1 (l : List Path) : (l.map (fun _ => (1:Int))).sum = (l.length:Int) := by
    induction l with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih];omega
  change ((leaves [] (v.height-0)).map (fun p => v.allPlus.score p x)).sum.natAbs = _
  rw [Nat.sub_zero,eq,sum1,(Single.depth [] v.height).1]
  rfl

theorem fullZone : v.allPlus.homes.zone [] (2^v.height) = fun _ => true := by
  funext x
  change decide (2^v.height ≤ v.allPlus.homes.gradeAt [] x) = true
  rw [v.fullGrade,decide_eq_true (Nat.le_refl _)]
theorem fullCost {I J X : Type} {sel : I → J} (u : Moving sel K)
    (xs : List X) (read : X → J) (p : Path) (n : Nat) :
    (u.cost xs read p n (2^n)).1 ≤ 2*xs.length := by
  have dead (q : Path) (r d : Nat) (e : 2^r < d) :
      u.cost xs read q r d = (0,0) := by
    cases r with
    | zero => rfl
    | succ r => rw [Moving.cost,ite_eq_left e]
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    have pos : 0<2^(n+1) := Nat.pow_pos (by decide)
    have dp : 2^n < LocalSum.next (2^(n+1)) := by
      have b := (LocalProduct.rounding _ pos).2.1
      unfold LocalSum.next
      rw [Nat.pow_succ] at b ⊢
      omega
    rw [Moving.cost,ite_eq_right (Nat.lt_irrefl _),dead _ _ _ dp,dead _ _ _ dp]
    dsimp only [Nat.add_zero,Moving.marks,Moving.count]
    rw [Nat.two_mul]
    exact Nat.add_le_add (List.length_filter_le ..) (List.length_filter_le ..)
variable (s : Scalars K)
theorem fullRead (hh : 0<v.height) {x : Port.Bank K} {f : Route.Vec K}
    (r : Route.Holds (Codec.all H m R w) k (fun _ => true) x f) :
    Route.Holds (Codec.all H m R w) k (fun _ => true) (v.allPlus.read s (2^v.height) x)
      (fun l => (Graph.Signed.run v.graph).app (f l)) := by
  rw [←v.fullZone] at r
  have b := v.allPlus.result s (2^v.height) (Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤v.height from hh)) r
  rw [v.fullZone] at b
  have e (l : Nat) : (LocalSum.cut K (fun z : Index Graph.Signed.Data => Graph.Signed.index z)
        (v.allPlus.homes.moving.tail [] (2^v.height))).app (f l) = f l := by
    funext y
    rw [LocalSum.test]
    exact ite_eq_left (congrFun v.fullZone (Graph.Signed.index y))
  simp only [e] at b
  exact b
#print axioms fullCost
#print axioms fullRead
theorem fullInvoice (hh : 0<v.height) (A : Nat) (rate : Nat → Nat) :
    Port.bill (Port.price A rate) (v.allPlus.charge s (2^v.height)) = 0 ∧
    Port.bill (Port.scans A) (v.allPlus.charge s (2^v.height)) ≤
      A*(v.labels.length*(4*(constant 22875*vol (2^v.height)+1))+1+7)*
        (2*(Codec.all H m R w).size) := by
  have b := v.allPlus.invoice s (2^v.height)
    (Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤v.height from hh)) rate A
  refine ⟨b.1,Nat.le_trans b.2 (Nat.mul_le_mul_left _ ?_)⟩
  have e := fullCost v.allPlus.homes.moving (Homes.ranks (Codec.all H m R w))
    (Homes.readAt (Codec.all H m R w) id) [] v.height
  rw [Homes.ranks,List.length_finRange] at e
  exact e
#print axioms fullInvoice

end Graph.Signed.Stationary.Grid.Wire.Deck

namespace EntryClock.Instance.Sheet
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed Graph.Signed.Stationary.Grid
open Port Port.Box
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] {X Y : Type} {a : Codec X} {b : Codec Y}
   (e : Recode a b) {k g m n : Nat}

def leftFeed (K : Type) [CommRing K] (n : Nat) : Feed K n :=
  ⟨fun _ => 1,id,fun _ h => h⟩
def rightFeed : Feed K a.size :=
  ⟨fun _ => 1,e.dst,fun _ _ => Nat.lt_of_lt_of_eq (b.rank _).isLt e.equal.symm⟩

variable (u : Port.Box K k a.size g) (v : Port.Box K k m g) (len : m = a.size)
def together (len : m = a.size) : Port.Box K k a.size g :=
  mix [(leftFeed K a.size,u),(rightFeed e,(permute e k g).serial (resize v len))]

theorem togetherEval (c : K) (x : Port.Bank K) (h d i : Nat) (hi : i<a.size) :
    (together e u v len).eval c x h d i =
      u.eval c x h d i + v.eval c ((permute e k g).eval c x) h d (e.dst i) := by
  have r : e.dst i < a.size := Nat.lt_of_lt_of_eq (b.rank _).isLt e.equal.symm
  rw [together,mix_eval _ _ _ _ _ _ hi]
  simp only [weighted,leftFeed,rightFeed,id_eq,one_mul,add_zero]
  rw [serial_eval _ _ _ _ _ _ _ r,resized]

theorem togetherInvoice (J : Nat) (rate : Nat → Nat) :
    (together e u v len).fee = u.fee +
      ((permute (K:=K) e k g).fee + v.fee + scans 1 (combine (K:=K) e)) ∧
    (together e u v len).cost J rate = u.cost J rate +
      ((permute (K:=K) e k g).cost J rate + v.cost J rate + price J rate (combine (K:=K) e)) := by
  rw [together,mix_fee _ a.pos,mix_cost _ _ _ a.pos]
  simp only [expense,List.length_cons,List.length_nil,serial_fee,serial_cost,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,(sameFee v len J rate).1,
    (sameFee v len J rate).2,(combineCost (K:=K) e 1 rate).1,(combineCost (K:=K) e J rate).2]
  simp only [Nat.one_mul,Nat.mul_add,Nat.mul_one,Nat.mul_two,Nat.zero_add,Nat.add_zero,Nat.add_assoc,and_true]

#print axioms togetherInvoice
#print axioms togetherEval
end EntryClock.Instance.Sheet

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
def selectMoving : Wire.Deck K (Trailer q × v.Incidence) (2^bH) (pool q) (2^bH) (Raw.width v.bits) (2*g0) :=
  if rad=0 then (DD).allPlus else (GD)
def launchRadius (bH rad : Nat) := if rad=0 then 2^bH else rad
local notation "A0" => v.selectMoving q a fit cut d t bH j low rad
local notation "R0" => launchRadius bH rad

theorem launchZone : (A0).homes.zone [] (R0) = (G0) := by
  by_cases e : rad=0
  · subst rad
    change (DD).allPlus.homes.zone [] (2^(DD).height) = _
    rw [Wire.Deck.fullZone]
    funext i
    exact (decide_eq_true (Nat.zero_le _)).symm
  · rw [selectMoving,launchRadius,ite_eq_right e,ite_eq_right e,v.gradedZone]

theorem launchHeight : (A0).height = bH := by
  rw [selectMoving]
  split
  · rfl
  · exact v.gradedHeight q a fit cut d t bH (2*g0) low j

theorem launchGraph : (A0).graph = (DD).graph := by
  rw [selectMoving]
  split
  · rfl
  · exact v.gradedGraph q a fit cut d t bH (2*g0) low j

theorem launchRead (hb : 0<bH) (hd : rad=0 ∨ 2≤rad)
    (r : Holds (AL) (2*g0) (G0) src (fun l => v.unfoldView q (f l) b p)) :
    Holds (AL) (2*g0) (G0) ((A0).read s (R0) src)
      (fun l y => (v.movingMass q a fit cut d t (hs)).app ((AF) l)
        (LocalStep.cell (Graph.Signed.index y) b p y.2.2.2)) := by
  have zone := v.launchZone q a fit cut d t bH j low rad
  rw [←zone] at r
  have hr : 2≤(R0) := by
    rw [launchRadius]
    split
    · exact Nat.pow_le_pow_right (show 0<2 by decide) (show 1≤bH from hb)
    · exact hd.resolve_left (by assumption)
  have m := (A0).result s (R0) hr r
  rw [zone,v.launchGraph] at m
  intro y ok live l n hn
  rw [m y ok live l n hn]
  refine Eq.trans ?_ (v.entireMove q a fit cut d t bH (2*g0) ((AF) l) y b p n).symm
  apply congrFun
  apply congrArg
  funext z
  rw [PaperCompact.LocalSum.test]
  simp only [unfoldView,admitted,v.liveOnCell]
  rw [← zone]
  rfl

#print axioms launchRead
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
def moverBox : Port.Box K (2*g0) (W) g0 :=
  let eq : (D).size * size (AL) ((A0).homes.zone [] (R0)) = (W) := by rw [v.launchZone]
  Sheet.resize ((((A0).block s (R0)).across (D).pos).liftTo g0) eq
local notation "Mv" => v.moverBox q a fit cut d t bH j s low rad

theorem moverAt (ok : (AL).ok x) (live : (G0) x=true) (l n : Nat) :
    (Mv).eval s.c src l n (i0) =
      (A0).read s (R0) (Sheet.read (AL) (G0) src (p t)) l n (Route.rank (AL) (G0) x) := by
  rw [moverBox,Sheet.resized]
  have e : size (AL) ((A0).homes.zone [] (R0)) = (N) := by rw [v.launchZone]
  have lt := Route.below (AL) ok live
  have hb := ((A0).block s (R0)).acrossEval (D).pos s.c
    (Sheet.read (AL) (G0) src (p t)) src ((D).rank (p t)).val ((D).rank (p t)).isLt
    (by intro l' n' i _;rw [e];rfl)
    l n (Route.rank (AL) (G0) x) (by rw [e];exact lt)
  exact (congrArg (fun u => (((A0).block s (R0)).across (D).pos).eval s.c src l n
     (((D).rank (p t)).val*u+Route.rank (AL) (G0) x)) e.symm).trans hb

theorem moverCosts (J : Nat) (rate : Nat → Nat) :
    (Mv).fee = (D).size * Port.bill (Port.scans 1) ((A0).charge s (R0)) ∧
    (Mv).cost J rate = (D).size * Port.bill (Port.price J rate) ((A0).charge s (R0)) := by
  unfold moverBox
  dsimp only
  rw [(Sheet.sameFee _ _ J rate).1,(Sheet.sameFee _ _ J rate).2]
  exact ((A0).block s (R0)).acrossFee (D).pos J rate

#print axioms moverAt
#print axioms moverCosts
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

local notation "Mv" => v.moverBox q a fit cut d t bH j s low rad
def bothBox : Port.Box K (2*g0) (W) g0 :=
  Sheet.together (E) (Mv) ((BB).across pos)
    ((congrArg ((L) * ·) z.size.symm).trans (Sheet.card (G0) z (v.stillRetained bH j low rad)).symm)
local notation "FB" => v.bothBox q a fit cut d t bH j room useRow z s low rad pos nz
theorem bothRead (hb : 0<bH) (hd : rad=0 ∨ 2≤rad)
    (h : v.commonBank q t bH f b p (G0) src (2*g0))
    (l n : Nat) (hn : n<2^(2*g0)) (hc : s.c=v.half)
    (ok : (AL).ok x) (live : (G0) x=true) (key : (D).ok (p t)) :
    (FB).eval s.c src l n (i0) =
    (Threshold.sum (hs) (fun i => atSite i (v.forwardArcs q a fit cut d i (Shared.tick q t)))).app
      ((AF) l) (LocalStep.cell x b p n) := by
  have lt : (i0) < (W) :=
    Port.below ((D).rank (p t)).isLt (Route.below (AL) ok live)
  refine Eq.trans (Sheet.togetherEval (E) (Mv) ((BB).across pos) ((congrArg ((L) * ·) z.size.symm).trans (Sheet.card (G0) z (v.stillRetained bH j low rad)).symm) s.c src l n (i0) lt) ?_
  rw [Sheet.destination (G0) z x (v.stillRetained bH j low rad) pos nz ok live _ key]
  rw [Sheet.parallelEval _ z x _ pos nz _ z.size.symm _ _ ok live _ _ _ (z.chart.rank _).isLt]
  rw [v.separate,Op.add_apply]
  have eq := v.launchRead q a fit cut d t bH j s f b p _ low rad hb hd
    (v.readActive q t bH f b p _ src h key) x ok live l n hn
  have eq' := v.staticValid q a fit cut d t bH room useRow z s (AF) x b p _ src
    (v.commonAdmitted q t bH j f b p src low rad _ h)
    (v.stillRetained bH j low rad) ok live hn hc key rfl l
  exact congr (congrArg (fun y : K => (y + ·)) ((v.moverAt q a fit cut d t bH j s x p src low rad ok live l n).trans eq)) eq'
#print axioms bothRead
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
variable (neutral : Sheet.neutral U)
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep U)).length)
variable (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) U)
local notation "E" => Sheet.exchange U z pos nz neutral
local notation "N" => Route.size (AL) U
local notation "W" => Codec.size (D)*(N)
local notation "I" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) U x
local notation "B" => v.returnStage q d t (hs) (distinctHomes bH) (insideHomes bH)
    (Nat.le_of_eq (countHomes bH)) room (markerRoom q) useRow z s

def returnPacket : Port.Box K (2*g0) (W) g0 :=
  Sheet.sandwich (E) ((B).across pos) (congrArg (_ * ·) z.size)

local notation "R" => v.returnPacket q d t bH room useRow z s U neutral pos nz
theorem packetReturn
    (h : v.commonBank q t bH f b p U src (2*g0))
    (l n : Nat) (hn : n<2^(2*g0)) (hc : s.c=v.half)
    (ok : (AL).ok x) (live : U x=true) (key : (D).ok (p t)) :
    (R).eval s.c src l n (I) =
      (v.fullReturn q fit d t (hs)).app (f l) (LocalStep.cell x b p n) := by
  have lt : (I)<(W) := by
    have rb := Route.below _ ok live
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left rb _)
      (by rw [← Nat.succ_mul];exact Nat.mul_le_mul_right _ ((D).rank (p t)).isLt)
  refine Eq.trans (Sheet.sandEval (E) ((B).across pos) (congrArg (_ * ·) z.size) s.c src l n (I) lt) ?_
  rw [
      Sheet.destination U z x neutral pos nz ok live _ key,
      Sheet.parallelEval U z x neutral pos nz _ z.size.symm _ _ ok live _ _ _ (z.chart.rank _).isLt]
  exact v.nativeReturn q fit d t (hs) (distinctHomes bH) (insideHomes bH)
    (Nat.le_of_eq (countHomes bH)) room (markerRoom q) useRow z s f x b p _
    (v.readStatic q t bH z f x b p U src h neutral ok live s.c) l n hn hc
    ((z.fits _).mpr ⟨⟨ok.1,rfl⟩,key⟩)
#print axioms packetReturn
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
variable (neutral : Sheet.neutral U)
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep U)).length)
variable (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) U)
local notation "E" => Sheet.exchange U z pos nz neutral
local notation "N" => Route.size (AL) U
local notation "W" => Codec.size (D)*(N)
local notation "I" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) U x
local notation "B" => v.returnStage q d t (hs) (distinctHomes bH) (insideHomes bH)
    (Nat.le_of_eq (countHomes bH)) room (markerRoom q) useRow z s


local notation "R" => v.returnPacket q d t bH room useRow z s U neutral pos nz
local notation "L" => List.length (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep U))
theorem packetReturnPrice (J : Nat) (rate : Nat → Nat) :
    (R).fee ≤ (4+effort (2^bH) 16 (18*tails q))*(W) ∧
    (R).cost J rate = 32*(J*(W)*rate w) := by
  let V := (2^pool q)^(2^bH) * (Chirp.M w)^17
  have equal : (W) = (L)*V := by
    rw [Sheet.card U z neutral,z.size,← Twin.size]
    change _ * ((Static.chart _ _).size * (D).size) = _
    simp only [Static.chart,Codec.marks,Codec.word,Twin.digits,Codec.bank_size]
    rfl
  have e := Sheet.sandCost (E) ((B).across pos) (congrArg (_ * ·) z.size) J rate
  have e1 : (R).fee = 4*(W)+((B).across pos).fee := e.1
  have e2 : (R).cost J rate=((B).across pos).cost J rate := e.2
  have hz := v.returnCharge q d t (hs) (distinctHomes bH) (insideHomes bH)
    (Nat.le_of_eq (countHomes bH)) room (markerRoom q) useRow z s J rate
  have h := (B).acrossFee pos J rate
  rw [e1,e2,h.1,h.2,hz.2,Nat.add_mul]
  constructor
  · have bound := Nat.mul_le_mul_left (L) hz.1
    rw [Nat.mul_left_comm,← equal] at bound
    exact Nat.add_le_add_left bound _
  · rw [equal];unfold V;ac_rfl
#print axioms packetReturnPrice
end EntryClock.Instance

namespace EntryClock.Instance.Sheet
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary.Grid
variable {X Y : Type} (D : Codec X) (z : X) (a : Codec Y)
  {T : Nat} (t : Fin T)
def turn (u : Nat → X) (i : Nat) : X :=
  if i=0 then u t else if i=t.val then u 0 else u i
theorem twice (u : Nat → X) : turn t (turn t u)=u := by
  funext i
  by_cases j : i=0
  · subst i; by_cases k : t.val=0 <;> simp [turn,k]
  by_cases k : i=t.val
  · subst i;simp [turn,j]
  simp [turn,j,k]

local notation "ALL" => Codec.bank D z T
local notation "P" => Codec.bank D z (T-1)
theorem turnOK (u : Nat → X) (h : (ALL).ok u) : (ALL).ok (turn t u) := by
  rw [Codec.bank_ok] at *
  constructor
  · intro i hi
    unfold turn;split
    · exact h.1 t t.isLt
    split
    · exact h.1 0 (by omega)
    exact h.1 i hi
  · intro i hi
    have k : i ≠ t.val := by omega
    have r : i ≠ 0 := by omega
    simp only [turn,ite_eq_right r,ite_eq_right k]
    exact h.2 _ hi

include t in
theorem pairOK (u : Nat → X) :
    (ALL).ok u ↔ (P).ok (Codec.tail u) ∧ D.ok (u 0) := by
  cases T with
  | zero => exact Fin.elim0 t
  | succ n => exact Iff.rfl

def focus : Recode ((ALL).pair a) ((P).pair (D.pair a)) where
  put x := (Codec.tail (turn t x.1),x.1 t,x.2)
  get y := (turn t (Codec.cons y.2.1 y.1),y.2.2)
  forward x hx := by
    have w := (pairOK D z t _).mp (turnOK D z t x.1 hx.1)
    exact ⟨w.1,w.2,hx.2⟩
  backward y hy := ⟨turnOK D z t _ ((pairOK D z t _).mpr ⟨hy.1,hy.2.1⟩),hy.2.2⟩
  left x _ := by
    have e : Codec.cons (x.1 t) (Codec.tail (turn t x.1))=turn t x.1 := by
      funext i;cases i <;> rfl
    dsimp only;rw [e,twice]
  right y _ := by
    have e (u : Nat → X) : turn t u t=u 0 := by
      have q := congrFun (twice t u) 0
      exact q
    dsimp only;rw [twice,e];rfl
#print axioms focus
end EntryClock.Instance.Sheet

namespace EntryClock.Instance.Sheet
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary.Grid
variable {X Y : Type} (D : Codec X) (z : X) (a : Codec Y)
  {T : Nat} (t : Fin T)
local notation "ALL" => Codec.bank D z T
local notation "P" => Codec.bank D z (T-1)
local notation "E" => focus D z a t
variable {K : Type} [CommRing K] {g k : Nat} (B : Port.Box K k (D.size*a.size) g)

def surround : Port.Box K k ((ALL).size*a.size) g :=
  sandwich (E) (B.across (P).pos) rfl

def front (g k : Nat) (c : K) (src : Port.Bank K) (u : Nat → X) : Port.Bank K :=
  fun h d i => (permute (E) k g).eval c src h d
    (((P).rank (Codec.tail (turn t u))).val*(D.size*a.size)+i)

theorem surroundEval (c : K) (src : Port.Bank K) (u : Nat → X) (hu : (ALL).ok u)
    (x : Y) (hx : a.ok x) (h d : Nat) :
    (surround D z a t B).eval c src h d (((ALL).rank u).val*a.size+(a.rank x).val) =
      B.eval c (front (g:=g) (k:=k) D z a t c src u) h d
        ((D.rank (u t)).val*a.size+(a.rank x).val) := by
  let h1 := ((ALL).pair a).rank (u,x)
  refine Eq.trans (sandEval (E) (B.across (P).pos) rfl c src h d h1.val h1.isLt) ?_
  unfold Recode.dst
  dsimp only [h1]
  rw [((ALL).pair a).read_rank _ ⟨hu,hx⟩]
  exact B.acrossEval (P).pos c _ _ _ ((P).rank (Codec.tail (turn t u))).isLt (fun _ _ _ _ => rfl)
    h d _ (Port.below (D.rank (u t)).isLt (a.rank x).isLt)

theorem surroundPrice (J : Nat) (rate : Nat → Nat) :
    (surround D z a t B).fee = 4*((ALL).size*a.size)+(P).size*B.fee ∧
    (surround D z a t B).cost J rate = (P).size*B.cost J rate := by
  have h := sandCost (E) (B.across (P).pos) rfl J rate
  have p := B.acrossFee (P).pos J rate
  exact ⟨h.1.trans (congrArg (_ + ·) p.1),h.2.trans p.2⟩
#print axioms surroundEval
#print axioms surroundPrice
end EntryClock.Instance.Sheet

namespace EntryClock.Instance.Sheet
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary.Grid
variable {X Y : Type} (D : Codec X) (z : X) (a : Codec Y)
  {T : Nat} (t : Fin T)
local notation "ALL" => Codec.bank D z T
local notation "P" => Codec.bank D z (T-1)
local notation "E" => focus D z a t
def substitute (u : Nat → X) (y : X) : Nat → X :=
  fun i => if i=t.val then y else u i

theorem putBack (u : Nat → X) (y : X) :
    turn t (Codec.cons y (Codec.tail (turn t u)))=substitute t u y := by
  funext i
  by_cases c : i=t.val
  · subst i;exact Eq.trans (congrFun (twice t (Codec.cons y (Codec.tail (turn t u)))) 0)
      (by simp [substitute,Codec.cons])
  have k : turn t (Codec.cons y (Codec.tail (turn t u))) i=turn t (turn t u) i := by
    by_cases h : i=0
    · subst i
      have l : 0<t.val := by omega
      change Codec.cons _ _ t = turn t u t
      generalize t.val = j at *
      cases j
      · omega
      · rfl
    simp only [turn,ite_eq_right h,ite_eq_right c]
    cases i
    · omega
    · simp [Codec.cons,Codec.tail,turn,c]
  rw [k,twice,substitute,ite_eq_right c]

variable {K : Type} [CommRing K] (g k : Nat)
theorem frontRead (c : K) (src : Port.Bank K) (u : Nat → X) (hu : (ALL).ok u)
    (y : X) (hy : D.ok y) (x : Y) (hx : a.ok x) (h d : Nat) :
    front D z a t g k c src u h d ((D.rank y).val*a.size+(a.rank x).val) =
    src h d (((ALL).rank (substitute t u y)).val*a.size+(a.rank x).val) := by
  let Z := (P).pair (D.pair a)
  let v := (Codec.tail (turn t u),y,x)
  have ok : Z.ok v := ⟨((pairOK D z t _).mp (turnOK D z t _ hu)).1,hy,hx⟩
  refine Eq.trans (permuted (E) k g h d (Z.rank v).val c src) ?_
  change src h d ((((ALL).pair a).rank ((E).get (Z.read (Z.rank v).val))).val) = _
  rw [Z.read_rank v ok]
  dsimp only [focus,v]
  rw [putBack]
  rfl
#print axioms frontRead
end EntryClock.Instance.Sheet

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
variable (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) U)
local notation "A" => retain (AL) U nz
local notation "N" => Route.size (AL) U
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "P" => Codec.bank (D) (Z) (Shared.ticks q - 1)
local notation "S" => Sheet.front (D) (Z) (A) t g0 (2*g0) s.c src p

def keyFamily (k : Nat) :=
  ∀ u, (All).ok u → Holds (AL) k U
    (fun l n i => src l n (((All).rank u).val*(N)+i))
    (fun l => v.unfoldView q (f l) b u)

theorem rankRetained (ok : (AL).ok x) (live : U x=true) :
    ((A).rank x).val = Route.rank (AL) U x := Nat.mod_eq_of_lt (Route.below _ ok live)
theorem takeFront (r : v.keyFamily q bH f b U src (2*g0)) (hu : (All).ok p) :
    v.commonBank q t bH f b p U (S) (2*g0) := by
  intro y hy x ok live l n hn
  have k : (All).ok (Sheet.substitute t p y) := by
    rw [Codec.bank_ok] at hu ⊢
    constructor
    · intro i hi;unfold Sheet.substitute;split
      · exact hy
      exact hu.1 i hi
    intro i hi;rw [Sheet.substitute,ite_eq_right (by omega)]
    exact hu.2 i hi
  unfold Sheet.read
  have e := Sheet.frontRead (D) (Z) (A) t g0 (2*g0) s.c src p hu y hy x ⟨ok,live⟩ l n
  rw [v.rankRetained q bH x U nz ok live] at e
  exact e.trans (r _ k x ok live l n hn)
#print axioms takeFront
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
variable (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) U)
local notation "A" => retain (AL) U nz
local notation "N" => Route.size (AL) U
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "P" => Codec.bank (D) (Z) (Shared.ticks q - 1)
local notation "S" => Sheet.front (D) (Z) (A) t g0 (2*g0) s.c src p
variable (B : Port.Box K (2*g0)
   ((Twin.digits w 17).size*Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) U) g0)
def allKeysBox : Port.Box K (2*g0) ((All).size*(N)) g0 :=
  Sheet.surround (D) (Z) (A) t B
local notation "AB" => v.allKeysBox q t bH U nz B
theorem putFront
    (F : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
    (r : v.keyFamily q bH f b U src (2*g0))
    (act : ∀ y p, v.commonBank q t bH f b p U y (2*g0) →
      ∀ l n, n<2^(2*g0) → ∀ x, (AL).ok x → U x=true → (D).ok (p t) →
      B.eval s.c y l n (((D).rank (p t)).val*(N)+Route.rank (AL) U x) =
        F l (LocalStep.cell x b p n)) :
    v.keyFamily q bH F b U ((AB).eval s.c src) (2*g0) := by
  intro p hu x ok live l n hn
  have e := Sheet.surroundEval (D) (Z) (A) t B s.c src p hu x ⟨ok,live⟩ l n
  rw [v.rankRetained q bH x U nz ok live] at e
  exact e.trans (act _ p (v.takeFront q t bH s f b p U src nz r hu) l n hn x ok live
    (((Codec.bank_ok _ _ _ _).mp hu).1 t t.isLt))
theorem allKeysCost (J : Nat) (rate : Nat → Nat) :
    (AB).fee = 4*((All).size*(N))+(P).size*B.fee ∧
    (AB).cost J rate = (P).size*B.cost J rate :=
  Sheet.surroundPrice (D) (Z) (A) t B J rate
#print axioms putFront
#print axioms allKeysCost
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
local notation "FB" => v.bothBox q a fit cut d t bH j room useRow z s low rad pos nz
local notation "AB" => v.allKeysBox q t bH (G0) nz (FB)
theorem familyForward (hb : 0<bH) (hd : rad=0 ∨ 2≤rad)
    (hc : s.c=v.half) (r : v.keyFamily q bH f b (G0) src (2*g0)) :
    v.keyFamily q bH (fun l =>
      (Threshold.sum (hs) (fun i => atSite i (v.forwardArcs q a fit cut d i (Shared.tick q t)))).app
        ((AF) l)) b (G0) ((AB).eval s.c src) (2*g0) := by
  refine v.putFront q t bH s f b (G0) src nz (FB) _ r ?_
  intro y p h l n hn x ok live key
  exact v.bothRead q a fit cut d t bH j room useRow z s f x b p y low rad pos nz hb hd h l n hn hc ok live key
#print axioms familyForward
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
variable (neutral : Sheet.neutral U)
variable (pos : 0 < (indices (Sheet.body (2^bH) (2^bH) (Raw.width v.bits)) (Sheet.keep U)).length)
variable (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) U)
local notation "E" => Sheet.exchange U z pos nz neutral
local notation "N" => Route.size (AL) U
local notation "W" => Codec.size (D)*(N)
local notation "I" => Fin.val (Codec.rank (D) (p t))*(N)+Route.rank (AL) U x
local notation "B" => v.returnStage q d t (hs) (distinctHomes bH) (insideHomes bH)
    (Nat.le_of_eq (countHomes bH)) room (markerRoom q) useRow z s


local notation "R" => v.returnPacket q d t bH room useRow z s U neutral pos nz
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "P" => Codec.bank (D) (Z) (Shared.ticks q - 1)
local notation "AR" => v.allKeysBox q t bH U nz (R)
theorem familyReturn (hc : s.c=v.half) (r : v.keyFamily q bH f b U src (2*g0)) :
    v.keyFamily q bH (fun l => (v.fullReturn q fit d t (hs)).app (f l)) b U
       ((AR).eval s.c src) (2*g0) := by
  refine v.putFront q t bH s f b U src nz (R) _ r ?_
  intro y p h l n hn x ok live key
  exact v.packetReturn q fit d t bH room useRow z s f x b p U y neutral pos nz h l n hn hc ok live key

include t nz in
theorem splitVolume : (All).size*(N) = (P).size*(W) := by
  have a := Sheet.focus (D) (Z) (retain (AL) U nz) t
  exact a.equal

theorem familyReturnPrice (J : Nat) (rate : Nat → Nat) :
    (AR).fee ≤ (8+effort (2^bH) 16 (18*tails q))*((All).size*(N)) ∧
    (AR).cost J rate = 32*(J*((All).size*(N))*rate w) := by
  have hw := v.splitVolume (w:=w) q t bH U nz
  have e := v.allKeysCost q t bH U nz (R) J rate
  have k := v.packetReturnPrice q d t bH room useRow z s U neutral pos nz J rate
  rw [e.1,e.2,k.2]
  constructor
  · have m := Nat.mul_le_mul_left (P).size k.1
    rw [Nat.mul_left_comm,←hw,Nat.add_mul] at m
    rw [Nat.add_mul]
    omega
  · rw [hw];ac_rfl
#print axioms familyReturn
#print axioms familyReturnPrice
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

include z in
theorem sections (u : 0<(N)) : 0<(L) := by
  have h := Nat.mul_pos (D).pos u
  rw [Sheet.card (G0) z (S0)] at h
  exact Nat.pos_of_mul_pos_right h

def frontTick : Port.Box K (2*g0) (V0) g0 :=
  if e : 0<(N) then
    v.allKeysBox q t bH (G0) e
      (v.bothBox q a fit cut d t bH j room useRow z s low rad
        (v.sections q bH j z low rad e) e)
  else Port.Box.skip

def backTick : Port.Box K (2*g0) (V0) g0 :=
  if e : 0<(N) then
    v.allKeysBox q t bH (G0) e
      (v.returnPacket q d t bH room useRow z s (G0) (S0)
        (v.sections q bH j z low rad e) e)
  else Port.Box.skip
local notation "FT" => v.frontTick q a fit cut d t bH j room useRow z s low rad
local notation "BT" => v.backTick q d t bH j room useRow z s low rad

theorem frontTickRead (hb : 0<bH) (hd : rad=0 ∨ 2≤rad)
    (hc : s.c=v.half) (r : v.keyFamily q bH f b (G0) src (2*g0)) :
    v.keyFamily q bH (fun l =>
      (Threshold.sum (hs) (fun i => atSite i (v.forwardArcs q a fit cut d i (Shared.tick q t)))).app
        ((AF) l)) b (G0) ((FT).eval s.c src) (2*g0) := by
  unfold frontTick
  split
  · exact v.familyForward q a fit cut d t bH j room useRow z s f b src low rad _ _ hb hd hc r
  · next e =>
    intro p _ x ok live
    exact False.elim (e (Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below (AL) ok live)))

theorem backTickRead (hc : s.c=v.half) (r : v.keyFamily q bH f b (G0) src (2*g0)) :
    v.keyFamily q bH (fun l => (v.fullReturn q fit d t (hs)).app (f l)) b (G0)
       ((BT).eval s.c src) (2*g0) := by
  unfold backTick
  split
  · exact v.familyReturn q fit d t bH room useRow z s f b (G0) src (S0) _ _ hc r
  · next e =>
    intro p _ x ok live
    exact False.elim (e (Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below (AL) ok live)))

#print axioms frontTickRead
#print axioms backTickRead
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
local notation "Mv" => v.moverBox q a fit cut d t bH j s low rad
local notation "FB" => v.bothBox q a fit cut d t bH j room useRow z s low rad pos nz
theorem bothPrice (J : Nat) (rate : Nat → Nat) :
    let n := tails q * ((v.linksAt q a t).filter (fun e => calls e.weight)).length
    (FB).fee ≤ (D).size * Port.bill (Port.scans 1) ((A0).charge s (R0)) +
      (5+effort (2^bH) 136 (138*n))*(W) ∧
    (FB).cost J rate = 272*(J*(W)*rate w) := by
  have pr := v.packetPrice q a cut d t bH j room useRow z s low rad pos nz J rate
  have join := Sheet.togetherInvoice (E) (Mv) ((BB).across pos)
    ((congrArg ((L) * ·) z.size.symm).trans (Sheet.card (G0) z (v.stillRetained bH j low rad)).symm) J rate
  have mv := v.moverCosts q a fit cut d t bH j s low rad J rate
  have free : (Mv).cost J rate = 0 := by
    rw [mv.2,show Port.bill (Port.price J rate) ((A0).charge s (R0)) = 0 from
      ((A0).block s (R0)).free J rate,Nat.mul_zero]
  intro n
  refine ⟨Nat.le_trans (Nat.le_of_eq join.1) (Nat.add_le_add (Nat.le_of_eq mv.1) pr.1),join.2.trans ?_⟩
  exact (congrArg (· + _) free).trans ((Nat.zero_add _).trans pr.2)
#print axioms bothPrice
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
local notation "Mv" => v.moverBox q a fit cut d t bH j s low rad
local notation "FB" => v.bothBox q a fit cut d t bH j room useRow z s low rad pos nz
local notation "Z" => fun _ => Twin.blank w
local notation "All" => Codec.bank (D) (Z) (Shared.ticks q)
local notation "P" => Codec.bank (D) (Z) (Shared.ticks q - 1)
local notation "AB" => v.allKeysBox q t bH (G0) nz (FB)
theorem familyForwardPrice (J : Nat) (rate : Nat → Nat) :
    let n := tails q * ((v.linksAt q a t).filter (fun e => calls e.weight)).length
    (AB).fee ≤ (All).size * Port.bill (Port.scans 1) ((A0).charge s (R0)) +
      (9+effort (2^bH) 136 (138*n))*((All).size*(N)) ∧
    (AB).cost J rate = 272*(J*((All).size*(N))*rate w) := by
  have hw := v.splitVolume (w:=w) q t bH (G0) nz
  have hf : (P).size*(D).size = (All).size := by
    rw [Codec.bank_size,Codec.bank_size,← Nat.pow_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (show 1≤Shared.ticks q from Nat.lt_of_le_of_lt (Nat.zero_le t.val) t.isLt)]
  have e := v.allKeysCost q t bH (G0) nz (FB) J rate
  have k := v.bothPrice q a fit cut d t bH j room useRow z s low rad pos nz J rate
  intro n
  rw [e.1,e.2,k.2]
  constructor
  · have m := Nat.mul_le_mul_left (P).size k.1
    rw [Nat.mul_add,← Nat.mul_assoc,hf,Nat.mul_left_comm (P).size _ (W),←hw,Nat.add_mul] at m
    unfold n
    rw [Nat.add_mul]
    omega
  · rw [hw];ac_rfl
#print axioms familyForwardPrice
end EntryClock.Instance

namespace EntryClock.Shared
open Graph.Signed PhaseClock
variable (q : Plan)
theorem hasRank : 0<R q := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide : 0<2)) (Nat.le_add_left ..)
def rankDigits : Codec (Fin (R q)) where
  size := R q
  pos := hasRank q
  ok _ := True
  read i := ⟨i % R q,Nat.mod_lt _ (hasRank q)⟩
  rank i := i
  valid _ _ := trivial
  read_rank i _ := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rank_read _ h := Nat.mod_eq_of_lt h
def fillRank (r : Ranks q) (i : Nat) : Fin (R q) :=
  if h : i<q.B then r ⟨i,h⟩ else ⟨0,hasRank q⟩
local notation "B0" => Codec.bank (rankDigits q) (Fin.mk 0 (hasRank q)) q.B

def rankChart : Codec (Ranks q) where
  size := (B0).size
  pos := (B0).pos
  ok _ := True
  read i x := (B0).read i x.val
  rank r := (B0).rank (fillRank q r)
  valid _ _ := trivial
  read_rank r _ := by
    have hf : (B0).ok (fillRank q r) := by
      rw [Codec.bank_ok]
      exact ⟨fun _ _ => trivial,fun i hi => dite_eq_right (Nat.not_lt.mpr hi)⟩
    funext i
    rw [(B0).read_rank _ hf,fillRank,dite_eq_left i.isLt]
  rank_read i h := by
    have e : fillRank q (fun x => (B0).read i x.val) = (B0).read i := by
      funext j;unfold fillRank;split
      · rfl
      · next a => exact (((Codec.bank_ok ..).mp ((B0).valid i h)).2 j (Nat.le_of_not_lt a)).symm
    rw [e,(B0).rank_read _ h]

theorem rankReady (r : Ranks q) : (rankChart q).ok r := trivial
theorem rankVolume : (rankChart q).size=(R q)^q.B := by
  change (B0).size = _
  rw [Codec.bank_size]
  rfl
#print axioms rankChart
#print axioms rankVolume
end EntryClock.Shared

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
theorem tickPrice (J : Nat) (rate : Nat → Nat) :
    let n := tails q * ((v.linksAt q a t).filter (fun e => calls e.weight)).length
    (FT).fee ≤ (All).size * Port.bill (Port.scans 1) ((A0).charge s (R0)) +
      (9+effort (2^bH) 136 (138*n))*(V0) ∧
    (FT).cost J rate = 272*(J*(V0)*rate w) := by
  intro n
  unfold frontTick
  split
  · exact v.familyForwardPrice q a fit cut d t bH j room useRow z s low rad _ _ J rate
  · next no =>
    refine ⟨Nat.zero_le _,?_⟩
    change 0 = _
    rw [Nat.eq_zero_of_not_pos no,Nat.mul_zero,Nat.mul_zero,Nat.zero_mul,Nat.mul_zero]

theorem tickBackPrice (J : Nat) (rate : Nat → Nat) :
    (BT).fee ≤ (8+effort (2^bH) 16 (18*tails q))*(V0) ∧
    (BT).cost J rate = 32*(J*(V0)*rate w) := by
  unfold backTick
  split
  · exact v.familyReturnPrice q d t bH room useRow z s (G0) (S0) _ _ J rate
  · next no =>
    refine ⟨Nat.zero_le _,?_⟩
    change 0 = _
    rw [Nat.eq_zero_of_not_pos no,Nat.mul_zero,Nat.mul_zero,Nat.zero_mul,Nat.mul_zero]

theorem tickInvoice (J : Nat) (rate : Nat → Nat) :
    (FT).cost J rate + (BT).cost J rate = 304*(J*(V0)*rate w) := by
  rw [(v.tickPrice q a fit cut d t bH j room useRow z s low rad J rate).2,
    (v.tickBackPrice q d t bH j room useRow z s low rad J rate).2,←Nat.add_mul]
#print axioms tickPrice
#print axioms tickBackPrice
#print axioms tickInvoice
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program Shared Private
open PaperCompact PaperSupport KeySpace.Contact
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g : Nat} (fit : w≤g) (cap : Capped q.D (4*q.b+1)) (i : Nat)
variable (c : v.MarkLine) (b : CutAt) (dst : Nat → Fin 16)
local notation "Adr" => Fin (2^v.bits)
local notation "X" => Adr × Index (Bank q w)
local notation "D" => c.target v q (w:=w)
local notation "Hold" => b.agrees (K:=K) (D)
local notation "E" => Private.pull (id : Adr → Adr)
theorem flatPass (a : Endo K q w) :
    (Hold) ((E) (fun _ => Contact.spectator a)) ((E) (fun _ => Contact.spectator a)) := by
  apply b.agreesSelf
  intro m z hz p hp
  exact (congrArg (fun y => a.app y p.2.2.2) (funext (fun u => hz (p.1,p.2.1,p.2.2.1,u) hp))).trans
      (a.app_zero _)

theorem phasePass (j : V (pool q)) :
    (Hold) ((E) (fun _ => Graph.Signed.b .decoder j)) ((E) (fun _ => Graph.Signed.b .decoder j)) := by
  apply b.agreesSelf
  intro m z hz p hp
  simp only [Private.pull,id_eq,Graph.Signed.b,hz p hp]
  unfold twist;split <;> grind

theorem fixedSum {A : Type} (F : A → Op K (X)) (xs : List A)
    (h : ∀ x, (Hold) (F x) (F x)) :
    (Hold) (Threshold.sum xs F) (Threshold.sum xs F) := by
  induction xs with
  | nil => exact .zero
  | cons x xs ih => exact (h x).add ih

theorem returnPass (k : Nat) (z : Deck q) :
    let B := v.column q dst * v.receiveAt q fit cap i k * v.selector q z
    (Hold) B B := by
  intro B
  let r := rebook q (bookOf q (K:=K) (w:=w) i z dst) (v.outputGate q fit i)
  have e : B = (E) (fun _ => r.lead cap .decoder v.half k) := by
    have cut : frontPart z.chosen q.B = (tailPart z.chosen 0 : Endo K q w) := by
      apply Op.point
      intro f y
      simp only [tailPart,frontPart,shutter]
      split <;>split
      · rfl
      · next h g => exact False.elim (g (fun j _ => h j j.isLt))
      · next h g => exact False.elim (h (fun j _ => g j (Nat.zero_le _)))
      · rfl
    simp only [B,receiveAt,column,selector,Private.comp,mul_assoc,cut]
    exact congrArg (fun s => (E) (fun _ => s))
      (decoderColumn q cap (bookOf q i z dst) (v.outputGate q fit i) _ v.hh k)
  rw [e,r.normalized cap _ _ v.hh]
  exact (v.phasePass q (w:=w) c b (r.finish cap)).mul (v.flatPass q c b ((r.strand .decoder).weight (count q)))
theorem passReply (k : Nat) :
    let B := v.column q dst * v.receiveAt q fit cap i k
    (Hold) B B := by
  intro B
  have eq : Threshold.sum (candidates q) (v.selector (w:=w) q) = 1 := by
    have sum (xs : List (Deck q)) :
        Threshold.sum xs (v.selector (w:=w) q) = (E) (fun _ =>
          Contact.spectator (Threshold.sum xs (fun z => (frontPart z.chosen q.B : Endo K q w)))) := by
      induction xs with
      | nil => rfl
      | cons z zs ih => rw [Threshold.sum,Threshold.sum,ih];rfl
    rw [sum,Shared.partition];rfl
  rw [←mul_one B,←eq,←Threshold.left]
  exact v.fixedSum q c b _ _ (v.returnPass q fit cap i c b dst k)

theorem flatCenter (z : Deck q) :
    let A := v.actionAtRank q (fun _ => 0) fit cap i z
    (Hold) A A := by
  let r := bookOf q (K:=K) (w:=w) i z (fun _ => 0)
  exact (v.phasePass q (w:=w) c b (r.finish cap)).mul (v.flatPass q c b
    (widen (q:=q) (z.scale (All K w) * v.perBlock q fit i r Piece.m)))

theorem flatEnd (hs : List Nat) (k : Nat) :
    let B := v.column q dst * v.finale q fit cap hs k
    (Hold) B B := by
  dsimp only [finale]
  rw [left_distrib,←mul_assoc]
  refine OneTail.Rel.add (OneTail.Rel.mul
    (v.flatPass q c b (frontPart (shortRank q dst) q.B)) (v.fixedSum q c b _ _ ?_))
    (OneTail.Rel.mul ?_ (v.fixedSum q c b _ _ ?_))
  · intro z
    unfold bypassFor
    split
    · exact v.flatPass q c b (frontPart z.chosen q.B)
    · exact .zero
  · rw [replies,←Threshold.left]
    exact v.fixedSum q c b _ _ (fun t => v.passReply q fit cap t c b dst k)
  · intro z
    unfold middleFor
    split
    · exact .zero
    split
    · apply v.fixedSum
      intro t
      split
      · unfold ownerBlock
        split
        · exact (v.flatPass q c b (frontPart z.chosen q.B)).mul (v.flatCenter q fit cap t c b z)
        · exact .zero
      · exact .zero
    · exact .zero
#print axioms flatEnd
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program Shared Private
open PaperCompact PaperSupport KeySpace.Contact
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan)
    {w g : Nat} (fit : w≤g) (cap : Capped q.D (4*q.b+1)) (i : Nat)
variable (b : CutAt) (low : Nat → Bool) (h n : Nat)
local notation "Adr" => Fin (2^v.bits)
local notation "X" => Adr × Index (Bank q w)
local notation "W" => (Nat → Adr) × Index (Bank q w)
variable (u : Nat → Fin (2^v.bits))
def siteLine := v.slotLine i (fun j => (u j).val) low h n
def allGrade (x : W) := v.offset low h n (fun _ _ => false,x.2.2.1,fun j => (x.1 j).val)
local notation "D" => v.allGrade q (w:=w) low h n
local notation "F" => MarkLine.target v q (w:=w) (v.siteLine i low h n u)
def insertCell (y : X) : W := (edit i u y.1,y.2)
theorem siteWeight (y : X) :
    (D) (v.insertCell q i u y)=(F) y := by
  have eq : (fun j => (edit i u y.1 j).val)=v.slotReg i (fun j => (u j).val) y.1 := by
    funext j;unfold edit slotReg
    split
    · rw [Nat.div_eq_of_lt (u j).isLt,Nat.zero_mul,Nat.zero_add]
    · rfl
  simp only [allGrade,insertCell,eq]
  rfl

def seat (x : W) : X := (x.1 i,x.2)
theorem seatWeight (x : W) :
    (D) x=(v.siteLine i low h n x.1).target v q (v.seat q i x) := by
  have eq : edit i x.1 (x.1 i)=x.1 := by funext j;unfold edit;split <;>simp_all
  rw [←v.siteWeight q i low h n x.1,insertCell,seat,eq]

def overCell (A : (Nat → Adr) → Op K (X)) : Op K (W) where
  app f x := (A x.1).app (f ∘ v.insertCell q i x.1) (v.seat q i x)
  linear f z x := (A x.1).linear (f ∘ v.insertCell q i x.1) (z ∘ v.insertCell q i x.1) _

theorem sitesAgree (A B : (Nat → Adr) → Op K (X)) (ok : ∀ r,
    b.agrees ((v.siteLine i low h n r).target v q) (A r) (B r)) :
    b.agrees (D) (v.overCell q i A) (v.overCell q i B) := by
  constructor
  all_goals
    apply Op.point
    intro f z
    have ht := ok z.1
    have lo := congrArg (fun p : Op K (X) => p.app (f ∘ v.insertCell q i z.1) (v.seat q i z)) ht.low
    have hi := congrArg (fun p : Op K (X) => p.app (f ∘ v.insertCell q i z.1) (v.seat q i z)) ht.high
    have dn := congrArg (fun p : Op K (X) => p.app (f ∘ v.insertCell q i z.1) (v.seat q i z)) ht.down
    have up := congrArg (fun p : Op K (X) => p.app (f ∘ v.insertCell q i z.1) (v.seat q i z)) ht.up
    simp only [Op.mul_apply,CutAt.L,CutAt.A,Native.read,overCell,v.seatWeight q i low h n z,
      Function.comp_def,v.siteWeight] at *
    first | exact lo | exact hi | exact dn | exact up
#print axioms sitesAgree
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program Shared Private
open PaperCompact PaperSupport KeySpace.Contact
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q) (cap : Capped q.D (4*q.b+1))
variable (b : CutAt) (low : Nat → Bool) (h n : Nat) (hs : List Nat) (j l : Nat)
local notation "Adr" => Fin (2^v.bits)
local notation "X" => Adr × Index (Bank q w)
local notation "W" => (Nat → Adr) × Index (Bank q w)
local notation "D" => v.allGrade q (w:=w) low h n
local notation "Hold" => b.agrees (K:=K) (D)
local notation "F" => atSite 0 (v.finale q fit cap hs l)

theorem gatherAgree {T : Type} (xs : List T) (f g : T → Op K (W))
    (r : ∀ x, (Hold) (f x) (g x)) :
    (Hold) (Threshold.sum xs f) (Threshold.sum xs g) := by
  induction xs with
  | nil => exact .zero
  | cons x xs ih => exact (r x).add ih

theorem plainAgrees : (Hold) (v.plainColumns q) (v.plainColumns q) := by
  apply v.gatherAgree
  intro x;split
  · exact v.sitesAgree q 0 b low h n (fun _ => v.column q (digitTape q x)) (fun _ => v.column q (digitTape q x))
      (fun r => v.flatPass q (v.siteLine 0 low h n r) b (frontPart (shortRank q (digitTape q x)) q.B))
  · exact .zero

def clippedSweep :=
  atSite 0 (v.finale q fit cap hs l) *
    Threshold.sum hs (fun i => v.overCell q i (fun u =>
      v.maskedPad q a fit cut cap i (v.siteLine i low h n u) b j))

variable (dst : Nat → Fin 16)
local notation "PC" => atSite 0 (v.column (w:=w) q dst)
theorem clipJoint :
    (Hold) ((PC) * v.jointSweep q a fit cut cap hs j l * v.plainColumns q)
      ((PC) * v.clippedSweep q a fit cut cap b low h n hs j l * v.plainColumns q) := by
  rw [v.jointEq,homeSweep,clippedSweep,←mul_assoc,←mul_assoc,←siteMul]
  refine OneTail.Rel.mul (OneTail.Rel.mul ?_ ?_) (v.plainAgrees q b low h n)
  · exact v.sitesAgree q 0 b low h n (fun _ => v.column q dst * v.finale q fit cap hs l)
      (fun _ => v.column q dst * v.finale q fit cap hs l)
      (fun r => v.flatEnd q fit cap (v.siteLine 0 low h n r) b dst hs l)
  · apply v.gatherAgree
    intro i
    exact v.sitesAgree q i b low h n (fun _ => v.padEmit q a fit cut cap i j)
      (fun u => v.maskedPad q a fit cut cap i (v.siteLine i low h n u) b j)
      (fun u => v.padEmitClipped q a fit cut cap i (v.siteLine i low h n u) b j)
#print axioms clipJoint
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program Shared Private
open PaperCompact PaperSupport KeySpace.Contact AuxStage
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q) (cap : Capped q.D (4*q.b+1))
variable (b : CutAt) (low : Nat → Bool) (h n : Nat) (hs : List Nat) (j l : Nat)
local notation "Adr" => Fin (2^v.bits)
local notation "N" => 256*q.D
local notation "W" => (Nat → Adr) × Index (Bank q w)
local notation "D" => v.allGrade q (w:=w) low h n
local notation "Y" => Aux w (N) (delay q)
local notation "U" => (Nat → Adr) × Index (Y)
local notation "Z" => (U) × Nat
def nowTape (s : Y) : Shorts := fun t =>
  if h : t<(N) then (s.1 ⟨t,h⟩).1 else
    if e : t-(N)<delay q then s.2.2 ⟨_,e⟩ else 0

def currentKeys (s : Y) : AllKeys w := fun t => (Active.expand s.1 t).2

theorem isEarly (s : Y) : Early (N) (currentKeys q s) := by
  intro i hi t ht
  simp only [currentKeys,Active.expand,dite_eq_left hi,dite_eq_right (Nat.not_lt.mpr ht)]

theorem concreteOut (s : Y) : layout (nowTape q s) (currentKeys q s) s.2=s := by
  have e : (fun t => (nowTape q s t,currentKeys q s t)) =
      (fun t => if t<(N) then Active.expand s.1 t else (nowTape q s t,currentKeys q s t)) := by
    funext t;split
    · next h => simp only [currentKeys,nowTape,Active.expand,dite_eq_left h]
    · rfl
  unfold layout
  rw [e]
  have r : Active.restrict (n:=(N))
      (fun t => if t<(N) then Active.expand s.1 t else (nowTape q s t,currentKeys q s t)) = s.1 := by
    funext t
    simp only [Active.restrict,t.isLt,ite_true]
    exact congrFun (Active.recover s.1) t
  rw [r]

def currentCell (x : Z) : W :=
  (x.1.1,x.1.2.1,x.1.2.2.1,shortRank q (nowTape q x.1.2.2.2),currentKeys q x.1.2.2.2,x.2)

def dataGrade (x : Z) := (D) (v.currentCell q x)

def throughSweep (B : Op K (W)) : Op K (Z) where
  app f x := (atSite 0 (v.column q (nowTape q x.1.2.2.2)) * B * v.plainColumns q).app
    (v.liftInput q x.1.2.2.2.2 (fun z d => f (z,d))) (v.currentCell q x)
  linear f r x := (atSite 0 (v.column q (nowTape q x.1.2.2.2)) * B * v.plainColumns q).linear
    (v.liftInput q x.1.2.2.2.2 (fun z d => f (z,d)))
    (v.liftInput q x.1.2.2.2.2 (fun z d => r (z,d))) (v.currentCell q x)
theorem projectedClip :
    b.agrees (v.dataGrade q low h n)
      (v.throughSweep q (v.jointSweep q a fit cut cap hs j l))
      (v.throughSweep q (v.clippedSweep q a fit cut cap b low h n hs j l)) := by
  constructor
  all_goals
    apply Op.point
    intro f z
    have ht := v.clipJoint q a fit cut cap b low h n hs j l (nowTape q z.1.2.2.2)
    let rd := fun p : Op K (W) => p.app
      (v.liftInput q z.1.2.2.2.2 (fun x d => f (x,d))) (v.currentCell q z)
    have lo := congrArg rd ht.low
    have hi := congrArg rd ht.high
    have dn := congrArg rd ht.down
    have up := congrArg rd ht.up
    simp only [rd,throughSweep,Op.mul_apply,CutAt.L,CutAt.A,Native.read,dataGrade,allGrade,currentCell] at *
    first | exact lo | exact hi | exact dn | exact up
#print axioms projectedClip
variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
    (once : hs.Nodup) (small : ∀ x ∈ hs, x<2^h)

include space size once small in
theorem fullAction (f : Z → K) (x : Z) :
    (v.throughSweep q (v.jointSweep q a fit cut cap hs j l)).app f x =
    Threshold.sum hs fun i =>
      if x.1.2.2.1 i then
        v.chosenAction q a fit i
          (v.incoming q (fun z d => f (z,d)) x.1.1 x.1.2.1 x.1.2.2.1 i)
          (x.1.1 i,x.1.2.2.2) x.2 else 0 := by
  obtain ⟨⟨u,m,p,s⟩,d⟩ := x
  have e := v.sweepAccepted q a fit space cut size cap hs once small j l (nowTape q s)
    s.2 (fun z d => f (z,d)) u m p (currentKeys q s) (isEarly q s) d
  refine e.trans ?_
  apply Ghost.sameSum
  intro i _
  unfold onHome
  erw [concreteOut]
#print axioms fullAction
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program Shared Private
open PaperCompact PaperSupport KeySpace.Contact AuxStage
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q) (cap : Capped q.D (4*q.b+1))
variable (b : CutAt) (low : Nat → Bool) (h n : Nat) (hs : List Nat) (j l : Nat)
local notation "Adr" => Fin (2^v.bits)
local notation "N" => 256*q.D
local notation "W" => (Nat → Adr) × Index (Bank q w)
local notation "D" => v.allGrade q (w:=w) low h n
local notation "Y" => Aux w (N) (delay q)
local notation "U" => (Nat → Adr) × Index (Y)
local notation "Z" => (U) × Nat
def storedTail (s : Y) (r : Ranks q) : Rest w (N) (delay q) :=
  (s.2.1,fun j => digitTape q (fromRank q r) ((N)+j.val))
def sourceCell (s : Y) (x : W) : Z :=
  ((x.1,x.2.1,x.2.2.1,layout (digitTape q (fromRank q x.2.2.2.1)) x.2.2.2.2.1
    (storedTail q s x.2.2.2.1)),x.2.2.2.2.2)

theorem sameTail (s : Y) (z : Deck q) (h : plainDeck q z = true)
    (ok : agreesPad q (digitTape q z) (nowTape q s)) :
    storedTail q s (shortRank q (digitTape q z)) = s.2 := by
  unfold storedTail
  rw [deckTape q z h,fromChosen]
  refine Prod.ext rfl ?_
  funext j
  have len : (N)+j.val<pitch q*q.B := by
    have hh : j.val < 64*q.b*q.B-(N) := j.isLt
    unfold pitch
    omega
  have out := (padSpan ..).mp ok _ (Nat.le_add_right _ _) len
  simpa only [nowTape,dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right (N) j.val)),
    Nat.add_sub_cancel_left,dite_eq_left j.isLt] using out.symm

theorem sourceBack (x : Z) :
    v.sourceCell q x.1.2.2.2 (v.currentCell q x) = x := by
  obtain ⟨⟨u,m,p,s⟩,d⟩ := x
  let r := fromRank q (shortRank q (nowTape q s))
  have rk : r.chosen=shortRank q (nowTape q s) := by
    funext i;exact ((isRank q r _).mpr rfl i i.isLt).symm
  have plain : plainDeck q r=true := _root_.decide_eq_true (fun j => by
    rw [rk];exact (ordinary q _ j).isLt)
  have eq := (tapeRank ..).mp ((deckTape q r plain).trans rk)
  have ok := (padSpan q (digitTape q r) (nowTape q s)).mpr
    (fun j _ hj => (eq j hj).symm)
  have t := sameTail q s r plain ok
  rw [deckTape q _ plain,rk] at t
  have u0 : layout (digitTape q r) (currentKeys q s) s.2=s := by
    refine Eq.trans ?_ (concreteOut q s)
    refine Prod.ext ?_ rfl
    funext j
    have pos : 0<pitch q := Nat.mul_pos (by decide) q.pos
    have len : j.val<pitch q*q.B := by
      rw [Nat.mul_comm (pitch q)];exact (Nat.div_lt_iff_lt_mul pos).mp (q.blockFits j.isLt)
    simp only [layout,Active.restrict,eq _ len]
  simp only [sourceCell,currentCell,t]
  exact congrArg (fun y => ((u,m,p,y),d)) u0

theorem replaceTail (s : Y) (z : Deck q) (h : plainDeck q z=true)
    (ok : agreesPad q (digitTape q z) (nowTape q s)) (f : Z → K) :
    let P := atSite 0 (v.column (w:=w) q (digitTape q z))
    P.app (f ∘ v.sourceCell q s) = P.app (v.liftInput q s.2 (fun y d => f (y,d))) := by
  funext u
  simp only [atSite,column,pull,id_eq,Contact.spectator,frontPart,shutter]
  split
  · next e =>
    have r : u.2.2.2.1=shortRank q (digitTape q z) := funext fun j => e j j.isLt
    simp only [Function.comp_apply,sourceCell,liftInput,r,sameTail q s z h ok]
  · rfl
#print axioms replaceTail
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program Shared Private
open PaperCompact PaperSupport KeySpace.Contact AuxStage
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q) (cap : Capped q.D (4*q.b+1))
variable (b : CutAt) (low : Nat → Bool) (h n : Nat) (hs : List Nat) (j l : Nat)
local notation "Adr" => Fin (2^v.bits)
local notation "N" => 256*q.D
local notation "W" => (Nat → Adr) × Index (Bank q w)
local notation "D" => v.allGrade q (w:=w) low h n
local notation "Y" => Aux w (N) (delay q)
local notation "U" => (Nat → Adr) × Index (Y)
local notation "Z" => (U) × Nat
theorem readPlain (f : W → K) (x : W) :
    (v.plainColumns q).app f x =
      if plainDeck q (fromRank q x.2.2.2.1) then f x else 0 := by
  let r := fromRank q x.2.2.2.1
  have eq : edit 0 x.1 (x.1 0)=x.1 := by
    funext j; unfold edit;split <;>simp_all
  rw [plainColumns,sumApp,←onceDeck q r (if plainDeck q r then f x else 0)]
  apply Ghost.sameSum
  intro z _
  have g : z=r ↔ z.data=r.data := by generalize r=o; cases z;cases o;simp
  by_cases a : z=r
  · rw [ite_eq_left (g.mp a)]
    subst z
    by_cases p : plainDeck q r=true
    · have e := (isRank q r x.2.2.2.1).mpr rfl
      rw [ite_eq_left p,ite_eq_left p]
      simp only [atSite,column,pull,id_eq,Contact.spectator,frontPart,shutter,eq,deckTape q r p,ite_eq_left e]
    · rw [ite_eq_right p,ite_eq_right p,Op.zero_apply]
  · rw [ite_eq_right (mt g.mpr a)]
    split
    · next p =>
      have e := mt (isRank q z x.2.2.2.1).mp a
      simp only [atSite,column,pull,id_eq,Contact.spectator,frontPart,shutter,deckTape q z p,ite_eq_right e]
    · rw [Op.zero_apply]

def throughFull (B : Op K (W)) : Op K (Z) where
  app f x := (B * v.plainColumns q).app (f ∘ v.sourceCell q x.1.2.2.2) (v.currentCell q x)
  linear f r x := (B * v.plainColumns q).linear (f ∘ v.sourceCell q x.1.2.2.2)
    (r ∘ v.sourceCell q x.1.2.2.2) (v.currentCell q x)

theorem outbound (B : Op K (W)) (f : W → K) (x : Z) :
    (atSite 0 (v.column q (nowTape q x.1.2.2.2)) * B * v.plainColumns q).app f
      (v.currentCell q x) = (B * v.plainColumns q).app f (v.currentCell q x) := by
  have eq : edit 0 x.1.1 (x.1.1 0)=x.1.1 := by funext j;unfold edit;split <;>simp_all
  simp only [Op.mul_apply,currentCell,atSite,column,pull,id_eq,Contact.spectator,
    frontPart,shutter,eq,implies_true,ite_true]

variable (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D)
    (once : hs.Nodup) (small : ∀ x ∈ hs, x<2^h)

include space size once small in
theorem jointGlobal :
    v.throughFull q (v.jointSweep q a fit cut cap hs j l) =
      v.throughSweep q (v.jointSweep q a fit cut cap hs j l) := by
  apply Op.point
  intro f x
  simp only [throughFull,throughSweep]
  rw [←v.outbound q]
  rw [plainColumns,←Threshold.left,sumApp,sumApp]
  apply Ghost.sameSum
  intro z _
  split
  · next p =>
    by_cases hpad : agreesPad q (digitTape q z) (nowTape q x.1.2.2.2)
    · rw [Op.mul_apply,v.replaceTail q _ z p hpad f,Op.mul_apply];rfl
    · have nil (y : W → K) := v.jointAction q a (nowTape q x.1.2.2.2) (digitTape q z)
        fit cut size space cap hs once small j l y (v.currentCell q x).1 (v.currentCell q x).2
      exact ((nil _).trans (ite_eq_right hpad)).trans ((nil _).trans (ite_eq_right hpad)).symm
  · rw [mul_zero,Op.zero_apply,Op.zero_apply]
#print axioms jointGlobal
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program Shared Private
open PaperCompact PaperSupport KeySpace.Contact AuxStage
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q) (cap : Capped q.D (4*q.b+1))
variable (b : CutAt) (low : Nat → Bool) (h n : Nat) (hs : List Nat) (j l : Nat)
local notation "Adr" => Fin (2^v.bits)
local notation "N" => 256*q.D
local notation "W" => (Nat → Adr) × Index (Bank q w)
local notation "D" => v.allGrade q (w:=w) low h n
local notation "Y" => Aux w (N) (delay q)
local notation "U" => (Nat → Adr) × Index (Y)
local notation "Z" => (U) × Nat
theorem occupiedClip :
    b.agrees (v.dataGrade q low h n)
      (v.throughFull q (v.jointSweep q a fit cut cap hs j l))
      (v.throughFull q (v.clippedSweep q a fit cut cap b low h n hs j l)) := by
  constructor
  all_goals
    apply Op.point
    intro f z
    have ht := v.clipJoint q a fit cut cap b low h n hs j l (nowTape q z.1.2.2.2)
    let rd := fun p : Op K (W) => p.app (f ∘ v.sourceCell q z.1.2.2.2) (v.currentCell q z)
    have lo := congrArg rd ht.low
    have hi := congrArg rd ht.high
    have dn := congrArg rd ht.down
    have up := congrArg rd ht.up
    simp only [rd,throughFull,CutAt.L,CutAt.A,Native.read,Op.mul_apply] at *
    have eq : edit 0 z.1.1 (z.1.1 0)=z.1.1 := by funext j;unfold edit;split <;>simp_all
    simp only [Function.comp_def,sourceCell,dataGrade,allGrade,currentCell,atSite,column,pull,id_eq,
      Contact.spectator,frontPart,shutter,eq,implies_true,ite_true] at *
    first | exact lo | exact hi | exact dn | exact up
#print axioms occupiedClip
theorem chartRead (B : Op K (W)) (f : Z → K) (x : Z) :
    (v.throughFull q B).app f x = B.app (fun y =>
      if plainDeck q (fromRank q y.2.2.2.1) then f (v.sourceCell q x.1.2.2.2 y) else 0)
      (v.currentCell q x) := by
  simp only [throughFull,Op.mul_apply]
  exact congrArg (fun u => B.app u (v.currentCell q x))
    (funext (v.readPlain q (f ∘ v.sourceCell q x.1.2.2.2)))

theorem sharedWindow {us : List (Op K (Z))} {goal : Op K (Z)} {ell : Nat}
    {s : Supplier (Native.action K (Z)) us goal ell} (win : Window s)
    (same : win.grade = v.dataGrade q low h n) (B t : Nat) :
    let cutAt : CutAt := ⟨win.low,win.high,ell-1,t,decide (t<2*B+(ell-1))⟩
    cutAt.T (K:=K) (v.dataGrade q low h n) = OneTail.tailBank win B t ∧
    OneTail.Rel (win.L t) (win.A t)
      (v.throughFull q (v.jointSweep q a fit cut cap hs j l))
      (v.throughFull q (v.clippedSweep q a fit cut cap cutAt low h n hs j l)) := by
  intro cutAt
  have u := win.down t
  have r := win.up t
  simp only [Native.action] at u r
  have e : cutAt.L (K:=K) (v.dataGrade q (w:=w) low h n) = win.L t := by
    rw [←same];apply Op.point;intros;simp only [CutAt.L,cutAt,Native.read,u];grind
  have p : cutAt.A (K:=K) (v.dataGrade q (w:=w) low h n) = win.A t := by
    rw [←same];apply Op.point;intros;simp only [CutAt.A,cutAt,Native.read,r];grind
  constructor
  · rw [←same];apply Op.point;intros
    simp only [CutAt.T,cutAt,Native.read,OneTail.tailBank,OneTail.keep,Bool.or_eq_true];grind
  · rw [←e,←p]
    exact v.occupiedClip q a fit cut cap cutAt low h n hs j l
#print axioms sharedWindow
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program Shared Private
open PaperCompact.Cross PaperCutoff PaperCompact PaperSupport KeySpace.Contact AuxStage Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] {v : Instance K} (f : Family v S) (q : PhaseClock.Plan)
    (low : Nat → Bool) (h n : Nat)
def Family.directSupply :
    Supplier (Native.action K (Space S)) (f.list q low h n) (pageSum (f.list q low h n)) 1 where
  label _ := 0
  count i := Family.occupancy (Stationary.leaves [] h) (index i.1)
  labels _ := Nat.lt_succ_self _
  counts _ := by rw [Family.list,List.length_map];exact List.length_filter_le ..
  diagonal := f.switches q low h n _ 0 (fun _ _ _ _ _ _ => Nat.le_refl _)
  strict := by
    rw [AddCommGroup.sub_self]
    exact fun _ _ _ _ _ => Op.zero_apply _ _
  page := f.countGap q low h n
  second := by simp only [delta,AddCommGroup.sub_self,mul_zero,zero_mul]

def homeList := (Stationary.leaves [] h).map Raw.number

theorem homeLimits : (homeList h).Nodup ∧ ∀ i ∈ homeList h, i<2^h := by
  have len (p : Path) (hp : p ∈ Stationary.leaves [] h) : p.length=h := by
    simpa only [List.length_nil,Nat.zero_add] using leaf_len hp
  constructor
  · unfold homeList List.Nodup
    rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (R:=fun p t => p ≠ t)
      (fun {p t} hp ht ne e => ne (by
        rw [← (Raw.named p).1,len _ hp,e,←len _ ht,(Raw.named t).1])) (noRepeat [] h)
  · intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    exact len p hp ▸ (Raw.named p).2
#print axioms Family.directSupply
#print axioms homeLimits
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program Shared Private
open PaperCompact.Cross PaperCutoff PaperCompact PaperSupport KeySpace.Contact AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (low : Nat → Bool) (h n : Nat)
local notation "Adr" => Fin (2^v.bits)
local notation "Z" => ((Nat → Adr) × Index S) × Nat
def worldRead (x : Space S) : Z :=
  ((fun i => Packet.low v.bits (x.1.2.2.1 i),x.1.1,x.1.2.1,x.2),x.1.2.2.2)
def worldWrite (r : Reg) (z : Z) : Space S :=
  ((z.1.2.1,z.1.2.2.1,(fun j => r j/2^v.bits*2^v.bits+(z.1.1 j).val),z.2),z.1.2.2.2)
theorem worldReadBack (x : Space S) : v.worldWrite x.1.2.2.1 (v.worldRead x)=x := by
  have eq : (fun j => x.1.2.2.1 j/2^v.bits*2^v.bits+(Packet.low v.bits (x.1.2.2.1 j)).val)=x.1.2.2.1 :=
    funext fun _ => Nat.div_add_mod' ..
  simp only [worldWrite,worldRead,eq]
def worldOp (B : Op K (Z)) : Op K (Space S) where
  app f x := B.app (f ∘ v.worldWrite x.1.2.2.1) (v.worldRead x)
  linear f g x := B.linear (f ∘ v.worldWrite x.1.2.2.1) (g ∘ v.worldWrite x.1.2.2.1) _
def worldGrade (x : Space S) := v.offset low h n (index x.1)
def wordGrade (z : Z) := v.offset low h n (fun _ _ => false,z.1.2.2.1,fun i => (z.1.1 i).val)

theorem gradeWrite (r : Reg) (z : Z) :
    v.worldGrade low h n (v.worldWrite r z) = v.wordGrade low h n z := by
  have eq (i : Nat) : v.massAt (r i/2^v.bits*2^v.bits+(z.1.1 i).val)=v.massAt (z.1.1 i).val := by
    unfold massAt
    exact congrArg _ (Fin.ext ((Port.mod_at _ (z.1.1 i).isLt).trans (Nat.mod_eq_of_lt (z.1.1 i).isLt).symm))
  unfold worldGrade wordGrade offset measure
  congr 3
  apply List.map_congr_left
  intro p _
  cases n <;>simp only [scale,worldWrite,Graph.Signed.index,Home.grade,eq] <;>rfl

theorem gradeRead (x : Space S) :
    v.worldGrade low h n x = v.wordGrade low h n (v.worldRead x) :=
  (congrArg (v.worldGrade low h n) (v.worldReadBack x)).symm.trans (v.gradeWrite low h n _ _)
theorem worldClip (b : CutAt) (A B : Op K (Z)) (r : b.agrees (v.wordGrade low h n) A B) :
    b.agrees (v.worldGrade low h n) (v.worldOp A) (v.worldOp B) := by
  constructor
  all_goals
    apply Op.point
    intro f z
    let rd := fun p : Op K (Z) => p.app (f ∘ v.worldWrite z.1.2.2.1) (v.worldRead z)
    have lo := congrArg rd r.low
    have hi := congrArg rd r.high
    have dn := congrArg rd r.down
    have up := congrArg rd r.up
    simp only [rd,Op.mul_apply,CutAt.L,CutAt.A,Native.read,worldOp,v.gradeRead low h n z,
      Function.comp_def,v.gradeWrite] at *
    first | exact lo | exact hi | exact dn | exact up
#print axioms worldClip
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program Shared Private
open PaperCompact.Cross PaperCutoff PaperCompact PaperSupport KeySpace.Contact AuxStage
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan)
    (low : Nat → Bool) (h n : Nat) {w g : Nat} (fit : w≤g)
local notation "Adr" => Fin (2^v.bits)
local notation "N" => 256*q.D
local notation "Y" => Aux w (N) (delay q)
local notation "Z" => Space (Y)
local notation "Net" => v.network g w (N) (delay q) fit
local notation "A" => v.barrier low n
local notation "F" => v.worldWrite (S:=(Y))
variable (p : Path) (f : Space (Aux w (256*q.D) (delay q)) → K) (x : Space (Aux w (256*q.D) (delay q)))

theorem privateWrite (u : Adr) (s : Y) (d : Nat)
    (active : x.1.2.1 (Raw.number p)=true) :
    (F) x.1.2.2.1 ((edit (Raw.number p) (v.worldRead x).1.1 u,x.1.1,
      Bits.flip x.1.2.1 (Raw.number p),s),d) =
      (bundle (v.replaceAt p (Graph.Signed.index x.1) u) d,s) := by
  have flip : Bits.flip x.1.2.1 (Raw.number p) =
      (fun j => if j=Raw.number p then false else x.1.2.1 j) := by
    funext j;unfold Bits.flip;split
    · next e => rw [e,active];rfl
    · rfl
  simp only [worldWrite,worldRead,bundle,replaceAt,Graph.Signed.index,flip]
  congr 4
  funext j;unfold edit Graph.Signed.put
  split
  · next e => rw [e]
  · exact Nat.div_add_mod' ..

theorem asPage :
    ((Net).unit q low n p).app f x =
    if x.1.2.1 (Raw.number p) then
      v.chosenAction q (A) fit (Raw.number p)
        (v.incoming q (fun y d => f ((F) x.1.2.2.1 (y,d))) (v.worldRead x).1.1 x.1.1 x.1.2.1 (Raw.number p))
        ((v.worldRead x).1.1 (Raw.number p),x.2) x.1.2.2.2 else 0 := by
  simp only [Family.unit,directed,Graph.Signed.index]
  split
  · next active =>
    have eq : v.incoming q (fun y d => f ((F) x.1.2.2.1 (y,d))) (v.worldRead x).1.1 x.1.1 x.1.2.1
        (Raw.number p) = v.inlet p f (Graph.Signed.index x.1) := by
      funext z d; exact congrArg f (v.privateWrite q p x z.1 z.2 d active)
    rw [eq]
    refine Eq.trans (ite_eq_left active) ?_
    rfl
  · next inactive => exact ite_eq_right inactive
#print axioms asPage

variable (cut : v.markers q (v.barrier low n) ≤ C q) (cap : Capped q.D (4*q.b+1))
    (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D) (j l : Nat)

include space size in
theorem directPage :
    v.worldOp (v.throughFull q (v.jointSweep q (A) fit cut cap (homeList h) j l)) =
      pageSum ((Net).list q low h n) := by
  obtain ⟨once,small⟩ := homeLimits h
  rw [v.jointGlobal q (A) fit cut cap h (homeList h) j l space size once small]
  apply Op.point
  intro y z
  change (v.throughSweep q _).app (y ∘ (F) z.1.2.2.1) (v.worldRead z) = _
  rw [v.fullAction q (A) fit cut cap h (homeList h) j l space size once small,
      Family.list,homeList,Threshold.mapped]
  clear once small
  induction Stationary.leaves [] h with
  | nil => simp only [List.map_nil,pageSum,Threshold.sum,Op.zero_apply]
  | cons t ts ih =>
    rw [List.map_cons,pageSum,Op.add_apply,Threshold.sum,ih,v.asPage]
    rfl
#print axioms directPage
end EntryClock.Instance

namespace EntryClock.Instance.Concurrent
open Graph Graph.Paths Lean.Grind Lean.Grind.Semiring Threshold
variable {B : Type} [Ring B] (hs : List Nat) (d : Nat)
structure Arm (B : Type) where
  first : B
  edge : Nat → B
  last : B
def combined (x : Nat → Arm B) : Arm B :=
  ⟨sum hs (fun i => (x i).first), fun k => sum hs (fun i => (x i).edge k),
    sum hs (fun i => (x i).last)⟩
def Arm.out (r : Arm B) (j t : Nat) :=
  Slices.bracket r.first r.edge d r.last (Slices.pulse j 1) (d+t)
def Arm.live (r : Arm B) (a : B) (j : Nat) := normalize a (d+1) (r.out d j j)
structure Apart (x : Nat → Arm B) : Prop where
  start : ∀ i ∈ hs, ∀ j ∈ hs, ∀ k, k<d → i≠j ∨ 0<k →
    (x i).edge k * (x j).first = (x j).first * (x i).edge k
  far : ∀ i ∈ hs, ∀ j ∈ hs, ∀ k, k<d → ∀ t, t<k → i≠j ∨ t+1<k →
    (x i).edge k * (x j).edge t = (x j).edge t * (x i).edge k
  final : ∀ i ∈ hs, ∀ j ∈ hs, i≠j ∨ 0<d →
    (x i).last * (x j).first = (x j).first * (x i).last
  late : ∀ i ∈ hs, ∀ j ∈ hs, ∀ t, t<d → i≠j ∨ t+1<d →
    (x i).last * (x j).edge t = (x j).edge t * (x i).last

theorem headTerm (x : Arm B)
    (s : ∀ k, k<d → 0<k → x.edge k*x.first=x.first*x.edge k)
    (f : ∀ k, k<d → ∀ t, t+1<k → x.edge k*x.edge t=x.edge t*x.edge k)
    (r : 0<d → x.last*x.first=x.first*x.last)
    (l : ∀ t, t+1<d → x.last*x.edge t=x.edge t*x.last) (j : Nat) :
    (∀ t, t<j → x.out d j t=0) ∧ x.out d j j=ad x.last (nest x.first x.edge d) := by
  have h := leading x.first x.edge d s (fun i k e => f k e i) x.last r l
  constructor
  · intro t ht
    rw [Arm.out,Slices.entry];split
    · rfl
    · rw [mul_one,h.1 _ (by omega)]
  · rw [Arm.out,Slices.entry,ite_eq_right (by omega),mul_one,Nat.add_sub_cancel,h.2]

variable {hs d} {x : Nat → Arm B}
theorem Apart.top (p : Apart hs d x) (j : Nat) :
    let r := combined hs x
    (∀ t, t<j → r.out d j t=0) ∧ r.out d j j=ad r.last (nest r.first r.edge d) := by
  have pair (f g : Nat → B) (h : ∀ i ∈ hs, ∀ j ∈ hs, f i*g j=g j*f i) :
      sum hs f * sum hs g = sum hs g * sum hs f := by
    rw [←Threshold.right,←Threshold.left]
    apply Ghost.sameSum;intro i hi
    rw [←Threshold.left,←Threshold.right]
    exact Ghost.sameSum _ _ _ (h _ hi)
  exact headTerm _ _ (fun k hk a => pair _ _ (fun i hi z hz => p.start i hi z hz k hk (.inr a)))
    (fun k hk t a => pair _ _ (fun i hi z hz => p.far i hi z hz k hk t (by omega) (.inr a)))
    (fun a => pair _ _ (fun i hi z hz => p.final i hi z hz (.inr a)))
    (fun t a => pair _ _ (fun i hi z hz => p.late i hi z hz t (by omega) (.inr a))) j
#print axioms Apart.top
end EntryClock.Instance.Concurrent

namespace EntryClock.Instance.Concurrent
open Graph Graph.Paths Lean.Grind Lean.Grind.Semiring Threshold
variable {B : Type} [Ring B] {hs : List Nat} {d : Nat} {x : Nat → Arm B}
theorem pastNest (r : Arm B) (k : Nat) (z : B) (s : z*r.first=r.first*z)
    (f : ∀ t, t<k → z*r.edge t=r.edge t*z) :
    z * nest r.first r.edge k = nest r.first r.edge k * z := by
  induction k with
  | zero => exact s
  | succ k ih =>
    have u := ih (fun t h => f t (by omega))
    have v := f k (by omega)
    rw [nest,ad,Ring.sub_eq_add_neg,left_distrib,right_distrib,Ring.mul_neg,Ring.neg_mul,
      Signed.prod u v,Signed.prod v u]

theorem oneStep (l : hs.Nodup) (u v : Nat → B)
    (c : ∀ i ∈ hs, ∀ j ∈ hs, i≠j → u i*v j=v j*u i) :
    ad (sum hs u) (sum hs v) = sum hs (fun i => ad (u i) (v i)) := by
  have dist (z : B) (f : Nat → B) :
      ad z (sum hs f) = sum hs (fun i => ad z (f i)) ∧
      ad (sum hs f) z = sum hs (fun i => ad (f i) z) := by
    clear c l
    induction hs with
    | nil => simp only [sum,ad,mul_zero,zero_mul,AddCommGroup.sub_self];trivial
    | cons a hs ih =>
      simp only [sum,←ih.1,←ih.2]
      unfold ad;constructor <;>grind
  rw [(dist _ _).2]
  apply Ghost.sameSum
  intro i hi
  rw [(dist _ _).1]
  exact onlyHere hs _ l hi (fun j hj ne => by rw [ad,c i hi j hj (Ne.symm ne),AddCommGroup.sub_self])

theorem Apart.expanded (p : Apart hs d x) (l : hs.Nodup) (k : Nat) (hk : k≤d) :
    nest (combined hs x).first (combined hs x).edge k =
      sum hs (fun i => nest (x i).first (x i).edge k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [nest,ih (by omega)]
    apply oneStep l
    exact fun i hi j hj ne => pastNest (x j) k _ (p.start i hi j hj k hk (.inl ne))
      (fun t e => p.far i hi j hj k hk t e (.inl ne))

theorem Apart.exact (p : Apart hs d x) (l : hs.Nodup) (a : B) (j : Nat) :
    (combined hs x).live d a j = sum hs (fun i => (x i).live d a j) := by
  rw [Arm.live,(p.top j).2,p.expanded l _ (Nat.le_refl _)]
  have u := oneStep l (fun i => (x i).last) (fun i => nest (x i).first (x i).edge d)
    (fun i hi z hz ne => pastNest (x z) d _ (p.final i hi z hz (.inl ne))
      (fun t e => p.late i hi z hz t e (.inl ne)))
  rw [show (combined hs x).last=sum hs (fun i => (x i).last) from rfl,u]
  have n (k : Nat) (f : Nat → B) :
      normalize a k (sum hs f) = sum hs (fun i => normalize a k (f i)) := by
    induction k generalizing f with
    | zero => rfl
    | succ k ih => simp only [normalize,←Threshold.left,ih]
  rw [n]
  apply Ghost.sameSum
  intro i hi
  rw [Arm.live,(headTerm d (x i)
    (fun k e h => p.start i hi i hi k e (.inr h))
    (fun k e t h => p.far i hi i hi k e t (by omega) (.inr h))
    (fun h => p.final i hi i hi (.inr h))
    (fun t h => p.late i hi i hi t (by omega) (.inr h)) j).2]
#print axioms Apart.exact
end EntryClock.Instance.Concurrent

namespace EntryClock.Instance.Concurrent
open Graph Graph.Signed Graph.Paths Lean.Grind Lean.Grind.Semiring
variable {K X : Type} [CommRing K] {m : Nat} {d : Nat}
structure Track (K X : Type) [CommRing K] (m : Nat) where
  first : List (V m)
  links : Nat → List (E K X m)
  last : List (V m)
def Track.arm (s : Mode) (r : Track K X m) : Arm (A K X) :=
  ⟨total (carrier g (a s)) r.first,Xk g r.links,total (fun v => Graph.Signed.b s v*g v) r.last⟩
structure Good (s : Mode) (depth : V m → Nat) (d : Nat) (r : Nat → Track K X m) : Prop where
  start : ∀ i, ∀ u ∈ (r i).first, u.1=i ∧ depth u=0
  stop : ∀ i, ∀ u ∈ (r i).last, u.1=i ∧ depth u=d
  edge : ∀ i k, k<d → ∀ e ∈ (r i).links k,
    e.src.1=i ∧ e.dst.1=i ∧ depth e.src=k ∧ depth e.dst=k+1 ∧ Bare m s e.weight
  swap : ∀ i j k, k<d → ∀ t, t<k → ∀ e ∈ (r i).links k, ∀ f ∈ (r j).links t,
    f.weight*e.weight=e.weight*f.weight

variable {r : Nat → Track K X m} {depth : V m → Nat} {s : Mode}
theorem Good.disjoint (p : Good s depth d r) (hs : List Nat) :
    Apart hs d (fun i => (r i).arm s) := by
  constructor
  · intro i _ j _ k hk h
    apply commuteLists
    intro e he u hu
    obtain ⟨x,y,z,t,w⟩ := p.edge i k hk e he
    obtain ⟨_,_⟩ := p.start j u hu
    exact (prod (prod (g_pair e (x.trans y.symm) u (by grind) (by grind)).symm
      (a_pair s e u).symm |>.symm) (w.beginning _).symm).symm
  · intro i _ j _ k hk t ht h
    apply commuteLists
    intro e he f hf
    obtain ⟨x,y,z,t',w⟩ := p.edge i k hk e he
    obtain ⟨_,_,_,_,l⟩ := p.edge j t (Nat.lt_trans ht hk) f hf
    exact Paths.swap _ _ _ _ ⟨prod (g_pair e (x.trans y.symm) f.dst (by grind) (by grind)).symm
      (g_pair e (x.trans y.symm) f.src (by grind) (by grind)).symm,w.middle f⟩
      ⟨l.middle e,p.swap i j k hk t ht e he f hf⟩
  · intro i _ j _ h
    apply commuteLists
    intro u hu v hv
    obtain ⟨_,_⟩ := p.start j v hv
    obtain ⟨_,_⟩ := p.stop i u hu
    have e := endAd _ _ _ _ _ (endRule (K:=K) (X:=X) s u v)
    rw [ite_eq_right (show u ≠ v by grind)] at e
    exact (ofZero e).symm
  · intro i _ j _ k hk h
    apply commuteLists
    intro u hu f hf
    obtain ⟨_,_⟩ := p.stop i u hu
    obtain ⟨x,y,z,t,w⟩ := p.edge j k hk f hf
    exact prod (prod (b_pair s f (x.trans y.symm) u).symm
      (g_pair f (x.trans y.symm) u (by grind) (by grind)).symm).symm (w.ending _).symm
#print axioms Good.disjoint
end EntryClock.Instance.Concurrent

namespace EntryClock.Instance.Concurrent
open Graph Graph.Signed Graph.Paths Lean.Grind Lean.Grind.Semiring Private
variable {K X Y U0 : Type} [CommRing K] {m : Nat}
def Arm.map {B C : Type} (f : B → C) (x : Arm B) : Arm C := ⟨f x.first,fun k => f (x.edge k),f x.last⟩

theorem Apart.map {B C : Type} [Ring B] [Ring C] {hs : List Nat} {d : Nat} {x : Nat → Arm B}
    (p : Apart hs d x) (f : B → C) (mul : ∀ a b, f (a*b)=f a*f b) :
    Apart hs d (fun i => (x i).map f) := by
  constructor
  · intro i hi j hj k h t;simpa only [mul,Arm.map] using congrArg f (p.start i hi j hj k h t)
  · intro i hi j hj k h l hl t;simpa only [mul,Arm.map] using congrArg f (p.far i hi j hj k h l hl t)
  · intro i hi j hj t;simpa only [mul,Arm.map] using congrArg f (p.final i hi j hj t)
  · intro i hi j hj l hl t;simpa only [mul,Arm.map] using congrArg f (p.late i hi j hj l hl t)

def reorder (p : A K (U0 × X)) : Op K (U0 × Index X) where
  app f z := p.app (fun x => f (x.2.2.1,x.1,x.2.1,x.2.2.2)) (z.2.1,z.2.2.1,z.1,z.2.2.2)
  linear f g _ := p.linear (fun x => f (x.2.2.1,x.1,x.2.1,x.2.2.2))
    (fun x => g (x.2.2.1,x.1,x.2.1,x.2.2.2)) _
def register (i : Nat) (p : A K (U0 × X)) : A K ((Nat → U0) × X) where
  app f z := p.app (fun x => f (x.1,x.2.1,edit i z.2.2.1 x.2.2.1,x.2.2.2))
    (z.1,z.2.1,z.2.2.1 i,z.2.2.2)
  linear f g z := p.linear (fun x => f (x.1,x.2.1,edit i z.2.2.1 x.2.2.1,x.2.2.2))
    (fun x => g (x.1,x.2.1,edit i z.2.2.1 x.2.2.1,x.2.2.2)) _
theorem current (i : Nat) (u : Nat → U0) : edit i u (u i)=u := by
  funext j;unfold edit;split <;>simp_all
variable (i : Nat)
theorem regMul (x y : A K (U0 × X)) :
    register i (x*y) = register i x * register i y := by
  apply Op.point
  intro f z
  have e (u : Nat → U0) (x y : U0) : edit i (edit i u x) y = edit i u y := by
    funext j; simp only [edit];split <;> rfl
  have r (u : Nat → U0) (x : U0) : edit i u x i=x := ite_eq_left rfl
  simp only [register,Op.mul_apply,e,r]
theorem regG (u : V m) : register i (g u : A K (U0 × X))=g u := by
  apply Op.point;intros;simp only [register,g,current]
theorem regA (s : Mode) (u : V m) : register i (a s u : A K (U0 × X))=a s u := by
  apply Op.point;intros;simp only [register,a,current]
theorem regB (s : Mode) (u : V m) :
    register i (Graph.Signed.b s u : A K (U0 × X))=Graph.Signed.b s u := by
  apply Op.point;intros;simp only [register,Graph.Signed.b,current]
#print axioms regB
end EntryClock.Instance.Concurrent

namespace EntryClock.Instance.Concurrent
open Graph Graph.Signed Graph.Paths Lean.Grind Lean.Grind.Semiring Private
variable {K X U0 : Type} [CommRing K] {m : Nat} (i : Nat)
def raw (us : List (Graph.Signed.U K X m)) (es : Nat → List (E K X m)) (vs : List (Graph.Signed.U K X m)) :
    Track K X m := ⟨us.map Prod.fst,es,vs.map Prod.fst⟩
theorem plain (us : List (Graph.Signed.U K X m)) (es : Nat → List (E K X m)) (vs : List (Graph.Signed.U K X m))
    (z : ∀ u ∈ us, u.2=1) (r : ∀ u ∈ vs, u.2=1) (s : Mode) :
    (raw us es vs).arm s = ⟨M g (a s) us,Xk g es,J g (Graph.Signed.b s) vs⟩ := by
  unfold raw Track.arm M J
  congr 1
  · clear r;induction us with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,total,total,startOp,z x (by simp),mul_one,ih (fun u h => z u (by simp [h]))]
  · clear z;induction vs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons,total,total,endOp,r x (by simp),mul_one,ih (fun u h => r u (by simp [h]))]

def regEdge (e : E K (U0 × X) m) : E K ((Nat → U0) × X) m :=
  ⟨e.src,e.dst,register i e.weight⟩
def regTrack (r : Track K (U0 × X) m) : Track K ((Nat → U0) × X) m :=
  ⟨r.first,fun k => (r.links k).map (regEdge i),r.last⟩
theorem regArm (r : Track K (U0 × X) m) (s : Mode) :
    (regTrack i r).arm s = (r.arm s).map (register i) := by
  have each {α β : Type} (l : List α) (h : α → β) (x : β → A K ((Nat → U0) × X))
      (y : α → A K (U0 × X)) (ok : ∀ t, x (h t) = register i (y t)) :
      total x (l.map h) = register i (total y l) := by
    induction l with
    | nil => apply Op.point;intros;simp only [List.map_nil,total,register,Op.zero_apply]
    | cons z zs ih => rw [List.map_cons,total,total,ok,ih];rfl
  unfold regTrack Track.arm Arm.map
  congr 1
  · have a := each r.first id (carrier g (a s)) (carrier g (a s)) (by
      intro u;rw [carrier,carrier,regMul,regG,regA];rfl)
    rw [List.map_id] at a;exact a
  · funext k
    exact each _ (regEdge i) (linkOp g) (linkOp g)
      (by intro u;simp only [linkOp,pair,regEdge,regMul,regG])
  · have a := each r.last id (fun u => Graph.Signed.b s u*g u) (fun u => Graph.Signed.b s u*g u)
      (by intro u;rw [regMul,regG,regB];rfl)
    rw [List.map_id] at a;exact a
#print axioms regArm
end EntryClock.Instance.Concurrent

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private Concurrent
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable {i j : Nat}
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "G" => v.paddedGate q fit
theorem crossKeys (ne : i≠j) (t u : Fin (Shared.ticks q)) (diff : t≠u)
    (r s : Trailer q) (e f : v.Incidence) :
    let x := atSite i (v.moveKeys q (v.realTick q ((G) i) t r e))
    let y := atSite j (v.moveKeys q (v.realTick q ((G) j) u s f))
    x*y = y*x := by
  apply Op.point
  intro h z
  have l (x : Addr) : edit i z.1 x j=z.1 j := ite_eq_right (Ne.symm ne)
  have m (x : Addr) : edit j z.1 x i=z.1 i := ite_eq_right ne
  have sx (x y : Addr) : edit j (edit i z.1 x) y=edit i (edit j z.1 y) x := by
    funext k;unfold edit;split <;>split <;>grind
  have p := bankSwap (fun h => diff (Fin.ext h)) ((G) i t r e (z.1 i)).lf ((G) j u s f (z.1 j)).lf
  simp only [Op.mul_apply,atSite,moveKeys,realTick,pull,l,m,sx]
  exact congrArg (fun a0 => Op.app a0 (fun k => h
    (edit i (edit j z.1 (v.backOne f.weight (z.1 j))) (v.backOne e.weight (z.1 i)),z.2.1,k))
    z.2.2) p

theorem crossPair {k l : Nat} {x y : Op K (X)}
    (p : v.Payload q a ((G) i) k x) (r : v.Payload q a ((G) j) l y) (ne : k ≠ l) :
    atSite i x * atSite j y = atSite j y * atSite i x := by
  by_cases eq : i=j
  · subst j;rw [←siteMul,←siteMul,v.realPair q a _ (v.padSwap q fit a i) p r ne]
  cases p <;>cases r
  · rename_i a0 b0 c0 d0 e0 f0
    have h : a0≠d0 := by intro h;subst d0;contradiction
    simp only [moveRank,sitePull]
    exact congrArg (fun z => pull (id : (Nat → Addr) → _) (fun _ => z))
      (units (K:=K) (w:=w) h b0 c0 e0 f0)
  · have e (z : Endo K q w) : atSite i (v.moveRank q z)=atSite j (v.moveRank q z) := by
      rw [moveRank,sitePull,sitePull]
    rw [e,←siteMul,←siteMul,v.realUnit]
  · have e (z : Endo K q w) : atSite j (v.moveRank q z)=atSite i (v.moveRank q z) := by
      rw [moveRank,sitePull,sitePull]
    rw [e,←siteMul,←siteMul,v.realUnit]
  · apply v.crossKeys q fit eq;intro h;subst h;contradiction
#print axioms crossPair
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private Concurrent
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Ib" => [(i,Deck.init q (nul q))]
theorem ownsOut (k : Nat) (h : k<count q) (e : Edge (N) (A)) (he : e ∈ (G) k) :
    e.src.1=i := by
  rcases totalOrder q ⟨k,h⟩ with ⟨j,b⟩|⟨t,b⟩
  · have x : (patch q j).val=k := congrArg Fin.val b
    subst k
    rw [privateLinks,onPatch] at he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    rfl
  · have x : (Shared.tick q t).val=k := congrArg Fin.val b
    subst k
    rw [privateLinks,onTick] at he
    obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp he
    obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu
    rfl

def outgoingTrack := regTrack i (raw (I) (G) (O))
theorem outgoingGood :
    Good .forward (depth q) (count q) (v.outgoingTrack q a fit cut d) := by
  constructor
  · intro i u hu
    obtain rfl := List.mem_singleton.mp hu
    exact ⟨rfl,depth_eq d _ (Nat.zero_le _) _ _⟩
  · intro i u hu
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    obtain ⟨_,_,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨_,_,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨_,_,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨rfl,depth_eq d _ (Nat.le_refl _) _ _⟩
  · intro i k h e he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    have o := v.ownsOut q a fit cut d i k h u hu
    obtain ⟨l,r,s,x,_,hx⟩ := v.realShape q a cut d i (v.paddedGate q fit i) k h u hu
    refine ⟨o,s.symm.trans o,l,r,?_⟩
    rw [regEdge];dsimp only;rw [hx]
    exact ⟨Contact.commutes (atSite i x),Contact.front (atSite i x) _,Contact.rear (atSite i x) _⟩
  · intro i j k h t ht e he f hf
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hf
    obtain ⟨_,_,_,x,px,hx⟩ := v.realShape q a cut d i (v.paddedGate q fit i) k h u hu
    obtain ⟨_,_,_,y,py,hy⟩ := v.realShape q a cut d j (v.paddedGate q fit j) t (Nat.lt_trans ht h) z hz
    simp only [regEdge,hx,hy]
    exact congrArg Contact.spectator (v.crossPair q a fit py px (Nat.ne_of_lt ht))
#print axioms outgoingGood
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private Concurrent
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Ib" => [(i,Deck.init q (nul q))]
theorem ownsBack (k : Nat) (h : k<count q) (e : Arc K q w k) (he : e ∈ (BG) k) :
    e.home=i := by
  obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp he
  obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
  obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
  rcases totalOrder q ⟨k,h⟩ with ⟨j,b⟩|⟨t,b⟩
  · have x : (patch q j).val=k := congrArg Fin.val b
    subst k
    simp only [onPatch,Function.comp_apply,retAt,dite_true] at hu
    obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
    obtain rfl := List.mem_singleton.mp hu
    rfl
  · have x : (Shared.tick q t).val=k := congrArg Fin.val b
    subst k
    simp only [onTick,Function.comp_apply,retAt,dite_true] at hu
    obtain rfl := List.mem_singleton.mp hu
    rfl
def returningTrack := raw (List.map (pin d 0) (Ib)) (RG) (List.map (pin d (count q)) (rearOut q i))
theorem returningGood :
    Good .decoder (depth q) (count q) (v.returningTrack q fit d) := by
  constructor
  · intro i u hu
    obtain rfl := List.mem_singleton.mp hu
    exact ⟨rfl,depth_eq d _ (Nat.zero_le _) _ _⟩
  · intro i u hu
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    obtain ⟨_,_,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨_,_,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨_,_,hz⟩ := List.mem_flatMap.mp hz
    obtain rfl := List.mem_singleton.mp hz
    exact ⟨rfl,depth_eq d _ (Nat.le_refl _) _ _⟩
  · intro i k h e he
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp he
    have o := v.ownsBack q fit i k h u hu
    exact ⟨o,o,depth_eq d _ (Nat.le_of_lt h) _ _,depth_eq d _ h _ _,lawful _ _⟩
  · intro i j k h t ht e he f hf
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp he
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hf
    exact congrArg Contact.spectator (compatible z.ok u.ok (Nat.ne_of_lt ht))
#print axioms returningGood
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private Concurrent
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Ib" => [(i,Deck.init q (nul q))]
local notation "Mout" => M g (Graph.Signed.a Mode.forward) (I)
local notation "Jout" => J g (Graph.Signed.b Mode.forward) (O)
local notation "Min" => M g (Graph.Signed.a Mode.decoder) (List.map (pin d 0) (Ib))
local notation "Jin" => J g (Graph.Signed.b Mode.decoder) (List.map (pin d (count q)) (rearOut q i))

def frontArm := Arm.map reorder ((v.outgoingTrack q a fit cut d i).arm .forward)
def rearArm := Arm.map (v.fixedBank q) ((v.returningTrack q fit d i).arm .decoder)
variable (hs : List Nat)

theorem frontApart : Apart hs (count q) (v.frontArm q a fit cut d) :=
  ((v.outgoingGood q a fit cut d).disjoint hs).map reorder (fun _ _ => rfl)
theorem rearApart : Apart hs (count q) (v.rearArm q fit d) :=
  ((v.returningGood q fit d).disjoint hs).map (v.fixedBank q) (fun _ _ => rfl)

theorem frontShape :
    v.frontArm q a fit cut d i =
      ⟨atSite i (v.shuffle q (Mout)),fun k => atSite i (v.shuffle q (Xk g (G) k)),
       atSite i (v.shuffle q (Jout))⟩ := by
  unfold frontArm outgoingTrack
  rw [regArm,plain _ _ _ (fun u hu => by obtain rfl := List.mem_singleton.mp hu;rfl)
    (fun u hu => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu;rfl)]
  rfl

theorem rearShape :
    v.rearArm q fit d i = ⟨v.fixedBank q (Min),fun k => v.fixedBank q (Xk g (RG) k),
      v.fixedBank q (Jin)⟩ := by
  unfold rearArm returningTrack
  rw [plain _ _ _ (fun u hu => by obtain rfl := List.mem_singleton.mp hu;rfl)
    (fun u hu => by obtain ⟨_,_,rfl⟩ := List.mem_map.mp hu;rfl)]
  rfl

theorem frontArc (k : Nat) (h : k<count q) :
    (v.frontArm q a fit cut d i).edge k=atSite i (v.forwardArcs q a fit cut d i k) := by
  rw [v.frontShape];dsimp only;rw [v.frontArcEq q a fit cut d i k h]

theorem rearArc (k : Nat) (h : k<count q) :
    (v.rearArm q fit d i).edge k=v.returnArcs q fit d i k := v.rearArcEq q fit d i k h
#print axioms frontArc
#print axioms rearArc
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private Concurrent
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Ib" => [(i,Deck.init q (nul q))]
local notation "Mout" => M g (Graph.Signed.a Mode.forward) (I)
local notation "Jout" => J g (Graph.Signed.b Mode.forward) (O)
local notation "Min" => M g (Graph.Signed.a Mode.decoder) (List.map (pin d 0) (Ib))
local notation "Jin" => J g (Graph.Signed.b Mode.decoder) (List.map (pin d (count q)) (rearOut q i))
local notation "B" => Bank q w
local notation "X0" => Op K (Addr × Index (B))
theorem frontLive (j : Nat) :
    (v.frontArm q a fit cut d i).live (count q) (Op.scalar v.half) j =
      atSite i (v.forwardListRun q a fit cut d i j) := by
  have eq : atSite i (Op.scalar v.half : X0) = Op.scalar v.half := by
    apply Op.point;intros;simp only [atSite,Op.scalar_apply,Concurrent.current]
  have h := carryLevel (atSite (U:=Addr) (X:=Index (B)) i) (siteNull i) (siteMul i)
    (siteAdd i) (fun _ _ => rfl) (v.shuffle q (Mout)) (v.shuffle q (Jout)) (Op.scalar v.half)
    (v.forwardArcs q a fit cut d i) ((v.frontArm q a fit cut d i).edge) (count q) j
    (fun k hk => (v.frontArc q a fit cut d i k hk).symm)
  rw [eq,v.frontShape] at h
  rw [v.frontShape]
  exact h.symm

theorem rearLive (j : Nat) :
    (v.rearArm q fit d i).live (count q) (Op.scalar v.half) j =
      v.backListRun q fit d i j := by
  have h := carryLevel (id : X0 → X0) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (v.fixedBank q (Min)) (v.fixedBank q (Jin)) (Op.scalar v.half)
    (v.returnArcs q fit d i) ((v.rearArm q fit d i).edge) (count q) j
    (fun k hk => (v.rearArc q fit d i k hk).symm)
  rw [v.rearShape] at h
  rw [v.rearShape]
  exact h.symm
#print axioms frontLive
#print axioms rearLive
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private Concurrent
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (hs : List Nat)
def frontAll := Concurrent.combined hs (v.frontArm q a fit cut d)
def rearAll := Concurrent.combined hs (v.rearArm q fit d)
theorem frontAllEdge (k : Nat) (h : k<count q) :
    (v.frontAll q a fit cut d hs).edge k =
    Threshold.sum hs (fun i => atSite i (v.forwardArcs q a fit cut d i k)) :=
  Ghost.sameSum _ _ _ (fun i _ => v.frontArc q a fit cut d i k h)
theorem rearAllEdge (k : Nat) (h : k<count q) :
    (v.rearAll q fit d hs).edge k = Threshold.sum hs (fun i => v.returnArcs q fit d i k) :=
  Ghost.sameSum _ _ _ (fun i _ => v.rearArc q fit d i k h)

variable (j l : Nat)
def aggregateSweep :=
  atSite 0 (Threshold.sum (candidates q) (v.bypassFor (w:=w) q) +
    (v.rearAll q fit d hs).live (count q) (Op.scalar v.half) l *
      Threshold.sum (candidates q) (v.middleFor q fit d hs)) *
  (v.frontAll q a fit cut d hs).live (count q) (Op.scalar v.half) j

theorem globalLead (once : hs.Nodup) :
    v.aggregateSweep q a fit cut d hs j l = v.jointSweep q a fit cut d hs j l := by
  unfold aggregateSweep jointSweep rearAll frontAll
  rw [(v.frontApart q a fit cut d hs).exact once,(v.rearApart q fit d hs).exact once]
  simp only [v.frontLive,v.rearLive]
#print axioms globalLead
end EntryClock.Instance

namespace EntryClock.Instance.Concurrent
open Graph Graph.Signed Lean.Grind Lean.Grind.Semiring PaperCompact PaperSupport
variable {K X : Type} [CommRing K] (d : Nat) (f : X → Nat)
structure Safe (r : Arm (Op K X)) : Prop where
  first : Gap f Op.app 0 r.first
  last : Gap f Op.app 0 r.last
  edge : ∀ k, k<d → Gap f Op.app 0 (r.edge k)
theorem Safe.combined {x : Nat → Arm (Op K X)} (h : ∀ i, Safe d f (x i)) (hs : List Nat) :
    Safe d f (Concurrent.combined hs x) := by
  have collect (u : Nat → Op K X) (p : ∀ i, Gap f Op.app 0 (u i)) :
      Gap f Op.app 0 (Threshold.sum hs u) := by
    induction hs with
    | nil => exact fun _ _ _ _ _ => Op.zero_apply _ _
    | cons i hs ih =>
      intro l y hy z hz
      rw [Threshold.sum,Op.add_apply,p i _ _ hy _ hz,ih _ _ hy _ hz,add_zero]
  exact ⟨collect _ (fun i => (h i).first),collect _ (fun i => (h i).last),
    fun k hk => collect _ (fun i => (h i).edge k hk)⟩

variable {d f} {r : Arm (Op K X)}
theorem Safe.cropped (h : Safe d f r) (b : CutAt) (a : K) (j t : Nat) :
    b.agrees f (Paths.normalize (Op.scalar a) (d+1) (r.out d j t))
      (Paths.normalize (Op.scalar a) (d+1) ((r.map (b.clips f)).out d j t)) := by
  apply CutAt.scale
  apply OneTail.Rel.arms d (b.clipped _ _ h.first) (b.clipped _ _ h.last)
      (fun k e => b.clipped _ _ (h.edge k e))
  intro k
  apply b.agreesSelf
  unfold Slices.pulse
  split
  · exact by intro n x u z hz; rw [Op.one_apply];exact u z hz
  · exact fun _ _ _ _ _ => Op.zero_apply _ _
#print axioms Safe.cropped
end EntryClock.Instance.Concurrent

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private Concurrent
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
variable (i : Nat)
local notation "Addr" => Fin (2^v.bits)
local notation "X" => Addr × Bank q w
local notation "A" => Graph.Signed.A K (X)
local notation "N" => V (pool q)
local notation "G" => v.privateLinks q a cut d i (v.paddedGate q fit i) (everyPatch q (K:=K) (w:=w) i)
local notation "O" => List.map (v.privateEnd q (w:=w) d) (allOut q i)
local notation "I" => [v.openPrivate q (w:=w) a cut d i]
local notation "BG" => allBack q i (v.outputGate q fit i)
local notation "RG" => fun k => List.map (arc d k) ((BG) k)
local notation "Ib" => [(i,Deck.init q (nul q))]
open PaperSupport PaperCompact MarkLine
variable (low : Nat → Bool) (h n : Nat) (hs : List Nat)
local notation "D" => v.allGrade q (w:=w) low h n
local notation "L" => v.paddedGate q fit i
theorem toGlobal (x : A)
    (g : ∀ c : v.MarkLine, c.safe v q x) :
    Gap (D) Op.app 0 (atSite i (v.shuffle q x)) := by
  intro t f hf z hz
  have ok := g (v.siteLine i low h n z.1)
  let read (p : Index (X)) := f (v.insertCell q i z.1 (p.2.2.1,p.1,p.2.1,p.2.2.2))
  apply ok t read _ (z.2.1,z.2.2.1,z.1 i,z.2.2.2)
  · rw [v.seatWeight q i low h n z] at hz;exact hz
  · intro p hp
    apply hf
    rw [v.siteWeight];exact hp

theorem paddedSafe (c : v.MarkLine) (t : Fin (Shared.ticks q)) (r : Trailer q) (e : v.Incidence) :
    c.safe v q (Contact.spectator (v.moveKeys q (v.realTick q (L) t r e))) := by
  by_cases s : allowed q t r=true
  · have eq : v.realTick q (L) t r e = v.realTick q (v.inputGate q fit i) t r e := by
      simp only [realTick,paddedGate,s,ite_true]
    rw [eq]
    by_cases hh : alignedDigit q.b i r=true
    · simp only [realTick,inputGate,hh,ite_true];exact MarkLine.active fit i t r e
    · rw [v.deadGate q fit i t r e hh]
      exact fun _ _ _ _ _ => Op.zero_apply _ _
  · rw [v.padDead q fit i t r e s]
    exact fun _ _ _ _ _ => Op.zero_apply _ _

theorem frontSafe : Safe (count q) (D) (v.frontAll q a fit cut d hs) := by
  apply Safe.combined
  intro i
  rw [frontShape]
  constructor
  · apply v.toGlobal
    intro c
    apply collect
    intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact MarkLine.mul (MarkLine.mul (MarkLine.stamp _) (entry _))
      (show c.safe v q (w:=w) 1 from by intro n x h z hz; rw [Op.one_apply];exact h z hz)
  · apply v.toGlobal
    intro c
    apply collect
    intro y hy
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
    exact MarkLine.mul (MarkLine.mul (MarkLine.exit _) (MarkLine.stamp _))
      (show c.safe v q (w:=w) 1 from by intro n x h z hz; rw [Op.one_apply];exact h z hz)
  · intro k hk
    apply v.toGlobal
    intro c
    apply collect
    intro e he
    obtain ⟨_,_,_,x,hx,eq⟩ := v.realShape q a cut d i (v.paddedGate q fit i) k hk e he
    unfold linkOp
    rw [eq]
    apply MarkLine.mul (MarkLine.mul (MarkLine.stamp _) (MarkLine.stamp _))
    cases hx with
    | rank => exact flat _
    | key => exact v.paddedSafe q fit i c _ _ _
#print axioms frontSafe
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private Concurrent
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
open PaperSupport
variable (low : Nat → Bool) (h n : Nat) (hs : List Nat)
local notation "D" => v.allGrade q (w:=w) low h n
local notation "Y0" => Graph.Signed.A K (Bank q w)
local notation "N" => V (pool q)
def rearLift (x : Y0) := atSite 0 (v.fixedBank q x)
theorem rearSafe :
    Safe (count q) (D) ((v.rearAll q fit d hs).map (atSite 0)) := by
  let ok := fun x : Y0 => Gap (D) Op.app 0 (v.rearLift q x)
  have mul {x y : Y0} (u : ok x) (r : ok y) : ok (x*y) := by
    change Gap _ _ _ (atSite 0 (v.fixedBank q x * v.fixedBank q y))
    rw [siteMul]
    exact fun t f h => u t _ (r t f h)
  have totalOk {T : Type} (u : T → Y0) (xs : List T) (p : ∀ z ∈ xs, ok (u z)) :
      ok (total u xs) := by
    induction xs with
    | nil => intro t y _ z _;simp only [total,rearLift,atSite,fixedBank,pull,Op.zero_apply]
    | cons z zs ih =>
      intro t y hy r hr
      have a := p z (by simp) t y hy r hr
      have b := ih (fun k e => p k (by simp [e])) t y hy r hr
      change (v.rearLift q (u z)).app y r + (v.rearLift q (total u zs)).app y r=0
      rw [a,b,add_zero]
  have stamp (u : N) : ok (g u) := by
    intro t y hy z hz
    simp only [rearLift,fixedBank,atSite,Concurrent.current,pull,id_eq,g]
    rw [hy (z.1,Graph.Signed.mark u z.2.1,z.2.2) hz];unfold twist;split <;>grind
  have dec (u : N) : ok (Graph.Signed.b .decoder u) := by
    intro t y hy z hz
    simp only [rearLift,fixedBank,atSite,Concurrent.current,pull,id_eq,Graph.Signed.b,hy z hz]
    unfold twist;split <;>grind
  have one : ok 1 := by
    intro t y hy z hz
    simp only [rearLift,fixedBank,atSite,Concurrent.current,pull,id_eq,Op.one_apply,hy z hz]
  have stat (u : Endo K q w) : ok (Contact.spectator u) := by
    intro t y hy z hz
    simp only [rearLift,fixedBank,atSite,Concurrent.current,pull,id_eq,Contact.spectator]
    exact (congrArg (fun f => u.app f z.2.2.2)
      (funext (fun k => hy (z.1,z.2.1,z.2.2.1,k) hz))).trans (u.app_zero _)
  have eq : (v.rearAll q fit d hs).map (atSite 0) =
      Concurrent.combined hs (fun i => (v.rearArm q fit d i).map (atSite 0)) := by
    simp only [rearAll,Concurrent.combined,Arm.map,siteSum]
  rw [eq]
  apply Safe.combined
  intro i
  rw [rearShape]
  constructor
  · apply totalOk
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    exact mul (mul (stamp _) (by intro t y hy z hz; simp only [rearLift,fixedBank,atSite,Concurrent.current,pull,id_eq,Graph.Signed.a,hy z hz])) one
  · apply totalOk
    intro z hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    exact mul (mul (dec _) (stamp _)) one
  · intro k _
    apply totalOk
    intro z hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    exact mul (mul (stamp _) (stamp _)) (stat _)
#print axioms rearSafe
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program KeySpace.Contact Graph Graph.Paths Graph.Signed Shared Private Concurrent
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K)
variable (q : Plan) (a : Nat) {w g0 : Nat} (fit : w ≤ g0)
variable (cut : v.markers q a ≤ C q) (d : Capped q.D (4*q.b+1))
open PaperSupport PaperCompact
variable (b : CutAt) (low : Nat → Bool) (h n : Nat) (hs : List Nat) (j l : Nat)
local notation "D" => v.allGrade q (w:=w) low h n
local notation "W" => (Nat → Fin (2^v.bits)) × Index (Bank q w)
local notation "V0" => atSite 0 (Threshold.sum (candidates q) (v.bypassFor (w:=w) q))
local notation "R0" => atSite 0 (Threshold.sum (candidates q) (v.middleFor q fit d hs))
local notation "B0" => Concurrent.Arm.map (atSite 0) (v.rearAll q fit d hs)
local notation "F0" => v.frontAll q a fit cut d hs
local notation "Y" => Fin (2^v.bits) × Index (Bank q w)
local notation "N" => Op.scalar v.half

theorem liftLive (r : Concurrent.Arm (Op K (Y))) (u : Nat) :
    atSite 0 (r.live u (N) j) = (r.map (atSite 0)).live u (N) j := by
  have eq : atSite 0 (Op.scalar v.half : Op K (Y)) = Op.scalar v.half := by
    apply Op.point;intros;simp only [atSite,Op.scalar_apply,Concurrent.current]
  have e := carryLevel (atSite (U:=Fin (2^v.bits)) (X:=Index (Bank q w)) 0) (siteNull 0) (siteMul 0)
    (siteAdd 0) (fun _ _ => rfl) r.first r.last (N) r.edge (fun i => atSite 0 (r.edge i))
    u j (fun _ _ => rfl)
  rw [eq] at e
  exact e

theorem bypassSelf : b.agrees (D) (V0) (V0) := by
  apply v.sitesAgree q 0 b low h n (fun _ => Threshold.sum (candidates q) (v.bypassFor (w:=w) q))
    (fun _ => Threshold.sum (candidates q) (v.bypassFor (w:=w) q))
  intro y
  apply v.fixedSum
  intro z
  unfold bypassFor
  split
  · exact v.flatPass q _ b (frontPart z.chosen q.B)
  · exact .zero

theorem middleSelf : b.agrees (D) (R0) (R0) := by
  apply v.sitesAgree q 0 b low h n (fun _ => Threshold.sum (candidates q) (v.middleFor q fit d hs))
    (fun _ => Threshold.sum (candidates q) (v.middleFor q fit d hs))
  intro y
  apply v.fixedSum
  intro z
  unfold middleFor
  split
  · exact .zero
  split
  · apply v.fixedSum
    intro t
    split
    · unfold ownerBlock
      split
      · exact (v.flatPass q _ b (frontPart z.chosen q.B)).mul (v.flatCenter q fit d t _ b z)
      · exact .zero
    · exact .zero
  · exact .zero

def paidAggregate :=
  ((V0) + ((B0).map (b.clips (D))).live (count q) (N) l * (R0)) *
    ((F0).map (b.clips (D))).live (count q) (N) j

theorem aggregateClip (once : hs.Nodup) :
    b.agrees (D) (v.jointSweep q a fit cut d hs j l)
      (v.paidAggregate q a fit cut d b low h n hs j l) := by
  rw [←v.globalLead q a fit cut d hs j l once,aggregateSweep,siteAdd,siteMul,v.liftLive]
  exact ((v.bypassSelf q b low h n).add
    (((v.rearSafe q fit d low h n hs).cropped b v.half l l).mul (v.middleSelf q fit d b low h n hs))).mul
      ((v.frontSafe q a fit cut d low h n hs).cropped b v.half j j)
#print axioms aggregateClip
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program Shared Private
open PaperCompact PaperSupport KeySpace.Contact AuxStage
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) (a : Nat)
    {w g : Nat} (fit : w≤g) (cut : v.markers q a ≤ C q) (cap : Capped q.D (4*q.b+1))
variable (b : CutAt) (low : Nat → Bool) (h n : Nat) (hs : List Nat) (j l : Nat)
local notation "Adr" => Fin (2^v.bits)
local notation "N" => 256*q.D
local notation "W" => (Nat → Adr) × Index (Bank q w)
local notation "D" => v.allGrade q (w:=w) low h n

theorem throughCompared {X Y : Op K (W)} (ok : b.agrees (D) X Y) :
    b.agrees (v.dataGrade q low h n) (v.throughFull q X) (v.throughFull q Y) := by
  have ht := ok.mul (v.plainAgrees q b low h n)
  constructor
  all_goals
    apply Op.point
    intro f z
    let rd := fun p : Op K (W) => p.app (f ∘ v.sourceCell q z.1.2.2.2) (v.currentCell q z)
    have lo := congrArg rd ht.low
    have hi := congrArg rd ht.high
    have dn := congrArg rd ht.down
    have up := congrArg rd ht.up
    simp only [rd,throughFull,CutAt.L,CutAt.A,Native.read,Op.mul_apply,
      Function.comp_def,sourceCell,dataGrade,allGrade,currentCell] at *
    first | exact lo | exact hi | exact dn | exact up

variable (cut0 : v.markers q (v.barrier low n) ≤ C q)
def globalLink (t : CutAt) := v.worldOp (v.throughFull q
  (v.paidAggregate q (v.barrier low n) fit cut0 cap t low h n (homeList h) j l))

theorem globalCompared (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D) :
    b.agrees (v.worldGrade low h n)
      (pageSum ((v.network g w (N) (delay q) fit).list q low h n))
      (v.globalLink q fit cap low h n j l cut0 b) := by
  rw [←v.directPage q low h n fit cut0 cap space size j l]
  exact v.worldClip low h n b _ _ (v.throughCompared q b low h n
    (v.aggregateClip q _ fit cut0 cap b low h n (homeList h) j l (homeLimits h).1))
#print axioms globalCompared
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program Shared Private
open PaperCompact.Cross PaperCutoff PaperCompact PaperSupport KeySpace.Contact AuxStage
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan)
    (low : Nat → Bool) (h n : Nat) {w g : Nat} (fit : w≤g)
local notation "N" => 256*q.D
local notation "Y" => Aux w (N) (delay q)
local notation "Z" => Space (Y)
local notation "Net" => v.network g w (N) (delay q) fit
local notation "A" => v.barrier low n
local notation "D" => v.worldGrade (S:=(Y)) low h n
local notation "GoalOp" => pageSum (Family.list (Net) q low h n)
local notation "B" => Family.radius h n
variable (cut : v.markers q (v.barrier low n) ≤ C q) (cap : Capped q.D (4*q.b+1))
    (space : 2*v.b+64*v.m ≤ 4*q.b) (size : 64*h ≤ q.D) (j l : Nat)
def realCut (h n t : Nat) : CutAt :=
  let b := Family.radius h n
  ⟨2^h-b,2^h+b,0,t,decide (t<2*b)⟩

end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring PhaseClock Program Wiring
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (R : Defect (Fin (2^v.bits) × S) K)
local notation "H0" => v.home
local notation "HS" => v.enriched R
local notation "J" => Fin (2^v.bits)
local notation "X" => Data (J) K
local notation "Y" => Data (J × S) K
theorem sameChoices (p : Home.Position) : (HS).choices p = (H0).choices p := by
  have line (u g k j : Nat) : (v.cells.slot u g).line k j = ((v.cells.withBank S).slot u g).line k j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Slot.line,Slot.line,ih];rfl
  have ed (u g : Nat) : (H0).endpoints u g = (HS).endpoints u g := by
    simp only [home,enriched,Wiring.home,Slot.edges,line];rfl
  unfold Home.choices
  simp only [ed];rfl

theorem sameStep (i : v.cells.Ids) (s : S) (x : Y) :
    ((HS).entry i).word.degree = ((H0).entry i).word.degree ∧
    sectionAt s (((HS).entry i).word.effect x) = ((H0).entry i).word.effect (sectionAt s x) := by
  rcases i with i | ⟨⟨i,j⟩,z⟩ <;> exact ⟨rfl,rfl⟩

def summaryOf {A B : Type} [Add A] [Zero A] [Neg A] (f : A → B)
    (x : A) (l : List (Word A)) := ((Word.sequence l).degree,f ((Word.sequence l).effect x))

theorem samePaths (t : Home.Position) (s : S) (x : Y) :
    ((HS).uncut t).map (summaryOf (sectionAt s) x) =
    ((H0).uncut t).map (summaryOf id (sectionAt s x)) := by
  rw [(HS).uncut_eq,(H0).uncut_eq,List.map_cons,List.map_cons,
    List.map_flatMap,List.map_flatMap,v.sameChoices R t]
  apply congrArg (List.cons _)
  apply congrArg List.flatten
  apply List.map_congr_left
  intro e he
  rw [List.map_map,List.map_map]
  have h := v.sameStep R e.1 s x
  have a := samePaths e.2 s (((HS).entry e.1).word.effect x)
  rw [h.2] at a
  have z := congrArg (List.map (fun r : Nat × X => (((H0).entry e.1).word.degree+r.1,r.2))) a
  simp only [List.map_map,Function.comp_def,summaryOf,Word.sequence,Word.thenDo,h.1] at z ⊢
  exact z
termination_by v.home.height t
decreasing_by exact v.home.lower t e he
#print axioms samePaths
attribute [local instance] dec decB
variable (q : Plan) (low : Nat → Bool) (n : Nat)
theorem sectionVia (s : S) (x : Y) :
    sectionAt s (v.via q low n R x) = v.evaluation q low n (sectionAt s x) := by
  let keep := fun d => decide (d ≤ q.D) && decide (v.barrier low n ≤ d)
  let total := fun l : List (Nat × X) => Cursor.sum Prod.snd (l.filter fun e => keep e.1)
  have e {A : Type} [Add A] [Zero A] [Neg A] (f : A → X)
      (z : f 0 = 0) (r : ∀ a b, f (a+b) = f a+f b)
      (x : A) (l : List (List (Word A))) :
      f (Cursor.sum (fun ws => (Word.sequence ws).effect x)
        (l.filter (fun ws => keep (Word.sequence ws).degree))) =
      total (l.map (summaryOf f x)) := by
    induction l with
    | nil => exact z
    | cons a l ih =>
      unfold total at *
      rw [List.map_cons,List.filter_cons,List.filter_cons]
      simp only [summaryOf]
      by_cases hk : keep (Word.sequence a).degree=true <;>simp only [Cursor.sum,r,ih,hk,ite_true,ite_false,Bool.false_eq_true]
  unfold via evaluation Home.accepted
  erw [(HS).readCut,(H0).readCut]
  exact (e (sectionAt s) rfl (fun _ _ => rfl) x ((HS).uncut (0,0))).trans
    ((congrArg total (v.samePaths R (0,0) s x)).trans
      (e id rfl (fun _ _ => rfl) (sectionAt s x) ((H0).uncut (0,0))).symm)
#print axioms sectionVia
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program Shared Private
open PaperCompact.Cross PaperCutoff PaperCompact PaperSupport KeySpace.Contact AuxStage
set_option synthInstance.maxSize 512

structure BankSlice (S T : Type) where
  read : S → T
  set : S → T → S
  recover : ∀ s, set s (read s) = s
  update : ∀ s t, read (set s t) = t
  last : ∀ s t u, set (set s t) u = set s u

namespace BankSlice
variable {S T A B K : Type} [CommRing K] (p : BankSlice S T)
def pair (q : BankSlice A B) : BankSlice (S × A) (T × B) where
  read x := (p.read x.1,q.read x.2)
  set x y := (p.set x.1 y.1,q.set x.2 y.2)
  recover _ := Prod.ext (p.recover _) (q.recover _)
  update _ _ := Prod.ext (p.update _ _) (q.update _ _)
  last _ _ _ := Prod.ext (p.last _ _ _) (q.last _ _ _)

def initialPart {a b : Nat} (le : a≤b) (A : Type) : BankSlice (Fin b → A) (Fin a → A) where
  read x i := x (Fin.castLE le i)
  set x y i := if h : i.val<a then y ⟨i,h⟩ else x i
  recover x := by funext i;split <;>rfl
  update x y := by funext i;simp only [Fin.val_castLE,i.isLt,dite_true]
  last _ _ _ := by funext i;by_cases hp : i.val<a <;>simp only [hp,dite_true,dite_false]

def liftOp (X : Op K (Space T)) : Op K (Space S) where
  app f x := X.app (fun y => f (y.1,p.set x.2 y.2)) (x.1,p.read x.2)
  linear f g x := X.linear (fun y => f (y.1,p.set x.2 y.2)) (fun y => g (y.1,p.set x.2 y.2)) _

theorem liftClip (b : CutAt) (v : Instance K) (low : Nat → Bool) (h n : Nat)
    (X Y : Op K (Space T)) (ok : b.agrees (v.worldGrade low h n) X Y) :
    b.agrees (v.worldGrade low h n) (p.liftOp X) (p.liftOp Y) := by
  constructor
  all_goals
    apply Op.point
    intro f z
    let rd := fun r : Op K (Space T) => r.app (fun y => f (y.1,p.set z.2 y.2)) (z.1,p.read z.2)
    have lo := congrArg rd ok.low
    have hi := congrArg rd ok.high
    have dn := congrArg rd ok.down
    have up := congrArg rd ok.up
    simp only [rd,liftOp,Op.mul_apply,CutAt.L,CutAt.A,Native.read,worldGrade] at *
    first | exact lo | exact hi | exact dn | exact up
#print axioms liftClip
theorem liftDirected (v : Instance K) (q : PhaseClock.Plan) (low : Nat → Bool) (n : Nat)
    (R : Defect (Fin (2^v.bits) × S) K) (U : Defect (Fin (2^v.bits) × T) K) (z : Path) :
    p.liftOp (v.directed q low n U z) = v.directed q low n R z := by
  apply Op.point
  intro f x
  simp only [liftOp,directed]
  split
  · let y := Graph.Signed.index x.1
    let r := fun u : Space T => f (u.1,p.set x.2 u.2)
    have left := v.sectionVia U q low n (p.read x.2) (v.inlet z r y)
    have right := v.sectionVia R q low n x.2 (v.inlet z f y)
    have eq : Wiring.sectionAt (p.read x.2) (v.inlet z r y) =
        Wiring.sectionAt x.2 (v.inlet z f y) := by
      funext u d
      simp only [Wiring.sectionAt,inlet,r,p.recover]
    rw [eq] at left
    exact congrFun (congrFun (left.trans right.symm) (v.project z y)) _
  · rfl

theorem liftAdd (X Y : Op K (Space T)) : p.liftOp (X+Y)=p.liftOp X+p.liftOp Y := rfl
theorem liftPages (v : Instance K) (q : PhaseClock.Plan) (low : Nat → Bool) (h n : Nat)
    {g w m m' d d' : Nat} (fit : w≤g)
    (p : BankSlice (Aux w m d) (Aux w m' d')) :
    p.liftOp (pageSum ((v.network g w m' d' fit).list q low h n)) =
      pageSum ((v.network g w m d fit).list q low h n) := by
  unfold Family.list
  induction Stationary.leaves [] h with
  | nil => apply Op.point; intros; simp only [liftOp,List.map_nil,pageSum,Op.zero_apply]
  | cons t ts ih =>
    have eq := p.liftDirected (v.tuned fit (Raw.number t)) q low n
      ((v.network g w m d fit).bank t) ((v.network g w m' d' fit).bank t) t
    rw [List.map_cons,List.map_cons,pageSum,pageSum,liftAdd,ih]
    exact congrArg (fun y => y + pageSum (ts.map ((v.network g w m d fit).unit q low n))) eq
#print axioms liftPages
end BankSlice
end EntryClock.Instance

namespace EntryClock.Instance.BankSlice
variable {S A T : Type}

def thenUse (p : BankSlice S A) (q : BankSlice A T) : BankSlice S T where
  read x := q.read (p.read x)
  set x y := p.set x (q.set (p.read x) y)
  recover _ := by rw [q.recover,p.recover]
  update _ _ := by rw [p.update,q.update]
  last _ _ _ := by rw [p.update,p.last,q.last]

def joint (read : S → T) (set : T → S) (l : ∀ x, set (read x)=x) (r : ∀ y, read (set y)=y) :
    BankSlice S T := ⟨read,fun _ => set,l,fun _ => r,fun _ _ _ => rfl⟩

abbrev Tape (w n d : Nat) :=
  (Fin (n+d) → Fin 16) × Reserves w n × Reserves w n
variable {w n d : Nat}
def flattenBank (x : Aux w n d) : Tape w n d :=
  (fun i => if h : i.val<n then (x.1 ⟨_,h⟩).1 else x.2.2 ⟨i.val-n,by omega⟩,
    fun i => (x.1 i).2,x.2.1)

def groupBank (y : Tape w n d) : Aux w n d :=
  (fun i => (y.1 ⟨i.val,by omega⟩,y.2.1 i),y.2.2,fun i => y.1 ⟨n+i.val,by omega⟩)

theorem groupFlat (x : Aux w n d) : groupBank (flattenBank x)=x := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · funext i
    simp only [groupBank,flattenBank,dite_eq_left i.isLt]
  · funext i
    simp only [groupBank,flattenBank,dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right n i.val)),
      Nat.add_sub_cancel_left]

theorem flatGroup (x : Tape w n d) : flattenBank (groupBank x)=x := by
  refine Prod.ext ?_ rfl
  funext i
  simp only [groupBank,flattenBank]
  split
  · rfl
  · exact congrArg x.1 (Fin.ext (Nat.add_sub_of_le (by omega)))

def pool {m r : Nat} (w : Nat) (keys : n≤m) (tape : n+d≤m+r) :
    BankSlice (Aux w m r) (Aux w n d) :=
  (joint flattenBank groupBank groupFlat flatGroup).thenUse
    (((initialPart tape _).pair ((initialPart keys _).pair (initialPart keys _))).thenUse
      (joint groupBank flattenBank flatGroup groupFlat))

open PhaseClock
def forPlan (w : Nat) {m b : Nat} {low : Nat → Bool} {l : 10 ≤ m} {hp : 0 < b}
    {q : Plan} (mem : q ∈ Forest.plans m b low l hp) :
    BankSlice (Aux w (Wiring.horizon m b low) (Wiring.extra m b low)) (Aux w (256*q.D) (delay q)) := by
  obtain ⟨k,t,_⟩ := Wiring.fitsPlan mem
  refine pool w k ?_
  unfold delay
  rw [Nat.mul_comm q.B] at t
  omega
#print axioms forPlan
end EntryClock.Instance.BankSlice

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program Shared Private
open PaperCompact.Cross PaperCutoff PaperCompact PaperSupport KeySpace.Contact AuxStage
set_option synthInstance.maxSize 512

theorem allAbove (b top : Nat) (hp : 0 < b) (ht : 4096*b ≤ top)
    (a : Nat) (ha : 4096*b ≤ a) (k : Nat) (p : PhaseClock.Plan)
    (h : p ∈ Forest.windows b top hp ht a ha k) :
    min top a ≤ p.D := by
  induction k generalizing a with
  | zero =>
    simp only [Forest.windows,List.mem_singleton] at h
    subst p;exact Nat.le_refl _
  | succ k ih =>
    rw [Forest.windows] at h
    split at h
    · obtain rfl := List.mem_singleton.mp h
      exact Nat.min_le_left ..
    · rcases List.mem_cons.mp h with e|e
      · subst p;exact Nat.min_le_right ..
      · exact Nat.le_trans (by omega : min top a≤min top (a*2)) (ih _ _ e)

theorem planFloor {m b : Nat} {l : 10≤m} {hp : 0<b} {low : Nat → Bool}
    {q : PhaseClock.Plan} (e : q ∈ Forest.plans m b low l hp) :
    64*2^b ≤ q.D := by
  apply Nat.le_trans _ (allAbove _ _ _ _ _ _ _ _ e)
  have h := Forest.height m low
  refine Nat.le_min.mpr ⟨?_,?_⟩
  · unfold Forest.ceilingD
    refine Nat.le_trans ?_ (Nat.le_add_right ..)
    rw [show 64=2^6 by decide,←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · unfold Forest.firstD
    rw [show 64=2^6 by decide,show 8=2^3 by decide,←Nat.pow_add,←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan)
    (low : Nat → Bool) (h n : Nat) {w g : Nat} (fit : w≤g)
    (hp : 0<v.b) (mem : q ∈ Forest.plans v.m v.b low v.large hp)
    (big : 2^(8*v.m)≤v.b) (wide : 2*v.b+64*v.m≤4*v.b) (top : h ≤ 2^v.b)
local notation "M" => Wiring.horizon v.m v.b low
local notation "P" => Wiring.extra v.m v.b low
local notation "N" => 256*q.D
local notation "Net" => v.network g w (M) (P) fit
local notation "A" => v.barrier low n
local notation "D" => v.worldGrade (S:=Aux w (M) (P)) low h n
local notation "GoalOp" => pageSum (Family.list (Net) q low h n)

include big wide top mem in
theorem planRoom :
    v.markers q (A) ≤ C q ∧ Capped q.D (4*q.b+1) ∧
    2*v.b+64*v.m≤4*q.b ∧ 64*h≤q.D := by
  obtain ⟨eq,cap⟩ := planBound q _ _ _ _ _ mem wide
  exact ⟨v.cursor q _ big (by omega) cap,cap,by omega,Nat.le_trans (Nat.mul_le_mul_left _ top) (planFloor mem)⟩
#print axioms planRoom

def planLayer (room : 2^(8*v.m)≤v.b) (enough : 2*v.b+64*v.m≤4*v.b)
    (height : h≤2^v.b) (memb : q ∈ Forest.plans v.m v.b low v.large hp) :
    Family.Layer (Net) q low h n :=
  let caps := v.planRoom q low h n hp memb room enough height
  let bank := BankSlice.forPlan w memb
  { H := (GoalOp)
    ell := 1
    sup := (Net).directSupply q low h n
    rise := by simpa only [Family.directSupply,Nat.add_zero] using (Net).raises q low h n
    F t := bank.liftOp (v.globalLink q fit caps.2.1 low h n 0 0 caps.1 (realCut h n t))
    links := by
      intro _ win t
      have e : (realCut h n t).L (K:=K) (D) = win.L t := by
        apply Op.point;intros;simp only [CutAt.L,realCut,Native.read,worldGrade,win,Native.window];grind
      have p : (realCut h n t).A (K:=K) (D) = win.A t := by
        apply Op.point;intros;simp only [CutAt.A,realCut,Native.read,worldGrade,win,Native.window];grind
      rw [←e,←p,←BankSlice.liftPages v q low h n fit bank]
      exact bank.liftClip (realCut h n t) v low h n _ _
        (v.globalCompared q fit caps.2.1 (realCut h n t) low h n 0 0 caps.1 caps.2.2.1 caps.2.2.2) }
#print axioms planLayer
end EntryClock.Instance

namespace EntryClock.Instance
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock
open PaperCompact.Cross PaperCutoff PaperCompact PaperSupport KeySpace.Contact
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K)
    (low : Nat → Bool) (h : Nat) {w g : Nat} (fit : w≤g)
    (hp : 0<v.b)
local notation "M" => Wiring.horizon v.m v.b low
local notation "P" => Wiring.extra v.m v.b low
local notation "Net" => v.network g w (M) (P) fit

def forestChain (hp : 0<v.b) (big : 2^(8*v.m)≤v.b)
    (wide : 2*v.b+64*v.m≤4*v.b) (top : h≤2^v.b) :
    (qs : List PhaseClock.Plan) → (n : Nat) →
    (∀ q ∈ qs, q ∈ Forest.plans v.m v.b low v.large hp) →
    Family.Chain (Net) low h qs n
  | [],_,_ => .done
  | q::qs,n,mem =>
    .more (v.planLayer q low h n fit hp big wide top (mem q (List.mem_cons_self ..)))
      (forestChain hp big wide top qs (n+1) (fun r hr => mem r (List.mem_cons_of_mem _ hr)))

open Wiring
variable {s T b m : Nat} (large : Large s T b m)
local notation "height" => s-(2*b+64*m+b*T)

include large in
theorem dimensions :
    2^(8*m) ≤ b ∧ (height) ≤ 2^b ∧ 7*(14+6*(2*b+64*m)) ≤ (height) := by
  have bp := large.bp
  have huge := large.large
  have bb : 80 ≤ b := by omega
  have pow : 2^(8*m) ≤ b := Nat.le_trans
    (Nat.pow_le_pow_right (by decide) (show 8*m ≤ b.log2 by rw [large.height];omega))
    (Nat.log2_self_le (Nat.ne_of_gt bp))
  have above : s ≤ 2^b := (Rate.above s b).mp (Nat.le_of_eq large.round.symm)
  have scaled := scaleGuard (b/4) (by omega)
  have narrow := Rate.smaller_stage large.pos large.round large.wide
  have pay := (Nat.le_div_iff_mul_le (by have := large.pos;omega : 0<4*T)).mp
    (show b ≤ s/(4*T) by omega)
  rw [Nat.mul_left_comm b 4 T] at pay
  have prev := Rate.lower s b large.round bp
  rw [show b-1=(b-5)+4 by omega,Nat.pow_add] at prev
  have guard := scaleGuard (b-5) (by omega)
  have four := large.four
  exact ⟨pow,by omega,by omega⟩
#print axioms dimensions
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Graph Graph.Signed PaperCompact PaperCompact.Cross PaperCutoff Wiring
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] {s T b m : Nat} (large : Large s T b m)
    {a : K} (e : a+a=1) (low : Nat → Bool)
local notation "g0" => 2^s
local notation "w0" => 2^(b*T)
local notation "height0" => s-(2*b+64*m+b*T)
local notation "poolN" => Wiring.horizon m b low
local notation "poolP" => Wiring.extra m b low
local notation "v0" => template e low (g0) (w0) b (Nat.le_of_lt large.narrow) large.mp large.small
local notation "plans0" => Forest.plans m b low large.mp large.bp
def builtChain := (v0).forestChain low (height0) (Nat.le_of_lt large.narrow) large.bp
  (dimensions large).1 large.four (dimensions large).2.1 (plans0) 0 (fun _ u=>u)

theorem generatedForest (inv : Division K) (x : Space (Aux (w0) (poolN) (poolP)) → K)
    (i : Space (Aux (w0) (poolN) (poolP))) :
    let v := (v0)
    let f := v.network (g0) (w0) (poolN) (poolP) (Nat.le_of_lt large.narrow)
    let y := Graph.Signed.index i.1
    ((builtChain large e low).run inv 1).app x i =
      (pageProduct ((Stationary.leaves [] (height0)).map f.ideal)).app (v.sliceAt y x)
        (v.extract y,i.2,i.1.2.2.2) :=
  ready e low (g0) (w0) b (Nat.le_of_lt large.narrow) large.mp large.small large.bp
    (height0) (poolN) (poolP) (dimensions large).2.2 (builtChain large e low) inv x i
#print axioms generatedForest
end EntryClock.Instance
end


section
namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Wiring
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K)
local notation "Addr" => Fin (2^v.bits)
local notation "J" => v.cells.Ids
local notation "X" => Data (Addr) K
local notation "field" => Wiring.groupId v.forest v.U v.G (Wiring.ordinal v.m)
theorem packetWeight (e f : J) (x : Addr) :
    (v.fetch e).weight x * (v.fetch f).weight (v.backOne (.first e) x) =
      if (field) e = (field) f then 0 else (v.fetch e).weight x * (v.fetch f).weight x := by
  by_cases h : (v.fetch e).weight x=0
  · rw [h,zero_mul,zero_mul,ite_self]
  have step : (v.fetch f).weight (v.backOne (.first e) x) =
      if (field) e = (field) f then 0 else (v.fetch f).weight x :=
    Wiring.nextWeight v.forest v.U v.G (Wiring.ordinal v.m) e f x h
  rw [step]
  split <;>simp [mul_zero]

theorem packetExchange (e f : J) (x : X) :
    (v.fetch e).action ((v.fetch f).action x) = (v.fetch f).action ((v.fetch e).action x) := by
  funext i k
  change (v.fetch e).weight i * ((v.fetch f).weight (v.backOne (.first e) i) *
    x (v.backOne (.first f) (v.backOne (.first e) i)) k) =
    (v.fetch f).weight i * ((v.fetch e).weight (v.backOne (.first f) i) *
    x (v.backOne (.first e) (v.backOne (.first f) i)) k)
  rw [←mul_assoc,←mul_assoc,packetWeight,packetWeight,v.backSwap]
  by_cases h : (field) e=(field) f
  · rw [ite_eq_left h,ite_eq_left h.symm]
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h),CommRing.mul_comm ((v.fetch e).weight i)]

theorem packetEntry (e f : J) (x : X) :
    (v.fetch e).action (((v.home.entry f).word).effect x) =
      ((v.home.entry f).word).effect ((v.fetch e).action x) := by
  have eq : (v.fetch f).action = (v.home.entry f).first :=
    Wiring.action v.forest v.U v.G (Wiring.ordinal v.m) v.ops v.valid v.defect v.large v.b v.small f
  have h := v.packetExchange e f x
  rw [eq] at h
  rcases f with i|⟨⟨i,g⟩,z⟩
  · exact h
  · let ids := (v.forest.trace (v.cells.slot i g).i (v.forest.pack.get z.val.2)
       (v.forest.pack.get z.val.1)).filterMap id
    let a := (v.home.entry (.inr ⟨(i,g),z⟩)).first
    change (v.fetch e).action (fun j => v.ops.run ids (a x j)) =
      (fun j => v.ops.run ids (a ((v.fetch e).action x) j))
    change (v.fetch e).action (a x) = a ((v.fetch e).action x) at h
    rw [←h]
    funext j
    have p : Piece v.ops (fun y : X => v.ops.run ids (y (v.backOne (.first e) j))) :=
      Piece.run (fun t => ⟨t,rfl⟩) (.get _) ids
    exact (p.distribute (a x) ((v.fetch e).weight j)).symm
#print axioms packetEntry
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Wiring
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K)
local notation "Addr" => Fin (2^v.bits)
local notation "J" => v.cells.Ids
local notation "X" => Data (Addr) K
theorem packetPath (e : J) (t : Home.Position) (ws : List (Word (X)))
    (hw : ws ∈ v.home.uncut t) (x : X) :
    (v.fetch e).action ((Word.sequence ws).effect x) =
      (Word.sequence ws).effect ((v.fetch e).action x) := by
  rw [v.home.uncut_eq,List.mem_cons] at hw
  rcases hw with rfl|hw
  · rfl
  obtain ⟨f,hf,z⟩ := List.mem_flatMap.mp hw
  obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp z
  simp only [Word.sequence,Word.thenDo]
  rw [packetPath e f.2 tail ht,v.packetEntry]
termination_by v.home.height t
decreasing_by exact v.home.lower t f hf
attribute [local instance] dec
theorem packetEvaluation (e : J) (q : Plan) (low : Nat → Bool) (n : Nat) (x : X) :
    (v.fetch e).action (v.evaluation q low n x) =
      v.evaluation q low n ((v.fetch e).action x) := by
  unfold evaluation Home.accepted
  erw [v.home.readCut,v.home.readCut]
  generalize h : List.filter _ _ = l
  have each (z) (mem : z ∈ l) : z ∈ v.home.uncut (0,0) := by
    rw [←h] at mem;exact (List.mem_filter.mp mem).1
  clear h
  induction l with
  | nil =>
    funext i k; simp only [Cursor.sum,Packet.action];exact mul_zero _
  | cons z l ih =>
    have eq (x y : X) : (v.fetch e).action (x+y)=(v.fetch e).action x+(v.fetch e).action y :=
      funext fun _ => funext fun _ => left_distrib ..
    rw [Cursor.sum,Cursor.sum,eq,ih (fun z h => each z (List.mem_cons_of_mem _ h)),
      v.packetPath e _ _ (each z (List.mem_cons_self ..))]
#print axioms packetEvaluation
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Graph Graph.Signed Wiring
open PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K)
local notation "Addr" => Fin (2^v.bits)
variable (e : v.cells.Ids) (i : Nat) (y : Control) (p : Path)
def lowAt := Packet.low v.bits (y.2.2 i)
def shiftAt : Control :=
  (y.1,y.2.1,v.slotReg i y.2.2 (v.backOne (.first e) (v.lowAt i y)))
def packetOp : Op K (Space S) where
  app x z := (v.fetch e).weight (v.lowAt i (index z.1)) *
    x (bundle (v.shiftAt e i (index z.1)) z.1.2.2.2,z.2)
  linear _ _ _ := left_distrib ..

theorem equalLow (u : Addr) :
    v.project p (v.shiftAt e (Raw.number p) y) = v.backOne (.first e) (v.project p y) ∧
    v.replaceAt p (v.shiftAt e (Raw.number p) y) u = v.replaceAt p y u ∧
    v.shiftAt e (Raw.number p) (v.replaceAt p y u) = v.replaceAt p y (v.backOne (.first e) u) := by
  have r := v.backAt p y u
  constructor
  · simp only [project,shiftAt,slotReg,ite_true]
    exact Fin.ext (Port.mod_at _ (v.backOne (.first e) (v.project p y)).isLt)
  have h : v.lowAt (Raw.number p) (v.replaceAt p y u)=u := r.2
  constructor
  · simp only [shiftAt,replaceAt]
    congr 2
    funext k; by_cases a : k=Raw.number p
    · subst k; simp only [slotReg,Graph.Signed.put,ite_true,Port.div_at _ (Fin.isLt _)]
    · simp only [slotReg,Graph.Signed.put,ite_eq_right a]
  · unfold shiftAt
    rw [h]
    simp only [replaceAt]
    congr 2
    funext k; by_cases a : k=Raw.number p
    · subst k; simp only [slotReg,Graph.Signed.put,ite_true,Port.div_at _ u.isLt]
    · simp only [slotReg,Graph.Signed.put,ite_eq_right a]

theorem otherLow (ne : i ≠ Raw.number p) (u : Addr) :
    v.project p (v.shiftAt e i y) = v.project p y ∧
    v.lowAt i (v.replaceAt p y u)=v.lowAt i y ∧
    v.shiftAt e i (v.replaceAt p y u) = v.replaceAt p (v.shiftAt e i y) u := by
  simp only [shiftAt,project,replaceAt,slotReg,lowAt,Graph.Signed.put,ite_eq_right ne,ite_eq_right (Ne.symm ne),true_and]
  congr 2
  funext k; unfold slotReg Graph.Signed.put; by_cases t : k=i
  · subst k;simp only [ite_true,ite_eq_right ne]
  · simp only [ite_eq_right t]
#print axioms equalLow
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Graph Graph.Signed Wiring PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K)
local notation "Addr" => Fin (2^v.bits)
variable (e : v.cells.Ids) (i : Nat) (q : Plan) (low : Nat → Bool) (n : Nat)
    (R : Defect (Fin (2^v.bits) × S) K) (p : Path)
local notation "P" => v.packetOp (S:=S) e i
local notation "D" => v.directed q low n R p

theorem localAt (x : Space S → K) (y : Control) (s : S) (d : Nat) :
    (D).app x (bundle y d,s) =
      if y.2.1 (Raw.number p) then
        v.evaluation q low n (fun u t => x (bundle (v.replaceAt p y u) t,s)) (v.project p y) d
      else 0 := by
  simp only [directed,show index (bundle y d)=y from rfl]
  split
  · exact congrFun (congrFun (v.sectionVia R q low n s (v.inlet p x y)) (v.project p y)) d
  · rfl

theorem packetDirected : v.packetOp e i * v.directed q low n R p = v.directed q low n R p * v.packetOp e i := by
  apply Op.point
  intro x z
  let y := index z.1
  let d := z.1.2.2.2
  let s := z.2
  by_cases ne : i ≠ Raw.number p
  · obtain ⟨f,hf,eq⟩ := v.uniformRow q low n R v.ops (fun j => ⟨j,rfl⟩) p y
    have a := v.otherLow e i y p ne
    change (v.fetch e).weight (v.lowAt i y) * (D).app x (bundle (v.shiftAt e i y) d,s) =
      (D).app ((P).app x) (bundle y d,s)
    rw [eq s (v.shiftAt e i y) rfl (a (v.project p y)).1,eq s y rfl rfl]
    have vi (u : Addr) : v.lowAt i (v.replaceAt p y u)=v.lowAt i y := (a u).2.1
    have si (u : Addr) := (a u).2.2
    simp only [packetOp,show ∀ r t, index (bundle r t)=r from fun _ _ => rfl,vi,si]
    exact (congrFun (hf.distribute (fun u t => x (bundle (v.replaceAt p (v.shiftAt e i y) u) t,s))
      ((v.fetch e).weight (v.lowAt i y))) d).symm
  · have eq : i = Raw.number p := by omega
    subst i
    change (v.fetch e).weight (v.project p y) * (D).app x (bundle (v.shiftAt e (Raw.number p) y) d,s) =
      (D).app ((v.packetOp e (Raw.number p)).app x) (bundle y d,s)
    rw [v.localAt,v.localAt]
    have a := v.equalLow e y p
    have pi (u : Addr) := (a u).2.1
    have si (u : Addr) := (a u).2.2
    have vi (u : Addr) : v.lowAt (Raw.number p) (v.replaceAt p y u)=u := (v.backAt p y u).2
    simp only [packetOp,show ∀ r t, index (bundle r t)=r from fun _ _ => rfl,
      show (v.shiftAt e (Raw.number p) y).2.1=y.2.1 from rfl,pi,vi,si,(a (v.project p y)).1]
    split
    · exact congrFun (congrFun (v.packetEvaluation e q low n
        (fun u t => x (bundle (v.replaceAt p y u) t,s))) (v.project p y)) d
    · exact mul_zero _
#print axioms packetDirected
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Graph Graph.Signed PaperCompact.Cross
open PaperCompact PaperSupport Family
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K)
variable (f : Family v S) (e : v.cells.Ids) (i : Nat) (q : PhaseClock.Plan)
    (low : Nat → Bool) (h n : Nat) {ell : Nat} (c : Labels S ell)
local notation "P" => v.packetOp (S:=S) e i
theorem packetClear : (P)*pageSum (f.list q low h n)=pageSum (f.list q low h n)*(P) := by
  unfold Family.list
  induction Stationary.leaves [] h with
  | nil => rw [List.map_nil,pageSum,mul_zero,zero_mul]
  | cons p xs ih =>
    have r : (P)*f.unit q low n p=f.unit q low n p*(P) :=
      (f.atHome p).packetDirected e i q low n (f.bank p) p
    rw [List.map_cons,pageSum,left_distrib,right_distrib,ih,r]

theorem packetOffset (y : Control) (nz : (v.fetch e).weight (v.lowAt i y)≠0) :
    v.offset low h n (v.shiftAt e i y) ≤ v.offset low h n y := by
  let u := v.lowAt i y
  have step := Wiring.climbs v.forest v.U v.G (Wiring.ordinal v.m) e u nz
  have a := v.slotMono i y.2.2 low h n y.2.1 y.2.1 _ _ (fun _ h=>h) step
  have eq : v.slotReg i y.2.2 u=y.2.2 := by
    funext k;unfold slotReg;split
    · next he => subst k;exact Nat.div_add_mod' ..
    · rfl
  unfold slotGrade at a
  rw [eq] at a
  exact a

theorem packetQuiet : f.Quiet q low h n c (P) 0 := by
  have gap (r : Space S → Nat) (yes : ∀ z, (v.fetch e).weight (v.lowAt i (index z.1)) ≠ 0 →
      r (bundle (v.shiftAt e i (index z.1)) z.1.2.2.2,z.2) ≤ r z) : Gap r Op.app 0 (P) := by
    intro t x hx z hz
    simp only [packetOp]
    by_cases nz : (v.fetch e).weight (v.lowAt i (index z.1))=0
    · rw [nz,zero_mul]
    rw [hx _ (Nat.lt_of_le_of_lt (yes z nz) hz),mul_zero]
  exact ⟨⟨gap _ (fun _ _ => Nat.le_refl _),gap _ (fun _ nz => v.packetOffset e i low h n _ nz),
    gap _ (fun _ _ => Nat.le_refl _)⟩,v.packetClear f e i q low h n⟩
#print axioms packetQuiet
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Graph Graph.Signed Shared KeySpace.Contact Family
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : Plan) {w g0 : Nat} (fit : w ≤ g0)
abbrev Holding (q : Plan) (w : Nat) := Ranks q × AllKeys w
def slotNet : Family v (Holding q w) where
  ops p := Phases.paired v.half v.hh g0 w fit (v.address w p)
  stable p := Phases.stable v.half v.hh g0 w fit (v.address w p)
  direct _ := v.defect
  bank _ := ⟨fun _ _ => id,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  library := Phases.paired v.half v.hh g0 w fit id
  common p i := ⟨v.address w p i,rfl⟩
theorem slotShift : (v.slotNet q fit).Shifts := Family.shifted v g0 w 0 0 fit
def singleLane : Labels (Holding q w) 1 := fun _ _ => 0
local notation "Addr" => Fin (2^v.bits)
local notation "W" => (Nat → Addr) × Index (Bank q w)
local notation "S" => Holding q w
def packW (x : W) := ((x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1),x.2.2.2.2.2)
def unpackW (x : ((Nat → Addr) × Index (S)) × Nat) : W :=
  (x.1.1,x.1.2.1,x.1.2.2.1,x.1.2.2.2.1,x.1.2.2.2.2,x.2)
def installed (x : Op K (W)) : ProgramOp K (S) :=
  v.worldOp ⟨fun f z => x.app (f ∘ v.packW q) (v.unpackW q z),
    fun f y z => x.linear (f ∘ v.packW q) (y ∘ v.packW q) (v.unpackW q z)⟩

theorem worldMul {B : Type} (x y : Op K (((Nat → Addr) × Index B) × Nat)) :
    v.worldOp (x*y)=v.worldOp x*v.worldOp y := by
  apply Op.point
  intro f z
  have rd (r : Reg) (y : ((Nat → Addr) × Index B) × Nat) :
      v.worldRead (v.worldWrite r y)=y := by
    have e : (fun i => Packet.low v.bits (r i/2^v.bits * 2^v.bits + (y.1.1 i).val))=y.1.1 :=
      funext fun _ => Fin.ext (Port.mod_at _ (Fin.isLt _))
    simp only [worldRead,worldWrite,e]
  have wr (r : Reg) (y z : ((Nat → Addr) × Index B) × Nat) :
      v.worldWrite (v.worldWrite r y).1.2.2.1 z=v.worldWrite r z := by
    simp only [worldWrite,Port.div_at _ (Fin.isLt _)]
  simp only [worldOp,Op.mul_apply,Function.comp_def,rd,wr]

theorem installMul (x y : Op K (W)) :
    v.installed q (x*y) = v.installed q x * v.installed q y := by
  unfold installed
  rw [←worldMul]
  rfl
theorem installSum {α : Type} (l : List α) (f : α → Op K (W)) :
    v.installed q (Threshold.sum l f) = Threshold.sum l (fun z => v.installed q (f z)) := by
  induction l with
  | nil => apply Op.point;intros;simp only [Threshold.sum,installed,worldOp,Op.zero_apply]
  | cons z l ih => rw [Threshold.sum,Threshold.sum,←ih];rfl
#print axioms installMul
end EntryClock.Instance

namespace EntryClock.Instance
open PhaseClock Lean.Grind Lean.Grind.Semiring Program Graph Graph.Signed Shared KeySpace.Contact Family
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (q : Plan) {w : Nat}
local notation "S" => Holding q w
local notation "C0" => singleLane q (w:=w)
def hold (m : Endo K q w) : ProgramOp K (S) where
  app x z := m.app (fun u => x ((z.1.1,z.1.2.1,z.1.2.2.1,u.2.2),u.1,u.2.1))
    (z.2.1,z.2.2,z.1.2.2.2)
  linear x y z := m.linear (fun u => x ((z.1.1,z.1.2.1,z.1.2.2.1,u.2.2),u.1,u.2.1))
    (fun u => y ((z.1.1,z.1.2.1,z.1.2.2.1,u.2.2),u.1,u.2.1)) (z.2.1,z.2.2,z.1.2.2.2)

theorem holdRank (j : Fin q.B) (u v : Fin (R q)) :
    Still (C0) (hold q (K:=K) (Shared.unit j u v)) := by
  let r : Pick K (S) := fun z => (if z.2.1 j=v then 1 else 0,(z.1,Shared.update z.2.1 j u,z.2.2),0)
  have eq : hold q (Shared.unit j u v) = jump r := by
    apply Op.point
    intro x z
    simp only [hold,Shared.unit,jump,r,Nat.xor_zero]
    split <;>simp only [zero_mul,one_mul]
  rw [eq];exact .read _ (fun _ _ => Nat.le_refl _)

def holdKey (t : Nat) (x : KeySpace.A K w) :=
  hold q (widen (bankAt t x))
theorem holdMul (t : Nat) (x y : KeySpace.A K w) :
    holdKey q t (x*y)=holdKey q t x * holdKey q t y := by
  unfold holdKey
  rw [←bankMul];rfl
theorem holdBuilt (t : Nat) {a : KeySpace.A K w} {i : Nat} (h : KeySpace.Built i a) :
    Still (C0) (holdKey q t a) := by
  induction h with
  | zero =>
    rw [show holdKey q t (0 : KeySpace.A K w) = 0 by apply Op.point;intros;simp only [holdKey,hold,widen,bankAt,Op.zero_apply]]
    exact zeros
  | add _ _ u v => exact .add u v
  | mul _ _ u v => rw [holdMul];exact .mul u v
  | leaf m d c =>
    let r : Pick K (S) := fun z =>
      let v := z.2.2 t
      (c (v i).val, (z.1,z.2.1,KeySpace.Contact.replace z.2.2 t (KeySpace.bump v i m)),d (v i).val)
    exact .read r (fun _ _ => Nat.le_refl _)

theorem holdLocal (t : Nat) {a : KeySpace.A K w} (h : KeySpace.Contact.Local a) :
    Still (C0) (holdKey q t a) := by
  induction h with
  | single s => exact holdBuilt q t s
  | mul _ _ u v => rw [holdMul];exact .mul u v
  | @neg a _ u =>
    have e : holdKey q t (-a)=0-holdKey q t a := by
      rw [Ring.sub_eq_add_neg,AddCommMonoid.zero_add];rfl
    rw [e];exact .sub zeros u
#print axioms holdLocal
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
theorem registerWrite (z : Space (S)) (u : Adr) :
    (fun j => z.1.2.2.1 j/2^v.bits*2^v.bits +
      (edit i (fun k => Packet.low v.bits (z.1.2.2.1 k)) u j).val) =
      v.slotReg i z.1.2.2.1 u := by
  funext j;unfold edit slotReg;split
  · rfl
  · exact Nat.div_add_mod' ..

def actionIn (x : Op K (Adr × Bank q w)) :=
  v.installed q (atSite i (v.shuffle q (Contact.spectator x)))

theorem rankIn (x : Endo K q w) : v.actionIn q i (v.moveRank q x) = hold q x := by
  apply Op.point;intro f z
  have e : (fun j => z.1.2.2.1 j/2^v.bits*2^v.bits +
    (Packet.low v.bits (z.1.2.2.1 j)).val)=z.1.2.2.1 := funext fun _ => Nat.div_add_mod' ..
  simp only [actionIn,installed,worldOp,worldRead,worldWrite,packW,unpackW,atSite,
    shuffle,Contact.spectator,moveRank,pull,id_eq,Concurrent.current,Function.comp_def,hold,e]

theorem activeCase (t : Fin (Shared.ticks q)) (r : Trailer q) (e : v.Incidence)
    (a : v.cells.Ids) (eq : e.weight=.first a) :
    (∀ u, ((V0) t r e u).f=0) ∨ (∀ u, ((V0) t r e u).f=Op.scalar ((v.fetch a).weight u)) := by
  by_cases l : allowed q t r=true
  · by_cases o : alignedDigit q.b i r=true
    · simp only [paddedGate,inputGate,l,o,ite_true,frontKey,eq]
      generalize readData q t r = y
      rcases y with ⟨_|k,_|b⟩
      · left;intro;rfl
      · have zero : (Op.scalar (0:K) : KeySpace.A K w) = 0 := by
          apply Op.point;intros;simp only [Op.scalar_apply,zero_mul,Op.zero_apply]
        simp only [atVisible,now,calls,Bool.false_eq_true,ite_false,Ghost.merge,Line.stage,
          Piece.direct,Line.quiet,localLine,Event.inside,Contact.beta,zero,mul_zero,add_zero]
        split
        · right;intro;rfl
        · left;intro;rfl
      · left;intro;rfl
      · left;intro;rfl
    · left;intro u;simp only [paddedGate,inputGate,l,ite_true,ite_eq_right o,nullPiece]
  · left;intro u;simp only [paddedGate,ite_eq_right l,nullPiece]
#print axioms activeCase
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
variable (t : Fin (Shared.ticks q)) (r : Trailer q) (e : v.Incidence)
local notation "X0" => v.actionIn q i (v.moveKeys q (v.realTick q (V0) t r e))
theorem firstCase (a : v.cells.Ids) (eq : e.weight=.first a) :
    (X0)=0 ∨ (X0)=v.packetOp a i := by
  rcases v.activeCase q fit i t r e a eq with dead|live
  · left;apply Op.point;intros
    simp only [actionIn,installed,worldOp,worldRead,unpackW,atSite,shuffle,Contact.spectator,
      moveKeys,realTick,pull,dead,bankAt,Op.zero_apply]
  · right;apply Op.point;intro f z
    have same (b : AllKeys w) : KeySpace.Contact.replace b t (b t)=b := by
      funext j;unfold KeySpace.Contact.replace;split <;> grind
    simp only [actionIn,installed,worldOp,worldRead,worldWrite,packW,unpackW,atSite,shuffle,
      Contact.spectator,moveKeys,realTick,pull,live,bankAt,Op.scalar_apply,Function.comp_def,
      packetOp,eq,lowAt,shiftAt,same,v.registerWrite q i z]
    rfl

theorem constantCase (l : ∀ a, e.weight≠.first a) :
    (X0)=holdKey q t ((V0) t r e (Packet.low v.bits 0)).f := by
  have same (u : Adr) : ((V0) t r e u).f=((V0) t r e (Packet.low v.bits 0)).f := by
    unfold paddedGate inputGate frontKey
    split
    · split
      · cases j : e.weight with
        | first a => exact False.elim (l _ j)
        | _ => rfl
      · rfl
    · rfl
  have back (u : Adr) : v.backOne e.weight u=u := by
    cases j : e.weight with
    | first a => exact False.elim (l _ j)
    | _ => simp only [backOne,Event.inside,constantPacket,Nat.xor_zero,Packet.low_val]
  apply Op.point;intro f z
  have g : (fun j => z.1.2.2.1 j/2^v.bits*2^v.bits +
    (Packet.low v.bits (z.1.2.2.1 j)).val)=z.1.2.2.1 := funext fun _ => Nat.div_add_mod' ..
  simp only [actionIn,installed,worldOp,worldRead,worldWrite,packW,unpackW,atSite,shuffle,
    Contact.spectator,moveKeys,realTick,pull,back,Concurrent.current,Function.comp_def,
    holdKey,hold,widen,g,same]

theorem tickQuiet : (Q0) (X0) 0 := by
  by_cases j : ∃ a, e.weight=.first a
  · obtain ⟨a,eq⟩ := j
    rcases v.firstCase q fit i t r e a eq with zero|hit
    · rw [zero];exact zeros.quiet _ _ _ _ _ (v.slotShift q fit)
    · rw [hit];exact v.packetQuiet _ a i q low h n _
  · rw [v.constantCase q fit i t r e (fun a h => j ⟨a,h⟩)]
    exact (holdLocal q t ((V0) t r e (Packet.low v.bits 0)).lf).quiet _ _ _ _ _ (v.slotShift q fit)
#print axioms tickQuiet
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
local notation "A0" => Graph.Signed.A K (Adr × Bank q w)
local notation "N0" => V (pool q)
def seated (x : A0) := v.installed q (atSite i (v.shuffle q x))
theorem seatedMul (x y : A0) : v.seated q i (x*y) = v.seated q i x * v.seated q i y := by
  have m : v.shuffle q (x*y) = v.shuffle q x*v.shuffle q y := rfl
  rw [seated,m,siteMul,installMul];rfl
theorem seatedSum {T : Type} (l : List T) (u : T → A0) :
    v.seated q i (Paths.total u l) = Threshold.sum l (fun z => v.seated q i (u z)) := by
  induction l with
  | nil =>
    apply Op.point;intros
    simp only [Paths.total,Threshold.sum,seated,installed,worldOp,atSite,shuffle,Op.zero_apply]
  | cons z l ih => rw [Paths.total,Threshold.sum,←ih];rfl
theorem seatedMark (u : N0) : v.seated q (w:=w) i (g u)=marker K (S) u := by
  apply Op.point;intro f z
  have a : (fun j => z.1.2.2.1 j/2^v.bits*2^v.bits +
    (Packet.low v.bits (z.1.2.2.1 j)).val)=z.1.2.2.1 := funext fun _ => Nat.div_add_mod' ..
  rw [markerActs]
  simp only [seated,installed,worldOp,worldRead,worldWrite,packW,unpackW,atSite,
    shuffle,g,Concurrent.current,Function.comp_def,a]
theorem seatedSign (u : N0) :
    v.seated q (w:=w) i (Graph.Signed.a .forward u)=Family.sign K (S) u.1 := by
  apply Op.point;intro f z
  have a : (fun j => z.1.2.2.1 j/2^v.bits*2^v.bits +
    (Packet.low v.bits (z.1.2.2.1 j)).val)=z.1.2.2.1 := funext fun _ => Nat.div_add_mod' ..
  simp only [seated,installed,worldOp,worldRead,worldWrite,packW,unpackW,atSite,Family.sign,
    shuffle,Graph.Signed.a,Concurrent.current,Function.comp_def,a]
theorem seatedEnd (u : N0) :
    v.seated q (w:=w) i (Graph.Signed.b .forward u)=Family.finish K (S) u.1 := by
  apply Op.point;intro f z
  have a : (fun j => z.1.2.2.1 j/2^v.bits*2^v.bits +
    (Packet.low v.bits (z.1.2.2.1 j)).val)=z.1.2.2.1 := funext fun _ => Nat.div_add_mod' ..
  simp only [seated,installed,worldOp,worldRead,worldWrite,packW,unpackW,atSite,Family.finish,
    shuffle,Graph.Signed.b,Concurrent.current,Function.comp_def,a,bundle,dropPage,Graph.Signed.index]
  split
  · next live =>
    have e : Bits.flip z.1.2.1 u.1=(fun j=> if j=u.1 then false else z.1.2.1 j) := by
      funext k;unfold Bits.flip;split
      · next h => rw [h,live];rfl
      · rfl
    rw [e]
  · rfl
theorem stillMark (u : N0) : (Q0) (marker K (S) u) 0 :=
  (markerStill u (fun _ _ => rfl)).quiet _ _ _ _ _ (v.slotShift q fit)
#print axioms seatedEnd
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
theorem quietList {T : Type} (l : List T) (u : T → ProgramOp K (S)) (r : Nat)
    (ok : ∀ t ∈ l, (Q0) (u t) r) : (Q0) (Threshold.sum l u) r := by
  induction l with
  | nil =>
    exact ⟨(frontZero (f:=(F0)) (q:=q) (low:=low) (h:=h) (j:=n) (r:=r) (c:=(C0))).1,
      by rw [Threshold.sum,mul_zero,zero_mul]⟩
  | cons z l ih =>
    have x := ok z (by simp)
    have y := ih (fun t e => ok t (by simp [e]))
    rw [Threshold.sum]
    exact ⟨⟨combine x.1.label y.1.label,combine x.1.grade y.1.grade,combine x.1.pages y.1.pages⟩,
      by rw [left_distrib,right_distrib,x.2,y.2]⟩
theorem frontList {T : Type} (l : List T) (u : T → ProgramOp K (S)) (r : Nat)
    (ok : ∀ t ∈ l, (Fr) (u t) r) : (Fr) (Threshold.sum l u) r := by
  induction l with
  | nil => exact frontZero
  | cons z l ih => exact (ok z (by simp)).add (ih (fun t e => ok t (by simp [e])))

theorem packetLink (k : Nat) (hk : k<count q) :
    (Q0) (v.installed q ((v.frontArm q a fit cut d i).edge k)) 0 := by
  rw [v.frontShape]
  change (Q0) (v.seated q i (Paths.total (Paths.linkOp g) ((G) k))) 0
  rw [seatedSum]
  apply v.quietList
  intro e he
  obtain ⟨_,_,_,x,hx,eq⟩ := v.realShape q a cut d i (v.paddedGate q fit i) k hk e he
  rw [Paths.linkOp,Paths.pair,eq,seatedMul,seatedMul,seatedMark,seatedMark]
  refine ((v.stillMark q fit low h n _).mul (v.stillMark q fit low h n _)).mul ?_
  change (Q0) (v.actionIn q i x) 0
  cases hx with
  | rank =>
    rw [v.rankIn]
    exact (holdRank ..).quiet _ _ _ _ _ (v.slotShift q fit)
  | key => exact v.tickQuiet q fit i low h n _ _ _

theorem packetStart :
    (Fr) (v.installed q (v.frontArm q a fit cut d i).first) 0 := by
  rw [v.frontShape]
  change (Fr) (v.seated q i (Paths.M g (Graph.Signed.a .forward) (I))) 0
  rw [Paths.M,seatedSum]
  apply v.frontList
  intro u hu
  obtain rfl := List.mem_singleton.mp hu
  simp only [Paths.startOp,Paths.carrier,openPrivate,mul_one,seatedMul,seatedMark,seatedSign]
  exact (frontStart _ _ _ _ _ _).left (v.stillMark q fit low h n _)

theorem packetFinish (p : Path) (hp : p ∈ Stationary.leaves [] h) :
    (Q0) (v.installed q (v.frontArm q a fit cut d (Raw.number p)).last) 1 := by
  let i := Raw.number p
  rw [v.frontShape]
  change (Q0) (v.seated q i (Paths.J g (Graph.Signed.b .forward)
    (List.map (v.privateEnd q (w:=w) d) (allOut q i)))) 1
  rw [Paths.J,seatedSum]
  apply v.quietList
  intro u hu
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
  obtain ⟨_,_,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨_,_,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨_,_,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
  simp only [Paths.endOp,privateEnd,mul_one,seatedMul,seatedMark,seatedEnd]
  exact (quietEnd _ _ _ _ _ p hp).mul (v.stillMark q fit low h n _)
#print axioms packetLink
#print axioms packetFinish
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
theorem installScalar (x : K) :
    v.installed q (w:=w) (Op.scalar x) = Op.scalar x := by
  apply Op.point
  intro f z
  simp only [installed,worldOp,Op.scalar_apply,Function.comp_def]
  exact congrArg (fun y => x*f y) (v.worldReadBack z)

theorem installEntry (r : Concurrent.Arm (Op K (W))) (u j t : Nat) :
    v.installed q (r.out u j t)=(r.map (v.installed q)).out u j t := by
  have z : v.installed q (w:=w) 0 = 0 := by
    apply Op.point;intros;simp only [installed,worldOp,Op.zero_apply]
  have sub (x y : Op K (W)) : v.installed q (x-y)=v.installed q x-v.installed q y := rfl
  have plus (x y : Op K (W)) : v.installed q (x+y)=v.installed q x+v.installed q y := rfl
  have seq (d k : Nat) :
      v.installed q (levels r.first r.edge d k) =
        levels (v.installed q r.first) (fun i => v.installed q (r.edge i)) d k := by
    induction d generalizing k with
    | zero => simp only [levels];split <;>first | exact z | rfl
    | succ d ih =>
      simp only [levels]
      induction k with
      | zero => exact ih 0
      | succ k r => rw [Graph.sweep,Graph.sweep,sub,plus,installMul,installMul,ih,ih,r]
  simp only [Concurrent.Arm.out,Concurrent.Arm.map,Slices.entry,mul_one]
  split
  · exact z
  · rw [ad,ad,sub,installMul,installMul,seq]

local notation "FA" => v.frontAll q a fit cut d (homeList h)
theorem mixedFront (j t : Nat) :
    (Fr) (v.installed q ((FA).out (count q) j t)) 1 := by
  rw [installEntry]
  apply forwardCoefficients
  · simp only [frontAll,Concurrent.combined,Concurrent.Arm.map,v.installSum]
    exact v.frontList _ _ _ _ _ _ _ _ (fun i _ => v.packetStart q fit i low h n a cut d)
  · simp only [frontAll,Concurrent.combined,Concurrent.Arm.map,v.installSum]
    apply v.quietList
    intro i hi
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
    exact v.packetFinish q fit low h n a cut d p hp
  · intro k hk
    simp only [frontAll,Concurrent.combined,Concurrent.Arm.map,v.installSum]
    apply v.quietList
    exact fun i _ => v.packetLink q fit i low h n a cut d k hk
  · exact oneStill.quiet _ _ _ _ _ (v.slotShift q fit)
#print axioms mixedFront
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
local notation "N0" => V (pool q)
local notation "A0" => Graph.Signed.A K (Bank q w)
def fixedOp (x : A0) := v.installed q (v.rearLift q x)
theorem fixedMul (x y : A0) : v.fixedOp q (x*y)=v.fixedOp q x*v.fixedOp q y := by
  have m : v.fixedBank q (x*y)=v.fixedBank q x*v.fixedBank q y := rfl
  simp only [fixedOp,rearLift,m,siteMul,v.installMul]
theorem fixedSumOps {T : Type} (l : List T) (u : T → A0) :
    v.fixedOp q (Paths.total u l)=Threshold.sum l (fun z => v.fixedOp q (u z)) := by
  induction l with
  | nil =>
    apply Op.point;intros
    simp only [Paths.total,Threshold.sum,fixedOp,installed,worldOp,rearLift,atSite,
      fixedBank,pull,Op.zero_apply]
  | cons z l ih => rw [Paths.total,Threshold.sum,←ih];rfl
theorem stillList {T : Type} (l : List T) (u : T → ProgramOp K (S))
    (p : ∀ z ∈ l, Still (C0) (u z)) : Still (C0) (Threshold.sum l u) := by
  induction l with
  | nil => exact zeros
  | cons z l ih => exact (p z (by simp)).add (ih (fun k e => p k (by simp [e])))

theorem fixedHold (x : Endo K q w) : v.fixedOp q (Contact.spectator x) = hold q x :=
  v.rankIn q 0 x

theorem fixedMark (u : N0) : Still (C0) (v.fixedOp q (K:=K) (g u)) := by
  have e : v.fixedOp q (w:=w) (g u)=marker K (S) u := v.seatedMark q 0 u
  rw [e]
  exact markerStill u (fun _ _ => rfl)

theorem fixedDec (u : N0) : Still (C0) (v.fixedOp q (Graph.Signed.b .decoder u)) := by
  have r : v.fixedOp q (w:=w) (Graph.Signed.b .decoder u)=jump (K:=K) (fun z =>
      (twist (Bits.beforeBit (z.1 u.1) (pool q)) 1,z,0)) := by
    apply Op.point;intro f z
    have a : (fun j => z.1.2.2.1 j/2^v.bits*2^v.bits +
      (Packet.low v.bits (z.1.2.2.1 j)).val)=z.1.2.2.1 := funext fun _ => Nat.div_add_mod' ..
    simp only [fixedOp,rearLift,fixedBank,installed,worldOp,worldRead,worldWrite,packW,unpackW,
      atSite,pull,id_eq,Graph.Signed.b,Concurrent.current,Function.comp_def,a,jump,Nat.xor_zero]
    unfold twist;split <;>simp only [Ring.neg_mul,one_mul]
  rw [r];exact .read _ (fun _ _ => Nat.le_refl _)
theorem fixedLegal {x : Endo K q w} {k : Nat} (p : Legal q k x) : Still (C0) (v.fixedOp q (Contact.spectator x)) := by
  rw [v.fixedHold]
  cases p with
  | rank => exact holdRank ..
  | key _ _ ok => exact holdLocal _ _ ok
#print axioms fixedDec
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
variable (d : Capped q.D (4*q.b+1)) (hs : List Nat)
local notation "Y0" => Op K (Adr × Index (Bank q w))
local notation "B0" => v.rearAll q fit d hs
local notation "F" => fun x : Y0 => v.installed q (atSite 0 x)
theorem rearBegin : Still (C0) ((F) (B0).first) := by
  simp only [rearAll,Concurrent.combined,siteSum,installSum]
  apply stillList
  intro i _
  rw [v.rearShape]
  simp only [Paths.M,Paths.total,List.map_cons,List.map_nil,Paths.startOp,Paths.carrier,
    Shared.pin,mul_one,add_zero]
  have id : ∀ u : V (pool q), Graph.Signed.a .decoder u=(1 : Graph.Signed.A K (Bank q w)) :=
    fun _ => Op.point fun _ _ => (Op.one_apply ..).symm
  rw [id,mul_one]
  exact v.fixedMark q _

theorem rearFinal : Still (C0) ((F) (B0).last) := by
  simp only [rearAll,Concurrent.combined,siteSum,installSum]
  apply stillList
  intro i _
  rw [v.rearShape]
  change Still (C0) (v.fixedOp q (Paths.J g (Graph.Signed.b .decoder)
    ((rearOut q i).map (Shared.pin d (count q)))))
  rw [Paths.J,v.fixedSumOps]
  apply stillList
  intro z hz
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
  simp only [Paths.endOp,Shared.pin,mul_one,v.fixedMul]
  exact (v.fixedDec q _).mul (v.fixedMark q _)

theorem rearLink (k : Nat) : Still (C0) ((F) ((B0).edge k)) := by
  simp only [rearAll,Concurrent.combined,siteSum,installSum]
  apply stillList
  intro i _
  rw [v.rearShape]
  change Still (C0) (v.fixedOp q (Paths.total (Paths.linkOp g)
    ((allBack q i (v.outputGate q fit i) k).map (arc d k))))
  rw [v.fixedSumOps]
  apply stillList
  intro z hz
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp hz
  simp only [Paths.linkOp,Paths.pair,v.fixedMul]
  exact ((v.fixedMark q _).mul (v.fixedMark q _)).mul (v.fixedLegal q r.ok)

theorem mixedRear (j t : Nat) :
    Still (C0) (v.installed q (((B0).map (atSite 0)).out (count q) j t)) := by
  rw [installEntry]
  exact returnCoefficients _ (v.rearBegin q fit d hs) (v.rearFinal q fit d hs)
    (fun k _ => v.rearLink q fit d hs k) oneStill _ _
#print axioms mixedRear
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
variable (d : Capped q.D (4*q.b+1)) (hs : List Nat) (z : Deck q)
local notation "L" => fun x : All K w => hold q (widen x)
theorem stillScale : Still (C0) ((L) (z.scale (All K w))) := by
  have z0 : (L) 0 = 0 := by apply Op.point;intros;simp only [hold,widen,Op.zero_apply]
  have o : (L) 1=1 := by apply Op.point;intros;simp only [hold,widen,Op.one_apply]
  have neg {x : All K w} (e : Still (C0) ((L) x)) : Still (C0) ((L) (-x)) := by
    have u : (L) (-x)=0-(L) x := by rw [Ring.sub_eq_add_neg,AddCommMonoid.zero_add];rfl
    rw [u]; exact .sub zeros e
  have sq (t n : Nat) : Still (C0) ((L) (Threshold.u (All K w) t n)) := by
    induction t generalizing n with
    | zero => cases n <;>simp only [Threshold.u,z0,o] <;>first | exact oneStill | exact zeros
    | succ t ih =>
      induction n with
      | zero => rw [Threshold.u,z0];exact zeros
      | succ n r => rw [Threshold.u];exact .sub (ih n) r
  have pay (t : Nat) (ns : List Nat) : Still (C0) ((L) (invoice (All K w) t ns)) := by
    induction ns with
    | nil => rw [invoice,o];exact oneStill
    | cons n ns ih => rw [invoice];split
                      · exact ih
                      · exact (sq t n).mul ih
  unfold Deck.scale;dsimp only;split
  · change Still (C0) ((L) 1);rw [o];exact oneStill
  · exact neg ((pay ..).mul (sq ..))

theorem middleAction :
    Still (C0) (v.fixedOp q (v.atMiddle q (fun _ => 0) fit d i z)) := by
  unfold atMiddle
  dsimp only
  rw [fixedMul,fixedHold]
  have m (x y : All K w) : hold q (widen (x*y))=(L) x*(L) y := rfl
  rw [m]
  refine (v.fixedDec q _).mul ((stillScale (K:=K) (w:=w) q z).mul ?_)
  unfold perBlock
  let r := rebook q (bookOf q (K:=K) (w:=w) i z (fun _ => 0)) (v.decoderJob q fit i)
  have p (k : Nat) : Still (C0) ((L) (Shared.product (fun t => bankAt t (r.piece t).m) k)) := by
    induction k with
    | zero =>
      rw [Shared.product,show (L) 1=1 by apply Op.point;intros;simp only [hold,widen,Op.one_apply]]
      exact oneStill
    | succ k ih =>
      rw [Shared.product];split
      · exact (holdLocal q _ (r.piece _).lm).mul ih
      · exact ih
  exact p _
#print axioms middleAction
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
variable (d : Capped q.D (4*q.b+1)) (hs : List Nat) (z : Deck q)
local notation "Y0" => Op K (Adr × Index (Bank q w))
local notation "V1" => atSite 0 (Threshold.sum (candidates q) (v.bypassFor (w:=w) q))
local notation "R1" => atSite 0 (Threshold.sum (candidates q) (v.middleFor q fit d hs))
theorem selectorStill : Still (C0) (v.installed q (atSite 0 (v.selector (w:=w) q z))) := by
  change Still (C0) (v.fixedOp q (Contact.spectator (frontPart z.chosen q.B)))
  rw [fixedHold]
  let r : Pick K (S) := fun y =>
    (if ∀ j : Fin q.B, j.val<q.B → y.2.1 j=z.chosen j then 1 else 0,y,0)
  have eq : hold q (frontPart z.chosen q.B) = jump r := by
    apply Op.point;intro x y
    simp only [hold,frontPart,shutter,jump,r,Nat.xor_zero]
    split <;>simp only [one_mul,zero_mul]
  rw [eq];exact .read _ (fun _ _ => Nat.le_refl _)
theorem inactiveStill : Still (C0) (v.installed q (atSite 0 (0 : Y0))) := by
  rw [siteNull,show v.installed q (w:=w) 0 = 0 by
      apply Op.point;intros;simp only [installed,worldOp,Op.zero_apply]]
  exact zeros
theorem bypassStill : Still (C0) (v.installed q (V1)) := by
  rw [siteSum,installSum]
  apply stillList
  intro y _
  unfold bypassFor
  split
  · exact v.selectorStill q y
  · exact v.inactiveStill q
theorem middleStill : Still (C0) (v.installed q (R1)) := by
  rw [siteSum,installSum]
  apply stillList
  intro y _
  unfold middleFor
  split
  · exact v.inactiveStill q
  split
  · rw [grouped,siteSum,installSum]
    apply stillList
    intro k _
    split
    · unfold ownerBlock;split
      · rw [siteMul,installMul]
        exact (v.selectorStill q y).mul (v.middleAction q fit k d y)
      · exact v.inactiveStill q
    · exact v.inactiveStill q
  · exact v.inactiveStill q
#print axioms middleStill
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
theorem scalarStill (k : K) : Still (C0) (Op.scalar k) := by
  let r : Pick K (S) := fun z => (k,z,0)
  have eq : Op.scalar k = jump r := by
    apply Op.point;intros;simp only [jump,r,Op.scalar_apply,Nat.xor_zero]
  rw [eq]; exact .read _ (fun _ _ => Nat.le_refl _)
theorem normalStill {x : Op K (W)} (p : Still (C0) (v.installed q x)) (m : Nat) :
    Still (C0) (v.installed q (Paths.normalize (Op.scalar v.half) m x)) := by
  induction m generalizing x with
  | zero => exact p
  | succ m ih =>
    rw [Paths.normalize]
    apply ih
    rw [v.installMul,v.installScalar]
    exact (scalarStill q _).mul p
theorem normalFront {x : Op K (W)} (p : (Fr) (v.installed q x) 1) (m : Nat) :
    (Fr) (v.installed q (Paths.normalize (Op.scalar v.half) m x)) 1 := by
  induction m generalizing x with
  | zero => exact p
  | succ m ih =>
    rw [Paths.normalize]
    apply ih
    rw [v.installMul,v.installScalar]
    exact p.left ((scalarStill q _).quiet _ _ _ _ _ (v.slotShift q fit))

variable (j t l k : Nat)
def allMass :=
  ((V1) + (Norm) ((B1).out (count q) l k) * (R1)) * (Norm) ((F1).out (count q) j t)
theorem massFront :
    (Fr) (v.installed q (v.allMass q fit h a cut d j t l k)) 1 := by
  rw [allMass,v.installMul,show ∀ x y : Op K (W), v.installed q (x+y) = v.installed q x+v.installed q y from fun _ _ => rfl,
    v.installMul]
  exact (v.normalFront q fit low h n (v.mixedFront q fit low h n a cut d j t) _).left
    (((v.bypassStill q).add ((v.normalStill q (v.mixedRear q fit d (homeList h) l k) _).mul
      (v.middleStill q fit d (homeList h)))).quiet _ _ _ _ _ (v.slotShift q fit))
theorem mixedSecond :
    let D := pageSum ((F0).list q low h n)
    let X := v.installed q (v.allMass q fit h a cut d j t l k)
    delta D (delta D X) = 0 :=
  Framed.second _ _ _ _ _ (v.massFront q fit low h n a cut d j t l k).2
#print axioms mixedSecond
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

def ranked (k : Nat) :=
  ∀ r : Ranks q, v.keyFamily q bH f r (G0)
    (fun l n i => src l n (((RR).rank r).val*(V0)+i)) k

theorem rankedCopies (box : Port.Box K (2*g0) (V0) g0) (F : Nat → (X) → K)
    (init : v.ranked q bH j f src low rad (2*g0))
    (doOne : ∀ r y, v.keyFamily q bH f r (G0) y (2*g0) →
      v.keyFamily q bH F r (G0) (box.eval s.c y) (2*g0)) :
    v.ranked q bH j F ((box.across (Codec.pos (RR))).eval s.c src) low rad (2*g0) := by
  intro r
  let y : Port.Bank K := fun l n i => src l n (((RR).rank r).val*(V0)+i)
  have u := doOne r y (init r)
  intro p hp x ok live l n hn
  have bound := Port.below ((All).rank p).isLt (Route.below (AL) ok live)
  exact (box.acrossEval (Codec.pos (RR)) s.c y src _ ((RR).rank r).isLt
    (fun _ _ _ _ => rfl) l n _ bound).trans (u p hp x ok live l n hn)

def frontSum := Threshold.sum (hs) (fun i => atSite i (v.forwardArcs q a fit cut d i (Shared.tick q t)))

theorem rankedForward (hb : 0<bH) (hd : rad=0 ∨ 2≤rad)
    (hc : s.c=v.half) (r : v.ranked q bH j f src low rad (2*g0)) :
    v.ranked q bH j (fun l => (v.frontSum q a fit cut d t bH).app ((AF) l))
      ((Fo).eval s.c src) low rad (2*g0) :=
  v.rankedCopies q bH j s f src low rad (FT) _ r fun b y =>
    v.frontTickRead q a fit cut d t bH j room useRow z s f b y low rad hb hd hc

theorem rankedReturn (hc : s.c=v.half)
    (r : v.ranked q bH j f src low rad (2*g0)) :
    v.ranked q bH j (fun l => (v.fullReturn q fit d t (hs)).app (f l))
      ((Ba).eval s.c src) low rad (2*g0) :=
  v.rankedCopies q bH j s f src low rad (BT) _ r fun b y =>
    v.backTickRead q fit d t bH j room useRow z s f b y low rad hc
#print axioms rankedForward
#print axioms rankedReturn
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

def rawMoving := Port.bill (Port.scans 1) ((A0).charge s (R0))
def recordCalls := tails q * ((v.linksAt q a t).filter (fun e => calls e.weight)).length
def resident := (Whole)
local notation "E1" => effort (2^bH) 136 (138*v.recordCalls q a t)
local notation "E2" => effort (2^bH) 16 (18*tails q)
theorem recordBill (J : Nat) (rate : Nat → Nat) :
    (Fo).fee + (Ba).fee ≤
      ((R q)^q.B*(All).size) * v.rawMoving q a fit cut d t bH j s low rad +
        (17+(E1)+(E2))*(Whole) ∧
    (Fo).cost J rate + (Ba).cost J rate = 304*(J*(Whole)*rate w) := by
  have u := v.tickPrice q a fit cut d t bH j room useRow z s low rad J rate
  have r := v.tickBackPrice q d t bH j room useRow z s low rad J rate
  have both := v.tickInvoice q a fit cut d t bH j room useRow z s low rad J rate
  have p := (FT).acrossFee (RR).pos J rate
  have s' := (BT).acrossFee (RR).pos J rate
  rw [p.1,p.2,s'.1,s'.2,←Nat.mul_add,←Nat.mul_add,both]
  constructor
  · refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add u.1 r.1)) ?_
    rw [rankVolume]
    unfold recordCalls rawMoving
    exact Nat.le_of_eq (by grind)
  · ac_rfl
#print axioms recordBill
end EntryClock.Instance

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed PhaseClock Program Shared Port.Box
variable {K : Type} [CommRing K] {X : Type} {m g k : Nat}
variable (xs : List X) (F : X → Port.Box.Term K k m g)

theorem sumAction (c : K) (src : Port.Bank K) (h n i : Nat) (hi : i<m) (f : X → K)
    (ok : ∀ x ∈ xs, (F x).1.weight i * (F x).2.eval c src h n ((F x).1.rank i) = f x) :
    (mix (xs.map F)).eval c src h n i = Threshold.sum xs f := by
  rw [mix_eval _ _ _ _ _ _ hi]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,weighted,ok x (by simp),ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))]
    rfl

omit [CommRing K] in
theorem sumFee (hm : 0<m) (J : Nat) (rate : Nat → Nat) (u : Nat)
    (ok : ∀ x ∈ xs, (F x).2.fee = u*m ∧ (F x).2.cost J rate=0) :
    (mix (xs.map F)).fee = (1+xs.length*(1+u))*m ∧ (mix (xs.map F)).cost J rate=0 := by
  have e : expense (xs.map F)=xs.length*(u*m) ∧
      ((xs.map F).map (fun x => x.2.cost J rate)).sum=0 := by
    induction xs with
    | nil => simp [expense]
    | cons x xs ih =>
      have hy := ok x (by simp)
      have it := ih (fun y h => ok y (List.mem_cons_of_mem _ h))
      rw [List.map_cons,expense,hy.1,it.1,List.map_cons,List.sum_cons,hy.2,it.2]
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul,Nat.zero_add,Nat.add_comm,and_self]
  rw [mix_fee _ hm,mix_cost _ _ _ hm,e.1,e.2,List.length_map]
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,and_true]
  ac_rfl
#print axioms sumFee
#print axioms sumAction
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Graph.Signed PhaseClock Shared
structure Letter (q : PhaseClock.Plan) where
  pin : V (pool q)
  pair : Option (Fin (R q) × Fin (R q))
end EntryClock.Instance.Stamp
namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w : Nat}
   (bH : Nat) (U : Route.Set) (a : Codec (Ranks q))
   (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) U)
   (ready : ∀ r, a.ok r) (neutral : Sheet.neutral U)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "A" => retain (AL) U nz
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Grid" => Codec.pair a (Codec.pair (All) (A))
local notation "X" => Ranks q × AllKeys w × Control
local notation "T" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
variable {k g0 : Nat} (c : K) (src : Port.Bank K) (j : Fin q.B) (e : Letter q)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)

def before (y : X) : X :=
  (match e.pair with
   | none => y.1
   | some r => Shared.update y.1 j r.1,
   y.2.1,Graph.Signed.mark e.pin y.2.2.1,y.2.2.2)
def weight (K : Type) [CommRing K] (y : X) : K :=
  let s : K := twist (Bits.beforeBit (y.2.2.1 e.pin.1) e.pin.2.val) 1
  match e.pair with
  | none => s
  | some r => if y.1 j=r.2 then s else 0

def feed : Port.Box.Feed K (Grid).size where
  weight i := weight q j e K ((Grid).read i)
  rank i := ((Grid).rank (before q j e ((Grid).read i))).val
  safe _ _ := ((Grid).rank _).isLt

def point (v : Instance K) (y : X) (n : Nat) : (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w) :=
  LocalStep.cell y.2.2 y.1 y.2.1 n

def matchesAt (k : Nat) := ∀ y, (Grid).ok y → ∀ l n, n < 2^k →
  src l n ((Grid).rank y).val = f l (point q v y n)

include ready neutral in
theorem inside (he : e.pin.1<2^bH) (y : X) (h : (Grid).ok y) :
    (Grid).ok (before q j e y) :=
  ⟨ready _,h.2.1,⟨Codec.mark_ok e.pin he h.2.2.1.1,h.2.2.1.2⟩,
    (neutral (before q j e y).2.2 y.2.2 rfl).trans h.2.2.2⟩
#print axioms inside
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w : Nat}
   (bH : Nat) (U : Route.Set) (a : Codec (Ranks q))
   (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) U)
   (ready : ∀ r, a.ok r) (neutral : Sheet.neutral U)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "A" => retain (AL) U nz
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Grid" => Codec.pair a (Codec.pair (All) (A))
local notation "X" => Ranks q × AllKeys w × Control
local notation "T" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
variable {k g0 : Nat} (c : K) (src : Port.Bank K) (j : Fin q.B) (e : Letter q)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "Aop" => Graph.Signed.A K (Bank q w)
local notation "H" => matchesAt v q bH U a nz
local notation "M" => Codec.size (Grid)
local notation "FT" => feed (w:=w) v q bH U a nz j

def raw : Aop :=
  match e.pair with
  | none => g e.pin
  | some r => g e.pin * Contact.spectator (Shared.unit j r.1 r.2)

def lift (op : Aop) : Op K (T) :=
  Private.pull id (fun _ => op)

include ready neutral in
theorem action (he : e.pin.1<2^bH) (y : X) (h : (Grid).ok y) (l n : Nat)
    (hn : n<2^k) (r : (H) src f k) :
    ((FT) e).weight ((Grid).rank y).val * src l n (((FT) e).rank ((Grid).rank y).val) =
    (lift v q (raw q j e)).app (f l) (point q v y n) := by
  simp only [feed,(Grid).read_rank y h]
  rw [r _ (inside v q bH U a nz ready neutral j e he y h) l n hn]
  cases e with
  | mk pin pr =>
    cases pr with
    | none => exact sign_one _ _
    | some pr =>
      simp only [raw,weight,before,point,lift,Private.pull,Op.mul_apply,g,Contact.spectator,Shared.unit,
        LocalStep.cell,id_eq]
      split
      · exact sign_one _ _
      · simp only [zero_mul,twist];split <;>grind

variable (es : List (Letter q))
def batch (k g0 : Nat) : Port.Box K k (M) g0 :=
  Port.Box.mix (es.map fun u => (feed (w:=w) v q bH U a nz j u,Port.Box.skip))
#print axioms action
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w : Nat}
   (bH : Nat) (U : Route.Set) (a : Codec (Ranks q))
   (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) U)
   (ready : ∀ r, a.ok r) (neutral : Sheet.neutral U)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "A" => retain (AL) U nz
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Grid" => Codec.pair a (Codec.pair (All) (A))
local notation "X" => Ranks q × AllKeys w × Control
local notation "T" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
variable {k g0 : Nat} (c : K) (src : Port.Bank K) (j : Fin q.B) (e : Letter q)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "Aop" => Graph.Signed.A K (Bank q w)
local notation "H" => matchesAt v q bH U a nz
local notation "M" => Codec.size (Grid)
local notation "FT" => feed (w:=w) v q bH U a nz j
variable (es : List (Letter q))
local notation "BAT" => batch (w:=w) v q bH U a nz j
local notation "FL" => lift (w:=w) v q
local notation "OP" => raw (K:=K) (w:=w) q j
include ready neutral in
theorem batchAction (hs : ∀ e ∈ es,e.pin.1<2^bH) (r : (H) src f k) :
    (H) (((BAT) es k g0).eval c src)
      (fun l => ((FL) (Threshold.sum es (OP))).app (f l)) k := by
  intro y hy l n hn
  change _ = (Threshold.sum es (OP)).app _ _
  rw [Private.sumApp]
  exact sumAction es (fun e => ((FT) e, Port.Box.skip (k:=k) (g:=g0))) c src l n _
    ((Grid).rank y).isLt _ (fun e he => action v q bH U a nz ready neutral src j e f
      (hs e he) y hy l n hn r)
theorem batchFee (J : Nat) (rate : Nat → Nat) :
    ((BAT) es k g0).fee = (1+es.length)*(M) ∧ ((BAT) es k g0).cost J rate = 0 := by
  have u := sumFee es (fun e => ((FT) e,Port.Box.skip (k:=k) (g:=g0))) (Grid).pos J rate 0
     (fun _ _ => ⟨(Nat.zero_mul _).symm,rfl⟩)
  simp only [Nat.add_zero,Nat.mul_one] at u
  exact u
#print axioms batchAction
#print axioms batchFee
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w : Nat}
   (bH : Nat) (U : Route.Set) (a : Codec (Ranks q))
   (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) U)
   (ready : ∀ r, a.ok r) (neutral : Sheet.neutral U)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "A" => retain (AL) U nz
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Grid" => Codec.pair a (Codec.pair (All) (A))
local notation "X" => Ranks q × AllKeys w × Control
local notation "T" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
variable {k g0 : Nat} (c : K) (src : Port.Bank K) (j : Fin q.B) (e : Letter q)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "Aop" => Graph.Signed.A K (Bank q w)
local notation "H" => matchesAt v q bH U a nz
local notation "M" => Codec.size (Grid)
local notation "FT" => feed (w:=w) v q bH U a nz j
variable (es : List (Letter q))
local notation "BAT" => batch (w:=w) v q bH U a nz j
local notation "FL" => lift (w:=w) v q
local notation "OP" => raw (K:=K) (w:=w) q j
abbrev Pass (q : PhaseClock.Plan) := List (Letter q) × List (Letter q)
variable (t : Pass q)
def rows (k g0 : Nat) := ((BAT) t.2 k g0).serial ((BAT) t.1 k g0)
def value : Aop := Threshold.sum t.1 (OP)*Threshold.sum t.2 (OP)
def safe := (∀ e ∈ t.1,e.pin.1<2^bH) ∧ (∀ e ∈ t.2,e.pin.1<2^bH)
local notation "Y" => rows (w:=w) v q bH U a nz j
local notation "V0" => value (K:=K) (w:=w) q j

include ready neutral in
theorem rowAction (ht : safe q bH t) (r : (H) src f k) :
    (H) (((Y) t k g0).eval c src) (fun l => ((FL) ((V0) t)).app (f l)) k := by
  intro y hy l n hn
  rw [rows,Port.Box.serial_eval _ _ _ _ _ _ _ ((Grid).rank y).isLt]
  exact batchAction v q bH U a nz ready neutral c _ j _ t.1 ht.1
    (batchAction v q bH U a nz ready neutral c src j f t.2 ht.2 r) y hy l n hn

theorem rowFee (J : Nat) (rate : Nat → Nat) :
    ((Y) t k g0).fee = (2+(t.1.length+t.2.length))*(M) ∧ ((Y) t k g0).cost J rate = 0 := by
  have e (xs : List (Letter q)) := batchFee (w:=w) (k:=k) (g0:=g0) v q bH U a nz j xs J rate
  rw [rows,Port.Box.serial_fee,Port.Box.serial_cost,(e t.1).1,(e t.1).2,(e t.2).1,(e t.2).2,
    ←Nat.add_mul,show 1+t.2.length+(1+t.1.length)=2+(t.1.length+t.2.length) by omega]
  trivial
#print axioms rowAction
#print axioms rowFee
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w : Nat}
   (bH : Nat) (U : Route.Set) (a : Codec (Ranks q))
   (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) U)
   (ready : ∀ r, a.ok r) (neutral : Sheet.neutral U)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "A" => retain (AL) U nz
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Grid" => Codec.pair a (Codec.pair (All) (A))
local notation "X" => Ranks q × AllKeys w × Control
local notation "T" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
variable {k g0 : Nat} (c : K) (src : Port.Bank K) (j : Fin q.B) (e : Letter q)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "Aop" => Graph.Signed.A K (Bank q w)
local notation "H" => matchesAt v q bH U a nz
local notation "M" => Codec.size (Grid)
local notation "FT" => feed (w:=w) v q bH U a nz j
variable (es : List (Letter q))
local notation "BAT" => batch (w:=w) v q bH U a nz j
local notation "FL" => lift (w:=w) v q
local notation "OP" => raw (K:=K) (w:=w) q j
local notation "Y0" => rows (w:=w) v q bH U a nz j
local notation "V0" => value (K:=K) (w:=w) q j
variable (ts : List (Pass q))
def terms (k g0 : Nat) (t : Pass q) := (Sheet.leftFeed K (M),(Y0) t k g0)
local notation "E" => terms (w:=w) v q bH U a nz j
def run (k g0 : Nat) := Port.Box.mix (ts.map ((E) k g0))
local notation "R0" => run (w:=w) v q bH U a nz j
include ready neutral in
theorem runAction (ht : ∀ t ∈ ts, safe q bH t) (r : (H) src f k) :
    (H) (((R0) ts k g0).eval c src)
      (fun l => ((FL) (Threshold.sum ts (V0))).app (f l)) k := by
  intro y hy l n hn
  change _ = (Threshold.sum ts (V0)).app _ _
  rw [Private.sumApp]
  refine sumAction ts ((E) k g0) c src l n _ ((Grid).rank y).isLt _ ?_
  intro t it
  simp only [terms,Sheet.leftFeed,id_eq,one_mul]
  exact rowAction v q bH U a nz ready neutral c src j f t (ht t it) r y hy l n hn

theorem runPrice (J : Nat) (rate : Nat → Nat) (u : Nat)
   (h : ∀ t ∈ ts,t.1.length+t.2.length=u) :
    ((R0) ts k g0).fee = (1+ts.length*(3+u))*(M) ∧
    ((R0) ts k g0).cost J rate = 0 := by
  rw [show 3+u=1+(2+u) by omega]
  refine sumFee ts ((E) k g0) (Grid).pos J rate (2+u) ?_
  intro t ht
  rw [←h t ht]; exact rowFee v q bH U a nz j t J rate
#print axioms runAction
#print axioms runPrice
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w : Nat}
   (bH : Nat) (U : Route.Set) (a : Codec (Ranks q))
   (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) U)
   (ready : ∀ r, a.ok r) (neutral : Sheet.neutral U)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "A" => retain (AL) U nz
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Grid" => Codec.pair a (Codec.pair (All) (A))
local notation "X" => Ranks q × AllKeys w × Control
local notation "T" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
variable {k g0 : Nat} (c : K) (src : Port.Bank K) (j : Fin q.B) (e : Letter q)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "Aop" => Graph.Signed.A K (Bank q w)
local notation "H" => matchesAt v q bH U a nz
local notation "M" => Codec.size (Grid)
local notation "FT" => feed (w:=w) v q bH U a nz j
variable (es : List (Letter q))
local notation "BAT" => batch (w:=w) v q bH U a nz j
local notation "FL" => lift (w:=w) v q
local notation "OP" => raw (K:=K) (w:=w) q j
open Crop
variable (d : Capped q.D (4*q.b+1)) (i : Nat) (back : Bool)
   (h : Fin (q.B+1)) (u : Fin (C q)) (hs : List Nat)
local notation "V0" => value (K:=K) (w:=w) q j
def assemble (f : Fin (Y q) → Fin (R q) → Letter q) :=
  Shared.spread (Y q) fun y => (List.finRange (R q)).map (f y)
def duo : Pass q :=
  (assemble q (fun y m => ⟨(i,Shared.index q d ((patch q j).val+1) (u,newTail (h,y,m) y m)),
    some (if back then (m,embedRank q y) else (embedRank q y,m))⟩),
   assemble q (fun y m => ⟨(i,Shared.index q d (patch q j) (u,h,y,m)),none⟩))
def cursors : List (Fin (C q)) := if back then [nul q] else List.finRange (C q)
def atHome := Shared.spread (q.B+1) fun l =>
   (cursors q back).map (duo q j d i back l)
def jobs := hs.flatMap (fun i => atHome q j d i back)

theorem assembleLength (f : Fin (Y q) → Fin (R q) → Letter q) :
    (assemble q f).length = Y q*R q := by
  apply spreadLen;intro y;rw [List.length_map,List.length_finRange]
theorem assemblePin (f : Fin (Y q) → Fin (R q) → Letter q)
    (fixed : ∀ y m,(f y m).pin.1=i) (e : Letter q) (h : e ∈ assemble q f) :
    e.pin.1=i := by
  obtain ⟨y,hy⟩ := Shared.every _ _ h
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hy
  exact fixed y m

theorem jobsValid (bound : ∀ i ∈ hs, i<2^bH) (t : Pass q) (ht : t ∈ jobs q j d back hs) :
    safe q bH t ∧ t.1.length + t.2.length = Y q*R q+Y q*R q := by
  obtain ⟨i,hi,t1⟩ := List.mem_flatMap.mp ht
  obtain ⟨l,t2⟩ := Shared.every _ _ t1
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp t2
  constructor
  · constructor <;> intro e h <;>
      exact (assemblePin q i _ (fun _ _ => rfl) e h).symm ▸ (bound i hi)
  simp only [duo,assembleLength]
#print axioms jobsValid
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w : Nat}
   (bH : Nat) (U : Route.Set) (a : Codec (Ranks q))
   (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) U)
   (ready : ∀ r, a.ok r) (neutral : Sheet.neutral U)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "A" => retain (AL) U nz
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Grid" => Codec.pair a (Codec.pair (All) (A))
local notation "X" => Ranks q × AllKeys w × Control
local notation "T" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
variable {k g0 : Nat} (c : K) (src : Port.Bank K) (j : Fin q.B) (e : Letter q)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "Aop" => Graph.Signed.A K (Bank q w)
local notation "H" => matchesAt v q bH U a nz
local notation "M" => Codec.size (Grid)
local notation "FT" => feed (w:=w) v q bH U a nz j
variable (es : List (Letter q))
local notation "BAT" => batch (w:=w) v q bH U a nz j
local notation "FL" => lift (w:=w) v q
local notation "OP" => raw (K:=K) (w:=w) q j
open Crop
variable (d : Capped q.D (4*q.b+1)) (i : Nat) (back : Bool)
   (h : Fin (q.B+1)) (u : Fin (C q)) (hs : List Nat)
local notation "V0" => value (K:=K) (w:=w) q j
theorem ordered :
    Threshold.sum (atHome q j d i false) (V0) =
      Threshold.sum (pairs q d i j) (fun p => Threshold.sum p.1 id * Threshold.sum p.2 id) := by
  simp only [atHome,cursors,Bool.false_eq_true,ite_false,value,duo,assemble,pairs,scan,Shared.spread,
    Threshold.bind_sum,Threshold.mapped,raw,install,release,id]
theorem returning :
    Threshold.sum (atHome q j d i true) (V0) =
      rearScans q d i j := by
  simp only [atHome,cursors,ite_true,value,duo,assemble,rearScans,sigma,Shared.spread,
    Threshold.bind_sum,Threshold.mapped,Threshold.single,raw,undo,release]
theorem jobsLength :
    (jobs q j d back hs).length = hs.length*((q.B+1)*(if back then 1 else C q)) := by
  have ht (i : Nat) : (atHome q j d i back).length = (q.B+1)*(if back then 1 else C q) := by
    apply spreadLen
    intro l
    rw [List.length_map,cursors]
    split <;>simp
  unfold jobs
  induction hs with
  | nil => simp
  | cons i xs ih => rw [List.flatMap_cons,List.length_append,ht,ih,List.length_cons,Nat.succ_mul xs.length,Nat.add_comm]
#print axioms ordered
#print axioms returning
#print axioms jobsLength
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w : Nat}
   (bH : Nat) (U : Route.Set) (a : Codec (Ranks q))
   (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) U)
   (ready : ∀ r, a.ok r) (neutral : Sheet.neutral U)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "A" => retain (AL) U nz
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Grid" => Codec.pair a (Codec.pair (All) (A))
local notation "X" => Ranks q × AllKeys w × Control
local notation "T" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
variable {k g0 : Nat} (c : K) (src : Port.Bank K) (j : Fin q.B) (e : Letter q)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "Aop" => Graph.Signed.A K (Bank q w)
local notation "H" => matchesAt v q bH U a nz
local notation "M" => Codec.size (Grid)
local notation "FT" => feed (w:=w) v q bH U a nz j
variable (es : List (Letter q))
local notation "BAT" => batch (w:=w) v q bH U a nz j
local notation "FL" => lift (w:=w) v q
local notation "OP" => raw (K:=K) (w:=w) q j
open Crop
variable (d : Capped q.D (4*q.b+1)) (i : Nat) (back : Bool)
   (h : Fin (q.B+1)) (u : Fin (C q)) (hs : List Nat)
local notation "V0" => value (K:=K) (w:=w) q j
variable (width : Nat) (fit : w ≤ g0) (cut : v.markers q width ≤ C q)
local notation "Front" => v.privateLinks q width cut d i (v.paddedGate q fit i)
    (everyPatch q (K:=K) (w:=w) i)
local notation "Rear" => allBack q i (v.outputGate q fit i)
local notation "G" => fun k => List.map (arc d k) ((Rear) k)
def target : Op K (T) :=
  if back then (FL) (Xk g (G) (patch q j))
  else atSite i (v.shuffle q (Xk g (Front) (patch q j)))

theorem atTarget :
    (FL) (Threshold.sum (atHome q j d i back) (V0)) =
    target v q j d i back width fit cut := by
  cases back
  · rw [target,ite_eq_right (by decide),ordered,v.incPatch,Private.sitePull]
    rfl
  · rw [target,ite_eq_left rfl,returning,splitBack]

theorem joint :
    (FL) (Threshold.sum (jobs q j d back hs) (V0)) =
    Threshold.sum hs (fun i => target v q j d i back width fit cut) := by
  rw [jobs,Threshold.bind_sum]
  apply Op.point
  intro f z
  rw [Private.sumApp]
  change (Threshold.sum hs (fun i => Threshold.sum (atHome q j d i back) (V0))).app _ _ = _
  rw [Private.sumApp]
  apply Ghost.sameSum
  intro i _
  rw [←atTarget];rfl
#print axioms atTarget
#print axioms joint
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w : Nat}
   (bH : Nat) (U : Route.Set) (a : Codec (Ranks q))
   (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) U)
   (ready : ∀ r, a.ok r) (neutral : Sheet.neutral U)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "A" => retain (AL) U nz
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Grid" => Codec.pair a (Codec.pair (All) (A))
local notation "X" => Ranks q × AllKeys w × Control
local notation "T" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
variable {k g0 : Nat} (c : K) (src : Port.Bank K) (j : Fin q.B) (e : Letter q)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "Aop" => Graph.Signed.A K (Bank q w)
local notation "H" => matchesAt v q bH U a nz
local notation "M" => Codec.size (Grid)
local notation "FT" => feed (w:=w) v q bH U a nz j
variable (stage : Nat) (low : Nat → Bool) (rad : Nat)
variable (live : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits))
  (v.retained low bH stage rad))
local notation "G0" => v.retained low bH stage rad
theorem bridge :
    matchesAt v q bH (G0) (rankChart q) live src f k ↔
    v.ranked q bH stage f src low rad k := by
  constructor
  · intro h r p hp x ok hx l n hn
    have a := h (r,p,x) ⟨rankReady q r,hp,ok,hx⟩ l n hn
    simp only [Codec.pair] at a
    rw [v.rankRetained q bH x (G0) live ok hx] at a
    exact a
  intro h y hy l n hn
  rcases y with ⟨r,p,x⟩
  simp only [Codec.pair]
  rw [v.rankRetained q bH x (G0) live hy.2.2.1 hy.2.2.2]
  exact h r p hy.2.1 x hy.2.2.1 hy.2.2.2 l n hn
#print axioms bridge
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock Program Patch.Clock Patch.Clock.Record
open KeySpace KeySpace.Contact Shared Private OccupiedCube OccupiedCube.Substitute
open EntryClock.Contact Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
set_option synthInstance.maxSize 512
variable {K : Type} [CommRing K] (v : Instance K) (q : PhaseClock.Plan) {w : Nat}
   (bH : Nat) (U : Route.Set) (a : Codec (Ranks q))
   (nz : 0 < Route.size (Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)) U)
   (ready : ∀ r, a.ok r) (neutral : Sheet.neutral U)
local notation "AL" => Codec.all (2^bH) (pool q) (2^bH) (Raw.width v.bits)
local notation "A" => retain (AL) U nz
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Grid" => Codec.pair a (Codec.pair (All) (A))
local notation "X" => Ranks q × AllKeys w × Control
local notation "T" => (Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)
variable {k g0 : Nat} (c : K) (src : Port.Bank K) (j : Fin q.B) (e : Letter q)
variable (f : Nat → ((Nat → Fin (2^v.bits)) × Graph.Signed.Index (Bank q w)) → K)
local notation "Aop" => Graph.Signed.A K (Bank q w)
local notation "H" => matchesAt v q bH U a nz
local notation "M" => Codec.size (Grid)
local notation "FT" => feed (w:=w) v q bH U a nz j
variable (es : List (Letter q))
local notation "BAT" => batch (w:=w) v q bH U a nz j
local notation "FL" => lift (w:=w) v q
local notation "OP" => raw (K:=K) (w:=w) q j
open Crop
variable (d : Capped q.D (4*q.b+1)) (i : Nat) (back : Bool)
   (h : Fin (q.B+1)) (u : Fin (C q)) (hs : List Nat)
local notation "V0" => value (K:=K) (w:=w) q j
variable (width : Nat) (fit : w ≤ g0) (cut : v.markers q width ≤ C q)
local notation "Front" => v.privateLinks q width cut d i (v.paddedGate q fit i)
    (everyPatch q (K:=K) (w:=w) i)
local notation "Rear" => allBack q i (v.outputGate q fit i)
local notation "G" => fun k => List.map (arc d k) ((Rear) k)
variable (stage : Nat) (low : Nat → Bool) (rad : Nat)
local notation "G0" => v.retained low bH stage rad
local notation "N0" => Route.size (AL) (G0)
local notation "Whole" => Codec.size (rankChart q) * (Codec.size (All)*(N0))
local notation "J0" => jobs q j d back hs
local notation "OP0" => Threshold.sum hs (fun i => target v q j d i back width fit cut)
def code (k g0 : Nat) : Port.Box K k (Whole) g0 :=
  if h : 0<(N0) then (run (w:=w) v q bH (G0) (rankChart q) h j (J0) k g0 : Port.Box K k (Whole) g0) else Port.Box.skip

local notation "B0" => code (w:=w) v q bH j d back hs stage low rad
theorem correct (bound : ∀ i ∈ hs, i<2^bH) (r : v.ranked q bH stage f src low rad k) :
    v.ranked q bH stage (fun l => (OP0).app (f l)) (((B0) k g0).eval c src) low rad k := by
  by_cases h : 0<(N0)
  · unfold code;erw [dite_eq_left h]
    rw [←bridge v q bH _ _ stage low rad h,←joint]
    exact runAction v q bH (G0) (rankChart q) h (rankReady q)
      (v.stillRetained bH stage low rad) c src j f (J0)
      (fun t ht => (jobsValid q bH j d back hs bound t ht).1)
      ((bridge v q bH src f stage low rad h).mpr r)
  intro r p hp x ok hx
  exact False.elim (h (Nat.lt_of_le_of_lt (Nat.zero_le _) (Route.below _ ok hx)))

theorem price (bound : ∀ i ∈ hs, i<2^bH) (J : Nat) (rate : Nat → Nat) :
    ((B0) k g0).fee =
      (1+hs.length*((q.B+1)*(if back then 1 else C q))*(3+(Y q*R q+Y q*R q)))*(Whole) ∧
    ((B0) k g0).cost J rate = 0 := by
  by_cases h : 0<(N0)
  · unfold code;erw [dite_eq_left h]
    rw [←jobsLength q j d back hs]
    exact runPrice v q bH (G0) (rankChart q) h j (J0) J rate _
      (fun t ht => (jobsValid q bH j d back hs bound t ht).2)
  unfold code;erw [dite_eq_right h]
  simp only [Port.Box.skip,Port.Box.fee,Port.Box.cost,Port.bill,Nat.eq_zero_of_not_pos h,Nat.mul_zero,and_self]
#print axioms correct
#print axioms price
end EntryClock.Instance.Stamp

namespace EntryClock.Instance.Stamp
open EntryClock.Shared PhaseClock
variable (q : Plan) (d : Capped q.D (4*q.b+1)) (h : Nat) (back : Bool)
def overhead := 1+2^h*((q.B+1)*(if back then 1 else C q))*(3+(Y q*R q+Y q*R q))
include d in
theorem overheadCap :
    Capped (overhead q h back) (h+(if back then 517 else 645)*q.b+15) := by
  have YR : 1 ≤ Y q * R q := Nat.mul_pos (Nat.pow_pos (by decide)) (hasRank q)
  have e := Nat.mul_le_mul_left 3 YR
  rw [Nat.mul_one] at e
  have l : 3+(Y q*R q+Y q*R q) ≤ Y q*R q*5 := by omega
  let u := if back then 1 else C q
  have U : Capped u ((if back then 0 else 128)*q.b) := by
    unfold u; split
    · rw [Nat.zero_mul];exact Capped.one
    · exact Capped.self _
  have t := (Capped.self h).mul (((trailerCap q d).mul U).mul (show Capped 5 3 by decide))
  have r : 2^h*((q.B+1)*u)*(Y q*R q*5) = 2^h*(tails q*u*5) := by unfold tails;ac_rfl
  apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left (2^h*((q.B+1)*u)) l) 1)
  rw [r]
  exact (Capped.one.add t).widen (by split <;>omega)
#print axioms overheadCap
end EntryClock.Instance.Stamp
end
