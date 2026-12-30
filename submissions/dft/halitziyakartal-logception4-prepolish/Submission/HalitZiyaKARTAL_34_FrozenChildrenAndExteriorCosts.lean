prelude
import Submission.HalitZiyaKARTAL_31_SignedSweepsAndFrozenLayouts




section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Ribbon PaperCompact
namespace HalitZiyaKARTALNative71.Outer
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι} {B n m g k d e : ι→Nat}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3800
set_option synthInstance.maxSize 512
noncomputable section
open Active
variable [Char0] {A : ∀ i,Port.Box F.K (k i) (m i) (g i)}
local notation "Inv" => division (F:=F)
theorem horner (lim : Small B b.size) (N : b.PolyWord n) (M : b.PolyWord m)
    (pos : ∀ i,0<m i) (Y : RowsCode b B (fun i=>(A i).rows))
    (fee : Small b.size (fun i=>(A i).fee)) :
    RowsCode b B (fun i=>(shortHorner (Inv) (A i) 0 (n i)).rows) := by
  let f (i : ι) (j : Nat) := shortHorner (Inv) (A i) (n i-j) j
  let v (i : ι) (j : Nat) := sequence (f i j).rows
  suffices q : PolyCan mode B b.size b.tray (.a rowTy) b.env (fun i=>v i (n i)) by
    exact q.congr fun i=>by simp only [v,f,Nat.sub_self]
  refine PolyCan.loop (t:=.a rowTy) (v:=v) (up lim N.dry) ?_ ?_ (N.small.trans lim) N.small
  · exact (blank lim).congr fun i=>by dsimp only [v,f];rw [shortHorner];rfl
  let c := b.climbs n (.a rowTy) v
  let l := PolyReads.climbs (t:=.a rowTy) b n v
  let p₀ (i : During n) := f i.i i.j
  let r (i : During n) := (p₀ i).serial (A i.i)
  let t (i : During n) := n i.i-(i.j+1)
  have z : c.PolyWord t := (draw l N).sub ((climbIndex (t:=.a rowTy) N v).add (.wc 1))
  have e (i : During n) : f i.i (i.j+1) =
      together Port.Box.skip (weigh ((Inv).inv (t i)) (r i)) := by
    have eq : n i.i-i.j = t i+1 := by have := i.hj;unfold t;omega
    dsimp only [f,r,p₀]
    rw [shortHorner,eq]
  have L := lim.reindex (During.i (n:=n))
  have nm := N.small.reindex (During.i (n:=n))
  have W := draw l M
  have size (x : During n→Nat) (hx : ∀ i,x i≤n i.i) :
      Small c.size (fun i=>(f i.i (x i)).fee) :=
    ((nm.mono hx).mul ((fee.reindex During.i).add ((Small.const _ 5).mul W.small))).mono
      (fun i=>Nat.le_of_eq (shortHornerBill _ _ (pos i.i) 1 id _ _).1)
  have sr : Small c.size (fun i=>(r i).fee) :=
    ((size During.j (fun i=>Nat.le_of_lt i.hj)).add (fee.reindex During.i)).mono
      (fun i=>Nat.le_of_eq (Port.Box.serial_fee ..))
  have op : RowsCode c (fun i=>B i.i) (fun i=>(r i).rows) :=
    Active.serial (A:=p₀) (C:=fun i=>A i.i) L (Can.snd Can.second)
      (Can.pipe Can.first (Y.reindex During.i)) sr
  have wt := Shift.weight (A:=r) L (Shift.invert L (up L z.dry) z.small)
    (fun i=>pos i.i) (up L W.dry) W.small op sr
  refine (Active.pair L (fun i=>pos i.i) (up L W.dry) (A:=fun _=>Port.Box.skip)
    (blank L) wt ?_).congr (fun i=>by dsimp only [v];rw [e])
  exact (size (fun i=>i.j+1) (fun i=>i.hj)).mono (fun i=>by rw [e];exact Nat.le_refl _)
theorem pinned (lim : Small B b.size) (N : b.PolyWord n) (M : b.PolyWord m)
    (P : b.PolyWord d) (E : b.PolyWord e)
    (pos : ∀ i,0<m i) (Y : RowsCode b B (fun i=>(A i).rows))
    (fee : Small b.size (fun i=>(A i).fee)) :
    RowsCode b B (fun i=>(shortHorner (Inv) ((A i).pinCalls (fun t=>t/d i) (e i)) 0 (n i)).rows) := by
  have pin := Pin.pinCode (A:=A) lim (up lim P.dry) (up lim E.dry) E.small
    pos (up lim M.dry) M.small Y fee
  refine horner (A:=fun i=>(A i).pinCalls (fun t=>t/d i) (e i)) lim N M pos pin ?_
  exact ((E.small.mul (((Small.const _ 2).mul M.small).add fee)).add
    (M.small.mul ((Small.const _ 1).add E.small))).mono fun i=>
    Nat.le_of_eq (Port.Box.pinsBill _ _ _ (pos i) 1 id).1
#print axioms horner
#print axioms pinned
end
end HalitZiyaKARTALNative71.Outer
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Ribbon PaperCompact
open EntryClock.Instance.Copies Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace
namespace HalitZiyaKARTALNative71.Outer
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι} {B k : ι→Nat}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4660
noncomputable section

theorem uncast {k g m n : Nat} {P : Port.Box F.K k m g→Prop} {Q : Port.Box F.K k n g→Prop}
    (x : Subtype P) (h : m=n) (he : HEq P Q) (e : Subtype P=Subtype Q) :
    (e.mp x).val.rows=x.val.rows := by
  subst n
  cases eq_of_heq he
  rfl
def stripe (d : Shelf F.K) (j : Nat) := d.shortPitch j / labels d.q
theorem uncut (d : Shelf F.K) (j : Nat) (pos : 0<j) (bound : j≤d.H) (short : (2^j)^4<d.Q) :
    (d.now j pos bound).val.rows =
    (shortHorner d.inv ((d.short j pos bound).pinCalls (fun i=>i/stripe d j) (labels d.q)) 0 (2^j)).rows := by
  have h : (2^j)^4 < Meter.homes d.u d.v.m d.v.b := short
  simp only [Shelf.now,explicitChildren,explicitProduct,explicitDispatch,andElim2]
  erw [dite_eq_left h]
  dsimp only
  unfold stripe Shelf.shortPitch
  rw [Nat.mul_div_cancel_left _ (show 0<labels d.q from Nat.two_pow_pos _)]
  erw [uncast]
  all_goals first | rfl | rw [Nat.zero_sub]
#print axioms uncut
end
end HalitZiyaKARTALNative71.Outer
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Ribbon PaperCompact
open EntryClock.Instance.Copies Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace
namespace HalitZiyaKARTALNative71.Outer
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι} {B k : ι→Nat}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4660
noncomputable section

variable [Char0] (d : ι→Shelf F.K) (pos : ∀ i,0<k i) (bound : ∀ i,k i≤(d i).H)
theorem shelfShort (short : ∀ i,(2^k i)^4<(d i).Q) (inv : ∀ i,(d i).inv=division)
    (lim : Small B b.size) (E : b.PolyWord (fun i=>labels (d i).q))
    (H : b.PolyWord (fun i=>2^k i)) (M : b.PolyWord (fun i=>(d i).shortPitch (k i)))
    (Y : RowsCode b B (fun i=>((d i).short (k i) (pos i) (bound i)).rows))
    (fee : Small b.size (fun i=>((d i).short (k i) (pos i) (bound i)).fee)) :
    RowsCode b B (fun i=>((d i).now (k i) (pos i) (bound i)).val.rows) := by
  refine (pinned (A:=fun i=>(d i).short (k i) (pos i) (bound i)) lim H M (M.div E) E
    (fun i=>(d i).shortPos _) Y fee).congr ?_
  intro i
  exact congrArg sequence (by dsimp only;rw [uncut _ _ _ _ (short i),inv];rfl)
#print axioms shelfShort
end
end HalitZiyaKARTALNative71.Outer
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512

set_option maxHeartbeats 650000
set_option maxRecDepth 3800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K]

namespace Shelf
variable (d : Shelf K)

theorem priorRows (k : Nat) (bound : k≤d.H) (j : Nat) (pos : 0<j) (lt : j<k) :
    (d.previous k bound j pos lt).val.rows =
    d.cell j pos (Nat.le_trans (Nat.le_of_lt lt) bound) :=
  d.v.bookEarlier d.q d.low d.H d.n d.u d.hp d.lo d.eq (Nat.le_refl _)
    d.index d.actual (labels d.q) (labelBounds d.q).1 (labelBounds d.q).2 rfl rfl
    d.useRow d.z (cubeConstants d.v d.inv) rfl d.origin d.zero d.inv d.en
    1 (Meter.cost 10000) (Nat.two_pow_pos _) d.active
    (k-1) (Nat.le_trans (Nat.sub_le ..) bound) j pos (by omega)

theorem nowRows (k : Nat) (pos : 0<k) (bound : k≤d.H) :
    d.cell k pos bound = (d.now k pos bound).val.rows :=
  d.v.bookCurrent d.q d.low d.H d.n d.u d.hp d.lo d.eq (Nat.le_refl _)
    d.index d.actual (labels d.q) (labelBounds d.q).1 (labelBounds d.q).2 rfl rfl
    d.useRow d.z (cubeConstants d.v d.inv) rfl d.origin d.zero d.inv d.en
    1 (Meter.cost 10000) (Nat.two_pow_pos _) d.active k bound pos

theorem topRows : d.top.val.rows = d.cell d.H d.pos (Nat.le_refl _) := rfl
#print axioms priorRows
#print axioms nowRows
#print axioms topRows

end Shelf
end EntryClock.Instance.Copies
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 420000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

variable {B : ι→Nat} (d : ι→Shelf F.K)

theorem simulate (lim : Small B b.size) (N : b.PolyWord (fun i=>(d i).H))
    (step : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} {h : κ→Nat},
      c.PolyReads b u → c.size=(fun i=>b.size (u i)) →
      ∀ (hp : ∀ i,0<h i) (hl : ∀ i,h i≤(d (u i)).H), c.PolyWord h →
      Earlier c (fun i=>B (u i)) h (fun i j hj lt=>
        ((d (u i)).previous (h i) (hl i) j hj lt).val.rows) →
      Rows c (fun i=>B (u i)) (fun i=>((d (u i)).now (h i) (hp i) (hl i)).val.rows)) :
    Rows b B (fun i=>(d i).top.val.rows) := by
  refine (runHeights lim N (fun i=>(d i).cell) (fun i=>(d i).pos) ?_).congr ?_
  · intro κ c u h link same hp hl H P
    refine (step (h:=h) link same hp hl H ?_).congr ?_

    · intro ρ r z path size j hj lt J
      exact (P path size j hj lt J).congr fun i=>congrArg sequence
        ((d (u (z i))).priorRows (h (z i)) (hl (z i)) (j i) (hj i) (lt i)).symm
    · exact fun i=>congrArg sequence ((d (u i)).nowRows (h i) (hp i) (hl i)).symm
  · exact fun i=>congrArg sequence (d i).topRows.symm
#print axioms simulate

end
end HalitZiyaKARTALNative71.Cold
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 420000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

variable {B : ι→Nat} (d : ι→Shelf F.K)

def OnLong (b : Bench mode ι) (B : ι→Nat) :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} {h : κ→Nat},
      c.PolyReads b u → c.size=(fun i=>b.size (u i)) →
      ∀ (hp : ∀ i,0<h i) (hl : ∀ i,h i≤(d (u i)).H), c.PolyWord h →
      ∀ (long : ∀i,(d (u i)).Q≤(2^h i)^4),
      Earlier c (fun i=>B (u i)) h (fun i j hj lt=>
        ((d (u i)).previous (h i) (hl i) j hj lt).val.rows) →
      Rows c (fun i=>B (u i)) (fun i=>((d (u i)).parts (h i) (hp i) (hl i) (long i)).box.rows)

def OnShort (b : Bench mode ι) (B : ι→Nat) :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} {h : κ→Nat},
      c.PolyReads b u → c.size=(fun i=>b.size (u i)) →
      ∀ (hp : ∀ i,0<h i) (hl : ∀ i,h i≤(d (u i)).H), c.PolyWord h →
      (∀ i,(2^h i)^4<(d (u i)).Q) →
      Rows c (fun i=>B (u i)) (fun i=>((d (u i)).now (h i) (hp i) (hl i)).val.rows)

theorem dispatch (lim : Small B b.size)
    (N : b.PolyWord (fun i=>(d i).H))
    (Q : b.PolyWord (fun i=>(d i).Q))
    (long : OnLong d b B) (short : OnShort d b B) :
    Rows b B (fun i=>(d i).top.val.rows) := by
  apply simulate d lim N
  intro κ c u h link same hp hl H past
  have lm : Small (fun i=>B (u i)) c.size := by rw [same];exact lim.reindex u
  have q := draw link Q
  have t := H.pow2 (q.small.mono (fun i=>Nat.pow_le_pow_right (by decide) (hl i)))
  have t₂ := t.mul t
  have t₄ : c.PolyWord (fun i=>(2^h i)^4) :=
    (t₂.mul t₂).congr (fun i=>by rw [←Nat.pow_two,←Nat.pow_two,←Nat.pow_mul])
  let f i := (d (u i)).Q-(2^h i)^4
  have test : c.PolyWord f := q.sub t₄
  refine PolyCan.testz (PolyCan.weaken test.dry lm (Small.self _)) ?_ ?_

  · let e := restricted c (fun i=>f i=0)
    have a : ∀i:{i//f i=0},(d (u i.val)).Q≤(2^h i.val)^4 :=
      fun i=>Nat.sub_eq_zero_iff_le.mp i.property
    have z := long (κ:={i//f i=0}) (c:=c.onlyWhere (fun i=>f i=0)) (u:=fun i=>u i.val) (h:=fun i=>h i.val)
      (e.next link) (congrArg (fun r i=>r (Subtype.val i)) same)
      (fun i=>hp i.val) (fun i=>hl i.val) (draw e H) a
    refine (z ?_).congr ?_
    · intro ρ r v path size j hj lt J
      exact past (path.next e) size j hj lt J
    · exact fun i=>congrArg (fun p=>sequence p.rows)
        ((d (u i.val)).partsAssembly _ (hp i.val) (hl i.val) (a i)).symm
  · let e := restricted c (fun i=>f i≠0)
    exact short (κ:={i//f i≠0}) (c:=c.onlyWhere (fun i=>f i≠0)) (u:=fun i=>u i.val) (h:=fun i=>h i.val)
      (e.next link) (congrArg (fun r i=>r (Subtype.val i)) same)
      (fun i=>hp i.val) (fun i=>hl i.val) (draw e H)
      (fun i=>Nat.lt_of_not_ge fun y=>i.property (Nat.sub_eq_zero_of_le y))
#print axioms dispatch

end
end HalitZiyaKARTALNative71.Cold
end


section
namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Instance.Copies EntryClock.Ascent
open PaperCompact Query Emit
namespace Planner
variable [F : Venue] {ι : Type} {mode : Bool}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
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




local notation "Box" => fun i=>innerBox (Inv) ((v) i) (large (j i)) (low i) (idx i)

local notation "Tasks" => shelf (F:=F) j low idx

set_option exponentiation.threshold 4660
def NeedShort :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} {h : κ→Nat},
    c.PolyReads (Live) u → c.size=(fun i=>(Live).size (u i)) →
    ∀ (hp : ∀ i,0<h i) (hl : ∀ i,h i≤((Tasks) (u i)).H), c.PolyWord h →
    (∀ i,(2^h i)^4<((Tasks) (u i)).Q) →
    Outer.RowsCode c (fun i=>(N0) (u i))
      (fun i=>((Tasks) (u i)).visible (h i) (hp i) (hl i) 0)
theorem shortBranch (Y : NeedShort (F:=F) (mode:=mode) j low idx) :
    Cold.OnShort (Tasks) (Live) (N0) := by
  intro κ c u h link same hp hl H₀ short
  let d (i : κ) := (Tasks) (u i)
  have lim : Small (fun i=>(N0) (u i)) c.size := by rw [same];exact smallActive.reindex (fun i=>j (u i))
  have G : Small c.size (fun i=>(d i).G) := by
    rw [same]
    exact (smallG.reindex (fun i=>j (u i))).mono fun i=>Nat.le_of_eq (dy (j (u i)))
  have rt := atHeight (F:=F) j low idx link same H₀ hl
  have M : c.PolyWord (fun i=>(d i).shortPitch (h i)) :=
    (Duet.width d rt (.wc 0)).congr fun i=>((d i).shortEq _).symm
  have fee := Duet.smallShelf d rt G
  have rows := Y link same hp hl H₀ short
  refine Outer.shelfShort d hp hl short (fun _=>rfl) lim rt.label rt.input.strip.page.count M
    (rows.congr ?_) (fee.mono fun i=>(d i).shortFee (h i) (hp i) (hl i))
  intro i
  exact congrArg sequence ((d i).shortRows (h i) (hp i) (hl i)).symm
#print axioms shortBranch
end
end Planner
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Duet
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace
variable {B h : ι→Nat} (d : ι→Shelf F.K)
    (pos : ∀ i,0<h i) (bound : ∀ i,h i≤(d i).H) (long : ∀ i,(d i).Q≤(2^h i)^4)
set_option quotPrecheck false
local notation "RT" => Score.Router b (fun i=>Shelf.v (d i)) (fun i=>Shelf.low (d i)) h
  (fun i=>(d i).n) (fun i=>(d i).q) (fun i=>(d i).W) (fun i=>labels (d i).q)
local notation "Q" => fun i=>(d i).q
local notation "E" => fun i=>labels (d i).q
local notation "L" => fun i=>Shared.count (d i).q
local notation "Base" => Shell.Data b b.size (Q) (fun _=>0) (E)
local notation "M" => fun i=>(d i).span (h i) (t i)
local notation "P" => fun i=>(d i).pieces (h i) (pos i) (bound i) (t i)
local notation "P0" => fun i=>(d i).ceiling (h i)
local notation "Larger" => Shell.larger b B
local notation "Filter" => fun i=>(M) i ≠ 0
local notation "Job" => {i // (Filter) i}
local notation "Bench0" => (Larger).onlyWhere (Filter)
local notation "Budget" => fun i:(Job)=>b.size i.val
local notation "Here" => fun i:(Job)=>(P) i.val
local notation "Visible" => fun i=>(d i).visible (h i) (pos i) (bound i) (t i)
local notation "G" => fun i=>(d i).G

theorem buildShelf (lim : Small B b.size) (g : Geometry d b h) (clock : b.PolyWord t)
    (Y : Need d pos bound b B t)
    (fee : ∀ i,Port.bill (Port.scans 1) ((Visible) i) ≤ (P0) i) :
    Positive (m:=(M)) (P) (Larger) b.size := by
  let f := Subtype.val (p:=(Filter))
  have data := ((bandData d g clock).enlarge lim).reindex f
  have n : (Larger).WordIn b.size (L) :=
    ⟨PolyCan.weaken g.count.dry lim (.self _),g.count.small.trans lim⟩
  have cap := (smallShelf d g.grid g.large).reindex f
  have nz (i:(Job)) : 0<(M) i.val := Nat.pos_of_ne_zero i.property
  refine prepare (Here) (n.transfer (.along _ f)) cap ?_ Y ?_ ?_
  · intro i back
    exact ((d i.val).visibleBound (h i.val) (pos i.val) (bound i.val)
      (t i.val) (nz i) back).enlarge (fee i.val)
  · refine midBody (q:=fun i:(Job)=>(Q) i.val) (m:=fun i:(Job)=>(M) i.val)
      (fun i=>((Here) i).middle true) data nz ?_
    intro i
    let z := d i.val
    exact Mid.plainRows z.v z.q z.W (h i.val) z.n z.low (z.rad (h i.val) (t i.val))
      (homeList (h i.val)) z.G (nz i)
  · refine (data.smallFull.add data.smallFull).mono ?_
    intro i
    let z := d i.val
    exact Nat.le_of_eq (Mid.price (w:=z.W) (g0:=z.G) z.v z.q (h i.val) z.n z.low
      (z.rad (h i.val) (t i.val)) (homeList (h i.val)) false 0 (fun _=>0)).1

#print axioms buildShelf
end
end HalitZiyaKARTALNative71.Duet
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Duet
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace
variable {B h : ι→Nat} (d : ι→Shelf F.K)
    (pos : ∀ i,0<h i) (bound : ∀ i,h i≤(d i).H) (long : ∀ i,(d i).Q≤(2^h i)^4)
set_option quotPrecheck false
local notation "RT" => Score.Router b (fun i=>Shelf.v (d i)) (fun i=>Shelf.low (d i)) h
  (fun i=>(d i).n) (fun i=>(d i).q) (fun i=>(d i).W) (fun i=>labels (d i).q)
local notation "Q" => fun i=>(d i).q
local notation "E" => fun i=>labels (d i).q
local notation "L" => fun i=>Shared.count (d i).q
local notation "Base" => Shell.Data b b.size (Q) (fun _=>0) (E)
local notation "M" => fun i=>(d i).span (h i) (t i)
local notation "P" => fun i=>(d i).pieces (h i) (pos i) (bound i) (t i)
local notation "P0" => fun i=>(d i).ceiling (h i)
local notation "Larger" => Shell.larger b B
local notation "Filter" => fun i=>(M) i ≠ 0
local notation "Job" => {i // (Filter) i}
local notation "Bench0" => (Larger).onlyWhere (Filter)
local notation "Budget" => fun i:(Job)=>b.size i.val
local notation "Here" => fun i:(Job)=>(P) i.val
local notation "Visible" => fun i=>(d i).visible (h i) (pos i) (bound i) (t i)
local notation "G" => fun i=>(d i).G
theorem anyBand (lim : Small B b.size) (g : Geometry d b h) (clock : b.PolyWord t)
    (Y : Need d pos bound b B t)
    {r : ι→Nat} (A : ∀ i,Port.Box F.K (2*(d i).G) (r i) (d i).G)
    (eq : ∀ i,(A i).rows=(Visible) i) (fee : ∀ i,(A i).fee ≤ (P0) i) :
    Cold.Rows b B (Visible) := by
  have geom := (bandData d g clock).enlarge lim
  have n : (Larger).WordIn b.size (L) :=
    ⟨PolyCan.weaken g.count.dry lim (.self _),g.count.small.trans lim⟩
  have Y0 := buildShelf d pos bound lim g clock Y (fun i=>by
    rw [←eq];exact fee i)
  let W i := ((P) i).run (d i).v.half ((E) i)
  have e : Planner.DuetCode (Larger) b.size (M) (E) W :=
    compile (q:=(Q)) (m:=(M)) (half:=fun i=>(d i).v.half) (P) geom
      (fun _=>Nat.two_pow_pos _) n g.count.small
      (PolyCan.weaken g.half lim (.self _)) Y0 (fun _=>rfl)
  have size := (smallShelf d g.grid g.large).mono fee
  have a := Shell.ordinaryCode A geom (fun _=>Nat.two_pow_pos _) W eq size e.ptr e.rows
  exact a.congr (fun i=>congrArg sequence (eq i))

theorem shortBand (lim : Small B b.size) (g : Geometry d b h)
    (Y : Need d pos bound b B (fun _=>0)) :
    Cold.Rows b B (fun i=>(d i).visible (h i) (pos i) (bound i) 0) :=
  anyBand d pos bound lim g (.wc 0) Y (fun i=>(d i).short (h i) (pos i) (bound i))
    (fun i=>(d i).shortRows (h i) (pos i) (bound i))
    (fun i=>(d i).shortFee (h i) (pos i) (bound i))

theorem longBand (lim : Small B b.size) (g : Geometry d b h) (clock : b.PolyWord t)
    (Y : Need d pos bound b B t) :
    Cold.Rows b B (fun i=>((d i).normal (h i) (pos i) (bound i) (long i) (t i)).rows) := by
  have eq i := (d i).normalRows (h i) (pos i) (bound i) (long i) (t i)
  have r := anyBand d pos bound lim g clock Y
    (fun i=>(d i).normal (h i) (pos i) (bound i) (long i) (t i)) eq
    (fun i=>(d i).normalFee (h i) (pos i) (bound i) (long i) (t i))
  exact r.congr fun i=>congrArg sequence (eq i).symm

#print axioms anyBand
#print axioms shortBand
#print axioms longBand
end
end HalitZiyaKARTALNative71.Duet
end


section
namespace HalitZiyaKARTALNative71
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench
open EntryClock EntryClock.Instance.Copies EntryClock.Ascent
open PaperCompact Query Emit
namespace Planner
variable [F : Venue] {ι : Type} {mode : Bool}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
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




local notation "Box" => fun i=>innerBox (Inv) ((v) i) (large (j i)) (low i) (idx i)

local notation "Tasks" => shelf (F:=F) j low idx

theorem geometryAt {κ : Type} {c : Bench mode κ} {u : κ→ι} {h : κ→Nat}
    (link : c.PolyReads (Live) u) (same : c.size=(fun i=>(Live).size (u i)))
    (K : c.PolyWord h) (le : ∀ i,h i≤((Tasks) (u i)).H) :
    Duet.Geometry (fun i=>(Tasks) (u i)) c h := by
  have G : Small c.size (fun i=>((Tasks) (u i)).G) := by
    rw [same]
    exact (smallG.reindex (fun i=>j (u i))).mono fun i=>Nat.le_of_eq (dy (j (u i)))
  have z := shellData (F:=F) (mode:=mode) j low idx (.wc 0)
  refine ⟨atHeight j low idx link same K le,G,?_,
    draw link (currentCount j low idx),Duet.halfCode⟩
  exact ⟨Small.self _,draw link z.y,draw link z.r,draw link z.count,
    .wc 0,draw link z.labels,by rw [same];exact z.cnt.reindex u,.const _ 0,
    by rw [same];exact z.sn.reindex u,by rw [same];exact z.width.reindex u⟩

#print axioms geometryAt
end
end Planner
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

open Graph.Signed Graph.Signed.Stationary PhaseClock KeySpace
local notation "AA" => fun i=>Score.chart ((V) i) ((H) i) (Shared.pool ((Q) i))
local notation "WW" => fun i=>Meter.r (Rate.lg ((v) i)) 10000
local notation "BL" => fun i=>Codec.bank (Twin.digits ((WW) i) 17)
    (fun _=>Twin.blank ((WW) i)) (Shared.ticks ((Q) i))




local notation "Box" => fun i=>innerBox (Inv) ((v) i) (large (j i)) (low i) (idx i)

local notation "Tasks" => shelf (F:=F) j low idx

theorem allLevels
    (long : Cold.OnLong (Tasks) (Live) (N0))
    (short : Cold.OnShort (Tasks) (Live) (N0)) :
    PolyCan mode (N0) (U) liveTy (.a rowTy) (liveInput j low idx)
      (fun i=>sequence ((Box) i).rows) := by
  have ax := activeAxis (F:=F) (mode:=mode) j low idx
  exact (Cold.dispatch (Tasks) (smallActive.reindex j) ax.height ax.homes long short).congr
    (fun i=>congrArg sequence (shelfRows (F:=F) j low idx i).symm)
#print axioms allLevels
end
end Planner
end HalitZiyaKARTALNative71
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross Graph.Signed.Stationary.Grid.Wire
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
set_option synthInstance.maxSize 512

set_option maxHeartbeats 650000
set_option maxRecDepth 3800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K]

namespace Shelf
variable (d : Shelf K)

variable (k : Nat) (pos : 0<k) (bound : k≤d.H) (long : d.Q≤(2^k)^4)
theorem centerShape :
    let a := d.parts k pos bound long
    let test := d.v.centralFlag d.low k d.n
    let hel := show 0<labels d.q from Nat.two_pow_pos _
    let hn := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
        (d.v.occupiedPositive d.q (w:=d.W) d.low k d.n hel)))
    let run := d.v.residentTest d.q d.low k d.n (usedRadius k d.n (0-(labels d.q-1))) hel hn (w:=d.W) d.G
    a.low = run test ∧ a.high = run (fun c=>!(test c)) := by
  unfold parts childPieces productPieces
  apply dispatchCenter
#print axioms centerShape

end Shelf
end EntryClock.Instance.Copies
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace
variable {B h : ι→Nat} (d : ι→Shelf F.K)
    (pos : ∀ i,0<h i) (bound : ∀ i,h i≤(d i).H) (long : ∀ i,(d i).Q≤(2^h i)^4)
local notation "RT" => Score.Router b (fun i=>Shelf.v (d i)) (fun i=>Shelf.low (d i)) h
  (fun i=>Shelf.n (d i)) (fun i=>Shelf.q (d i)) (fun i=>Shelf.W (d i)) (fun i=>labels (Shelf.q (d i)))
local notation "Rate0" => fun i=>192*Shelf.R (d i)*(2^(160+697*Plan.b (Shelf.q (d i)))+16)
local notation "Parts" => fun i=>Shelf.parts (d i) (h i) (pos i) (bound i) (long i)

theorem scanBound {U : ι→Nat} (G : Small U (fun i=>(d i).G)) : Small U (Rate0) := by
  have p : Small U (fun i=>2^(d i).q.b) := by
    refine G.mono ?_
    intro i
    let z := d i
    have a : z.q.b=z.v.b := z.actual ▸ (Meter.planLengths z.v.m z.v.b z.low z.v.large
        z.hp z.n z.index (labels z.q) (by rw [←z.actual]; exact (labelBounds z.q).2)).1
    change 2^z.q.b≤2^z.u
    rw [a,z.eq]
    exact Nat.pow_le_pow_right (by decide) ((Rate.above _ _).mpr (Nat.le_of_lt Nat.lt_two_pow_self))

  have r : Small U (fun i=>Shelf.R (d i)) := by
    refine G.mono ?_
    intro i
    let z := d i
    let x := z.Q/Wire.Series.density z.n
    have w : x.sqrt ≤ x := by
      by_cases s : x.sqrt = 0
      · rw [s];exact Nat.zero_le _
      exact Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero s)) (Nat.sqrt_le _)
    exact Nat.le_trans w (Nat.le_trans (Nat.div_le_self _ _)
      (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))
  refine (((Small.const _ 192).mul r).mul
    (((Small.const _ (2^160)).mul (p.pow 697)).add (Small.const _ 16))).mono ?_
  intro i
  exact Nat.le_of_eq (by rw [Nat.pow_add, Nat.mul_comm 697,Nat.pow_mul])

theorem partsFee (rt : RT) (scan : Small b.size (Rate0)) :
    Small b.size (fun i=>((Parts) i).box.fee) := by
  refine (scan.mul (rt.scale.mul rt.raw).small).mono ?_
  intro i
  dsimp only
  rw [←(d i).partsAssembly]
  refine Nat.le_trans ((d i).now (h i) (pos i) (bound i)).property.2.1 (Nat.le_of_eq ?_)
  simp only [Nat.mul_add,Nat.add_mul,Score.chart,Nat.mul_assoc,Shelf.R,Shelf.Q,Shelf.W]
#print axioms scanBound
#print axioms partsFee

end
end HalitZiyaKARTALNative71.Cold
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Ribbon PaperCompact
namespace HalitZiyaKARTALNative71.Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
    {B n m g k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3300
set_option synthInstance.maxSize 512
noncomputable section
open Active
open Graph Graph.Signed Graph.Signed.Stationary PaperCompact.Cross
open EntryClock.Instance.Copies EntryClock.Instance.Copies.Track Score
open PaperCompact.LocalProduct
open Graph.Signed.Stationary.Grid.Wire PhaseClock Shared KeySpace.Contact KeySpace
open Wrap
variable {v : ι→Instance F.K} {low : ι→Nat→Bool} {h : ι→Nat}
variable {q : ι→Plan} {e W J scan child : ι→Nat} {S : ι→Type}
    (he : ∀ i,0<e i)
    (p0 : ∀ i,BankSlice (S i) (Fin (e i) × Aux (W i) (256*(q i).D) (delay (q i))))
    (orig0 : ∀ i,Nat→Space (S i))
    (hp : ∀ i,0<(v i).b)
    (zero : ∀ i l t, (orig0 i l).1.2.2.1 t<2^(v i).bits)
    {C : ι→F.K} {rate : ι→Nat→Nat}
    (f : ∀ i,Family (v i) (S i))
local notation "AL" => fun i=>chart (v i) (h i) (pool (q i))
local notation "All" => fun i=>Codec.bank (Twin.digits (W i) 17) (fun _=>Twin.blank (W i)) (Shared.ticks (q i))
local notation "Span" => fun i=>e i*(Codec.size (shortChart (q i))*Codec.size ((All) i))
local notation "A" => fun i=>physical (v i) (q i) (low i) (n i) (he i) (p0 i)
  (orig0 i) (g i) (hp i) (zero i) (C i) (J i) (rate i) (f i) (scan i) (child i) (h i)
variable (plans : ∀ i, ((v i).physicalMesh (q i) (h i) (p0 i) (orig0 i) (g i) (C i) (J i)
    (rate i) (hp i) (zero i) (he i)).PlansData ((f i).external (q i) (low i) (h i) (n i))
    (Series.density (n i)) (scan i) (child i) (h i))
local notation "Jobs" => fun i=>(A) i (plans i)
theorem physicalSupply (lim : Small B b.size) (a : Inputs b v low h n) (H : b.PolyWord h)
    (raw : b.PolyWord (fun i=>((AL) i).size)) (scale : b.PolyWord (Span))
    (sc : Small b.size scan)
    (cold : ∀ {κ : Type} {c : Bench mode κ} {r : κ→ι}, c.PolyReads b r →
      c.size=(fun i=>b.size (r i)) → ColdReady c (fun i=>B (r i)) (fun i=>(Jobs) (r i))) :
    Supply b B (Jobs) := by
  intro κ c r link same
  have lt : Small (fun i=>B (r i)) c.size := by rw [same];exact lim.reindex r
  have sl : Small c.size (fun i=>scan (r i)) := by rw [same];exact sc.reindex r
  exact physicalAccess (q:=fun i=>q (r i)) (W:=fun i=>W (r i)) (J:=fun i=>J (r i))
    (C:=fun i=>C (r i)) (rate:=fun i=>rate (r i)) (g:=fun i=>g (r i)) (child:=fun i=>child (r i))
    (fun i=>he (r i)) (fun i=>p0 (r i)) (fun i=>orig0 (r i)) (fun i=>hp (r i))
    (fun i=>zero (r i)) (fun i=>f (r i)) (fun i=>plans (r i))
    lt (inputMove link same a) (draw link H) (draw link raw) (draw link scale) sl (cold link same)

theorem physicalRoot (lim : Small B b.size) (a : Inputs b v low h n) (H : b.PolyWord h)
    (raw : b.PolyWord (fun i=>((AL) i).size)) (scale : b.PolyWord (Span))
    (sc : Small b.size scan)
    (cold : ∀ {κ : Type} {c : Bench mode κ} {r : κ→ι}, c.PolyReads b r →
      c.size=(fun i=>b.size (r i)) → ColdReady c (fun i=>B (r i)) (fun i=>(Jobs) (r i)))
    (xs : ι→List Control) (copies V : ι→Nat)
    (width : ∀ i a,((Jobs) i).wid a≤copies i*((xs i).filter a).length)
    (cap : ∀ i,copies i*(xs i).length≤V i)
    (grades : ∀ i,((Jobs) i).bank.Grades (xs i) ((Jobs) i).R (h i))
    (room : ∀ i,16^3*Series.density (n i)^2*2^h i ≤ (Family.radius (h i) (n i)+1)^3)
    (base : ∀ i,484*2^h i ≤ Series.density (n i)*(Family.radius (h i) (n i)+1)^2) :
    RowsCode b B (fun i=>let t := (Jobs) i
      (t.mesh.buildRoot t.bank t.send (xs i) (copies i) (width i) (cap i) t.sound t.plans (grades i)
        (room i) t.hr (base i)).val.val.rows) := by
  let top (i : ι) : Top ((Jobs) i) := ⟨Family.radius (h i) (n i)+1,room i,base i⟩
  have src : Supply b B (Jobs) := physicalSupply he p0 orig0 hp zero f plans lim a H raw scale sc cold
  refine (src.root top (a.radius.add (.wc 1))).congr ?_
  intro i
  exact congrArg (fun p=>sequence p.rows)
    ((top i).shape (xs i) (copies i) (V i) (width i) (cap i) (grades i)).symm
#print axioms physicalRoot
end
end HalitZiyaKARTALNative71.Outer
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Ribbon PaperCompact
namespace HalitZiyaKARTALNative71.Outer
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι} {B : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3900
set_option synthInstance.maxSize 512
noncomputable section
structure Shape (t : Task F.K) (d : Nat) (rs : List Row) : Prop where
  room : 16^3*t.R^2*2^t.depth ≤ d^3
  base : 484*2^t.depth ≤ t.R*d^2
  rows : (Top.through (t:=t) ⟨d,room,base⟩).val.rows = rs
theorem shapeRoot {t : Task F.K} {d : Nat} (xs : List Graph.Signed.Control) (copies V : Nat)
    (width : ∀ v,t.wid v≤copies*(xs.filter v).length) (cap : copies*xs.length≤V)
    (grades : t.bank.Grades xs t.R t.depth)
    (room : 16^3*t.R^2*2^t.depth ≤ d^3) (base : 484*2^t.depth ≤ t.R*d^2) :
    Shape t d (t.mesh.buildRoot t.bank t.send xs copies width cap t.sound t.plans grades room
      t.hr base).val.val.rows :=
  ⟨room,base,congrArg Port.Box.rows ((Top.mk d room base : Top t).shape xs copies V width cap grades).symm⟩

theorem shapeCast {X : Type} {s : Ribbon.Meter F.K} {m n u v : Nat} {a : Graph.Op F.K X}
    {D : View F.K X m} {E : View F.K X n} (e : m=n) (h : HEq D E) (x : Builder s D a u v) :
    (Builder.castView e h x).val.rows = x.val.rows := by
  subst n
  cases eq_of_heq h
  rfl
theorem Supply.shape {u : ι→Task F.K} {d : ι→Nat} {rs : ι→List Row}
    (a : Supply b B u) (D : b.PolyWord d) (e : ∀ i,Shape (u i) (d i) (rs i)) :
    RowsCode b B rs :=
  (a.root (fun i=>⟨d i,(e i).room,(e i).base⟩) D).congr fun i=>congrArg sequence (e i).rows
#print axioms Supply.shape
#print axioms shapeRoot
#print axioms shapeCast
end
end HalitZiyaKARTALNative71.Outer
end


section
namespace EntryClock.Instance
open OAI.PowerSaving.RAM Venue HalitZiyaKARTALNative71.Outer
open Lean.Grind Lean.Grind.Semiring Graph Graph.Paths Graph.Signed PhaseClock KeySpace.Contact Shared Private Concurrent
open PaperSupport PaperCompact.Cross PaperCompact PaperCutoff Family AuxStage
open Graph.Signed.Stationary.Grid Graph.Signed.Stationary Graph.Signed.Stationary.Route
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open KeySpace OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable [F : Venue] (v : Instance F.K) (q : Plan)
    (low : Nat → Bool) (h n u : Nat) (hp : 0<v.b)
    (lo : 2^(8*v.m)≤v.b) (eq : v.b=Rate.lg u) (level : h≤Meter.height u v.m v.b)
    (index : n < (Forest.plans v.m v.b low v.large hp).length)
    (actual : q = (Forest.plans v.m v.b low v.large hp)[n])
    (ell : Nat) (len : Shared.count q ≤ ell) (bd : ell≤2*Shared.count q)
variable {w g0 : Nat} (hw : w = Meter.r v.b 10000) (hg0 : g0 = Meter.g u)
local notation "Fit0" => And.left (Meter.homeWidth v.large lo eq level hw hg0)
local notation "Q0" => Meter.homes u v.m v.b
local notation "R" => Meter.window (Q0) (Series.density n)
local notation "F0" => v.bandNet low (Fit0) ell
local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "Zero0" => usedRadius h n (0-(ell-1))
local notation "Len0" => Route.size (AL) (v.retained low h n (Zero0))
local notation "FullSize" => ell*(Codec.size (shortChart q)*(Codec.size (All)*(Len0)))
local notation "Ref" => ell*(Codec.size (shortChart q)*(Codec.size (All)*Codec.size (AL)))
variable (useRow : Twin.Use g0 w (Twin.outer (Static.chart (2^h) (pool q)) w).size)
    (z : Twin.Source (Static.chart (2^h) (pool q)) w) (s : Scalars F.K)
    (hc : s.c=v.half) (origin : Nat → Space (Fin ell × Aux w (Wiring.horizon v.m v.b low) (Wiring.extra v.m v.b low)))
    (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
    (inv : Division F.K) (en : v.Encoded low) (J : Nat) (rate : Nat → Nat)
local notation "X0" => 2^(160+697*q.b)+16
local notation "Y0" => 16*Shared.ticks q*304*(J*rate w)
local notation "LocalFee" => 2^(160+697*q.b)*(Ref)
local notation "Calls" => 16*Shared.ticks q*304*(J*(Ref)*rate w)

set_option maxHeartbeats 2300000
set_option maxRecDepth 3700
set_option exponentiation.threshold 4660
theorem expandCast {X : Type} {s : Ribbon.Meter F.K} {m n u v : Nat} {a : Graph.Op F.K X}
    {D : Ribbon.View F.K X m} {E : Ribbon.View F.K X n} (e : m=n) (h : HEq D E)
    (x : Ribbon.Builder s D a u v) :
    Ribbon.Builder.castView e h x =
      ⟨(Ribbon.Builder.castView e h x).val,(Ribbon.Builder.castView e h x).property⟩ := rfl

include origin zero hw hg0 lo eq level useRow z hc inv en len bd actual index
theorem childShape (hg : 0<h) (hel : 0<ell) (long : (Q0)≤(2^h)^4) :
    let mem : q ∈ Forest.plans v.m v.b low v.large hp := by rw [actual]; exact List.getElem_mem index
    let p := (BankSlice.joint (id : Fin ell → Fin ell) id (fun _ => rfl) (fun _ => rfl)).pair
      (BankSlice.forPlan w mem)
    ∀ smaller : ((Q0) ≤ (2^h)^4 → Copies.ProductData v q low n p origin g0 s.c J rate (F0)
      (192*(R)*(X0)) (192*(R)*(Y0)) (Series.density n) h),
    let program := Copies.buildPositive v q low n hel p origin g0 hp zero s.c J rate (F0)
      (192*(R)*(X0)) (192*(R)*(Y0)) (smaller long)
    Shape (physical v q low n hel p origin g0 hp zero s.c J rate (F0)
      (192*(R)*(X0)) (192*(R)*(Y0)) h program) (Family.radius h n+1)
      (v.childPieces q low h n u hp lo eq level index actual ell len bd hw hg0 useRow z s hc
        origin zero inv en J rate hg hel long smaller).outer.rows := by
  intro mem p smaller program
  simp only [childPieces,productPieces,dispatchPieces,longPieces,andElim2,layerPieces]
  conv =>
    arg 3
    arg 1
    arg 1
    arg 2
    erw [expandCast]
  dsimp only
  erw [shapeCast]
  apply shapeRoot
#print axioms childShape
end EntryClock.Instance
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 420000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross
variable {B : ι→Nat} {X I : ι→Type}
    {g : ι→Ribbon.Meter F.K}
    {L : ∀ i,X i→I i} {U : ∀ i,Filter (I i)}
    {D : ∀ i,Ribbon.View F.K (X i) (n i)} {A : ∀ i, Op F.K (X i)}
    (f : ∀ i,Ribbon.Frozen (g i) (L i) (U i) (D i) (A i) (s i) (t i))

theorem frozenCode (limit : Small B b.size)
    (moving : Moving b (fun i=>(f i).reorder))
    (M : b.PolyWord (fun i=>(f i).m))
    (K : b.PolyWord (fun i=>(f i).L))
    (Y : BoxCode b B (fun i=>(f i).body))
    (sf : Small b.size (fun i=>(f i).body.fee)) :
    BoxCode b B (fun i=>(f i).run) := by
  have p := across limit (fun i=>(f i).pos) M K Y sf
  have sp : Small b.size (fun i=>((f i).body.across (f i).pos).fee) := (K.small.mul sf).mono
    fun i=>Nat.le_of_eq ((f i).body.acrossFee (f i).pos 1 id).1
  exact resize (fun i=>(f i).width) (moving.sand limit (fun i=>(f i).count) p sp)
#print axioms frozenCode

end
end HalitZiyaKARTALNative71.Cold
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 180000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace
variable {B h j e W g : ι→Nat} {v : ι→Instance F.K} {q : ι→Plan}
    {path : ι→Path} (dep : ∀ i,(path i).length+j i=h i)
    {U : ι→Control→Bool} (free0 : ∀ i,(subtree (path i) (dep i)).Independent (U i))
    (he : ∀ i,0<e i)
    (good0 : ∀ i,0<(v i).maskedWidth (q i) (h i) (W i) (e i) (U i))
local notation "AL" => fun i=>chart (v i) (h i) (pool (q i))
local notation "One" => fun _ : Control => true
local notation "Cap" => fun i=>Instance.maskedWidth (v i) (q i) (j i) (W i) (e i) (One)
local notation "All" => fun i=>Codec.bank (Twin.digits (W i) 17) (fun _=>Twin.blank (W i)) (Shared.ticks (q i))
local notation "Span" => fun i=>e i*(Codec.size (shortChart (q i))*Codec.size ((All) i))
local notation "Map₀" => fun i=>full (v i) (q i) (subtree (path i) (dep i))
    (U i) (free0 i) (W i) (he i) (alive (v i) (q i) (U i) (h i) (good0 i))
local notation "Pos" => fun i=>Codec.pos (Block.outside (subtree (path i) (dep i)) (pool (q i))
    (Raw.width (Instance.bits (v i))) (U i) (free0 i) (alive (v i) (q i) (U i) (h i) (good0 i)))
theorem freezeCode (prog0 : ∀ i,Port.Box F.K (2*g i) ((Cap) i) (g i)) (lim : Small B b.size)
    (H : b.PolyWord (fun i=>2^h i)) (M : b.PolyWord (fun i=>pool (q i)))
    (D : b.PolyWord (fun i=>4*Raw.width (v i).bits))
    (P : b.PolyWord (fun i=>Raw.number (path i))) (J0 : b.PolyWord (fun i=>2^j i))
    (scale : b.PolyWord (Span)) (mask : RouteCode b (AL) U)
    (Y : BoxCode b B (fun i=>(prog0 i))) (fee : Small b.size (fun i=>(prog0 i).fee)) :
    BoxCode b B (fun i=>Sheet.sandwich ((Map₀) i) ((prog0 i).across ((Pos) i)) rfl) := by
  have geo : Geometry b (fun i=>2^h i) (fun i=>pool (q i)) (fun i=>Raw.width (v i).bits) :=
    ⟨H,M,D,mask.raw.small⟩
  have cut : Range b (fun i=>pool (q i)) (fun i=>Raw.width (v i).bits)
      (fun i=>subtree (path i) (dep i)) := ⟨geo,P.mul J0,J0⟩
  have mv := cut.moves mask free0 (fun i=>alive (v i) (q i) (U i) (h i) (good0 i))
  have y := mv.lift (fun i=>labelCodec (he i)) (fun i=>shortChart (q i)) (All) scale
  have N : b.PolyWord (Cap) :=
    (scale.mul mv.child).congr fun i=>by simp only [Nat.mul_assoc];rfl
  have main := across lim (Pos) N mv.outside Y fee
  have small : Small b.size (fun i=>((prog0 i).across ((Pos) i)).fee) :=
    (mv.outside.small.mul fee).mono fun i=>Nat.le_of_eq
      ((prog0 i).acrossFee ((Pos) i) 1 id).1
  exact y.sand lim (fun _=>rfl) main small
#print axioms freezeCode

end
end HalitZiyaKARTALNative71.Cold
end


section
set_option maxHeartbeats 180000
set_option maxRecDepth 3000
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross
set_option synthInstance.maxSize 512

variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan) (low : Nat → Bool)
    (n : Nat) {h j : Nat} (path : Path) (dep : path.length+j=h)
    (U : Control → Bool) (free0 : (subtree path dep).Independent U)
    {ell w : Nat} (he : 0<ell) (p0 : BankSlice S (Fin ell × Aux w (256*q.D) (delay q)))
    (orig0 : Nat → Space S) (g : Nat)
    (hp : 0<v.b) (zero : ∀ l t, (orig0 l).1.2.2.1 t<2^v.bits)
    (c : K) (J : Nat) (rate : Nat → Nat)
    (f : Family v S) (scan child : Nat)

local notation "AL" => Codec.all (2^h) (pool q) (2^h) (Raw.width v.bits)
local notation "One" => fun _ : Control => true
local notation "Inner" => v.maskView q j p0 orig0 g (One)
local notation "Pay" => Ribbon.Meter.mk c (2*g) g J rate
local notation "W" => v.maskedWidth q j w ell (One)
local notation "Idx" => fun i : Space S => Graph.Signed.index (Prod.fst i)
local notation "Act" => pageProduct (Family.list (localFamily f path) q low j n)



variable (good0 : 0<v.maskedWidth q h w ell U)
local notation "R" => alive v q U h good0
local notation "Map0" => full v q (subtree path dep) U free0 w he (R)
local notation "L" => Block.outside (subtree path dep) (pool q) (Raw.width v.bits) U free0 (R)
theorem frozenRows (program : Ribbon.Builder (Pay) (Inner) (Act) (scan*(W)) (child*(W)))
    :
    (freezeData v q low n path dep U free0 he p0 orig0 g hp zero c J rate f scan child good0 program).run.rows =
      (Sheet.sandwich (Map0) (program.val.across (Codec.pos (L))) rfl).rows := by
  obtain ⟨box,act,u,b⟩ := program
  rfl
#print axioms frozenRows
end EntryClock.Instance.Copies
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 180000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace
variable {B h j e W g J : ι→Nat} {S : ι→Type}
    {v : ι→Instance F.K} {q : ι→Plan} {low : ι→Nat→Bool}
    {path : ι→Path} (dep : ∀ i,(path i).length+j i=h i)
    {U : ι→Control→Bool} (free0 : ∀ i,(subtree (path i) (dep i)).Independent (U i))
    (he : ∀ i,0<e i)
    (p0 : ∀ i,BankSlice (S i) (Fin (e i) × Aux (W i) (256*(q i).D) (delay (q i))))
    (orig0 : ∀ i,Nat→Space (S i))
    (hp : ∀ i,0<(v i).b)
    (zero : ∀ i l t, (orig0 i l).1.2.2.1 t<2^(v i).bits)
    {C : ι→F.K} {rate : ι→Nat→Nat}
    (f : ∀ i,Family (v i) (S i))
    (good0 : ∀ i,0<(v i).maskedWidth (q i) (h i) (W i) (e i) (U i))
local notation "AL" => fun i=>chart (v i) (h i) (pool (q i))
local notation "One" => fun _ : Control => true
local notation "Inner" => fun i=>Instance.maskView (v i) (q i) (j i) (p0 i) (orig0 i) (g i) (One)
local notation "Pay" => fun i=>Ribbon.Meter.mk (C i) (2*g i) (g i) (J i) (rate i)
local notation "Cap" => fun i=>Instance.maskedWidth (v i) (q i) (j i) (W i) (e i) (One)
local notation "Act" => fun i=>pageProduct (Family.list (localFamily (f i) (path i)) (q i) (low i) (j i) (n i))

local notation "All" => fun i=>Codec.bank (Twin.digits (W i) 17) (fun _=>Twin.blank (W i)) (Shared.ticks (q i))
local notation "Span" => fun i=>e i*(Codec.size (shortChart (q i))*Codec.size ((All) i))

theorem freezeDataCode (prog0 : ∀ i,Ribbon.Builder ((Pay) i) ((Inner) i) ((Act) i)
    (s i*((Cap) i)) (t i*((Cap) i)))
    (lim : Small B b.size)
    (H : b.PolyWord (fun i=>2^h i)) (M : b.PolyWord (fun i=>pool (q i)))
    (D : b.PolyWord (fun i=>4*Raw.width (v i).bits))
    (P : b.PolyWord (fun i=>Raw.number (path i))) (J0 : b.PolyWord (fun i=>2^j i))
    (scale : b.PolyWord (Span)) (mask : RouteCode b (AL) U)
    (Y : BoxCode b B (fun i=>(prog0 i).val)) (fee : Small b.size (fun i=>(prog0 i).val.fee)) :
    BoxCode b B (fun i=>(freezeData (v i) (q i) (low i) (n i) (path i) (dep i) (U i)
      (free0 i) (he i) (p0 i) (orig0 i) (g i) (hp i) (zero i) (C i) (J i) (rate i)
      (f i) (s i) (t i) (good0 i) (prog0 i)).run) := by
  have Z := freezeCode dep free0 he good0 (fun i=>(prog0 i).val) lim H M D P J0 scale mask Y fee
  exact Z.congr fun i=>congrArg sequence
    (frozenRows (v i) (q i) (low i) (n i) (path i) (dep i) (U i) (free0 i) (he i)
      (p0 i) (orig0 i) (g i) (hp i) (zero i) (C i) (J i) (rate i) (f i) (s i) (t i)
      (good0 i) (prog0 i)).symm
#print axioms freezeDataCode

end
end HalitZiyaKARTALNative71.Cold
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Relocate
open Active
open EntryClock.Instance.Ribbon
variable {U n m k g : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}


theorem maskBound (rs : List Row) {g D n : Nat} {sh : Port.Shape}
    (good : Port.Good g D rs n sh) :
    ∀ r, r∈rs → ∀ j,j<r.size → ∀ e,e∈r.edges j → e.mask < D := by
  induction rs generalizing n sh with
  | nil=>simp
  | cons z zs ih=>
    intro r hr j hj e he
    rcases List.mem_cons.mp hr with eq|mem
    · subst r
      exact (good.1.2 j hj e he).2.2
    · exact ih good.2 r mem j hj e he

open Port.Translate (slide)
variable {a : ι→Nat}
theorem moveEdges {es : ι→List (Port.Edge F.K)} {M : ι→Nat}
    (limit : Small B U) (N : PolyCan mode B U s w x (fun i=>2^a i))
    (sn : Small B (fun i=>2^a i)) (D : PolyCan mode B U s w x (fun i=>2^(2*g i)))
    (sd₀ : Small B (fun i=>2^(2*g i)))
    (Y : PolyCan mode B U s edgesTy x (fun i=>edges (es i)))
    (sM : Small U M) (size : ∀ i,(es i).length ≤ M i)
    (src : ∀ i e,e∈es i → e.mask < 2^(2*g i)) :
    PolyCan mode B U s edgesTy x (fun i=>edges ((es i).map (Port.Translate.edge (slide (g i) (a i))))) := by
  let l i := (es i).length
  have sl : Small U l := sM.mono size
  refine listing (t:=edgeTy) edge _ limit (length Y (sl.trans limit)) sl
    (fun i=>List.length_map _) ?_
  let e (j:During l) := (es j.i)[j.j]'j.hj
  have read : PolyCan mode (fun j:During l=>B j.i) (fun j=>U j.i) (p s w) edgeTy
      (fun j=>(x j.i,j.j)) (fun j=>edge (e j)) :=
    ((lift Y l).look Can.second).congr (fun j=>listPick _ _ _ _ j.hj)
  have mask : Small (fun j:During l=>B j.i) (fun j=>(e j).mask) :=
    (sd₀.reindex During.i).mono (fun j=>Nat.le_of_lt (src j.i (e j) (List.getElem_mem j.hj)))
  have mult := mask.mul (sn.reindex During.i)
  have v := read.snd.fst.wmul (lift N l) mult
  have z := v.wmod (lift D l) mult.mod
  refine (read.fst.pair (z.pair read.snd.snd)).congr ?_
  intro j
  rw [List.getElem_map]
  rfl

theorem moveOne {r : ι→Row} {M : ι→Nat}
    (limit : Small B U) (N : PolyCan mode B U s w x (fun i=>2^a i))
    (sn : Small B (fun i=>2^a i)) (D : PolyCan mode B U s w x (fun i=>2^(2*g i)))
    (sd₀ : Small B (fun i=>2^(2*g i)))
    (Y : PolyCan mode B U s rowTy x (fun i=>opcode (r i)))
    (sM : Small U M) (size : ∀ i,single (r i) ≤ M i)
    (src : ∀ i j, j<(r i).size → ∀ e∈(r i).edges j,e.mask < 2^(2*g i)) :
    PolyCan mode B U s rowTy x (fun i=>opcode (Port.Translate.row (slide (g i) (a i)) (r i))) := by
  let d i := (r i).size
  have sd : Small U d := sM.mono fun i=>Nat.le_trans (Nat.le_add_right ..) (size i)
  have E : PolyCan mode (fun j:During d=>B j.i) (fun j=>U j.i) (p s w) edgesTy
      (fun j=>(x j.i,j.j)) (fun j=>edges ((r j.i).edges j.j)) := by
    refine ((lift Y.snd.snd d).look Can.second).congr ?_
    intro j
    change (net (r j.i)).look j.j edgesTy.pad = _
    rw [net,Tape.look_tab,ite_eq_left j.hj]
  have out := moveEdges (limit.reindex During.i) (lift N d) (sn.reindex During.i)
    (lift D d) (sd₀.reindex During.i) E
    (sM.reindex During.i)
    (fun j=>Nat.le_trans (entryBound (fun i=>((r j.i).edges i).length) j.hj)
      (Nat.le_trans (Nat.le_add_left ..) (size j.i)))
    (fun j=>src j.i _ j.hj)
  have D : PolyCan mode B U s w x d := Y.snd.snd.len (sd.trans limit)
  exact Y.fst.pair (Y.snd.fst.pair
    (PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges ((Port.Translate.row (slide (g i) (a i)) (r i)).edges j)) D out
      (sd.trans limit) sd))
#print axioms moveOne

end Relocate
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool} {cl : Paint}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Relocate
open Active
open EntryClock.Instance.Ribbon
variable {U n m k g : ι→Nat}
  {A : ∀ i, Port.Box F.K (2*g i) (m i) (g i)} {a : ι→Nat}

theorem place (limit : Small B U) (N : PolyCan mode B U s w x (fun i=>2^a i))
    (sn : Small B (fun i=>2^a i)) (D : PolyCan mode B U s w x (fun i=>2^(2*g i)))
    (sd₀ : Small B (fun i=>2^(2*g i)))
    (Y : Code mode B U s x A) (sa : Small U (fun i=>(A i).fee)) :
    Code mode B U s x (fun i=>Port.Translate.placeBox (a i) (A i)) := by
  let len i := (A i).rows.length
  have sl : Small U len := sa.mono fun _=>Rows.Raw.listSize _
  have L := length (t:=rowTy) (f:=opcode) (ys:=fun i=>(A i).rows) Y (sl.trans limit)
  let r (j:During len) := (A j.i).rows[j.j]'j.hj
  have read : PolyCan mode (fun j:During len=>B j.i) (fun j=>U j.i) (p s w) rowTy
      (fun j=>(x j.i,j.j)) (fun j=>opcode (r j)) :=
    ((lift Y len).look Can.second).congr (fun j=>listPick _ _ _ _ j.hj)
  have mx (j:During len) : single (r j) ≤ (A j.i).fee := by
    have eq := chargeRead (A j.i).rows (Port.scans 1) j.hj
    have le := entryBound (chargeAt (A j.i).rows (Port.scans 1)) j.hj
    rw [eq,←nativeTotal,chargeTotal,Port.scans,Nat.one_mul] at le
    exact le
  have z := moveOne (limit.reindex During.i) (lift N len) (sn.reindex During.i)
    (lift D len) (sd₀.reindex During.i) read (sa.reindex During.i) mx
    (fun j=>maskBound _ (A j.i).good _ (List.getElem_mem j.hj))
  refine listing (t:=rowTy) opcode _ limit L sl (fun _=>List.length_map _) (z.congr ?_)
  intro j
  simp only [Port.Translate.placeBox,List.getElem_map,r]
#print axioms place
end Relocate
end
end HalitZiyaKARTALNative71
end


section
set_option maxHeartbeats 350000
set_option maxRecDepth 2500
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid.Wire
open PhaseClock Shared KeySpace.Contact KeySpace PaperCompact PaperCompact.Cross
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (g off : Nat)

variable (v : Instance K) (q : Plan) (h : Nat) {w ell : Nat}
    (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q))) (origin : Nat → Space S)
    (c : K) (J : Nat) (rate : Nat → Nat) (U : Control → Bool)
local notation "Pay" => Ribbon.Meter.mk c (2*g) g J rate
local notation "View" => v.maskView q h p origin g U


theorem transportRows {A B : Op K (Space S)} {fee cost : Nat}
    (step : Transport g off A B) (body : Ribbon.Builder (Pay) (View) A fee cost) :
    (transportData g off v q h p origin c J rate U step body).val.rows =
      (Port.Translate.placeBox off body.val).rows := by
  obtain ⟨box,act,fees,calls⟩ := body
  rfl

theorem castRows {X : Type} {k n : Nat} {s : Ribbon.Meter K} {A : Op K X} {fee cost : Nat}
    {D : Ribbon.View K X k} {E : Ribbon.View K X n} (e : k=n) (t : HEq D E)
    (body : Ribbon.Builder s D A fee cost) :
    (Ribbon.Builder.castView e t body).val.rows = body.val.rows := by
  subst n;have h := eq_of_heq t;subst E;rfl
end EntryClock.Instance.Copies
namespace EntryClock.Instance.Copies
open Lean.Grind Graph Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace.Contact KeySpace
open PaperCompact PaperCompact.Cross
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
open OccupiedCube.Substitute Graph.Signed.Stationary.Grid.Wire
set_option synthInstance.maxSize 512
variable {K S : Type} [CommRing K] (v : Instance K) (q : Plan) (low : Nat → Bool) (n : Nat)
    {ell w g : Nat} (p : BankSlice S (Fin ell × Aux w (256*q.D) (delay q)))
    (origin : Nat → Space S) (c : K) (J : Nat) (rate : Nat → Nat)
    (f : Family v S) (R : Nat)
local notation "All" => Codec.bank (Twin.digits w 17) (fun _ => Twin.blank w) (Shared.ticks q)
local notation "X0" => 2^(160+697*q.b)+16
local notation "Y0" => 16*Shared.ticks q*304*(J*rate w)
local notation "Pay" => Ribbon.Meter.mk c (2*g) g J rate


theorem recost {X : Type} {m u v x y : Nat} {s : Ribbon.Meter K} {A : Op K X}
    {D : Ribbon.View K X m}
    (e : u=x) (d : v=y)
    (a : Ribbon.Builder s D A u v = Ribbon.Builder s D A x v)
    (b : Ribbon.Builder s D A x v = Ribbon.Builder s D A x y)
    (z : Ribbon.Builder s D A x y) : (a.mpr (b.mpr z)).val = z.val := by
  subst x;subst y;rfl

theorem smallerRows {h : Nat} (steps : LocalPages v q low n f w g h)
    (smaller : ∀ j, 0<j → j<h → BuiltProduct v q low n p origin c J rate f R g j)
    (path : Path) (j : Nat) (pos : 0<path.length) (dep : path.length+j=h)
    (high : 7≤j) (rich : 32*Series.density n≤2^j) (many : 242≤Series.density n*2^j) :
    (smallerData v q low n p origin c J rate f R steps smaller
      path j pos dep high rich many).val.rows =
    (Port.Translate.placeBox (displacement v w path j) (smaller j (by omega) (by omega)).val).rows := by
  unfold smallerData
  dsimp only
  erw [transportRows]
  change List.map _ _ = List.map _ _
  erw [castRows]
  let raw := Codec.all (2^j) (pool q) (2^j) (Raw.width v.bits)
  let ref := ell*(Codec.size (shortChart q)*(Codec.size (All)*raw.size))
  let m := v.maskedWidth q j w ell (fun _=>true)
  have width : m=ref := by
    unfold m
    rw [v.poolMaskSize,List.filter_eq_self.mpr (by intro i _; rfl)]
    exact v.poolChartSize q j w ell
  have a : 192*R*(X0)*m=192*R*(2^(160+697*q.b)*ref+16*ref) := by
    rw [width,Nat.mul_assoc, Nat.add_mul]
  have b : 192*R*(Y0)*m=192*R*(16*Shared.ticks q*304*(J*ref*rate w)) := by
    rw [width];ac_rfl
  erw [recost (s:=Pay) (D:=v.labelView q low j n p (usedRadius j n (0-(ell-1))) origin g)
    (A:=pageProduct (f.list q low j n)) a b]
#print axioms smallerRows
end EntryClock.Instance.Copies
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 420000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

variable {B h j g off : ι→Nat}

theorem ambientPow (lim : Small B b.size) (k : b.PolyWord n)
    (wide : Small B (fun i=>2^n i)) :
    PolyCan mode B b.size b.tray w b.env (fun i=>2^n i) := by
  let a : Bench mode ι := ⟨B,b.tray,b.env⟩
  have t : a.WordIn b.size n := ⟨PolyCan.weaken k.dry lim (Small.self _),k.small.trans lim⟩
  exact (t.twoPow k.small wide).dry

theorem place (lim : Small B b.size) (G : b.PolyWord g)
    (wide : Small B (fun i=>2^g i)) (A : b.PolyWord off) (ok : ∀ i,off i≤g i)
    {z : ∀ i,Port.Box F.K (2*g i) (m i) (g i)} (Y : BoxCode b B z)
    (sf : Small b.size (fun i=>(z i).fee)) :
    BoxCode b B (fun i=>Port.Translate.placeBox (off i) (z i)) := by
  have a : Small B (fun i=>2^off i) :=
    wide.mono fun i=>Nat.pow_le_pow_right (by decide) (ok i)
  have d : Small B (fun i=>2^(2*g i)) :=
    (wide.mul wide).mono fun i=>by rw [Nat.two_mul,Nat.pow_add];exact Nat.le_refl _
  exact Relocate.place lim (ambientPow lim A a) a
    (ambientPow lim ((WordIn.wc 2).mul G) d) d Y sf
#print axioms place

end
end HalitZiyaKARTALNative71.Cold
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 420000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace
variable {B h j e W g J : ι→Nat} {S : ι→Type}
    {v : ι→Instance F.K} {q : ι→Plan} {low : ι→Nat→Bool}
    {path : ι→Path} (dep : ∀ i,(path i).length+j i=h i)
    {U : ι→Control→Bool} (free0 : ∀ i,(subtree (path i) (dep i)).Independent (U i))
    (he : ∀ i,0<e i)
    (p0 : ∀ i,BankSlice (S i) (Fin (e i) × Aux (W i) (256*(q i).D) (delay (q i))))
    (orig0 : ∀ i,Nat→Space (S i))
    (hp : ∀ i,0<(v i).b)
    (zero : ∀ i l t, (orig0 i l).1.2.2.1 t<2^(v i).bits)
    {C : ι→F.K} {rate : ι→Nat→Nat}
    (f : ∀ i,Family (v i) (S i))
    (good0 : ∀ i,0<(v i).maskedWidth (q i) (h i) (W i) (e i) (U i))
local notation "AL" => fun i=>chart (v i) (h i) (pool (q i))
local notation "One" => fun _ : Control => true
local notation "Inner" => fun i=>Instance.maskView (v i) (q i) (j i) (p0 i) (orig0 i) (g i) (One)
local notation "Pay" => fun i=>Ribbon.Meter.mk (C i) (2*g i) (g i) (J i) (rate i)
local notation "Cap" => fun i=>Instance.maskedWidth (v i) (q i) (j i) (W i) (e i) (One)
local notation "Act" => fun i=>pageProduct (Family.list (localFamily (f i) (path i)) (q i) (low i) (j i) (n i))

local notation "All" => fun i=>Codec.bank (Twin.digits (W i) 17) (fun _=>Twin.blank (W i)) (Shared.ticks (q i))
local notation "Span" => fun i=>e i*(Codec.size (shortChart (q i))*Codec.size ((All) i))


variable {R₀ : ι→Nat}
    (steps : ∀ i, LocalPages (v i) (q i) (low i) (n i) (f i) (W i) (g i) (h i))
    (smaller : ∀ i t₀,0<t₀→t₀<h i→BuiltProduct (v i) (q i) (low i) (n i)
      (p0 i) (orig0 i) (C i) (J i) (rate i) (f i) (R₀ i) (g i) t₀)
    (pos : ∀ i,0<(path i).length) (high : ∀ i,7≤j i)
    (rich : ∀ i,32*Wire.Series.density (n i)≤2^j i) (many : ∀ i,242≤Wire.Series.density (n i)*2^j i)
local notation "Offset" => fun i=>displacement (v i) (W i) (path i) (j i)
local notation "Slots" => fun i=>2^(2*Instance.b (v i)+64*Instance.m (v i))
local notation "Small0" => fun i=>smallerData (v i) (q i) (low i) (n i) (p0 i) (orig0 i)
    (C i) (J i) (rate i) (f i) (R₀ i) (steps i) (smaller i)
    (path i) (j i) (pos i) (dep i) (high i) (rich i) (many i)

theorem smallerCode (hj : ∀ i,0<j i) (lt : ∀ i,j i<h i)
    (lim : Small B b.size) (G : b.PolyWord g) (wide : Small B (fun i=>2^g i))
    (P : b.PolyWord (fun i=>Raw.number (path i))) (J0 : b.PolyWord (fun i=>2^j i))
    (W0 : b.PolyWord W) (T : b.PolyWord (Slots))
    (room : ∀ i,W i*(2^h i*(Slots) i)≤g i)
    (Y : BoxCode b B (fun i=>(smaller i (j i) (hj i) (lt i)).val))
    (fee : Small b.size (fun i=>(smaller i (j i) (hj i) (lt i)).val.fee)) :
    BoxCode b B (fun i=>((Small0) i).val) ∧ Small b.size (fun i=>((Small0) i).val.fee) := by
  have A : b.PolyWord (Offset) := W0.mul ((P.mul J0).mul T)
  have R (i:ι) : (Offset) i≤g i :=
    Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.le_trans (Nat.le_add_right ..) (subtree (path i) (dep i)).fits))) (room i)
  have H := place lim G wide A R Y fee
  let y i := (smaller i (j i) (hj i) (lt i)).val
  have eq (i:ι) : ((Small0) i).val.rows = (Port.Translate.placeBox ((Offset) i) (y i)).rows :=
    smallerRows (v i) (q i) (low i) (n i) (p0 i) (orig0 i) (C i) (J i) (rate i)
      (f i) (R₀ i) (steps i) (smaller i) (path i) (j i) (pos i) (dep i)
      (high i) (rich i) (many i)
  exact ⟨H.congr fun i=>congrArg sequence (eq i).symm,
    fee.mono fun i=>Nat.le_of_eq ((congrArg (Port.bill (Port.scans 1)) (eq i)).trans
      (Port.Translate.billSame ((Offset) i) (y i) 1 id).1)⟩
#print axioms smallerCode

end
end HalitZiyaKARTALNative71.Cold
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 420000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace
variable {B h j e W g J : ι→Nat} {S : ι→Type}
    {v : ι→Instance F.K} {q : ι→Plan} {low : ι→Nat→Bool}
    {path : ι→Path} (dep : ∀ i,(path i).length+j i=h i)
    {U : ι→Control→Bool} (free0 : ∀ i,(subtree (path i) (dep i)).Independent (U i))
    (he : ∀ i,0<e i)
    (p0 : ∀ i,BankSlice (S i) (Fin (e i) × Aux (W i) (256*(q i).D) (delay (q i))))
    (orig0 : ∀ i,Nat→Space (S i))
    (hp : ∀ i,0<(v i).b)
    (zero : ∀ i l t, (orig0 i l).1.2.2.1 t<2^(v i).bits)
    {C : ι→F.K} {rate : ι→Nat→Nat}
    (f : ∀ i,Family (v i) (S i))
    (good0 : ∀ i,0<(v i).maskedWidth (q i) (h i) (W i) (e i) (U i))
local notation "AL" => fun i=>chart (v i) (h i) (pool (q i))
local notation "One" => fun _ : Control => true
local notation "Inner" => fun i=>Instance.maskView (v i) (q i) (j i) (p0 i) (orig0 i) (g i) (One)
local notation "Pay" => fun i=>Ribbon.Meter.mk (C i) (2*g i) (g i) (J i) (rate i)
local notation "Cap" => fun i=>Instance.maskedWidth (v i) (q i) (j i) (W i) (e i) (One)
local notation "Act" => fun i=>pageProduct (Family.list (localFamily (f i) (path i)) (q i) (low i) (j i) (n i))

local notation "All" => fun i=>Codec.bank (Twin.digits (W i) 17) (fun _=>Twin.blank (W i)) (Shared.ticks (q i))
local notation "Span" => fun i=>e i*(Codec.size (shortChart (q i))*Codec.size ((All) i))


variable {R₀ : ι→Nat}
    (steps : ∀ i, LocalPages (v i) (q i) (low i) (n i) (f i) (W i) (g i) (h i))
    (smaller : ∀ i t₀,0<t₀→t₀<h i→BuiltProduct (v i) (q i) (low i) (n i)
      (p0 i) (orig0 i) (C i) (J i) (rate i) (f i) (R₀ i) (g i) t₀)
    (pos : ∀ i,0<(path i).length) (high : ∀ i,7≤j i)
    (rich : ∀ i,32*Wire.Series.density (n i)≤2^j i) (many : ∀ i,242≤Wire.Series.density (n i)*2^j i)
local notation "Offset" => fun i=>displacement (v i) (W i) (path i) (j i)
local notation "Slots" => fun i=>2^(2*Instance.b (v i)+64*Instance.m (v i))
local notation "Small0" => fun i=>smallerData (v i) (q i) (low i) (n i) (p0 i) (orig0 i)
    (C i) (J i) (rate i) (f i) (R₀ i) (steps i) (smaller i)
    (path i) (j i) (pos i) (dep i) (high i) (rich i) (many i)

local notation "Rate₀" => fun i=>192*R₀ i*(2^(160+697*Plan.b (q i))+16)
local notation "Rate₁" => fun i=>192*R₀ i*(16*Shared.ticks (q i)*304*(J i*rate i (W i)))
theorem lowerCode (hj : ∀ i,0<j i) (lt : ∀ i,j i<h i)
    (lim : Small B b.size) (G : b.PolyWord g) (wide : Small B (fun i=>2^g i))
    (H : b.PolyWord (fun i=>2^h i)) (M : b.PolyWord (fun i=>pool (q i)))
    (D : b.PolyWord (fun i=>4*Raw.width (v i).bits))
    (P : b.PolyWord (fun i=>Raw.number (path i))) (J0 : b.PolyWord (fun i=>2^j i))
    (scale : b.PolyWord (Span)) (mask : RouteCode b (AL) U)
    (W0 : b.PolyWord W) (T : b.PolyWord (Slots))
    (room : ∀ i,W i*(2^h i*(Slots) i)≤g i)
    (Y : BoxCode b B (fun i=>(smaller i (j i) (hj i) (lt i)).val))
    (fee : Small b.size (fun i=>(smaller i (j i) (hj i) (lt i)).val.fee)) :
    BoxCode b B (fun i=>(freezeData (v i) (q i) (low i) (n i) (path i) (dep i) (U i)
      (free0 i) (he i) (p0 i) (orig0 i) (g i) (hp i) (zero i) (C i) (J i) (rate i)
      (f i) ((Rate₀) i) ((Rate₁) i) (good0 i) ((Small0) i)).run) := by
  have y := smallerCode dep p0 orig0 f steps smaller pos high rich many
    hj lt lim G wide P J0 W0 T room Y fee
  exact freezeDataCode (s:=Rate₀) (t:=Rate₁) (low:=low) (n:=n) (C:=C) (J:=J)
    (rate:=rate) (g:=g) dep free0 he p0 orig0 hp zero f good0 (Small0)
    lim H M D P J0 scale mask y.1 y.2
#print axioms lowerCode

end
end HalitZiyaKARTALNative71.Cold
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 580000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace
variable {B h j e W g J : ι→Nat} {S : ι→Type}
    {v : ι→Instance F.K} {q : ι→Plan} {low : ι→Nat→Bool}
    {path : ι→Path} (dep : ∀ i,(path i).length+j i=h i)
    {U : ι→Control→Bool} (free0 : ∀ i,(subtree (path i) (dep i)).Independent (U i))
    (he : ∀ i,0<e i)
    (p0 : ∀ i,BankSlice (S i) (Fin (e i) × Aux (W i) (256*(q i).D) (delay (q i))))
    (orig0 : ∀ i,Nat→Space (S i))
    (hp : ∀ i,0<(v i).b)
    (zero : ∀ i l t, (orig0 i l).1.2.2.1 t<2^(v i).bits)
    {C : ι→F.K} {rate : ι→Nat→Nat}
    (f : ∀ i,Family (v i) (S i))
    (good0 : ∀ i,0<(v i).maskedWidth (q i) (h i) (W i) (e i) (U i))
local notation "AL" => fun i=>chart (v i) (h i) (pool (q i))
local notation "One" => fun _ : Control => true
local notation "Inner" => fun i=>Instance.maskView (v i) (q i) (j i) (p0 i) (orig0 i) (g i) (One)
local notation "Pay" => fun i=>Ribbon.Meter.mk (C i) (2*g i) (g i) (J i) (rate i)
local notation "Cap" => fun i=>Instance.maskedWidth (v i) (q i) (j i) (W i) (e i) (One)
local notation "Act" => fun i=>pageProduct (Family.list (localFamily (f i) (path i)) (q i) (low i) (j i) (n i))

local notation "All" => fun i=>Codec.bank (Twin.digits (W i) 17) (fun _=>Twin.blank (W i)) (Shared.ticks (q i))
local notation "Span" => fun i=>e i*(Codec.size (shortChart (q i))*Codec.size ((All) i))


variable {R₀ : ι→Nat}
    (steps : ∀ i, LocalPages (v i) (q i) (low i) (n i) (f i) (W i) (g i) (h i))
    (smaller : ∀ i t₀,0<t₀→t₀<h i→BuiltProduct (v i) (q i) (low i) (n i)
      (p0 i) (orig0 i) (C i) (J i) (rate i) (f i) (R₀ i) (g i) t₀)
    (pos : ∀ i,0<(path i).length) (high : ∀ i,7≤j i)
    (rich : ∀ i,32*Wire.Series.density (n i)≤2^j i) (many : ∀ i,242≤Wire.Series.density (n i)*2^j i)
local notation "Offset" => fun i=>displacement (v i) (W i) (path i) (j i)
local notation "Slots" => fun i=>2^(2*Instance.b (v i)+64*Instance.m (v i))
local notation "Small0" => fun i=>smallerData (v i) (q i) (low i) (n i) (p0 i) (orig0 i)
    (C i) (J i) (rate i) (f i) (R₀ i) (steps i) (smaller i)
    (path i) (j i) (pos i) (dep i) (high i) (rich i) (many i)

local notation "Rate₀" => fun i=>192*R₀ i*(2^(160+697*Plan.b (q i))+16)
local notation "Rate₁" => fun i=>192*R₀ i*(16*Shared.ticks (q i)*304*(J i*rate i (W i)))

theorem childFee (hj : ∀ i,0<j i) (lt : ∀ i,j i<h i)
    (H : b.PolyWord (fun i=>2^h i)) (M : b.PolyWord (fun i=>pool (q i)))
    (D : b.PolyWord (fun i=>4*Raw.width (v i).bits)) (J0 : b.PolyWord (fun i=>2^j i))
    (scale : b.PolyWord (Span)) (raw : Small b.size (fun i=>((AL) i).size))
    (scan : Small b.size (Rate₀)) :
    Small b.size (fun i=>(smaller i (j i) (hj i) (lt i)).val.fee) := by
  have z : Geometry b (fun i=>2^h i) (fun i=>pool (q i)) (fun i=>Raw.width (v i).bits) :=
    ⟨H,M,D,raw⟩
  have c := z.slice J0 (fun i=>Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (lt i)))
  refine (scan.mul (scale.mul c.raw).small).mono ?_
  intro i
  have t := (smaller i (j i) (hj i) (lt i)).property.2.1
  refine Nat.le_trans t (Nat.le_of_eq ?_)
  simp only [Nat.mul_add,Nat.add_mul,Cold.count,Cold.data,Nat.mul_assoc]
#print axioms childFee

end
end HalitZiyaKARTALNative71.Cold
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 580000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace
variable {B h j e W g J : ι→Nat} {S : ι→Type}
    {v : ι→Instance F.K} {q : ι→Plan} {low : ι→Nat→Bool}
    {path : ι→Path} (dep : ∀ i,(path i).length+j i=h i)
    {U : ι→Control→Bool} (free0 : ∀ i,(subtree (path i) (dep i)).Independent (U i))
    (he : ∀ i,0<e i)
    (p0 : ∀ i,BankSlice (S i) (Fin (e i) × Aux (W i) (256*(q i).D) (delay (q i))))
    (orig0 : ∀ i,Nat→Space (S i))
    (hp : ∀ i,0<(v i).b)
    (zero : ∀ i l t, (orig0 i l).1.2.2.1 t<2^(v i).bits)
    {C : ι→F.K} {rate : ι→Nat→Nat}
    (f : ∀ i,Family (v i) (S i))
    (good0 : ∀ i,0<(v i).maskedWidth (q i) (h i) (W i) (e i) (U i))
local notation "AL" => fun i=>chart (v i) (h i) (pool (q i))
local notation "One" => fun _ : Control => true
local notation "Inner" => fun i=>Instance.maskView (v i) (q i) (j i) (p0 i) (orig0 i) (g i) (One)
local notation "Pay" => fun i=>Ribbon.Meter.mk (C i) (2*g i) (g i) (J i) (rate i)
local notation "Cap" => fun i=>Instance.maskedWidth (v i) (q i) (j i) (W i) (e i) (One)
local notation "Act" => fun i=>pageProduct (Family.list (localFamily (f i) (path i)) (q i) (low i) (j i) (n i))

local notation "All" => fun i=>Codec.bank (Twin.digits (W i) 17) (fun _=>Twin.blank (W i)) (Shared.ticks (q i))
local notation "Span" => fun i=>e i*(Codec.size (shortChart (q i))*Codec.size ((All) i))


variable {R₀ : ι→Nat}
    (steps : ∀ i, LocalPages (v i) (q i) (low i) (n i) (f i) (W i) (g i) (h i))
    (smaller : ∀ i t₀,0<t₀→t₀<h i→BuiltProduct (v i) (q i) (low i) (n i)
      (p0 i) (orig0 i) (C i) (J i) (rate i) (f i) (R₀ i) (g i) t₀)
    (pos : ∀ i,0<(path i).length) (high : ∀ i,7≤j i)
    (rich : ∀ i,32*Wire.Series.density (n i)≤2^j i) (many : ∀ i,242≤Wire.Series.density (n i)*2^j i)
local notation "Offset" => fun i=>displacement (v i) (W i) (path i) (j i)
local notation "Slots" => fun i=>2^(2*Instance.b (v i)+64*Instance.m (v i))
local notation "Small0" => fun i=>smallerData (v i) (q i) (low i) (n i) (p0 i) (orig0 i)
    (C i) (J i) (rate i) (f i) (R₀ i) (steps i) (smaller i)
    (path i) (j i) (pos i) (dep i) (high i) (rich i) (many i)

local notation "Rate₀" => fun i=>192*R₀ i*(2^(160+697*Plan.b (q i))+16)
local notation "Rate₁" => fun i=>192*R₀ i*(16*Shared.ticks (q i)*304*(J i*rate i (W i)))

local notation "SData" => fun i=>smallerData (v i) (q i) (low i) (n i) (p0 i) (orig0 i)
    (C i) (J i) (rate i) (f i) (R₀ i) (steps i) (smaller i)
local notation "Plans₀" => fun i=>buildPositive (v i) (q i) (low i) (n i) (he i) (p0 i)
    (orig0 i) (g i) (hp i) (zero i) (C i) (J i) (rate i) (f i)
    ((Rate₀) i) ((Rate₁) i) ((SData) i)
local notation "Jobs" => fun i=>Outer.physical (v i) (q i) (low i) (n i) (he i) (p0 i)
    (orig0 i) (g i) (hp i) (zero i) (C i) (J i) (rate i) (f i)
    ((Rate₀) i) ((Rate₁) i) (h i) ((Plans₀) i)

open PaperCompact.LocalProduct Instance.Ribbon
theorem coldReady
    (lim : Small B b.size) (G : b.PolyWord g) (wide : Small B (fun i=>2^g i))
    (H : b.PolyWord (fun i=>2^h i)) (M : b.PolyWord (fun i=>pool (q i)))
    (D : b.PolyWord (fun i=>4*Raw.width (v i).bits))
    (scale : b.PolyWord (Span)) (scan : Small b.size (Rate₀))
    (W0 : b.PolyWord W) (T : b.PolyWord (Slots))
    (room : ∀ i,W i*(2^h i*(Slots) i)≤g i)
    (Y : ∀ j:ι→Nat, ∀ (hj : ∀ i,0<j i) (lt : ∀ i,j i<h i), b.PolyWord j →
      BoxCode b B (fun i=>(smaller i (j i) (hj i) (lt i)).val)) :
    Outer.ColdReady b B (Jobs) := by
  intro z t k₀ d eq lower sel live₀ num _ K K2 _ actual
  let r i := (z i).p₀
  let path i := (!t)::r i
  let U i := gate ((v i).load (low i) (h i) (n i) (t::r i)) (d i)
  have dep (i:ι) : (r i).length+(k₀ i+1)=h i := by rw [←eq i];exact (z i).dep
  have E (i:ι) : (path i).length+k₀ i=h i := by
    rw [←dep i]; exact Nat.succ_add .. |>.trans (Nat.add_succ ..).symm
  have s (i:ι) : (z i).d≤2^(k₀ i+1) := by rw [←eq i];exact lower i
  have a (i:ι) : 16^3*Wire.Series.density (n i)^2*2^(k₀ i+1)≤(z i).d^3 := by
    rw [←eq i];exact (z i).room
  have c (i:ι) : 484*2^(k₀ i+1)≤Wire.Series.density (n i)*(z i).d^2 := by
    rw [←eq i];exact (z i).base
  have rich i := childDensity (a i) (s i)
  have many i := childSize (c i) (s i)
  have high i := childHeight (rich i) (many i)
  have pos i : 0<k₀ i := Nat.lt_of_lt_of_le (by decide : 0<7) (high i)
  have lt (i:ι) : k₀ i<h i :=
    Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq (dep i))
  have free₀ (i:ι) : (subtree (path i) (E i)).Independent (U i) :=
    oppositeIndependent (v i) (low i) (n i) (r i) t (dep i) (d i)
  have P : b.PolyWord (fun i=>Raw.number (path i)) :=
    ((WordIn.wc 2).mul num).add (.wc (!t).toNat)
  have fee := childFee (g:=g) (J:=J) (rate:=rate) (C:=C) (R₀:=R₀) (low:=low) (n:=n) p0 orig0 f smaller pos lt H M D K2 scale actual.raw.small scan
  exact lowerCode (v:=v) (q:=q) (C:=C) (J:=J) (rate:=rate) (g:=g) (low:=low)
    (h:=h) (j:=k₀) (path:=path) (R₀:=R₀) (n:=n) E free₀ he p0 orig0 hp zero f live₀
    steps smaller (fun _=>Nat.succ_pos _) high rich many pos lt lim G wide
    H M D P K2 scale actual.route W0 T room (Y k₀ pos lt K) fee
#print axioms coldReady

end
end HalitZiyaKARTALNative71.Cold
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 580000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace
variable {B h j e W g J : ι→Nat} {S : ι→Type}
    {v : ι→Instance F.K} {q : ι→Plan} {low : ι→Nat→Bool}
    {path : ι→Path} (dep : ∀ i,(path i).length+j i=h i)
    {U : ι→Control→Bool} (free0 : ∀ i,(subtree (path i) (dep i)).Independent (U i))
    (he : ∀ i,0<e i)
    (p0 : ∀ i,BankSlice (S i) (Fin (e i) × Aux (W i) (256*(q i).D) (delay (q i))))
    (orig0 : ∀ i,Nat→Space (S i))
    (hp : ∀ i,0<(v i).b)
    (zero : ∀ i l t, (orig0 i l).1.2.2.1 t<2^(v i).bits)
    {C : ι→F.K} {rate : ι→Nat→Nat}
    (f : ∀ i,Family (v i) (S i))
    (good0 : ∀ i,0<(v i).maskedWidth (q i) (h i) (W i) (e i) (U i))
local notation "AL" => fun i=>chart (v i) (h i) (pool (q i))
local notation "One" => fun _ : Control => true
local notation "Inner" => fun i=>Instance.maskView (v i) (q i) (j i) (p0 i) (orig0 i) (g i) (One)
local notation "Pay" => fun i=>Ribbon.Meter.mk (C i) (2*g i) (g i) (J i) (rate i)
local notation "Cap" => fun i=>Instance.maskedWidth (v i) (q i) (j i) (W i) (e i) (One)
local notation "Act" => fun i=>pageProduct (Family.list (localFamily (f i) (path i)) (q i) (low i) (j i) (n i))

local notation "All" => fun i=>Codec.bank (Twin.digits (W i) 17) (fun _=>Twin.blank (W i)) (Shared.ticks (q i))
local notation "Span" => fun i=>e i*(Codec.size (shortChart (q i))*Codec.size ((All) i))


variable {R₀ : ι→Nat}
    (steps : ∀ i, LocalPages (v i) (q i) (low i) (n i) (f i) (W i) (g i) (h i))
    (smaller : ∀ i t₀,0<t₀→t₀<h i→BuiltProduct (v i) (q i) (low i) (n i)
      (p0 i) (orig0 i) (C i) (J i) (rate i) (f i) (R₀ i) (g i) t₀)
    (pos : ∀ i,0<(path i).length) (high : ∀ i,7≤j i)
    (rich : ∀ i,32*Wire.Series.density (n i)≤2^j i) (many : ∀ i,242≤Wire.Series.density (n i)*2^j i)
local notation "Offset" => fun i=>displacement (v i) (W i) (path i) (j i)
local notation "Slots" => fun i=>2^(2*Instance.b (v i)+64*Instance.m (v i))
local notation "Small0" => fun i=>smallerData (v i) (q i) (low i) (n i) (p0 i) (orig0 i)
    (C i) (J i) (rate i) (f i) (R₀ i) (steps i) (smaller i)
    (path i) (j i) (pos i) (dep i) (high i) (rich i) (many i)

local notation "Rate₀" => fun i=>192*R₀ i*(2^(160+697*Plan.b (q i))+16)
local notation "Rate₁" => fun i=>192*R₀ i*(16*Shared.ticks (q i)*304*(J i*rate i (W i)))

local notation "SData" => fun i=>smallerData (v i) (q i) (low i) (n i) (p0 i) (orig0 i)
    (C i) (J i) (rate i) (f i) (R₀ i) (steps i) (smaller i)
local notation "Plans₀" => fun i=>buildPositive (v i) (q i) (low i) (n i) (he i) (p0 i)
    (orig0 i) (g i) (hp i) (zero i) (C i) (J i) (rate i) (f i)
    ((Rate₀) i) ((Rate₁) i) ((SData) i)
local notation "Jobs" => fun i=>Outer.physical (v i) (q i) (low i) (n i) (he i) (p0 i)
    (orig0 i) (g i) (hp i) (zero i) (C i) (J i) (rate i) (f i)
    ((Rate₀) i) ((Rate₁) i) (h i) ((Plans₀) i)

open PaperCompact.LocalProduct Instance.Ribbon
theorem coldSupply
    (lim : Small B b.size) (G : b.PolyWord g) (wide : Small B (fun i=>2^g i))
    (H : b.PolyWord (fun i=>2^h i)) (M : b.PolyWord (fun i=>pool (q i)))
    (D : b.PolyWord (fun i=>4*Raw.width (v i).bits))
    (scale : b.PolyWord (Span)) (scan : Small b.size (Rate₀))
    (W0 : b.PolyWord W) (T : b.PolyWord (Slots))
    (room : ∀ i,W i*(2^h i*(Slots) i)≤g i)
    (Y : Earlier b B h (fun i j hj lt=>(smaller i j hj lt).val.rows)) :
    ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
      c.size=(fun i=>b.size (u i)) →
      Outer.ColdReady c (fun i=>B (u i)) (fun i=>(Jobs) (u i)) := by
  intro κ c u link same
  have lm : Small (fun i=>B (u i)) c.size := by rw [same];exact lim.reindex u
  exact coldReady (h:=fun i=>h (u i)) (W:=fun i=>W (u i)) (n:=fun i=>n (u i))
    (v:=fun i=>v (u i)) (q:=fun i=>q (u i)) (J:=fun i=>J (u i)) (g:=fun i=>g (u i))
    (e:=fun i=>e (u i)) (B:=fun i=>B (u i)) (C:=fun i=>C (u i))
    (S:=fun i=>S (u i)) (rate:=fun i=>rate (u i))
    (low:=fun i=>low (u i)) (R₀:=fun i=>R₀ (u i))
    (fun i=>he (u i)) (fun i=>p0 (u i)) (fun i=>orig0 (u i)) (fun i=>hp (u i))
    (fun i=>zero (u i)) (fun i=>f (u i)) (fun i=>steps (u i)) (fun i=>smaller (u i))
    lm (draw link G) (wide.reindex u) (draw link H) (draw link M) (draw link D)
    (draw link scale) ((scan.reindex u).trans link.size) (draw link W0) (draw link T)
    (fun i=>room (u i)) (Y link same)
#print axioms coldSupply

end
end HalitZiyaKARTALNative71.Cold
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 1400000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace
variable {B h j e W g J : ι→Nat} {S : ι→Type}
    {v : ι→Instance F.K} {q : ι→Plan} {low : ι→Nat→Bool}
    {path : ι→Path} (dep : ∀ i,(path i).length+j i=h i)
    {U : ι→Control→Bool} (free0 : ∀ i,(subtree (path i) (dep i)).Independent (U i))
    (he : ∀ i,0<e i)
    (p0 : ∀ i,BankSlice (S i) (Fin (e i) × Aux (W i) (256*(q i).D) (delay (q i))))
    (orig0 : ∀ i,Nat→Space (S i))
    (hp : ∀ i,0<(v i).b)
    (zero : ∀ i l t, (orig0 i l).1.2.2.1 t<2^(v i).bits)
    {C : ι→F.K} {rate : ι→Nat→Nat}
    (f : ∀ i,Family (v i) (S i))
    (good0 : ∀ i,0<(v i).maskedWidth (q i) (h i) (W i) (e i) (U i))
local notation "AL" => fun i=>chart (v i) (h i) (pool (q i))
local notation "One" => fun _ : Control => true
local notation "Inner" => fun i=>Instance.maskView (v i) (q i) (j i) (p0 i) (orig0 i) (g i) (One)
local notation "Pay" => fun i=>Ribbon.Meter.mk (C i) (2*g i) (g i) (J i) (rate i)
local notation "Cap" => fun i=>Instance.maskedWidth (v i) (q i) (j i) (W i) (e i) (One)
local notation "Act" => fun i=>pageProduct (Family.list (localFamily (f i) (path i)) (q i) (low i) (j i) (n i))

local notation "All" => fun i=>Codec.bank (Twin.digits (W i) 17) (fun _=>Twin.blank (W i)) (Shared.ticks (q i))
local notation "Span" => fun i=>e i*(Codec.size (shortChart (q i))*Codec.size ((All) i))


variable {R₀ : ι→Nat}
    (steps : ∀ i, LocalPages (v i) (q i) (low i) (n i) (f i) (W i) (g i) (h i))
    (smaller : ∀ i t₀,0<t₀→t₀<h i→BuiltProduct (v i) (q i) (low i) (n i)
      (p0 i) (orig0 i) (C i) (J i) (rate i) (f i) (R₀ i) (g i) t₀)
    (pos : ∀ i,0<(path i).length) (high : ∀ i,7≤j i)
    (rich : ∀ i,32*Wire.Series.density (n i)≤2^j i) (many : ∀ i,242≤Wire.Series.density (n i)*2^j i)
local notation "Offset" => fun i=>displacement (v i) (W i) (path i) (j i)
local notation "Slots" => fun i=>2^(2*Instance.b (v i)+64*Instance.m (v i))
local notation "Small0" => fun i=>smallerData (v i) (q i) (low i) (n i) (p0 i) (orig0 i)
    (C i) (J i) (rate i) (f i) (R₀ i) (steps i) (smaller i)
    (path i) (j i) (pos i) (dep i) (high i) (rich i) (many i)

local notation "Rate₀" => fun i=>192*R₀ i*(2^(160+697*Plan.b (q i))+16)
local notation "Rate₁" => fun i=>192*R₀ i*(16*Shared.ticks (q i)*304*(J i*rate i (W i)))

local notation "SData" => fun i=>smallerData (v i) (q i) (low i) (n i) (p0 i) (orig0 i)
    (C i) (J i) (rate i) (f i) (R₀ i) (steps i) (smaller i)
local notation "Plans₀" => fun i=>buildPositive (v i) (q i) (low i) (n i) (he i) (p0 i)
    (orig0 i) (g i) (hp i) (zero i) (C i) (J i) (rate i) (f i)
    ((Rate₀) i) ((Rate₁) i) ((SData) i)
local notation "Jobs" => fun i=>Outer.physical (v i) (q i) (low i) (n i) (he i) (p0 i)
    (orig0 i) (g i) (hp i) (zero i) (C i) (J i) (rate i) (f i)
    ((Rate₀) i) ((Rate₁) i) (h i) ((Plans₀) i)

open PaperCompact.LocalProduct Instance.Ribbon
theorem nativeOuter
    (lim : Small B b.size) (G : b.PolyWord g) (wide : Small B (fun i=>2^g i))
    (H : b.PolyWord (fun i=>2^h i)) (M : b.PolyWord (fun i=>pool (q i)))
    (D : b.PolyWord (fun i=>4*Raw.width (v i).bits))
    (scale : b.PolyWord (Span)) (scan : Small b.size (Rate₀))
    (W0 : b.PolyWord W) (T : b.PolyWord (Slots))
    (room : ∀ i,W i*(2^h i*(Slots) i)≤g i)
    (Y : Earlier b B h (fun i j hj lt=>(smaller i j hj lt).val.rows))
    (a : Inputs b v low h n) (height : b.PolyWord h)
    (raw : b.PolyWord (fun i=>((AL) i).size)) {rs : ι→List Row}
    (shape : ∀ i,Outer.Shape ((Jobs) i) (Family.radius (h i) (n i)+1) (rs i)) :
    Outer.RowsCode b B rs := by
  have src : Outer.Supply b B (Jobs) :=
    Outer.physicalSupply (q:=q) (W:=W) (g:=g) (C:=C) (J:=J) (rate:=rate)
      (child:=Rate₁) he p0 orig0 hp zero f (Plans₀) lim a height raw scale scan
      (coldSupply he p0 orig0 hp zero f steps smaller lim G wide H M D scale scan W0 T room Y)
  exact Outer.Supply.shape src (a.radius.add (.wc 1)) shape
#print axioms nativeOuter
end
end HalitZiyaKARTALNative71.Cold
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance EntryClock.Instance.Ribbon PaperCompact
open EntryClock.Instance.Copies Graph.Signed Graph.Signed.Stationary PhaseClock Shared KeySpace
namespace HalitZiyaKARTALNative71.Outer
variable [F : Venue] {ι : Type} {mode : Bool} {b : Bench mode ι} {B k : ι→Nat}
set_option maxHeartbeats 2800000
set_option maxRecDepth 4900
set_option synthInstance.maxSize 512
set_option exponentiation.threshold 4660
noncomputable section
variable (d : ι→Shelf F.K) (pos : ∀ i,0<k i) (bound : ∀ i,k i≤(d i).H)
    (long : ∀ i,(d i).Q≤(2^k i)^4)
theorem shelfOuter (lim : Small B b.size)
    (G : b.PolyWord (fun i=>(d i).G)) (wide : Small B (fun i=>2^(d i).G))
    (M : b.PolyWord (fun i=>pool (d i).q))
    (D : b.PolyWord (fun i=>4*Raw.width (d i).v.bits))
    (scan : Small b.size (fun i=>192*(d i).R*(2^(160+697*(d i).q.b)+16)))
    (W : b.PolyWord (fun i=>(d i).W))
    (T : b.PolyWord (fun i=>2^(2*(d i).v.b+64*(d i).v.m)))
    (K : b.PolyWord k)
    (route : Score.Router b (fun i=>(d i).v) (fun i=>(d i).low) k (fun i=>(d i).n)
      (fun i=>(d i).q) (fun i=>(d i).W) (fun i=>labels (d i).q))
    (Y : Cold.Earlier b B k (fun i j hj lt=>((d i).previous (k i) (bound i) j hj lt).val.rows)) :
    RowsCode b B (fun i=>((d i).parts (k i) (pos i) (bound i) (long i)).outer.rows) := by
  refine Cold.nativeOuter (q:=fun i=>(d i).q) (h:=k) (W:=fun i=>(d i).W)
    (e:=fun i=>labels (d i).q) (v:=fun i=>(d i).v) (low:=fun i=>(d i).low)
    (n:=fun i=>(d i).n) (g:=fun i=>(d i).G) (C:=fun i=>(d i).v.half)
    (J:=fun _=>1) (rate:=fun _=>Meter.cost 10000) (R₀:=fun i=>(d i).R)
    (fun _=>Nat.two_pow_pos _) (fun i=>(d i).p) (fun i=>(d i).origin)
    (fun i=>(d i).hp) (fun i=>(d i).zero) (fun i=>(d i).net)
    (fun i=>(d i).active (k i) (bound i) (long i)) (fun i=>(d i).previous (k i) (bound i))
    lim G wide route.input.strip.page.count M D route.scale scan W T ?_ Y route.input K route.raw ?_
  · intro i
    exact (Meter.homeWidth (d i).v.large (d i).lo (d i).eq (bound i)
      (w:=(d i).W) (g0:=(d i).G) rfl rfl).2
  · intro i
    let r := d i
    exact r.v.childShape r.q r.low (k i) r.n r.u r.hp r.lo r.eq (bound i) r.index r.actual
      (labels r.q) (labelBounds r.q).1 (labelBounds r.q).2 rfl rfl
      (r.useRow (k i) (pos i) (bound i)) (r.z (k i) (pos i) (bound i))
      (cubeConstants r.v r.inv) rfl r.origin r.zero r.inv r.en 1 (Meter.cost 10000)
      (pos i) (Nat.two_pow_pos _) (long i) (r.data (k i) (bound i))
#print axioms shelfOuter
end
end HalitZiyaKARTALNative71.Outer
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

open Graph.Signed Graph.Signed.Stationary PhaseClock KeySpace
local notation "AA" => fun i=>Score.chart ((V) i) ((H) i) (Shared.pool ((Q) i))
local notation "WW" => fun i=>Meter.r (Rate.lg ((v) i)) 10000
local notation "BL" => fun i=>Codec.bank (Twin.digits ((WW) i) 17)
    (fun _=>Twin.blank ((WW) i)) (Shared.ticks ((Q) i))




local notation "Box" => fun i=>innerBox (Inv) ((v) i) (large (j i)) (low i) (idx i)

local notation "Tasks" => shelf (F:=F) j low idx

variable {κ : Type} {c : Bench mode κ} {u : κ→ι} {h : κ→Nat}
  (link : c.PolyReads (liveBench (F:=F) j low idx mode) u)
  (same : c.size=(fun i=>activeSpan (j (u i))))
  (hp : ∀ i,0<h i) (hl : ∀ i,h i≤(shelf (F:=F) j low idx (u i)).H)
  (H₀ : c.PolyWord h) (long : ∀ i,(shelf (F:=F) j low idx (u i)).Q≤(2^h i)^4)
local notation "Src" => fun i=>shelf (F:=F) j low idx (u i)
local notation "Big" => fun i=>N (j (u i))
local notation "Parts" => fun i=>Shelf.parts ((Src) i) (h i) (hp i) (hl i) (long i)
include link same H₀

theorem atOuter
    (y : Cold.Earlier c (Big) h (fun i t p l=>
      (((Src) i).previous (h i) (hl i) t p l).val.rows)) :
    Cold.Rows c (Big) (fun i=>((Parts) i).outer.rows) := by
  have ax := activeAxis (mode:=mode) (F:=F) j low idx
  have route := atHeight j low idx link same H₀ hl
  have lim : Small (Big) c.size := by rw [same];exact smallActive.reindex (fun i=>j (u i))

  have G : c.PolyWord (fun i=>((Src) i).G) :=
    draw link (ax.power ax.exponent (fun _=>by omega))
  have wide : Small (Big) (fun i=>2^((Src) i).G) :=
    (smallSpan.reindex (fun i=>j (u i))).mono (fun i=>Nat.le_of_eq
      (congrArg (fun x:Nat=>2^x) (dy (j (u i)))))
  have D0 : c.PolyWord (fun i=>4*Raw.width ((Src) i).v.bits) :=
    route.input.strip.reg.unit.raw.congr fun i=>(Instance.exactNibble _ ((Src) i).hp).symm
  have T0 : c.PolyWord (fun i=>2^(2*((Src) i).v.b+64*((Src) i).v.m)) := by
    refine (draw link (ax.pages.mul (ax.guard.mul ax.leaves))).congr ?_
    intro i
    rw [←Nat.pow_add,←Nat.add_mul,←Nat.pow_add]
    rfl
  exact Outer.shelfOuter (Src) hp hl long lim G wide (draw link (currentPool j low idx))
    D0 (Cold.scanBound (Src) G.small) (draw link ax.r) T0 H₀ route y
#print axioms atOuter
end
end Planner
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
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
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




local notation "Box" => fun i=>innerBox (Inv) ((v) i) (large (j i)) (low i) (idx i)

local notation "Tasks" => shelf (F:=F) j low idx

def NeedShelf :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} {h : κ→Nat},
    c.PolyReads (Live) u → c.size=(fun i=>(Live).size (u i)) →
    ∀ (hp : ∀ i,0<h i) (hl : ∀ i,h i≤((Tasks) (u i)).H), c.PolyWord h →
    ∀ (t : κ→Nat), c.PolyWord t → (∀ i,t i<2^h i) →
    Duet.Need (fun i=>(Tasks) (u i)) hp hl c (fun i=>(N0) (u i)) t

theorem fromShelfShort (Y : NeedShelf (F:=F) (mode:=mode) j low idx) :
    NeedShort (F:=F) (mode:=mode) j low idx := by
  intro κ c u h link same hp hl K _
  have lim : Small (fun i=>(N0) (u i)) c.size := by rw [same];exact smallActive.reindex (fun i=>j (u i))
  exact Duet.shortBand (fun i=>(Tasks) (u i)) hp hl lim
    (geometryAt j low idx link same K hl)
    (Y link same hp hl K (fun _=>0) (.wc 0) (fun _=>Nat.two_pow_pos _))

theorem fromShelfLong (Y : NeedShelf (F:=F) (mode:=mode) j low idx)
    {κ : Type} {c : Bench mode κ} {u : κ→ι} {h : κ→Nat}
    (link : c.PolyReads (Live) u) (same : c.size=(fun i=>(Live).size (u i)))
    (hp : ∀ i,0<h i) (hl : ∀ i,h i≤((Tasks) (u i)).H) (K : c.PolyWord h)
    (long : ∀ i,((Tasks) (u i)).Q≤(2^h i)^4)
    (t : κ→Nat) (T : c.PolyWord t) (lt : ∀ i,t i<2^h i) :
    Cold.Rows c (fun i=>(N0) (u i)) (fun i=>
      (((Tasks) (u i)).normal (h i) (hp i) (hl i) (long i) (t i)).rows) := by
  have lim : Small (fun i=>(N0) (u i)) c.size := by rw [same];exact smallActive.reindex (fun i=>j (u i))
  exact Duet.longBand (fun i=>(Tasks) (u i)) hp hl long lim
    (geometryAt j low idx link same K hl) T (Y link same hp hl K t T lt)

#print axioms fromShelfShort
#print axioms fromShelfLong
end
end Planner
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace
variable {B h : ι→Nat} (d : ι→Shelf F.K)
    (pos : ∀ i,0<h i) (bound : ∀ i,h i≤(d i).H) (long : ∀ i,(d i).Q≤(2^h i)^4)
local notation "RT" => Score.Router b (fun i=>Shelf.v (d i)) (fun i=>Shelf.low (d i)) h
  (fun i=>Shelf.n (d i)) (fun i=>Shelf.q (d i)) (fun i=>Shelf.W (d i)) (fun i=>labels (Shelf.q (d i)))
local notation "Rate0" => fun i=>192*Shelf.R (d i)*(2^(160+697*Plan.b (Shelf.q (d i)))+16)
local notation "Parts" => fun i=>Shelf.parts (d i) (h i) (pos i) (bound i) (long i)

def centerTest (s : Shelf F.K) (k : Nat) (outside : Bool) (x : Nat) : Nat :=
  let p := marked s.v s.low k s.n x
  (if outside then !p else p).toNat

def centerRow (s : Shelf F.K) (k : Nat) (outside : Bool) :
    Port.Box F.K (2*s.G) (s.pitch k 0) s.G :=
  Port.Box.preLabel (centerTest s k outside) 1

theorem centerBox (s : Shelf F.K) (k : Nat) (p : 0<k) (le : k≤s.H) (l : s.Q≤(2^k)^4) :
    (s.parts k p le l).low = centerRow s k false ∧
    (s.parts k p le l).high = centerRow s k true := by
  obtain ⟨a,z⟩ := s.centerShape k p le l
  constructor
  · refine a.trans ?_
    unfold residentTest centerRow
    apply congrArg (fun f=>Port.Box.preLabel f 1)
    funext i
    simp only [centralRead _ _ _ _ _ _ s.hp]
    unfold centerTest
    cases marked s.v s.low k s.n i <;> rfl
  · refine z.trans ?_
    unfold residentTest centerRow
    apply congrArg (fun f=>Port.Box.preLabel f 1)
    funext i
    simp only [centralRead _ _ _ _ _ _ s.hp]
    unfold centerTest
    cases marked s.v s.low k s.n i <;> rfl
#print axioms centerBox

end
end HalitZiyaKARTALNative71.Cold
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Cold
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace
variable {B h : ι→Nat} (d : ι→Shelf F.K)
    (pos : ∀ i,0<h i) (bound : ∀ i,h i≤(d i).H) (long : ∀ i,(d i).Q≤(2^h i)^4)
local notation "RT" => Score.Router b (fun i=>Shelf.v (d i)) (fun i=>Shelf.low (d i)) h
  (fun i=>Shelf.n (d i)) (fun i=>Shelf.q (d i)) (fun i=>Shelf.W (d i)) (fun i=>labels (Shelf.q (d i)))
local notation "Rate0" => fun i=>192*Shelf.R (d i)*(2^(160+697*Plan.b (Shelf.q (d i)))+16)
local notation "Parts" => fun i=>Shelf.parts (d i) (h i) (pos i) (bound i) (long i)

theorem centerCode (rt : RT) (lim : Small B b.size) (outside : Bool) :
    Rows b B (fun i=>(centerRow (d i) (h i) outside).rows) := by
  let N i := (d i).pitch (h i) 0
  have M : b.PolyWord N := rt.size (rt.clock (.wc 0))
  have flag := (rt.input.scan N).test (Bench.scanIndex M)
  have Y : (b.scan N).PolyWord (fun z=>centerTest (d z.i) (h z.i) outside z.j) := by
    cases outside
    · exact flag
    · exact Wrap.bn flag
  exact PolyCan.weaken (Score.preLabel (g:=fun i=>(d i).G) (k:=fun i=>2*(d i).G)
    (fun i=>centerTest (d i) (h i) outside) M (fun i=>(d i).pitchPos (h i)) Y)
    lim (Small.self _)

theorem filters (rt : RT) (lim : Small B b.size) :
    Rows b B (fun i=>((Parts) i).low.rows) ∧ Rows b B (fun i=>((Parts) i).high.rows) := by
  constructor
  · exact (centerCode d rt lim false).congr fun i=>congrArg (fun p=>sequence p.rows)
      (centerBox (d i) (h i) (pos i) (bound i) (long i)).1.symm
  · exact (centerCode d rt lim true).congr fun i=>congrArg (fun p=>sequence p.rows)
      (centerBox (d i) (h i) (pos i) (bound i) (long i)).2.symm
#print axioms centerCode
#print axioms filters

end
end HalitZiyaKARTALNative71.Cold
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

open Graph.Signed Graph.Signed.Stationary PhaseClock KeySpace
local notation "AA" => fun i=>Score.chart ((V) i) ((H) i) (Shared.pool ((Q) i))
local notation "WW" => fun i=>Meter.r (Rate.lg ((v) i)) 10000
local notation "BL" => fun i=>Codec.bank (Twin.digits ((WW) i) 17)
    (fun _=>Twin.blank ((WW) i)) (Shared.ticks ((Q) i))




local notation "Box" => fun i=>innerBox (Inv) ((v) i) (large (j i)) (low i) (idx i)

local notation "Tasks" => shelf (F:=F) j low idx

variable {κ : Type} {c : Bench mode κ} {u : κ→ι} {h : κ→Nat}
  (link : c.PolyReads (liveBench (F:=F) j low idx mode) u)
  (same : c.size=(fun i=>activeSpan (j (u i))))
  (hp : ∀ i,0<h i) (hl : ∀ i,h i≤(shelf (F:=F) j low idx (u i)).H)
  (H₀ : c.PolyWord h) (long : ∀ i,(shelf (F:=F) j low idx (u i)).Q≤(2^h i)^4)
local notation "Src" => fun i=>shelf (F:=F) j low idx (u i)
local notation "Big" => fun i=>N (j (u i))
local notation "Parts" => fun i=>Shelf.parts ((Src) i) (h i) (hp i) (hl i) (long i)
include link same H₀

theorem finishLong
    (y : Cold.Earlier c (Big) h (fun i t p l=>
      (((Src) i).previous (h i) (hl i) t p l).val.rows))
    (before : Cold.Rows c (Big) (fun i=>((Parts) i).before.rows))
    (after : Cold.Rows c (Big) (fun i=>((Parts) i).after.rows))
    (sink : Cold.Rows c (Big) (fun i=>((Parts) i).sink.rows))
    (rise : Cold.Rows c (Big) (fun i=>((Parts) i).rise.rows)) :
    Cold.Rows c (Big) (fun i=>((Parts) i).box.rows) := by
  have ax := activeAxis (mode:=mode) (F:=F) j low idx
  have route := atHeight j low idx link same H₀ hl
  have lim : Small (Big) c.size := by rw [same];exact smallActive.reindex (fun i=>j (u i))
  have G : c.PolyWord (fun i=>((Src) i).G) :=
    draw link (ax.power ax.exponent (fun _=>by omega))
  have f := Cold.filters (Src) hp hl long route lim
  have bill := Cold.partsFee (Src) hp hl long route (Cold.scanBound (Src) G.small)
  have width : c.PolyWord (fun i=>((Src) i).pitch (h i) 0) := route.size (route.clock (.wc 0))
  have outer := atOuter j low idx link same hp hl H₀ long y
  exact Active.assemble (Parts) lim (fun i=>((Src) i).pitchPos (h i))
    (PolyCan.weaken width.dry lim (Small.self _)) before after f.1 f.2 sink rise outer bill
#print axioms finishLong
end
end Planner
end HalitZiyaKARTALNative71
end
