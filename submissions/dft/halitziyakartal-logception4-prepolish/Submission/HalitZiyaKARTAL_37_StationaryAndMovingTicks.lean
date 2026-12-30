prelude
import Submission.HalitZiyaKARTAL_36_MarkerControlsAndEventEndpoints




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
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
set_option quotPrecheck false
open Gate
variable {e : ι→EntryClock.Contact.Job F.K}

structure JobCode (b : Bench mode ι) (e : ι→EntryClock.Contact.Job F.K) : Prop where
  scalar : b.Computes sc (fun i=>(e i).scalar)
  test : ∀ r : Slot, Tests b (fun i=>(e i).slot = r)

namespace JobCode
theorem make (r : ι→Slot) (x : ι→F.K) (X : b.Computes sc x)
    (p : ∀ t,Tests b (fun i=>r i = t)) : JobCode b (fun i=>⟨r i,x i⟩) :=
  ⟨X,p⟩

theorem idle {x : ι→F.K} (X : b.Computes sc x) :
    JobCode b (fun i=>⟨.idle,x i⟩) :=
  ⟨X,fun r=>.wc (truth (Slot.idle=r))⟩

theorem ordinary (I : b.PolyWord m) (J : b.PolyWord n) {x : ι→F.K}
    (X : b.Computes sc x) : JobCode b (fun i=>⟨.ordinary (m i) (n i),x i⟩) := by
  refine ⟨X,?_⟩
  intro r
  cases r with
  | ordinary a c => exact ((Tests.eq I (.wc a)).both (Tests.eq J (.wc c))).congr fun _=>by simp
  | _ => exact (Tests.eq (WordIn.wc 0) (.wc 1)).congr fun _=>by simp

theorem marked (I : b.PolyWord m) {x : ι→F.K}
    (X : b.Computes sc x) : JobCode b (fun i=>⟨.marked (m i),x i⟩) := by
  refine ⟨X,?_⟩
  intro r
  cases r with
  | marked a => exact (Tests.eq I (.wc a)).congr fun _=>by simp
  | _ => exact (Tests.eq (WordIn.wc 0) (.wc 1)).congr fun _=>by simp

theorem branch {P : ι→Prop} [∀ i,Decidable (P i)] (p : Tests b P) {a c : ι→EntryClock.Contact.Job F.K}
    (u : JobCode b a) (v : JobCode b c) :
    JobCode b (fun i=>if P i then a i else c i) := by
  refine ⟨(PolyCan.branch (WordIn.dry p) v.scalar u.scalar).congr ?_,?_⟩
  · intro i
    by_cases y : P i <;>simp [truth,y]
  · intro r
    refine ((p.both (u.test r)).either (p.neg.both (v.test r))).congr ?_
    intro i
    by_cases y : P i <;>simp [y]

variable {z : ι→Tick F.K}
theorem send (I : b.PolyWord (fun i=>(z i).i)) (J : b.PolyWord (fun i=>(z i).j))
    (M : b.PolyWord (fun i=>(z i).marked.toNat))
    (A : b.Computes sc (fun i=>(z i).α)) (D : b.Computes sc (fun i=>(z i).β)) :
    JobCode b (fun i=>Job.first (z i)) :=
  branch (Tests.ofBool M) (marked I D) (branch (Tests.eq I J) (idle A)
    (branch (Tests.lt I J) (ordinary I J (PolyCan.neg D)) (ordinary J I (PolyCan.neg D))))

theorem recv (J : b.PolyWord (fun i=>(z i).j))
    (M : b.PolyWord (fun i=>(z i).marked.toNat)) :
    JobCode b (fun i=>Job.last (z i)) :=
  branch (Tests.ofBool M) (ordinary (.wc 0) J Can.one) (idle Can.one)
#print axioms make
#print axioms idle
#print axioms ordinary
#print axioms marked
#print axioms branch
#print axioms send
#print axioms recv
end JobCode
end TwinRows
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
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
set_option quotPrecheck false
open Gate
variable {d : ι→Shelf F.K} {j : ∀ i,Fin (Shared.ticks (d i).q)}
    {e : ∀ i,(d i).v.Incidence} {r : ∀ i,Trailer (d i).q} {y : ι→Nat}
    (a : TickData b (fun i=>(d i).q) r j y)
local notation "Msg" => fun i=>readData (d i).q (j i) (r i)
local notation "Tick" => fun i=>(d i).v.activeTick (d i).q (y i) (j i) (r i) (e i) (d i).W
local notation "Enabled" => fun i=>enabledAt (d i).q (y i) (r i)
local notation "Out" => fun i=>(d i).v.atReturn (d i).q (y i) (j i) (r i) (d i).W
include a

theorem permitWord (l : Edge.LinkEntry b d j e) :
    Tests b (fun i=>(d i).v.forwardPermit (d i).q (y i) (j i) (r i) (e i)=true) := by
  have m := Tests.ofBool a.marked
  have f := Tests.ofBool a.free
  have s := (m.neg.both f).either ((m.both f.neg).both (Tests.eq a.low l.leaf))
  refine (((Tests.ofBool a.allow).both (Tests.ofBool a.align)).both s).congr ?_
  intro i
  simp only [forwardPermit,Bool.and_eq_true,callAllowed]
  rcases readData (d i).q (j i) (r i) with ⟨_|w,_|n⟩ <;> simp

theorem sendJobCode (l : Edge.LinkEntry b d j e) :
    JobCode b (fun i=>(d i).v.sendJob (d i).q (y i) (j i) (r i) (e i) (d i).W) := by
  have s := JobCode.send (z:=Tick) (a.src.add (.wc 1)) (a.dst.add (.wc 1)) a.marked l.alpha l.beta
  exact JobCode.branch (permitWord a l) s (JobCode.idle Can.zero)

theorem returnJobCode : JobCode b (fun i=>Phase.Static.stableJob (Out i) (Enabled i)) := by
  have s := JobCode.recv (z:=Out) (a.src.add (.wc 1)) a.marked
  have enabled : Tests b (fun i=>Enabled i=true) :=
    ((Tests.ofBool a.align).both (Tests.ofBool a.pair)).congr fun _=>by simp [enabledAt]
  exact JobCode.branch enabled s (JobCode.idle Can.zero)

#print axioms permitWord
#print axioms sendJobCode
#print axioms returnJobCode
end TwinRows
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
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
set_option quotPrecheck false
set_option maxHeartbeats 1200000
open Phase
variable {B h : ι→Nat} {d : ι→Shelf F.K}
local notation "W" => fun i=>(d i).W
local notation "H" => fun i=>2^(h i)
local notation "P" => fun i=>pool (d i).q
local notation "A" => fun i=>Static.chart (2^h i) (pool (d i).q)
local notation "M" => fun i=>Twin.volume (Static.chart (2^h i) (pool (d i).q)) (d i).W
variable {e : ∀ i,Static.Edge F.K (pool (d i).q)} {x : ι→Control} {f : ∀ i,Keys (d i).W}

structure Field (b : Bench mode ι) (d : ι→Shelf F.K)
    (e : ∀ i,Static.Edge F.K (pool (d i).q)) : Prop where
  home : b.PolyWord (fun i=>(e i).home)
  src : ∃ j : ∀ i,Fin (pool (d i).q), b.PolyWord (fun i=>(j i).val) ∧
    (∀ i,(e i).atPt.arm = .step (j i))
  dst : b.PolyWord (fun i=>(e i).atPt.pin.2.val)
  weight : b.Computes sc (fun i=>(e i).job.scalar)
  start : b.PolyWord (fun i=>(e i).start)

theorem volumeWord (a : Gate.SetUp b B d h) : b.PolyWord (M) :=
  ((marksSize d a.geom).mul (keySize d a.geom)).congr fun _=>Twin.size _ _

namespace Field
variable (a : Gate.SetUp b B d h) (c₀ : Field b d e)
    (fit : ∀ i,(e i).home < 2^h i ∧ (e i).start + (d i).W ≤ (d i).G)
    (X : b.PolyWord (fun i=>((Static.chart (2^h i) (pool (d i).q)).rank (x i)).val)) (ok : ∀ i,(Static.chart (2^h i) (pool (d i).q)).ok (x i))
local notation "wire" => fun i=>(e i).atPt.wire
local notation "partner" => fun i=>(e i).atPt.wire.partner (markerRoom (d i).q)
local notation "D" => fun i=>Chirp.M (W i)
include a c₀ fit

theorem stampData (Y : KeyCode b f) (r : Slot) (eq : ∀ i,(e i).job.slot = r) :
    PolyCan mode B b.size b.tray w b.env
      (fun i=>(ticket (d i).G (x i,f i) (e i).arc).2.2) := by
  have hw := digitWord (volumeWord a) a.W
  have piece (j k : Nat) := Gate.placement a.lim a.G a.wide a.W c₀.start
    (Y.half81 a.W hw j k) (fun i=>(d i).fit) (fun i=>Nat.le_trans (Nat.le_add_right ..) (fit i).2)
  cases r with
  | idle => exact (Can.wc 0).congr fun i=>by simp only [ticket,Static.Edge.arc,eq]
  | middle => exact (piece 0 1).dry.congr fun i=>by simp only [ticket,Static.Edge.arc,eq]
  | marked l => exact (piece 0 l).dry.congr fun i=>by simp only [ticket,Static.Edge.arc,eq]
  | ordinary j k => exact (piece j k).dry.congr fun i=>by simp only [ticket,Static.Edge.arc,eq]

include X ok
theorem markers :
    b.PolyWord (fun i=>((wire i).digit (x i)).toNat) ∧
    b.PolyWord (fun i=>((Static.chart (2^h i) (pool (d i).q)).rank ((wire i).move (x i))).val) ∧
    b.PolyWord (fun i=>((wire i).bit (markerRoom (d i).q) (x i)).toNat) ∧
    b.PolyWord (fun i=>((Static.chart (2^h i) (pool (d i).q)).rank ((wire i).swap (markerRoom (d i).q) (x i))).val) ∧
    b.Computes sc (fun i=>(e i).arc.coeff (x i)) := by
  obtain ⟨j,J,ej⟩ := c₀.src
  have s : Edge.MarkState b (H) (P) (fun i=>(x i).1) :=
    ⟨(Gate.ofGeometry d a.geom).poolCode,(marksSize d a.geom).small,X,fun i=>(ok i).1⟩
  have le (i : ι) := (fit i).1
  have next := s.change c₀.home le (j:=fun i=>(e i).atPt.pin.2) c₀.dst
  have move := next.change c₀.home le (j:=j) J
  have alt := Edge.partner (wire) (fun i=>markerRoom (d i).q) c₀.dst
  have swap := s.change c₀.home le (j:=fun i=>(partner i).2) alt
  have a₀ := s.sign c₀.home le c₀.dst (fun i=>Nat.le_of_lt (e i).atPt.pin.2.isLt)
  have a₁ := next.sign c₀.home le J (fun i=>Nat.le_of_lt (j i).isLt)
  refine ⟨s.digit c₀.home le c₀.dst (fun i=>(e i).atPt.pin.2.isLt),move.rank.congr ?_,
    s.digit c₀.home le alt (fun i=>(partner i).2.isLt),swap.rank,
    (Can.mul (Can.mul a₀ a₁) c₀.weight).congr ?_⟩
  · intro i
    apply congrArg (fun z=>((Codec.marks (H i) (P i)).rank z).val)
    funext t
    simp only [Static.Edge.home,Graph.Signed.mark,Wire.move,Wire.ink,Wire.localMark,
      Static.Point.wire,ej]
    by_cases v : t=(e i).atPt.pin.1 <;> simp only [v,↓reduceIte]
  · intro i
    simp only [Static.Edge.arc,Wire.head,Static.Point.wire,ej]
    rfl

#print axioms stampData
#print axioms markers
end Field
#print axioms volumeWord
end TwinRows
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
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
set_option quotPrecheck false
open Gate
open EntryClock.Private Phase
variable {B h : ι→Nat} {d : ι→Shelf F.K} {j : ∀ i,Fin (Shared.ticks (d i).q)}
    {l : ∀ i,Trailer (d i).q × (d i).v.Incidence} {r : ∀ i,Trailer (d i).q} {y : ι→Nat}
    (a : Gate.SetUp b B d h) (T : b.PolyWord (fun i=>(j i).val)) (Y : b.PolyWord y)
local notation "Q" => fun i=>(d i).q
local notation "Cap" => fun i=>((d i).capDuet (h i) (a.bound i)).2.1
local notation "Cut" => fun i=>((d i).capDuet (h i) (a.bound i)).1
local notation "Bar" => fun i=>(d i).v.barrier (d i).low (d i).n
local notation "Tick0" => fun i=>(Shared.tick (d i).q (j i)).val

structure Entry (b : Bench mode ι) (d : ι→Shelf F.K)
    (e : ∀ i,Static.Edge F.K (pool (d i).q)) : Prop where
  field : Field b d e
  test : ∀ t,Tests b (fun i=>(e i).job.slot=t)

include a T in
theorem tickAt : b.PolyWord (Tick0) := by
  have p := (WordIn.wc 64).mul (Gate.ofGeometry d a.geom).value
  exact (T.add (T.div p)).add (.wc 1)

include a T Y
theorem outgoing (L : Edge.Selected b d j l) :
    Entry b d (fun i=>(d i).v.sendEdge (d i).q (Bar i) (Cut i) (Cap i) (y i)
      (j i) (l i).1 (l i).2 (d i).W) := by
  have m := Gate.ofGeometry d a.geom
  have td : TrailerData b (Q) (fun i=>(l i).1) := ⟨m,L.block,L.cursor,L.rank⟩
  have z := sendJobCode (td.tick j T Y) L.link
  have k := tickAt a T
  let src i := ((d i).v.shortId (d i).q (Bar i) (Cut i) (j i) (l i).2.src,(l i).1)
  let dst i := ((d i).v.shortId (d i).q (Bar i) (Cut i) ((j i).val+1) (l i).2.dst,(l i).1)
  have si := m.tagIndex (Cap) src k (L.link.src (Cut)) L.block L.cursor L.rank
  have di := m.tagIndex (Cap) dst (k.add (.wc 1)) (L.link.dst (Cut)) L.block L.cursor L.rank
  exact ⟨⟨Y,⟨_,si,fun _=>rfl⟩,di,z.scalar,a.W.mul ((Y.mul a.T).add L.link.leaf)⟩,z.test⟩

theorem inbound (L : TrailerData b (fun i=>(d i).q) r) :
    Entry b d (fun i=>(d i).v.returnEdge (d i).q (Cap i) (y i) (j i) (r i) (d i).W) := by
  have td := L.tick j T Y
  have z := returnJobCode (d:=d) td
  have k := tickAt a T
  let src i := (nul (d i).q,r i)
  have m := L.facts
  have si := m.tagIndex (Cap) src k (.wc 0) L.step L.left L.right
  have di := m.tagIndex (Cap) src (k.add (.wc 1)) (.wc 0) L.step L.left L.right
  exact ⟨⟨Y,⟨_,si,fun _=>rfl⟩,di,z.scalar,a.W.mul ((Y.mul a.T).add (td.low.residue a.T))⟩,z.test⟩
#print axioms tickAt
#print axioms outgoing
#print axioms inbound
end TwinRows
end
end HalitZiyaKARTALNative71.Duet
end


section
namespace EntryClock.Contact.Phase.Static.GridRows
open Lean.Grind Graph Graph.Signed KeySpace
variable {K : Type} [CommRing K] {m H g w N : Nat} (r : GridRows K m H g w N)
set_option maxHeartbeats 700000

def row (hm : 2≤m) (j i : Nat) : Edge K m := (r.f i)[j]?.getD (Edge.filler hm)

theorem frontAt (hm : 2≤m) (j : Nat) (ok : ∀ i∈r.ids,j<(r.f i).length) :
    (r.ids.filterMap fun i=>(r.f i)[j]?)=r.ids.map (r.row hm j) := by
  generalize r.ids=xs at *
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.filterMap_cons,List.getElem?_eq_getElem (ok i List.mem_cons_self)]
    simp only [List.map_cons,ih (fun _ h=>ok _ (List.mem_cons_of_mem _ h)),row,
      List.getElem?_eq_getElem (ok i List.mem_cons_self),Option.getD_some]

omit [CommRing K] in
theorem splitList (v j : Nat) (lt : j<v) :
    ((r.split v)[j]'(by rw [length];exact lt)).list =
    r.ids.filterMap fun i=>(r.f i)[j]? := by
  induction v generalizing r j with
  | zero => omega
  | succ v ih =>
    cases j with
    | zero =>
      change r.ids.filterMap (fun i=>(r.f i).head?)=_
      exact congrArg (fun f=>r.ids.filterMap f) (funext fun i=>by cases r.f i <;>rfl)
    | succ j =>
      have a := ih r.next j (Nat.lt_of_succ_lt_succ lt)
      simp only [next,dropOne,List.getElem?_tail] at a
      exact a

theorem fullList (hm : 2≤m) (v j : Nat) (lt : j<v) (ids : r.ids=List.range H)
    (ok : ∀ i,i<H → j<(r.f i).length) :
    ((r.split v)[j]'(by rw [length];exact lt)).list =
    (List.range H).map (r.row hm j) := by
  rw [splitList r v j lt,frontAt r hm j (fun i hi=>ok i (List.mem_range.mp (ids ▸ hi))),ids]

theorem picked (hm : 2≤m) (v j : Nat) (lt : j<v) (ids : r.ids=List.range H)
    (ok : ∀ i,i<H → j<(r.f i).length) (t : Slot) :
    (((r.split v)[j]'(by rw [length];exact lt)).take t).list =
      ((List.range H).filter fun i=>decide ((r.row hm j i).job.slot=t)).map (r.row hm j) := by
  rw [Tile.take];dsimp only
  rw [fullList r hm v j lt ids ok,List.filter_map];rfl
#print axioms frontAt
#print axioms splitList
#print axioms fullList
#print axioms picked
end EntryClock.Contact.Phase.Static.GridRows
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
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
set_option quotPrecheck false
open Gate
open Phase
variable {B h j : ι→Nat} {d : ι→Shelf F.K}
abbrev Pencil (d : Shelf F.K) (h : Nat) :=
  Static.Tile F.K (2^h) (pool d.q) d.G d.W (2^h)
abbrev Board (d : Shelf F.K) (h : Nat) :=
  Static.GridRows F.K (pool d.q) (2^h) d.G d.W (2^h)
local notation "Q" => fun i=>pool (d i).q
local notation "H" => fun i=>2^h i

structure Chosen (b : Bench mode ι) (d : ι→Shelf F.K) (h : ι→Nat)
    (t : ∀ i,Pencil (d i) (h i)) (r : Slot) : Prop where
  size : b.PolyWord (fun i=>(t i).list.length)
  get : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ {j : κ→Nat}, c.PolyWord j → (∀ i,j i<(t (u i)).list.length) →
    let e i := (t (u i)).get (markerRoom (d (u i)).q) (j i)
    Field c (fun i=>d (u i)) e ∧ ∀ i,(e i).job.slot=r

variable (v : ∀ i,Nat→Static.Edge F.K (pool (d i).q)) (r : Slot)
def pick (i : ι) (k : Nat) := decide ((v i k).job.slot=r)

theorem chooseEntries (H0 : b.PolyWord (H)) (t : ∀ i,Pencil (d i) (h i))
    (shape : ∀ i,(t i).list=(Score.kept (pick v r i) (H i)).map (v i))
    (get : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
      c.size=(fun i=>b.size (u i)) →
      ∀ {j : κ→Nat}, c.PolyWord j → (∀ i,j i<2^h (u i)) →
      Entry c (fun i=>d (u i)) (fun i=>v (u i) (j i))) :
    Chosen b d h t r := by
  let l i := Score.kept (pick v r i) (H i)
  have checks := (get (PolyReads.scan b (H)) rfl (scanIndex H0) During.hj).test r
  have code : b.Computes (.a w) (fun i=>Score.wordList (l i)) :=
    Score.keeps H0 (f:=pick v r) checks.toDecide
  have short : Small b.size (fun i=>(l i).length) := H0.small.mono fun i=>by
    have a : (l i).length ≤ (List.range (H i)).length := List.length_filter_le ..
    rwa [List.length_range] at a
  have len : b.PolyWord (fun i=>(l i).length) :=
    ⟨Active.length (t:=w) (f:=id) (ys:=l) code short,short⟩
  refine ⟨len.congr fun i=>by rw [shape,List.length_map],?_⟩
  intro κ c u link same j J lt e
  have bd (i : κ) : j i<(l (u i)).length := by
    have a := lt i
    rw [shape,List.length_map] at a
    exact a
  let k i := (l (u i))[j i]'(bd i)
  have mem i := List.mem_filter.mp (show k i∈l (u i) from List.getElem_mem (bd i))
  have lo i := List.mem_range.mp (mem i).1
  have K : c.PolyWord k := by
    refine ⟨((Bench.pull link code).look J.dry).congr ?_,
      (draw link H0).small.mono fun i=>Nat.le_of_lt (lo i)⟩
    intro i
    exact listPick id (l (u i)) _ 0 (bd i)
  have entry := get link same K lo
  have eq : e=(fun i=>v (u i) (k i)) := by
    funext i
    dsimp only [e]
    rw [Static.Tile.exactIdx _ _ (lt i)]
    simp only [shape,List.getElem_map]
    rfl
  rw [eq]
  exact ⟨entry.field,fun i=>of_decide_eq_true (mem i).2⟩
#print axioms chooseEntries
end TwinRows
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
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
set_option quotPrecheck false
open Gate
open Phase
variable {B h j : ι→Nat} {d : ι→Shelf F.K}

structure BoardCode (b : Bench mode ι) (d : ι→Shelf F.K) (h n : ι→Nat)
    (x : ∀ i,Board (d i) (h i)) : Prop where
  count : b.PolyWord n
  ids : ∀ i,(x i).ids=List.range (2^h i)
  width : ∀ i k,k<2^h i → ((x i).f k).length=n i
  row : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ {j y : κ→Nat}, c.PolyWord j → (∀ i,j i<n (u i)) →
    c.PolyWord y → (∀ i,y i<2^h (u i)) →
    Entry c (fun i=>d (u i))
      (fun i=>(x (u i)).row (markerRoom (d (u i)).q) (j i) (y i))

variable {x : ∀ i,Board (d i) (h i)} (z : BoardCode b d h n x)
include z

theorem BoardCode.via (link : c.PolyReads b u) (same : c.size=(fun i=>b.size (u i))) :
    BoardCode c (fun i=>d (u i)) (fun i=>h (u i)) (fun i=>n (u i)) (fun i=>x (u i)) := by
  refine ⟨draw link z.count,fun i=>z.ids _,fun i=>z.width _,?_⟩
  intro μ a f p e
  exact z.row (p.next link) (by rw [e,same])

theorem BoardCode.chosen (H0 : b.PolyWord (fun i=>2^h i))
    (J : b.PolyWord j) (lt : ∀ i,j i<n i) (r : Slot) :
    Chosen b d h (fun i=>(((x i).split (n i))[j i]'(by
      rw [Static.GridRows.length];exact lt i)).take r) r := by
  refine chooseEntries (fun i=>(x i).row (markerRoom (d i).q) (j i)) r H0 _ ?_ ?_
  · intro i
    exact (x i).picked _ _ _ (lt i) (z.ids i) (fun k hk=>by rw [z.width _ _ hk];exact lt i) r
  intro κ c u link same y Y lo
  exact z.row link same (draw link J) (fun i=>lt _) Y lo

#print axioms BoardCode.via
#print axioms BoardCode.chosen
end TwinRows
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
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
set_option quotPrecheck false
open Gate
open Phase
variable {B h j : ι→Nat} {d : ι→Shelf F.K}
open EntryClock.Private
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 4660

def board (d : Shelf F.K) (h : Nat) (hl : h≤d.H) (t : Fin (Shared.ticks d.q))
    (back : Bool) : Board d h :=
  let cap := d.capDuet h hl
  let room := (Meter.homeWidth d.v.large d.lo d.eq hl (w:=d.W) (g0:=d.G) rfl rfl).2
  if back then d.v.returnRows d.q cap.2.1 t (homeList h) (distinctHomes h) (insideHomes h)
    (Nat.le_of_eq (countHomes h)) room
  else d.v.forwardRows d.q (d.v.barrier d.low d.n) cap.1 cap.2.1 t
    (homeList h) (distinctHomes h) (insideHomes h) (Nat.le_of_eq (countHomes h)) room

def boardSize (d : Shelf F.K) (t : Fin (Shared.ticks d.q)) (back : Bool) :=
  if back then tails d.q else (d.v.staticList d.q (d.v.barrier d.low d.n) t).length

omit F in
theorem homeSequence (h : Nat) : homeList h = List.range (2^h) := by
  rw [homeList,traversal,Raw.number,Nat.zero_mul,List.range_eq_range']

variable (a : Gate.SetUp b B d h) (t : ∀ i,Fin (Shared.ticks (d i).q))
    (T : b.PolyWord (fun i=>(t i).val))
local notation "Back" => fun i=>board (d i) (h i) (a.bound i) (t i) true
local notation "Front" => fun i=>board (d i) (h i) (a.bound i) (t i) false
local notation "Cap" => fun i=>((d i).capDuet (h i) (a.bound i)).2.1
local notation "Cut" => fun i=>((d i).capDuet (h i) (a.bound i)).1
local notation "Bar" => fun i=>(d i).v.barrier (d i).low (d i).n
include T

theorem upBoard (links : Edge.Links b d) :
    BoardCode b d h (fun i=>boardSize (d i) (t i) false) (Front) := by
  have m := Gate.ofGeometry d a.geom
  have l := links (PolyReads.along b id) rfl t T true
  refine ⟨l.count m,fun i=>homeSequence _,fun _ _ _=>List.length_map _,?_⟩
  intro κ c u link same j y J lt Y _
  have z := links link same (fun i=>t (u i)) (draw link T) true
  have p := z.select (m.via link) J lt
  have e := outgoing (a.via link same) (draw link T) Y p
  let f i := (d (u i)).v.frontDeck (d (u i)).q (Bar (u i)) (Cut (u i)) (Cap (u i))
    (y i) (t (u i)) (d (u i)).W
  change Entry c _ (fun i=>(f i)[j i]?.getD (Static.Edge.filler (markerRoom _)))
  have law i : (f i)[j i]?.getD (Static.Edge.filler (markerRoom _)) =
      (f i)[j i]'(by rw [show (f i).length=boardSize (d (u i)) (t (u i)) false
        from List.length_map _];exact lt i) := by
    rw [List.getElem?_eq_getElem (show j i<(f i).length from by
      rw [show (f i).length=boardSize (d (u i)) (t (u i)) false from List.length_map _]
      exact lt i)]
    rfl
  rw [funext law]
  simp only [f,Instance.frontDeck,List.getElem_map]
  exact e
#print axioms board
#print axioms boardSize
#print axioms homeSequence
#print axioms upBoard
end TwinRows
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
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
set_option quotPrecheck false
open Gate
open Phase
variable {B h j : ι→Nat} {d : ι→Shelf F.K}
open EntryClock.Private
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 4660
variable (a : Gate.SetUp b B d h) (t : ∀ i,Fin (Shared.ticks (d i).q))
    (T : b.PolyWord (fun i=>(t i).val))
local notation "Back" => fun i=>board (d i) (h i) (a.bound i) (t i) true
local notation "Front" => fun i=>board (d i) (h i) (a.bound i) (t i) false
local notation "Cap" => fun i=>((d i).capDuet (h i) (a.bound i)).2.1
local notation "Cut" => fun i=>((d i).capDuet (h i) (a.bound i)).1
local notation "Bar" => fun i=>(d i).v.barrier (d i).low (d i).n
include T

theorem downBoard : BoardCode b d h (fun i=>boardSize (d i) (t i) true) (Back) := by
  have m := Gate.ofGeometry d a.geom
  refine ⟨Edge.trailerCount (d:=d) m,fun i=>homeSequence _,
    fun i y _=>(d i).v.returnLen _ _ y _ _,?_⟩
  intro κ c u link same j y J lt Y _
  let e i (r : Trailer (d (u i)).q) :=
    (d (u i)).v.returnEdge (d (u i)).q (Cap (u i)) (y i) (t (u i)) r (d (u i)).W
  let f i r := [e i r]
  have bound (i : κ) : j i<(branch (f i)).length := by
    rw [branchLen _ _ 1 (fun _=>rfl),Nat.mul_one]
    exact lt i
  obtain ⟨r,k,D,L,R,_,K,eq⟩ :=
    Edge.branchCode (m.via link) f (.wc 1) (fun _ _=>rfl) J bound
  have law (i : κ) :
      (branch (f i))[j i]?.getD (Static.Edge.filler (markerRoom _)) = e i (r i) := by
    rw [eq,show k i=0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (K i))]
    rfl
  change Entry c _ (fun i=>(branch (f i))[j i]?.getD (Static.Edge.filler (markerRoom _)))
  rw [funext law]
  exact inbound (r:=r) (a.via link same) (draw link T) Y ⟨m.via link,D,L,R⟩

theorem boardCode (links : Edge.Links b d) (back : Bool) :
    BoardCode b d h (fun i=>boardSize (d i) (t i) back)
      (fun i=>board (d i) (h i) (a.bound i) (t i) back) := by
  cases back
  · exact upBoard a t T links
  · exact downBoard a t T

#print axioms downBoard
#print axioms boardCode
end TwinRows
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
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
set_option quotPrecheck false
open Gate
open Phase
variable {B h j : ι→Nat} {d : ι→Shelf F.K}
set_option maxHeartbeats 1100000
abbrev blank (d : Shelf F.K) (h : Nat) :=
  Phase.empty (Static.chart (2^h) (pool d.q)) F.K (2*d.G) d.W (2^h)
abbrev layout (d : Shelf F.K) (h : Nat) (flag : Option Twin.Slot) :=
  chartAt (Static.chart (2^h) (pool d.q)) d.W flag
variable (a : Gate.SetUp b B d h) (flag : Option Twin.Slot) {y x : ι→Control}
local notation "A" => fun i=>Static.chart (2^h i) (pool (d i).q)
local notation "E" => fun i=>blank (d i) (h i)
local notation "Z" => fun i=>layout (d i) (h i) flag
local notation "X" => fun i=>address (blank (d i) (h i)) (layout (d i) (h i) flag) (y i)
local notation "L" => fun i=>liveBank (blank (d i) (h i))
include a

theorem focusRead (Y : b.PolyWord (fun i=>((L i).rank (y i)).val))
    (ok : ∀ i,(L i).ok (y i)) :
    b.PolyWord (fun i=>((A i).rank (X i).1).val) ∧ KeyCode b (fun i=>(X i).2) := by
  have z (i : ι) := Route.below (blank (d i) (h i)).base (ok i).1 (ok i).2
  have r : b.PolyWord (fun i=>Route.rank (E i).base (E i).mask (y i)) :=
    Y.congr fun i=>Nat.mod_eq_of_lt (z i)
  exact chartRead flag (digitWord (volumeWord a) a.W) r
    (fun i=>Nat.lt_of_lt_of_eq (z i) (E i).volume)

theorem focusSet (r : b.PolyWord (fun i=>((A i).rank (x i)).val))
    (keys : KeyCode b (fun i=>(X i).2)) :
    b.PolyWord (fun i=>((L i).rank ((focus (E i) (Z i)).set (y i) (x i))).val) := by
  refine (chartRank (x:=x) (a:=A) flag (digitWord (volumeWord a) a.W) keys r).congr ?_
  intro i
  exact ((L i).rank_read _ (Nat.lt_of_lt_of_eq ((Z i).chart.rank (x i,(X i).2)).isLt
    ((Z i).size.trans (E i).volume.symm))).symm
#print axioms focusRead
#print axioms focusSet
end TwinRows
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
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
set_option quotPrecheck false
open Gate
open Phase
variable {B h j : ι→Nat} {d : ι→Shelf F.K}
set_option maxHeartbeats 1100000
variable (a : Gate.SetUp b B d h) (flag : Option Twin.Slot) {y x : ι→Control}
local notation "A" => fun i=>Static.chart (2^h i) (pool (d i).q)
local notation "E" => fun i=>blank (d i) (h i)
local notation "Z" => fun i=>layout (d i) (h i) flag
local notation "X" => fun i=>address (blank (d i) (h i)) (layout (d i) (h i) flag) (y i)
local notation "L" => fun i=>liveBank (blank (d i) (h i))
variable {p : ∀ i,Pencil (d i) (h i)} {r : Slot}

abbrev groupAt {d : Shelf F.K} {h : Nat} (p : Pencil d h) :=
  p.cluster (markerRoom d.q)
abbrev chosenBlock (d : Shelf F.K) (h : Nat) (flag : Option Twin.Slot) (p : Pencil d h) :=
  (groupAt (d:=d) (h:=h) p).build (blank d h) (layout d h flag)
abbrev one {d : Shelf F.K} {h : Nat} (p : Pencil d h) (flag : Option Twin.Slot) :=
  (focus (blank d h) (layout d h flag)).up (groupAt (d:=d) (h:=h) p).p
abbrev two {d : Shelf F.K} {h : Nat} (p : Pencil d h) (flag : Option Twin.Slot) :=
  (focus (blank d h) (layout d h flag)).spare
    (groupAt (d:=d) (h:=h) p).p (groupAt (d:=d) (h:=h) p).q
abbrev shift {d : Shelf F.K} {h : Nat} (p : Pencil d h) (flag : Option Twin.Slot) :=
  (groupAt (d:=d) (h:=h) p).δ (blank d h) (layout d h flag)
abbrev weight {d : Shelf F.K} {h : Nat} (p : Pencil d h) (flag : Option Twin.Slot) (j : Nat) :=
  ((chosenBlock d h flag p).lines j).c

local notation "p0" => fun i=>one (d:=d i) (h:=h i) (p i) flag
local notation "p1" => fun i=>two (d:=d i) (h:=h i) (p i) flag
local notation "δ" => fun i=>shift (d:=d i) (h:=h i) (p i) flag
local notation "C0" => fun i=>weight (d:=d i) (h:=h i) (p i) flag
local notation "Pt" => fun i=>(p i).get (markerRoom (d i).q) (j i)

theorem Chosen.via (v : Chosen b d h p r) (link : c.PolyReads b u)
    (same : c.size=(fun i=>b.size (u i))) :
    Chosen c (fun i=>d (u i)) (fun i=>h (u i)) (fun i=>p (u i)) r := by
  refine ⟨draw link v.size,?_⟩
  intro μ l f q s
  exact v.get (q.next link) (by rw [s,same])

include a in
theorem chosenStep (v : Chosen b d h p r) (J : b.PolyWord j)
    (lt : ∀ i,j i<(p i).list.length) (Y : b.PolyWord (fun i=>((L i).rank (y i)).val))
    (ok : ∀ i,(L i).ok (y i)) :
    Edge.StepCode b B (p0) (p1) (δ) (C0) j y := by
  have e := v.get (PolyReads.along b id) rfl J lt
  have x := focusRead (y:=y) a flag Y ok
  have fit i := (p i).fits _ ((p i).present (markerRoom (d i).q) (lt i))
  have z := Field.markers (x:=fun i=>(X i).1) a e.1 fit x.1
    (fun i=>(validAddr (E i) (Z i) (ok i)).1)
  have data := Field.stampData (x:=fun i=>(X i).1) a e.1 fit x.2 r e.2
  have mv := focusSet (y:=y) (x:=fun i=>(Pt i).atPt.wire.move (X i).1) a flag z.2.1 x.2
  have alt := focusSet (y:=y) (x:=fun i=>(Pt i).atPt.wire.swap (markerRoom (d i).q) (X i).1)
    a flag z.2.2.2.1 x.2
  refine ⟨z.1.congr ?_,mv,fun _=>⟨z.2.2.1.congr ?_,alt⟩,z.2.2.2.2,data⟩
  · exact fun i=>congrArg Bool.toNat (ite_eq_left (lt i)).symm
  · exact fun i=>congrArg Bool.toNat (ite_eq_left (lt i)).symm
#print axioms Chosen.via
#print axioms chosenStep
end TwinRows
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
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
set_option quotPrecheck false
open Gate
open Phase
variable {B h j : ι→Nat} {d : ι→Shelf F.K}
set_option maxHeartbeats 1100000
variable (a : Gate.SetUp b B d h) (flag : Option Twin.Slot) {y x : ι→Control}
local notation "L" => fun i=>liveBank (blank (d i) (h i))
variable {p : ∀ i,Pencil (d i) (h i)} {r : Slot}
local notation "p0" => fun i=>one (d:=d i) (h:=h i) (p i) flag
local notation "p1" => fun i=>two (d:=d i) (h:=h i) (p i) flag
local notation "δ" => fun i=>shift (d:=d i) (h:=h i) (p i) flag
local notation "C0" => fun i=>weight (d:=d i) (h:=h i) (p i) flag
local notation "S" => fun i=>cubeConstants (d i).v (d i).inv
include a in
theorem Chosen.ready (v : Chosen b d h p r) {l : ι→Nat} (J : b.PolyWord l)
    (lt : ∀ i,l i<4) :
    Edge.Ready b B (S) (fun i=>chosenBlock (d i) (h i) flag (p i)) l := by
  have step : Edge.Steps b B (p0) (p1) (δ) (C0) := by
    intro κ c u link same j z A0 h0 Z ok
    exact chosenStep (y:=z) (a.via link same) flag (v.via link same) A0 h0 Z ok
  have M : b.PolyWord (fun i=>(L i).size) :=
    (volumeWord a).congr fun i=>(blank (d i) (h i)).volume.symm
  exact ⟨v.size,Edge.pivotTables a.lim ((WordIn.wc 2).mul a.G) (Edge.doubleRoom a)
    M v.size a.geom.half J lt step (fun i=>(groupAt (d:=d i) (h:=h i) (p i)).safe
      (blank (d i) (h i)) (layout (d i) (h i) flag))⟩

#print axioms Chosen.ready
end TwinRows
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
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
set_option quotPrecheck false
open Gate
open Phase
variable {B h j : ι→Nat} {d : ι→Shelf F.K}
set_option maxHeartbeats 1100000

abbrev segment (d : Shelf F.K) (h n : Nat) (x : Board d h) (flag : Option Twin.Slot)
    (r : Slot) :=
  (Phase.Cluster.gatherJobs (layout d h flag)
    (Phase.Static.slices (markerRoom d.q) (x.split n) r)).blocks

variable (a : Gate.SetUp b B d h) {x : ∀ i,Board (d i) (h i)}
    (flag : Option Twin.Slot) (r : Slot)
local notation "S" => fun i=>cubeConstants (d i).v (d i).inv
local notation "Z" => fun i=>segment (d i) (h i) (n i) (x i) flag r

theorem segmentSize (d : Shelf F.K) (h n : Nat) (x : Board d h) :
    (segment d h n x flag r).length=n := by
  rw [segment,Cluster.counted,Static.slices,List.length_map,Static.GridRows.length]

theorem BoardCode.length (v : BoardCode b d h n x) :
    b.PolyWord (fun i=>(Z i).length) :=
  v.count.congr (fun _=>(segmentSize flag r ..).symm)

include a in
theorem BoardCode.listed (v : BoardCode b d h n x) :
    Edge.Listed (S) (Z) b B := by
  intro κ c u link same j l J lt L ll
  let a₁ := a.via link same
  have bd i : j i<n (u i) := by
    have e := lt i
    rw [segmentSize] at e
    exact e
  have y := (v.via link same).chosen a₁.geom.grid.input.strip.page.count J bd r
  have e := y.ready a₁ flag L ll
  simp only [segment,Cluster.gatherJobs,Static.slices,List.getElem_map]
  exact e

#print axioms segmentSize
#print axioms BoardCode.length
#print axioms BoardCode.listed
end TwinRows
end
end HalitZiyaKARTALNative71.Duet
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box Port.Box.Fan
open EntryClock.Contact OccupiedCube OccupiedCube.Dense

variable {a : ι→Codec Control} {T : ι→Route.Set} {N : ι→Nat}
  (s : ι→Scalars F.K)
  (xs : ∀ i,List (Phase.Block F.K (k i) (N i) (a i) (T i)))
set_option quotPrecheck false

theorem selectCell {t : Ty} {x : ι→t.Cell} {P : ι→Prop}
    (lim : Small B b.size) (test : b.Decides P)
    (y : PolyCan mode (fun i:{i//P i}=>B i.val) (fun i=>b.size i.val)
      b.tray t (fun i=>b.env i.val) (fun i=>x i.val))
    (n : PolyCan mode (fun i:{i//¬P i}=>B i.val) (fun i=>b.size i.val)
      b.tray t (fun i=>b.env i.val) (fun i=>x i.val)) :
    PolyCan mode B b.size b.tray t b.env x := by
  obtain ⟨z,h,e⟩ := test
  exact PolyCan.testz (up lim h.dry)
    (n.reindex (fun i:{i//z i=0}=>⟨i.val,fun a=>(e i.val).mp a i.property⟩))
    (y.reindex (fun i:{i//z i≠0}=>⟨i.val,(e i.val).mpr i.property⟩))

theorem Ready.select {l : ι→Nat} {P : ι→Prop} [DecidablePred P]
    {v : ∀ i,Phase.Block F.K (k i) (N i) (a i) (T i)}
    (lim : Small B b.size) (test : b.Decides P)
    (y : Ready (b.onlyWhere P) (fun i=>B i.val) (fun i=>s i.val) (fun i=>v i.val) (fun i=>l i.val))
    (n : Ready (b.onlyWhere (fun i=>¬P i)) (fun i=>B i.val) (fun i=>s i.val)
      (fun i=>v i.val) (fun i=>l i.val)) :
    Ready b B s v l := by
  exact ⟨(branchN (x:=fun i=>(v i).n) (y:=fun i=>(v i).n) test y.1 n.1).congr
      (fun _=>by simp only [ite_self]),
    selectCell lim test y.2.src n.2.src, selectCell lim test y.2.dst n.2.dst,
    selectCell lim test y.2.wt n.2.wt, selectCell lim test y.2.scale n.2.scale⟩

theorem Listed.append (ys : ∀ i,List (Phase.Block F.K (k i) (N i) (a i) (T i)))
    (lim : Small B b.size) (L : b.PolyWord (fun i=>(xs i).length))
    (f : Listed s xs b B) (g : Listed s ys b B) :
    Listed s (fun i=>xs i ++ ys i) b B := by
  intro κ c u link same j l J lt D dl
  let P i := j i < (xs (u i)).length
  have limit : Small (fun i=>B (u i)) c.size := by rw [same];exact lim.reindex u
  refine Ready.select _ limit (Decides.lt J (draw link L)) ?_ ?_
  · let t := restricted c P
    have x := f (t.next link) (by change (fun i:{i//P i}=>c.size i.val)=_;rw [same])
      (draw t J) (fun i=>i.property) (draw t D) (fun i=>dl _)
    have e (i : {i//P i}) :
        (xs (u i.val) ++ ys (u i.val))[j i.val]'(lt i.val) = (xs (u i.val))[j i.val]'i.property :=
      List.getElem_append_left i.property
    rw [funext e]
    exact x
  · let t := restricted c (fun i=>¬P i)
    have h (i : {i//¬P i}) : j i.val-(xs (u i.val)).length<(ys (u i.val)).length := by
      have e := lt i.val
      rw [List.length_append] at e
      have v := i.property
      unfold P at v
      omega
    have x := g (t.next link) (by change (fun i:{i//¬P i}=>c.size i.val)=_;rw [same])
      (draw t (J.sub (draw link L))) h (draw t D) (fun i=>dl _)
    have e (i : {i//¬P i}) :
        (xs (u i.val) ++ ys (u i.val))[j i.val]'(lt i.val) =
          (ys (u i.val))[j i.val-(xs (u i.val)).length]'(h i) :=
      List.getElem_append_right (Nat.le_of_not_lt i.property)
    rw [funext e]
    exact x

#print axioms selectCell
#print axioms Ready.select
#print axioms Listed.append
end
end HalitZiyaKARTALNative71.Edge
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
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
set_option quotPrecheck false
open Gate
open Phase
variable {B h j : ι→Nat} {d : ι→Shelf F.K}
set_option maxHeartbeats 1100000
variable (rule : DenseCode.RunShell (F:=F) mode) (a : Gate.SetUp b B d h)
    {x : ∀ i,Board (d i) (h i)}
local notation "S" => fun i=>cubeConstants (d i).v (d i).inv
local notation "A" => fun i=>Static.chart (2^h i) (pool (d i).q)
local notation "X" => fun i=>(x i).split (n i)
local notation "U" => fun i=>markerRoom (d i).q
include rule a

theorem packetCode (v : ∀ i,Phase.BlockList (A i) F.K (2*(d i).G) (d i).W (2^h i))
    (length : b.PolyWord (fun i=>(v i).blocks.length))
    (list : Edge.Listed (S) (fun i=>(v i).blocks) b B) :
    Packets (S) v b B :=
  Edge.blockRows (S) (fun i=>(v i).blocks) rule a.lim ((WordIn.wc 2).mul a.G)
    (Edge.doubleRoom a) a.geom.half ((volumeWord a).congr fun i=>(v i).volume.symm)
    (fun i=>Phase.volumePos (v i)) length list

#print axioms packetCode
end TwinRows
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
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
set_option quotPrecheck false
open Gate
open Phase
variable {B h j : ι→Nat} {d : ι→Shelf F.K}
set_option maxHeartbeats 1100000
variable (rule : DenseCode.RunShell (F:=F) mode) (a : Gate.SetUp b B d h)
    {x : ∀ i,Board (d i) (h i)}
local notation "S" => fun i=>cubeConstants (d i).v (d i).inv
local notation "A" => fun i=>Static.chart (2^h i) (pool (d i).q)
local notation "X" => fun i=>(x i).split (n i)
local notation "U" => fun i=>markerRoom (d i).q
include rule a

theorem BoardCode.family (v : BoardCode b d h n x) (back : Bool) (r : Slot) :
    Packets (S) (fun i=>(Static.cover (U i) (X i) back).family r) b B :=
  packetCode rule a (fun i=>(Static.cover (U i) (X i) back).family r) (v.length (some (Phase.read r).slot) r)
    (v.listed a (some (Phase.read r).slot) r)

#print axioms BoardCode.family
end TwinRows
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
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
set_option quotPrecheck false
open Gate
open Phase
variable {B h j : ι→Nat} {d : ι→Shelf F.K}
set_option maxHeartbeats 1100000
variable (rule : DenseCode.RunShell (F:=F) mode) (a : Gate.SetUp b B d h)
    {x : ∀ i,Board (d i) (h i)}
local notation "S" => fun i=>cubeConstants (d i).v (d i).inv
local notation "A" => fun i=>Static.chart (2^h i) (pool (d i).q)
local notation "X" => fun i=>(x i).split (n i)
local notation "U" => fun i=>markerRoom (d i).q

abbrev rawSegment (d : Shelf F.K) (h n : Nat) (x : Board d h) (back : Bool) :=
  Cluster.gatherJobs (layout d h none) (Static.cover (markerRoom d.q) (x.split n) back).raw

theorem rawEq (d : Shelf F.K) (h n : Nat) (x : Board d h) (back : Bool) :
    (rawSegment d h n x back).blocks =
    List.append (segment d h n x none .idle) (segment d h n x none .middle) :=
  by simp only [rawSegment,Cluster.gatherJobs,Static.cover,List.map_append,segment]; rfl

include rule a in
theorem BoardCode.extra (v : BoardCode b d h n x) (back : Bool) :
    Packets (S) (fun i=>rawSegment (d i) (h i) (n i) (x i) back) b B := by
  refine packetCode rule a (fun i=>rawSegment (d i) (h i) (n i) (x i) back) ?_ ?_
  · exact (v.count.add v.count).congr fun i=>by
      simp only [rawSegment,Cluster.counted,Static.cover,List.length_append,Static.slices,List.length_map,Static.GridRows.length]
  · rw [funext (fun i=>rawEq (d i) (h i) (n i) (x i) back)]
    exact Edge.Listed.append (S) (fun i=>segment (d i) (h i) (n i) (x i) none .idle)
      (fun i=>segment (d i) (h i) (n i) (x i) none .middle) a.lim (v.length none .idle)
      (v.listed a none .idle) (v.listed a none .middle)

#print axioms rawEq
#print axioms BoardCode.extra
end TwinRows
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
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
set_option quotPrecheck false
open Gate
open Phase
variable {B h j : ι→Nat} {d : ι→Shelf F.K}
set_option maxHeartbeats 1100000
variable (rule : DenseCode.RunShell (F:=F) mode) (a : Gate.SetUp b B d h)
    {x : ∀ i,Board (d i) (h i)}
local notation "S" => fun i=>cubeConstants (d i).v (d i).inv
local notation "A" => fun i=>Static.chart (2^h i) (pool (d i).q)
local notation "X" => fun i=>(x i).split (n i)
local notation "U" => fun i=>markerRoom (d i).q

abbrev schedule (d : Shelf F.K) (h : Nat) (hp : 0<h) (hl : h≤d.H) (back : Bool)
    (j : Fin (Shared.ticks d.q)) :=
  (board d h hl j back).built (markerRoom d.q) (d.useRow h hp hl) (d.z h hp hl)
    (cubeConstants d.v d.inv) back (boardSize d j back)

theorem schedule_eq (d : Shelf F.K) (h : Nat) (hp : 0<h) (hl : h≤d.H) (back : Bool)
    (j : Fin (Shared.ticks d.q)) :
    schedule d h hp hl back j = d.stillTick h hp hl back j := by
  cases back <;> rfl

variable (hp : ∀ i,0<h i) (back : Bool) (tick : ∀ i,Fin (Shared.ticks (d i).q))
local notation "R" => fun i=>(d i).useRow (h i) (hp i) (a.bound i)
local notation "Plan0" => fun i=>Static.cover (markerRoom (d i).q)
  ((board (d i) (h i) (a.bound i) (tick i) back).split (boardSize (d i) (tick i) back)) back
local notation "RAW" => fun i=>rawSegment (d i) (h i) (boardSize (d i) (tick i) back)
  (board (d i) (h i) (a.bound i) (tick i) back) back
local notation "Still0" => fun i=>schedule (d i) (h i) (hp i) (a.bound i) back (tick i)

include rule in
theorem scheduled (links : Edge.Links b d) (T : b.PolyWord (fun i=>(tick i).val))
    (sf : Small b.size (fun i=>(Still0 i).fee)) : Cold.BoxCode b B (Still0) := by
  have g := boardCode a tick T links back
  exact produce (R) (S) (fun i=>(Plan0 i).family) (RAW) back a.lim (volumeWord a)
    a.W (fun r _=>g.family rule a back r) (g.extra rule a back) sf

#print axioms schedule_eq
#print axioms scheduled
end TwinRows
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
open Port.Box Active
namespace TwinRows
open EntryClock.Contact
set_option quotPrecheck false
open Gate
open Phase
variable {B h j : ι→Nat} {d : ι→Shelf F.K}
set_option maxHeartbeats 1100000
end TwinRows
open TwinRows
variable {B h : ι→Nat} {d : ι→Shelf F.K}

theorem still81 (rule : DenseCode.RunShell (F:=F) mode) (a : Gate.SetUp b B d h)
    (links : Edge.Links b d) (hp : ∀ i,0<h i) (hm : ∀ i,0<(d i).span (h i) (t i))
    (seen : ∀ i,t i=0 ∨ (d i).Q≤(2^h i)^4) :
    StillCode d hp a.bound b B := by
  intro κ c u link same back tick T
  let a₁ := a.via link same
  have z := (smallShelf (fun i=>d (u i)) a₁.geom.grid a₁.geom.large).mono
    (fun i=>(d (u i)).stageFee (h (u i)) (hp (u i)) (a.bound (u i)) (t (u i)) back
      (hm (u i)) (tick i) (seen (u i)))
  have e := funext (fun i=>schedule_eq (d (u i)) (h (u i)) (hp (u i))
    (a.bound (u i)) back (tick i))
  rw [←e]
  exact scheduled rule a₁ (fun i=>hp (u i)) back tick (links.via link same) T
    (z.mono (fun i=>Nat.le_of_eq (congrArg Port.Box.fee (congrFun e i))))

#print axioms still81
end
end HalitZiyaKARTALNative71.Duet
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h t j : ι→Nat} {z : ι→Control}
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Sub" => fun i=>Sheet.body (2^h i) (2^h i) (Raw.width (d i).v.bits)
local notation "Mks" => fun i=>Codec.marks (2^h i) (pool (d i).q)
local notation "Pg" => fun i=>Codec.word (2^h i)
local notation "Rg" => fun i=>Codec.regs (2^h i) (Raw.width (d i).v.bits)
local notation "W" => fun i=>pool (d i).q
open EntryClock.Private Program
variable {tick : ∀ i,Fin (Shared.ticks (d i).q)}
local notation "Q" => fun i=>(d i).q
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
local notation "K" => fun i=>Codec.key (Raw.width (d i).v.bits)
local notation "R0" => fun i=>(z i).2.2
namespace RawState
variable (s : RawState d b h z)
include s
theorem digitWidth : b.PolyWord (fun i=>(K i).size) :=
  s.geom.grid.input.strip.reg.unit.capacity.congr fun i=>
    congrArg (fun n:Nat=>2^n) ((d i).v.exactNibble (s.geom.grid.input.strip.positive i)).symm

theorem offset (J : b.PolyWord j) (lt : ∀ i,j i<2^h i) :
    b.PolyWord (fun i=>(K i).size^j i) := by
  have lim : Small b.size (fun i=>(K i).size^j i) := s.width.small.mono fun i=>
    Nat.le_trans (Nat.pow_le_pow_right (K i).pos (Nat.le_of_lt (lt i)))
      (Nat.le_of_eq (Codec.bank_size _ _ _).symm)
  exact ⟨Shell.power (.self _) s.digitWidth.dry (fun i=>(K i).pos) J.dry J.small lim,lim⟩

theorem regRead (J : b.PolyWord j) (lt : ∀ i,j i<2^h i) :
    b.PolyWord (fun i=>R0 i (j i)) := by
  refine ((s.regs.div (s.offset J lt)).residue s.digitWidth).congr ?_
  intro i
  have eq := congrFun ((Rg i).read_rank (R0 i) (s.ok i).2.2) (j i)
  simp only [Codec.regs,Duet.readBankDigit _ _ _ _ _ (lt i)] at eq
  exact eq
theorem regEdit {r : ι→Reg} (J : b.PolyWord j) (lt : ∀ i,j i<2^h i)
    (new : b.PolyWord (fun i=>r i (j i))) (other : ∀ i k,k≠j i → r i k = R0 i k) :
    b.PolyWord (fun i=>((Rg i).rank (r i)).val) := by
  have w₀ := s.digitWidth
  have p₀ := s.offset J lt
  have old := (s.regRead J lt).residue w₀
  refine ((s.regs.add ((new.residue w₀).mul p₀)).sub (old.mul p₀)).congr ?_
  intro i
  exact (Nat.eq_sub_of_add_eq (Sheet.changeSlot (K i) 0 (R0 i) (r i) (j i)
    (lt i) (other i))).symm
theorem regLow (J : b.PolyWord j) (lt : ∀ i,j i<2^h i) :
    b.PolyWord (fun i=>(EntryClock.Packet.low (d i).v.bits (R0 i (j i))).val) :=
  (s.regRead J lt).residue s.geom.grid.input.strip.reg.unit.capacity

theorem regXor (J : b.PolyWord j) (lt : ∀ i,j i<2^h i)
    {x : ι→Nat} (X : b.PolyWord (fun i=>x i%2^(d i).v.bits)) :
    b.PolyWord (fun i=>R0 i (j i) ^^^ (x i%2^(d i).v.bits)) := by
  have sz := s.geom.grid.input.strip.reg.unit
  refine Gate.xorCode sz.raw sz.fast sz.capacity.small (s.regRead J lt) X ?_
    (fun _=>Nat.mod_lt _ (Nat.two_pow_pos _))
  intro i
  have he := ((Codec.bank_ok (K i) 0 _ _).mp (s.ok i).2.2).1 _ (lt i)
  change R0 i (j i) < 2^(4*Raw.width (d i).v.bits) at he
  rwa [Instance.exactNibble _ (s.geom.grid.input.strip.positive i)] at he

#print axioms digitWidth
#print axioms offset
#print axioms regRead
#print axioms regEdit
#print axioms regLow
#print axioms regXor
end RawState
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 900000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h t j : ι→Nat} {z : ι→Control}
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Sub" => fun i=>Sheet.body (2^h i) (2^h i) (Raw.width (d i).v.bits)
local notation "Mks" => fun i=>Codec.marks (2^h i) (pool (d i).q)
local notation "Pg" => fun i=>Codec.word (2^h i)
local notation "Rg" => fun i=>Codec.regs (2^h i) (Raw.width (d i).v.bits)
local notation "W" => fun i=>pool (d i).q
open EntryClock.Private Program
variable {tick : ∀ i,Fin (Shared.ticks (d i).q)}
local notation "Q" => fun i=>(d i).q
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
section
theorem rawStep (e : ∀ i,LocalStep F.K (d i).q (d i).v.bits (d i).W)
    (hu : ∀ i,(e i).src.val < (e i).dst.val)
    (s : RawState d b h z) (J : b.PolyWord j) (lt : ∀ i,j i < 2^h i)
    (src : b.PolyWord (fun i=>(e i).src.val))
    (dst : b.PolyWord (fun i=>(e i).dst.val))
    (mask : b.PolyWord (fun i=>(e i).mask%2^(d i).v.bits)) :
    WireCode d b h z (fun i=>(e i).wire (j i) (hu i)) := by
  let w₀ i := (e i).wire (j i) (hu i)
  have mid := s.mark.change J lt (j:=fun i=>(e i).dst) dst
  have out := mid.change J lt (j:=fun i=>(e i).src) src
  have edit : b.PolyWord (fun i=>((Rg i).rank ((w₀ i).shift (z i).2.2)).val) := by
    refine s.regEdit (r:=fun i=>(w₀ i).shift (z i).2.2) J lt
      ((s.regXor J lt (x:=fun i=>(e i).mask) mask).congr ?_) ?_
    · intro i
      simp only [w₀,Wire.shift,LocalStep.wire,ite_true]
    · intro i k ne
      simp only [w₀,Wire.shift,LocalStep.wire,ite_eq_right ne,Nat.xor_zero]
  refine s.wire w₀ J lt dst ?_ (Can.mul
    (s.mark.sign J lt dst (fun i=>Nat.le_of_lt (e i).dst.isLt))
    (mid.sign J lt src (fun i=>Nat.le_of_lt (e i).src.isLt)))
  let x i := Graph.Signed.mark (j i,(e i).src) (Graph.Signed.mark (j i,(e i).dst) (z i).1)
  have eq (i) : (w₀ i).ink (z i).1 = x i := by
    funext k
    simp only [w₀,Wire.ink,Wire.localMark,LocalStep.wire,x,Graph.Signed.mark]
    by_cases yes : k=j i <;> simp only [yes,ite_true,ite_false]
  have pg (i) : (w₀ i).page (z i).2.1 = (z i).2.1 := by
    funext k
    simp only [w₀,Wire.page,Wire.localPage,LocalStep.wire]
    by_cases yes : k=j i <;> simp only [yes,ite_true,ite_false]
  refine (s.assemble (x:=x) (y:=fun i=>(z i).2.1)
    (r:=fun i=>(w₀ i).shift (z i).2.2) out.rank s.page edit).congr ?_
  intro i
  dsimp only
  rw [Wire.move,eq,pg]
#print axioms rawStep
end

end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 650000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h t j : ι→Nat} {z : ι→Control}
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Sub" => fun i=>Sheet.body (2^h i) (2^h i) (Raw.width (d i).v.bits)
local notation "Mks" => fun i=>Codec.marks (2^h i) (pool (d i).q)
local notation "Pg" => fun i=>Codec.word (2^h i)
local notation "Rg" => fun i=>Codec.regs (2^h i) (Raw.width (d i).v.bits)
local notation "W" => fun i=>pool (d i).q
open EntryClock.Private Program
variable {tick : ∀ i,Fin (Shared.ticks (d i).q)}
local notation "Q" => fun i=>(d i).q
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n

theorem Selected.positions {x : ∀ i, Trailer (d i).q × (d i).v.Incidence} (a : Selected b d tick x)
    (facts : Gate.Meta b (Q)) (cut : ∀ i,Cut (d i))
    (cap : ∀ i,Capped (Q i).D (4*(Q i).b+1))
    (T : b.PolyWord (fun i=>(tick i).val)) (home : ι→Nat) :
    let e i := (d i).v.movingStep (Q i) (A0 i) (d i).fit (cut i) (cap i) (home i)
      (tick i) (x i)
    b.PolyWord (fun i=>(e i).src.val) ∧ b.PolyWord (fun i=>(e i).dst.val) := by
  have w0 : b.PolyWord (fun i=>(Shared.tick (Q i) (tick i)).val) :=
    (T.add (T.div ((WordIn.wc 64).mul facts.value))).add (.wc 1)
  intro e
  have y₀ := facts.tagIndex cap (fun i=>((d i).v.shortId (Q i) (A0 i) (cut i)
      (tick i).val (x i).2.src,(x i).1)) w0 (a.link.src cut) a.block a.cursor a.rank
  have y₁ := facts.tagIndex cap (fun i=>((d i).v.shortId (Q i) (A0 i) (cut i)
      ((tick i).val+1) (x i).2.dst,(x i).1)) (w0.add (.wc 1)) (a.link.dst cut)
      a.block a.cursor a.rank
  refine ⟨y₀.congr ?_,y₁.congr ?_⟩
  · intro i;dsimp only [e,movingStep,outgoing]
  · intro i;dsimp only [e,movingStep,outgoing]
#print axioms Selected.positions
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h t j : ι→Nat} {z : ι→Control}
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Sub" => fun i=>Sheet.body (2^h i) (2^h i) (Raw.width (d i).v.bits)
local notation "Mks" => fun i=>Codec.marks (2^h i) (pool (d i).q)
local notation "Pg" => fun i=>Codec.word (2^h i)
local notation "Rg" => fun i=>Codec.regs (2^h i) (Raw.width (d i).v.bits)
local notation "W" => fun i=>pool (d i).q
open EntryClock.Private Program
variable {tick : ∀ i,Fin (Shared.ticks (d i).q)}
local notation "Q" => fun i=>(d i).q
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n

open Patch.Clock Patch.Clock.Record KeySpace.Contact Lean.Grind.Semiring
section
variable (q : PhaseClock.Plan) (v : Instance F.K)
    {w g : Nat} (fit : w≤g) (i : Nat) (t : Fin (Shared.ticks q))
    (r : Trailer q) (e : v.Incidence) (x : Fin (2^v.bits))
def visibleMatch (a : Fin 16) (z : Visible) : Bool :=
  !z.1.isSome && z.2.isSome && decide (a=Fin.ofNat 16 (z.2.getD 0))

def moveReady (q : PhaseClock.Plan) (i : Nat) (t : Fin (Shared.ticks q)) (r : Trailer q) :=
  Instance.allowed q t r && alignedDigit q.b i r && visibleMatch (readSrc q t r) (readData q t r)

theorem visibleValue (a : Fin 16) (z : Visible) (nc : calls e.weight=false) :
    (v.atVisible q fit i t e.weight a z x).f =
    if visibleMatch a z then Op.scalar ((e.weight.inside v.half v.fetch).weight x) else 0 := by
  have b : EntryClock.Contact.beta v.half e.weight=0 := by
    generalize e.weight=y at *;cases y <;>first | rfl | contradiction
  have o : (Op.scalar 0 : KeySpace.A F.K w)=0 := by
    apply Op.point;intros;rw [Op.scalar_apply,zero_mul,Op.zero_apply]
  rcases z with ⟨_|l,_|u⟩
  · rfl
  · simp only [visibleMatch,atVisible,now,nc,Bool.false_eq_true,ite_false,Ghost.merge,
      KeySpace.Contact.Line.stage,Piece.direct,KeySpace.Contact.Line.quiet,
      localLine,b,o,mul_zero,add_zero]
    by_cases h : a=Fin.ofNat 16 u <;> simp [h]
  · simp only [atVisible,nc,Bool.false_and,Bool.false_eq_true,ite_false]
    rfl
  · rfl

theorem paddedValue (nc : calls e.weight=false) :
    (v.paddedGate q fit i t r e x).f =
    if moveReady q i t r then Op.scalar ((e.weight.inside v.half v.fetch).weight x) else 0 := by
  unfold moveReady paddedGate
  split
  · next p =>
    unfold inputGate
    split
    · next h =>
      rw [p,h,Bool.true_and,Bool.true_and,frontKey]
      exact visibleValue _ _ _ _ _ _ _ _ _ nc
    · next h => simp [h,nullPiece]
  · next p => simp [p,nullPiece]

theorem moveValue (u : Nat) (cut : v.markers q u ≤ Shared.C q)
    (cap : Capped q.D (4*q.b+1)) (nc : calls e.weight=false) :
    (v.movingStep q u fit cut cap i t (r,e)).amount x =
    if moveReady q i t r then (e.weight.inside v.half v.fetch).weight x else 0 := by
  dsimp only [LocalStep.amount,movingStep,outgoing]
  rw [paddedValue _ _ _ _ _ _ _ _ nc]
  split
  · rw [Op.scalar_apply,mul_one]
  · rw [Op.zero_apply]

#print axioms visibleValue
#print axioms paddedValue
#print axioms moveValue
end
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h t j : ι→Nat} {z : ι→Control}
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Sub" => fun i=>Sheet.body (2^h i) (2^h i) (Raw.width (d i).v.bits)
local notation "Mks" => fun i=>Codec.marks (2^h i) (pool (d i).q)
local notation "Pg" => fun i=>Codec.word (2^h i)
local notation "Rg" => fun i=>Codec.regs (2^h i) (Raw.width (d i).v.bits)
local notation "W" => fun i=>pool (d i).q
open EntryClock.Private Program
variable {tick : ∀ i,Fin (Shared.ticks (d i).q)}
local notation "Q" => fun i=>(d i).q
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
open Wrap
variable {q : ι→PhaseClock.Plan}
theorem readyAt {r : ∀ i,Trailer (q i)} {t₀ : ∀ i,Fin (Shared.ticks (q i))}
    (a : Gate.TickData b q r t₀ j) :
    b.PolyWord (fun i=>(moveReady (q i) (j i) (t₀ i) (r i)).toNat) := by
  have e : b.PolyWord (fun i=>(decide (readSrc (q i) (t₀ i) (r i) =
      Fin.ofNat 16 ((readData (q i) (t₀ i) (r i)).2.getD 0))).toNat) := by
    refine (eqW a.src a.dst).congr ?_
    intro i
    exact congrArg Bool.toNat (Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq,decide_eq_true_eq];exact ⟨Fin.ext,congrArg Fin.val⟩))
  exact ba (ba a.allow a.align) (ba (ba (bn a.marked) a.free) e)


theorem Selected.cost {x : ∀ i, Trailer (d i).q × (d i).v.Incidence} (a : Selected b d tick x) (s : RawState d b h z)
    (cut : ∀ i,Cut (d i)) (cap : ∀ i,Capped (Q i).D (4*(Q i).b+1))
    (T : b.PolyWord (fun i=>(tick i).val)) (J : b.PolyWord j) (lt : ∀ i,j i<2^h i)
    (nc : ∀ i,calls (x i).2.weight=false) :
    b.Computes sc (fun i=>((d i).v.movingStep (Q i) (A0 i) (d i).fit (cut i) (cap i) (j i)
      (tick i) (x i)).amount (EntryClock.Packet.low (d i).v.bits ((z i).2.2 (j i)))) := by
  have data : Gate.TrailerData b (Q) (fun i=>(x i).1) :=
    ⟨Gate.ofGeometry d s.geom,a.block,a.cursor,a.rank⟩
  have gated := readyAt (data.tick tick T J)
  have cost := a.link.amount (fun i=>EntryClock.Packet.low (d i).v.bits ((z i).2.2 (j i)))
    (s.regLow J lt)
  refine (PolyCan.branch gated.dry Can.zero cost).congr ?_
  intro i
  have hv := moveValue (Q i) (d i).v (d i).fit (j i) (tick i) (x i).1 (x i).2
    (EntryClock.Packet.low (d i).v.bits ((z i).2.2 (j i))) (A0 i) (cut i) (cap i) (nc i)
  refine Eq.trans ?_ hv.symm
  cases moveReady (Q i) (j i) (tick i) (x i).1 <;> rfl
#print axioms readyAt
#print axioms Selected.cost
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h t j : ι→Nat} {z : ι→Control}
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Sub" => fun i=>Sheet.body (2^h i) (2^h i) (Raw.width (d i).v.bits)
local notation "Mks" => fun i=>Codec.marks (2^h i) (pool (d i).q)
local notation "Pg" => fun i=>Codec.word (2^h i)
local notation "Rg" => fun i=>Codec.regs (2^h i) (Raw.width (d i).v.bits)
local notation "W" => fun i=>pool (d i).q
open EntryClock.Private Program
variable {tick : ∀ i,Fin (Shared.ticks (d i).q)}
local notation "Q" => fun i=>(d i).q
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n

section
variable (d : Shelf F.K) (h : Nat) (hl : h≤d.H) (x : Nat) (t : Fin (Shared.ticks d.q))
local notation "Mov" => moving d h hl x t
local notation "Cut0" => (d.capDuet h hl).1
local notation "Cap0" => (d.capDuet h hl).2.1
local notation "A" => d.v.barrier d.low d.n
theorem movingEq : (Mov).deck.labels = catalog d t false := by
  dsimp only [moving,selectMoving]
  split
  · rfl
  · unfold gradedRow;split <;>rfl

theorem movingFact (p₀ : Path) (hp : p₀.length=h) (y : Trailer d.q × d.v.Incidence) :
    let s := d.v.movingStep d.q (A) d.fit (Cut0) (Cap0) (Raw.number p₀) t y
    (Mov).deck.wire p₀ y = s.wire (Raw.number p₀)
      (d.v.movingUp d.q (A) d.fit (Cut0) (Cap0) t p₀ y) ∧
    (∀ z, ((Mov).deck.atom p₀ y).c z =
      s.amount (EntryClock.Packet.low d.v.bits (z (Raw.number p₀)))) ∧
    (∀ z,(Mov).deck.data p₀ y z=0) := by
  have a := d.v.sameWire d.q (A) d.fit (Cut0) (Cap0) t h (2*d.G) p₀ hp y
  have b := d.v.sameAmount d.q (A) d.fit (Cut0) (Cap0) t h (2*d.G) p₀ hp y
  dsimp only [moving,selectMoving]
  split
  · exact ⟨a,b,fun _=>rfl⟩
  · unfold gradedRow;split <;>exact ⟨a,b,fun _=>rfl⟩

theorem movingFree (y : Trailer d.q × d.v.Incidence) (hy : y∈(Mov).deck.labels) :
    calls y.2.weight=false := by
  rw [movingEq] at hy
  obtain ⟨_,_,u⟩ := List.mem_flatMap.mp hy
  obtain ⟨_,_,v⟩ := List.mem_flatMap.mp u
  obtain ⟨_,_,g⟩ := List.mem_flatMap.mp v
  obtain ⟨_,oe,rfl⟩ := List.mem_map.mp g
  simpa using (List.mem_filter.mp oe).2
#print axioms movingEq
#print axioms movingFact
#print axioms movingFree
end
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h t j : ι→Nat} {z : ι→Control}
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Sub" => fun i=>Sheet.body (2^h i) (2^h i) (Raw.width (d i).v.bits)
local notation "Mks" => fun i=>Codec.marks (2^h i) (pool (d i).q)
local notation "Pg" => fun i=>Codec.word (2^h i)
local notation "Rg" => fun i=>Codec.regs (2^h i) (Raw.width (d i).v.bits)
local notation "W" => fun i=>pool (d i).q
open EntryClock.Private Program
variable {tick : ∀ i,Fin (Shared.ticks (d i).q)}
local notation "Q" => fun i=>(d i).q
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n

variable (d : ι→Shelf F.K) (bound : ∀ i,h i≤(d i).H) (time : ι→Nat)
    (tick : ∀ i,Fin (Shared.ticks (d i).q))
local notation "M" => fun i=>moving (d i) (h i) (bound i) (time i) (tick i)
local notation "C0" => fun i=>((d i).capDuet (h i) (bound i)).1
local notation "P0" => fun i=>((d i).capDuet (h i) (bound i)).2.1
theorem movingSelect (a : AtTime b d tick false)
    (facts : Gate.Meta b (fun i=>(d i).q)) (J : b.PolyWord j)
    (lt : ∀ i,j i<(M i).deck.labels.length) :
    Selected b d tick (fun i=>(M i).deck.labels[j i]'(lt i)) := by
  have eq i := movingEq (d i) (h i) (bound i) (time i) (tick i)
  have hl (i) : j i < (catalog (d i) (tick i) false).length :=
    Nat.lt_of_lt_of_eq (lt i) (congrArg List.length (eq i))
  have e : (fun i=>(M i).deck.labels[j i]'(lt i)) =
      (fun i=>(catalog (d i) (tick i) false)[j i]'(hl i)) :=
    funext fun i=>pickEq (eq i) (lt i) (hl i)
  rw [e]
  exact a.select facts J hl

theorem movingLocal {p₀ : ι→Path} (s : RawState d b h z) (a : AtTime b d tick false)
    (T : b.PolyWord (fun i=>(tick i).val)) (J : b.PolyWord j)
    (lt : ∀ i,j i<(M i).deck.labels.length) (P : b.PolyWord (fun i=>Raw.number (p₀ i)))
    (full : ∀ i,(p₀ i).length=h i) :
    Local (M) (fun i=>(M i).deck.labels[j i]'(lt i)) p₀ z b B := by
  let y i : Trailer (d i).q × (d i).v.Incidence := (M i).deck.labels[j i]'(lt i)
  let cut i := ((d i).capDuet (h i) (bound i)).1
  let cap i := ((d i).capDuet (h i) (bound i)).2.1
  let m i := (d i).v.barrier (d i).low (d i).n
  let e i := (d i).v.movingStep (d i).q (m i) (d i).fit (cut i) (cap i)
    (Raw.number (p₀ i)) (tick i) (y i)
  have pos i : (e i).src.val<(e i).dst.val :=
    (d i).v.movingUp (d i).q (m i) (d i).fit (cut i) (cap i) (tick i) (p₀ i) (y i)
  have valid (i : ι) : Raw.number (p₀ i)<2^h i := by rw [←full i];exact (Raw.named _).2
  have nc i := movingFree (d i) (h i) (bound i) (time i) (tick i) (y i)
    (List.getElem_mem (lt i))
  have g := Gate.ofGeometry d s.geom
  have sel : Selected b d tick y := movingSelect d bound time tick a g J lt
  have loc := sel.positions g cut cap T (fun i=>Raw.number (p₀ i))
  have cost := sel.cost s cut cap T P valid nc
  have shifts := rawStep e pos s P valid loc.1 loc.2 sel.link.mask
  have fact i := movingFact (d i) (h i) (bound i) (time i) (tick i) (p₀ i) (full i) (y i)
  exact completeWire (Y₀:=fun i=>Trailer (d i).q × (d i).v.Incidence)
    (fun i=>(M i).deck) p₀ y _ (fun i=>(fact i).1) shifts
    (cost.congr fun i=>((fact i).2.1 _).symm) ((Can.wc 0).congr fun i=>((fact i).2.2 _).symm)
#print axioms movingSelect
#print axioms movingLocal
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B n m k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
variable {d : ι→Shelf F.K} {h t j : ι→Nat} {z : ι→Control}
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Sub" => fun i=>Sheet.body (2^h i) (2^h i) (Raw.width (d i).v.bits)
local notation "Mks" => fun i=>Codec.marks (2^h i) (pool (d i).q)
local notation "Pg" => fun i=>Codec.word (2^h i)
local notation "Rg" => fun i=>Codec.regs (2^h i) (Raw.width (d i).v.bits)
local notation "W" => fun i=>pool (d i).q
open EntryClock.Private Program
variable {tick : ∀ i,Fin (Shared.ticks (d i).q)}
local notation "Q" => fun i=>(d i).q
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n

variable (d : ι→Shelf F.K) (bound : ∀ i,h i≤(d i).H) (time : ι→Nat)
    (tick : ∀ i,Fin (Shared.ticks (d i).q))
local notation "M" => fun i=>moving (d i) (h i) (bound i) (time i) (tick i)
local notation "C0" => fun i=>((d i).capDuet (h i) (bound i)).1
local notation "P0" => fun i=>((d i).capDuet (h i) (bound i)).2.1
theorem movingSource (a : Gate.SetUp b B d h) (links : Links b d)
    (T : b.PolyWord (fun i=>(tick i).val)) : Source b B (M) := by
  have facts := Gate.ofGeometry d a.geom
  have c := links (.along b id) rfl tick T false
  refine ⟨a.lim,setupRoom a,(WordIn.wc 2).mul a.G,a.geom.half,
    (c.count facts).congr (fun i=>(congrArg List.length (movingEq _ _ _ _ _)).symm),?_,?_⟩
  · intro i
    exact ⟨(Shared.Deck.init (d i).q (nul (d i).q)).2,
      (d i).v.z (d i).q,(d i).v.z (d i).q,Event.pass⟩
  intro κ q f r eq j p₀ z J lt P full Z ok
  exact movingLocal (p₀:=p₀) (z:=z) (fun i=>d (f i)) (fun i=>bound (f i))
    (fun i=>time (f i)) (fun i=>tick (f i)) ⟨a.geom.via r eq,Z,ok⟩
    (links r eq (fun i=>tick (f i)) (draw r T) false) (draw r T) J lt P
    (fun i=>(full i).trans (movePattern _ _ _ _ _).height)

theorem motionCode (rule : DenseCode.RunShell (F:=F) mode) (a : Gate.SetUp b B d h)
    (links : Links b d) : Duet.MotionCode d bound time b B := by
  intro κ c f r eq t T
  have src := movingSource (fun i=>d (f i)) (fun i=>bound (f i)) (fun i=>time (f i)) t
    (a.via r eq) (Links.via links r eq) T
  intro μ k u l same
  exact authorized src (DenseCode.wireNode rule src) l same
#print axioms movingSource
#print axioms motionCode
end
end HalitZiyaKARTALNative71.Edge
end
