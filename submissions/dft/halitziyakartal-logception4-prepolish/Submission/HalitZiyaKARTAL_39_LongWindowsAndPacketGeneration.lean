prelude
import Submission.HalitZiyaKARTAL_29_WalshWrappersAndTiming
import Submission.HalitZiyaKARTAL_35_CorrectionStreams
import Submission.HalitZiyaKARTAL_36_MarkerControlsAndEventEndpoints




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


theorem longFromBands
    (y : Cold.Earlier c (Big) h (fun i t p l=>
      (((Src) i).previous (h i) (hl i) t p l).val.rows))
    (program : Cold.ClockPrograms (Src) hp hl long c (Big)) :
    Cold.Rows c (Big) (fun i=>((Parts) i).box.rows) := by
  have ax := activeAxis (mode:=mode) (F:=F) j low idx
  have route := atHeight j low idx link same H₀ hl
  have lim : Small (Big) c.size := by rw [same];exact smallActive.reindex (fun i=>j (u i))
  have G : c.PolyWord (fun i=>((Src) i).G) :=
    draw link (ax.power ax.exponent (fun _=>by omega))
  have bill := Cold.partsFee (Src) hp hl long route (Cold.scanBound (Src) G.small)
  have n0 := program c id ⟨Can.id,Small.self _⟩ rfl (fun _=>0) (.wc 0) (fun _=>Nat.two_pow_pos _)
  have cc := Cold.allCorrections (Src) hp hl long lim route (fun _=>rfl) bill n0
  have T : c.PolyWord (fun i=>2^h i) :=
    H₀.pow2 ((draw link ax.homes).small.mono fun i=>Nat.pow_le_pow_right (by decide) (hl i))
  have paths := Cold.allWalks (Src) hp hl long lim route (fun _=>rfl) T bill (Cold.allLaunches (Src) hp hl long lim route G.small program)
  exact finishLong j low idx link same hp hl H₀ long y cc.1 cc.2 paths.1 paths.2
#print axioms longFromBands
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


set_option exponentiation.threshold 4660


theorem fromShelf (z : NeedShelf (F:=F) (mode:=mode) j low idx) :
    PolyCan mode (N0) (U) liveTy (.a rowTy) (liveInput j low idx)
      (fun i=>sequence ((Box) i).rows) := by
  refine allLevels j low idx ?_ (shortBranch j low idx (fromShelfShort j low idx z))
  intro κ c u h link same hp hl h0 long prev
  refine longFromBands j low idx link same hp hl h0 long prev ?_
  intro ρ b f access eq x X ok
  have g : b.PolyReads c f := ⟨access.1.toPoly _,access.2⟩
  have size : b.size=(fun i=>(Live).size (u (f i))) := by rw [eq,same]
  have hh : b.PolyWord (fun i=>h (f i)) := draw g h0
  exact fromShelfLong j low idx z (c:=b) (u:=fun i=>u (f i)) (h:=fun i=>h (f i))
    (g.next link) size (fun i=>hp (f i)) (fun i=>hl (f i)) hh (fun i=>long (f i)) x X ok
#print axioms fromShelf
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

def NeedReached :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} {h : κ→Nat},
    c.PolyReads (Live) u → c.size=(fun i=>(Live).size (u i)) →
    ∀ (hp : ∀ i,0<h i) (hl : ∀ i,h i≤((Tasks) (u i)).H), c.PolyWord h →
    ∀ (t : κ→Nat), c.PolyWord t → (∀ i,t i<2^h i) →
    (∀ i,t i=0 ∨ ((Tasks) (u i)).Q≤(2^h i)^4) →
    Duet.Need (fun i=>(Tasks) (u i)) hp hl c (fun i=>(N0) (u i)) t

theorem fromReachedShort (Y : NeedReached (F:=F) (mode:=mode) j low idx) :
    NeedShort (F:=F) (mode:=mode) j low idx := by
  intro κ c u h link same hp hl K _
  have lim : Small (fun i=>(N0) (u i)) c.size := by rw [same];exact smallActive.reindex (fun i=>j (u i))
  exact Duet.shortBand (fun i=>(Tasks) (u i)) hp hl lim
    (geometryAt j low idx link same K hl)
    (Y link same hp hl K (fun _=>0) (.wc 0) (fun _=>Nat.two_pow_pos _) (fun _=>Or.inl rfl))

theorem fromReachedLong (Y : NeedReached (F:=F) (mode:=mode) j low idx)
    {κ : Type} {c : Bench mode κ} {u : κ→ι} {h : κ→Nat}
    (link : c.PolyReads (Live) u) (same : c.size=(fun i=>(Live).size (u i)))
    (hp : ∀ i,0<h i) (hl : ∀ i,h i≤((Tasks) (u i)).H) (K : c.PolyWord h)
    (long : ∀ i,((Tasks) (u i)).Q≤(2^h i)^4)
    (t : κ→Nat) (T : c.PolyWord t) (lt : ∀ i,t i<2^h i) :
    Cold.Rows c (fun i=>(N0) (u i)) (fun i=>
      (((Tasks) (u i)).normal (h i) (hp i) (hl i) (long i) (t i)).rows) := by
  have lim : Small (fun i=>(N0) (u i)) c.size := by rw [same];exact smallActive.reindex (fun i=>j (u i))
  exact Duet.longBand (fun i=>(Tasks) (u i)) hp hl long lim
    (geometryAt j low idx link same K hl) T (Y link same hp hl K t T lt (fun i=>Or.inr (long i)))

theorem fromReached (z : NeedReached (F:=F) (mode:=mode) j low idx) :
    PolyCan mode (N0) (U) liveTy (.a rowTy) (liveInput j low idx)
      (fun i=>sequence ((Box) i).rows) := by
  refine allLevels j low idx ?_ (shortBranch j low idx (fromReachedShort j low idx z))
  intro κ c u h link same hp hl h0 long prev
  refine longFromBands j low idx link same hp hl h0 long prev ?_
  intro ρ b f access eq x X ok
  have g : b.PolyReads c f := ⟨access.1.toPoly _,access.2⟩
  have size : b.size=(fun i=>(Live).size (u (f i))) := by rw [eq,same]
  have hh : b.PolyWord (fun i=>h (f i)) := draw g h0
  exact fromReachedLong j low idx z (c:=b) (u:=fun i=>u (f i)) (h:=fun i=>h (f i))
    (g.next link) size (fun i=>hp (f i)) (fun i=>hl (f i)) hh (fun i=>long (f i)) x X ok
#print axioms fromReached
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
local notation "N0" => fun i => N (j i)
local notation "Live" => liveBench (F:=F) j low idx mode

variable [Char0]

open Wrap EntryClock.Instance.Copies.Track

open Graph.Signed Graph.Signed.Stationary PhaseClock KeySpace





local notation "Tasks" => shelf (F:=F) j low idx


set_option exponentiation.threshold 4660



def Sources :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} {h : κ→Nat},
    c.PolyReads (Live) u → c.size=(fun i=>(Live).size (u i)) →
    ∀ (hp : ∀ i,0<h i) (hl : ∀ i,h i≤((Tasks) (u i)).H), c.PolyWord h →
    ∀ (t : κ→Nat), c.PolyWord t → (∀ i,t i<2^h i) →
    (∀ i,t i=0 ∨ ((Tasks) (u i)).Q≤(2^h i)^4) →
    (∀ i,0<((Tasks) (u i)).span (h i) (t i)) →
    let d i := (Tasks) (u i)
    let B i := (N0) (u i)
    Duet.PatchCode d hl t c B ∧ Duet.TickCode d hp hl t c B ∧
    ∀ back stop, Edge.Authorized c B
      (fun i=>Edge.ending (d i) (h i) (hl i) (t i) back stop)

theorem sourcesReached (check : Gate.CheckAll (F:=F) mode)
    (sources : Sources (F:=F) (mode:=mode) j low idx) :
    NeedReached (F:=F) (mode:=mode) j low idx := by
  intro κ c u h link same hp hl h0 t T lt seen
  let keep i := ((Tasks) (u i)).span (h i) (t i)≠0
  let a := Subtype.val (p:=keep)
  let f : (c.along a).PolyReads c a := .along _ _
  let d i := (Tasks) (u (a i))
  have z (i : {i//keep i}) : 0<(d i).span (h (a i)) (t (a i)) := Nat.pos_of_ne_zero i.property
  have lim : Small (fun i=>(N0) (u i)) c.size := by rw [same];exact smallActive.reindex (fun i=>j (u i))
  have G := (geometryAt j low idx link same h0 hl).via f rfl
  have src := sources (h:=fun i=>h (a i)) (f.next link) (congrArg (fun r i=>r (a i)) same)
    (fun i=>hp (a i)) (fun i=>hl (a i)) (draw f h0)
    (fun i=>t (a i)) (draw f T) (fun i=>lt (a i)) (fun i=>seen (a i)) z
  refine ⟨?_,?_,(gateAt j low idx link same hl h0).gate hp T check⟩
  · exact Duet.layerInOrder d (fun i=>hp (a i)) (fun i=>hl (a i)) (lim.reindex a) G
      (draw f T) z (fun i=>seen (a i)) src.1 src.2.1
  · exact fun back stop=>Edge.edgeNative d (fun i=>hp (a i)) (fun i=>hl (a i)) back stop
      (lim.reindex a) G (draw f h0) (draw f T) (src.2.2 back stop)
#print axioms sourcesReached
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
local notation "N0" => fun i => N (j i)
local notation "Live" => liveBench (F:=F) j low idx mode

variable [Char0]

open Wrap EntryClock.Instance.Copies.Track

open Graph.Signed Graph.Signed.Stationary PhaseClock KeySpace

local notation "Tasks" => shelf (F:=F) j low idx

set_option exponentiation.threshold 4660

def Packets :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} {h : κ→Nat},
    c.PolyReads (Live) u → c.size=(fun i=>(Live).size (u i)) →
    ∀ (hp : ∀ i,0<h i) (hl : ∀ i,h i≤((Tasks) (u i)).H), c.PolyWord h →
    ∀ (t : κ→Nat), c.PolyWord t → (∀ i,t i<2^h i) →
    (∀ i,t i=0 ∨ ((Tasks) (u i)).Q≤(2^h i)^4) →
    (∀ i,0<((Tasks) (u i)).span (h i) (t i)) →
    let d i := (Tasks) (u i)
    let B i := (N0) (u i)
    Duet.PatchCode d hl t c B ∧ Duet.StillCode d hp hl c B ∧
    Duet.MotionCode d hl t c B ∧
    ∀ back stop, Edge.Authorized c B
      (fun i=>Edge.ending (d i) (h i) (hl i) (t i) back stop)


theorem packetsSource (s : Packets (F:=F) (mode:=mode) j low idx) :
    Sources (F:=F) (mode:=mode) j low idx := by
  intro κ c u h link same hp hl h0 t T lt seen hm
  obtain ⟨patch,st,mv,ends⟩ := s (h:=h) link same hp hl h0 t T lt seen hm
  have lim : Small (fun i=>(N0) (u i)) c.size := by rw [same];exact smallActive.reindex (fun i=>j (u i))
  let d i := (Tasks) (u i)
  have g := geometryAt j low idx link same h0 hl
  refine ⟨patch,Duet.tickCodes d hp hl hm lim g T seen ?_,ends⟩
  intro ρ r v access eq flag z Z
  exact Duet.tickCore (fun i=>d (v i)) (fun i=>hp (v i)) (fun i=>hl (v i))
    (fun i=>hm (v i)) flag z (by rw [eq];exact lim.reindex v)
    (g.via access eq) (draw access T) (fun i=>seen (v i))
    (st access eq flag z Z) (fun _=>mv access eq z Z)
#print axioms packetsSource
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

def ReachedPrograms (mode : Bool) : Prop :=
  ∀ {ι : Type} (j : ι→Domain) (low : ι→Nat→Bool)
    (idx : ∀ i, Fin (plans (level (j i)) (large (j i)) (low i)).length),
    Planner.NeedReached (F:=F) (mode:=mode) j low idx

theorem fromReachedPrograms (program : ∀ mode,ReachedPrograms (F:=F) mode) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) := by
  apply fromWindows
  intro mode ι j low idx
  exact Planner.fromReached (F:=F) (mode:=mode) j low idx (program mode j low idx)

#print axioms fromReachedPrograms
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

def SourcePrograms (mode : Bool) : Prop :=
  ∀ {ι : Type} (j : ι→Domain) (low : ι→Nat→Bool)
    (idx : ∀ i, Fin (plans (level (j i)) (large (j i)) (low i)).length),
    Planner.Sources (F:=F) (mode:=mode) j low idx

theorem fromSourcePrograms (check : ∀ mode, Gate.CheckAll (F:=F) mode)
    (program : ∀ mode,SourcePrograms (F:=F) mode) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) := by
  apply fromReachedPrograms
  intro mode ι j low idx
  exact Planner.sourcesReached (F:=F) (mode:=mode) j low idx (check mode) (program mode j low idx)

#print axioms fromSourcePrograms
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

def PacketPrograms (mode : Bool) : Prop :=
  ∀ {ι : Type} (j : ι→Domain) (low : ι→Nat→Bool)
    (idx : ∀ i, Fin (plans (level (j i)) (large (j i)) (low i)).length),
    Planner.Packets (F:=F) (mode:=mode) j low idx

theorem fromPacketPrograms (check : ∀ mode, Gate.CheckAll (F:=F) mode)
    (program : ∀ mode,PacketPrograms (F:=F) mode) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) := by
  apply fromSourcePrograms check
  intro mode ι j low idx
  exact Planner.packetsSource (F:=F) (mode:=mode) j low idx (program mode j low idx)

#print axioms fromPacketPrograms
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

open Graph.Signed Graph.Signed.Stationary PhaseClock KeySpace
local notation "AA" => fun i=>Score.chart ((V) i) ((H) i) (Shared.pool ((Q) i))
local notation "WW" => fun i=>Meter.r (Rate.lg ((v) i)) 10000
local notation "BL" => fun i=>Codec.bank (Twin.digits ((WW) i) 17)
    (fun _=>Twin.blank ((WW) i)) (Shared.ticks ((Q) i))




local notation "Box" => fun i=>innerBox (Inv) ((v) i) (large (j i)) (low i) (idx i)

local notation "Tasks" => shelf (F:=F) j low idx


set_option exponentiation.threshold 4660

def NeedBands :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} {h : κ→Nat},
    c.PolyReads (Live) u → c.size=(fun i=>(Live).size (u i)) →
    ∀ (hp : ∀ i,0<h i) (hl : ∀ i,h i≤((Tasks) (u i)).H), c.PolyWord h →
    ∀ (x : κ→Nat), c.PolyWord x → (∀ i,x i<2^h i) →
    (∀ i, (2^h i)^4<((Tasks) (u i)).Q → x i=0) →
    Outer.RowsCode c (fun i=>(N0) (u i))
      (fun i=>((Tasks) (u i)).visible (h i) (hp i) (hl i) (x i))

theorem fromBands (z : NeedBands (F:=F) (mode:=mode) j low idx) :
    PolyCan mode (N0) (U) liveTy (.a rowTy) (liveInput j low idx)
      (fun i=>sequence ((Box) i).rows) := by
  refine allLevels j low idx ?_ (shortBranch j low idx ?_)
  · intro κ c u h link same hp hl h0 long prev
    refine longFromBands j low idx link same hp hl h0 long prev ?_
    intro ρ b f access eq x X ok
    have g : b.PolyReads c f := ⟨access.1.toPoly _,access.2⟩
    have size : b.size=(fun i=>(Live).size (u (f i))) := by rw [eq,same]
    have hh : b.PolyWord (fun i=>h (f i)) := draw g h0
    have code := z (c:=b) (u:=fun i=>u (f i)) (h:=fun i=>h (f i))
      (g.next link) size (fun i=>hp (f i)) (fun i=>hl (f i)) hh x X ok
      (fun i hlt=>(Nat.not_lt.mpr (long (f i)) hlt).elim)
    refine code.congr ?_
    intro i
    exact congrArg sequence (((Tasks) (u (f i))).normalRows (h (f i)) (hp (f i))
      (hl (f i)) (long (f i)) (x i)).symm
  · intro κ c u h link same hp hl h0 _short
    exact z link same hp hl h0 (fun _=>0) (.wc 0) (fun _=>Nat.two_pow_pos _) (fun _ _=>rfl)

#print axioms fromBands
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

def BandPrograms (mode : Bool) : Prop :=
  ∀ {ι : Type} (j : ι→Domain) (low : ι→Nat→Bool)
    (idx : ∀ i, Fin (plans (level (j i)) (large (j i)) (low i)).length),
    Planner.NeedBands (F:=F) (mode:=mode) j low idx

theorem fromBandPrograms (program : ∀ mode,BandPrograms (F:=F) mode) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) := by
  apply fromWindows
  intro mode ι j low idx
  exact Planner.fromBands (F:=F) (mode:=mode) j low idx (program mode j low idx)

#print axioms fromBandPrograms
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

def ShelfPrograms (mode : Bool) : Prop :=
  ∀ {ι : Type} (j : ι→Domain) (low : ι→Nat→Bool)
    (idx : ∀ i, Fin (plans (level (j i)) (large (j i)) (low i)).length),
    Planner.NeedShelf (F:=F) (mode:=mode) j low idx

theorem fromShelfPrograms (program : ∀ mode,ShelfPrograms (F:=F) mode) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) := by
  apply fromWindows
  intro mode ι j low idx
  exact Planner.fromShelf (F:=F) (mode:=mode) j low idx (program mode j low idx)

#print axioms fromShelfPrograms
end Emit
end
end HalitZiyaKARTALNative71
end
