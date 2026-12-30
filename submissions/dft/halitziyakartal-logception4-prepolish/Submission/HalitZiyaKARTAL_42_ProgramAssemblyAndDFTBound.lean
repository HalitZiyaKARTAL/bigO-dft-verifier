prelude
import Submission.HalitZiyaKARTAL_37_StationaryAndMovingTicks
import Submission.HalitZiyaKARTAL_41_ForestTablesAndSharedPatches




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

local notation "Tasks" => shelf (F:=F) j low idx

theorem treeNative : Trees.Suite (Live) (fun i=>((V) i).forest) := by
  have A := activeAxis (F:=F) (mode:=mode) j low idx
  have G := (geometryFacts (mode:=mode) (F:=F) j low idx).guard.unit.room
  have small : Small (U) (fun i=>2^treeWord ((m) i)) := by
    refine G.mono ?_
    intro i
    apply Nat.pow_le_pow_right (by decide)
    rw [←treeBits (halfLaw (Inv)) (low i) ((m) i)]
    exact Nat.le_add_left _ 1
  exact Trees.tower (l:=low) (halfLaw (Inv)) Duet.halfCode A.m A.leaves small Can.first.snd.snd

theorem treeCoeff : Edge.TreeCoeff (Live) (Tasks) := by
  intro κ c u r _ x y X Y _ hy
  exact (treeNative (F:=F) (mode:=mode) j low idx).entry r X Y hy

theorem linksPacket (links : Edge.Links (Live) (Tasks)) :
    Packets (F:=F) (mode:=mode) j low idx := by
  intro κ c u h link same hp hl H₀ t T _ seen hm
  let d i := (Tasks) (u i)
  have base := gateAt (F:=F) j low idx link same hl H₀
  have w : Edge.Links c d := Edge.Links.via links link same
  exact ⟨Duet.patch81 DenseCode.runShell base T hm,
    Duet.still81 DenseCode.runShell base w hp hm seen,
    Edge.motionCode d hl t DenseCode.runShell base w,
    fun back stop=>Edge.endpoint d hl t back stop DenseCode.runShell base⟩
#print axioms treeCoeff
#print axioms linksPacket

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

local notation "Tasks" => shelf (F:=F) j low idx

def BookLaw (mode : Bool) : Prop :=
  ∀ {ι : Type} {b : Bench mode ι} {B h : ι→Nat} {d : ι→Shelf F.K},
    Edge.Work b B d h → Edge.ClockBook Edge.wireFormat b d

theorem packetAt (book : BookLaw (F:=F) mode) (law : Edge.EventLaw (F:=F) mode)
    (trace : Edge.TreeTrace (Live) (Tasks)) : Packets (F:=F) (mode:=mode) j low idx := by
  have G : Gate.SetUp (Live) (N0) (Tasks) (fun _=>0) :=
    gateAt (F:=F) j low idx (Trees.eye (Live)) rfl (fun _=>Nat.zero_le _) (.wc 0)
  have z : Edge.Work (Live) (N0) (Tasks) (fun _=>0) :=
    ⟨G,⟨treeCoeff (F:=F) (mode:=mode) j low idx,trace⟩,law⟩
  intro κ c u h r t hp hl Y
  exact linksPacket (F:=F) (mode:=mode) j low idx ((book z).links (Gate.ofGeometry (Tasks) G.geom)
    (fun i=>(((Tasks) i).capDuet 0 (Nat.zero_le _)).1)) r t hp hl Y
#print axioms packetAt

end
end Planner
end HalitZiyaKARTALNative71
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
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

theorem voidResponse (a : Work b B d h) (z l : ι→Int) :
    Response b d (fun i=>(none,z i,l i)) := by
  refine ⟨.wc 1,?_⟩
  have Z : b.Computes w (fun _=>0) := Can.wc 0
  have I := Z.pair Z
  have K := Z.pair (Z.pair (Z.pair I))
  have P := Z.pair ((I.pair Z).pair (Z.pair (K.pair Z)))
  have v₀ : b.Computes stateKind (fun i=>stateCell (d i) (none,0,0)) := P.pair (I.pair I)
  exact ReachList.one (s:=p stateKind eventKind)
    (f:=fun i=>wireFormat.pair (d i)) (x:=fun _=>((none,0,0),.pass)) (v₀.pair a.events.pass)

variable {x y : ∀ i,(d i).v.Vertex}
theorem Prompt.change (p : Prompt b d x) (e : ∀ i,x i=y i) : Prompt b d y := funext e ▸ p
theorem Response.change (p : Response b d x) (e : ∀ i,x i=y i) : Response b d y := funext e ▸ p

theorem blankCase (a : Work b B d h) (e : ∀ i,(stateCell (d i) (x i)).1.1=0) :
    Response b d x := by
  refine (voidResponse a (fun i=>(x i).2.1) (fun i=>(x i).2.2)).change ?_
  intro i
  have w := e i
  generalize x i=y at w ⊢
  obtain ⟨_|⟨v,_|r⟩,z,l⟩ := y
  · rfl
  · exact absurd w (by exact Nat.one_ne_zero)
  · exact absurd w (by exact Nat.one_ne_zero)
#print axioms blankCase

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
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

variable {x : ∀ i,(d i).v.Vertex}
theorem readyCase (a : Work b B d h) (law : AnswerLaw (F:=F) mode) (p : Prompt b d x)
    (e : ∀ i,(stateCell (d i) (x i)).1.1≠0)
    (w₀ : ∀ i,(stateCell (d i) (x i)).1.2.2.1=0) :
    Response b d x := by
  have H (i:ι) : ∃ v:Pos,x i = (some (v,none),(x i).2.1,(x i).2.2) := by
    have u := e i
    have g := w₀ i
    generalize x i=y at u g ⊢
    obtain ⟨_|⟨v,_|r⟩,z,l⟩ := y
    · exact absurd rfl u
    · exact ⟨v,rfl⟩
    · exact absurd g Nat.one_ne_zero
  let v i := Classical.choose (H i)
  have L := law.ready a v (fun i=>(x i).2.1) (fun i=>(x i).2.2)
    (p.change fun i=>Classical.choose_spec (H i))
  exact L.change fun i=>(Classical.choose_spec (H i)).symm

theorem activeCase (a : Work b B d h) (law : AnswerLaw (F:=F) mode) (p : Prompt b d x)
    (e : ∀ i,(stateCell (d i) (x i)).1.1≠0)
    (w₀ : ∀ i,(stateCell (d i) (x i)).1.2.2.1≠0) :
    Response b d x := by
  have H (i:ι) : ∃ v:Pos × (d i).v.cells.Ids × Nat,
      x i = (some (v.1,some (v.2.1,v.2.2)),(x i).2.1,(x i).2.2) := by
    have u := e i
    have g := w₀ i
    generalize x i=y at u g ⊢
    obtain ⟨_|⟨v,_|r⟩,z,l⟩ := y
    · exact absurd rfl u
    · exact absurd rfl g
    · exact ⟨(v,r),rfl⟩
  let v i := Classical.choose (H i)
  have L := law.active a (fun i=>(v i).1) (fun i=>(v i).2.1) (fun i=>(v i).2.2)
    (fun i=>(x i).2.1) (fun i=>(x i).2.2) (p.change fun i=>Classical.choose_spec (H i))
  exact L.change fun i=>(Classical.choose_spec (H i)).symm
#print axioms activeCase
#print axioms readyCase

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
set_option maxHeartbeats 2400000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box.Fan
set_option quotPrecheck false
open Program
variable {d : ι→Shelf F.K} {h t j : ι→Nat}
local notation "Q" => fun i=>(d i).q
local notation "V" => fun i=>(d i).v
local notation "R0" => fun i=>(d i).v.forest
local notation "A0" => fun i=>(d i).v.barrier (d i).low (d i).n
attribute [local instance] Instance.dec

variable {x : ∀ i,(d i).v.Vertex}
theorem responseLive (a : Work b B d h) (law : AnswerLaw (F:=F) mode) (p : Prompt b d x)
    (e : ∀ i,(stateCell (d i) (x i)).1.1≠0) : Response b d x := by
  let flag i := (stateCell (d i) (x i)).1.2.2.1=0
  have y : Gate.Tests b flag := testWord b p.state.fst.snd.snd.fst (Can.wc 0)
  refine Response.cut y ?_ ?_
  · exact readyCase (a.subset flag) law (p.via (.along b Subtype.val))
      (fun i=>e i.val) (fun i=>i.property)
  · exact activeCase (a.subset (fun i=>¬flag i)) law (p.via (.along b Subtype.val))
      (fun i=>e i.val) (fun i=>i.property)

theorem responseAll (a : Work b B d h) (law : AnswerLaw (F:=F) mode) (p : Prompt b d x) :
    Response b d x := by
  let flag i := (stateCell (d i) (x i)).1.1=0
  have y : Gate.Tests b flag := testWord b p.state.fst.fst (Can.wc 0)
  refine Response.cut y ?_ ?_
  · exact blankCase (a.subset flag) (fun i=>i.property)
  · exact responseLive (a.subset (fun i=>¬flag i)) law (p.via (.along b Subtype.val))
      (fun i=>i.property)

theorem makeBook (law : AnswerLaw (F:=F) mode) : Planner.BookLaw (F:=F) mode := by
  intro ι b B h d a
  refine ⟨seedState a.base,?_,?_,?_,?_⟩
  · intro κ c u _ _ x y _ _ X Y
    exact testState X Y
  · intro κ c u r eq t _ x hx X
    have q : Prompt c (fun i=>d (u i)) x :=
      ⟨X,fun i=>⟨(t i).val,Nat.le_of_lt (t i).isLt,roomFront (Nat.le_of_lt (t i).isLt) (hx i)⟩⟩
    exact (responseAll (a.via r eq) law q).list.code
  · intro κ c u r eq x hx X
    have q : Prompt c (fun i=>d (u i)) x := ⟨X,fun i=>roomIssued (hx i)⟩
    exact (responseAll (a.via r eq) law q).stop
  · intro κ c u r eq _ _ e _ read
    exact weightState (a.base.via r eq) e read
#print axioms makeBook

end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {mode : Bool}
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200
noncomputable section

open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
open Query
namespace Emit

open AxisTensor Modulus Parcel DigitArith ReelKit Spectral SumRing Festival PlainAxis Dual
open Pro9.B10.Q64
variable [Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]

omit [Quarter] [PhaseLaw] [Dual] [Reflect] in
theorem answered (ans : Edge.AnswerLaw (F:=F) mode) : PacketPrograms (F:=F) mode := by
  intro ι j low idx κ c u h read same hp hl H₀
  exact Planner.packetAt (F:=F) (mode:=mode) j low idx (Edge.makeBook ans) Edge.eventLaw
    (Edge.treeTrace (F:=F) (mode:=mode) j low idx) read same hp hl H₀

theorem fromAnswers (ans : ∀ mode, Edge.AnswerLaw (F:=F) mode) :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) := by
  apply fromPackets
  intro mode ι j low idx
  exact answered (ans mode) j low idx
#print axioms answered
#print axioms fromAnswers
end Emit
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
namespace HalitZiyaKARTALNative71.Emit
open Query
variable [F : Venue] [Char0] {mode : Bool}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
noncomputable section


theorem scriptRowsOfAnswers (ans : Edge.AnswerLaw (F:=F) mode) :
    RowsCode (F:=F) mode := by
  refine rows (Wrap.all mode) (live ?_)
  intro ι j low idx
  apply Planner.fromReached (F:=F) (mode:=mode) j low idx
  apply Planner.sourcesReached (F:=F) (mode:=mode) j low idx (Gate.checkAll mode)
  exact Planner.packetsSource (F:=F) (mode:=mode) j low idx (answered ans j low idx)



theorem setupBoundOfAnswers (ans : ∀mode,Edge.AnswerLaw (F:=F) mode) :
    ∃d:Nat,∀e:Nat,d≤e → localGeneration (F:=F) (Global.limit 1 e) := by
  obtain ⟨i,h⟩ := generate (scriptRowsOfAnswers (ans false))
  obtain ⟨j,k⟩ := generate (scriptRowsOfAnswers (ans true))
  refine ⟨i+j,?_⟩
  intro e large mode
  cases mode
  · exact h _ (by omega)
  · exact k _ (by omega)

#print axioms scriptRowsOfAnswers
#print axioms setupBoundOfAnswers
end
end HalitZiyaKARTALNative71.Emit
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape Pro8.MixedLifts
open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
namespace HalitZiyaKARTALNative71
variable [F : Venue] [Char0] {mode : Bool} {cl : Paint}
set_option maxHeartbeats 2300000
set_option maxRecDepth 4400
noncomputable section

theorem explicitRowsCode : Emit.RowsCode (F:=F) mode :=
  Emit.scriptRowsOfAnswers Edge.answerLaw



theorem explicitGeneration :
    ∃d:Nat,∀e:Nat,d≤e → localGeneration (F:=F) (Global.limit 1 e) :=
  Emit.setupBoundOfAnswers (fun _=>Edge.answerLaw)

theorem explicitBody : NativeBody (σ:=F) mode cl := by
  obtain ⟨d,gen⟩ := explicitGeneration (F:=F)
  let base := explicitBuilder (division (F:=F))
  let G := Global.limit 1 d
  have q := Global.atLimit base 1 d
  have h := Meter.supplyFamily ((division (F:=F)).inv 1) G 379 id Global.generate base.program q
  have z := compileLarge (cl:=cl) G 379 id Global.generate base.program q
    (gen d (Nat.le_refl _) mode)
  exact nativeBody h (dispatch h (largeTransfer G id Global.generate base.program z))



theorem explicitPaired :
    Can mode (fun i : Job × Line => 2^i.1.k) (arg cl) (TapeTy cl)
      (fun i => ((i.1.k,i.1.g),Tape.tab (2^i.1.k) i.2))
      (fun i => Tape.tab (2^i.1.k) (ChirpKernel.K i.1.g i.2))
      (fun i => 2^i.1.k * (i.1.g.sqrt * 2^(56*Rate.level 10000 i.1.g))) := by
  let B (i:Job × Line) := 2^i.1.k
  have fuel : Small B (fun i=>i.1.g+1) :=
    (Small.self B).mono fun i=>by
      have h := i.1.space
      have e : i.1.k < B i := Nat.lt_two_pow_self
      omega
  have header : Can mode B (arg cl) (p w (arg cl))
      (fun i=>(key i.1,Tape.tab (B i) i.2))
      (fun i=>(i.1.g+1,key i.1,Tape.tab (B i) i.2))
      (fun i=>price i.1) := (Can.first.snd.wadd (Can.wc 1) fuel).pair Can.id
  have z := header.then_do (close explicitBody pricePos)
  simpa only [key,B,action,price,Rate.level,Pro9.B10.Q64.Flat.Scalar66.level,starEq] using z

#print axioms explicitRowsCode
#print axioms explicitGeneration
#print axioms explicitBody
#print axioms explicitPaired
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

theorem downward (Y : Clocked (F:=F) j low idx mode) :
    (Code) (fun i=>((Pcs) i).sink) := by
  have len : Small (U) (fun i=>(((Down) i).run ((Cap) i)).length) := by
    refine (Active.pieceFee (F:=F) j low idx).mono ?_
    intro i
    erw [←selectedDown]
    exact Nat.le_trans (Rows.Raw.listSize _) (Instance.streamCharge ((Pcs) i) (Nat.two_pow_pos _)).1
  have a0 := routing (F:=F) (mode:=mode) j low idx
  have T : (Live).PolyWord (Cap) := (activeAxis (F:=F) (mode:=mode) j low idx).homes
  refine (a0.downCode (smallActive.reindex j) (Block) T (acrossTime j low idx Y) len).congr ?_
  intro i
  exact congrArg sequence (selectedDown (Inv) ((v) i) (large (j i)) (low i) (idx i)).symm

#print axioms downward
end
end Planner
end HalitZiyaKARTALNative71
end


section
namespace EntryClock.Instance.Copies
open Lean.Grind PhaseClock PaperCompact PaperCutoff PaperCompact.Cross Graph Graph.Signed Graph.Signed.Stationary
open Graph.Signed.Stationary.Grid.Wire Shared Ascent
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000
set_option maxRecDepth 7800
set_option exponentiation.threshold 4660
variable {K : Type} [CommRing K] (inv : Division K) (u : Nat)
    (large : 2^80 ≤ Rate.lg u) (low : Nat → Bool)
local notation "M" => heightIndex u
local notation "B" => Rate.lg u
local notation "W" => Meter.r (B) 10000
local notation "G" => Meter.g u
local notation "D" => dimensions u large
local notation "Pos" => And.left (D)
local notation "Base" => And.left (And.right (D))
local notation "Fit" => And.left (And.right (And.right (D)))
local notation "H" => Meter.height u (M) (B)
local notation "V" => actualInstance inv u large low
local notation "QS" => plans u large low
variable (i : Fin (plans u large low).length)
local notation "Q" => (QS)[i.val]'i.isLt
local notation "Bits" => innerBits inv u large low i
local notation "Pieces" => innerPieces inv u large low i
variable (clock : Nat) (hm : 0<widthAt inv u large low i clock)
include hm in
theorem deckCharged (back : Bool) :
    (deckAt inv u large low i clock).loaded back (bandAt inv u large low i clock).fee := by
  have hl : 0<Shared.count (Q) := by
    have e := (labelBounds (Q)).2
    have h : 0<labels (Q) := Nat.two_pow_pos _
    omega
  have proof := Ribbon.Parts.shellBound (inv.inv 1) hl (labels (Q)) hm
    (deckAt inv u large low i clock) (show 0<labels (Q) from Nat.two_pow_pos _) back
  refine proof.enlarge ?_
  unfold Port.Box.fee
  rw [bandRows,dite_eq_left hm,←deckCore]
  exact Nat.le_refl _
#print axioms deckCharged
end EntryClock.Instance.Copies
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact Query Emit
namespace Planner
variable [F : Venue] [Char0] {ι : Type} {mode : Bool}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3500
set_option exponentiation.threshold 4660
noncomputable section

variable (j : ι→Domain) (low : ι→Nat→Bool)
    (idx : ∀ i, Fin (plans (level (j i)) (large (j i)) (low i)).length)
local notation "Inv" => division (F:=F)
local notation "u" => level
local notation "U" => fun i => activeSpan (j i)
local notation "N0" => fun i => N (j i)
local notation "S" => fun i => span (j i)
local notation "Input" => Planner.liveInput (F:=F) j low idx
local notation "Q" => Planner.current j low idx
open EntryClock.Shared
local notation "Rk" => fun i=>innerBits (Inv) (u (j i)) (large (j i)) (low i) (idx i)
local notation "Live" => liveBench (F:=F) j low idx mode
local notation "Context" => Shell.larger (Live) (N0)
local notation "Cells" => fun i=>widthAt (Inv) (u (j i)) (large (j i)) (low i) (idx i)
local notation "Block" => fun i=>bandAt (Inv) (u (j i)) (large (j i)) (low i) (idx i)
local notation "Core" => fun i=>coreAt (Inv) (u (j i)) (large (j i)) (low i) (idx i)
local notation "Ord" => fun i=>EntryClock.Instance.Copies.ordinary (Inv) (u (j i)) (large (j i)) (low i) (idx i)
local notation "D" => fun i=>innerPieces (Inv) (u (j i)) (large (j i)) (low i) (idx i)
open EntryClock.Instance.Ribbon
local notation "Deck" => fun i=>deckAt (Inv) (u (j i)) (large (j i)) (low i) (idx i)
local notation "Sizes" => fun i=>labels ((Q) i)
local notation "Homes" => fun i=>Meter.homes (u (j i)) (heightIndex (u (j i))) (Rate.lg (u (j i)))
variable (clock : ι→Nat)

local notation "Exp" => clockBench (F:=F) j low idx clock mode

local notation "Board" => timedBench (F:=F) j low idx clock mode
open EntryClock.Instance
set_option quotPrecheck false
local notation "M" => fun i=>(Cells) i (clock i)
local notation "V" => fun i=>actualInstance (Inv) (u (j i)) (large (j i)) (low i)
local notation "H" => fun i=>Meter.height (u (j i)) (heightIndex (u (j i))) (Rate.lg (u (j i)))
local notation "W" => fun i=>Meter.r (Rate.lg (u (j i))) 10000
local notation "G" => fun i=>Meter.g (u (j i))
local notation "Rad" => fun i=>usedRadius ((H) i) (idx i).val (clock i-((Sizes) i-1))
local notation "Filter" => fun i=>(M) i ≠ 0
local notation "Job" => {i // (Filter) i}
local notation "Bench0" => (Board).onlyWhere (Filter)
local notation "Budget" => fun i:(Job)=>(U) i.val
local notation "Here" => fun i:(Job)=>(Deck) i.val (clock i.val)

def Leaves (mode0 : Bool) := Duet.Instructions (Here) ((timedBench (F:=F) j low idx clock mode0).onlyWhere (Filter)) (Budget)

theorem readyTime (ht : ∀ i,clock i<(Homes) i)
    (Y : Leaves (F:=F) j low idx clock mode) :
    Timed (F:=F) j low idx mode clock := by
  have move := FreeReads.extend (Live) clock (t:=w)
  have len := (currentCount (F:=F) (mode:=mode) j low idx).transfer move
  have fit := smallActive.reindex j
  have n : (Board).WordIn (U) (fun i=>Shared.count ((Q) i)) :=
    ⟨PolyCan.weaken len.dry fit (.self _),len.small.trans fit⟩
  have fee : Small (U) (fun i=>((Block) i (clock i)).fee) :=
    (Active.pieceFee (F:=F) j low idx).mono (fun i=>
      bandBill (Inv) (u (j i)) (large (j i)) (low i) (idx i) (clock i) (ht i))
  let f := Subtype.val (p:=(Filter))
  exact Duet.prepare (Here) (n.transfer (.along _ f)) (fee.reindex f)
    (fun i=>deckCharged (Inv) (u (j i.val)) (large (j i.val)) (low i.val) (idx i.val)
      (clock i.val) (Nat.pos_of_ne_zero i.property))
    Y (timedBare j low idx clock ht) (timedMidFee j low idx clock ht false)

#print axioms readyTime
end
end Planner
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
namespace HalitZiyaKARTALNative71.Emit
open Query
variable [F : Venue] [Char0] {mode : Bool}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
noncomputable section
local notation "Inv" => division (F:=F)


theorem setupDegree (mode : Bool) :
    ∃d:Nat,∀e:Nat,d≤e → Generated mode (Global.limit 1 e) (explicitRows (Inv))
      (fun g=>2^(2*g)) := by
  obtain ⟨d,code⟩ := (scriptCode (explicitRowsCode (F:=F) (mode:=mode))).degree
  refine ⟨d,fun e h=>?_⟩
  let transfer (i:LargeJob (Global.limit 1 e)) : Domain :=
    ⟨i.val,Nat.le_trans (Global.after 1 e) i.property⟩
  refine (code.reindex transfer).mono ?_
  intro i
  have b := i.property
  change 2^i.val.g*(2^Global.active i.val.g.log2+2)^d ≤ 2^(2*i.val.g)
  obtain ⟨u,eq⟩ := i.val.dyadic
  rw [eq,Nat.log2_two_pow]
  rw [eq] at b
  have large := Global.thresholdLarge (a:=max (2^80) (max 1 e)) b
  have fit := Nat.le_trans large (Nat.le_of_lt Nat.lt_two_pow_self)
  exact Global.paddedSetup u (by omega) 1 d _ (by omega) (by omega)
    (by rw [Nat.one_mul];exact Nat.le_refl _)


theorem explicitScriptCost :
    ∃d:Nat,∀e:Nat,d≤e → ∀mode,Generated mode (Global.limit 1 e)
      (explicitRows (Inv)) (fun g=>2^(2*g)) := by
  obtain ⟨i,h⟩ := setupDegree (F:=F) false
  obtain ⟨j,k⟩ := setupDegree (F:=F) true
  refine ⟨i+j,?_⟩
  intro e large mode
  cases mode
  · exact h _ (by omega)
  · exact k _ (by omega)

#print axioms setupDegree
#print axioms explicitScriptCost
end
end HalitZiyaKARTALNative71.Emit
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

theorem upward (Y : Clocked (F:=F) j low idx mode) :
    (Code) (fun i=>((Pcs) i).rise) := by
  have len : Small (U) (fun i=>(((Up) i).run ((Cap) i)).length) := by
    refine (Active.pieceFee (F:=F) j low idx).mono ?_
    intro i
    have e := Nat.le_trans (Rows.Raw.listSize ((Pcs) i).rise.rows)
      (Instance.streamCharge ((Pcs) i) (Nat.two_pow_pos _)).2
    erw [selectedUp,List.length_append] at e
    exact Nat.le_trans (Nat.le_add_right ..) e
  have a0 := routing (F:=F) (mode:=mode) j low idx
  have T : (Live).PolyWord (Cap) := (activeAxis (F:=F) (mode:=mode) j low idx).homes
  refine (a0.upFull (smallActive.reindex j) (Block) T (acrossTime j low idx Y) len).congr ?_
  intro i
  exact congrArg sequence (selectedUp (Inv) ((v) i) (large (j i)) (low i) (idx i)).symm

#print axioms upward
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
variable [F : Venue] {mode : Bool}
set_option maxHeartbeats 2200000
set_option maxRecDepth 4200
noncomputable section

open EntryClock EntryClock.Instance.Copies EntryClock.Ascent PaperCompact
open Query
namespace Emit

open AxisTensor Modulus Parcel DigitArith ReelKit Spectral SumRing Festival PlainAxis Dual
open Pro9.B10.Q64
variable [Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]

theorem coherentDFT69 :
    Iterated.Explicit.DFTWith (F:=F)
      (fun C n => C*(n*(n.log2+1).sqrt*2^(69*Rate.star n))) :=
  fromAnswers (fun _=>Edge.answerLaw)
#print axioms coherentDFT69
end Emit
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving OAI.PowerSaving.RAM Venue ReelKit
open Pro9.B10.Q64

namespace HalitZiyaKARTALNative71.Emit




def SqrtLog69 (W : Nat → Nat) : Prop :=
  ∃ C : Nat, ∀ n : Nat, 2 ≤ n →
    2 ^ (W n ^ 2) ≤ n ^ ((C * n * 2^(69 * Rate.star n)) ^ 2)

variable [F : Venue] [Char0] [Quarter] [PhaseLaw] [Dual] [Reflect]



theorem coherentDFT69Clean :
    ∃ W : Nat → Nat, Iterated.Explicit.DFTWith (F:=F) (fun _ => W) ∧ SqrtLog69 W := by
  obtain ⟨o, s, C, p, run⟩ := coherentDFT69 (F:=F)
  let W (n : Nat) := C * (n * (n.log2 + 1).sqrt * 2^(69 * Rate.star n))
  refine ⟨W, ⟨o, s, C, p, run⟩, 2 * C, ?_⟩
  intro n hn
  have nz : n ≠ 0 := by omega
  have lg : 1 ≤ n.log2 := (Nat.le_log2 nz).mpr hn
  let k := C * n * 2^(69 * Rate.star n)
  have split : W n = (n.log2 + 1).sqrt * k := by unfold W k; ac_rfl
  have factor : 2 * C * n * 2^(69 * Rate.star n) = 2 * k := by unfold k; ac_rfl
  have small : (n.log2 + 1).sqrt ^ 2 ≤ n.log2 * 2^2 := by
    rw [Nat.pow_two]
    have := Nat.sqrt_le (n.log2 + 1)
    omega
  rw [factor]
  have sq : W n ^ 2 ≤ n.log2 * (2 * k)^2 := by
    rw [split, Nat.mul_pow, Nat.mul_pow 2 k, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ small
  calc
    2 ^ (W n ^ 2) ≤ 2 ^ (n.log2 * (2 * k)^2) := Nat.pow_le_pow_right (by decide) sq
    _ ≤ n ^ ((2 * k)^2) := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (Nat.log2_self_le nz) _

#print axioms coherentDFT69Clean
end HalitZiyaKARTALNative71.Emit
end
