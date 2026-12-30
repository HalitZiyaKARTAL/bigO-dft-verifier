prelude
import Submission.HalitZiyaKARTAL_28_SelectedStreamsAndWalkCosts
import Submission.HalitZiyaKARTAL_30_ExteriorTablesAndDenseCharts




section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}

theorem emptyEdges : b.PolyMoves U edgesTy (fun _=>edges []) := by
  have h : Small b.size (fun _=>0) := .const _ 0
  have p : b.PolyMoves U edgesTy (fun _=>Tape.tab 0 (fun _=>edgeTy.pad)) := by
    refine PolyCan.tab (t:=edgeTy) (v:=fun _ _=>edgeTy.pad) (Can.wc 0) ?_ h (.const _ 0)
    exact ⟨0,.inert _ _,0,0,fun j=>absurd j.hj (Nat.not_lt_zero _)⟩
  refine p.congr ?_
  intro i
  exact Tape.ext_look rfl edgeTy.pad (fun j hj=>absurd hj (Nat.not_lt_zero _))

theorem zero (M : b.WordIn U m) (sm : Small U m) (hm : ∀ i, 0<m i) :
    ListCode b U (fun i=>[zeroRow (hm i)]) := by
  let r i := zeroRow (K:=F.K) (hm i)
  have mesh : b.PolyMoves U edgeNet (fun i=>net (r i)) :=
    PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges ((r i).edges j)) M.dry
      (emptyEdges (b:=b.scan m) (U:=fun i=>U i.i)) M.small sm
  exact ⟨Active.singleton (t:=rowTy) opcode r
    (((Can.wc 0).pair (Can.wc 1)).pair ((M.div (.wc 1)).dry.pair mesh)),.const _ 1⟩

theorem padding {src : ι→Nat→Nat} {p k : ι→Nat}
    (N : b.WordIn U n) (K : b.WordIn U k) (sk : Small U k)
    (M : b.WordIn U m) (sm : Small U m) (hm : ∀ i, 0<m i)
    (init : ptr b U n src) (pi : b.WordIn U p) :
    BatchCode b U k (fun i=>pad (src i) F.K (m i) (n i) (p i)) := by
  simp only [EntryClock.Instance.Ribbon.pad,dite_eq_left (hm _)]
  refine ⟨zero M sm hm,?_⟩
  let padAt i j := if j<n i then src i j else p i+1
  have row : (b.scan k).PolyMoves (fun i=>U i.i) w (fun i=>padAt i.i i.j) := by
    have id := Bench.scanIndex K
    have cmp := (N.transfer (.scan _ k)).sub id
    have srcI := Can.look (PolyMoves.transfer init (.scan _ k)) id.dry
    have fallback := (pi.transfer (.scan _ k)).add (.wc 1)
    refine (PolyCan.branch cmp.dry fallback.dry srcI).congr ?_
    intro i
    rw [Tape.look_tab]
    unfold padAt
    split <;> split <;> first |rfl|omega
  exact PolyCan.tab (t:=w) (v:=padAt) K.dry row K.small sk

#print axioms padding
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}

theorem scale {z : ι→F.K} (Z : b.PolyMoves U sc z) (N : b.WordIn U n) (sn : Small U n) :
    b.PolyMoves U sc (fun i=>shrunk (z i) (n i)) := by
  refine PolyCan.loop (t:=sc) (v:=fun i j=>shrunk (z i) j) N.dry Can.one ?_ N.small sn
  have v := PolyMoves.transfer Z (.climbs b n (t:=sc) (fun i j=>shrunk (z i) j))
  exact Can.mul Can.second.snd v

theorem opposite {z : ι→F.K} (Z : b.PolyMoves U sc z) :
    b.PolyMoves U sc (fun i=> -z i) := by
  obtain ⟨d,h⟩ := Z
  exact ⟨d, Can.neg h⟩

theorem combine {a b' j : ι→Nat} {z : ι→F.K}
    (limit : Small b.size U) (A : b.PolyMoves U w a) (B' : b.PolyMoves U w b')
    (J : b.WordIn U j) (Z : b.PolyMoves U sc z) :
    b.PolyMoves U edgesTy
      (fun i=>edges [⟨a i,j i,z i,0⟩,⟨b' i,j i,-z i,0⟩]) := by
  have l := Active.singleton (t:=edgeTy) edge (fun i=>⟨a i,j i,z i,0⟩)
    ((A.pair J.dry).pair ((Can.wc 0).pair Z))
  have r := Active.singleton (t:=edgeTy) edge (fun i=>⟨b' i,j i,-z i,0⟩)
    ((B'.pair J.dry).pair ((Can.wc 0).pair (opposite Z)))
  exact Active.append (t:=edgeTy) edge (ys:=fun i=>[⟨a i,j i,z i,0⟩])
    (zs:=fun i=>[⟨b' i,j i,-z i,0⟩]) limit l r (.const _ 1) (.const _ 1)

theorem difference {L j : ι→Nat} {a q : ι→Nat→Nat} {beta : ι→F.K}
    (limit : Small b.size U) (M : b.WordIn U m) (sm : Small U m) (hm : ∀ i,0<m i)
    (A : b.PolyMoves U w (fun i=>a i (L i+j i)))
    (Q : b.PolyMoves U w (fun i=>q i (L i+j i)))
    (Z : b.PolyMoves U sc (fun i=>shrunk (beta i) (L i+1))) :
    b.PolyMoves U rowTy (fun i=>opcode (diff (a i) (q i) (L i) (hm i) (beta i) (j i))) := by
  let r i := diff (a i) (q i) (L i) (hm i) (beta i) (j i)
  have cells := combine (limit.reindex (During.i (n:=m))) (PolyMoves.transfer A (.scan _ m))
    (PolyMoves.transfer Q (.scan _ m)) (Bench.scanIndex M) (PolyMoves.transfer Z (.scan _ m))
  have mesh : b.PolyMoves U edgeNet (fun i=>net (r i)) :=
    PolyCan.tab (t:=edgesTy) (v:=fun i k=>edges ((r i).edges k)) M.dry cells M.small sm
  exact ((Can.wc 0).pair (Can.wc 1)).pair ((M.div (.wc 1)).dry.pair mesh)

#print axioms scale
#print axioms difference
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}

variable {L p : ι→Nat} {beta : ι→F.K}
theorem reclaim {a q : ι→Nat→Nat}
    (limit : Small b.size U) (M : b.WordIn U m) (sm : Small U m) (hm : ∀ i,0<m i)
    (N : b.WordIn U n) (sn : Small U n) (l : b.WordIn U L) (sl : Small U L)
    (A : ptr b U (fun i=>L i+n i) a) (Q : ptr b U (fun i=>L i+n i) q)
    (Z : b.PolyMoves U sc beta) (P : b.WordIn U p) :
    BatchCode b U n (fun i=>⟨EntryClock.Instance.Ribbon.extract (a i) (q i) (L i)
      (hm i) (beta i) (n i),outAt (p i)⟩) := by
  let r i := EntryClock.Instance.Ribbon.extract (a i) (q i) (L i) (hm i) (beta i) (n i)
  have addr := (l.transfer (.scan _ n)).add (Bench.scanIndex N)
  have get {t : ι→Nat→Nat} (y : ptr b U (fun i=>L i+n i) t) :
      (b.scan n).PolyMoves (fun i=>U i.i) w (fun i=>t i.i (L i.i+i.j)) := by
    have read : ptr (b.scan n) (fun i=>U i.i) (fun i=>L i.i+n i.i) (fun i=>t i.i) :=
      PolyMoves.transfer y (.scan _ n)
    exact read.fetch addr (fun i=>Nat.add_lt_add_left i.hj _)
  have v := scale Z (l.add (.wc 1)) (sl.add (.const _ 1))
  have code := difference (a:=fun i:During n=>a i.i) (q:=fun i=>q i.i)
    (j:=During.j) (L:=fun i=>L i.i) (beta:=fun i=>beta i.i)
    (limit.reindex During.i) (M.transfer (.scan _ n)) (sm.reindex During.i) (fun i=>hm i.i)
    (get A) (get Q) (PolyMoves.transfer v (.scan _ n))
  have len (i:ι) : (r i).length=n i := by simp [r,EntryClock.Instance.Ribbon.extract]
  have ptrs := ((P.transfer (.scan _ n)).add (Bench.scanIndex N)).add (.wc 1)
  refine ⟨⟨Active.listing (t:=rowTy) opcode r limit N.dry sn len (code.congr ?_),
    sn.mono (fun i=>Nat.le_of_eq (len i))⟩,
    PolyCan.tab (t:=w) (v:=fun i=>outAt (p i)) N.dry ptrs.dry N.small sn⟩
  intro i
  simp only [r,EntryClock.Instance.Ribbon.extract,List.getElem_map,List.getElem_range]

theorem packed (limit : Small b.size U) (M : b.WordIn U m) (sm : Small U m) (hm : ∀ i,0<m i)
    (N : b.WordIn U n) (sn : Small U n) (l : b.WordIn U L) (sl : Small U L)
    (Z : b.PolyMoves U sc beta)
    (front : Ready b U (fun i=>L i+n i) W)
    (rear : Ready b U (fun i=>L i+n i) V) :
    Ready b U n (fun i=>packRun (L i) (beta i) (m i) (n i) (W i) (V i)) := by
  intro src j init pi
  have z := padding N (l.add N) (sl.add sn) M sm hm init pi
  have p1 := pi.add (z.rows.len limit)
  have first := front z.ptrs p1
  have p2 := p1.add (first.rows.len limit)
  have second := rear z.ptrs p2
  have p3 := p2.add (second.rows.len limit)
  have ex := reclaim limit M sm hm N sn l sl first.ptrs second.ptrs Z p3
  simp only [packRun,dite_eq_left (hm _)]
  exact ⟨z.rows.concat (first.rows.concat (second.rows.concat ex.rows limit) limit) limit,ex.ptrs⟩

#print axioms reclaim
#print axioms packed
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}
section Add
variable {m0 : Nat} (left right : Nat→Nat) (h : 0<m0) (p : Nat)

theorem addLen (j : Nat) : (addPairs left right h F.K p j).rows.length = j+1 := by
  induction j with
  | zero=>rfl
  | succ j ih=>rw [addPairs,List.length_append,ih];rfl

theorem addRows (j : Nat) :
    (addPairs left right h F.K p j).rows =
      chunk (fun i=>[Shift.addRow h (left i) (right i)]) (j+1) := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [addPairs,ih]
    unfold chunk
    rw [@List.range_succ (j+1),List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rfl

theorem addPtr (j i : Nat) (hi : i≤j) :
    (addPairs left right h F.K p j).ptr i = p+i+1 := by
  induction j with
  | zero=>
    obtain rfl := Nat.eq_zero_of_le_zero hi
    rfl
  | succ j ih=>
    simp only [addPairs,Port.put,addLen]
    split
    · next eq=>rw [eq]
    · exact ih (by omega)
end Add

theorem addCode {left right : ι→Nat→Nat} {p : ι→Nat}
    (limit : Small b.size U) (N : b.WordIn U n) (sn : Small U n) (hn : ∀ i,0<n i)
    (M : b.WordIn U m) (sm : Small U m) (hm : ∀ i, 0<m i)
    (L : ptr b U n left) (R : ptr b U n right) (pi : b.WordIn U p) :
    BatchCode b U n (fun i=>addPairs (left i) (right i) (hm i) F.K (p i) (n i-1)) := by
  let part i j := [Shift.addRow (hm i) (left i j) (right i j)]
  have code := Shift.addOne (limit.reindex During.i) (ptr.atIndex L N) (ptr.atIndex R N)
    (fun j=>hm j.i) (M.transfer (.scan _ n)).dry (sm.reindex During.i)
  have addr := ((pi.transfer (.scan _ n)).add (Bench.scanIndex N)).add (.wc 1)
  refine batch limit N sn _ part ⟨code,.const _ 1⟩ (addr.dry.congr ?_) ?_
  · intro i
    exact (addPtr _ _ _ _ _ _ (Nat.le_sub_one_of_lt i.hj)).symm
  · intro i
    rw [addRows,Nat.sub_add_cancel (hn i)]

theorem Ready.sum (h : Ready b U n W) (g : Ready b U n V)
    (limit : Small b.size U) (N : b.WordIn U n) (sn : Small U n) (hn : ∀ i,0<n i)
    (M : b.WordIn U m) (sm : Small U m) (hm : ∀ i, 0<m i) :
    Ready b U n (fun i=>plus (m i) (n i-1) (W i) (V i)) := by
  intro src p init pi
  have z := h init pi
  have s := pi.add (z.rows.len limit)
  have y := g init s
  have add := addCode limit N sn hn M sm hm z.ptrs y.ptrs (s.add (y.rows.len limit))
  simp only [plus,dite_eq_left (hm _)]
  exact ⟨z.rows.concat (y.rows.concat add.rows limit) limit,add.ptrs⟩
#print axioms Ready.sum
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}
section Map
variable {k g m0 : Nat} (A : Port.Box F.K k m0 g) (src : Nat→Nat) (p : Nat)

theorem mapLen (j : Nat) : (each A src p j).rows.length = (j+1)*A.rows.length := by
  induction j with
  | zero=>rw [each,Port.Box.place_length,Nat.one_mul]
  | succ j ih=>rw [each,List.length_append,ih,Port.Box.place_length,Nat.succ_mul (j+1)]

theorem mapRows (j : Nat) :
    (each A src p j).rows = chunk (fun i=>A.place (p+i*A.rows.length) (src i)) (j+1) := by
  induction j with
  | zero=>simp [each,chunk]
  | succ j ih=>
    rw [each,mapLen,ih]
    unfold chunk
    rw [@List.range_succ (j+1),List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]

theorem mapPtr (j i : Nat) (h : i≤j) :
    (each A src p j).ptr i = A.dest (p+i*A.rows.length) (src i) := by
  induction j with
  | zero=>
    obtain rfl := Nat.eq_zero_of_le_zero h
    simp [each,Port.put]
  | succ j ih=>
    simp only [each,Port.put,mapLen]
    split
    · next eq=>rw [eq]
    · exact ih (by omega)
end Map

theorem mapping {k g : ι→Nat} (A : ∀ i,Port.Box F.K (k i) (m i) (g i))
    (limit : Small b.size U) (N : b.WordIn U n) (sn : Small U n) (hn : ∀ i,0<n i)
    (Y : Active.Code mode b.size U b.tray b.env A) (sa : Small U (fun i=>(A i).fee)) :
    Ready b U n (fun i=>pointwise (A i) (n i-1)) := by
  intro src p init pi
  let part i j := (A i).place (p i+j*(A i).rows.length) (src i j)
  have sl : Small U (fun i=>(A i).rows.length) := sa.mono fun _=>Rows.Raw.listSize _
  have rows : ListCode b U (fun i=>(A i).rows) := ⟨Y,sl⟩
  have size := (rows.len limit).transfer (.scan b n)
  have start := (pi.transfer (.scan b n)).add ((Bench.scanIndex N).mul size)
  have atI := ptr.atIndex init N
  have code := Shift.place (A:=fun i:During n=>A i.i) (limit.reindex During.i)
    atI start.dry start.small (PolyMoves.transfer rows.code (.scan b n)) (sa.reindex During.i)
  have len : Small (fun i:During n=>U i.i) (fun i=>(part i.i i.j).length) := by
    simpa only [part,Port.Box.place_length] using sl.reindex (During.i (n:=n))
  have pointer := Shift.tau atI start.dry size.dry start.small size.small
  refine batch limit N sn _ part ⟨code,len⟩ (pointer.congr ?_) ?_
  · intro i
    exact (mapPtr _ _ _ _ _ (Nat.le_sub_one_of_lt i.hj)).symm
  · intro i
    simp only [part,pointwise,mapRows,Nat.sub_add_cancel (hn i)]
#print axioms mapping
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Shell
open EntryClock.Shared EntryClock.Instance.Ribbon PhaseClock
variable {q : ι→Plan} {U m n : ι→Nat} {b : Bench mode ι}
def larger (b : Bench mode ι) (B : ι→Nat) : Bench mode ι := ⟨B,b.tray,b.env⟩

theorem Data.enlarge (d : Data b U q m n) (h : Small B b.size) :
    Data (larger b B) U q m n := by
  have lift {w : ι→Nat} (p : b.WordIn U w) :
      (larger b B).WordIn U w := ⟨PolyCan.weaken p.dry h (.self _),p.small.trans h⟩
  exact ⟨d.limit.trans h,lift d.y,lift d.r,lift d.count,lift d.span,lift d.labels,
    d.cnt,d.sm,d.sn,d.width⟩

#print axioms Data.enlarge
end Shell
end
end HalitZiyaKARTALNative71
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

theorem widthStart : (Live).PolyWord (fun i=>(Cells) i 0) := by
  have z := currentSize (F:=F) (mode:=mode) j low idx
  have d := shellData j low idx z
  exact ((z.div d.labels).div d.plain).congr fun i=>
    widthZero (Inv) (u (j i)) (large (j i)) (low i) (idx i)

theorem bandData (clock : ι→Nat)
    (width : (Live).PolyWord (fun i=>(Cells) i (clock i))) :
    Shell.Data (Context) (U) (Q) (fun i=>(Cells) i (clock i)) (fun i=>labels ((Q) i)) :=
  (shellData j low idx width).enlarge (smallActive.reindex j)

theorem feeOrdinary : Small (U) (fun i=>((Ord) i).fee) :=
  (Active.pieceFee (F:=F) j low idx).mono fun i=>EntryClock.Instance.Ribbon.expense
    (actualMotion (Inv) (u (j i)) (large (j i)) (low i) (idx i))
    (EntryClock.Instance.Ribbon.ample ((Q) i))

#print axioms widthStart
#print axioms bandData
#print axioms feeOrdinary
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

structure DuetCode (b : Bench mode ι) (scale m n : ι→Nat) (w : ι→Run F.K) : Prop where
  ptr : (b.onlyWhere (fun i=>m i≠0)).PolyMoves (fun i=>scale i.val) (.a Ty.w)
    (fun i=>Tape.tab (n i.val) ((w i.val) (starts 0) (n i.val)).ptr)
  rows : (b.onlyWhere (fun i=>m i≠0)).PolyMoves (fun i=>scale i.val) (.a rowTy)
    (fun i=>sequence ((w i.val) (starts 0) (n i.val)).rows)

def AtClock (mode : Bool) (clock : ι→Nat) :=
  DuetCode (Shell.larger (liveBench (F:=F) j low idx mode) (N0)) (U)
    (fun i=>(Cells) i (clock i)) (fun i=>labels ((Q) i)) (fun i=>(Core) i (clock i))

theorem bandCode (clock : ι→Nat)
    (width : (Live).PolyWord (fun i=>(Cells) i (clock i)))
    (fee : Small (U) (fun i=>((Block) i (clock i)).fee))
    (Y : AtClock (F:=F) j low idx mode clock) :
    Active.Code mode (N0) (U) liveTy (Input) (fun i=>(Block) i (clock i)) :=
  Shell.ordinaryCode (fun i=>(Block) i (clock i)) (bandData j low idx clock width)
    (fun _=>Nat.two_pow_pos _) (fun i=>(Core) i (clock i))
    (fun i=>bandRows (Inv) (u (j i)) (large (j i)) (low i) (idx i) (clock i))
    fee Y.ptr Y.rows

theorem ordinaryCode (Y : AtClock (F:=F) j low idx mode (fun _=>0)) :
    Active.Code mode (N0) (U) liveTy (Input) (Ord) :=
  Shell.ordinaryCode (Ord) (bandData j low idx (fun _=>0) (widthStart j low idx))
    (fun _=>Nat.two_pow_pos _) (fun i=>(Core) i 0)
    (fun i=>(zeroRows (Inv) (u (j i)) (large (j i)) (low i) (idx i)).trans
      (bandRows (Inv) (u (j i)) (large (j i)) (low i) (idx i) 0))
    (feeOrdinary (F:=F) j low idx) Y.ptr Y.rows

#print axioms bandCode
#print axioms ordinaryCode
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
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}

theorem flowCode {k g : ι→Nat}
    (limit : Small b.size U) (N : b.WordIn U n) (sn : Small U n) (hn : ∀ i,0<n i)
    (M : b.WordIn U m) (sm : Small U m) (hm : ∀ i, 0<m i)
    (A C : ∀ i,Port.Box F.K (k i) (m i) (g i))
    (front : Ready b U n W)
    (Y : Active.Code mode b.size U b.tray b.env A) (sa : Small U (fun i=>(A i).fee))
    (Z : Active.Code mode b.size U b.tray b.env C) (sc : Small U (fun i=>(C i).fee))
    (rear : Ready b U n V) :
    Ready b U n (fun i=>flow (m i) (n i) (W i) (pointwise (A i) (n i-1))
      (pointwise (C i) (n i-1)) (V i)) := by
  have l : Ready b U n (fun i=>pointwise (A i) (n i-1)) := mapping A limit N sn hn Y sa
  have r : Ready b U n (fun i=>pointwise (C i) (n i-1)) := mapping C limit N sn hn Z sc
  intro src p init pi
  exact front.thenRun (l.sum (r.thenRun rear limit) limit N sn hn M sm hm) limit init pi

theorem startRun (N : b.WordIn U n) (sn : Small U n) (Y : Ready b U n W) :
    BatchCode b U n (fun i=>W i (starts 0) (n i)) := by
  have src := ((WordIn.wc 0).add (Bench.scanIndex N)).add (.wc 1)
  exact Y (PolyCan.tab (t:=w) (v:=fun _=>starts 0) N.dry src.dry N.small sn) N

theorem toDuet (N : b.WordIn U n) (sn : Small U n)
    (Y : Ready (b.onlyWhere (fun i=>m i≠0)) (fun i=>U i.val) (fun i=>n i.val)
      (fun i=>W i.val)) : Planner.DuetCode b U m n W := by
  let f := Subtype.val (p:=fun i=>m i≠0)
  have run := startRun (N.transfer (.along b f)) (sn.reindex f) Y
  exact ⟨run.ptrs,run.rows.code⟩

#print axioms flowCode
#print axioms toDuet
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}

variable {L p : ι→Nat} {beta : ι→F.K}

theorem occupyCode {k g : ι→Nat}
    (limit : Small b.size U) (N : b.WordIn U n) (sn : Small U n) (hn : ∀ i,0<n i)
    (M : b.WordIn U m) (sm : Small U m) (hm : ∀ i, 0<m i)
    (l : b.WordIn U L) (sl : Small U L) (beta : ι→F.K) (z : b.PolyMoves U sc beta)
    (A C : ∀ i,Port.Box F.K (k i) (m i) (g i))
    (inverse : Ready b U (fun i=>L i+n i) W)
    (Y : Active.Code mode b.size U b.tray b.env A) (sa : Small U (fun i=>(A i).fee))
    (direct : Ready b U (fun i=>L i+n i) V)
    (Z : Active.Code mode b.size U b.tray b.env C) (sc : Small U (fun i=>(C i).fee)) :
    Ready b U n (fun i=>occupy (L i) (beta i) (m i) (n i)
      (W i) (pointwise (A i) (depth (L i) (n i))) (V i) (pointwise (C i) (depth (L i) (n i)))) := by
  have hz (i:ι) : 0<L i+n i := Nat.lt_of_lt_of_le (hn i) (Nat.le_add_left ..)
  let a i := pointwise (A i) (depth (L i) (n i))
  let c i := pointwise (C i) (depth (L i) (n i))
  have first : Ready b U (fun i=>L i+n i) a :=
    mapping A limit (l.add N) (sl.add sn) hz Y sa
  have last : Ready b U (fun i=>L i+n i) c :=
    mapping C limit (l.add N) (sl.add sn) hz Z sc
  have core : Ready b U (fun i=>L i+n i)
      (fun i=>after (after (W i) (a i)) (V i)) :=
    Ready.thenRun (inverse.thenRun first limit) direct limit
  intro src j init pi
  exact packed limit M sm hm N sn l sl z (core.thenRun last limit) (last.thenRun core limit) init pi

#print axioms occupyCode
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section

namespace Duet
open EntryClock.Instance.Ribbon Active Port.Box
variable {U n m k g : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

theorem signedEdges {a b : ι→Nat} (flag : Bool) (limit : Small B U)
    (left : PolyCan mode B U s w x a) (right : PolyCan mode B U s w x b)
    (J : PolyCan mode B U s w x n) :
    PolyCan mode B U s edgesTy x
      (fun i=>edges [⟨a i,n i,1,0⟩,⟨b i,n i,if flag then -1 else 1,0⟩]) := by
  have l := Active.singleton (t:=edgeTy) edge (fun i=>⟨a i,n i,1,0⟩)
    ((left.pair J).pair ((Can.wc 0).pair Can.one))
  have h : PolyCan mode B U s sc x (fun _=>if flag then -1 else 1) := by
    cases flag
    · exact Can.one
    · exact (Can.neg Can.one).toPoly U
  have r := Active.singleton (t:=edgeTy) edge (fun i=>⟨b i,n i,if flag then -1 else 1,0⟩)
    ((right.pair J).pair ((Can.wc 0).pair h))
  exact Active.append (t:=edgeTy) edge (ys:=fun i=>[⟨a i,n i,1,0⟩])
    (zs:=fun i=>[⟨b i,n i,if flag then -1 else 1,0⟩]) limit l r (.const _ 1) (.const _ 1)

def addRow (flag : Bool) {l : Nat} (pos : 0<l) (a b : Nat) : Row :=
  ⟨0,l,fun j=> [⟨a,j,1,0⟩,⟨b,j,if flag then -1 else 1,0⟩],pos,Nat.one_dvd _⟩

theorem addOne (flag : Bool) {a b : ι→Nat} (limit : Small B U)
    (left : PolyCan mode B U s w x a) (right : PolyCan mode B U s w x b)
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m) (sm : Small U m) :
    PolyCan mode B U s (.a rowTy) x (fun i=>sequence [addRow flag (pos i) (a i) (b i)]) := by
  let r i := addRow flag (pos i) (a i) (b i)
  have cells := signedEdges flag (limit.reindex (During.i (n:=m))) (lift left m) (lift right m) Can.second
  have mesh : PolyCan mode B U s edgeNet x (fun i=>net (r i)) :=
    PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges ((r i).edges j))
      M cells (sm.trans limit) sm
  exact singleton (t:=rowTy) opcode r
    (((Can.wc 0).pair (Can.wc 1)).pair ((M.wdiv (Can.wc 1) (sm.trans limit).div).pair mesh))

theorem increase (flag : Bool) {a b : ι→Nat} (limit : Small B U)
    (N : PolyCan mode B U s w x n) (sn : Small B n)
    (left : PolyCan mode B U s w x a) (right : PolyCan mode B U s w x b)
    (pos : ∀ i, 0<m i) (M : PolyCan mode B U s w x m) (sm : Small U m)
    (Y : Code mode B U s x A) (sa : Small U (fun i=>(A i).fee)) :
    PolyCan mode B U s (.a rowTy) x
      (fun i=>sequence (augment (A i) flag (pos i) (n i) (a i) (b i))) := by
  have sl : Small U (fun i=>(A i).rows.length) := sa.mono fun _=>Rows.Raw.listSize _
  have L := length (t:=rowTy) (f:=opcode) (ys:=fun i=>(A i).rows) Y (sl.trans limit)
  have endp := Shift.tau right N L sn (sl.trans limit)
  have start := Shift.place limit right N sn Y sa
  exact append (t:=rowTy) opcode (ys:=fun i=>(A i).place (n i) (b i))
    (zs:=fun i=>[addRow flag (pos i) (a i) ((A i).dest (n i) (b i))]) limit start
      (addOne flag limit left endp pos M sm) (by simpa only [place_length] using sl) (Small.const _ 1)

#print axioms addOne
#print axioms increase

end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}
theorem rolling {k g : ι→Nat} (A : ∀ i,Port.Box F.K (k i) (m i) (g i)) (back : Bool)
    (limit : Small b.size U) (N : b.WordIn U n) (sn : Small U n)
    (M : b.WordIn U m) (sm : Small U m) (hm : ∀ i,0<m i)
    (Y : Active.Code mode b.size U b.tray b.env A) (sa : Small U (fun i=>(A i).fee)) :
    Ready b U n (fun i src p=>EntryClock.Instance.Ribbon.roll (A i) back (hm i) src p (n i-1)) := by
  intro src p init pi
  have sl : Small U (fun i=>(A i).rows.length) := sa.mono fun _=>Rows.Raw.listSize _
  have lines : ListCode b U (fun i=>(A i).rows) := ⟨Y,sl⟩
  have len := (lines.len limit).add (.wc 1)
  have srcN := ptr.atIndex init N
  have start := (pi.transfer (.scan _ n)).add ((Bench.scanIndex N).mul (len.transfer (.scan _ n)))
  have ends := PolyCan.branch (Bench.scanIndex N).dry srcN start.dry
  constructor
  · let r i := partAt (A i) back (hm i) (src i) (p i)
    have h : ListCode b U (fun i=>chunk (r i) (n i-1)) := by
      let l i := n i-1
      have D := N.sub (.wc 1)
      have j := Bench.scanIndex D
      have step := (pi.transfer (.scan _ l)).add (j.mul (len.transfer (.scan _ l)))
      have refs : ptr (b.scan l) (fun i=>U i.i) (fun i=>n i.i) (fun i=>src i.i) :=
        PolyMoves.transfer init (.scan _ l)
      have next := refs.fetch (j.add (.wc 1)) (fun i=>by have : i.j<n i.i-1:=i.hj;omega)
      have prev := refs.fetch j (fun i=>Nat.lt_of_lt_of_le i.hj (Nat.sub_le ..))
      have choose : (b.scan l).PolyMoves (fun i=>U i.i) w
          (fun i=>if back then headAt (A i.i) (src i.i) (p i.i) i.j else src i.i i.j) := by
        cases back
        · exact prev
        · exact PolyCan.branch j.dry prev step.dry
      have code := increase (A:=fun i:During l=>A i.i) back (limit.reindex During.i)
        step.dry step.small next choose (fun i=>hm i.i) (M.transfer (.scan _ l)).dry
        (sm.reindex During.i) (PolyMoves.transfer lines.code (.scan _ l)) (sa.reindex During.i)
      refine concatenated limit D sn.sub r ⟨code,?_⟩
      simp only [r,partAt,augment,List.length_append,Port.Box.place_length,List.length_cons,List.length_nil]
      exact (sl.reindex During.i).add (.const _ 1)
    simpa only [rollRows,r] using h
  refine PolyCan.tab (t:=w) (v:=fun i=>(EntryClock.Instance.Ribbon.roll
    (A i) back (hm i) (src i) (p i) (n i-1)).ptr) N.dry (ends.congr ?_) N.small sn
  intro i
  exact (rollPtr _ _ _ _ _ _ _ (Nat.le_sub_one_of_lt i.hj)).symm

#print axioms rolling
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}
section
variable {k g m0 : Nat} {T : Type} (Q : T→Port.Box F.K k m0 g) (back : Bool)
    (hm : 0<m0) (N : Nat) (src : Nat→Nat) (p : Nat)

def glue (l r : Batch F.K) : Batch F.K := ⟨l.rows++r.rows,r.ptr⟩

theorem snoc (xs : List T) (y : T) :
    cascade back hm Q N p src (xs++[y]) =
    let z := cascade back hm Q N p src xs
    glue z (EntryClock.Instance.Ribbon.roll (Q y) back hm z.ptr (p+z.rows.length) N) := by
  induction xs generalizing src p with
  | nil=>simp only [List.nil_append,cascade,glue,List.append_nil,List.length_nil,Nat.add_zero]
  | cons a xs ih=>
    simp only [List.cons_append,cascade,ih,glue,List.append_assoc,List.length_append,Nat.add_assoc]

theorem nextChunk (xs : List T) (j : Nat) (lt : j<xs.length) :
    cascade back hm Q N p src (xs.take (j+1)) =
    let z := cascade back hm Q N p src (xs.take j)
    glue z (EntryClock.Instance.Ribbon.roll (Q xs[j]) back hm z.ptr (p+z.rows.length) N) := by
  rw [List.take_succ_eq_append_getElem lt,snoc]

theorem bound (xs : List T) (j v : Nat) (le : j≤xs.length)
    (h : ∀ t, ∀ hx:t<xs.length, (Q xs[t]).fee ≤ v) :
    (cascade back hm Q N p src (xs.take j)).rows.length ≤ j*(N*(v+1)) := by
  induction j with
  | zero=>simp [cascade]
  | succ j ih=>
    rw [nextChunk _ _ _ _ _ _ _ _ le]
    simp only [glue,List.length_append,rollLen]
    rw [Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega))
      (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.le_trans (Rows.Raw.listSize _) (h j le))))

#print axioms bound
end
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}

abbrev batchTy := p (.a rowTy) (.a w)
def save (n : Nat) (z : Batch F.K) : batchTy.Cell :=
  (sequence z.rows,Tape.tab n z.ptr)

section
variable {k g : ι→Nat} {T : ι→Type} (Q : ∀ i,T i →Port.Box F.K (k i) (m i) (g i))
    (back : Bool) (xs : ∀ i,List (T i))
local notation "Size" => fun i=>List.length (xs i)
local notation "stepBox" => fun d:During (Size)=>Q (During.i d) ((xs (During.i d))[During.j d]'(During.hj d))

theorem link (limit : Small b.size U)
    (N : b.WordIn U n) (sn : Small U n)
    (M : b.WordIn U m) (sm : Small U m) (hm : ∀ i,0<m i)
    (L : b.WordIn U (Size)) (sl : Small U (Size))
    (Y : (b.scan (Size)).PolyMoves (fun i=>U i.i) (.a rowTy)
      (fun i=>sequence ((stepBox) i).rows))
    (sa : Small (fun i:During (Size)=>U i.i) (fun i=>((stepBox) i).fee)) :
    Ready b U n (fun i src p=>cascade back (hm i) (Q i) (n i-1) p src (xs i)) := by
  intro src p init pi
  let z i j := cascade back (hm i) (Q i) (n i-1) (p i) (src i) ((xs i).take j)
  obtain ⟨k0,price⟩ := sa
  have bounded (i:ι) (j:Nat) (le : j≤(xs i).length) :
      (z i j).rows.length ≤ j*((n i-1)*((U i+2)^k0+1)) :=
    bound (Q i) back (hm i) _ _ _ _ _ _ le (fun t h=>price ⟨i,t,h⟩)
  have short := sn.sub (Q:=fun _=>1)
  have unit := short.mul ((Small.poly U k0).add (.const _ 1))
  have sz : Small (fun i:During (Size)=>U i.i) (fun i=>(z i.i i.j).rows.length) :=
    (sl.during.mul (unit.reindex During.i)).mono fun i=>bounded _ _ (Nat.le_of_lt i.hj)
  have finalSize : Small U (fun i=>(z i ((Size) i)).rows.length) :=
    (sl.mul unit).mono fun i=>bounded i _ (Nat.le_refl _)
  let state i j := save (n i) (z i j)
  let c := b.climbs (Size) batchTy state
  have start : b.PolyMoves U batchTy (fun i=>state i 0) :=
    (Shift.empty limit).pair init
  have saved : c.PolyMoves (fun i=>U i.i) batchTy (fun i=>state i.i i.j) := Can.second.snd
  have previous : ListCode c (fun i=>U i.i) (fun i=>(z i.i i.j).rows) := ⟨saved.fst,sz⟩
  have links : ptr c (fun i=>U i.i) (fun i=>n i.i) (fun i=>(z i.i i.j).ptr) := saved.snd
  have reach := limit.reindex (During.i (n:=(Size)))
  have cursor := (pi.transfer (.climbs _ _ state)).add (previous.len reach)
  have arg : c.PolyMoves (fun i=>U i.i) (Ty.p b.tray w)
      (fun i=>(b.env i.i,i.j)) := Can.first.pair Can.second.fst
  have next := rolling (stepBox) back reach (N.transfer (.climbs _ _ state)) (sn.reindex During.i)
    (M.transfer (.climbs _ _ state)) (sm.reindex During.i) (fun i=>hm i.i)
    (Can.pipe arg Y) ⟨k0,price⟩ links cursor
  have advance : c.PolyMoves (fun i=>U i.i) batchTy (fun i=>state i.i (i.j+1)) := by
    refine (((previous.concat next.rows reach).code).pair next.ptrs).congr ?_
    intro i
    unfold state z
    rw [nextChunk _ _ _ _ _ _ _ _ i.hj]
    rfl
  have all := PolyCan.loop (t:=batchTy) (v:=state) L.dry start advance L.small sl
  have whole : BatchCode b U n (fun i=>z i ((Size) i)) :=
    ⟨⟨all.fst,finalSize⟩,all.snd⟩
  simpa only [z,List.take_length] using whole

#print axioms link
end
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}
open EntryClock EntryClock.Instance PhaseClock
variable {q : ι→Plan} {k g : ι→Nat} (a : ∀ i,Parts F.K (q i) (k i) (m i) (g i))

def steps (q : ι→Plan) (back inverse : Bool) (i : ι) :=
  (direction (q i) back inverse).length

omit F in
theorem stepsEq (q : ι→Plan) (back inverse : Bool) :
    steps q back inverse = fun i=>Shared.count (q i) := by
  funext i
  cases inverse <;> simp [steps,direction,orderedPass]

def atStep (back inverse : Bool) (d : During (steps q back inverse)) :=
  let t := (direction (q d.i) back inverse)[d.j]'d.hj
  (a d.i).layer t.1 t.2

structure Indexed (b : Bench mode ι) (U : ι→Nat) (back inverse : Bool) : Prop where
  codes : (b.scan (steps q back inverse)).PolyMoves (fun i=>U i.i) (.a rowTy)
    (fun i=>sequence (atStep a back inverse i).rows)
  fee : Small (fun i:During (steps q back inverse)=>U i.i) (fun i=>(atStep a back inverse i).fee)

theorem passCode (limit : Small b.size U) (N : b.WordIn U n) (sn : Small U n)
    (M : b.WordIn U m) (sm : Small U m) (hm : ∀ i,0<m i)
    (L : b.WordIn U (fun i=>Shared.count (q i))) (sl : Small U (fun i=>Shared.count (q i)))
    (back inverse : Bool) (ready : Indexed a b U back inverse) :
    Ready b U (fun i=>Shared.count (q i)+n i) (fun i=>(a i).pass (n i) back inverse) := by
  have span : b.WordIn U (steps q back inverse) := by rw [stepsEq];exact L
  have small : Small U (steps q back inverse) := by rw [stepsEq];exact sl
  intro src p init pi
  simp only [Parts.pass,EntryClock.Instance.Ribbon.chain,dite_eq_left (hm _)]
  exact link (T:=fun i=>Command (q i)) (fun i t=>(a i).layer t.1 t.2) inverse
    (fun i=>direction (q i) back inverse) limit (L.add N) (sl.add sn) M sm hm span small
    ready.codes ready.fee init pi

#print axioms passCode
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}
open EntryClock EntryClock.Instance PhaseClock
variable {q : ι→Plan} {k g : ι→Nat} (a : ∀ i,Parts F.K (q i) (k i) (m i) (g i))

structure Body (b : Bench mode ι) (U : ι→Nat)
    (u : ∀ i, Port.Box F.K (k i) (m i) (g i)) : Prop where
  codes : Active.Code mode b.size U b.tray b.env u
  fee : Small U (fun i=>(u i).fee)

structure Prepared (b : Bench mode ι) (U : ι→Nat) : Prop where
  layer : ∀ rev inv, Indexed a b U rev inv
  edge : ∀ rev last, Body b U (fun i=>(a i).edge rev last)
  middle : ∀ rev, Body b U (fun i=>(a i).middle rev)

theorem engine {half : ι→F.K} (limit : Small b.size U)
    (N : b.WordIn U n) (sn : Small U n) (hn : ∀ i, 0<n i)
    (M : b.WordIn U m) (sm : Small U m) (hm : ∀ i,0<m i)
    (L : b.WordIn U (fun i=>Shared.count (q i))) (sl : Small U (fun i=>Shared.count (q i)))
    (scale : b.PolyMoves U sc half) (Y : Prepared a b U) :
    Ready b U n (fun i=>(a i).run (half i) (n i)) := by
  have run (rev:Bool) : Ready b U n (fun i=>(a i).band (half i) (n i) rev) := by
    intro src j start P
    exact occupyCode limit N sn hn M sm hm L sl half scale
      (fun i=>(a i).edge rev false) (fun i=>(a i).edge rev true)
      (passCode a limit N sn M sm hm L sl rev true (Y.layer rev true))
      (Y.edge rev false).codes (Y.edge rev false).fee
      (passCode a limit N sn M sm hm L sl rev false (Y.layer rev false))
      (Y.edge rev true).codes (Y.edge rev true).fee start P
  intro src j start P
  exact flowCode limit N sn hn M sm hm (fun i=>(a i).middle true) (fun i=>(a i).middle false)
    (run false) (Y.middle true).codes (Y.middle true).fee
    (Y.middle false).codes (Y.middle false).fee (run true) start P

#print axioms engine
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}
open EntryClock EntryClock.Instance PhaseClock
variable {q : ι→Plan} {k g : ι→Nat} (a : ∀ i,Parts F.K (q i) (k i) (m i) (g i))
set_option quotPrecheck false
local notation "L" => fun i=>Shared.count (q i)

def chosen {back : Bool} (inv : Bool) (d : During (steps q back inv)) : During (L) :=
  let t := (direction (q d.i) back inv)[d.j]'d.hj
  ⟨d.i,t.2.val,t.2.isLt⟩

def InOrder (b : Bench mode ι) (U : ι→Nat) (back : Bool) :=
  (b.scan (L)).PolyMoves (fun i=>U i.i) (.a rowTy)
    (fun i=>sequence ((a i.i).layer back ⟨i.j,i.hj⟩).rows)

theorem arrange (L0 : b.WordIn U (L)) (back inv : Bool) (r : InOrder a b U back) :
    (b.scan (steps q back inv)).PolyMoves (fun i=>U i.i) (.a rowTy)
      (fun i=>sequence (atStep a back inv i).rows) := by
  let f := chosen (q:=q) (back:=back) inv
  have len : b.WordIn U (steps q back inv) := by rw [stepsEq];exact L0
  have code : (b.scan (steps q back inv)).WordIn (fun i=>U i.i) (fun i=>(f i).j) := by
    have X := Bench.scanIndex len
    cases inv
    · exact X.congr fun i=>by simp [f,chosen,direction,orderedPass]
    · have Z := len.transfer (.scan b (steps q back true))
      refine ((Z.sub (.wc 1)).sub X).congr ?_
      intro i
      simp [f,chosen,steps,direction,orderedPass,List.getElem_reverse]
  have t := Can.pipe (Can.pair Can.first code.dry) (PolyMoves.transfer r (.along _ f))
  refine t.congr ?_
  intro i
  have eq : ((direction (q i.i) back inv)[i.j]'i.hj).1=back := by
    cases inv <;> simp [direction,orderedPass,List.getElem_reverse]
  simp only [atStep,eq]
  rfl

#print axioms arrange
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}
open EntryClock EntryClock.Instance PhaseClock
open Shared
variable {q : ι→Plan}

theorem bareCode (d : Shell.Data b U q m n) (hm : ∀ i,0<m i) :
    b.PolyMoves U (.a rowTy) (fun i=>sequence [Mid.bare (q i) (m i) (hm i)]) := by
  let r i := Mid.bare (K:=F.K) (q i) (m i) (hm i)
  let size i := (rankChart (q i)).size*m i
  have z := d.scan size
  have S := d.full.mul d.span
  have X := Bench.scanIndex S
  have h := z.moveIn (X.div z.span)
  have coeff : (b.scan size).PolyMoves (fun i=>U i.i) sc
      (fun i=>if plainDeck (q i.i) (fromRank (q i.i) ((rankChart (q i.i)).read (i.j/m i.i))) then 1 else 0) := by
    refine (PolyCan.branch h.2 Can.one Can.zero).congr ?_
    intro i
    simp only [deck]
  have cells : (b.scan size).PolyMoves (fun i=>U i.i) edgesTy
      (fun i=>edges ((r i.i).edges i.j)) :=
    Active.singleton (t:=edgeTy) edge (fun i:During size=>⟨0,i.j,
      if plainDeck (q i.i) (fromRank (q i.i) ((rankChart (q i.i)).read (i.j/m i.i))) then 1 else 0,0⟩)
        (((Can.wc 0).pair X.dry).pair ((Can.wc 0).pair coeff))
  have mesh : b.PolyMoves U edgeNet (fun i=>net (r i)) :=
    PolyCan.tab (t:=edgesTy) (v:=fun i k=>edges ((r i).edges k))
      S.dry cells S.small d.smallFull
  exact Active.singleton (t:=rowTy) opcode r
    (((Can.wc 0).pair (Can.wc 1)).pair ((S.div (.wc 1)).dry.pair mesh))

theorem midBody {k g : ι→Nat} (A : ∀ i,Port.Box F.K (k i) ((rankChart (q i)).size*m i) (g i))
    (d : Shell.Data b U q m n) (hm : ∀ i,0<m i)
    (eq : ∀ i, (A i).rows = [Mid.bare (q i) (m i) (hm i)]) : Body b U A := by
  refine ⟨(bareCode d hm).congr (fun i=>by rw [eq]),(d.smallFull.add d.smallFull).mono ?_⟩
  intro i
  simp only [Port.Box.fee,eq,Mid.bare,Port.bill,Port.scans,Port.Row.count,
    List.length_cons,List.length_nil,Port.total_const,Nat.one_mul,Nat.zero_add,Nat.add_zero,Nat.mul_one,
    Nat.le_refl]

#print axioms bareCode
#print axioms midBody
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}
open EntryClock EntryClock.Instance PhaseClock
variable {q : ι→Plan} {k g : ι→Nat} (a : ∀ i,Parts F.K (q i) (k i) (m i) (g i))
set_option quotPrecheck false
local notation "L" => fun i=>Shared.count (q i)

structure Instructions (b : Bench mode ι) (U : ι→Nat) : Prop where
  layer : ∀ back, InOrder a b U back
  edge : ∀ back stop, Active.Code mode b.size U b.tray b.env (fun i=>(a i).edge back stop)
  gate : Active.Code mode b.size U b.tray b.env (fun i=>(a i).middle false)

theorem prepare {invoice : ι→Nat} (L0 : b.WordIn U (L))
    (small : Small U invoice) (bound : ∀ i back,(a i).loaded back (invoice i))
    (Y : Instructions a b U)
    (bare : Body b U (fun i=>(a i).middle true))
    (gate : Small U (fun i=>((a i).middle false).fee)) :
    Prepared a b U := by
  refine ⟨fun rev inv=>⟨arrange a L0 rev inv (Y.layer rev),?_⟩,?_,?_⟩
  · refine (small.reindex During.i).mono ?_
    intro d
    let t := (direction (q d.i) rev inv)[d.j]'d.hj
    exact (bound d.i t.1).2 t.2
  · intro back stop
    exact ⟨Y.edge back stop,small.mono fun i=>(bound i back).1 stop⟩
  · intro back
    cases back
    · exact ⟨Y.gate,gate⟩
    · exact bare

#print axioms prepare
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71
variable [F : Venue] {ι : Type} {mode : Bool}
    {B : ι → Nat} {s t : Ty} {x : ι → s.Cell}
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
noncomputable section
namespace Duet
open EntryClock.Instance.Ribbon Active
variable {b : Bench mode ι} {U n m : ι→Nat} {W V : ι→Run F.K}
open EntryClock EntryClock.Instance PhaseClock

variable {q : ι→Plan} {k g : ι→Nat}
variable (a : ∀ i,Parts F.K (q i) (k i) ((Shared.rankChart (q i)).size*m i) (g i))
open Shared

def Positive (b : Bench mode ι) (U : ι→Nat) :=
  Prepared (fun i : {i // m i≠0}=>a i.val) (b.onlyWhere (fun i=>m i≠0)) (fun i=>U i.val)

theorem compile {half : ι→F.K}
    (d : Shell.Data b U q m n) (hn : ∀ i,0<n i)
    (L : b.WordIn U (fun i=>Shared.count (q i))) (sl : Small U (fun i=>Shared.count (q i)))
    (scale : b.PolyMoves U sc half) (Y : Positive a b U)
    (eq : ∀ i,(a i).run (half i) (n i) = W i) :
    Planner.DuetCode b U m n W := by
  rw [←funext eq]
  let f := Subtype.val (p:=fun i=>m i≠0)
  have e := d.reindex f
  apply toDuet d.labels d.sn
  intro src p init pi
  exact engine (fun i=>a (f i)) e.limit e.labels e.sn (fun i=>hn (f i))
    (e.full.mul e.span) e.smallFull
    (fun i=>Nat.mul_pos (rankChart (q (f i))).pos (Nat.pos_of_ne_zero i.property))
    (L.transfer (.along _ f)) (sl.reindex f)
    (PolyMoves.transfer scale (.along _ f)) Y init pi

theorem halfCode [Char0] :
    b.PolyMoves U sc (fun _=>(division (F:=F)).inv 1) := by
  simp only [half]
  have two : b.PolyMoves U sc (fun _=>(2:F.K)) := by
    rw [ofNat_eq_natCast 2,show (2:Nat)=1+1 by rfl,natCast_succ,natCast_one]
    exact Can.add Can.one Can.one
  exact Can.inv two (fun _=>two_ne_zero)

#print axioms compile
#print axioms halfCode
end Duet
end
end HalitZiyaKARTALNative71
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 420000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap

open PhaseClock Shared KeySpace EntryClock.Contact KeySpace.Contact
variable {v : ι→Instance F.K} {h j x d : ι→Nat} {l : ι→Nat→Bool}
variable {q : ι→Plan} {w0 ell p a r : ι→Nat}

namespace Router
variable (data : Router b v l h j q w0 ell)
include data

theorem via (f : c.PolyReads b u) (size : c.size=fun i=>b.size (u i)) :
    Router c (fun i=>v (u i)) (fun i=>l (u i)) (fun i=>h (u i)) (fun i=>j (u i))
      (fun i=>q (u i)) (fun i=>w0 (u i)) (fun i=>ell (u i)) :=
  ⟨Outer.inputMove f size data.input,draw f data.raw,draw f data.scale,
    draw f data.label,fun i=>data.pos (u i)⟩

theorem smallHome (K : b.PolyWord x) (le : ∀ i,x i≤h i) :
    b.PolyWord (fun i=>2^x i) :=
  K.pow2 (data.input.strip.page.fast.mono fun i=>Nat.pow_le_pow_right (by decide) (le i))

theorem smallInput (K : b.PolyWord x) (le : ∀ i,x i≤h i)
    (D : b.PolyWord (fun i=>Wire.Series.density (j i))) : Inputs b v l x j := by
  have H := data.smallHome K le
  have z := data.input
  have shrink {f : ι→Nat} (a : Layout b b.size (fun i=>2^h i) f) :
      Layout b b.size (fun i=>2^x i) f :=
    ⟨H,H.small,a.unit,a.all.mono fun i=>Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (le i)))⟩
  exact ⟨z.index,⟨z.strip.positive,shrink z.strip.page,shrink z.strip.reg⟩,
    z.pages,z.guard,z.tree,z.stamp,z.lower,
    (Pro8.SpinBlock.sqrt ((((WordIn.wc 484).mul H).sub (.wc 1)).div D)).add (.wc 1)⟩
#print axioms via
#print axioms smallInput
end Router
end
end HalitZiyaKARTALNative71.Score
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Score
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 420000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap

open PhaseClock Shared KeySpace EntryClock.Contact KeySpace.Contact
variable {v : ι→Instance F.K} {h j x d : ι→Nat} {l : ι→Nat→Bool}
variable {q : ι→Plan} {w0 ell p a r : ι→Nat}

namespace Router
variable (data : Router b v l h j q w0 ell)
include data

omit data in
theorem rawForm (a : Instance F.K) (pos : 0<a.b) (k m : Nat) :
    (chart a k m).size = 2^(m*2^k+(2^k+a.bits*2^k)) := by
  rw [chart,Codec.all_size,Instance.exactNibble a pos]
  simp only [Nat.pow_add,Nat.pow_mul]

theorem belowHeight (K : b.PolyWord x) (le : ∀ i,x i≤h i)
    (M : b.PolyWord (fun i=>pool (q i)))
    (D : b.PolyWord (fun i=>Wire.Series.density (j i))) :
    Router b v l x j q w0 ell := by
  have H := data.smallHome K le
  have z := data.input.strip
  refine ⟨data.smallInput K le D,?_,data.scale,data.label,data.pos⟩
  have r := (M.mul H).add (H.add (z.reg.unit.raw.mul H))
  refine (r.pow2 (data.raw.small.mono ?_)).congr ?_
  · intro i
    rw [rawForm (v i) (z.positive i)]
    have y := Nat.pow_le_pow_right (n:=2) (by decide) (le i)
    exact Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add (Nat.mul_le_mul_left _ y) (Nat.add_le_add y (Nat.mul_le_mul_left _ y)))
  · exact fun i=>(rawForm (v i) (z.positive i) (x i) (pool (q i))).symm
#print axioms belowHeight
end Router
end
end HalitZiyaKARTALNative71.Score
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



variable {κ : Type} {c : Bench mode κ} {u : κ→ι} {k : κ→Nat}

theorem atHeight (link : c.PolyReads (Live) u) (same : c.size=(fun i=>(Live).size (u i)))
    (K : c.PolyWord k) (le : ∀ i,k i≤(H) (u i)) :
    Score.Router c (fun i=>(V) (u i)) (fun i=>low (u i)) k (fun i=>(idx (u i)).val)
      (fun i=>(Q) (u i)) (fun i=>(WW) (u i)) (fun i=>labels ((Q) (u i))) := by
  have J := activeIndex (F:=F) (mode:=mode) j low idx
  have D0 := (activeBand (F:=F) (mode:=mode) j low idx).density J (indexFits j low idx)
  exact ((routing j low idx).via link same).belowHeight K le
    (draw link (currentPool j low idx)) (draw link D0)
#print axioms atHeight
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

def previous (k : Nat) (bound : k≤d.H) (j : Nat) (pos : 0<j) (lt : j<k) :=
  d.tape (k-1) (Nat.le_trans (Nat.sub_le ..) bound) j pos (by omega)

def data (k : Nat) (bound : k≤d.H) (long : d.Q≤(2^k)^4) :=
  smallerData d.v d.q d.low d.n d.p d.origin d.v.half 1 (Meter.cost 10000) d.net d.R
    (d.active k bound long) (d.previous k bound)

def now (k : Nat) (pos : 0<k) (bound : k≤d.H) :=
  d.v.explicitChildren d.q d.low k d.n d.u d.hp d.lo d.eq bound d.index d.actual
    (labels d.q) (labelBounds d.q).1 (labelBounds d.q).2 rfl rfl (d.useRow k pos bound)
    (d.z k pos bound) (cubeConstants d.v d.inv) rfl d.origin d.zero d.inv d.en 1
    (Meter.cost 10000) pos (Nat.two_pow_pos _) (d.data k bound)

def top := explicitHeight d.v d.q d.low d.n d.u d.hp d.lo d.eq d.index d.actual d.inv
    d.origin d.zero d.en

def cell (k : Nat) (pos : 0<k) (bound : k≤d.H) :=
  (d.tape k bound k pos (Nat.le_refl _)).val.rows
#print axioms now
#print axioms top
#print axioms cell

end Shelf
end EntryClock.Instance.Copies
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

def parts (k : Nat) (pos : 0<k) (bound : k≤d.H) (long : d.Q≤(2^k)^4) :=
  d.v.childPieces d.q d.low k d.n d.u d.hp d.lo d.eq bound d.index d.actual
    (labels d.q) (labelBounds d.q).1 (labelBounds d.q).2 rfl rfl (d.useRow k pos bound)
    (d.z k pos bound) (cubeConstants d.v d.inv) rfl d.origin d.zero d.inv d.en 1
    (Meter.cost 10000) pos (Nat.two_pow_pos _) long (d.data k bound)

theorem partsAssembly (k : Nat) (pos : 0<k) (bound : k≤d.H) (long : d.Q≤(2^k)^4) :
    (d.now k pos bound).val = (d.parts k pos bound long).box :=
  d.v.childAssembly d.q d.low k d.n d.u d.hp d.lo d.eq bound d.index d.actual
    (labels d.q) (labelBounds d.q).1 (labelBounds d.q).2 rfl rfl (d.useRow k pos bound)
    (d.z k pos bound) (cubeConstants d.v d.inv) rfl d.origin d.zero d.inv d.en 1
    (Meter.cost 10000) pos (Nat.two_pow_pos _) long (d.data k bound)
#print axioms partsAssembly

end Shelf
end EntryClock.Instance.Copies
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

def shelf (i : ι) : Shelf F.K :=
  ⟨(V) i,(Q) i,low i,(idx i).val,(v) i,((D) i).1,((D) i).2.2.1,rfl,
   (idx i).isLt,rfl,(Inv),(fun _=>anchor (baseHome ((v) i) (low i) ((Q) i))),
   (fun _ _=>Nat.two_pow_pos _),actualEncoded (Inv) ((v) i) (large (j i)) (low i)⟩

theorem shelfRows (i : ι) :
    ((Box) i).rows = (shelf (F:=F) j low idx i).top.val.rows :=
  innerSource (Inv) ((v) i) (large (j i)) (low i) (idx i)
#print axioms shelf
#print axioms shelfRows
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

theorem width {t : ι→Nat} (rt : RT) (clock : b.PolyWord t) :
    b.PolyWord (fun i=>(d i).pitch (h i) (t i)) :=
  rt.size (rt.clock clock)

theorem smallShelf (rt : RT) (G : Small b.size (fun i=>(d i).G)) :
    Small b.size (fun i=>(d i).ceiling (h i)) := by
  have p : Small b.size (fun i=>2^(d i).q.b) := by
    refine G.mono ?_
    intro i
    let z := d i
    have a : z.q.b=z.v.b := z.actual ▸ (Meter.planLengths z.v.m z.v.b z.low z.v.large
        z.hp z.n z.index (labels z.q) (by rw [←z.actual]; exact (labelBounds z.q).2)).1
    change 2^z.q.b≤2^z.u
    rw [a,z.eq]
    exact Nat.pow_le_pow_right (by decide) ((Rate.above _ _).mpr (Nat.le_of_lt Nat.lt_two_pow_self))
  refine (((Small.const _ (2^160)).mul (p.pow 697)).mul (rt.scale.mul rt.raw).small).mono ?_
  intro i
  exact Nat.le_of_eq (by rw [Shelf.ceiling,Nat.pow_add,Nat.mul_comm 697,Nat.pow_mul]
                         simp only [Score.chart,Nat.mul_assoc])

#print axioms HalitZiyaKARTALNative71.Duet.width
#print axioms smallShelf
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

theorem spanCode (rt : RT) (clock : b.PolyWord t) (base : Base) :
    b.PolyWord (M) := by
  have z := HalitZiyaKARTALNative71.Duet.width d rt clock
  refine ((z.div rt.label).div base.plain).congr ?_
  intro i
  rw [Shelf.pitch,Nat.mul_div_cancel_left _ (rt.pos i),Nat.mul_div_cancel_left _ (shortChart _).pos]

structure Geometry (b : Bench mode ι) (h : ι→Nat) : Prop where
  grid : Score.Router b (fun i=>(d i).v) (fun i=>(d i).low) h
    (fun i=>(d i).n) (fun i=>(d i).q) (fun i=>(d i).W) (fun i=>labels (d i).q)
  large : Small b.size (fun i=>(d i).G)
  base : Shell.Data b b.size (Q) (fun _=>0) (E)
  count : b.PolyWord (L)
  half : b.PolyMoves b.size sc (fun i=>(d i).v.half)

theorem bandData (g : Geometry d b h) (clock : b.PolyWord t) :
    Shell.Data b b.size (Q) (M) (E) := by
  have span := spanCode d g.grid clock g.base
  have z := g.base
  exact ⟨z.limit,z.y,z.r,z.count,span,z.labels,z.cnt,span.small,z.sn,z.width⟩

def Need (b : Bench mode ι) (B t : ι→Nat) :=
  let m i := (d i).span (h i) (t i)
  Instructions (fun i:{i//m i ≠ 0}=>(d i.val).pieces (h i.val) (pos i.val) (bound i.val) (t i.val))
    ((Shell.larger b B).onlyWhere (fun i=>m i≠0)) (fun i=>b.size i.val)

#print axioms spanCode
#print axioms bandData
#print axioms Need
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

omit F in
theorem readBankDigit {X : Type} (c : Codec X) (z : X) (n j t : Nat) (lt : t<n) :
    (c.bank z n).read j t = c.read ((j/c.size^t)%c.size) := by
  induction n generalizing j t with
  | zero=>omega
  | succ n ih=>
    cases t with
    | zero=>rw [Nat.pow_zero,Nat.div_one];rfl
    | succ t=>
      change (c.bank z n).read (j/c.size) t = _
      rw [ih _ _ (Nat.lt_of_succ_lt_succ lt),Nat.div_div_eq_div_mul,Nat.pow_succ',Nat.mul_comm]

omit F in
theorem rankDigit (q : Plan) (j t : Nat) (lt : t<q.B) :
    ((rankChart q).read j ⟨t,lt⟩).val = j/(R q)^t%R q := by
  change (((rankDigits q).bank ⟨0,hasRank q⟩ q.B).read j t).val = _
  rw [readBankDigit _ _ _ _ _ lt]
  exact Nat.mod_mod _ _

theorem rankAt {j : ι→Nat} (g : Geometry d b h) (J : b.PolyWord j)
    (T : b.PolyWord t) (lt : ∀ i,t i<(d i).q.B) :
    b.PolyWord (fun i=>((rankChart (d i).q).read (j i) ⟨t i,lt i⟩).val) := by
  have bound : Small b.size (fun i=>R (d i).q ^ t i) := g.base.width.mono
    (fun i=>Nat.pow_le_pow_right (hasRank _) (Nat.le_of_lt (lt i)))
  have pow : b.PolyWord (fun i=>R (d i).q ^ t i) :=
    ⟨Shell.power (.self _) g.base.r.dry (fun _=>hasRank _) T.dry T.small bound,bound⟩
  exact ((J.div pow).residue g.base.r).congr fun i=>(rankDigit _ _ _ (lt i)).symm

#print axioms rankAt
end
end HalitZiyaKARTALNative71.Duet
end


section
namespace EntryClock.Instance.Sheet
open Graph.Signed Graph.Signed.Stationary.Grid
variable {X Y : Type} (D : Codec X) (z : X) (a : Codec Y)
  {T : Nat} (t : Fin T)
set_option maxHeartbeats 800000
set_option quotPrecheck false
local notation "A" => D.bank z T
local notation "P" => D.bank z (T-1)
local notation "E" => focus D z a t

theorem changeSlot (u v : Nat→X) (j : Nat) (h : j<T)
    (same : ∀ i,i≠j → v i=u i) :
    ((A).rank v).val + (D.rank (u j)).val * D.size^j =
    ((A).rank u).val + (D.rank (v j)).val * D.size^j := by
  induction T generalizing u v j with
  | zero=>omega
  | succ n ih=>
    change ((D.bank z n).rank (Codec.tail v)).val*D.size + (D.rank (v 0)).val + _ =
      ((D.bank z n).rank (Codec.tail u)).val*D.size + (D.rank (u 0)).val + _
    cases j with
    | zero=>
      have e : Codec.tail v=Codec.tail u := funext fun i=>same (i+1) (Nat.succ_ne_zero _)
      rw [e,Nat.pow_zero,Nat.mul_one,Nat.mul_one]
      omega
    | succ j=>
      have c := ih (Codec.tail u) (Codec.tail v) j (Nat.lt_of_succ_lt_succ h)
        (fun i k=>same (i+1) (by omega))
      have p := congrArg (· * D.size) c
      simp only [Nat.add_mul,Codec.tail,Nat.mul_assoc] at p
      rw [same 0 (by omega),Nat.pow_succ]
      rw [Nat.add_right_comm (_ * D.size), Nat.add_right_comm (_ * D.size) _ (_ * _)]
      exact congrArg (· + (D.rank (u 0)).val) p

theorem swapSlot (u : Nat→X) :
    ((A).rank (turn t u)).val + (D.rank (u 0)).val + (D.rank (u t)).val*D.size^t.val =
    ((A).rank u).val + (D.rank (u t)).val + (D.rank (u 0)).val*D.size^t.val := by
  let v := fun i=>if i=0 then u t else u i
  have x : turn t u t=u 0 := by
    unfold turn
    split
    · next h=>rw [h]
    · simp
  have y : v t=u t := by simp only [v];split <;> rfl
  have e := changeSlot D z (T:=T) u v 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt)
    (fun i k=>ite_eq_right k)
  have f := changeSlot D z (T:=T) v (turn t u) t.val t.isLt (fun i k=>by
    unfold turn v;rw [ite_eq_right k])
  rw [x,y] at f
  rw [Nat.pow_zero,Nat.mul_one,Nat.mul_one,show v 0=u t from rfl] at e
  omega

#print axioms swapSlot
end EntryClock.Instance.Sheet
end


section
namespace EntryClock.Instance.Sheet
open Graph.Signed Graph.Signed.Stationary.Grid
variable {X Y : Type} (D : Codec X) (z : X) (a : Codec Y)
  {T : Nat} (t : Fin T)
set_option maxHeartbeats 800000
set_option quotPrecheck false
local notation "A" => D.bank z T
local notation "P" => D.bank z (T-1)
local notation "E" => focus D z a t

def swapDigit (d t x : Nat) :=
  let lo := x%d
  let hi := x/(d^t)%d
  x+hi+lo*d^t - (lo+hi*d^t)

theorem slotAt (u : Nat→X) (h : (A).ok u) (j : Nat) (lt : j<T) :
    (D.rank (u j)).val = ((A).rank u).val/D.size^j%D.size := by
  have e := HalitZiyaKARTALNative71.Duet.readBankDigit D z T ((A).rank u).val j lt
  rw [(A).read_rank _ h] at e
  rw [e]
  exact D.rank_read _ (Nat.mod_lt _ D.pos)

theorem swapRank (u : Nat→X) (h : (A).ok u) :
    ((A).rank (turn t u)).val = swapDigit D.size t.val ((A).rank u).val := by
  have r := swapSlot D z t u
  rw [slotAt D z u h _ t.isLt,slotAt D z u h 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) t.isLt),
    Nat.pow_zero,Nat.div_one] at r
  simp only [swapDigit]
  omega

def swapPair (d a t i : Nat) := swapDigit d t (i/a)*a+i%a

theorem turnRank (x : (Nat→X) × Y) (h : ((A).pair a).ok x) :
    (((A).pair a).rank (turn t x.1,x.2)).val =
    swapPair D.size a.size t.val (((A).pair a).rank x).val := by
  simp only [swapPair,Codec.pair,Port.div_at _ (a.rank _).isLt,Port.mod_at _ (a.rank _).isLt,
    swapRank D z t x.1 (And.left h)]

include t in
theorem joinRank (u : Nat→X) (y : Y) :
    (((P).pair (D.pair a)).rank (Codec.tail u,u 0,y)).val =
    (((A).pair a).rank (u,y)).val := by
  cases T with
  | zero=> exact Fin.elim0 t
  | succ n=>
    change ((D.bank z n).rank (Codec.tail u)).val*(D.size*a.size)+
      ((D.rank (u 0)).val*a.size+(a.rank y).val) =
      (((D.bank z n).rank (Codec.tail u)).val*D.size+(D.rank (u 0)).val)*a.size+(a.rank y).val
    rw [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

#print axioms swapRank
#print axioms joinRank
end EntryClock.Instance.Sheet
end


section
namespace EntryClock.Instance.Sheet
open Graph.Signed Graph.Signed.Stationary.Grid
variable {X Y : Type} (D : Codec X) (z : X) (a : Codec Y)
  {T : Nat} (t : Fin T)
set_option maxHeartbeats 800000
set_option quotPrecheck false
local notation "A" => D.bank z T
local notation "P" => D.bank z (T-1)
local notation "E" => focus D z a t
local notation "X0" => (A).pair a
local notation "Y0" => (P).pair (D.pair a)

theorem focusDst (i : Nat) (lt : i<(X0).size) :
    (E).dst i = swapPair D.size a.size t.val i := by
  let x := (X0).read i
  have h := turnRank D z a t x ((X0).valid i lt)
  rw [show ((X0).rank x).val=i from (X0).rank_read i lt] at h
  refine Eq.trans ?_ h
  exact joinRank D z a t (turn t x.1) x.2

theorem focusSrc (i : Nat) (lt : i<(Y0).size) :
    (E).src i = swapPair D.size a.size t.val i := by
  let y := (Y0).read i
  let u := Codec.cons y.2.1 y.1
  have tail : Codec.tail u=y.1 := rfl
  have first : u 0=y.2.1 := rfl
  have ok : (Y0).ok y := (Y0).valid i lt
  have hu : (A).ok u := (pairOK D z t _).mpr ⟨ok.1,ok.2.1⟩
  have rank := (joinRank D z a t u y.2.2).symm
  rw [tail,first,show ((P).pair (D.pair a)).rank (y.1,y.2.1,y.2.2)=(Y0).rank y from rfl,
    show ((Y0).rank y).val=i from (Y0).rank_read i lt] at rank
  have h := turnRank D z a t (u,y.2.2) ⟨hu,ok.2.2⟩
  rw [rank] at h
  exact h
#print axioms focusSrc
#print axioms focusDst
end EntryClock.Instance.Sheet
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

open EntryClock.Instance.Sheet
variable {X Y : ι→Type} (D : ∀ i,Codec (X i)) (z : ∀ i,X i) (a : ∀ i,Codec (Y i))
    {T : ι→Nat} (j : ∀ i, Fin (T i))
set_option quotPrecheck false
local notation "A" => fun i=>(D i).bank (z i) (T i)
local notation "P" => fun i=>(D i).bank (z i) (T i-1)
local notation "E" => fun i=>focus (D i) (z i) (a i) (j i)
local notation "X0" => fun i=>((A) i).pair (a i)
local notation "Y0" => fun i=>((P) i).pair ((D i).pair (a i))

theorem turnAt {d a x : ι→Nat} (U : b.PolyWord d) (V : b.PolyWord a) (W : b.PolyWord x)
    (P0 : b.PolyWord (fun i=>d i^t i)) :
    b.PolyWord (fun i=>swapPair (d i) (a i) (t i) (x i)) := by
  have q := W.div V
  have lo := q.residue U
  have hi := (q.div P0).residue U
  exact ((((q.add hi).add (lo.mul P0)).sub (lo.add (hi.mul P0))).mul V).add (W.residue V)

theorem moveFocus (U : b.PolyWord (fun i=>(D i).size)) (V : b.PolyWord (fun i=>(a i).size))
    (J : b.PolyWord (fun i=>(j i).val))
    (A0 : b.PolyWord (fun i=>((A) i).size)) :
    Cold.Moving b (E) := by
  have small : Small b.size (fun i=>(D i).size^(j i).val) := by
    refine A0.small.mono ?_
    intro i
    rw [Codec.bank_size]
    exact Nat.pow_le_pow_right (D i).pos (Nat.le_of_lt (j i).isLt)
  have s : b.PolyWord (fun i=>(D i).size^(j i).val) :=
    ⟨Shell.power (.self _) U.dry (fun i=>(D i).pos) J.dry J.small small,small⟩
  have x0 : b.PolyWord (fun i=>((X0) i).size) := A0.mul V
  have y0 : b.PolyWord (fun i=>((Y0) i).size) := x0.congr fun i=>((E) i).equal
  refine ⟨x0,?_,?_⟩
  · have read := PolyReads.scan b (fun i=>((X0) i).size)
    refine (turnAt (draw read U) (draw read V) (scanIndex x0) (draw read s)).congr ?_
    intro i
    exact (focusSrc (D i.i) (z i.i) (a i.i) (j i.i) i.j
      (Nat.lt_of_lt_of_eq i.hj ((E) i.i).equal)).symm
  · have read := PolyReads.scan b (fun i=>((Y0) i).size)
    refine (turnAt (draw read U) (draw read V) (scanIndex y0) (draw read s)).congr ?_
    intro i
    exact (focusDst (D i.i) (z i.i) (a i.i) (j i.i) i.j
      (Nat.lt_of_lt_of_eq i.hj ((E) i.i).equal.symm)).symm

#print axioms moveFocus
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

open EntryClock.Instance.Sheet
variable {X Y : ι→Type} (D : ∀ i,Codec (X i)) (z : ∀ i,X i) (a : ∀ i,Codec (Y i))
    {T : ι→Nat} (j : ∀ i, Fin (T i))
set_option quotPrecheck false
local notation "A" => fun i=>(D i).bank (z i) (T i)
local notation "P" => fun i=>(D i).bank (z i) (T i-1)
local notation "E" => fun i=>focus (D i) (z i) (a i) (j i)
local notation "X0" => fun i=>((A) i).pair (a i)
local notation "Y0" => fun i=>((P) i).pair ((D i).pair (a i))
variable {B k0 g : ι→Nat}
  (box : ∀ i,Port.Box F.K (k0 i) ((D i).size*(a i).size) (g i))

theorem surroundCode (lim : Small B b.size)
    (U : b.PolyWord (fun i=>(D i).size)) (V : b.PolyWord (fun i=>(a i).size))
    (J : b.PolyWord (fun i=>(j i).val))
    (A0 : b.PolyWord (fun i=>((A) i).size))
    (Rows0 : Cold.BoxCode b B box) (sf : Small b.size (fun i=>(box i).fee)) :
    Cold.BoxCode b B (fun i=>surround (D i) (z i) (a i) (j i) (box i)) := by
  have r := moveFocus D z a j U V J A0
  have p : b.PolyWord (fun i=>((P) i).size) := by
    refine (A0.div U).congr ?_
    intro i
    have e : T i-1+1=T i := Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) (j i).isLt)
    rw [Codec.bank_size,Codec.bank_size,←e,Nat.pow_succ,Nat.mul_div_cancel _ (D i).pos,e]
  have q := Cold.across lim (fun i=>((P) i).pos) (U.mul V) p Rows0 sf
  have fee : Small b.size (fun i=>((box i).across ((P) i).pos).fee) :=
    (p.small.mul sf).mono fun i=>Nat.le_of_eq ((box i).acrossFee ((P) i).pos 0 id).1
  exact r.sand lim (fun _=>rfl) q fee

#print axioms surroundCode
end
end HalitZiyaKARTALNative71.Duet
end


section
namespace EntryClock.Shared
open PhaseClock
variable (q : Plan)
def entry (i : Fin (count q)) := i.val/(pitch q+1)
def residue (i : Fin (count q)) := i.val%(pitch q+1)
def moment (i : Fin (count q)) := i.val-(entry q i+1)

theorem patchIndex (j : Fin q.B) :
    residue q (patch q j) = 0 ∧ entry q (patch q j) = j.val := by
  have e : (patch q j).val = j.val * (pitch q+1)+0 := by simp [patch,Nat.mul_succ]
  simp only [entry,residue,e,Port.div_at _ (Nat.succ_pos _),Port.mod_at _ (Nat.succ_pos _),and_self]

theorem tickIndex (i : Fin (ticks q)) :
    residue q (tick q i) ≠ 0 ∧ moment q (tick q i) = i.val := by
  have lt := Nat.mod_lt i.val (show 0<pitch q by unfold pitch;have := q.pos;omega)
  have e : (tick q i).val = i.val/pitch q*(pitch q+1)+(i.val % pitch q + 1) := by
    have x := Nat.div_add_mod' i.val (pitch q)
    simp only [tick,Nat.mul_succ];omega
  have r : entry q (tick q i)=i.val/pitch q := by
    rw [entry,e,Port.div_at _ (Nat.succ_lt_succ lt)]
  constructor
  · rw [residue,e,Port.mod_at _ (Nat.succ_lt_succ lt)];omega
  · rw [moment,r];simp only [tick];omega

theorem patchFound (i : Fin (count q)) (h : residue q i=0) :
    ∃ p : entry q i<q.B, patch q ⟨_,p⟩ = i := by
  rcases totalOrder q i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [(patchIndex q j).2];exact ⟨j.isLt,rfl⟩
  · exact False.elim ((tickIndex q j).1 h)
theorem tickFound (i : Fin (count q)) (h : residue q i≠0) :
    ∃ p : moment q i<ticks q, tick q ⟨_,p⟩ = i := by
  rcases totalOrder q i with ⟨j,rfl⟩|⟨j,rfl⟩
  · exact False.elim (h (patchIndex q j).1)
  · rw [(tickIndex q j).2];exact ⟨j.isLt,rfl⟩
#print axioms patchFound
#print axioms tickFound
end EntryClock.Shared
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

theorem Geometry.via {d : ι→Shelf F.K} (g : Geometry d b h)
    (link : c.PolyReads b u) (eq : c.size = fun i=>b.size (u i)) :
    Geometry (fun i=>d (u i)) c (fun i=>h (u i)) := by
  have z := g.base
  exact ⟨g.grid.via link eq,(g.large.reindex u).trans link.size,
    ⟨.self _,draw link z.y,draw link z.r,draw link z.count,.wc 0,draw link z.labels,
      (z.cnt.reindex u).trans link.size,.const _ 0,(z.sn.reindex u).trans link.size,
      (z.width.reindex u).trans link.size⟩,
    draw link g.count,Bench.pull link g.half⟩

theorem Geometry.bitCount {d : ι→Shelf F.K} (g : Geometry d b h) :
    b.PolyWord (fun i=>(d i).q.b) := by
  have y := g.base.y
  refine ((y.logarithm y.small).div (.wc 256)).congr ?_
  intro i
  change (2^(256*(d i).q.b)).log2/256 = _
  rw [Nat.log2_two_pow,Nat.mul_div_cancel_left _ (by decide)]

theorem Geometry.tickCount {d : ι→Shelf F.K} (g : Geometry d b h) :
    b.PolyWord (fun i=>Shared.ticks (d i).q) :=
  (g.count.sub g.base.count).congr fun _=>Nat.add_sub_cancel _ _

#print axioms Geometry.via
#print axioms Geometry.bitCount
#print axioms Geometry.tickCount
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
variable (time : ι→Nat)
def PatchCode (b : Bench mode ι) (B : ι→Nat) :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ (back : Bool) (j : ∀ i,Fin (d (u i)).q.B), c.PolyWord (fun i=>(j i).val) →
    Cold.BoxCode c (fun i=>B (u i)) (fun i=>
      (d (u i)).patchLeaf (h (u i)) (bound (u i)) (time (u i)) back (j i))

def TickCode (b : Bench mode ι) (B : ι→Nat) :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ (back : Bool) (j : ∀ i,Fin (Shared.ticks (d (u i)).q)), c.PolyWord (fun i=>(j i).val) →
    Cold.BoxCode c (fun i=>B (u i)) (fun i=>
      (d (u i)).tickLeaf (h (u i)) (pos (u i)) (bound (u i)) (time (u i)) back (j i))

theorem acrossTick (lim : Small B b.size) (g : Geometry d b h) (clock : b.PolyWord t)
    (hm : ∀ i,0<(d i).span (h i) (t i)) (seen : ∀ i,t i=0 ∨ (d i).Q≤(2^h i)^4)
    (back : Bool) (j : ∀ i,Fin (Shared.ticks (d i).q))
    (Y : Cold.BoxCode b B (fun i=>(d i).tickLeaf (h i) (pos i) (bound i) (t i) back (j i))) :
    Cold.BoxCode b B (fun i=>((d i).pieces (h i) (pos i) (bound i) (t i)).layer
      back (Shared.tick (d i).q (j i))) := by
  have f := (smallShelf d g.grid g.large).mono
    (fun i=>(d i).tickFee (h i) (pos i) (bound i) (t i) back (hm i) (seen i) (j i))
  have a := Cold.across lim (fun i=>(rankChart (d i).q).pos)
    (spanCode d g.grid clock g.base) g.base.full Y f
  refine a.congr ?_
  intro i
  dsimp only
  rw [Shelf.atTick]

#print axioms acrossTick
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

theorem layerInOrder (lim : Small B b.size) (g : Geometry d b h) (clock : b.PolyWord t)
    (hm : ∀ i,0<(M) i) (seen : ∀ i,t i=0 ∨ (d i).Q≤(2^h i)^4)
    (patch : PatchCode d bound t b B) (tick : TickCode d pos bound t b B) (back : Bool) :
    InOrder (P) (Larger) b.size back := by
  let f : During (L) → ι := During.i
  let i (a:During (L)) : Fin ((L) (f a)) := ⟨a.j,a.hj⟩
  let z a := Shared.residue ((Q) (f a)) (i a)
  let e a := Shared.entry ((Q) (f a)) (i a)
  let r a := Shared.moment ((Q) (f a)) (i a)
  let c := b.scan (L)
  have link := PolyReads.scan b (L)
  have p := draw link (((WordIn.wc 64).mul g.bitCount).add (.wc 1))
  have x := scanIndex g.count
  have Z : c.PolyWord z := x.residue p
  have E₁ : c.PolyWord e := x.div p
  have R₁ : c.PolyWord r := x.sub (E₁.add (.wc 1))
  refine PolyCan.testz (PolyCan.weaken Z.dry (lim.reindex f) (.self _)) ?_ ?_
  · let sel := fun j=>z j=0
    let u (a:{j // sel j}) := f a.val
    have next := restricted c sel
    let j (a:{j // sel j}) : Fin ((Q) (u a)).B :=
      ⟨e a.val,(Shared.patchFound _ (i a.val) a.property).choose⟩
    have q := patch (next.next link) rfl back j (draw next E₁)
    refine q.congr ?_
    intro a
    have p₁ : Shared.patch ((Q) (u a)) (j a) = i a.val :=
      (Shared.patchFound _ (i a.val) a.property).choose_spec
    exact congrArg (fun w=>sequence (Port.Box.rows w))
      (((d (u a)).atPatch (h (u a)) (pos (u a)) (bound (u a)) (t (u a)) back (j a)).symm.trans
        (congrArg (((P) (u a)).layer back) p₁))
  · let sel := fun j=>z j≠0
    let u (a:{j // sel j}) := f a.val
    have next := restricted c sel
    let j (a:{j // sel j}) : Fin (Shared.ticks ((Q) (u a))) :=
      ⟨r a.val,(Shared.tickFound _ (i a.val) a.property).choose⟩
    have q := tick (next.next link) rfl back j (draw next R₁)
    have y := acrossTick (fun a=>d (u a)) (fun a=>pos (u a)) (fun a=>bound (u a))
      (lim.reindex u) (g.via (next.next link) rfl) (draw (next.next link) clock)
      (fun a=>hm (u a)) (fun a=>seen (u a)) back j q
    refine y.congr ?_
    intro a
    have p₁ : Shared.tick ((Q) (u a)) (j a) = i a.val :=
      (Shared.tickFound _ (i a.val) a.property).choose_spec
    exact congrArg (fun w=>sequence (Port.Box.rows w))
      (congrArg (((P) (u a)).layer back) p₁)

#print axioms layerInOrder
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

local notation "Key" => fun i=>Twin.digits (d i).W 17
local notation "All" => fun i=>((Key) i).bank (fun _=>Twin.blank (d i).W) (Shared.ticks (d i).q)
theorem allSize (g : Geometry d b h) : b.PolyWord (fun i=>((All) i).size) := by
  refine ((g.grid.scale.div g.grid.label).div g.base.plain).congr ?_
  intro i
  rw [Nat.mul_div_cancel_left _ (g.grid.pos i),Nat.mul_div_cancel_left _ (shortChart _).pos]

theorem keySize (g : Geometry d b h) : b.PolyWord (fun i=>((Key) i).size) := by
  have A := allSize d g
  have ht (i : ι) : 0<Shared.ticks (d i).q := by
    unfold Shared.ticks
    have := (d i).q.size
    have := (d i).q.pos
    omega
  have digitLength : b.PolyWord (fun i=>2*(d i).W*17) := by
    refine ((A.logarithm A.small).div g.tickCount).congr ?_
    intro i
    simp only [Twin.digits,Codec.bank_size]
    change (((2^(2*(d i).W))^17)^Shared.ticks (d i).q).log2 / _ = _
    rw [←Nat.pow_mul,←Nat.pow_mul,Nat.log2_two_pow,←Nat.mul_assoc,Nat.mul_div_cancel _ (ht i)]
  have e (i : ι) : 2^(2*(d i).W*17)=((Key) i).size := by
    simp only [Twin.digits,Codec.bank_size]
    rw [Nat.pow_mul]; rfl
  refine (digitLength.pow2 (A.small.mono ?_)).congr e
  intro i
  rw [e i];simp only [Codec.bank_size]
  exact Nat.le_self_pow (Nat.ne_of_gt (ht i)) _

theorem scratchWidth (g : Geometry d b h) : b.PolyWord (fun i=>(d i).W) := by
  have D := keySize d g
  refine ((D.logarithm D.small).div (.wc 34)).congr ?_
  intro i
  simp only [Twin.digits,Codec.bank_size]
  change ((2^(2*(d i).W))^17).log2 / _ = _
  rw [←Nat.pow_mul,Nat.log2_two_pow]
  omega

#print axioms allSize
#print axioms keySize
#print axioms scratchWidth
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
variable {Z : Type}
def items (q : Codec Z) (f : Z→Bool) : List Nat := (indices q f).map Fin.val
structure Pick (b : Bench mode ι) (q : ι→Codec Z) (f : ι→Z→Bool) : Prop where
  raw : b.PolyWord (fun i=>(q i).size)
  word : b.Computes (.a w) (fun i=>wordList (items (q i) (f i)))
namespace Pick
variable {q : ι→Codec Z} {f : ι→Z→Bool} (a : Pick b q f)

theorem make (N : b.PolyWord (fun i=>(q i).size))
    (Y : (b.scan (fun i=>(q i).size)).PolyWord (fun j=>(f j.i ((q j.i).read j.j)).toNat)) :
    Pick b q f := by
  let p i r := f i ((q i).read r)
  exact ⟨N,(keeps N (f:=p) Y).congr fun i=>congrArg wordList (mapFin (p i) (q i).size).symm⟩
include a
theorem size : b.PolyWord (fun i=>(indices (q i) (f i)).length) := by
  have st : Small b.size (fun i=>(indices (q i) (f i)).length) := by
    refine a.raw.small.mono ?_
    intro i
    unfold indices
    apply Nat.le_trans (List.length_filter_le ..)
    rw [List.length_finRange]
    exact Nat.le_refl _
  have sm : Small b.size (fun i=>(items (q i) (f i)).length) :=
    st.mono fun i=>Nat.le_of_eq (List.length_map _)
  exact ⟨(Active.length (t:=w) (f:=id) (ys:=fun i=>items (q i) (f i)) a.word sm).congr
    fun _=>List.length_map _,st⟩

theorem rank {z : ι→Z} (X : b.PolyWord (fun i=>((q i).rank (z i)).val)) :
    b.PolyWord (fun i=>(indices (q i) (f i)).idxOf ((q i).rank (z i))) := by
  have lim : Small b.size (fun i=>(items (q i) (f i)).length) :=
    a.size.small.mono fun i=>Nat.le_of_eq (List.length_map _)
  refine (findIndex a.word lim a.raw.small ?_ X).congr ?_
  · intro i y hy
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hy
    exact p.isLt
  · intro i;exact mapIdx _ _
#print axioms rank
theorem scan (n : ι→Nat) : Pick (b.scan n) (fun i=>q i.i) (fun i=>f i.i) :=
  by
    have h : (b.scan n).FreeReads b During.i := .scan b n
    have p := PolyMoves.transfer a.word h
    exact ⟨a.raw.transfer h,p⟩

theorem readRaw (h : ∀ i,0<(indices (q i) (f i)).length) (X : b.PolyWord n) :
    b.PolyWord (fun i=>((q i).rank ((retain (q i) (f i) (h i)).read (n i))).val) := by
  refine ⟨(a.word.look (X.residue a.size).dry).congr ?_,
    a.raw.small.mono fun i=>Nat.le_of_lt (Fin.isLt _)⟩
  intro i
  have hin : n i % (indices (q i) (f i)).length < (items (q i) (f i)).length := by
    rw [items,List.length_map]
    exact Nat.mod_lt _ (h i)
  unfold items at hin
  have t := listPick id ((indices (q i) (f i)).map Fin.val) _ 0 hin
  rw [List.getElem_map] at t
  exact t.trans ((q i).rank_read _ ((indices (q i) (f i))[n i % (indices (q i) (f i)).length]'(Nat.mod_lt _ (h i))).isLt).symm

#print axioms readRaw
#print axioms make
end Pick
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

local notation "Key" => fun i=>Twin.digits (d i).W 17
local notation "All" => fun i=>((Key) i).bank (fun _=>Twin.blank (d i).W) (Shared.ticks (d i).q)
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Cut" => fun i=>(d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))
local notation "N0" => fun i=>Route.size ((AL) i) ((Cut) i)
variable (hm : ∀ i,0<(d i).span (h i) (t i))
local notation "Keep" => fun i=>retain ((AL) i) ((Cut) i) ((d i).liveTick (h i) (t i) (hm i))
variable (back : Bool) (j : ∀ i,Fin (Shared.ticks (d i).q))
local notation "Body" => fun i=>(d i).tickBody (h i) (pos i) (bound i) (t i) back (hm i) (j i)

theorem coverTick (lim : Small B b.size) (g : Geometry d b h) (clock : b.PolyWord t)
    (seen : ∀ i,t i=0 ∨ (d i).Q≤(2^h i)^4)
    (J : b.PolyWord (fun i=>(j i).val)) (Y : Cold.BoxCode b B (Body)) :
    Cold.BoxCode b B (fun i=>(d i).tickLeaf (h i) (pos i) (bound i) (t i) back (j i)) := by
  have sf := (smallShelf d g.grid g.large).mono
    (fun i=>(d i).bodyFee (h i) (pos i) (bound i) (t i) back (hm i) (j i) (seen i))
  have V : b.PolyWord (N0) := (g.grid.route (g.grid.clock clock)).size
  have r := surroundCode (Key) (fun i _=>Twin.blank (d i).W) (Keep) j (Body)
    lim (keySize d g) V J (allSize d g) Y sf
  refine r.congr ?_
  intro i
  exact congrArg (fun a=>sequence (Port.Box.rows a))
    ((d i).tickPacked (h i) (pos i) (bound i) (t i) back (hm i) (j i)).symm

def TickInner (b : Bench mode ι) (B : ι→Nat) :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ (back : Bool) (j : ∀ i,Fin (Shared.ticks (d (u i)).q)), c.PolyWord (fun i=>(j i).val) →
    Cold.BoxCode c (fun i=>B (u i)) (fun i=>
      (d (u i)).tickBody (h (u i)) (pos (u i)) (bound (u i)) (t (u i)) back (hm (u i)) (j i))

theorem tickCodes (lim : Small B b.size) (g : Geometry d b h) (clock : b.PolyWord t)
    (seen : ∀ i,t i=0 ∨ (d i).Q≤(2^h i)^4)
    (Y : TickInner d pos bound hm b B) : TickCode d pos bound t b B := by
  intro κ c u link same back j J
  exact coverTick (fun i=>d (u i)) (fun i=>pos (u i)) (fun i=>bound (u i))
    (fun i=>hm (u i)) back j (by rw [same]; exact lim.reindex u)
    (g.via link same) (draw link clock) (fun i=>seen (u i)) J (Y link same back j J)

#print axioms coverTick
#print axioms tickCodes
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

local notation "Key" => fun i=>Twin.digits (d i).W 17
local notation "All" => fun i=>((Key) i).bank (fun _=>Twin.blank (d i).W) (Shared.ticks (d i).q)
local notation "AL" => fun i=>Score.chart (d i).v (h i) (pool (d i).q)
local notation "Cut" => fun i=>(d i).v.retained (d i).low (h i) (d i).n ((d i).rad (h i) (t i))
local notation "N0" => fun i=>Route.size ((AL) i) ((Cut) i)
variable (hm : ∀ i,0<(d i).span (h i) (t i))
local notation "Keep" => fun i=>retain ((AL) i) ((Cut) i) ((d i).liveTick (h i) (t i) (hm i))
local notation "Sub" => fun i=>Sheet.body (2^(h i)) (2^(h i)) (Raw.width (d i).v.bits)
local notation "Part" => fun i=>Sheet.keep ((Cut) i)
local notation "Marks" => fun i=>Codec.marks (2^(h i)) (pool (d i).q)

theorem sectionSize (g : Geometry d b h) : b.PolyWord (fun i=>((Sub) i).size) := by
  have a := g.grid.input.strip
  refine (a.pow.mul a.reg.size.capacity).congr ?_
  intro i
  change _ = (Codec.word (2^h i)).size * (Codec.regs (2^h i) (Raw.width (d i).v.bits)).size
  rw [Codec.word,Codec.regs,Codec.bank_size,Codec.bank_size]
  change 2^(2^h i)*2^(2^h i*(d i).v.bits) = 2^(2^h i)*(2^(4*Raw.width (d i).v.bits))^(2^h i)
  rw [←Nat.pow_mul,Instance.exactNibble _ (a.positive i),Nat.mul_comm (2^h i)]

theorem marksSize (g : Geometry d b h) : b.PolyWord (fun i=>((Marks) i).size) := by
  refine (g.grid.raw.div (sectionSize d g)).congr ?_
  intro i
  exact Nat.mul_div_cancel _ ((Sub) i).pos

theorem sectionPick (g : Geometry d b h) (clock : b.PolyWord t) :
    Pick b (Sub) (Part) := by
  let subs i := ((Sub) i).size
  have S := sectionSize d g
  have x := testAt (n:=fun i:During subs=>pool (d i.i).q) (g.grid.input.scan subs)
    ((g.grid.clock clock).transfer (.scan b subs)) (scanIndex S)
  refine Pick.make S (x.congr ?_)
  intro i
  apply congrArg Bool.toNat
  apply (d i.i).v.stillRetained (h i.i) (d i.i).n (d i.i).low ((d i.i).rad (h i.i) (t i.i))
  change ((Sub) i.i).read (i.j % subs i.i)=((Sub) i.i).read i.j
  rw [Nat.mod_eq_of_lt i.hj]

#print axioms marksSize
#print axioms sectionPick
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
variable {B k0 g : ι→Nat} {A C : ∀ i, Port.Box F.K (k0 i) (m i) (g i)}
  (p q : ∀ i, Feed F.K (m i))
local notation "ss" => fun i=>[(p i,A i),(q i,C i)]
def FeedCode (b : Bench mode ι) {m : ι→Nat} (f : ∀ i, Feed F.K (m i)) :=
  (b.scan m).Computes w (fun j=>(f j.i).rank j.j) ∧
  (b.scan m).Computes sc (fun j=>(f j.i).weight j.j)

theorem twoFeeds (lim : Small B b.size)
    (pos : ∀ i,0<m i) (M : b.PolyWord m) (p0 : FeedCode b p) (q0 : FeedCode b q)
    (left : Cold.BoxCode b B A) (right : Cold.BoxCode b B C)
    (sa : Small b.size (fun i=>(A i).fee)) (sc0 : Small b.size (fun i=>(C i).fee)) :
    Cold.BoxCode b B (fun i=>mix ((ss) i)) := by
  let r i := Port.Box.join ((ss) i) (pos i)
  have sl : Small b.size (fun i=>(A i).rows.length) := sa.mono fun _=>Rows.Raw.listSize _
  have sr : Small b.size (fun i=>(C i).rows.length) := sc0.mono fun _=>Rows.Raw.listSize _
  have L := Active.length (t:=rowTy) (f:=opcode) (ys:=fun i=>(A i).rows) left (sl.trans lim)
  have R := Active.length (t:=rowTy) (f:=opcode) (ys:=fun i=>(C i).rows) right (sr.trans lim)
  have l := tau (Can.wc 0) L (Small.const _ 0) (sl.trans lim)
  have h := tau L R (sl.trans lim) (sr.trans lim)
  let a (j : During m) : Port.Edge F.K :=
    ⟨(A j.i).dest 0 0,(p j.i).rank j.j,(p j.i).weight j.j,0⟩
  let z (j : During m) : Port.Edge F.K :=
    ⟨(C j.i).dest (A j.i).rows.length 0,(q j.i).rank j.j,(q j.i).weight j.j,0⟩
  have big := lim.reindex (During.i (n:=m))
  have first := singleton (t:=edgeTy) edge a
    (((lift l m).pair (PolyCan.weaken p0.1 big (.self _))).pair
      ((Can.wc 0).pair (PolyCan.weaken p0.2 big (.self _))))
  have second := singleton (t:=edgeTy) edge z
    (((lift h m).pair (PolyCan.weaken q0.1 big (.self _))).pair
      ((Can.wc 0).pair (PolyCan.weaken q0.2 big (.self _))))
  have cells := Active.append (t:=edgeTy) edge (ys:=fun j=>[a j]) (zs:=fun j=>[z j])
    big first second (Small.const _ 1) (Small.const _ 1)
  have len := PolyCan.weaken M.dry lim (.self _)
  have mesh : PolyCan mode B b.size b.tray edgeNet b.env (fun i=>net (r i)) := by
    refine PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges ((r i).edges j))
      len (cells.congr ?_) (M.small.trans lim) M.small
    intro j
    simp only [a,z,r,Port.Box.join,feeders,place_length,Nat.zero_add]
    rfl
  have last := singleton (t:=rowTy) opcode r
    (((Can.wc 0).pair (Can.wc 1)).pair
      ((len.wdiv (Can.wc 1) (M.small.trans lim).div).pair mesh))
  let start i := stage (parts (A i) (C i)) 0
  have st : Small b.size (fun i=>(start i).length) := (sl.add sr).mono fun i=>by
    simp only [start,Active.parts,Port.Box.stage_length,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero,Nat.le_refl]
  have rows := Active.append (t:=rowTy) opcode (ys:=start) (zs:=fun i=>[r i]) lim
    (stagePair lim left right sa sc0) last st (.const _ 1)
  refine rows.congr ?_
  intro i
  dsimp only
  rw [Port.Box.mix,dite_eq_left (pos i)]
  rfl

#print axioms twoFeeds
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
open EntryClock.Contact.Phase
variable {h r w0 : ι→Nat} {f : ι→Route.Set}
set_option quotPrecheck false
local notation "Sub" => fun i=>Sheet.body (h i) (h i) (r i)
local notation "Part" => fun i=>Sheet.keep (f i)
local notation "Marks" => fun i=>Codec.marks (h i) (m i)
local notation "AL" => fun i=>Codec.all (h i) (m i) (h i) (r i)
local notation "Key" => fun i=>Twin.digits (w0 i) 17
local notation "Z" => fun i=>Twin.Source.plain (Static.chart (h i) (m i)) (w0 i)
variable (pos : ∀ i,0<(indices (Sheet.body (h i) (h i) (r i)) (Sheet.keep (f i))).length)
   (nz : ∀ i,0<Route.size (Codec.all (h i) (m i) (h i) (r i)) (f i)) (neutral : ∀ i,Sheet.neutral (f i))
local notation "D" => fun i=>retain ((Sub) i) ((Part) i) (pos i)
local notation "P" => fun i=>retain ((AL) i) (f i) (nz i)
local notation "X0" => fun i=>((Key) i).pair ((P) i)
local notation "Y0" => fun i=>((D) i).pair ((Z) i).chart
local notation "E" => fun i=>Sheet.exchange (f i) ((Z) i) (pos i) (nz i) (neutral i)
include pos nz neutral
theorem exchangeMoves (all0 : RouteCode b (AL) f) (sec : Pick b (Sub) (Part))
    (A : b.PolyWord (fun i=>((Marks) i).size)) (K0 : b.PolyWord (fun i=>((Key) i).size)) :
    Cold.Moving b (E) := by
  let x i := ((X0) i).size
  let y i := ((Y0) i).size
  have X : b.PolyWord x := K0.mul all0.size
  have Y : b.PolyWord y := X.congr fun i=>((E) i).equal
  have W : b.PolyWord (fun i=>((Z) i).chart.size) := A.mul K0
  refine ⟨X,?_,?_⟩
  · have j := Bench.scanIndex X
    have n := W.transfer (.scan b x)
    have k0 := K0.transfer (.scan b x)
    have N := (all0.scan x).size
    let a (i:During x) := ((Y0) i.i).read i.j
    have v := (sec.scan x).readRaw (fun i=>pos i.i) (j.div n)
    have s0 := (sec.scan x).raw
    have z : (b.scan x).PolyWord (fun i=>(((Z) i.i).chart.rank (a i).2).val) :=
      (j.residue n).congr fun i=>(((Z) i.i).chart.rank_read _ (Nat.mod_lt _ ((Z) i.i).chart.pos)).symm
    have lo : (b.scan x).PolyWord (fun i=>(((Key) i.i).rank (a i).2.2).val) :=
      (z.residue k0).congr fun i=>Port.mod_at _ (((Key) i.i).rank (a i).2.2).isLt
    have hi : (b.scan x).PolyWord (fun i=>(((Marks) i.i).rank (a i).2.1.1).val) :=
      (z.div k0).congr fun i=>Port.div_at _ (((Key) i.i).rank (a i).2.2).isLt
    have e := (all0.scan x).rank (z:=fun i=>((a i).2.1.1,(a i).1)) ((hi.mul s0).add v)
    exact (lo.mul N).add (e.residue N)
  · have j := Bench.scanIndex Y
    have n := W.transfer (.scan b y)
    have k0 := K0.transfer (.scan b y)
    have N := (all0.scan y).size
    let a (i:During y) := ((X0) i.i).read i.j
    have v := (all0.scan y).readRaw (fun i=>nz i.i) (j.residue N)
    have s0 := (sec.scan y).raw
    have key : (b.scan y).PolyWord (fun i=>(((Key) i.i).rank (a i).1).val) := by
      refine (j.div N).congr ?_
      intro i
      have hi : i.j < ((Key) i.i).size*((P) i.i).size :=
        Nat.lt_of_lt_of_eq i.hj ((E) i.i).equal.symm
      exact (((Key) i.i).rank_read _ ((Nat.div_lt_iff_lt_mul ((P) i.i).pos).mpr hi)).symm
    have lo : (b.scan y).PolyWord (fun i=>(((Sub) i.i).rank (a i).2.2).val) :=
      (v.residue s0).congr fun i=>Port.mod_at _ (((Sub) i.i).rank (a i).2.2).isLt
    have hi : (b.scan y).PolyWord (fun i=>(((Marks) i.i).rank (a i).2.1).val) :=
      (v.div s0).congr fun i=>Port.div_at _ (((Sub) i.i).rank (a i).2.2).isLt
    have e := (sec.scan y).rank (z:=fun i=>(a i).2.2) lo
    exact ((e.residue (sec.scan y).size).mul n).add ((hi.mul k0).add key)

#print axioms exchangeMoves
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
open EntryClock.Instance.Sheet
variable {B k0 g : ι→Nat}
    {X Y : ι→Type} {x : ∀ i,Codec (X i)} {y : ∀ i,Codec (Y i)}
    {e : ∀ i, Recode (x i) (y i)}

theorem forwardMix (w0 : Cold.Moving b e) (lim : Small B b.size)
    {a : ∀ i,Port.Box F.K (k0 i) (x i).size (g i)}
    {v : ∀ i,Port.Box F.K (k0 i) (n i) (g i)}
    (eq : ∀ i,n i=(x i).size)
    (left : Cold.BoxCode b B a) (right : Cold.BoxCode b B v)
    (sf : Small b.size (fun i=>(together (e i) (a i) (v i) (eq i)).fee)) :
    Cold.BoxCode b B (fun i=>together (e i) (a i) (v i) (eq i)) := by
  let p i := permute (K:=F.K) (e i) (k0 i) (g i)
  let q i := resize (v i) (eq i)
  have X0 := w0.total
  have P : Cold.BoxCode b B p := PolyCan.weaken
    (Cold.perm (e:=e) k0 g X0 w0.src) lim (Small.self _)
  have Q : Cold.BoxCode b B q := Cold.resize _ right
  have sa : Small b.size (fun i=>(a i).fee) := sf.mono fun i=>by
    rw [(togetherInvoice _ _ _ _ 1 id).1]
    exact Nat.le_add_right ..
  have st : Small b.size (fun i=>((p i).serial (q i)).fee) := sf.mono fun i=>by
    rw [(togetherInvoice _ _ _ _ 1 id).1,Port.Box.serial_fee]
    dsimp only [q]
    rw [(sameFee (v i) (eq i) 1 id).1]
    exact Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_left ..)
  have t := Active.serial lim P Q st
  refine twoFeeds (fun i=>leftFeed F.K (x i).size) (fun i=>rightFeed (e i)) lim
    (fun i=>(x i).pos) X0 ⟨Can.second,Can.one⟩ ⟨?_,Can.one⟩ left t sa st
  change (b.scan (fun i=>(x i).size)).Computes w (fun j=>(e j.i).dst j.j)
  rw [show (fun i=>(x i).size)=(fun i=>(y i).size) from funext fun i=>(e i).equal]
  exact w0.dst.dry

#print axioms forwardMix
end
end HalitZiyaKARTALNative71.Duet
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

variable (b : Bench mode ι) (clock : ι→Nat)

def PreparedAt := Duet.Positive (m:=fun i=>(Cells) i (clock i))
  (fun i=>(Deck) i (clock i)) b (U)

theorem machine
    (d : Shell.Data b (U) (Q) (fun i=>(Cells) i (clock i)) (Sizes))
    (len : b.WordIn (U) (fun i=>Shared.count ((Q) i)))
    (Y : PreparedAt (F:=F) j low idx b clock) :
    DuetCode b (U) (fun i=>(Cells) i (clock i)) (Sizes) (fun i=>(Core) i (clock i)) := by
  have sl := (currentCount (mode:=mode) (F:=F) j low idx).small
  exact Duet.compile (q:=(Q)) (m:=fun i=>(Cells) i (clock i)) (fun i=>(Deck) i (clock i))
    d (fun _=>Nat.two_pow_pos _) len sl Duet.halfCode Y
    (fun i=>deckCore (Inv) (u (j i)) (large (j i)) (low i) (idx i) (clock i))

#print axioms machine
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

def clockBench (mode : Bool) := (liveBench (F:=F) j low idx mode).extend w clock
local notation "Exp" => clockBench (F:=F) j low idx clock mode

def timedBench (mode : Bool) := Shell.larger (clockBench (F:=F) j low idx clock mode) (N0)
local notation "Board" => timedBench (F:=F) j low idx clock mode

def Timed (mode : Bool) (time : ι→Nat) :=
  PreparedAt (F:=F) j low idx (timedBench (F:=F) j low idx time mode) time

theorem timeWidth (ht : ∀ i,clock i<(Homes) i) :
    (Exp).PolyWord (fun i=>(Cells) i (clock i)) := by
  have move := FreeReads.extend (Live) clock (t:=w)
  have data := (routing (F:=F) (mode:=mode) j low idx).extend move rfl
  have X : (Exp).PolyWord clock :=
    ⟨Can.second,(activeAxis (F:=F) (mode:=mode) j low idx).homes.small.mono fun i=>Nat.le_of_lt (ht i)⟩
  have r := data.clock X
  have size := data.size r
  have base := shellData (F:=F) (mode:=mode) j low idx (.wc 0)
  have out := (size.div data.label).div (base.plain.transfer move)
  refine out.congr ?_
  intro i
  rw [Nat.mul_div_cancel_left _ (data.pos i)]
  refine Eq.trans (Nat.mul_div_cancel_left _ (shortChart ((Q) i)).pos) ?_
  rfl

theorem timeData (ht : ∀ i,clock i<(Homes) i) :
    Shell.Data (Board) (U) (Q) (fun i=>(Cells) i (clock i)) (Sizes) := by
  have base := shellData (F:=F) (mode:=mode) j low idx (.wc 0)
  have move := FreeReads.extend (Live) clock (t:=w)
  have width := timeWidth (F:=F) (mode:=mode) j low idx clock ht
  have z : Shell.Data (Exp) (U) (Q) (fun i=>(Cells) i (clock i)) (Sizes) :=
    ⟨base.limit,base.y.transfer move,base.r.transfer move,base.count.transfer move,width,
      base.labels.transfer move,base.cnt,width.small,base.sn,base.width⟩
  exact z.enlarge (smallActive.reindex j)

theorem timedCore (ht : ∀ i, clock i<(Homes) i) (Y : Timed (F:=F) j low idx mode clock) :
    DuetCode (Board) (U) (fun i=>(Cells) i (clock i)) (Sizes) (fun i=>(Core) i (clock i)) := by
  have move := FreeReads.extend (Live) clock (t:=w)
  have len := (currentCount (F:=F) (mode:=mode) j low idx).transfer move
  have fit := smallActive.reindex j
  exact machine j low idx (Board) clock (timeData j low idx clock ht)
    ⟨PolyCan.weaken len.dry fit (.self _),len.small.trans fit⟩ Y

#print axioms timeWidth
#print axioms timeData
#print axioms timedCore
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

theorem timedCode (ht : ∀ i,clock i<(Homes) i) (Y : Timed (F:=F) j low idx mode clock) :
    Active.Code mode (N0) (U) (p liveTy w) (fun i=>((Input) i,clock i)) (fun i=>(Block) i (clock i)) := by
  have fee : Small (U) (fun i=>((Block) i (clock i)).fee) :=
    (Active.pieceFee (F:=F) j low idx).mono (fun i=>
      bandBill (Inv) (u (j i)) (large (j i)) (low i) (idx i) (clock i) (ht i))
  have e := timedCore (F:=F) (mode:=mode) j low idx clock ht Y
  exact Shell.ordinaryCode (fun i=>(Block) i (clock i)) (timeData (F:=F) (mode:=mode) j low idx clock ht)
    (fun _=>Nat.two_pow_pos _) (fun i=>(Core) i (clock i))
    (fun i=>bandRows (Inv) (u (j i)) (large (j i)) (low i) (idx i) (clock i))
    fee e.ptr e.rows

#print axioms timedCode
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

theorem timedBare (ht : ∀ i,clock i<(Homes) i) :
    Duet.Body (Bench0) (Budget) (fun i=>((Here) i).middle true) := by
  have d := (timeData (F:=F) (mode:=mode) j low idx clock ht).reindex
    (Subtype.val (p:=Filter))
  refine Duet.midBody (q:=fun i:(Job)=>(Q) i.val) (m:=fun i:(Job)=>(M) i.val)
    (fun i=>((Here) i).middle true) d (fun i=>Nat.pos_of_ne_zero i.property) ?_
  intro i
  exact Mid.plainRows ((V) i.val) ((Q) i.val) ((W) i.val) ((H) i.val)
    (idx i.val).val (low i.val) ((Rad) i.val) (homeList ((H) i.val)) ((G) i.val)
    (Nat.pos_of_ne_zero i.property)

theorem timedMidFee (ht : ∀ i,clock i<(Homes) i) (b : Bool) :
    Small (Budget) (fun i=>(((Here) i).middle b).fee) := by
  have d := (timeData (F:=F) (mode:=false) j low idx clock ht).reindex
    (Subtype.val (p:=Filter))
  refine (d.smallFull.add d.smallFull).mono ?_
  intro i
  exact Nat.le_of_eq (Mid.price (w:=(W) i.val) (g0:=(G) i.val) ((V) i.val) ((Q) i.val)
    ((H) i.val) (idx i.val).val (low i.val) ((Rad) i.val) (homeList ((H) i.val))
    b 0 (fun _=>0)).1

#print axioms timedBare
#print axioms timedMidFee
end
end Planner
end HalitZiyaKARTALNative71
end


section
namespace EntryClock.Instance.Mid
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid PhaseClock KeySpace KeySpace.Contact Shared Private
open Patch.Clock Patch.Clock.Record Chirp
set_option synthInstance.maxSize 512
set_option maxHeartbeats 710000
set_option maxRecDepth 3200

theorem fragmentWord (b r : Nat) :
    fragment b r =
    if r<Record.offset b then none else some (((r-Record.offset b)/2^(64*b))%2^b) := by
  simp only [fragment,Patch.Clock.Record.read,schema,Patch.unpack]

theorem reversePass {z : Nat} (a : 0<z) (l : Patch.Blocks)
    (fit : ∀ y,some y ∈ l → y<z) (i c : Nat)
    (e : i / z^c = Patch.code z l) :
    Patch.Pass z i c l (c+Patch.flags l) := by
  induction l generalizing c with
  | nil => exact .done _
  | cons x xs ih =>
    have rest : ∀ y,some y∈xs→y<z := fun y h=>fit y (List.mem_cons_of_mem _ h)
    cases x with
    | none => exact .ordinary (ih rest c e)
    | some x =>
      have small := fit x (List.mem_cons_self ..)
      rw [Patch.code] at e
      have see : Patch.digit z i c=x := by
        rw [Patch.digit,e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
      have tail := ih rest (c+1) (by
        rw [Nat.pow_succ,←Nat.div_div_eq_div_mul,e,Nat.add_mul_div_left _ _ a,Nat.div_eq_of_lt small,Nat.zero_add])
      rw [Patch.flags,show c+(Patch.flags xs+1)=c+1+Patch.flags xs by omega,←see]
      exact .marked tail

def address {q : Plan} (z : Deck q) := Patch.code (2^q.b) z.frags

theorem ownsAddress {q : Plan} (z : Deck q) : owns (address z) z=true := by
  apply authentic.mpr
  have p : ∀ y,some y ∈ z.frags → y<2^q.b := by
    intro y h
    obtain ⟨r,_,e⟩ := List.mem_map.mp h
    rw [fragmentWord] at e
    split at e
    · contradiction
    · rw [←Option.some.inj e];exact Nat.mod_lt _ (Nat.two_pow_pos _)
  simpa only [Nat.zero_add] using reversePass (Nat.two_pow_pos q.b) _ p (address z) 0
    (by rw [Nat.pow_zero,Nat.div_one];rfl)
#print axioms ownsAddress
end EntryClock.Instance.Mid
end


section
namespace EntryClock.Instance.Mid
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid PhaseClock KeySpace KeySpace.Contact Shared Private
open Patch.Clock Patch.Clock.Record Chirp
set_option synthInstance.maxSize 512
set_option maxHeartbeats 710000
set_option maxRecDepth 3200

open HalitZiyaKARTALNative71.Outer
theorem covered (h i : Nat) (lt : i<2^h) : i∈homeList h := by
  have all (p s : List Bool) : p.reverse++s ∈ leaves s p.length := by
    induction p generalizing s with
    | nil => simp [leaves]
    | cons b p ih =>
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
        leaves,List.mem_append]
      cases b
      · exact Or.inl (ih _)
      · exact Or.inr (ih _)
  have e := all (Raw.owner h i).reverse []
  rw [List.reverse_reverse,List.length_reverse,ownerLength,List.append_nil] at e
  exact List.mem_map.mpr ⟨_,e,ownerNumber h i lt⟩

theorem findAddress {q : Plan} (z : Deck q) (h : Nat) (cap : 64*h≤q.D)
    (many : q.threshold≤Patch.flags z.frags) :
    (homeList h).find? (fun i=>owns i z) =
    if address z<2^h then some (address z) else none := by
  cases e : (homeList h).find? (fun i=>owns i z) with
  | none =>
    have n := List.find?_eq_none.mp e
    exact (ite_eq_right (fun a=>n _ (covered _ _ a) (ownsAddress z))).symm
  | some i =>
    have seen := List.find?_some e
    have small := (homeLimits h).2 _ (List.mem_of_find?_eq_some e)
    have eq : address z=i := (authentic.mp seen).decode small (Nat.two_pow_pos _)
      (Patch.clock_capacity (Nat.le_refl _) cap q.pos) (by rw [cap_eq];exact many)
    rw [eq,ite_eq_left small]
#print axioms findAddress
end EntryClock.Instance.Mid
end


section
namespace EntryClock.Instance.Mid
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid PhaseClock KeySpace KeySpace.Contact Shared Private
open Patch.Clock Patch.Clock.Record Chirp
set_option synthInstance.maxSize 512
set_option maxHeartbeats 710000
set_option maxRecDepth 3200

def deckAtWord (q : Plan) (j : Nat) := fromRank q ((rankChart q).read j)

theorem deckWord (q : Plan) (j t : Nat) (lt : t<q.B) :
    (deckAtWord q j).data[t]'(by rw [Deck.size]; exact lt) = j/(R q)^t%R q := by
  simp only [deckAtWord,fromRank,List.getElem_map,List.getElem_finRange]
  exact HalitZiyaKARTALNative71.Duet.rankDigit q j t lt

def stats (q : Plan) (j k : Nat) : Nat × Nat :=
  let a := (deckAtWord q j).frags.drop (q.B-k)
  (Patch.flags a,Patch.code (2^q.b) a)

theorem statsStart (q : Plan) (j : Nat) : stats q j 0 = (0,0) := by
  have e : (deckAtWord q j).frags.length=q.B := by rw [Deck.frags,List.length_map,Deck.size]
  simp only [stats,Nat.sub_zero,←e,List.drop_length,Patch.flags,Patch.code]

theorem statsStep (q : Plan) (j k : Nat) (lt : k<q.B) :
    let y := j/(R q)^(q.B-(k+1))%R q
    let a := stats q j k
    stats q j (k+1) =
      if y<Y q then a
      else (a.1+1,((y-Y q)/2^(64*q.b))%2^q.b+2^q.b*a.2) := by
  intro y a
  have v : q.B-(k+1)<q.B := by omega
  have e : (deckAtWord q j).frags.length=q.B := by rw [Deck.frags,List.length_map,Deck.size]

  have t := List.drop_eq_getElem_cons (l:=(deckAtWord q j).frags) (i:=q.B-(k+1)) (by omega)
  rw [show q.B-(k+1)+1=q.B-k by omega] at t
  have u : (deckAtWord q j).frags[q.B-(k+1)]'(by omega) = fragment q.b y := by
    simp only [Deck.frags,List.getElem_map]
    exact congrArg (fragment q.b) (deckWord q j _ v)
  rw [u,fragmentWord] at t
  unfold stats
  dsimp only
  rw [t]
  by_cases h : y<Y q
  · rw [ite_eq_left h,ite_eq_left h];rfl
  · rw [ite_eq_right h,ite_eq_right h];rfl

theorem statsEnd (q : Plan) (j : Nat) :
    stats q j q.B = (Patch.flags (deckAtWord q j).frags,address (deckAtWord q j)) := by
  simp only [stats,Nat.sub_self,List.drop_zero,address]

#print axioms statsStart
#print axioms statsStep
#print axioms statsEnd
end EntryClock.Instance.Mid
end


section
namespace EntryClock.Instance.Mid
open Lean.Grind Lean.Grind.Semiring Graph Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid PhaseClock KeySpace KeySpace.Contact Shared Private
open Patch.Clock Patch.Clock.Record Chirp
set_option synthInstance.maxSize 512
set_option maxHeartbeats 710000
set_option maxRecDepth 3200

theorem statsBounds (q : Plan) (j k : Nat) (le : k≤q.B) :
    (stats q j k).1≤k ∧ (stats q j k).2 < (2^q.b)^k := by
  induction k with
  | zero=>rw [statsStart];exact ⟨Nat.le_refl _,Nat.zero_lt_one⟩
  | succ k ih=>
    have a := ih (Nat.le_of_succ_le le)
    rw [statsStep q j k le]
    split
    · exact ⟨Nat.le_succ_of_le a.1,Nat.lt_of_lt_of_le a.2
        (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.le_succ k))⟩
    · refine ⟨Nat.succ_le_succ a.1,?_⟩
      rw [Nat.pow_succ]
      dsimp only
      rw [Nat.add_comm,Nat.mul_comm (2^q.b) (stats q j k).2]
      exact Port.below a.2 (Nat.mod_lt _ (Nat.two_pow_pos _))

theorem statsRoom (q : Plan) (j k : Nat) (le : k≤q.B) :
    (stats q j k).1≤q.B ∧ (stats q j k).2 ≤ (R q)^q.B := by
  have a := statsBounds q j k le
  have h : 2^q.b≤R q := Nat.le_trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ (by decide : 0<256))) (Nat.le_add_right ..)
  exact ⟨Nat.le_trans a.1 le,Nat.le_of_lt (Nat.lt_of_lt_of_le a.2
    (Nat.le_trans (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right (hasRank q) le)))⟩
#print axioms statsRoom
end EntryClock.Instance.Mid
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

structure Meta (b : Bench mode ι) (q : ι→Plan) : Prop where
  blocks : b.PolyWord (fun i=>(q i).B)
  value : b.PolyWord (fun i=>(q i).b)
  ticks : b.PolyWord (fun i=>Shared.ticks (q i))
  r : b.PolyWord (fun i=>R (q i))
  y : b.PolyWord (fun i=>Y (q i))
  cap : Small b.size (fun i=>R (q i)^(q i).B)

theorem ofGeometry (d : ι→Shelf F.K) {h : ι→Nat} (a : Duet.Geometry d b h) :
    Meta b (fun i=>(d i).q) := by
  refine ⟨a.base.count,?_,(a.count.sub a.base.count).congr (fun i=>Nat.add_sub_cancel ..),
    a.base.r,a.base.y,a.base.width⟩
  refine ((a.base.y.logarithm a.base.y.small).div (.wc 256)).congr ?_
  intro i
  rw [Y,Record.offset,Nat.log2_two_pow,Nat.mul_div_cancel_left _ (by decide)]

namespace Meta
variable (a : Meta b q)
include a

theorem via (r : c.PolyReads b u) : Meta c (fun i=>q (u i)) :=
  ⟨draw r a.blocks,draw r a.value,draw r a.ticks,draw r a.r,draw r a.y,
    (a.cap.reindex u).trans r.size⟩
theorem power (Z : b.PolyWord t) (e : ∀i,t i≤256*(q i).b) :
    b.PolyWord (fun i=>2^t i) :=
  Z.pow2 (a.y.small.mono (fun i=>Nat.pow_le_pow_right (by decide) (e i)))

theorem radix : b.PolyWord (fun i=>2^(q i).b) := a.power a.value (fun _=>by omega)
theorem length : b.PolyWord (fun i=>2^(64*(q i).b)) :=
  a.power ((WordIn.wc 64).mul a.value) (fun _=>by omega)
theorem threshold : b.PolyWord (fun i=>(q i).threshold) := by
  have D : b.PolyWord (fun i=>(q i).D) :=
    (a.ticks.div (.wc 256)).congr fun _=>Nat.mul_div_cancel_left _ (by decide)
  exact ((D.sub (.wc 1)).div ((WordIn.wc 64).mul a.value)).add (.wc 1)

theorem rank (J : b.PolyWord j) (T : b.PolyWord t) (lt : ∀ i,t i<(q i).B) :
    b.PolyWord (fun i=>j i/R (q i)^t i%R (q i)) := by
  have lim : Small b.size (fun i=>R (q i)^t i) := a.cap.mono
    (fun i=>Nat.pow_le_pow_right (hasRank _) (Nat.le_of_lt (lt i)))
  have pow : b.PolyWord (fun i=>R (q i)^t i) :=
    ⟨Shell.power (.self _) a.r.dry (fun _=>hasRank _) T.dry T.small lim,lim⟩
  exact (J.div pow).residue a.r

#print axioms ofGeometry
#print axioms threshold
#print axioms rank
end Meta

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

namespace Meta
variable (a : Meta b q)
include a
theorem decoder (J : b.PolyWord j) :
    b.PolyWord (fun i=>Patch.flags (deckAtWord (q i) (j i)).frags) ∧
    b.PolyWord (fun i=>address (deckAtWord (q i) (j i))) := by
  let count i := (q i).B
  let data i := stats (q i) (j i)
  have d : b.Computes (p w w) (fun i=>data i (count i)) := by
    refine Bench.loop (t:=p w w) a.blocks data ?_ ?_
    · exact ((Can.wc 0).pair (Can.wc 0)).congr fun i=>(statsStart _ _).symm
    let c := b.climbs count (p w w) data
    have link : c.PolyReads b During.i := .climbs _ _ _
    have z := a.via link
    have K : c.PolyWord During.j := climbIndex (t:=p w w) a.blocks data
    have t := z.blocks.sub (K.add (.wc 1))
    have rank := z.rank (draw link J) t (fun i=>by
      change count i.i-(i.j+1)<count i.i
      have := i.hj;omega)
    have acc : c.Computes (p w w) (fun i=>data i.i i.j) := Can.second.snd
    have A : c.PolyWord (fun i=>(data i.i i.j).1) :=
      ⟨acc.fst,z.blocks.small.mono fun i=>(statsRoom _ _ _ (Nat.le_of_lt i.hj)).1⟩

    have C : c.PolyWord (fun i=>(data i.i i.j).2) :=
      ⟨acc.snd,z.cap.mono fun i=>(statsRoom _ _ _ (Nat.le_of_lt i.hj)).2⟩
    have val := (((rank.sub z.y).div z.length).residue z.radix).add (z.radix.mul C)
    refine (PolyCan.branch (rank.cmp z.y).dry (((A.add (.wc 1)).dry).pair val.dry) acc).congr ?_
    intro i
    exact Eq.trans (by split <;> simp only [ite_true,ite_false,Nat.one_ne_zero,data]) (statsStep (q i.i) (j i.i) i.j i.hj).symm
  have fin (i : ι) : data i (count i) =
      (Patch.flags (deckAtWord (q i) (j i)).frags,address (deckAtWord (q i) (j i))) := statsEnd _ _
  refine ⟨⟨(d.congr fin).fst,a.blocks.small.mono ?_⟩,⟨(d.congr fin).snd,a.cap.mono ?_⟩⟩
  · intro i
    have t := (statsRoom (q i) (j i) _ (Nat.le_refl _)).1
    rw [statsEnd] at t;exact t
  · intro i
    have t := (statsRoom (q i) (j i) _ (Nat.le_refl _)).2
    rw [statsEnd] at t;exact t
#print axioms decoder
end Meta

end
end HalitZiyaKARTALNative71.Gate
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock EntryClock.Ascent EntryClock.Instance.Copies EntryClock.Instance.Copies.Track
open EntryClock.EarlyWalsh Merge PaperCompact
namespace HalitZiyaKARTALNative71.Gate
variable [F : Venue] {ι κ : Type} {mode : Bool}
    {b : Bench mode ι} {c : Bench mode κ} {u : κ→ι}
    {t s m n : ι→Nat} {k : Nat}
set_option maxHeartbeats 780000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 512
noncomputable section

open Graph.Signed Graph.Signed.Stationary Graph.Signed.Stationary.Grid Instance Wrap Score

open Graph PaperCompact.Cross PhaseClock Shared KeySpace.Contact KeySpace

open EntryClock.Instance.Mid Patch.Clock Patch.Clock.Record
variable {q : ι→Plan} {j f : ι→Nat}

omit F in
theorem xorBits (x y n k : Nat) (lt : k<n) :
    let p := 2^(n-(k+1))
    (x/p%2+y/p%2)%2 + 2*((x/2^(n-k)) ^^^ (y/2^(n-k))) = (x/p) ^^^ (y/p) := by
  intro p
  rw [Pro8.CodedWalsh.xor_bit (x/p) (y/p)]
  rw [Nat.div_div_eq_div_mul x p 2,Nat.div_div_eq_div_mul y p 2]
  unfold p
  rw [←Nat.pow_succ,show (n-(k+1)).succ=n-k by omega]

theorem xorCode {x y S : ι→Nat}
    (n0 : b.WordIn S n) (small : Small S n) (room : Small b.size (fun i=>2^n i))
    (X : b.WordIn S x) (Y0 : b.WordIn S y)
    (hx : ∀i,x i<2^n i) (hy : ∀i,y i<2^n i) :
    b.WordIn S (fun i=>x i ^^^ y i) := by
  let val i k := (x i/2^(n i-k)) ^^^ (y i/2^(n i-k))
  have a : b.PolyMoves S w (fun i=>val i (n i)) := by
    refine Bench.loopPoly (t:=w) n0 small val ?_ ?_
    · exact (Can.wc 0).congr fun i=>by
        simp only [val,Nat.sub_zero,Nat.div_eq_of_lt (hx i),Nat.div_eq_of_lt (hy i),Nat.xor_zero]
    let c := b.climbs n w val
    have r : c.FreeReads b During.i := .climbs _ _ _

    have k := climbIndex (t:=w) n0 val
    have l := (n0.transfer r).sub (k.add (.wc 1))
    have p := l.twoPow (small.reindex During.i).sub
      ((room.reindex During.i).mono fun i=>Nat.pow_le_pow_right (by decide) (Nat.sub_le ..))
    have x0 := ((X.transfer r).div p).residue (.wc 2)
    have y0 := ((Y0.transfer r).div p).residue (.wc 2)
    have acc : c.WordIn (fun i=>S i.i) (fun i=>val i.i i.j) :=
      ⟨Can.second.snd,(room.reindex During.i).mono fun i=>Nat.le_of_lt
        (Nat.xor_lt_two_pow (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (hx _))
          (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (hy _)))⟩
    exact ((((x0.add y0).residue (.wc 2)).add ((WordIn.wc 2).mul acc)).dry).congr
      fun i=>xorBits _ _ _ _ i.hj
  exact ⟨a.congr (fun i=>by simp only [val,Nat.sub_self,Nat.pow_zero,Nat.div_one]),
    room.mono fun i=>Nat.le_of_lt (Nat.xor_lt_two_pow (hx i) (hy i))⟩
#print axioms xorCode

end
end HalitZiyaKARTALNative71.Gate
end
