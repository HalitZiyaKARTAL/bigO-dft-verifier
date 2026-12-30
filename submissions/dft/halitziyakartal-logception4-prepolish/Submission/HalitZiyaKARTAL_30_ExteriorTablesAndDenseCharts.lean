prelude
import Submission.HalitZiyaKARTAL_24_OccupiedProductsAndActiveHeights
import Submission.HalitZiyaKARTAL_26_GeometryAndRankTransfers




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
open Graph.Signed Graph.Signed.Stationary PaperCompact.Cross
open EntryClock.Instance.Copies EntryClock.Instance.Copies.Track Score Wrap
omit F in
theorem rangeShift (p₀ n : Nat) (f : Nat→Int) :
    (List.range' p₀ n).map f = (List.range' 0 n).map (fun i=>f (p₀+i)) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [List.range'_1_concat,List.range'_1_concat,List.map_append,List.map_append,ih,Nat.zero_add];rfl

def localSum (v : Instance F.K) (l : Nat→Bool) (h j : Nat) (p₀ : Path) (a : Control) :=
  Port.total (2^(h-p₀.length)) (fun t=>
    let i := Raw.number p₀*2^(h-p₀.length)+t
    lane j v.ceilingAt (v.lower l (j-1)) (v.massAt (a.2.2 i)) (a.2.1 i))

theorem loadEq (v : Instance F.K) (l : Nat→Bool) (h j : Nat) (p₀ : Path) (a : Control) :
    let n := 2^(h-p₀.length)
    let s := localSum v l h j p₀ a
    v.load l h j p₀ a = (s-n)+(n-s) := by
  intro n s
  let z := Raw.number p₀*n
  let f i := phase j v.ceilingAt (v.lower l (j-1)) (v.massAt (a.2.2 i)) (a.2.1 i)
  have act : (fun q=>v.scale l j q a) = f ∘ Raw.number := by
    funext q;cases j <;>rfl
  have eq : v.sub l h j p₀ a = ((List.range' 0 n).map (fun t=>f (z+t))).sum := by
    unfold Instance.sub
    rw [act,←List.map_map,traversal,rangeShift]
  have cast : (s:Int) = v.sub l h j p₀ a + (n:Int) := by
    rw [eq];exact sumCast _ _ (fun _=>lanePhase ..) _
  unfold Instance.load
  omega

variable {v : ι→Instance F.K} {l : ι→Nat→Bool} {h j x : ι→Nat} {p₀ : ι→Path}
theorem loadCode (a : Inputs b v l h j) (X : b.PolyWord x)
    (w₀ : b.PolyWord (fun i=>Raw.number (p₀ i))) (lim : ∀ i,(p₀ i).length≤h i)
    (N : b.PolyWord (fun i=>2^(h i-(p₀ i).length))) :
    b.PolyWord (fun i=>(v i).load (l i) (h i) (j i) (p₀ i)
       ((chart (v i) (h i) (n i)).read (x i))) := by
  let m i := 2^(h i-(p₀ i).length)
  let H i := 2^h i
  let c := b.scan m
  let I (d : During m) := Raw.number (p₀ d.i)*m d.i+d.j
  have lt (d:During m) : I d < H d.i := by
    have y := Port.below (Raw.named (p₀ d.i)).2 d.hj
    unfold m at y
    rw [←Nat.pow_add,Nat.add_sub_of_le (lim d.i)] at y
    exact y
  let u (d:During m) : During H := ⟨d.i,I d,lt d⟩
  have idx : c.PolyWord I := ((w₀.mul N).transfer (.scan b m)).add (scanIndex N)
  have link : c.PolyReads (b.scan H) u :=
    PolyReads.select (.scan b m) idx.dry
  have y := a.strip.source X
  have data := draw link y.2
  have page := draw link y.1
  have t := a.scan m
  have w := laneCode t.index t.peak t.lower (t.score data) page
  let src i := (chart (v i) (h i) (n i)).read (x i)
  have r : b.PolyWord (fun i=>localSum (v i) (l i) (h i) (j i) (p₀ i) (src i)) := by
    unfold localSum
    refine addAll N (w.congr ?_)
    intro d
    have eq : (src d.i).2 = unpackStrip (v d.i) (read (v d.i) (h d.i) (x d.i)) :=
      (decode (v d.i) (h d.i) (a.strip.positive d.i) (x d.i)).symm
    dsimp only
    rw [eq]
    rfl
  exact ((r.sub N).add (N.sub r)).congr fun _=>(loadEq ..).symm
#print axioms loadCode
end
end HalitZiyaKARTALNative71.Outer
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
open Graph.Signed Graph.Signed.Stationary PaperCompact.Cross
open EntryClock.Instance.Copies EntryClock.Instance.Copies.Track Score Wrap
open PaperCompact.LocalProduct
structure Mask (b : Bench mode ι) (q : ι→Codec Control) (f : ι→Control→Bool) : Prop where
  raw : b.PolyWord (fun i=>(q i).size)
  test : (b.scan (fun i=>(q i).size)).PolyWord
    (fun j=>(f j.i ((q j.i).read j.j)).toNat)
variable {q : ι→Codec Control} {f r : ι→Control→Bool}

theorem Mask.route (h : Mask b q f) : RouteCode b q f :=
  ⟨h.raw,(keeps h.raw (f:=fun i j=>f i ((q i).read j)) h.test).congr fun i=>
    congrArg wordList (mapFin (fun j=>f i ((q i).read j)) (q i).size).symm⟩

theorem Mask.read {u : κ→ι} {c : Bench mode κ} {x : κ→Nat}
    (h : Mask b q f) (link : c.PolyReads b u) (z : c.PolyWord x)
    (lt : ∀ j,x j<(q (u j)).size) :
    c.PolyWord (fun j=>(f (u j) ((q (u j)).read (x j))).toNat) :=
  draw (PolyReads.select (f:=fun j=>⟨u j,x j,lt j⟩) link z.dry) h.test

theorem Mask.pull {u : κ→ι} {c : Bench mode κ}
    (h : Mask b q f) (link : c.PolyReads b u) :
    Mask c (fun i=>q (u i)) (fun i=>f (u i)) :=
  ⟨draw link h.raw,h.read ((PolyReads.scan c _).next link)
    (scanIndex (draw link h.raw)) (fun i=>i.hj)⟩

theorem Mask.every (H : b.PolyWord (fun i=>(q i).size)) : Mask b q (fun _ _=>true) :=
  ⟨H,WordIn.wc 1⟩
theorem Mask.neg (h : Mask b q f) : Mask b q (fun i x=> !(f i x)) := ⟨h.raw,bn h.test⟩
theorem Mask.both (h : Mask b q f) (t : Mask b q r) :
    Mask b q (fun i x=>f i x && r i x) := ⟨h.raw,ba h.test t.test⟩
theorem Mask.either (h : Mask b q f) (t : Mask b q r) :
    Mask b q (fun i x=>f i x || r i x) := by
  have z := (h.neg.both t.neg).neg
  exact ⟨h.raw,z.test.congr (fun i=>by simp)⟩
theorem Mask.drop (h : Mask b q f) (t : Mask b q r) : Mask b q (fun i=>miss (f i) (r i)) :=
  h.both t.neg
theorem Mask.merge (h : Mask b q f) (t : Mask b q r) : Mask b q (fun i=>meet (f i) (r i)) :=
  h.both t

variable {v : ι→Instance F.K} {l : ι→Nat→Bool} {h j x : ι→Nat} {p₀ : ι→Path}
theorem gateCode (a : Inputs b v l h j)
    (N₀ : b.PolyWord (fun i=>(chart (v i) (h i) (n i)).size))
    (w₀ : b.PolyWord (fun i=>Raw.number (p₀ i))) (lim : ∀ i,(p₀ i).length≤h i)
    (N : b.PolyWord (fun i=>2^(h i-(p₀ i).length))) (D : b.PolyWord m) :
    Mask b (fun i=>chart (v i) (h i) (n i))
      (fun i=>gate ((v i).load (l i) (h i) (j i) (p₀ i)) (m i)) := by
  let t i := (chart (v i) (h i) (n i)).size
  let r := FreeReads.scan b t
  have A := loadCode (n:=fun z:During t=>n z.i) (p₀:=fun z=>p₀ z.i) (a.scan t)
    (scanIndex N₀) (w₀.transfer r) (fun i=>lim i.i) (N.transfer r)
  refine ⟨N₀,((WordIn.wc 1).sub (A.cmp (D.transfer r))).congr ?_⟩
  intro i
  have rule (p a : Nat) : 1-(if a<p then 1 else 0) = (decide (p≤a)).toNat := by
    by_cases t : p≤a
    · rw [decide_eq_true t,ite_eq_right (by omega)];rfl
    · rw [decide_eq_false t,ite_eq_left (by omega)];rfl
  exact rule _ _
#print axioms gateCode
#print axioms Mask.pull
end
end HalitZiyaKARTALNative71.Outer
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
open Graph.Signed Graph.Signed.Stationary PaperCompact.Cross
open EntryClock.Instance.Copies EntryClock.Instance.Copies.Track Score Wrap
theorem plain (lim : Small B b.size) (p₀ : ∀ i,0<m i) (sz : b.PolyWord m)
    (es : ι→Nat→List (Port.Edge F.K))
    (gen : PolyCan mode (fun j:During m=>B j.i) (b.scan m).size (b.scan m).tray
        edgesTy (b.scan m).env (fun j=>edges (es j.i j.j))) :
    RowsCode b B (fun i=>[⟨0,m i,es i,p₀ i,Nat.one_dvd _⟩]) := by
  have net : PolyCan mode B b.size b.tray edgeNet b.env
      (fun i=>Tape.tab (m i) (fun j=>edges (es i j))) :=
    PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges (es i j)) (up lim sz.dry) gen
      (sz.small.trans lim) sz.small
  exact Active.singleton (t:=rowTy) opcode (fun i=>⟨0,m i,es i,p₀ i,Nat.one_dvd _⟩)
    (((Can.wc 0).pair (Can.wc 1)).pair (((up lim sz.dry).wdiv (Can.wc 1)
      (sz.small.trans lim).div).pair net))

theorem noEdge : b.Computes edgesTy (fun _=>edges []) := by
  refine Active.listing (t:=edgeTy) edge (fun _=>[]) (Small.self _) (Can.wc 0)
    (Small.const b.size 0) (fun _=>rfl) ?_
  exact ⟨0,.inert _ _,0,0,fun j=>absurd j.hj (Nat.not_lt_zero _)⟩

theorem zeroCode (lim : Small B b.size) (sz : b.PolyWord m) (p₀ : ∀ i,0<m i) :
    RowsCode b B (fun i=>[⟨0,m i,fun _=>[],p₀ i,Nat.one_dvd _⟩]) :=
  plain lim p₀ sz (fun _ _=>[]) (up (b:=b.scan m) (lim.reindex During.i) noEdge)

theorem hitEdge (lim : Small B b.size) {ptr x : ι→Nat} {f : ι→Bool}
    (t : (ambient b B).WordIn b.size ptr) (d : b.PolyWord x)
    (a : b.PolyWord (fun i=>(f i).toNat)) :
    PolyCan mode B b.size b.tray edgesTy b.env
      (fun i=>edges [⟨ptr i,x i,if f i then 1 else 0,0⟩]) := by
  have z : b.Computes sc (fun i=>if f i then 1 else 0) := by
    refine (PolyCan.branch a.dry Can.zero Can.one).congr ?_
    intro i;cases f i <;>rfl
  exact Active.singleton (t:=edgeTy) edge (fun i=>⟨ptr i,x i,if f i then 1 else 0,0⟩)
    ((t.dry.pair (up lim d.dry)).pair ((Can.wc 0).pair (up lim z)))

variable {q : ι→Codec Control} {f r t : ι→Control→Bool}
    {X Y Z : ι→Type} (x : ∀ i, Codec (X i)) (y : ∀ i, Codec (Y i)) (z : ∀ i, Codec (Z i))
    (h : ∀ i,0<Route.size (q i) (f i)) (d : ∀ i,0<Route.size (q i) (r i))
local notation "A" => fun i=>Score.frame (x i) (y i) (z i) (retain (q i) (f i) (h i))
local notation "D" => fun i=>Score.frame (x i) (y i) (z i) (retain (q i) (r i) (d i))
theorem flag (dest : Mask b q r) (test : Mask b q t)
    (N : b.PolyWord n) (ok : ∀ i,n i<((D) i).size) :
    b.PolyWord (fun i=>(t i (((D) i).read (n i)).2.2.2).toNat) := by
  let a i := (retain (q i) (r i) (d i)).read (n i % Route.size (q i) (r i))
  have raw := dest.route.readRaw d (N.residue dest.route.size)
  have c := test.read (PolyReads.along b id) raw (fun i=>((q i).rank (a i)).isLt)
  refine c.congr ?_
  intro i
  have ht := (crossing (x i) (y i) (z i) (retain (q i) (r i) (d i))
    (retain (q i) (r i) (d i)) (n i) (ok i)).1
  change (t i ((q i).read ((q i).rank (a i)).val)).toNat = _
  have valid : (q i).ok (a i) := ((retain (q i) (r i) (d i)).valid _
    (Nat.mod_lt _ (d i))).1
  rw [(q i).read_rank _ valid,ht]
  rfl
#print axioms plain
#print axioms flag
end
end HalitZiyaKARTALNative71.Outer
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
open Graph.Signed Graph.Signed.Stationary PaperCompact.Cross
open EntryClock.Instance.Copies EntryClock.Instance.Copies.Track Score Wrap
variable {q : ι→Codec Control} {f r t : ι→Control→Bool}
    {X Y Z : ι→Type} (x : ∀ i, Codec (X i)) (y : ∀ i, Codec (Y i)) (z : ∀ i, Codec (Z i))
    (h : ∀ i,0<Route.size (q i) (f i)) (d : ∀ i,0<Route.size (q i) (r i))
local notation "A" => fun i=>Score.frame (x i) (y i) (z i) (retain (q i) (f i) (h i))
local notation "D" => fun i=>Score.frame (x i) (y i) (z i) (retain (q i) (r i) (d i))
theorem transfer (lim : Small B b.size) (ptr : (ambient b B).WordIn b.size n)
    (src : Mask b q f) (dest : Mask b q r) (test : Mask b q t)
    (copies : b.PolyWord (fun i=>(x i).size*((y i).size*(z i).size))) :
    RowsCode b B (fun i=>[⟨0,((D) i).size,fun j=>
      let e := ((D) i).read j
      [⟨n i,(((A) i).rank e).val,if t i e.2.2.2 then 1 else 0,0⟩],
      ((D) i).pos,Nat.one_dvd _⟩]) := by
  let m i := ((D) i).size
  have sz : b.PolyWord m :=
    (copies.mul dest.route.size).congr fun i=>by simp only [Nat.mul_assoc];rfl
  let c := b.scan m
  let link := PolyReads.scan b m
  let C (j:During m) := B j.i
  have pos : (ambient c C).WordIn c.size (fun j=>n j.i) :=
    ptr.transfer (.scan (ambient b B) m)
  let x₀ (j:During m) := x j.i
  let y₀ (j:During m) := y j.i
  let z₀ (j:During m) := z j.i
  have read := src.route.scan m
  have write := dest.route.scan m
  have rank := read.changeRank write x₀ y₀ z₀ (fun j=>h j.i) (fun j=>d j.i)
    (scanIndex sz) (fun j=>j.hj)
  have bit := flag x₀ y₀ z₀ (fun j=>d j.i) (dest.pull link) (test.pull link)
    (scanIndex sz) (fun j=>j.hj)
  exact plain lim (fun i=>((D) i).pos) sz
    (fun i j=>let e := ((D) i).read j
              [⟨n i,(((A) i).rank e).val,if t i e.2.2.2 then 1 else 0,0⟩])
    (hitEdge (b:=c) (lim.reindex During.i) pos rank bit)

open PhaseClock Shared KeySpace
variable {v : ι→Instance F.K} {l : ι→Plan} {H W E : ι→Nat}
local notation "Raw" => fun i=>chart (v i) (H i) (pool (l i))
local notation "All" => fun i=>Codec.bank (Twin.digits (W i) 17) (fun _=>Twin.blank (W i)) (Shared.ticks (l i))
local notation "Copies" => fun i=>E i*(Codec.size (shortChart (l i))*Codec.size ((All) i))
theorem transferCode (lim : Small B b.size) (pos : ∀ i,0<E i)
    (src : Mask b (Raw) f) (dest : Mask b (Raw) r) (test : Mask b (Raw) t)
    (copies : b.PolyWord (Copies)) :
    Routed b B (fun i=> (v i).maskMove (l i) (H i) (f i) (r i) (t i) (W i) (pos i)) := by
  constructor
  intro κ u p₀ ptr
  let c := b.along u
  let b₀ := PolyReads.along b u
  have s := src.pull b₀
  have a := dest.pull b₀
  have y := test.pull b₀
  have z := draw b₀ copies
  let live j := 0<Route.size ((Raw) (u j)) (r (u j))
  let cut j := 0<Route.size ((Raw) (u j)) (f (u j))
  have ll := lim.reindex u
  refine ⟨byPos ll a.route.size ?_ ?_, (Small.const _ 1).mono ?_⟩
  · let p (i:{j//live j}) := cut i.val
    let pr := restricted c live
    refine select (ll.reindex Subtype.val) (Decides.lt (.wc 0) (draw pr s.route.size)) ?_ ?_
    · let I := {i:{j//live j}//p i}
      let m : I→ι := fun i=>u i.val.val
      have fr := (restricted (c.onlyWhere live) p).next pr
      have b₁ := fr.next b₀
      have ptr₁ : (ambient ((c.onlyWhere live).onlyWhere p) (fun i=>B (m i))).WordIn
          ((c.onlyWhere live).onlyWhere p).size (fun i=>p₀ i.val.val) :=
        ptr.transfer (.along (ambient (b.along u) (fun i=>B (u i))) (fun i:I=>i.val.val))
      have ready := transfer (fun i:I=>labelCodec (pos (m i))) (fun i=>shortChart (l (m i)))
        (fun i=>(All) (m i)) (fun i=>i.property) (fun i=>i.val.property)
        (lim.reindex m) ptr₁ (src.pull b₁) (dest.pull b₁) (test.pull b₁) (draw b₁ copies)
      refine ready.congr ?_
      intro i
      dsimp only [maskMove,maskRow]
      erw [dite_eq_left i.val.property,dite_eq_left i.property]
      rfl
    · let I := {i:{j//live j}//¬p i}
      let m : I→ι := fun i=>u i.val.val
      let b₁ := (restricted (c.onlyWhere live) (fun j=>¬p j)).next pr
      have n := draw b₁ (z.mul a.route.size)
      have cap : ((c.onlyWhere live).onlyWhere (fun j=>¬p j)).PolyWord
          (fun i=>((v (m i)).maskChart (l (m i)) (H (m i)) (r (m i)) (W (m i))
            (pos (m i)) i.val.property).size) :=
        n.congr (fun i=>by simp only [Nat.mul_assoc];rfl)
      refine (zeroCode (lim.reindex m) cap (fun _=>Codec.pos _)).congr ?_
      intro i
      dsimp only [maskMove,maskRow]
      erw [dite_eq_left i.val.property,dite_eq_right i.property]
  · intro j h;erw [maskMove,dite_eq_right h]
  · intro j;unfold maskMove;split <;>simp
#print axioms transferCode
end
end HalitZiyaKARTALNative71.Outer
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
open Graph PaperCompact.LocalProduct PaperCompact.Cross
section
variable {X I : Type} {idx : X→I} {s : Ribbon.Meter F.K} {a d : Op F.K X}
    {m₀ n₀ r v u t z : Nat} {D : View F.K X m₀} {E : View F.K X n₀}

theorem valBound (x : Builder s D a r t) (h : r≤v) (g : t≤u) :
    (x.bound h g).val = x.val := by rcases x with ⟨x,p,q,r⟩;rfl

theorem valCast (x : Builder s D a r t) (e : a=d)
    (q : Builder s D a r t = Builder s D d r t) : (q.mp x).val=x.val := by subst d;rfl

theorem valRCast (x : RouteBuilder s D E a r t) (e : a=d)
    (q : RouteBuilder s D E a r t = RouteBuilder s D E d r t) (i : Nat) :
    ((q.mp x) i).val=(x i).val := by subst d;rfl

theorem valRoute (x : Builder s D a r t) (h : stable D) (i : Nat) :
    (x.routeOp h i).val = Ribbon.launch x.val i := by rcases x with ⟨x,p,q,r⟩;rfl
theorem valAdd (x : Builder s D a r t) (y : Builder s D d v u) (h : 0<m₀) :
    (x.add y h).val = together x.val y.val := by rcases x with ⟨x,p,q,r⟩;rcases y with ⟨y,q,p,s⟩;rfl
theorem valFit (x : RouteBuilder s D D a r t) (h : 0<m₀) :
    (x.fits h).val.rows = (x 0).val := by
  unfold RouteBuilder.fits
  generalize x 0 = y
  rcases y with ⟨rs,p,q,r⟩;rfl
theorem valThen {D₀ : View F.K X z} (x : RouteBuilder s D E a r t)
    (y : RouteBuilder s E D₀ d v u) (i : Nat) :
    ((x.thenOp y) i).val = concat (fun j=>(x j).val) (fun j=>(y j).val) i := by
  simp only [RouteBuilder.thenOp,concat,andElim2]
theorem valZero (e : emptyRead D) (t : zeros D) :
    (Builder.zero (s:=s) e t).val.rows =
      if p : 0<m₀ then [zeroRow p] else [] := by
  unfold Builder.zero
  by_cases h : 0<m₀
  · simp only [dite_eq_left h];erw [dite_eq_left h]
  · simp only [dite_eq_right h];erw [dite_eq_right h];rfl
variable (w₀ : Mesh s idx) (send : w₀.Sender)
local notation "G" => Mesh.grid w₀
variable {P Q T L R : Filter I}

def route (T P L : Filter I) (hp : Includes L T) (i : Nat) := (send T P L hp i).val

theorem through (hp : Includes L T) (hq : Includes R P)
    (ha : Builder s ((G) P) a u r) :
    (w₀.makeThrough send hp hq ha).val.rows =
    if 0<w₀.width T then
      concat (concat (route w₀ send T P L hp) (Ribbon.launch ha.val)) (route w₀ send P T R hq) 0
    else [] := by
  unfold Mesh.makeThrough
  split
  · rw [valBound,valCast,valFit]
    simp only [valThen,valRoute]
    · rfl
    · exact (Lean.Grind.Semiring.mul_assoc _ _ _).symm
  · rfl

local notation "C" => Masks.cut (Native.masks F.K idx)
theorem deep (hp : Includes L T) (hq : Includes L P)
    (ha : Builder s ((G) P) a u r) (hb : Builder s ((G) P) d v t) :
    (w₀.makeDeep send hp hq ha hb).val.rows =
    if 0<w₀.width T then
      concat (concat (concat (route w₀ send T P L hp) (Ribbon.launch ha.val))
        (Ribbon.launch hb.val)) (route w₀ send P T L hq) 0
    else [] := by
  unfold Mesh.makeDeep
  split
  · rw [valBound,valCast,valCast,valFit]
    · simp only [valThen,valRoute];rfl
    all_goals simp only [Lean.Grind.Semiring.mul_assoc]
  · rfl

theorem crossingRows (hp : Includes L T) (hq : Includes R Q)
    (ha : Builder s ((G) P) (freeze ((C) P) a) u r) (hb : Builder s ((G) Q) d v t) :
    (w₀.makeCross send hp hq ha hb).val.rows =
    if 0<w₀.width T then
      concat (concat (concat (concat (route w₀ send T P L hp) (Ribbon.launch ha.val))
        (route w₀ send P Q P (fun _ h=>h))) (Ribbon.launch hb.val)) (route w₀ send Q T R hq) 0
    else [] := by
  have f : (C) P * freeze ((C) P) a = freeze ((C) P) a := by
    rw [freeze,←Lean.Grind.Semiring.mul_assoc,←Lean.Grind.Semiring.mul_assoc,
      (Native.nested F.K idx P P (fun _ e=>e)).1]
  unfold Mesh.makeCross
  split
  · rw [valBound,valCast,valCast,valCast,valCast,valFit]
    · simp only [valThen,valRoute];rfl
    all_goals simp only [←Lean.Grind.Semiring.mul_assoc,freeze,(Native.nested F.K idx P P (fun _ e=>e)).1]
  · rfl
end
#print axioms through
#print axioms deep
#print axioms crossingRows
end
end HalitZiyaKARTALNative71.Outer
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
structure Board (K : Type) [Lean.Grind.CommRing K] where
  X : Type
  idx : X→Control
  meter : Ribbon.Meter K
  mesh : Mesh meter idx
  send : mesh.Sender
  q : Codec Control

abbrev Board.wid (a : Board F.K) (p₀ : Filter Control) := a.mesh.width p₀
abbrev Board.box (a : Board F.K) (p₀ : Filter Control) := Port.Box F.K a.meter.k (a.wid p₀) a.meter.g
abbrev Board.block (a : Board F.K) (p₀ : Filter Control) (A : Op F.K a.X) (c h : Nat) :=
  Builder a.meter (a.mesh.grid p₀) A c h
abbrev Board.cut (a : Board F.K) := (Native.masks F.K a.idx).cut
variable {a : ι→Board F.K}
local notation "Q" => fun i=>Board.q (a i)
structure Ready (b : Bench mode ι) (B : ι→Nat) (a : ι→Board F.K) : Prop where
  lim : Small B b.size
  width : ∀ {f : ι→Filter Control}, Mask b (fun i=>(a i).q) f → b.PolyWord (fun i=>(a i).wid (f i))
  shift : ∀ {f r t : ι→Filter Control}, Mask b (fun i=>(a i).q) f →
    Mask b (fun i=>(a i).q) r → Mask b (fun i=>(a i).q) t → ∀ (h : ∀ i,Includes (t i) (f i)),
    Routed b B (fun i=>route (a i).mesh (a i).send (f i) (r i) (t i) (h i))

structure Generated (b : Bench mode ι) (B : ι→Nat) (A : ∀ i,Port.Box F.K (k i) (m i) (g i)) : Prop where
  inert : ∀ i,¬0<m i → (A i).rows = []
  make : Small b.size (fun i=>(A i).fee) → Active.Code mode B b.size b.tray b.env A
variable {A C : ∀ i,Port.Box F.K (k i) (m i) (g i)}
theorem Generated.pair (lim : Small B b.size) (w₀ : b.PolyWord m)
    (x : Generated b B A) (y : Generated b B C) :
    Generated b B (fun i=>together (A i) (C i)) := by
  have e (i : ι) (h : ¬0<m i) : (together (A i) (C i)).rows=[] := by
    rw [together,Port.Box.mix,dite_eq_right h];rfl
  refine ⟨e,fun sm=>?_⟩
  have sa : Small b.size (fun i=>(A i).fee) := sm.mono fun i=>by
    by_cases h : 0<m i
    · rw [(togetherBill h _ _ 1 id).1];omega
    · rw [Port.Box.fee,x.inert i h];exact Nat.zero_le _
  have sc : Small b.size (fun i=>(C i).fee) := sm.mono fun i=>by
    by_cases h : 0<m i
    · rw [(togetherBill h _ _ 1 id).1];omega
    · rw [Port.Box.fee,y.inert i h];exact Nat.zero_le _
  let f := fun i:{j//0<m j}=>i.val
  refine byPos lim w₀ ?_ e
  exact Active.pair (A:=fun i=>A (f i)) (C:=fun i=>C (f i))
    (lim.reindex f) (fun i=>i.property) ((up lim w₀.dry).reindex f) ((x.make sa).reindex f)
    ((y.make sc).reindex f) (sm.reindex f)

theorem Routed.applyPos {r : ι→Nat→List Row}
    (x : Routed b B r) (lim : Small B b.size) (w₀ : b.PolyWord m)
    (e : ∀ i,(A i).rows = if 0<m i then r i 0 else []) :
    Generated b B A := by
  refine ⟨fun i h=>by rw [e,ite_eq_right h],fun _=>?_⟩
  refine byPos lim w₀ ?_ (fun i h=>by rw [e,ite_eq_right h])
  exact (x.start.reindex (fun i:{j//0<m j}=>i.val)).congr fun i=>
    congrArg sequence (by dsimp only;rw [e,ite_eq_left i.property])

variable {P R T L H : ι→Filter Control} {f d : ∀ i,Op F.K (a i).X}
    {u v t e : ι→Nat}
theorem Ready.through (z : Ready b B a) (p₀ : Mask b (Q) P) (tt : Mask b (Q) T)
    (ll : Mask b (Q) L) (rr : Mask b (Q) R) (hp : ∀ i,Includes (L i) (T i))
    (hq : ∀ i,Includes (R i) (P i)) (x : ∀ i,(a i).block (P i) (f i) (u i) (t i))
    (hx : RowsCode b B (fun i=>(x i).val.rows)) (sx : Small b.size u) :
    Generated b B (fun i=>((a i).mesh.makeThrough (a i).send (hp i) (hq i) (x i)).val) := by
  have l := z.lim
  have ax := launchReady (A:=fun i=>(x i).val) l hx
    (sx.mono (fun i=>(x i).property.2.1)) (z.width p₀)
  exact (((z.shift tt p₀ ll hp).join ax l).join (z.shift p₀ tt rr hq) l).applyPos
    l (z.width tt) (fun i=>Outer.through _ _ (hp i) (hq i) (x i))

theorem Ready.deep (z : Ready b B a) (p₀ : Mask b (Q) P) (tt : Mask b (Q) T)
    (ll : Mask b (Q) L) (hp : ∀ i,Includes (L i) (T i))
    (hq : ∀ i,Includes (L i) (P i)) (x : ∀ i,(a i).block (P i) (f i) (u i) (t i))
    (y : ∀ i,(a i).block (P i) (d i) (v i) (e i))
    (hx : RowsCode b B (fun i=>(x i).val.rows)) (sx : Small b.size u)
    (hy : RowsCode b B (fun i=>(y i).val.rows)) (sy : Small b.size v) :
    Generated b B (fun i=>((a i).mesh.makeDeep (a i).send (hp i) (hq i) (x i) (y i)).val) := by
  have l := z.lim
  have ax := launchReady (A:=fun i=>(x i).val) l hx
    (sx.mono (fun i=>(x i).property.2.1)) (z.width p₀)
  have ay := launchReady (A:=fun i=>(y i).val) l hy
    (sy.mono (fun i=>(y i).property.2.1)) (z.width p₀)
  exact ((((z.shift tt p₀ ll hp).join ax l).join ay l).join (z.shift p₀ tt ll hq) l).applyPos
    l (z.width tt) (fun i=>Outer.deep _ _ (hp i) (hq i) (x i) (y i))

theorem Ready.cross (z : Ready b B a) (p₀ : Mask b (Q) P) (q₀ : Mask b (Q) H)
    (tt : Mask b (Q) T) (ll : Mask b (Q) L) (rr : Mask b (Q) R)
    (hp : ∀ i,Includes (L i) (T i)) (hq : ∀ i,Includes (R i) (H i))
    (x : ∀ i,(a i).block (P i) (freeze ((a i).cut (P i)) (f i)) (u i) (t i))
    (y : ∀ i,(a i).block (H i) (d i) (v i) (e i))
    (hx : RowsCode b B (fun i=>(x i).val.rows)) (sx : Small b.size u)
    (hy : RowsCode b B (fun i=>(y i).val.rows)) (sy : Small b.size v) :
    Generated b B (fun i=>((a i).mesh.makeCross (a i).send (hp i) (hq i) (x i) (y i)).val) := by
  have l := z.lim
  have ax := launchReady (A:=fun i=>(x i).val) l hx
    (sx.mono (fun i=>(x i).property.2.1)) (z.width p₀)
  have ay := launchReady (A:=fun i=>(y i).val) l hy
    (sy.mono (fun i=>(y i).property.2.1)) (z.width q₀)
  have idp := z.shift p₀ q₀ p₀ (fun _ _ h=>h)
  exact (((((z.shift tt p₀ ll hp).join ax l).join idp l).join ay l).join (z.shift q₀ tt rr hq) l).applyPos
    l (z.width tt) (fun i=>Outer.crossingRows _ _ (hp i) (hq i) (x i) (y i))
#print axioms Ready.through
#print axioms Ready.deep
#print axioms Ready.cross
end
end HalitZiyaKARTALNative71.Outer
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
omit F in
theorem union {i j u : Filter Control} (e : Includes i u) (f : Includes j u) :
    Includes (fun k => i k || j k) u := by
  intro k g;exact (Bool.or_eq_true_iff.mp g).elim (e k) (f k)

section
variable (g₀ : Board F.K) {x y z : Control→Nat} {d : Nat}
local notation "C" => Board.cut g₀
local notation "G" => Board.block g₀
local notation "T" => gate x d
local notation "A" => gate y (mark d)
local notation "D" => gate z (mark d)
local notation "L" => branch x z d
local notation "R" => branch x y d
local notation "S" => shared x y z d
local notation "DL" => gate y (deeper d)
local notation "DR" => gate z (deeper d)
variable {U W e f : Op F.K g₀.X} {cL cR cA cB cX cY fL fR fA fB fX fY : Nat}
theorem levelRows (hd : 0<d) (sp : ∀ i, x i ≤ y i + z i)
    (left : (G) (DL) U cL fL)
    (right : (G) (DR) W cR fR)
    (ya : (G) (A) (freeze ((C) (A)) f) cA fA)
    (xb : (G) (D) (freeze ((C) (D)) e) cB fB)
    (yl : (G) (DL) (freeze ((C) (DL)) f) cX fX)
    (xr : (G) (DR) (freeze ((C) (DR)) e) cY fY)
    (rev : ∀ i,x i≤z i+y i)
    (lt : Includes (L) (T)) (rt : Includes (R) (T)) (st : Includes (S) (T))
    (sa : Includes (S) (A)) (sb : Includes (S) (D)) :
    (g₀.mesh.makeLevelbill g₀.send hd sp left right ya xb yl xr).val =
    together (together (together (together
      (g₀.mesh.makeDeep g₀.send lt (reaches sp) yl left).val
      (g₀.mesh.makeDeep g₀.send rt (reaches rev) xr right).val)
      (g₀.mesh.makeCross g₀.send (union lt st) (union (own hd rev) sb) ya xb).val)
      (g₀.mesh.makeCross g₀.send rt (union (own hd sp) sa) xb ya).val)
      (g₀.mesh.makeCross g₀.send st (own hd sp) xb ya).val := by
  unfold Mesh.makeLevelbill
  by_cases pos : 0<g₀.mesh.width (T)
  · erw [dite_eq_left pos]
    have lsum : (C) (fun i => (L) i || (S) i) = (C) (L)+(C) (S) := by
      apply cutSum;intro i h;simp only [branch,miss,Bool.and_eq_true,Bool.not_eq_true'] at h
      simp [LocalProduct.shared,meet,h.2]
    have rsum : (C) (fun i => (R) i || (S) i) = (C) (R)+(C) (S) := by
      apply cutSum;intro i h;simp only [branch,miss,Bool.and_eq_true,Bool.not_eq_true'] at h
      simp [LocalProduct.shared,meet,h.2]
    simp only [valBound,valAdd]
    rw [valCast,valCast,valCast]
    all_goals simp only [lsum,rsum]
  · erw [dite_eq_right pos]
    rw [together,Port.Box.mix,dite_eq_right pos]
    rfl
end
#print axioms levelRows
end
end HalitZiyaKARTALNative71.Outer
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
variable {a : ι→Board F.K} {x y z : ι→Control→Nat} {d : ι→Nat}
local notation "Q" => fun i=>Board.q (a i)
local notation "T" => fun i=> gate (x i) (d i)
local notation "A" => fun i=> gate (y i) (mark (d i))
local notation "D" => fun i=> gate (z i) (mark (d i))
local notation "L" => fun i=> branch (x i) (z i) (d i)
local notation "R" => fun i=> branch (x i) (y i) (d i)
local notation "S" => fun i=> shared (x i) (y i) (z i) (d i)
local notation "DL" => fun i=> gate (y i) (deeper (d i))
local notation "DR" => fun i=> gate (z i) (deeper (d i))
variable {U W e f : ∀ i,Op F.K (a i).X} {cL cR cA cB cX cY fL fR fA fB fX fY : ι→Nat}
theorem Ready.five (r : Ready b B a) (hd : ∀ i,0<d i) (sp : ∀ i j, x i j ≤ y i j + z i j)
    (left : ∀ i,(a i).block ((DL) i) (U i) (cL i) (fL i))
    (right : ∀ i,(a i).block ((DR) i) (W i) (cR i) (fR i))
    (ya : ∀ i,(a i).block ((A) i) (freeze ((a i).cut ((A) i)) (f i)) (cA i) (fA i))
    (xb : ∀ i,(a i).block ((D) i) (freeze ((a i).cut ((D) i)) (e i)) (cB i) (fB i))
    (yl : ∀ i,(a i).block ((DL) i) (freeze ((a i).cut ((DL) i)) (f i)) (cX i) (fX i))
    (xr : ∀ i,(a i).block ((DR) i) (freeze ((a i).cut ((DR) i)) (e i)) (cY i) (fY i))
    (t₀ : Mask b (Q) (T)) (a₀ : Mask b (Q) (A)) (d₀ : Mask b (Q) (D))
    (dl : Mask b (Q) (DL)) (dr : Mask b (Q) (DR))
    (cl : RowsCode b B (fun i=>(left i).val.rows)) (sl : Small b.size cL)
    (cr : RowsCode b B (fun i=>(right i).val.rows)) (sr : Small b.size cR)
    (ca : RowsCode b B (fun i=>(ya i).val.rows)) (sa : Small b.size cA)
    (cb : RowsCode b B (fun i=>(xb i).val.rows)) (sb : Small b.size cB)
    (cx : RowsCode b B (fun i=>(yl i).val.rows)) (sx : Small b.size cX)
    (cy : RowsCode b B (fun i=>(xr i).val.rows)) (sy : Small b.size cY) :
    Generated b B (fun i=>((a i).mesh.makeLevelbill (a i).send (hd i) (sp i)
      (left i) (right i) (ya i) (xb i) (yl i) (xr i)).val) := by
  have rev (i : ι) (j : Control) : x i j ≤ z i j + y i j := by rw [Nat.add_comm];exact sp i j
  have lt (i : ι) : Includes ((L) i) ((T) i) := fun _ h=>(Bool.and_eq_true_iff.mp h).1
  have rt (i : ι) : Includes ((R) i) ((T) i) := fun _ h=>(Bool.and_eq_true_iff.mp h).1
  have st (i : ι) : Includes ((S) i) ((T) i) := fun _ h=>(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  have u (i : ι) : Includes ((S) i) ((A) i) := fun _ h=>(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  have v (i : ι) : Includes ((S) i) ((D) i) := fun _ h=>(Bool.and_eq_true_iff.mp h).2
  have ml : Mask b (Q) (L) := t₀.drop d₀
  have mr : Mask b (Q) (R) := t₀.drop a₀
  have ms : Mask b (Q) (S) := (t₀.merge a₀).merge d₀
  have a1 := r.deep dl t₀ ml lt (fun i=>reaches (sp i)) yl left cx sx cl sl
  have a2 := r.deep dr t₀ mr rt (fun i=>reaches (rev i)) xr right cy sy cr sr
  have a3 := r.cross a₀ d₀ t₀ (ml.either ms) (mr.either ms)
    (fun i=>union (lt i) (st i)) (fun i=>union (own (hd i) (rev i)) (v i)) ya xb ca sa cb sb
  have a4 := r.cross d₀ a₀ t₀ mr (ml.either ms) rt
    (fun i=>union (own (hd i) (sp i)) (u i)) xb ya cb sb ca sa
  have a5 := r.cross d₀ a₀ t₀ ms ml st (fun i=>own (hd i) (sp i)) xb ya cb sb ca sa
  have h := r.lim
  have w₀ := r.width t₀
  have j := Generated.pair h w₀ (Generated.pair h w₀ (Generated.pair h w₀
    (Generated.pair h w₀ a1 a2) a3) a4) a5
  have eq := funext fun i=>levelRows (a i) (hd i) (sp i) (left i) (right i) (ya i)
    (xb i) (yl i) (xr i) (rev i) (lt i) (rt i) (st i) (u i) (v i)
  rw [eq]
  exact j
#print axioms Ready.five
end
end HalitZiyaKARTALNative71.Outer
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
structure Task (K : Type) [Lean.Grind.CommRing K] extends Board K where
  bank : LocalProduct.Bank (Native.masks K idx)
  scan : Nat
  child : Nat
  depth : Nat
  R : Nat
  sound : bank.Sound depth
  plans : mesh.PlansData bank R scan child depth
  hr : 0<R
structure Node (u : Task F.K) where
  p₀ : Path
  d : Nat
  j : Nat
  dep : p₀.length+j=u.depth
  room : 16^3*u.R^2*2^j ≤ d^3
  base : 484*2^j ≤ u.R*d^2
variable {u : Task F.K} (z : Node u)
abbrev Node.output := u.mesh.buildTail u.bank u.send u.sound u.plans u.hr z.p₀ z.d z.j z.dep z.room z.base
abbrev Node.rows := z.output.val.rows
abbrev Node.mask := gate (u.bank.load z.p₀) z.d
abbrev Node.cap := 22*u.wid z.mask+(u.scan+4+24)*u.mesh.volume u.bank z.p₀ z.d z.j
theorem Node.three : 3≤z.d := roomThree z.room u.hr
theorem Node.pos : 0<z.d := Nat.lt_of_lt_of_le (by decide) z.three
def Node.down (t : Bool) (m₀ : Nat) (eq : z.j=m₀+1) : Node u where
  p₀ := t::z.p₀
  d := deeper z.d
  j := m₀
  dep := by rw [List.length_cons,←z.dep,eq];omega
  room := by
    apply descend z.d _ _ z.pos
    rw [Nat.mul_comm 2 (2^m₀), ←Nat.pow_succ,Nat.succ_eq_add_one,←eq]
    exact z.room
  base := descendSquare z.pos (eq ▸ z.base)
def Node.cold (t : Bool) (m₀ : Nat) (eq : z.j=m₀+1) (low : z.d≤2^z.j)
    (v : Nat) (sel : v=mark z.d ∨ v=deeper z.d)
    (live : 0<u.wid (gate (u.bank.load (t::z.p₀)) v)) :=
  let r := show 16^3*u.R^2*2^(m₀+1) ≤ z.d^3 from eq ▸ z.room
  let b := show 484*2^(m₀+1) ≤ u.R*z.d^2 from eq ▸ z.base
  let s := show z.d≤2^(m₀+1) from eq ▸ low
  let rich := childDensity r s
  let many := childSize b s
  u.plans z.p₀ m₀ (by rw [←eq];exact z.dep) (childHeight rich many) rich many t z.d
    z.three s r b v sel live
def Node.frozen (t : Bool) (m₀ : Nat) (eq : z.j=m₀+1) (low : z.d≤2^z.j)
    (v : Nat) (sel : v=mark z.d ∨ v=deeper z.d) :
    let H := gate (u.bank.load (t::z.p₀)) v
    u.toBoard.block H (freeze (u.cut H) (u.bank.call ((!t)::z.p₀)))
      ((u.scan+4)*u.wid H) (u.child*u.wid H) :=
  let H := gate (u.bank.load (t::z.p₀)) v
  if h : 0<u.wid H then (z.cold t m₀ eq low v sel h).builder
  else Builder.blank (u.mesh.vacuous _) h
def Node.five (m₀ : Nat) (eq : z.j=m₀+1) (low : z.d≤2^z.j) :=
  u.mesh.makeLevelbill u.send z.pos (u.sound.triangle z.p₀ (by have := z.dep;omega))
    (z.down false m₀ eq).output (z.down true m₀ eq).output
    (z.frozen false m₀ eq low _ (.inl rfl)) (z.frozen true m₀ eq low _ (.inl rfl))
    (z.frozen false m₀ eq low _ (.inr rfl)) (z.frozen true m₀ eq low _ (.inr rfl))
def Node.zero := (Builder.zero (s:=u.meter) (u.mesh.vacuous z.mask) (u.mesh.zerosAt z.mask)).val
theorem valMpr {X : Type} {s : Ribbon.Meter F.K} {n₁ : Nat} {D : View F.K X n₁}
    {a a' : Op F.K X} {v r v' r' : Nat} (x : Builder s D a v r)
    (ha : a'=a) (hu : v'=v) (hr : r'=r) (q : Builder s D a' v' r' = Builder s D a v r) :
    (q.mpr x).val=x.val := by subst a' v' r';rfl

theorem valMp {X : Type} {s : Ribbon.Meter F.K} {n₁ : Nat} {D : View F.K X n₁}
    {a a' : Op F.K X} {v r v' r' : Nat} (x : Builder s D a v r)
    (ha : a'=a) (hu : v'=v) (hr : r'=r) (q : Builder s D a v r = Builder s D a' v' r') :
    (q.mp x).val=x.val := by subst a' v' r';rfl

theorem Node.bottom (eq : z.j=0) : z.output.val=z.zero := by
  rcases z with ⟨p₀,d,j,dep,r,c⟩
  change j=0 at eq;subst j
  unfold Node.output Mesh.buildTail
  dsimp only [Nat.recAux]
  erw [valMpr,valBound]
  all_goals first | rfl | rw [LocalProduct.Bank.run]
omit F in
theorem recHigh {P : Prop} {T : Type} (a : ¬P→T) (b : P→T) (c : Decidable P) (h : P) :
    Decidable.rec (motive:=fun _=>T) a b c = b h := by rw [Subsingleton.elim c (.isTrue h)]
omit F in
theorem recLow {P : Prop} {T : Type} (a : ¬P→T) (b : P→T) (c : Decidable P) (h : ¬P) :
    Decidable.rec (motive:=fun _=>T) a b c = a h := by rw [Subsingleton.elim c (.isFalse h)]

theorem Node.high (j : Nat) (eq : z.j=j+1) (h : 2^z.j < z.d) : z.output.val=z.zero := by
  rcases z with ⟨p₀,d,i,dep,r,c⟩
  change i=j+1 at eq;subst i
  unfold Node.output Mesh.buildTail
  dsimp only [Nat.recAux]
  rw [valMpr]
  case ha => rw [LocalProduct.Bank.run]
  case hu => rfl
  case hr => rfl
  rw [recHigh _ _ _ h]
  rw [valMpr,valBound]
  all_goals first | rfl | exact ite_eq_left h
theorem Node.live (j : Nat) (eq : z.j=j+1) (h : z.d≤2^z.j) : z.output.val=(z.five j eq h).val := by
  rcases z with ⟨p₀,d,i,dep,r,c⟩
  change i=j+1 at eq;subst i
  unfold Node.output Mesh.buildTail
  dsimp only [Nat.recAux]
  rw [valMpr]
  case ha => rw [LocalProduct.Bank.run]
  case hu => rfl
  case hr => rfl
  rw [recLow _ _ _ (Nat.not_lt.mpr h)]
  erw [valMpr,valMpr,valBound,valMp]
  all_goals first | rfl | simp only [ite_eq_right (Nat.not_lt.mpr h),Mesh.volume,LocalProduct.cost,
    localFee,Mesh.sizes]
#print axioms Node.five
#print axioms Node.live
end
end HalitZiyaKARTALNative71.Outer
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
variable {u : ι→Task F.K} {z : ∀ i,Node (u i)}
def ColdReady (b : Bench mode ι) (B : ι→Nat) (u : ι→Task F.K) :=
  ∀ (z : ∀ i,Node (u i)) (t : Bool) (j v : ι→Nat) (eq : ∀ i,(z i).j=j i+1)
    (low : ∀ i,(z i).d≤2^(z i).j) (sel : ∀ i,v i=mark (z i).d ∨ v i=deeper (z i).d)
    (live : ∀ i,0<(u i).wid (gate ((u i).bank.load (t::(z i).p₀)) (v i))),
    b.PolyWord (fun i=>Raw.number (z i).p₀) → b.PolyWord (fun i=>(z i).d) →
    b.PolyWord j → b.PolyWord (fun i=>2^j i) → b.PolyWord v →
    Mask b (fun i=>(u i).q) (fun i=>gate ((u i).bank.load (t::(z i).p₀)) (v i)) →
    RowsCode b B (fun i=>((z i).cold t (j i) (eq i) (low i) (v i) (sel i) (live i)).run.rows)
structure Access (b : Bench mode ι) (B : ι→Nat) (u : ι→Task F.K) : Prop where
  ready : Ready b B (fun i=>(u i).toBoard)
  height : b.PolyWord (fun i=>(u i).depth)
  leaves : b.PolyWord (fun i=>2^(u i).depth)
  scan : Small b.size (fun i=>(u i).scan)
  bound : ∃ V, Small b.size V ∧ ∀ i p₀,(u i).wid p₀ ≤ V i
  gates : ∀ {p₀ : ι→Path} {d : ι→Nat}, b.PolyWord (fun i=>Raw.number (p₀ i)) →
    (∀ i,(p₀ i).length≤(u i).depth) → b.PolyWord (fun i=>2^((u i).depth-(p₀ i).length)) →
    b.PolyWord d → Mask b (fun i=>(u i).q) (fun i=>gate ((u i).bank.load (p₀ i)) (d i))
  cold : ColdReady b B u
def Supply (b : Bench mode ι) (B : ι→Nat) (u : ι→Task F.K) :=
  ∀ {κ : Type} {c : Bench mode κ} {f : κ→ι}, c.PolyReads b f →
    c.size=(fun i=>b.size (f i)) → Access c (fun i=>B (f i)) (fun i=>u (f i))
theorem Supply.self (h : Supply b B u) : Access b B u := h (.along b id) rfl
theorem Supply.pull {c : Bench mode κ} {f : κ→ι} (h : Supply b B u)
    (link : c.PolyReads b f) (same : c.size=(fun i=>b.size (f i))) :
    Supply c (fun i=>B (f i)) (fun i=>u (f i)) := by
  intro μ a r l e
  exact h (l.next link) (by rw [e,same])
#print axioms Supply.pull
end
end HalitZiyaKARTALNative71.Outer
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
def physical {S : Type} (v : Instance F.K) (q : Plan) (low : Nat→Bool) (n : Nat)
    {ell w : Nat} (he : 0<ell) (p₀ : BankSlice S (Fin ell × Aux w (256*q.D) (delay q)))
    (origin : Nat → Space S) (g₀ : Nat)
    (hp : 0<v.b) (zero : ∀ l t, (origin l).1.2.2.1 t<2^v.bits)
    (c : F.K) (J : Nat) (rate : Nat → Nat)
    (f : Family v S) (scan child h : Nat)
    (plans : (v.physicalMesh q h p₀ origin g₀ c J rate hp zero he).PlansData (f.external q low h n)
      (Series.density n) scan child h) : Task F.K where
  X := Space S
  idx := fun i=>Graph.Signed.index (Prod.fst i)
  meter := Ribbon.Meter.mk c (2*g₀) g₀ J rate
  mesh := v.physicalMesh q h p₀ origin g₀ c J rate hp zero he
  send := fun a r t=>v.buildSend q h p₀ origin g₀ a r t he c hp zero J rate
  q := chart v h (pool q)
  bank := f.external q low h n
  scan := scan
  child := child
  depth := h
  R := Series.density n
  sound := f.sound q low h n
  plans := plans
  hr := Series.positive n
#print axioms physical
end
end HalitZiyaKARTALNative71.Outer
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
variable {u : ι→Task F.K} {z : ∀ i,Node (u i)}
theorem smallVol {u₀ : Task F.K} {V : Nat} (h : ∀ p₀,u₀.wid p₀≤V) (p₀ : Path) (d j : Nat) :
    u₀.mesh.volume u₀.bank p₀ d j + 8*V ≤ 2^j*(8*V) := by
  unfold Mesh.volume
  induction j generalizing p₀ d with
  | zero => simp [LocalProduct.cost]
  | succ j ih =>
    have cap : localFee (u₀.mesh.sizes u₀.bank) p₀ d ≤ 8*V := by
      have m (t : Bool) := h (gate (u₀.bank.load (t::p₀)) (mark d))
      have l (t : Bool) := h (gate (u₀.bank.load (t::p₀)) (deeper d))
      simp only [Board.wid] at m l
      simp only [localFee,Mesh.sizes]
      have := m true;have := m false;have := l true;have := l false
      omega
    have := ih (false::p₀) (deeper d)
    have := ih (true::p₀) (deeper d)
    rw [LocalProduct.cost,Nat.pow_succ,Nat.mul_comm (2^j) 2,Nat.mul_assoc]
    split <;>omega
theorem Access.cap (a : Access b B u) (z : ∀ i,Node (u i)) :
    Small b.size (fun i=>(z i).cap) := by
  obtain ⟨V,sv,h⟩ := a.bound
  have vol : Small b.size (fun i=>(u i).mesh.volume (u i).bank (z i).p₀ (z i).d (z i).j) :=
    (a.leaves.small.mul ((Small.const _ 8).mul sv)).mono fun i=>by
      have l : (z i).j≤(u i).depth := by have := (z i).dep;omega
      exact Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans (smallVol (h i) _ _ _) (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide : 0<2) l)))
  exact ((Small.const _ 22).mul (sv.mono (fun i=>h i (z i).mask))).add
    (((a.scan.add (Small.const _ 4)).add (Small.const _ 24)).mul vol)
theorem Access.zeros (a : Access b B u) (z : ∀ i,Node (u i))
    (mz : Mask b (fun i=>(u i).q) (fun i=>(z i).mask)) :
    RowsCode b B (fun i=>(z i).zero.rows) := by
  have width := a.ready.width mz
  let pos i := 0<(u i).wid (z i).mask
  refine byPos a.ready.lim width ?_ ?_
  · refine (zeroCode (a.ready.lim.reindex Subtype.val) (draw (restricted b pos) width)
      fun i=>i.property).congr ?_
    intro i
    apply congrArg sequence
    dsimp only [Node.zero]
    rw [valZero]
    erw [dite_eq_left i.property]
    rfl
  · intro i h
    rw [Node.zero,valZero]
    erw [dite_eq_right h]
theorem Supply.freeze (a : Supply b B u) (z : ∀ i,Node (u i)) (t : Bool) (j v : ι→Nat)
    (eq : ∀ i,(z i).j=j i+1) (low : ∀ i,(z i).d≤2^(z i).j)
    (sel : ∀ i,v i=mark (z i).d ∨ v i=deeper (z i).d)
    (P : b.PolyWord (fun i=>Raw.number (z i).p₀)) (D : b.PolyWord (fun i=>(z i).d))
    (J : b.PolyWord j) (H : b.PolyWord (fun i=>2^j i)) (V : b.PolyWord v)
    (M : Mask b (fun i=>(u i).q) (fun i=>gate ((u i).bank.load (t::(z i).p₀)) (v i))) :
    RowsCode b B (fun i=>((z i).frozen t (j i) (eq i) (low i) (v i) (sel i)).val.rows) := by
  have w₀ := a.self.ready.width M
  let pos i := 0<(u i).wid (gate ((u i).bank.load (t::(z i).p₀)) (v i))
  let r := restricted b pos
  have f := (a r rfl).cold (fun i=>z i.val) t (fun i=>j i.val) (fun i=>v i.val)
    (fun i=>eq i.val) (fun i=>low i.val) (fun i=>sel i.val) (fun i=>i.property)
    (draw r P) (draw r D) (draw r J) (draw r H) (draw r V) (M.pull r)
  refine byPos a.self.ready.lim w₀ (f.congr ?_) ?_
  · intro i
    dsimp only [Node.frozen]
    erw [dite_eq_left i.property]
    rfl
  · intro i h
    dsimp only [Node.frozen]
    erw [dite_eq_right h]
    rfl
#print axioms Access.cap
#print axioms Access.zeros
#print axioms Supply.freeze
end
end HalitZiyaKARTALNative71.Outer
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
variable {u : ι→Task F.K} {z : ∀ i,Node (u i)}
theorem Access.gate (a : Access b B u)
    (P : b.PolyWord (fun i=>Raw.number (z i).p₀)) (D : b.PolyWord (fun i=>(z i).d))
    (H : b.PolyWord (fun i=>2^(z i).j)) :
    Mask b (fun i=>(u i).q) (fun i=>(z i).mask) :=
  a.gates (p₀:=fun i=>(z i).p₀) P (fun i=>by have := (z i).dep;omega)
    (H.congr (fun i=>congrArg (2^·) (by have := (z i).dep;omega))) D
theorem markCode (h : b.PolyWord n) : b.PolyWord (fun i=>mark (n i)) :=
  (WordIn.wc 1).add ((h.sub (.wc 1)).div (.wc 6))
theorem deepCode (h : b.PolyWord n) : b.PolyWord (fun i=>deeper (n i)) :=
  (h.add (.wc 1)).sub (markCode h)

variable {j : ι→Nat}
theorem Supply.live (a : Supply b B u) (z : ∀ i,Node (u i)) (eq : ∀ i,(z i).j=j i+1)
    (low : ∀ i,(z i).d≤2^(z i).j)
    (P : b.PolyWord (fun i=>Raw.number (z i).p₀)) (D : b.PolyWord (fun i=>(z i).d))
    (J : b.PolyWord j) (H : b.PolyWord (fun i=>2^j i))
    (child : ∀ t,RowsCode b B (fun i=>((z i).down t (j i) (eq i)).rows)) :
    RowsCode b B (fun i=>(z i).rows) := by
  let c := a.self
  have M (t : Bool) {v : ι→Nat} (V : b.PolyWord v) :
      Mask b (fun i=>(u i).q) (fun i=>gate ((u i).bank.load (t::(z i).p₀)) (v i)) := by
    refine c.gates (p₀:=fun i=>t::(z i).p₀) ?_ ?_ ?_ V
    · exact (((WordIn.wc 2).mul P).add (.wc t.toNat)).congr (fun _=>rfl)
    · intro i;rw [List.length_cons];have := (z i).dep;have := eq i;omega
    · refine H.congr (fun i=>congrArg (2^·) ?_)
      rw [List.length_cons];have := (z i).dep;have := eq i;omega
  have T := c.gate (z:=z) P D ((H.mul (.wc 2)).congr fun i=>by rw [eq,Nat.pow_succ])
  have F₀ (t : Bool) := a.freeze z t _ _ eq low (fun _=>.inl rfl) P D J H (markCode D) (M t (markCode D))
  have F₁ (t : Bool) := a.freeze z t _ _ eq low (fun _=>.inr rfl) P D J H (deepCode D) (M t (deepCode D))
  have C (t : Bool) := c.cap (fun i=>(z i).down t (j i) (eq i))
  have S₀ (t : Bool) := (c.scan.add (Small.const _ 4)).mul (c.ready.width (M t (markCode D))).small
  have S₁ (t : Bool) := (c.scan.add (Small.const _ 4)).mul (c.ready.width (M t (deepCode D))).small
  have r := c.ready.five (x:=fun i=>(u i).bank.load (z i).p₀)
    (y:=fun i=>(u i).bank.load (false::(z i).p₀)) (z:=fun i=>(u i).bank.load (true::(z i).p₀))
    (d:=fun i=>(z i).d) (fun i=>(z i).pos)
    (fun i=>(u i).sound.triangle (z i).p₀ (by have := (z i).dep;have := eq i;omega))
    (fun i=>((z i).down false (j i) (eq i)).output)
    (fun i=>((z i).down true (j i) (eq i)).output)
    (fun i=>(z i).frozen false (j i) (eq i) (low i) _ (.inl rfl))
    (fun i=>(z i).frozen true (j i) (eq i) (low i) _ (.inl rfl))
    (fun i=>(z i).frozen false (j i) (eq i) (low i) _ (.inr rfl))
    (fun i=>(z i).frozen true (j i) (eq i) (low i) _ (.inr rfl))
    T (M false (markCode D)) (M true (markCode D)) (M false (deepCode D)) (M true (deepCode D))
    (child false) (C false) (child true) (C true)
    (F₀ false) (S₀ false) (F₀ true) (S₀ true) (F₁ false) (S₁ false) (F₁ true) (S₁ true)
  have code : Generated b B (fun i=>((z i).five (j i) (eq i) (low i)).val) := r
  have all : Generated b B (fun i=>(z i).output.val) := by
    rw [funext (fun i=>(z i).live (j i) (eq i) (low i))]
    exact code
  exact all.make ((c.cap z).mono fun i=>(z i).output.property.2.1)
#print axioms Supply.live
end
end HalitZiyaKARTALNative71.Outer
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
variable {u : ι→Task F.K} {z : ∀ i,Node (u i)}
theorem Supply.step (a : Supply b B u) (z : ∀ i,Node (u i)) {j : ι→Nat} (eq : ∀ i,(z i).j=j i+1)
    (P : b.PolyWord (fun i=>Raw.number (z i).p₀)) (D : b.PolyWord (fun i=>(z i).d))
    (J : b.PolyWord j) (H : b.PolyWord (fun i=>2^j i))
    (child : ∀ t,RowsCode b B (fun i=>((z i).down t (j i) (eq i)).rows)) :
    RowsCode b B (fun i=>(z i).rows) := by
  have N : b.PolyWord (fun i=>2^(z i).j) := (H.mul (.wc 2)).congr fun i=>by rw [eq,Nat.pow_succ]
  let test i := 2^(z i).j<(z i).d
  have zeros := a.self.zeros z (a.self.gate (z:=z) P D N)
  refine select a.self.ready.lim (Decides.lt N D) ?_ ?_
  · exact (zeros.reindex (fun i:{i//test i}=>i.val)).congr fun i=>by
      dsimp only [Node.rows]
      rw [(z i.val).high _ (eq i.val) i.property]
  · let r := restricted b (fun i=>¬test i)
    exact Supply.live (a.pull r rfl) (fun i=>z i.val) (fun i=>eq i.val)
      (fun i=>Nat.le_of_not_lt i.property) (draw r P) (draw r D) (draw r J) (draw r H)
      (fun t=>(child t).reindex Subtype.val)
omit F in
theorem ownerLength (d k : Nat) : (Raw.owner d k).length=d := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih => rw [Raw.owner,List.length_cons,ih]
omit F in
theorem ownerNumber (d k : Nat) (h : k<2^d) : Raw.number (Raw.owner d k)=k := by
  induction d generalizing k with
  | zero => simp only [Nat.pow_zero] at h;rw [Raw.owner,Raw.number];omega
  | succ d ih =>
    rw [Nat.pow_succ] at h
    rw [Raw.owner,Raw.number,ih _ (by omega)]
    by_cases c : k%2=1
    · rw [decide_eq_true c];simp;omega
    · rw [decide_eq_false c];simp;omega
def nextD (d : Nat) : Nat→Nat
  | 0 => d
  | n+1 => deeper (nextD d n)
theorem nextCode (D : b.PolyWord n) (M : b.PolyWord m) :
    b.PolyWord (fun i=>nextD (n i) (m i)) := by
  have le (d k : Nat) : nextD d k ≤ d := by
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih => rw [nextD,deeper,LocalProduct.mark];omega
  refine ⟨Bench.loop (t:=w) M (fun i=>nextD (n i)) D.dry ?_,D.small.mono (fun i=>le _ _)⟩
  have a : (b.climbs m w (fun i=>nextD (n i))).PolyWord (fun i=>nextD (n i.i) i.j) :=
    ⟨PolyMoves.token _ _ _ _,(D.small.reindex During.i).mono fun i=>le _ _⟩
  exact (deepCode a).dry
structure Top (u : Task F.K) where
  d : Nat
  room : 16^3*u.R^2*2^u.depth ≤ d^3
  base : 484*2^u.depth ≤ u.R*d^2
variable {t : Task F.K} (r : Top t)
theorem Top.safe (j m₀ : Nat) (h : m₀+j=t.depth) :
    16^3*t.R^2*2^j ≤ (nextD r.d m₀)^3 ∧ 484*2^j ≤ t.R*(nextD r.d m₀)^2 := by
  induction m₀ generalizing j with
  | zero => rw [Nat.zero_add] at h;subst j;exact ⟨r.room,r.base⟩
  | succ m ih =>
    have e := ih (j+1) (by omega)
    have pos : 0<nextD r.d m := Nat.lt_of_lt_of_le (by decide) (roomThree e.1 t.hr)
    rw [nextD]
    refine ⟨?_,descendSquare pos e.2⟩
    apply descend _ _ _ pos
    rw [Nat.mul_comm 2 (2^j),←Nat.pow_succ];exact e.1
def Top.node (j : Nat) (hj : j≤t.depth) (k : Nat) : Node t where
  p₀ := Raw.owner (t.depth-j) k
  j := j
  d := nextD r.d (t.depth-j)
  dep := by rw [ownerLength];omega
  room := (r.safe j (t.depth-j) (by omega)).1
  base := (r.safe j (t.depth-j) (by omega)).2
def Top.layer (j k : Nat) : List Row :=
  if h : j≤t.depth then (r.node j h k).rows else []
theorem Top.lower (j k : Nat) (h : j+1≤t.depth) (x : Bool) :
    r.layer j (2*k+x.toNat) = ((r.node (j+1) h k).down x j rfl).rows := by
  rw [Top.layer,dite_eq_left (by omega)]
  apply congrArg Node.rows
  have a : t.depth-j=t.depth-(j+1)+1 := by omega
  have c : decide ((2*k+x.toNat)%2=1)=x := by cases x <;> simp <;> omega
  have e : (2*k+x.toNat)/2=k := by cases x <;> simp <;>omega
  simp only [Top.node,Node.down,a,Raw.owner,c,e,nextD]
#print axioms Supply.step
#print axioms Top.lower
end
end HalitZiyaKARTALNative71.Outer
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
variable {u : ι→Task F.K} {z : ∀ i,Node (u i)}
def shelfTy := Ty.a (.a rowTy)
def shelf {t : Task F.K} (r : Top t) (j : Nat) : shelfTy.Cell :=
  Tape.tab (2^(t.depth-j)) (fun k=>sequence (r.layer j k))
abbrev ShelfCode (b : Bench mode ι) (B : ι→Nat) (u : ι→Task F.K) (r : ∀ i,Top (u i)) (j : ι→Nat) :=
  PolyCan mode B b.size b.tray shelfTy b.env (fun i=>shelf (r i) (j i))
variable {r : ∀ i,Top (u i)} {j : ι→Nat}
theorem Supply.fan (a : Supply b B u) (J : b.PolyWord j) :
    b.PolyWord (fun i=>2^((u i).depth-j i)) := by
  have e := a.self.height.sub J
  exact e.twoPow e.small (a.self.leaves.small.mono fun _=>Nat.pow_le_pow_right
    (by decide : 0<2) (Nat.sub_le _ _))
theorem Supply.bottom (a : Supply b B u) (r : ∀ i,Top (u i))
    (D : b.PolyWord (fun i=>(r i).d)) : ShelfCode b B u r (fun _=>0) := by
  let sz i := 2^((u i).depth-0)
  have H := a.fan (.wc 0)
  have l := a.self.ready.lim
  refine PolyCan.tab (t:=.a rowTy) (v:=fun i k=>sequence ((r i).layer 0 k))
    (up l H.dry) ?_ (H.small.trans l) H.small
  let link := PolyReads.scan b sz
  have s := a link rfl
  let y (i : During sz) := (r i.i).node 0 (Nat.zero_le _) i.j
  have P : (b.scan sz).PolyWord (fun i=>Raw.number (y i).p₀) :=
    (scanIndex H).congr fun i=>(ownerNumber _ _ i.hj).symm
  have d := nextCode (draw link D) (draw link (a.self.height.sub (.wc 0)))
  refine (s.zeros y (s.gate (z:=y) P d (.wc 1))).congr ?_
  intro i
  dsimp only [Top.layer]
  erw [dite_eq_left (Nat.zero_le _)]
  rw [Node.rows,Node.bottom _ rfl]
theorem Supply.advance (a : Supply b B u) (r : ∀ i,Top (u i))
    (D : b.PolyWord (fun i=>(r i).d)) (J : b.PolyWord j) (lt : ∀ i,j i<(u i).depth)
    (prev : ShelfCode b B u r j) : ShelfCode b B u r (fun i=>j i+1) := by
  have h := a.self.height
  have n := h.sub (J.add (.wc 1))
  have H := a.fan (J.add (.wc 1))
  have l := a.self.ready.lim
  have A := J.twoPow J.small (a.self.leaves.small.mono fun i=>Nat.pow_le_pow_right
    (by decide : 0<2) (Nat.le_of_lt (lt i)))
  refine PolyCan.tab (t:=.a rowTy) (v:=fun i k=>sequence ((r i).layer (j i+1) k))
    (up l H.dry) ?_ (H.small.trans l) H.small
  let sz i := 2^((u i).depth-(j i+1))
  let link := PolyReads.scan b sz
  let y (i : During sz) := (r i.i).node (j i.i+1) (lt i.i) i.j
  have P : (b.scan sz).PolyWord (fun i=>Raw.number (y i).p₀) :=
    (scanIndex H).congr fun i=>(ownerNumber _ _ i.hj).symm
  have d := nextCode (draw link D) (draw link n)
  have get (t : Bool) : RowsCode (b.scan sz) (fun i=>B i.i)
      (fun i=>((y i).down t (j i.i) rfl).rows) := by
    let idx (i : During sz) := 2*i.j+t.toNat
    have bound (i : During sz) : idx i < 2^((u i.i).depth-j i.i) := by
      have e : (u i.i).depth-j i.i = (u i.i).depth-(j i.i+1)+1 := by have := lt i.i;omega
      have u₀ : i.j<2^((u i.i).depth-(j i.i+1)) := i.hj
      rw [e,Nat.pow_succ];unfold idx;cases t <;>simp <;>omega
    have g : (b.scan sz).PolyWord idx := ((WordIn.wc 2).mul (scanIndex H)).add (.wc t.toNat)
    have grab : ShelfCode (b.scan sz) (fun i=>B i.i) (fun i=>u i.i) (fun i=>r i.i)
        (fun i=>j i.i) :=
      Can.pipe Can.first (prev.reindex During.i)
    refine (Can.pick (t:=.a rowTy) (graded:=true) (k:=idx)
      (n:=fun i=>2^((u i.i).depth-j i.i)) (fun i k=>sequence ((r i.i).layer (j i.i) k))
      grab (up (l.reindex During.i) g.dry) bound).congr ?_
    intro i
    exact congrArg sequence ((r i.i).lower (j i.i) i.j (lt i.i) t)
  refine (Supply.step (a.pull link rfl) y (fun _=>rfl) P d (draw link J) (draw link A) get).congr ?_
  intro i
  dsimp only [Top.layer]
  erw [dite_eq_left (lt i.i : j i.i+1≤_)]
#print axioms Supply.bottom
#print axioms Supply.advance
end
end HalitZiyaKARTALNative71.Outer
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
variable {u : ι→Task F.K} {z : ∀ i,Node (u i)}
variable {t : Task F.K} (top : Top t)
def Top.root : Node t := ⟨[],top.d,t.depth,Nat.zero_add _,top.room,top.base⟩
theorem Top.last : top.layer t.depth 0 = top.root.rows := by
  rw [Top.layer,dite_eq_left (Nat.le_refl _)]
  apply congrArg Node.rows
  simp only [Top.root,Top.node,Nat.sub_self,Raw.owner,nextD]
theorem Supply.table (a : Supply b B u) (r : ∀ i,Top (u i))
    (D : b.PolyWord (fun i=>(r i).d)) : ShelfCode b B u r (fun i=>(u i).depth) := by
  let n i := (u i).depth
  let x i := shelf (r i)
  have h := a.self.height
  have l := a.self.ready.lim
  refine PolyCan.loop (t:=shelfTy) (v:=x) (up l h.dry) (a.bottom r D)
    ?_ (h.small.trans l) h.small
  let link := PolyReads.climbs (t:=shelfTy) b n x
  exact Supply.advance (b:=b.climbs n shelfTy x) (u:=fun i=>u i.i) (B:=fun i=>B i.i) (a.pull link rfl) (fun i=>r i.i) (draw link D)
    (climbIndex (t:=shelfTy) h x) (fun i=>i.hj) (Can.snd Can.second)
theorem Supply.tail (a : Supply b B u) (r : ∀ i,Top (u i))
    (D : b.PolyWord (fun i=>(r i).d)) : RowsCode b B (fun i=>(r i).root.rows) := by
  refine (Can.pick (graded:=true) (t:=.a rowTy) (n:=fun i=>2^((u i).depth-(u i).depth))
    (fun i k=>sequence ((r i).layer (u i).depth k)) (a.table r D) (Can.wc 0)
    (fun _=>Nat.pow_pos (by decide))).congr ?_
  intro i
  exact congrArg sequence (r i).last
abbrev Top.full := top.root.mask
abbrev Top.through := t.mesh.makeThrough t.send (T:=fun _=>true) (L:=top.full) (R:=top.full)
  (fun _ _=>rfl) (fun _ h=>h) top.root.output
theorem Supply.root (a : Supply b B u) (r : ∀ i,Top (u i))
    (D : b.PolyWord (fun i=>(r i).d)) :
    RowsCode b B (fun i=>(r i).through.val.rows) := by
  have c := a.self
  have f := c.gate (z:=fun i=>(r i).root) (.wc 0) D c.leaves
  have t₀ := Mask.every (q:=fun i=>(u i).q) f.raw
  have out := c.ready.through f t₀ f f (fun _ _ _=>rfl) (fun _ _ h=>h)
    (fun i=>(r i).root.output) (a.tail r D) (c.cap _)
  refine out.make ?_
  exact ((c.cap _).add ((Small.const _ 2).mul
    ((c.ready.width t₀).small.add (c.ready.width f).small))).mono
    (fun i=>(r i).through.property.2.1)

theorem Top.shape (xs : List Control) (copies V : Nat)
    (width : ∀ v,t.wid v≤copies*(xs.filter v).length) (cap : copies*xs.length≤V)
    (grades : t.bank.Grades xs t.R t.depth) :
    (t.mesh.buildRoot t.bank t.send xs copies width cap t.sound t.plans grades top.room
      t.hr top.base).val.val=top.through.val := by
  unfold Mesh.buildRoot
  dsimp only
  erw [valBound,valMp,valMp,valMp]
  all_goals try first | rfl | simp only [Nat.add_mul]
  case ha =>
    have req : 2*2^t.depth ≤ top.d^3 := Nat.le_trans (Nat.mul_le_mul_right _
      (show 2 ≤ 16^3*t.R^2 from Nat.le_trans (show 2 ≤ 16^3*1 by decide)
        (Nat.mul_le_mul_left _ (Nat.pow_pos t.hr)))) top.room
    let C := (Native.masks F.K t.idx).cut top.full
    have idem : C*C=C := (Native.nested F.K t.idx top.full top.full (fun _ h=>h)).1
    rw [LocalProduct.Bank.correct (p:=[]) t.sound (Native.nested F.K t.idx) (Nat.zero_add _)
      (show 0<top.d from top.root.pos) req]
    change C*t.bank.call []*C=C*(C*t.bank.call []*C)*C
    rw [←Lean.Grind.Semiring.mul_assoc,←Lean.Grind.Semiring.mul_assoc,idem,
      Lean.Grind.Semiring.mul_assoc _ C C,idem]
  case h =>
    have bound (v : Filter Control) : t.mesh.width v ≤ V :=
      Nat.le_trans (width v) (Nat.le_trans (Nat.mul_le_mul_left copies (List.length_filter_le _ _)) cap)
    have small := (t.mesh.buildRoot t.bank t.send xs copies width cap t.sound t.plans grades
      top.room t.hr top.base).property
    have := bound (fun _=>true)
    have := bound (gate (t.bank.load []) top.d)
    omega
  case g => exact Nat.le_refl _
#print axioms Supply.root
#print axioms Top.shape
end
end HalitZiyaKARTALNative71.Outer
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
theorem layoutMove {c : Bench mode κ} {f : κ→ι}
    (link : c.PolyReads b f) (same : c.size=(fun i=>b.size (f i))) (l : Layout b b.size n m) :
    Layout c c.size (fun i=>n (f i)) (fun i=>m (f i)) := by
  have s {x : ι→Nat} (a : Small b.size x) : Small c.size (fun i=>x (f i)) :=
    same.symm ▸ a.reindex f
  exact ⟨draw link l.count,s l.fast,⟨draw link l.unit.raw,s l.unit.fast,s l.unit.room⟩,s l.all⟩
theorem inputMove {c : Bench mode κ} {f : κ→ι}
    (link : c.PolyReads b f) (same : c.size=(fun i=>b.size (f i))) (a : Inputs b v low h n) :
    Inputs c (fun i=>v (f i)) (fun i=>low (f i)) (fun i=>h (f i)) (fun i=>n (f i)) :=
  ⟨draw link a.index,⟨fun i=>a.strip.positive (f i),layoutMove link same a.strip.page,
    layoutMove link same a.strip.reg⟩,layoutMove link same a.pages,layoutMove link same a.guard,
    a.tree.pull link,draw link a.stamp,draw link a.lower,draw link a.radius⟩
omit F in
theorem below (q : Codec Control) (f : Filter Control) : Route.size q f ≤ q.size := by
  unfold Route.size indices
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)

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
theorem physicalAccess (lim : Small B b.size) (a : Inputs b v low h n) (H : b.PolyWord h)
    (raw : b.PolyWord (fun i=>((AL) i).size)) (scale : b.PolyWord (Span))
    (sc : Small b.size scan) (cold : ColdReady b B (Jobs)) :
    Access b B (Jobs) := by
  have r : Ready b B (fun i=>((Jobs) i).toBoard) := by
    refine ⟨lim,?_,?_⟩
    · intro t M
      exact (scale.mul M.route.size).congr (fun i=>by
        change ((Span) i)*Route.size ((AL) i) (t i) = (v i).maskedWidth (q i) (h i) (W i) (e i) (t i)
        simp only [maskedWidth,Nat.mul_assoc];rfl)
    · intro t p₀ l x y z _
      exact transferCode (v:=v) (l:=q) (W:=W) (H:=h) lim he x y z scale
  refine ⟨r,H,a.strip.page.count,sc,?_,?_,cold⟩
  · refine ⟨_,(scale.mul raw).small,?_⟩
    intro i t
    change (v i).maskedWidth (q i) (h i) (W i) (e i) t ≤ (Span) i*((AL) i).size
    simp only [maskedWidth,Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (below _ _)))
  · intro p₀ d P e₀ N D
    exact gateCode (p₀:=p₀) (n:=fun i=>pool (q i)) a raw P e₀ N D
#print axioms physicalAccess
end
end HalitZiyaKARTALNative71.Outer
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

section
omit F
variable {X : Type} (q : Codec X) (z : X) {H N : Nat} (a : Block H N)
def part (u : Nat→X) (h : Nat) := ((Codec.bank q z h).rank u).val
theorem part_lt (u : Nat→X) (h : Nat) : part q z u h < q.size^h :=
  Nat.lt_of_lt_of_eq ((Codec.bank q z h).rank u).isLt (Codec.bank_size ..)

theorem equalIn (u v : Nat→X) (h : Nat) (eq : ∀ i,i<h→u i=v i) :
    part q z u h=part q z v h := by
  induction h generalizing u v with
  | zero => rfl
  | succ h ih =>
    change part q z (Codec.tail u) h*q.size+(q.rank (u 0)).val =
      part q z (Codec.tail v) h*q.size+(q.rank (v 0)).val
    rw [eq 0 (Nat.succ_pos _),ih (Codec.tail u) (Codec.tail v) (fun i hi=>eq (i+1) (Nat.succ_lt_succ hi))]

theorem cut (u : Nat→X) (j h : Nat) (ok : j≤h) :
    part q z u h = part q z (fun i=>u (j+i)) (h-j)*q.size^j + part q z u j := by
  induction j generalizing u h with
  | zero=>simp [show part q z u 0=0 from rfl]
  | succ j ih=>
    cases h with
    | zero=>omega
    | succ h=>
      change part q z (Codec.tail u) h*q.size+(q.rank (u 0)).val =
        _+ (part q z (Codec.tail u) j*q.size+(q.rank (u 0)).val)
      rw [ih _ _ (Nat.le_of_succ_le_succ ok),Nat.add_mul,Nat.add_assoc,Nat.mul_assoc,
        Nat.pow_succ,Nat.succ_sub_succ_eq_sub]
      simp only [Codec.tail,Nat.succ_add]

theorem unpack (u : Nat→X) :
    let t := fun i=>u (a.start+N+i)
    let a₀ := part q z u a.start
    let a₁ := part q z (a.take z u) N
    let a₂ := part q z t (H-(a.start+N))
    part q z u H = (a₂*q.size^N+a₁)*q.size^a.start+a₀ := by
  have h := a.fits
  rw [cut q z u a.start H (by omega),cut q z _ N (H-a.start) (by omega)]
  have eq : (fun i=>u (a.start+(N+i))) = (fun i=>u (a.start+N+i)) :=
    funext fun i=>congrArg u (Nat.add_assoc ..).symm
  have f := equalIn q z (fun i=>u (a.start+i)) (a.take z u) N (fun i hi=>by
    rw [Block.take,ite_eq_left hi])
  rw [eq,f,Nat.sub_sub]

def extract (p r x : Nat) := (x/p)%r
def overwrite (p r x y : Nat) := (x/p/r*r+y)*p+x%p
theorem selectPart (u : Nat→X) :
    part q z (a.take z u) N = extract (q.size^a.start) (q.size^N) (part q z u H) := by
  dsimp only [extract]
  rw [unpack q z a,Port.div_at _ (part_lt ..),Port.mod_at _ (part_lt ..)]

theorem pastePart (u v : Nat→X) :
    part q z (a.paste u v) H = overwrite (q.size^a.start) (q.size^N)
      (part q z u H) (part q z v N) := by
  have lo := equalIn q z (a.paste u v) u a.start
    (fun i hi=>by rw [Block.paste,ite_eq_right (by omega)])
  have mid := equalIn q z (a.take z (a.paste u v)) v N
    (fun i hi=>by rw [Block.take,ite_eq_left hi,Block.paste,ite_eq_left (by omega),
      Nat.add_sub_cancel_left])
  have hi : (fun i=>a.paste u v (a.start+N+i)) = (fun i=>u (a.start+N+i)) := by
    funext i;rw [Block.paste,ite_eq_right (by omega)]
  unfold overwrite
  rw [unpack q z a (a.paste u v),unpack q z a u,lo,mid,hi,Port.div_at _ (part_lt ..),
    Port.mod_at _ (part_lt ..),Port.div_at _ (part_lt ..)]

theorem zeroPart (h : Nat) (base : (q.rank z).val=0) : part q z (fun _=>z) h=0 := by
  induction h with
  | zero=>rfl
  | succ h ih=>
    change part q z (fun _=>z) h*q.size+(q.rank z).val=0
    rw [ih,base,Nat.zero_mul,Nat.zero_add]
end
#print axioms pastePart
#print axioms selectPart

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

def data (h m r : Nat) := Codec.all h m h r
def count (h m r : Nat) := (data h m r).size
def addr (h m r : Nat) (x : Control) := ((data h m r).rank x).val
def mark (h m : Nat) (x : Control) := part (Codec.word m) (fun _=>false) x.1 h
def flag (h : Nat) (x : Control) := part Codec.bit false x.2.1 h
def link (h r : Nat) (x : Control) := part (Codec.key r) 0 x.2.2 h

structure Geometry (b : Bench mode ι) (h m r : ι→Nat) : Prop where
  count : b.PolyWord h
  marks : b.PolyWord m
  width : b.PolyWord (fun i=>4*r i)
  cap : Small b.size (fun i=>Cold.count (h i) (m i) (r i))

structure Powers (b : Bench mode ι) (h m r : ι→Nat) : Prop where
  a : b.PolyWord (fun i=>(Codec.word (m i)).size^(h i))
  p : b.PolyWord (fun i=>Codec.bit.size^(h i))
  d : b.PolyWord (fun i=>(Codec.key (r i)).size^(h i))

structure Fields (b : Bench mode ι) (h m r : ι→Nat) (x : ι→Control) : Prop where
  a : b.PolyWord (fun i=>mark (h i) (m i) (x i))
  p : b.PolyWord (fun i=>flag (h i) (x i))
  d : b.PolyWord (fun i=>link (h i) (r i) (x i))

variable {h r : ι→Nat} {x y : ι→Control}

omit F in
theorem components (H M R : Nat) : count H M R =
    (Codec.word M).size^H * (Codec.bit.size^H * (Codec.key R).size^H) := by
  rw [count,data,Codec.all_size,Codec.word,Codec.bank_size]
  rfl

theorem Geometry.slice (a : Geometry b h m r) (N : b.PolyWord n)
    (hn : ∀ i,n i≤h i) : Powers b n m r := by
  have lim : Small b.size (fun i=>2^(m i*h i+(1*h i+4*r i*h i))) :=
    a.cap.mono fun i=>by
      rw [Cold.count,data,Codec.all_size]
      simp only [Nat.pow_add,Nat.pow_mul,Nat.one_mul,Nat.le_refl]
  constructor
  · refine ((a.marks.mul N).pow2 (lim.mono ?_)).congr ?_
    · intro i
      apply Nat.pow_le_pow_right (by decide)
      exact Nat.le_trans (Nat.mul_le_mul_left _ (hn i)) (Nat.le_add_right ..)
    · intro i;rw [Codec.word,Codec.bank_size,Nat.pow_mul];rfl
  · refine N.pow2 (lim.mono ?_)
    intro i
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.one_mul]
    exact Nat.le_trans (hn i) (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_left ..))
  · refine ((a.width.mul N).pow2 (lim.mono ?_)).congr ?_
    · intro i
      apply Nat.pow_le_pow_right (by decide)
      exact Nat.le_trans (Nat.mul_le_mul_left _ (hn i))
        (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_left ..))
    · intro i;rw [Nat.pow_mul];rfl

theorem Geometry.whole (a : Geometry b h m r) : Powers b h m r :=
  a.slice a.count (fun _=>Nat.le_refl _)

theorem Geometry.scan (a : Geometry b h m r) (n : ι→Nat) :
    Geometry (b.scan n) (fun j=>h j.i) (fun j=>m j.i) (fun j=>r j.i) :=
  ⟨a.count.transfer (.scan b n),a.marks.transfer (.scan b n),a.width.transfer (.scan b n),
    a.cap.reindex During.i⟩
theorem Powers.raw (z : Powers b h m r) :
    b.PolyWord (fun i=>count (h i) (m i) (r i)) :=
  (z.a.mul (z.p.mul z.d)).congr fun _=>(components ..).symm

omit F in
theorem rankAddr (H M R : Nat) (x : Control) : addr H M R x =
    mark H M x*(Codec.bit.size^H * (Codec.key R).size^H) +
    (flag H x*(Codec.key R).size^H + link H R x) := by
  change mark H M x*((Codec.word H).size * (Codec.regs H R).size) +
    (flag H x*(Codec.regs H R).size+link H R x) = _
  rw [Codec.word,Codec.regs,Codec.bank_size,Codec.bank_size]

theorem Fields.rank (z : Fields b h m r x) (g : Powers b h m r) :
    b.PolyWord (fun i=>addr (h i) (m i) (r i) (x i)) :=
  ((z.a.mul (g.p.mul g.d)).add ((z.p.mul g.d).add z.d)).congr fun _=>(rankAddr ..).symm

theorem Powers.parts (g : Powers b h m r)
    (z : b.PolyWord (fun i=>addr (h i) (m i) (r i) (x i))) : Fields b h m r x := by
  have f := z.residue (g.p.mul g.d)
  have lim (i:ι) : flag (h i) (x i)*(Codec.key (r i)).size^(h i) + link (h i) (r i) (x i) <
      Codec.bit.size^(h i)*(Codec.key (r i)).size^(h i) :=
    Port.below (part_lt ..) (part_lt ..)
  constructor
  · exact (z.div (g.p.mul g.d)).congr fun i=>by rw [rankAddr,Port.div_at _ (lim i)]
  · exact (f.div g.d).congr fun i=>by
      rw [rankAddr,Port.mod_at _ (lim i),Port.div_at _ (show link (h i) (r i) (x i) < _
        from part_lt (Codec.key (r i)) 0 _ _)]
  · exact (f.residue g.d).congr fun i=>by
      rw [rankAddr,Port.mod_at _ (lim i),Port.mod_at _ (show link (h i) (r i) (x i) < _
        from part_lt (Codec.key (r i)) 0 _ _)]
#print axioms Powers.parts
#print axioms Geometry.slice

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

variable {h r : ι→Nat} {x y : ι→Control} {v : ∀ i, Block (h i) (n i)}

structure Range (b : Bench mode ι) (m r : ι→Nat) (v : ∀ i, Block (h i) (n i)) : Prop where
  raw : Geometry b h m r
  start : b.PolyWord (fun i=>(v i).start)
  len : b.PolyWord n

theorem Range.scan (g : Range b m r v) (t : ι→Nat) :
    Range (b.scan t) (fun j=>m j.i) (fun j=>r j.i) (fun j=>v j.i) :=
  ⟨g.raw.scan t,g.start.transfer (.scan b t),g.len.transfer (.scan b t)⟩

theorem Range.base (g : Range b m r v) :
    Powers b (fun i=>(v i).start) m r :=
  g.raw.slice g.start fun i=>Nat.le_trans (Nat.le_add_right ..) (v i).fits

theorem Range.child (g : Range b m r v) : Powers b n m r :=
  g.raw.slice g.len fun i=>Nat.le_trans (Nat.le_add_left ..) (v i).fits

theorem Fields.blank : Fields b h m r (fun _=>Block.blank) := by
  constructor
  · refine (WordIn.wc 0).congr fun i=>?_
    exact (zeroPart (Codec.word (m i)) (fun _=>false) (h i)
      (zeroPart Codec.bit false (m i) rfl)).symm
  · exact (WordIn.wc 0).congr fun i=>(zeroPart Codec.bit false (h i) rfl).symm
  · exact (WordIn.wc 0).congr fun i=>(zeroPart (Codec.key (r i)) 0 (h i) rfl).symm

theorem extractCode (A : b.PolyWord s) (B : b.PolyWord t) (Y : b.PolyWord n) :
    b.PolyWord (fun i=>extract (s i) (t i) (n i)) :=
  (Y.div A).residue B
theorem overwriteCode (A : b.PolyWord s) (B : b.PolyWord t)
    (Y : b.PolyWord h) (Z : b.PolyWord n) :
    b.PolyWord (fun i=>overwrite (s i) (t i) (h i) (n i)) :=
  (((((Y.div A).div B).mul B).add Z).mul A).add (Y.residue A)

theorem Range.take (g : Range b m r v) (X : Fields b h m r x) :
    Fields b n m r (fun i=>(v i).select (x i)) := by
  have a := g.base
  have d := g.child
  exact ⟨(extractCode a.a d.a X.a).congr fun i=>(selectPart _ _ (v i) (x i).1).symm,
    (extractCode a.p d.p X.p).congr fun i=>(selectPart _ _ (v i) (x i).2.1).symm,
    (extractCode a.d d.d X.d).congr fun i=>(selectPart _ _ (v i) (x i).2.2).symm⟩

theorem Range.fill (g : Range b m r v) (X : Fields b h m r x) (Y : Fields b n m r y) :
    Fields b h m r (fun i=>(v i).fill (x i) (y i)) := by
  have a := g.base
  have d := g.child
  exact ⟨(overwriteCode a.a d.a X.a Y.a).congr fun i=>(pastePart _ _ (v i) (x i).1 (y i).1).symm,
    (overwriteCode a.p d.p X.p Y.p).congr fun i=>
      (pastePart _ _ (v i) (x i).2.1 (y i).2.1).symm,
    (overwriteCode a.d d.d X.d Y.d).congr fun i=>
      (pastePart _ _ (v i) (x i).2.2 (y i).2.2).symm⟩

theorem Range.clear (g : Range b m r v) (X : Fields b h m r x) :
    Fields b h m r (fun i=>(v i).clear (x i)) :=
  g.fill X .blank

#print axioms Range.take
#print axioms Range.clear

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

variable {h r : ι→Nat} {x y : ι→Control} {v : ∀ i, Block (h i) (n i)}
    {q : ι→Codec Control} {f : ι→Control→Bool}

omit F in
theorem member (q : Codec Control) (f : Control→Bool) (x : Control) (hx : q.ok x) :
    (if Route.rank q f x < Route.size q f then 1 else 0)=(f x).toNat := by
  have y : Route.rank q f x < Route.size q f ↔ f x=true := by
    refine ⟨fun k=>?_,Route.below q hx⟩
    have m := List.idxOf_lt_length_iff.mp k
    have z := (List.mem_filter.mp m).2
    rw [q.read_rank _ hx] at z
    exact z
  by_cases h : f x = true
  · rw [ite_eq_left (y.mpr h),h];rfl
  rw [ite_eq_right (mt y.mp h),Bool.eq_false_iff.mpr h];rfl

theorem readMask (a : RouteCode b q f)
    (X : b.PolyWord (fun i=>((q i).rank (x i)).val))
    (ok : ∀ i,(q i).ok (x i)) : b.PolyWord (fun i=>(f i (x i)).toNat) :=
  ((a.rank (z:=x) X).cmp a.size).congr fun i=>member _ _ _ (ok i)

theorem byMask (N : b.PolyWord (fun i=>(q i).size))
    (Y : (b.scan (fun i=>(q i).size)).PolyWord
      (fun j=>(f j.i ((q j.i).read j.j)).toNat)) : RouteCode b q f := by
  let t i r := f i ((q i).read r)
  exact ⟨N,(keeps N (f:=t) Y).congr fun i=>congrArg wordList (mapFin (t i) _).symm⟩

local notation "P" => fun i=>data (h i) (m i) (r i)
local notation "C" => fun i=>data (n i) (m i) (r i)
local notation "O" => fun i=>Block.accepts (v i) (m i) (r i) (f i)
theorem Range.accept (d : Range b m r v) (a : RouteCode b (P) f)
    (X : b.PolyWord (fun i=>addr (h i) (m i) (r i) (x i)))
    (ok : ∀ i,((P) i).ok (x i)) :
    b.PolyWord (fun i=>((O) i (x i)).toNat) := by
  have A := readMask a X ok
  have D := d.raw.whole
  have Y := (d.clear (D.parts (x:=x) X)).rank D
  have eq := (WordIn.wc 1).sub ((X.sub Y).add (Y.sub X))
  refine (A.mul eq).congr ?_
  intro i
  dsimp only [Block.accepts]
  let s := ((P) i).rank ((v i).clear (x i))
  let t := ((P) i).rank (x i)
  change (f i (x i)).toNat*(1-(t.val-s.val+(s.val-t.val)))=
    (f i (x i) && decide (s=t)).toNat
  by_cases h : s=t
  · simp [h]
  have y : s.val ≠ t.val := fun e=>h (Fin.ext e)
  rw [decide_eq_false h, Bool.and_false,Bool.toNat_false,Nat.sub_eq_zero_of_le (by omega : 1≤
    t.val-s.val+(s.val-t.val)),Nat.mul_zero]

theorem Range.outside (d : Range b m r v) (a : RouteCode b (P) f) :
    RouteCode b (P) (O) := by
  let t i := ((P) i).size
  refine byMask a.raw ?_
  exact (d.scan t).accept (a.scan t)
    ((Bench.scanIndex a.raw).congr fun i=>(((P) i.i).rank_read i.j i.hj).symm)
    (fun i=>((P) i.i).valid i.j i.hj)

theorem Range.inside (d : Range b m r v) : RouteCode b (C) (fun _ _=>true) :=
  byMask d.child.raw (WordIn.wc 1)

#print axioms Range.outside
#print axioms Range.inside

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

section
omit F
variable {X Y Z U W V : Type} (x : Codec X) (y : Codec Y) (z : Codec Z)
    {p : Codec U} {o : Codec W} {d : Codec V} (e : Recode p (o.pair d))

def lift3 : Recode (frame x y z p) (o.pair (frame x y z d)) :=
  Instance.Copies.keep (Instance.Copies.keep (Instance.Copies.keep e))

theorem separate (j : Nat) (hj : j<(frame x y z p).size) :
    let t := (frame x y z p).read j
    headRank x y z t=j/p.size ∧ t.2.2.2=p.read (j%p.size) := by
  intro t
  have eq : headRank x y z t*p.size+(p.rank t.2.2.2).val=j :=
    (rankFrame x y z p t).symm.trans ((frame x y z p).rank_read _ hj)
  have dp := Port.div_at (headRank x y z t) (p.rank t.2.2.2).isLt
  rw [eq] at dp
  exact ⟨dp.symm,(crossing x y z p p j hj).1⟩

theorem src3 (j : Nat) :
    let m := (frame x y z d).size
    let u := o.read (j/m)
    let v := d.read ((j%m)%d.size)
    (lift3 x y z e).src j = j%m/d.size*p.size+(p.rank (e.get (u,v))).val := by
  intro m u v
  let t := (frame x y z d).read (j%m)
  let s := (t.1,t.2.1,t.2.2.1,e.get (u,t.2.2.2))
  have g := separate x y z (p:=d) (j%m) (Nat.mod_lt _ (frame x y z d).pos)
  change ((frame x y z p).rank s).val = _
  rw [rankFrame]
  change headRank x y z t*p.size+(p.rank (e.get (u,t.2.2.2))).val=_
  rw [show headRank x y z t=j%m/d.size from g.1,show t.2.2.2=v from g.2]

theorem dst3 (j : Nat) (hj : j<(frame x y z p).size) :
    let h := (frame x y z d).size
    let v := p.read (j%p.size)
    (lift3 x y z e).dst j =
      (o.rank (e.put v).1).val*h + (j/p.size*d.size+(d.rank (e.put v).2).val) := by
  intro h v
  let t := (frame x y z p).read j
  let s := (t.1,t.2.1,t.2.2.1,(e.put t.2.2.2).2)
  have g := separate x y z (p:=p) j hj
  change (o.rank (e.put t.2.2.2).1).val*h+((frame x y z d).rank s).val=_
  rw [rankFrame]
  change _+(headRank x y z t*d.size+(d.rank (e.put t.2.2.2).2).val)=_
  rw [show headRank x y z t=j/p.size from g.1,show t.2.2.2=v from g.2]
end
#print axioms src3
#print axioms dst3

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

structure Move (b : Bench mode ι) {P O D : ι→Type}
    {p : ∀ i,Codec (P i)} {o : ∀ i,Codec (O i)} {d : ∀ i,Codec (D i)}
    (e : ∀ i, Recode (p i) ((o i).pair (d i))) : Prop where
  parent : b.PolyWord (fun i=>(p i).size)
  outside : b.PolyWord (fun i=>(o i).size)
  child : b.PolyWord (fun i=>(d i).size)
  src : ∀ (t : ι→Nat) {r s : During t→Nat},
    (b.scan t).PolyWord r → (b.scan t).PolyWord s →
    (b.scan t).PolyWord (fun j=>((p j.i).rank ((e j.i).get
      ((o j.i).read (r j),(d j.i).read (s j)))).val)
  dst : ∀ (t : ι→Nat) {r : During t→Nat}, (b.scan t).PolyWord r →
    (b.scan t).PolyWord (fun j=>((o j.i).rank ((e j.i).put ((p j.i).read (r j))).1).val) ∧
    (b.scan t).PolyWord (fun j=>((d j.i).rank ((e j.i).put ((p j.i).read (r j))).2).val)

variable {h r : ι→Nat} {v : ∀ i, Block (h i) (n i)} {f : ι→Control→Bool}
local notation "P" => fun i=>data (h i) (m i) (r i)
local notation "C" => fun i=>data (n i) (m i) (r i)

theorem Range.moves (g : Range b m r v) (a : RouteCode b (P) f)
    (free : ∀ i,(v i).Independent (f i)) (live : ∀ i,0<Route.size ((P) i) (f i)) :
    Move b (fun i=>(v i).reorder (m i) (r i) (f i) (free i) (live i)) := by
  let o i := (v i).outside (m i) (r i) (f i) (free i) (live i)
  let d i := retain ((C) i) (fun _=>true) (Block.allLive (m i) (r i))
  let p i := retain ((P) i) (f i) (live i)
  have os := g.outside a
  have ds := g.inside
  refine ⟨a.size,os.size,ds.size,?_,?_⟩
  · intro t l z L Z
    let x (j:During t) := (o j.i).read (l j)
    let y (j:During t) := (d j.i).read (z j)
    have w := g.scan t
    have X := w.raw.whole.parts (x:=x) ((os.scan t).readRaw (fun j=>(o j.i).pos) L)
    have Y := w.child.parts (x:=y) ((ds.scan t).readRaw (fun j=>(d j.i).pos) Z)
    have R := (a.scan t).rank (z:=fun j=>(v j.i).fill (x j) (y j)) ((w.fill X Y).rank w.raw.whole)
    exact R.residue (a.scan t).size
  · intro t l L
    let x (j:During t) := (p j.i).read (l j)
    have w := g.scan t
    have X := w.raw.whole.parts (x:=x) ((a.scan t).readRaw (fun j=>live j.i) L)
    have Y := (os.scan t).rank (z:=fun j=>(v j.i).clear (x j)) ((w.clear X).rank w.raw.whole)
    have Z := (ds.scan t).rank (z:=fun j=>(v j.i).select (x j)) ((w.take X).rank w.child)
    exact ⟨Y.residue (os.scan t).size,Z.residue (ds.scan t).size⟩
#print axioms Range.moves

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

structure Moving (b : Bench mode ι) {X Y : ι→Type} {x : ∀ i,Codec (X i)}
    {y : ∀ i,Codec (Y i)} (e : ∀ i, Recode (x i) (y i)) : Prop where
  total : b.PolyWord (fun i=>(x i).size)
  src : (b.scan (fun i=>(x i).size)).PolyWord (fun j=>(e j.i).src j.j)
  dst : (b.scan (fun i=>(y i).size)).PolyWord (fun j=>(e j.i).dst j.j)

section
variable {P O D : ι→Type}
    {p : ∀ i,Codec (P i)} {o : ∀ i,Codec (O i)} {d : ∀ i,Codec (D i)}
    {e : ∀ i, Recode (p i) ((o i).pair (d i))}
    {X Y Z : ι→Type} (x : ∀ i,Codec (X i)) (y : ∀ i,Codec (Y i)) (z : ∀ i,Codec (Z i))

theorem frameSize {u : ∀ i,Codec (P i)}
    (scale : b.PolyWord (fun i=>(x i).size*((y i).size*(z i).size)))
    (C : b.PolyWord (fun i=>(u i).size)) :
    b.PolyWord (fun i=>(frame (x i) (y i) (z i) (u i)).size) :=
  (scale.mul C).congr fun i=>by simp only [frame,Codec.pair,Nat.mul_assoc]

theorem Move.lift (a : Move b e)
    (scale : b.PolyWord (fun i=>(x i).size*((y i).size*(z i).size))) :
    Moving b (fun i=>lift3 (x i) (y i) (z i) (e i)) := by
  let t i := (frame (x i) (y i) (z i) (p i)).size
  let n i := ((o i).pair (frame (x i) (y i) (z i) (d i))).size
  let r i := lift3 (x i) (y i) (z i) (e i)
  have T := frameSize x y z (u:=p) scale a.parent
  have M := frameSize x y z (u:=d) scale a.child
  have N : b.PolyWord n := T.congr fun i=>(r i).equal
  refine ⟨T,?_,?_⟩
  · have j := Bench.scanIndex T
    have m := M.transfer (.scan b t)
    have p0 := a.parent.transfer (.scan b t)
    have d0 := a.child.transfer (.scan b t)
    have f := a.src t (j.div m) ((j.residue m).residue d0)
    exact ((((j.residue m).div d0).mul p0).add f).congr fun i=>
      (src3 (x i.i) (y i.i) (z i.i) (e i.i) i.j).symm
  · have j := Bench.scanIndex N
    have m := M.transfer (.scan b n)
    have p0 := a.parent.transfer (.scan b n)
    have d0 := a.child.transfer (.scan b n)
    have f := a.dst n (j.residue p0)
    exact ((f.1.mul m).add (((j.div p0).mul d0).add f.2)).congr fun i=>
      (dst3 (x i.i) (y i.i) (z i.i) (e i.i) i.j
        (Nat.lt_of_lt_of_eq i.hj (r i.i).equal.symm)).symm
end
#print axioms Move.lift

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

variable {B k0 g : ι→Nat}
    {X Y : ι→Type} {x : ∀ i,Codec (X i)} {y : ∀ i,Codec (Y i)}
    {e : ∀ i, Recode (x i) (y i)}

abbrev BoxCode (b : Bench mode ι) (B : ι→Nat) (v : ∀ i,Port.Box F.K (k0 i) (n i) (g i)) :=
  Active.Code mode B b.size b.tray b.env v

theorem perm (k0 g : ι→Nat)
    (N : b.PolyWord (fun i=>(x i).size))
    (S : (b.scan (fun i=>(x i).size)).PolyWord (fun j=>(e j.i).src j.j)) :
    b.Computes (.a rowTy) (fun i=>sequence (Sheet.permute (K:=F.K) (e i) (k0 i) (g i)).rows) := by
  let n i := (x i).size
  let r i : Row := ⟨0,n i,fun j => [⟨0,(e i).src j,1,0⟩],(x i).pos,Nat.one_dvd _⟩
  have a : (b.scan n).Computes edgesTy (fun j=>edges ((r j.i).edges j.j)) :=
    Active.singleton (t:=edgeTy) edge (fun j:During n=>⟨0,(e j.i).src j.j,1,0⟩)
      (((Can.wc 0).pair S.dry).pair ((Can.wc 0).pair Can.one))
  have L : b.Computes edgeNet (fun i=>net (r i)) :=
    Bench.tab (t:=edgesTy) N (fun i j=>edges ((r i).edges j)) a
  exact Active.singleton (t:=rowTy) opcode r
    (((Can.wc 0).pair (Can.wc 1)).pair ((N.div (.wc 1)).dry.pair L))

theorem resize {v : ∀ i,Port.Box F.K (k0 i) (n i) (g i)} (h : ∀ i,n i=m i)
    (Y : BoxCode b B v) : BoxCode b B (fun i=>Sheet.resize (v i) (h i)) := by
  have eq {k n m g : Nat} (q : Port.Box F.K k n g) (e : n=m) :
      q.rows=(Sheet.resize q e).rows := by subst m;rfl
  exact Y.congr fun i=>congrArg sequence (eq (v i) (h i))

theorem across (limit : Small B b.size) {L : ι→Nat}
    {v : ∀ i,Port.Box F.K (k0 i) (n i) (g i)}
    (pos : ∀ i,0<L i) (N : b.PolyWord n) (C : b.PolyWord L)
    (Y : BoxCode b B v) (sf : Small b.size (fun i=>(v i).fee)) :
    BoxCode b B (fun i=>(v i).across (pos i)) := by
  have M := PolyCan.weaken N.dry limit (Small.self _)
  have A := PolyCan.weaken C.dry limit (Small.self _)
  refine Can.pipe (M.pair (A.pair Y)) ?_
  exact PolyCan.of_can (Copy.acrossCode v pos Can.first Can.second.fst Can.second.snd
    (N.small.trans limit) (C.small.trans limit) (sf.trans limit)) (C.small.mul sf)
#print axioms perm
#print axioms across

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

variable {B : ι→Nat}
abbrev tapeTy := Ty.a (Ty.a rowTy)
def stack (v : Nat→List Row) (h : Nat) : tapeTy.Cell :=
  vec sequence ((List.range h).map v).toArray

theorem getStack (v : Nat→List Row) {h j : Nat} (hj : j<h) :
    (stack v h).look j (Ty.a rowTy).pad = sequence (v j) := by
  have t : j<((List.range h).map v).length := by simpa using hj
  rw [stack,listPick _ _ _ _ t,List.getElem_map,List.getElem_range]

abbrev Rows (b : Bench mode ι) (B : ι→Nat) (x : ι→List Row) :=
  PolyCan mode B b.size b.tray (.a rowTy) b.env (fun i=>sequence (x i))
abbrev Table (b : Bench mode ι) (B : ι→Nat) (v : ι→Nat→List Row) (n : ι→Nat) :=
  PolyCan mode B b.size b.tray tapeTy b.env (fun i=>stack (v i) (n i))
variable {v : ι→Nat→List Row}

theorem tableRead (lim : Small B b.size) (A : Table b B v n)
    (M : b.PolyWord m) (ok : ∀ i,m i<n i) :
    Rows b B (fun i=>v i (m i)) :=
  (A.look (PolyCan.weaken M.dry lim (Small.self _))).congr fun i=>getStack (v i) (ok i)

theorem appendStack (lim : Small B b.size) (A : Table b B v n)
    (N : Small b.size n) (Y : Rows b B (fun i=>v i (n i))) :
    Table b B v (fun i=>n i+1) := by
  have small : Small b.size (fun i=>((List.range (n i)).map (v i)).length) :=
    N.mono fun i=>by simp
  have T := Active.singleton (t:=.a rowTy) sequence (fun i=>v i (n i)) Y
  refine (Active.append (t:=.a rowTy) sequence (ys:=fun i=>(List.range (n i)).map (v i))
    (zs:=fun i=>[v i (n i)]) lim A T small (Small.const _ 1)).congr ?_
  intro i
  simp only [stack,List.range_succ,List.map_append,List.map_cons,List.map_nil]

def climbing (b : Bench mode ι) (n : ι→Nat) (v : ι→Nat→List Row) :=
  b.climbs n tapeTy (fun i=>stack (v i))
theorem makeTable (lim : Small B b.size) (N : b.PolyWord n)
    (Y : Rows (climbing b n v) (fun d=>B d.i) (fun d=>v d.i d.j)) :
    Table b B v n := by
  let state i := stack (v i)
  have init : Table b B v (fun _=>0) := by
    refine Active.listing (t:=.a rowTy) sequence (fun _=>[]) lim (Can.wc 0)
      (Small.const _ 0) (fun _=>rfl) ?_
    exact ⟨0,.inert _ _,0,0,fun j=>absurd j.hj (Nat.not_lt_zero _)⟩
  refine PolyCan.loop (t:=tapeTy) (v:=state) (PolyCan.weaken N.dry lim (Small.self _))
    init ?_ (N.small.trans lim) N.small
  exact appendStack (n:=fun j:During n=>j.j) (v:=fun j=>v j.i)
    (lim.reindex During.i) Can.second.snd ((N.small.reindex During.i).mono
      fun i=>Nat.le_of_lt i.hj) Y
#print axioms makeTable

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

variable {B k0 g : ι→Nat}
    {X Y : ι→Type} {x : ∀ i,Codec (X i)} {y : ∀ i,Codec (Y i)}
    {e : ∀ i, Recode (x i) (y i)}

theorem Moving.sand (w0 : Moving b e) (limit : Small B b.size)
    {v : ∀ i,Port.Box F.K (k0 i) (n i) (g i)}
    (eq : ∀ i,(y i).size=n i) (Y0 : BoxCode b B v)
    (sf : Small b.size (fun i=>(v i).fee)) :
    BoxCode b B (fun i=>Sheet.sandwich (e i) (v i) (eq i)) := by
  let p i := Sheet.permute (K:=F.K) (e i) (k0 i) (g i)
  let q i := Sheet.resize (v i) ((e i).equal.trans (eq i)).symm
  let r i := Sheet.resize (Sheet.permute (K:=F.K) (Sheet.reverse (e i)) (k0 i) (g i))
    (e i).equal.symm
  have X0 := w0.total
  have Z0 := X0.congr fun i=>(e i).equal
  have P : BoxCode b B p := PolyCan.weaken
    (perm (e:=e) k0 g X0 w0.src) limit (Small.self _)
  have Q : BoxCode b B q := resize _ Y0
  have R : BoxCode b B r := resize _ (PolyCan.weaken
    (perm (e:=fun i=>Sheet.reverse (e i)) k0 g Z0 w0.dst) limit (Small.self _))
  have sp : Small b.size (fun i=>(p i).fee) :=
    (X0.small.add X0.small).mono fun i=>Nat.le_of_eq (Sheet.permuteCost (K:=F.K) (e i)
      (k0 i) (g i) 1 id).1
  have sq : Small b.size (fun i=>(q i).fee) :=
    sf.mono fun i=>Nat.le_of_eq (Sheet.sameFee (v i) ((e i).equal.trans (eq i)).symm 1 id).1
  have sqp : Small b.size (fun i=>((p i).serial (q i)).fee) :=
    (sp.add sq).mono fun i=>Nat.le_of_eq (Port.Box.serial_fee _ _)
  have st : Small b.size (fun i=>(Sheet.sandwich (e i) (v i) (eq i)).fee) :=
    (((Small.const _ 4).mul X0.small).add sf).mono fun i=>Nat.le_of_eq
      (Sheet.sandCost (e i) (v i) (eq i) 1 id).1
  exact Active.serial limit (Active.serial limit P Q sqp) R st
#print axioms Moving.sand

end
end HalitZiyaKARTALNative71.Cold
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
structure Engine (K : Type) [Lean.Grind.CommRing K] where
  Y : Type
  H : Nat
  M : Nat
  R : Nat
  W : Nat
  k : Nat
  deck : Grid.Wire.Deck K Y H M R W k
  s : Scalars K
namespace Engine
variable (v : Engine F.K)
abbrev q := Codec.all v.H v.M v.R v.W
abbrev height := v.deck.height
abbrev fast := v.deck.fast v.s
abbrev zone (p₀ : Path) (d : Nat) := v.deck.homes.zone p₀ d
abbrev mark (p₀ : Path) (d : Nat) (t : Bool) := v.deck.homes.mark p₀ d t
abbrev body (p₀ : Path) (j d : Nat) := v.fast.compiled p₀ j d
def limit := v.deck.labels.length * (4 * (OccupiedCube.Price.constant 22875 *
  OccupiedCube.Price.vol (2^v.height) + 1)) + 1
end Engine

def Marked (b : Bench mode ι) (B : ι→Nat) (v : ι→Engine F.K) :=
  ∀ (p₀ : ι→Path) (d : ι→Nat) (t : Bool), (∀ i,(p₀ i).length < (v i).height) →
    b.PolyWord (fun i=>Raw.number (p₀ i)) → b.PolyWord d → b.PolyWord (fun i=>(p₀ i).length) →
    b.PolyWord (fun i=>2^((v i).height-((p₀ i).length+1))) →
    Mask b (fun i=>(v i).q) (fun i=>(v i).mark (p₀ i) (d i) t) →
    RowsCode b B (fun i=>(v i).fast.code (p₀ i) (d i) t)

structure Input (b : Bench mode ι) (B : ι→Nat) (v : ι→Engine F.K) : Prop where
  lim : Small B b.size
  height : b.PolyWord (fun i=>(v i).height)
  leaves : b.PolyWord (fun i=>2^(v i).height)
  bound : Small b.size (fun i=>(v i).limit)
  raw : b.PolyWord (fun i=>(v i).q.size)
  gates : ∀ {p₀ : ι→Path} {d : ι→Nat}, b.PolyWord (fun i=>Raw.number (p₀ i)) →
    (∀ i,(p₀ i).length≤(v i).height) → b.PolyWord (fun i=>2^((v i).height-(p₀ i).length)) →
    b.PolyWord d → Mask b (fun i=>(v i).q) (fun i=>(v i).zone (p₀ i) (d i))
  mark : Marked b B v
def Supply (b : Bench mode ι) (B : ι→Nat) (v : ι→Engine F.K) :=
  ∀ {κ : Type} {c : Bench mode κ} {f : κ→ι}, c.PolyReads b f →
    c.size=(fun i=>b.size (f i)) → Input c (fun i=>B (f i)) (fun i=>v (f i))
variable {v : ι→Engine F.K}
theorem Supply.self (h : Supply b B v) : Input b B v := h (.along b id) rfl
theorem Supply.pull {c : Bench mode κ} {f : κ→ι} (h : Supply b B v)
    (link : c.PolyReads b f) (same : c.size=(fun i=>b.size (f i))) :
    Supply c (fun i=>B (f i)) (fun i=>v (f i)) := by
  intro μ a r l e
  exact h (l.next link) (by rw [e,same])
#print axioms Marked
#print axioms Supply.pull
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
  {B m n k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open Route
variable {q : ι→Codec Control} {z g : ι→Route.Set}
    {v : ∀ i,Leg (q i) (k i) (z i) F.K}
theorem readFlag {x : ι→Control} (h : Mask b q g)
    (a : b.PolyWord (fun i=>((q i).rank (x i)).val)) (ok : ∀ i,(q i).ok (x i)) :
    b.PolyWord (fun i=>(g i (x i)).toNat) :=
  (h.read (.along b id) a (fun i=>Fin.isLt _)).congr
    (fun i=>by simp only [id_eq];rw [(q i).read_rank _ (ok i)])
theorem branchEdge {f : ι→Bool} (lim : Small B b.size)
    (test : b.PolyWord (fun i=>(f i).toNat)) (ptr : (ambient b B).WordIn b.size m)
    (idx : b.PolyWord n) :
    PolyCan mode B b.size b.tray edgesTy b.env
      (fun i=>edges (if f i then [⟨m i,n i,1,0⟩] else [])) := by
  have yes : PolyCan mode B b.size b.tray edgesTy b.env (fun i=>edges [⟨m i,n i,1,0⟩]) :=
    Active.singleton (t:=edgeTy) edge (fun i=>⟨m i,n i,1,0⟩)
      ((ptr.dry.pair (up lim idx.dry)).pair ((Can.wc 0).pair Can.one))
  refine (PolyCan.branch (up lim test.dry) (up (b:=b) lim noEdge) yes).congr ?_
  intro i;cases f i <;>rfl
theorem first (lim : Small B b.size) (src : Mask b q z)
    (dest : Mask b q (fun i=>(v i).dst)) (t : Mask b q (fun i=>(v i).gate))
    (live : ∀ i,0<size (q i) (v i).dst) :
    RowsCode b B (fun i=>[(v i).first (live i)]) := by
  let m i := size (q i) (v i).dst
  let link := PolyReads.scan b m
  let x (i : During m) := (retain (q i.i) (v i.i).dst (live i.i)).read i.j
  have a := (dest.pull link).route.readRaw (fun i=>live i.i) (scanIndex dest.route.size)
  have test := readFlag (x:=x) ((src.both t).pull link) a
    (fun i=>((retain _ _ (live i.i)).valid i.j i.hj).1)
  exact plain lim live dest.route.size (fun i=>((v i).first (live i)).edges)
    (branchEdge (lim.reindex During.i) test (.wc 0) ((src.pull link).route.rank (z:=x) a))

theorem legReady (lim : Small B b.size) (src : Mask b q z)
    (dest : Mask b q (fun i=>(v i).dst)) (t : Mask b q (fun i=>(v i).gate))
    (s : Small b.size (fun i=>(v i).body.fee))
    (a : RowsCode b B (fun i=>(v i).body.rows)) :
    Routed b B (fun i=>(v i).code) := by
  constructor
  intro κ u p₀ ptr
  let c := b.along u
  let live i := 0<size (q (u i)) (v (u i)).dst
  let j := PolyReads.along b u
  let f (i:{i//live i}) := u i.val
  let l := (restricted c live).next j
  refine ⟨byPos (lim.reindex u) (draw j dest.route.size) ?_ ?_,
    ((s.reindex u).add (Small.const _ 1)).mono ?_⟩
  · have pos (i : {i//live i}) := i.property
    have fst := first (v:=fun i=>v (f i)) (lim.reindex f) (src.pull l) (dest.pull l) (t.pull l) pos
    have p : (ambient (c.onlyWhere live) (fun i=>B (f i))).WordIn (c.onlyWhere live).size
        (fun i=>p₀ i.val+1) :=
      (ptr.add (.wc 1)).transfer (.along (ambient c (fun i=>B (u i))) Subtype.val)
    have snd := relocate (A:=fun i=>(v (f i)).body) (lim.reindex f) (a.reindex f) (s.reindex f) p
    refine (Active.append (t:=rowTy) opcode (ys:=fun i=>[(v (f i)).first (pos i)])
      (zs:=fun i=>(v (f i)).body.place (p₀ i.val+1) (p₀ i.val+1))
      (lim.reindex f) fst snd (Small.const _ 1) ((s.reindex f).mono ?_)).congr ?_
    · intro i;rw [Port.Box.place_length];exact Rows.Raw.listSize _
    · intro i;dsimp only [Leg.code];erw [dite_eq_left (pos i)];rfl
  · intro i h;rw [Leg.code,dite_eq_right h]
  · intro i;rw [Leg.code];split
    · rw [List.length_cons,Port.Box.place_length]
      exact Nat.succ_le_succ (Rows.Raw.listSize _)
    · exact Nat.zero_le _
#print axioms first
#print axioms legReady
end
end HalitZiyaKARTALNative71.Edge
end


section
namespace HalitZiyaKARTALNative71.DenseCode
open Graph.Signed OccupiedCube OccupiedCube.Parity
set_option maxHeartbeats 800000
set_option maxRecDepth 3500
theorem bitNat (x : Bool) : (Codec.bit.rank x).val=x.toNat := by cases x <;> rfl
theorem readBit (n j i : Nat) (h : j<n) :
    ((Codec.word n).read i j).toNat=i/2^j%2 := by
  induction n generalizing i j with
  | zero=>omega
  | succ n ih=>
    cases j with
    | zero=>
      change (i%2==1).toNat=_
      rw [Nat.pow_zero,Nat.div_one]
      rcases (show i%2=0 ∨ i%2=1 from by omega) with e|e <;> rw [e] <;> rfl
    | succ j=>
      change ((Codec.word n).read (i/2) j).toNat=_
      rw [ih j _ (by omega),Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]

theorem rankBit (n j : Nat) (z : Word) (h : j<n) :
    ((Codec.word n).rank (toggle z j)).val + 2^j*(2*(z j).toNat) =
      ((Codec.word n).rank z).val + 2^j := by
  induction n generalizing j z with
  | zero=>omega
  | succ n ih=>
    change ((Codec.word n).rank (Codec.tail (toggle z j))).val*2+
        (Codec.bit.rank (toggle z j 0)).val + _ =
      ((Codec.word n).rank (Codec.tail z)).val*2+(Codec.bit.rank (z 0)).val+_
    rw [bitNat,bitNat]
    cases j with
    | zero=>
      have e : Codec.tail (toggle z 0)=Codec.tail z := by funext i;simp [Codec.tail,toggle]
      rw [e,Nat.pow_zero,show toggle z 0 0= !(z 0) from rfl]
      cases z 0 <;> simp <;> omega
    | succ j=>
      have e : Codec.tail (toggle z (j+1))=toggle (Codec.tail z) j := by
        funext i;simp [Codec.tail,toggle]
      have a := ih j (Codec.tail z) (by omega)
      rw [e,show toggle z (j+1) 0=z 0 from rfl,Nat.pow_succ,
        Nat.mul_comm (2^j) 2,Nat.mul_assoc]
      unfold Codec.tail at *
      omega
#print axioms rankBit
end HalitZiyaKARTALNative71.DenseCode
end


section
namespace HalitZiyaKARTALNative71.DenseCode
open Graph.Signed OccupiedCube OccupiedCube.Parity
set_option maxHeartbeats 660000
theorem rawFlip (n j i : Nat) (h : j<n) (lt : i<2^n) :
    ((Codec.word n).rank (toggle ((Codec.word n).read i) j)).val =
      i+2^j - 2^j*(2*(i/2^j%2)) := by
  have r := rankBit n j ((Codec.word n).read i) h
  rw [readBit n j i h,(Codec.word n).rank_read i (by rw [Dense.word_size];exact lt)] at r
  exact Nat.eq_sub_of_add_eq r

theorem rawSource {X : Type} (a : Codec X) (n j i : Nat) (h : j<n)
    (ok : i<(Dense.flat a n).size) :
    Dense.source a n i j = i/2^n*2^n+
      ((i%2^n+2^j) - 2^j*(2*(i%2^n/2^j%2))) := by
  rw [Dense.canonical a n i j ok]
  simp only [Dense.target,Dense.word_size]
  rw [rawFlip n j _ h (Nat.mod_lt _ (Nat.two_pow_pos _))]
#print axioms rawSource
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat} {X : ι→Type} (a : ∀ i,Codec (X i))
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section

theorem source (N : b.PolyWord (fun i=>2^n i)) (j : b.PolyWord y)
    (A : b.PolyWord x) (ok : ∀ i, x i < (Dense.flat (a i) (n i)).size)
    (hy : ∀ i,y i<n i) :
    b.PolyWord (fun i=>Dense.source (a i) (n i) (x i) (y i)) := by
  have p0 := j.pow2 (N.small.mono (fun i=>Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (hy i))))
  have t := A.residue N
  have v := (WordIn.wc 2).mul ((t.div p0).residue (WordIn.wc 2))
  refine (((A.div N).mul N).add ((t.add p0).sub (p0.mul v))).congr ?_
  intro i
  exact (rawSource (a i) (n i) (y i) (x i) (hy i) (ok i)).symm
#print axioms source
end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat} {X : ι→Type} (a : ∀ i,Codec (X i))
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section

theorem edgeList (N : b.PolyWord (fun i=>2^n i)) (L : b.PolyWord n)
    (A : b.PolyWord x) (ok : ∀ i, x i < (Dense.flat (a i) (n i)).size) :
    b.Computes edgesTy (fun i=>edges ((Dense.row (a i) (n i)).edges (x i))) := by
  let f : (b.scan n).FreeReads b During.i := .scan b n
  have d0 := source (fun i:During n=>a i.i) (N.transfer f) (Bench.scanIndex L) (A.transfer f)
    (fun i=>ok i.i) (fun i=>i.hj)
  refine Active.listing (t:=edgeTy) edge (fun i=>(Dense.row (a i) (n i)).edges (x i))
    (Small.self _) L.dry L.small (by intro i;simp [Dense.row]) ?_
  refine (Can.pair (Can.pair (Can.wc 0) d0.dry) (Can.pair (Can.wc 0) Can.one)).congr ?_
  intro i
  simp only [Dense.row,List.getElem_map,List.getElem_range]
  rfl

theorem direct (N : b.PolyWord (fun i=>2^n i)) (L : b.PolyWord n)
    (M : b.PolyWord (fun i=>(Dense.flat (a i) (n i)).size)) :
    b.Computes (.a rowTy) (fun i=>sequence [Dense.row (a i) (n i)]) := by
  let sz i := (Dense.flat (a i) (n i)).size
  let f : (b.scan sz).FreeReads b During.i := .scan b _
  have d0 := edgeList (fun i:During sz=>a i.i) (N.transfer f) (L.transfer f)
    (Bench.scanIndex M) (fun i=>i.hj)
  exact Active.singleton (t:=rowTy) opcode (fun i=>Dense.row (a i) (n i))
    (Active.unary M (fun _=>⟨rfl,rfl,rfl⟩) d0)
#print axioms direct
end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat} {X : ι→Type} (a : ∀ i,Codec (X i))
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section

theorem tiled (lim : Small B b.size) {g : ι→Nat} (v : ∀ i, Port.Box F.K (k i) (m i) (g i))
    (pos : ∀ i,0<n i) (M : b.PolyWord m) (N : b.PolyWord n)
    (code : RowsCode b B (fun i=>(v i).rows))
    (fee : Small b.size (fun i=>(v i).fee)) :
    RowsCode b B (fun i=>((v i).across (pos i)).rows) := by
  refine Can.pipe (Can.pair (up lim M.dry) (Can.pair (up lim N.dry) code)) ?_
  exact PolyCan.of_can (Copy.acrossCode v pos Can.first Can.second.fst Can.second.snd
    (M.small.trans lim) (N.small.trans lim) (fee.trans lim)) (N.small.mul fee)

open Dense
theorem castRows {n k m l D : Nat} {c : F.K} (p : Program n c k m D) (e : m=l) :
    (e ▸ p : Program n c k l D).box.rows=p.box.rows := by subst l;rfl

theorem expandRows {n k m l D : Nat} {c : F.K} (p : Program n c k m D)
    (a : 0<l) (h : 0<m) (hw : (Codec.word n).size ∣ m) (dvd : m∣l)
    (pos : 0<l/m) :
    (p.expand a h hw dvd).box.rows=(p.box.across pos).rows := by
  unfold Program.expand
  exact castRows (p.repeatOn pos h hw) (Nat.div_mul_cancel dvd)
#print axioms tiled
#print axioms expandRows
end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat} {X : ι→Type} (a : ∀ i,Codec (X i))
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section

open Dense
variable {l : ι→Nat} {c : ι→F.K} {D : Nat}
omit F in
theorem priceBound (N : Small B n) : Small B (fun i=>Price.price D (n i)) := by
  have f : Small B (fun i=>Price.F (n i)) :=
    (N.add (Small.const _ 1)).mono fun i=>by
      have := Nat.log2_le_self (n i)
      unfold Price.F
      omega
  exact ((Small.const _ (Price.constant D)).mul (f.pow 42)).mono fun _=>Price.bound _ _

theorem expand (lim : Small B b.size)
    (p : ∀ i, Program (n i) (c i) (k i) (m i) D)
    (pos : ∀ i,0<l i) (h : ∀ i,0<m i)
    (hw : ∀ i,(Codec.word (n i)).size ∣ m i) (dvd : ∀ i, m i ∣ l i)
    (M : b.PolyWord m) (L : b.PolyWord l) (N : Small b.size n)
    (code : RowsCode b B (fun i=>(p i).box.rows)) :
    RowsCode b B (fun i=>((p i).expand (pos i) (h i) (hw i) (dvd i)).box.rows) := by
  have hl i := Nat.div_pos (Nat.le_of_dvd (pos i) (dvd i)) (h i)
  have fee : Small b.size (fun i=>(p i).box.fee) :=
    (M.small.mul (priceBound (D:=D) N)).mono fun i=>(p i).fee
  refine (tiled lim (fun i=>(p i).box) hl M (L.div M) code fee).congr ?_
  exact fun i=>congrArg sequence (expandRows (p i) (pos i) (h i) (hw i) (dvd i) (hl i)).symm
#print axioms expand
end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer
variable {F : Venue} {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat} {X : ι→Type} (a : ∀ i,Codec (X i))
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section

open Dense
theorem powerFixed (L : b.PolyWord n) (r : Nat) : b.PolyWord (fun i=>n i^r) := by
  induction r with
  | zero => exact (.wc 1)
  | succ r ih => exact ih.mul L

theorem grading (L : b.PolyWord n) : b.PolyWord (fun i=>Price.grade (n i)) :=
  (L.logarithm L.small).div (.wc 11)

theorem bitSize (L : b.PolyWord n) (N : Small b.size (fun i=>2^n i)) :
    b.PolyWord (fun i=>Price.bits (n i)) := by
  have g := grading L
  have q : b.PolyWord (fun i=>Price.Q (n i)) :=
    g.pow2 (N.mono fun i=>Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (Nat.div_le_self _ _) (Nat.log2_le_self _)))
  have mm := (WordIn.wc 32).mul (powerFixed q 2)
  have cap := (WordIn.wc (2^11)).mul (powerFixed q 4)
  have helpers := ((WordIn.wc 35).mul cap).mul (powerFixed q 3)
  have slots := (WordIn.wc 6).add ((WordIn.wc 2).mul g)
  exact mm.mul ((((mm.sub (.wc 1)).add slots).add (powerFixed q 7)).add helpers)

theorem boundedBits (d : Nat) : ∃ C, ∀ j<d, Price.bits j ≤ C := by
  induction d with
  | zero => exact ⟨0,fun _ h=>by omega⟩
  | succ d ih =>
    obtain ⟨C,h⟩ := ih
    refine ⟨max C (Price.bits d),fun j a=>?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with l|r
    · exact Nat.le_trans (h j l) (Nat.le_max_left _ _)
    · subst j; exact Nat.le_max_right _ _

theorem chartCode (L : b.PolyWord n) (N : Small b.size (fun i=>2^n i)) :
    b.PolyWord (fun i=>(chart (n i)).size) := by
  obtain ⟨C,h⟩ := boundedBits (2^132)
  have bound : Small b.size (fun i=>2^(Price.bits (n i)+n i)) := by
    refine ((Small.const _ (2^C)).mul (N.mul N)).mono ?_
    intro i
    rw [← Nat.pow_add,← Nat.pow_add]
    apply Nat.pow_le_pow_right (by decide)
    by_cases a : 12 ≤ Price.grade (n i)
    · have := Price.fits _ a
      have := Price.decrease _ a
      omega
    · have := h _ (Price.small _ (Nat.lt_of_not_ge a))
      omega
  exact (((bitSize L N).add L).pow2 bound).congr fun i=>(chart_size (n i)).symm
#print axioms chartCode
end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat} {X : ι→Type} (a : ∀ i,Codec (X i))
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section

open Dense
variable {D : Nat}
variable (s : ι→Scalars F.K) (make : ∀ i,Selector (s i) (k i) D) (hd : 22875 ≤ D)
    (pos : ∀ i,0<m i) (hw : ∀ i,(Codec.word (n i)).size ∣ m i)
    (full : ∀ i,12 ≤ Price.grade (n i) → (chart (n i)).size ∣ m i)
theorem overSmall (lim : Small B b.size) (M : b.PolyWord m)
    (L : b.PolyWord n) (N : b.PolyWord (fun i=>2^n i))
    (lt : ∀ i,Price.grade (n i)<12) :
    RowsCode b B (fun i=>(Dense.over (s i) (make i) hd (n i) (m i)
      (pos i) (hw i) (full i)).box.rows) := by
  let z := Codec.nat 1 (by decide)
  have sz : ∀ i,(flat z (n i)).size=2^n i := fun i=>by
    change 1*(Codec.word (n i)).size=_
    rw [Nat.one_mul,word_size]
  have dvd : ∀ i,(flat z (n i)).size∣m i := fun i=>by
    rw [sz,← word_size]
    exact hw i
  have W := N.congr (fun i=>(sz i).symm)
  have cod := direct (fun _=>z) N L W
  have out := expand lim (fun i=>base z (n i) (s i).c (k i) D (lt i)) pos
    (fun i=>(flat z (n i)).pos) (fun _=>Nat.dvd_mul_left _ _) dvd W M L.small (up lim cod)
  refine out.congr ?_
  intro i
  dsimp only [Dense.over]
  rw [dite_eq_right (Nat.not_le_of_gt (lt i))]

theorem overLarge (lim : Small B b.size) (M : b.PolyWord m)
    (L : b.PolyWord n) (N : b.PolyWord (fun i=>2^n i))
    (ge : ∀ i,12 ≤ Price.grade (n i))
    (run : RowsCode b B (fun i=>(build (s i) (make i) hd (n i)).box.rows)) :
    RowsCode b B (fun i=>(Dense.over (s i) (make i) hd (n i) (m i)
      (pos i) (hw i) (full i)).box.rows) := by
  have out := expand lim (fun i=>build (s i) (make i) hd (n i)) pos
    (fun i=>(chart (n i)).pos) (fun _=>Nat.dvd_mul_left _ _) (fun i=>full i (ge i))
    (chartCode L N.small) M L.small run
  refine out.congr ?_
  intro i
  dsimp only [Dense.over]
  rw [dite_eq_left (ge i)]
#print axioms overSmall
#print axioms overLarge
end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat} {X : ι→Type} (a : ∀ i,Codec (X i))
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section

open Dense
variable {D : Nat}
variable (s : ι→Scalars F.K) (make : ∀ i,Selector (s i) (k i) D) (hd : 22875 ≤ D)
    (pos : ∀ i,0<m i) (hw : ∀ i,(Codec.word (n i)).size ∣ m i)
    (full : ∀ i,12 ≤ Price.grade (n i) → (chart (n i)).size ∣ m i)

theorem overNative (lim : Small B b.size) (M : b.PolyWord m)
    (L : b.PolyWord n) (N : b.PolyWord (fun i=>2^n i))
    (run : ∀ {κ : Type} (u : κ→ι), (∀ i,12 ≤ Price.grade (n (u i))) →
      RowsCode (b.along u) (fun i=>B (u i))
        (fun i=>(build (s (u i)) (make (u i)) hd (n (u i))).box.rows)) :
    RowsCode b B (fun i=>(Dense.over (s i) (make i) hd (n i) (m i)
      (pos i) (hw i) (full i)).box.rows) := by
  let f i := 12-Price.grade (n i)
  have T : b.PolyWord f := (WordIn.wc 12).sub (grading L)
  refine PolyCan.testz (up lim T.dry) ?_ ?_
  · let u := Subtype.val (p:=fun i=>f i=0)
    have g : (b.along u).FreeReads b u := .along b u
    have ge : ∀ i,12 ≤ Price.grade (n (u i)) := fun i=>Nat.sub_eq_zero_iff_le.mp i.property
    exact overLarge (fun i=>s (u i)) (fun i=>make (u i)) hd
      (fun i=>pos (u i)) (fun i=>hw (u i)) (fun i=>full (u i))
      (lim.reindex u) (M.transfer g) (L.transfer g) (N.transfer g) ge (run u ge)
  · let u := Subtype.val (p:=fun i=>f i≠0)
    have g : (b.along u).FreeReads b u := .along b u
    exact overSmall (fun i=>s (u i)) (fun i=>make (u i)) hd
      (fun i=>pos (u i)) (fun i=>hw (u i)) (fun i=>full (u i))
      (lim.reindex u) (M.transfer g) (L.transfer g) (N.transfer g)
      (fun i=>Nat.lt_of_not_ge (fun h=>i.property (Nat.sub_eq_zero_of_le h)))

theorem siblingNative (hm : ∀ i,2^(2*n i) ∣ m i)
    (lim : Small B b.size) (M : b.PolyWord m) (L : b.PolyWord n)
    (run : ∀ {κ : Type} (u : κ→ι), (∀ i,12 ≤ Price.grade (n (u i))) →
      RowsCode (b.along u) (fun i=>B (u i))
        (fun i=>(build (s (u i)) (make (u i)) hd (n (u i))).box.rows)) :
    RowsCode b B (fun i=>(sibling (s i) (make i) hd (n i) (m i)
      (pos i) (hm i)).box.rows) := by
  have N := L.pow2 (M.small.mono fun i=>by
    rw [← word_size]
    exact Nat.le_of_dvd (pos i) (sibling_word (hm i)))
  unfold sibling
  exact overNative s make hd pos (fun i=>sibling_word (hm i)) _ lim M L N run
#print axioms siblingNative
end
end HalitZiyaKARTALNative71.DenseCode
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

variable {B : ι→Nat}
abbrev Children (n : ι→Nat) := ∀ i j,0<j→j≤n i→List Row
def cells (y : Children n) (i : ι) (k : Nat) :=
  if h : k<n i then y i (k+1) (Nat.succ_pos _) h else []
abbrev Cycle (b : Bench mode ι) (n : ι→Nat) (y : Children n) :=
  climbing b n (cells y)

structure Available (b : Bench mode ι) (B : ι→Nat) (v : ι→Nat→List Row) (n : ι→Nat) : Prop where
  code : Table b B v n

variable {v : ι→Nat→List Row} {y : Children n}

theorem Available.via (Y : Available b B v n) (p : c.PolyReads b u)
    (lim : Small (fun j=>B (u j)) c.size) :
    Available c (fun j=>B (u j)) (fun j=>v (u j)) (fun j=>n (u j)) := by
  exact ⟨Can.pipe (PolyCan.weaken p.whtInputs lim (Small.self _))
    (PolyCan.weaken (Y.code.reindex u) (Small.self _) p.size)⟩

theorem Available.read (lim : Small B b.size) (Y : Available b B v n)
    (M : b.PolyWord m) (hj : ∀ i,0<m i) (lt : ∀ i,m i≤n i) :
    Rows b B (fun i=>v i (m i-1)) :=
  tableRead lim Y.code (M.sub (.wc 1)) fun i=>by have := hj i;have := lt i;omega

theorem sameCell (p : ι→Nat) (j : ι→Nat) (pos : ∀ i,0<j i)
    (lt : ∀ i,j i≤p i) (le : ∀ i,p i≤n i) :
    ∀ i,cells y i (j i-1)=y i (j i) (pos i) (Nat.le_trans (lt i) (le i)) := by
  intro i
  have := pos i
  have h := Nat.le_trans (lt i) (le i)
  unfold cells
  rw [dite_eq_left (by omega)]
  have eq {a b : Nat} (e : a=b) (x : 0<a) (u : a≤n i) (z : 0<b) (v : b≤n i) :
      y i a x u = y i b z v := by subst b;rfl
  exact eq (Nat.sub_add_cancel this) _ _ _ _

theorem inCycle (b : Bench mode ι) (B : ι→Nat) (y : Children n) :
    Available (Cycle b n y) (fun i=>B i.i) (fun i=>cells y i.i) (fun i=>i.j) :=
  ⟨Can.second.snd⟩

theorem allHeights (lim : Small B b.size) (N : b.PolyWord n)
    (step : Rows (Cycle b n y) (fun d=>B d.i)
      (fun d=>y d.i (d.j+1) (Nat.succ_pos _) d.hj)) :
    Available b B (cells y) n :=
  ⟨makeTable lim N (step.congr (fun d=>by
    change sequence _ = sequence (cells y d.i d.j)
    rw [cells,dite_eq_left d.hj]))⟩
#print axioms allHeights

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

variable {B : ι→Nat} {y : Children n}
def Earlier (b : Bench mode ι) (B : ι→Nat) (n : ι→Nat)
    (row : ∀ i j,0<j→j<n i→List Row) :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι},
    c.PolyReads b u → c.size=(fun i=>b.size (u i)) →
    ∀ j:κ→Nat, ∀ (hj : ∀ i,0<j i) (lt : ∀ i,j i<n (u i)), c.PolyWord j →
      Rows c (fun i=>B (u i)) (fun i=>row (u i) (j i) (hj i) (lt i))

theorem past (lim : Small B b.size) (y : Children n) :
    Earlier (Cycle b n y) (fun i=>B i.i) (fun i=>i.j+1)
      (fun i j hj lt=>y i.i j hj (Nat.le_trans (Nat.le_of_lt lt) i.hj)) := by
  intro κ c u link size j hj lt J0
  have lm : Small (fun i=>B (u i).i) c.size := by
    rw [size];exact lim.reindex fun i=>(u i).i
  have r := (inCycle b B y).via link lm
  have low (i:κ) : j i≤(u i).j := Nat.le_of_lt_succ (lt i)
  refine (r.read lm J0 hj low).congr ?_
  intro i
  apply congrArg sequence
  dsimp only
  rw [cells,dite_eq_left (Nat.lt_of_le_of_lt (Nat.sub_le ..) (Nat.lt_of_le_of_lt (low i) (u i).hj))]
  have eq {a b : Nat} (e : a=b) (x : 0<a) (p : a≤n (u i).i) (z : 0<b) (w : b≤n (u i).i) :
      y (u i).i a x p = y (u i).i b z w := by subst b;rfl
  exact eq (Nat.sub_add_cancel (hj i)) _ _ _ _

#print axioms past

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

variable {B : ι→Nat}
theorem runHeights (lim : Small B b.size) (N : b.PolyWord n)
    (y : Children n) (pos : ∀ i,0<n i)
    (step : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι} {h : κ→Nat},
      c.PolyReads b u → c.size=(fun i=>b.size (u i)) →
      ∀ (hp : ∀ i,0<h i) (hl : ∀ i,h i≤n (u i)), c.PolyWord h →
      Earlier c (fun i=>B (u i)) h (fun i j hj lt=>
        y (u i) j hj (Nat.le_trans (Nat.le_of_lt lt) (hl i))) →
      Rows c (fun i=>B (u i)) (fun i=>y (u i) (h i) (hp i) (hl i))) :
    Rows b B (fun i=>y i (n i) (pos i) (Nat.le_refl _)) := by
  have a : (Cycle b n y).PolyReads b During.i :=
    .climbs (t:=tapeTy) b n (fun i=>stack (cells y i))
  have J : (Cycle b n y).PolyWord (fun i=>i.j+1) :=
    (Bench.climbIndex (t:=tapeTy) N (fun i=>stack (cells y i))).add (.wc 1)
  have Y := step (h:=fun i:During n=>i.j+1) a rfl (fun _=>Nat.succ_pos _)
    (fun i=>i.hj) J (past lim y)
  have table := allHeights lim N (y:=y) Y
  exact (table.read lim N pos (fun _=>Nat.le_refl _)).congr fun i=>congrArg sequence
    (sameCell (y:=y) n n pos (fun _=>Nat.le_refl _) (fun _=>Nat.le_refl _) i)
#print axioms runHeights

end
end HalitZiyaKARTALNative71.Cold
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat} {X : ι→Type} (a : ∀ i,Codec (X i))
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section

open Dense
variable {D : Nat}
variable (s : ι→Scalars F.K) (make : ∀ i,Selector (s i) (k i) D) (hd : 22875 ≤ D)

def Prev (b : Bench mode ι) (B n : ι→Nat) :=
  ∀ {κ : Type} {r : Bench mode κ} {u : κ→ι},
    r.PolyReads b u → r.size=(fun i=>b.size (u i)) →
    ∀ (j : κ→Nat), (∀ i,j i<n (u i)) → r.PolyWord j →
    RowsCode r (fun i=>B (u i)) (fun i=>(build (s (u i)) (make (u i)) hd (j i)).box.rows)

def Step (b : Bench mode ι) (B n : ι→Nat) :=
  ∀ {κ : Type} {r : Bench mode κ} {u : κ→ι} {j : κ→Nat},
    r.PolyReads b u → r.size=(fun i=>b.size (u i)) →
    (∀ i,j i≤n (u i)) → r.PolyWord j →
    Prev (fun i=>s (u i)) (fun i=>make (u i)) hd r (fun i=>B (u i)) j →
    RowsCode r (fun i=>B (u i)) (fun i=>(build (s (u i)) (make (u i)) hd (j i)).box.rows)

theorem memo (lim : Small B b.size) (L : b.PolyWord n) (step : Step s make hd b B n) :
    RowsCode b B (fun i=>(build (s i) (make i) hd (n i)).box.rows) := by
  let W i := n i+1
  let y : Cold.Children W := fun i j _ _=>(build (s i) (make i) hd (j-1)).box.rows
  refine Cold.runHeights lim (L.add (.wc 1)) y (fun _=>Nat.succ_pos _) ?_
  intro κ r u h link same hp hl H old
  refine step (j:=fun i=>h i-1) link same (fun i=>Nat.sub_le_iff_le_add.mpr (hl i))
    (H.sub (.wc 1)) ?_
  intro ρ c f path eq j lt J
  exact old path eq (fun i=>j i+1) (fun _=>Nat.succ_pos _)
    (fun i=>by have t : j i<h (f i)-1 := lt i; omega) (J.add (.wc 1))
#print axioms memo
end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer
variable {F : Venue} {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat} {X : ι→Type} (a : ∀ i,Codec (X i))
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section

open Dense

theorem width (axis : Axis) (L : b.PolyWord n) (N : Small b.size (fun i=>2^n i)) :
    b.PolyWord (fun i=>axis.width (n i)) := by
  have g := grading L
  have q : b.PolyWord (fun i=>Price.Q (n i)) :=
    g.pow2 (N.mono fun i=>Nat.pow_le_pow_right (by decide)
      (Nat.le_trans (Nat.div_le_self _ _) (Nat.log2_le_self _)))
  have mm := (WordIn.wc 32).mul (powerFixed q 2)
  have cap := (WordIn.wc (2^11)).mul (powerFixed q 4)
  have helpers := ((WordIn.wc 35).mul cap).mul (powerFixed q 3)
  cases axis
  · exact mm.mul (mm.sub (.wc 1))
  · exact mm.mul (powerFixed q 7)
  · exact mm.mul helpers
#print axioms width
end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat} {X : ι→Type} (a : ∀ i,Codec (X i))
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section

open Dense
variable {D : Nat}
variable (s : ι→Scalars F.K) (make : ∀ i,Selector (s i) (k i) D) (hd : 22875 ≤ D)


def feeding (s : Scalars F.K) {k D : Nat} (r : Selector s k D)
    (d : 22875 ≤ D) (n : Nat) (a : 12 ≤ Price.grade n) (q : Axis) :=
  provide n a (fun j _=>build s r d j) q

variable (a0 : ∀ i,12 ≤ Price.grade (n i)) (q : Axis)

theorem feedLarge (lim : Small B b.size) (L : b.PolyWord n)
    (N : Small b.size (fun i=>2^n i))
    (big : ∀ i,12 ≤ Price.grade (q.width (n i)))
    (run : RowsCode b B (fun i=>(build (s i) (make i) hd (q.width (n i))).box.rows)) :
    RowsCode b B (fun i=>(feeding (s i) (make i) hd (n i) (a0 i) q).box.rows) := by
  have W := width q L N
  have V : Small b.size (fun i=>2^q.width (n i)) :=
    N.mono fun i=>Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (q.smaller _ (a0 i)))
  have out := expand lim (fun i=>build (s i) (make i) hd (q.width (n i)))
    (fun i=>(chart (n i)).pos) (fun i=>(chart (q.width (n i))).pos)
    (fun _=>Nat.dvd_mul_left _ _) (fun i=>q.room_for (n i) (a0 i) (big i))
    (chartCode W V) (chartCode L N) W.small run
  refine out.congr ?_
  intro i
  dsimp only [feeding,provide]
  rw [dite_eq_left (big i)]

theorem feedSmall (lim : Small B b.size) (L : b.PolyWord n)
    (N : Small b.size (fun i=>2^n i))
    (small : ∀ i, Price.grade (q.width (n i))<12) :
    RowsCode b B (fun i=>(feeding (s i) (make i) hd (n i) (a0 i) q).box.rows) := by
  have W := width q L N
  have V := W.pow2 (N.mono fun i=>Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (q.smaller _ (a0 i))))
  have M := (chartCode L N).congr (fun i=>(q.dim (n i)).symm)
  have out := direct (fun i=>q.outer (n i)) V W M
  refine (up lim out).congr ?_
  intro i
  dsimp only [feeding,provide]
  rw [dite_eq_right (Nat.not_le_of_gt (small i))]
  exact congrArg sequence (castRows (base (q.outer (n i)) (q.width (n i))
    (s i).c (k i) D (small i)) (q.dim (n i))).symm
#print axioms feedSmall
#print axioms feedLarge
end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat} {X : ι→Type} (a : ∀ i,Codec (X i))
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section

open Dense
variable {D : Nat}
variable (s : ι→Scalars F.K) (make : ∀ i,Selector (s i) (k i) D) (hd : 22875 ≤ D)



theorem feed (a0 : ∀ i,12 ≤ Price.grade (n i)) (q : Axis)
    (lim : Small B b.size) (L : b.PolyWord n)
    (N : Small b.size (fun i=>2^n i)) (prev : Prev s make hd b B n) :
    RowsCode b B (fun i=>(feeding (s i) (make i) hd (n i) (a0 i) q).box.rows) := by
  have W := width q L N
  let f i := 12-Price.grade (q.width (n i))
  have T : b.PolyWord f := (WordIn.wc 12).sub (grading W)
  refine PolyCan.testz (up lim T.dry) ?_ ?_
  · let u := Subtype.val (p:=fun i=>f i=0)
    have g : (b.along u).FreeReads b u := .along b u
    have ge : ∀ i,12 ≤ Price.grade (q.width (n (u i))) := fun i=>Nat.sub_eq_zero_iff_le.mp i.property
    exact feedLarge (fun i=>s (u i)) (fun i=>make (u i)) hd (fun i=>a0 (u i)) q
      (lim.reindex u) (L.transfer g) (N.reindex u) ge
      (prev (.along b u) rfl _ (fun i=>q.smaller _ (a0 (u i))) (W.transfer g))
  · let u := Subtype.val (p:=fun i=>f i≠0)
    have g : (b.along u).FreeReads b u := .along b u
    exact feedSmall (fun i=>s (u i)) (fun i=>make (u i)) hd (fun i=>a0 (u i)) q
      (lim.reindex u) (L.transfer g) (N.reindex u)
      (fun i=>Nat.lt_of_not_ge (fun h=>i.property (Nat.sub_eq_zero_of_le h)))
#print axioms feed
end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat} {X : ι→Type} (a : ∀ i,Codec (X i))
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section

open Dense
variable {D : Nat}
variable (s : ι→Scalars F.K) (make : ∀ i,Selector (s i) (k i) D) (hd : 22875 ≤ D)


def Node (b : Bench mode ι) (B n : ι→Nat) :=
  ∀ {κ : Type} {r : Bench mode κ} {u : κ→ι} {j : κ→Nat},
    r.PolyReads b u → r.size=(fun i=>b.size (u i)) →
    (∀ i,j i≤n (u i)) → r.PolyWord j →
    ∀ a0 : ∀ i,12 ≤ Price.grade (j i),
    (∀ q : Axis, RowsCode r (fun i=>B (u i))
      (fun i=>(feeding (s (u i)) (make (u i)) hd (j i) (a0 i) q).box.rows)) →
    RowsCode r (fun i=>B (u i)) (fun i=>(grow (s (u i)) (make (u i)) (j i)
      (a0 i) (fun l _=>build (s (u i)) (make (u i)) hd l) hd).box.rows)

theorem smallBuild (lim : Small B b.size) (L : b.PolyWord n) (N : Small b.size (fun i=>2^n i))
    (small : ∀ i,Price.grade (n i)<12) :
    RowsCode b B (fun i=>(build (s i) (make i) hd (n i)).box.rows) := by
  have run := direct (fun i=>slice (n i)) (L.pow2 N) L (chartCode L N)
  refine (up lim run).congr ?_
  intro i
  dsimp only
  rw [build]
  erw [dite_eq_right (Nat.not_le_of_gt (small i))]
  rfl

theorem largeBuild (a0 : ∀ i,12 ≤ Price.grade (n i))
    (code : RowsCode b B (fun i=>(grow (s i) (make i) (n i) (a0 i)
      (fun l _=>build (s i) (make i) hd l) hd).box.rows)) :
    RowsCode b B (fun i=>(build (s i) (make i) hd (n i)).box.rows) := by
  refine code.congr ?_
  intro i
  dsimp only
  conv => rhs; rw [build]
  erw [dite_eq_left (a0 i)]
#print axioms smallBuild
#print axioms largeBuild
end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat} {X : ι→Type} (a : ∀ i,Codec (X i))
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section

open Dense
variable {D : Nat}
variable (s : ι→Scalars F.K) (make : ∀ i,Selector (s i) (k i) D) (hd : 22875 ≤ D)



theorem builder (lim : Small B b.size) (L : b.PolyWord n) (N : Small b.size (fun i=>2^n i))
    (node : Node s make hd b B n) :
    RowsCode b B (fun i=>(build (s i) (make i) hd (n i)).box.rows) := by
  refine memo s make hd lim L ?_
  intro κ r u j read size lt J prev
  have LM : Small (fun i=>B (u i)) r.size := by rw [size];exact lim.reindex u
  have V : Small r.size (fun i=>2^j i) := by
    rw [size]
    exact (N.reindex u).mono fun i=>Nat.pow_le_pow_right (by decide) (lt i)
  let f i := 12-Price.grade (j i)
  have T : r.PolyWord f := (WordIn.wc 12).sub (grading J)
  refine PolyCan.testz (up LM T.dry) ?_ ?_
  · let v := Subtype.val (p:=fun i=>f i=0)
    let p := fun i=>u (v i)
    have g : (r.along v).FreeReads r v := .along r v
    have a : (r.along v).PolyReads r v := .along r v
    have ge : ∀ i,12 ≤ Price.grade (j (v i)) := fun i=>Nat.sub_eq_zero_iff_le.mp i.property
    have eq : (r.along v).size=(fun i=>b.size (p i)) :=
      congrArg (fun w i=>w (v i)) size
    have old : Prev (fun i=>s (p i)) (fun i=>make (p i)) hd (r.along v)
        (fun i=>B (p i)) (fun i=>j (v i)) := by
      intro ρ c w path ok m short M
      exact prev (path.next a) ok m short M
    refine largeBuild (b:=r.along v) (B:=fun i=>B (p i)) (fun i=>s (p i)) (fun i=>make (p i)) hd ge ?_
    refine node (a.next read) eq (fun i=>lt (v i)) (J.transfer g) ge ?_
    exact fun q=>feed (fun i=>s (p i)) (fun i=>make (p i)) hd ge q
      (LM.reindex v) (J.transfer g) (V.reindex v) old
  · let v := Subtype.val (p:=fun i=>f i≠0)
    have g : (r.along v).FreeReads r v := .along r v
    exact smallBuild (fun i=>s (u (v i))) (fun i=>make (u (v i))) hd
      (LM.reindex v) (J.transfer g) (V.reindex v)
      (fun i=>Nat.lt_of_not_ge (fun h=>i.property (Nat.sub_eq_zero_of_le h)))
#print axioms builder
end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.DenseCode
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat} {X : ι→Type} (a : ∀ i,Codec (X i))
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section

open Dense
variable {D : Nat}
variable (s : ι→Scalars F.K) (make : ∀ i,Selector (s i) (k i) D) (hd : 22875 ≤ D)
    (pos : ∀ i,0<m i) (hw : ∀ i,(Codec.word (n i)).size ∣ m i)
    (full : ∀ i,12 ≤ Price.grade (n i) → (chart (n i)).size ∣ m i)


theorem siblingFromNode (hm : ∀ i,2^(2*n i) ∣ m i)
    (lim : Small B b.size) (M : b.PolyWord m) (L : b.PolyWord n)
    (node : Node s make hd b B n) :
    RowsCode b B (fun i=>(sibling (s i) (make i) hd (n i) (m i)
      (pos i) (hm i)).box.rows) := by
  refine siblingNative s make hd pos hm lim M L ?_
  intro κ u _
  have g : (b.along u).FreeReads b u := .along b u
  have N : Small b.size (fun i=>2^n i) := M.small.mono fun i=>by
    rw [← word_size]
    exact Nat.le_of_dvd (pos i) (sibling_word (hm i))
  refine builder (fun i=>s (u i)) (fun i=>make (u i)) hd (lim.reindex u)
    (L.transfer g) (N.reindex u) ?_
  intro ρ c f j read same lt J a programs
  exact node (read.next (.along b u)) same lt J a programs
#print axioms siblingFromNode
end
end HalitZiyaKARTALNative71.DenseCode
end
