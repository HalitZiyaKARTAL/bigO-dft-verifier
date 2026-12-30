prelude
import Submission.HalitZiyaKARTAL_31_SignedSweepsAndFrozenLayouts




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
structure Batch (b : Bench mode ι) (B : ι→Nat) (xs : ∀ i,Leg.Batch (q i) (k i) (z i) F.K) : Prop where
  program : Routed b B (fun i=>Leg.build (xs i))
  count : Small b.size (fun i=>(xs i).length)
  send : ∀ {κ : Type} (u : κ→ι) {p₀ : κ→Nat},
    (ambient (b.along u) (fun i=>B (u i))).WordIn (b.along u).size p₀ →
    ∀ (pos : ∀ i,0<size (q (u i)) (z (u i))),
      let a := b.along u
      let y i := retain (q (u i)) (z (u i)) (pos i)
      let t := a.scan (fun i=>size (q (u i)) (z (u i)))
      PolyCan mode (fun j=>B (u j.i)) t.size t.tray edgesTy t.env
        (fun j=>edges (Leg.send ((y j.i).read j.j) (xs (u j.i)) (p₀ j.i)))
variable {xs : ∀ i,Leg.Batch (q i) (k i) (z i) F.K}

theorem sendSize {q : Codec Control} {k : Nat} {z : Route.Set} (y : Control)
    (xs : Leg.Batch q k z F.K) (p₀ : Nat) : (Leg.send y xs p₀).length≤xs.length := by
  induction xs generalizing p₀ with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [Leg.send,List.length_cons]
    split
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.le_succ_of_le (ih _)
theorem nil (lim : Small B b.size) :
    Batch (q:=q) (k:=k) (z:=z) b B (fun _=>[]) := by
  refine ⟨⟨?_⟩,Small.const _ 0,?_⟩
  · intro κ u p₀ _
    exact ⟨(blank (b:=b.along u) (lim.reindex u)).congr (fun _=>rfl),Small.const _ 0⟩
  · intro κ u p₀ _ pos
    let m i := size (q (u i)) (z (u i))
    exact (up (b:=(b.along u).scan m) (lim.reindex (fun j:During m=>u j.i)) noEdge).congr (fun _=>rfl)

theorem Batch.cons (tail : Batch b B xs) (lim : Small B b.size) (src : Mask b q z)
    (dest : Mask b q (fun i=>(v i).dst)) (t : Mask b q (fun i=>(v i).gate))
    (s : Small b.size (fun i=>(v i).body.fee))
    (a : RowsCode b B (fun i=>(v i).body.rows)) :
    Batch b B (fun i=>v i::xs i) := by
  have head := legReady (v:=v) lim src dest t s a
  refine ⟨head.join tail.program lim,tail.count.add (Small.const _ 1),?_⟩
  intro κ u ptr p₀ pos
  let m i := size (q (u i)) (z (u i))
  let f (i : During m) := u i.i
  let g := b.along u
  let C i := B (u i)
  let y (i : During m) := (retain (q (f i)) (z (f i)) (pos i.i)).read i.j
  let r := PolyReads.along b u
  let l := (PolyReads.scan g m).next r
  have idx := (src.pull l).route.readRaw (fun i=>pos i.i) (scanIndex (draw r src.route.size))
  have hit := readFlag (x:=y) (t.pull l) idx (fun i=>((retain _ _ (pos i.i)).valid _ i.hj).1)
  have rank := (dest.pull l).route.rank (z:=y) idx
  have skip := p₀.add ((head.emit u p₀).length (lim.reindex u))
  let nxt (i : κ) := ptr i + ((v (u i)).code (ptr i)).length
  let terms (j : During m) := Leg.send (y j) (xs (f j)) (nxt j.i)
  let es (j : During m) : List (Port.Edge F.K) :=
    if (v (f j)).gate (y j) then [⟨nxt j.i,Route.rank (q (f j)) (v (f j)).dst (y j),1,0⟩] else []
  have e := branchEdge (lim.reindex f) hit (skip.transfer (.scan (ambient g C) m)) rank
  refine (Active.append (t:=edgeTy) edge (ys:=es) (zs:=terms) (lim.reindex f)
    e (tail.send u skip pos) ((Small.const _ 1).mono ?_)
    ((tail.count.reindex f).mono fun i=>sendSize _ _ _)).congr ?_
  · intro i;unfold es;split <;>simp
  · intro i
    apply congrArg edges
    dsimp only [es,terms,Leg.send,nxt,f,y]
    split <;>rfl
#print axioms Batch.cons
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
variable {xs : ∀ i,Leg.Batch (q i) (k i) (z i) F.K}
theorem Batch.run (a : Batch b B xs) (lim : Small B b.size) (src : Mask b q z) :
    RowsCode b B (fun i=>(Leg.combine (xs i)).rows) := by
  let live i := 0<size (q i) (z i)
  let r := restricted b live
  let f (i:{i//live i}) := i.val
  have h (i:{i//live i}) := i.property
  have last := plain (lim.reindex f) h (draw r src.route.size)
    (fun i=>(Leg.last (xs (f i)) (h i)).edges) (a.send f (.wc 0) h)
  have w := a.program.emit f (.wc 0)
  refine byPos lim src.route.size ?_ ?_
  · refine (Active.append (t:=rowTy) opcode (ys:=fun i=>Leg.build (xs (f i)) 0)
      (zs:=fun i=>[Leg.last (xs (f i)) (h i)]) (lim.reindex f)
      w.code last w.short (Small.const _ 1)).congr ?_
    intro i
    dsimp only [Leg.combine];erw [dite_eq_left i.property];rfl
  · intro i e
    rw [Leg.combine,dite_eq_right e];rfl
open PaperCompact.LocalSum
theorem boundFee {J : Type} {view : Control→J} {s : Homes view F.K}
    {c : F.K} {q₀ : Codec Control} {k₀ L : Nat} (u : Homes.Fast s q₀ k₀ c L)
    (p₀ : Path) (d j : Nat) :
    (u.compiled p₀ j d).fee+(2*L+11)*q₀.size ≤ 2^j*((2*L+11)*q₀.size) := by
  let C := (2*L+11)*q₀.size
  induction j generalizing p₀ d with
  | zero => rw [Homes.Fast.compiled,Nat.pow_zero,Nat.one_mul];exact Nat.le_of_eq (Nat.zero_add _)
  | succ j ih =>
    have a := ih (false::p₀) (next d)
    have e := ih (true::p₀) (next d)
    rw [Homes.Fast.compiled,Nat.pow_succ,Nat.mul_comm (2^j) 2,Nat.mul_assoc]
    split
    · change 0+C≤2*(2^j*C);unfold C;omega
    split
    · next hp =>
      have eq (y : Control) (_ : q₀.ok y) (_ : s.zone p₀ d y=true) :
          (Leg.send y (u.list p₀ d hp (fun t=>u.compiled (t::p₀) j (next d))) 0).length=2 := by
        cases l : s.mark p₀ d false y <;> cases r : s.mark p₀ d true y <;>
          simp only [Homes.Fast.list,Leg.send,Homes.Fast.marked,Homes.Fast.deeper,l,r,
            Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_nil]
      apply Nat.le_trans (Nat.add_le_add_right (Leg.invoice _ eq) _)
      have fm (t : Bool) := Nat.le_trans (u.scans p₀ d t hp) (Nat.mul_le_mul_left L (Outer.below q₀ _))
      have := fm false;have := fm true
      have := Outer.below q₀ (s.mark p₀ d false)
      have := Outer.below q₀ (s.mark p₀ d true)
      have := Outer.below q₀ (s.deeper p₀ d false)
      have := Outer.below q₀ (s.deeper p₀ d true)
      have := Outer.below q₀ (s.zone p₀ d)
      simp only [Homes.Fast.list,Leg.cost,Homes.Fast.marked,Homes.Fast.deeper,Port.Box.fee] at a e ⊢
      have scale : 2*(L*q₀.size)+11*q₀.size=(2*L+11)*q₀.size := by rw [Nat.add_mul,Nat.mul_assoc]
      omega
    · change 0+C≤2*(2^j*C);unfold C;omega
#print axioms Batch.run
#print axioms boundFee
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
open PaperCompact.LocalSum Route
variable {v : ι→Engine F.K} {p₀ : ι→Path} {d j : ι→Nat}
theorem Input.fee (a : Input b B v) (H : b.PolyWord (fun i=>2^j i)) :
    Small b.size (fun i=>((v i).body (p₀ i) (j i) (d i)).fee) :=
  (H.small.mul ((((Small.const _ 2).mul a.bound).add (Small.const _ 11)).mul a.raw.small)).mono
    fun i=>Nat.le_trans (Nat.le_add_right _ _) (boundFee (v i).fast _ _ _)

theorem Input.step (a : Input b B v) (p₀ : ι→Path)
    (dep : ∀ i,(p₀ i).length+(j i+1)=(v i).height)
    (P : b.PolyWord (fun i=>Raw.number (p₀ i))) (D : b.PolyWord d)
    (J : b.PolyWord j) (H : b.PolyWord (fun i=>2^j i))
    (child : ∀ t,RowsCode b B (fun i=>((v i).body (t::p₀ i) (j i) (next (d i))).rows)) :
    RowsCode b B (fun i=>((v i).body (p₀ i) (j i+1) (d i)).rows) := by
  have h (i : ι) : (p₀ i).length<(v i).height := by have := dep i;omega
  have A : b.PolyWord (fun i=>(p₀ i).length) :=
    (a.height.sub (J.add (.wc 1))).congr fun i=>by have := dep i;omega
  have N : b.PolyWord (fun i=>2^(j i+1)) := (H.mul (.wc 2)).congr fun i=>by rw [Nat.pow_succ]
  have src := a.gates (p₀:=p₀) P (fun i=>Nat.le_of_lt (h i))
    (N.congr (fun i=>congrArg (2^·) (by have := dep i;omega))) D
  have Q (t : Bool) {x : ι→Nat} (X : b.PolyWord x) :
      Mask b (fun i=>(v i).q) (fun i=>(v i).zone (t::p₀ i) (x i)) := by
    refine a.gates (p₀:=fun i=>t::p₀ i) ?_ ?_ ?_ X
    · exact (((WordIn.wc 2).mul P).add (.wc t.toNat)).congr fun _=>rfl
    · intro i;rw [List.length_cons];exact h i
    · refine H.congr (fun i=>congrArg (2^·) ?_)
      rw [List.length_cons];have := dep i;omega
  let mark (t : Bool) (i : ι) := (v i).fast.marked (p₀ i) (d i) (h i) t
  let deep (t : Bool) (i : ι) := Homes.Fast.deeper (p₀ i) (d i) (h i) t
    ((v i).body (t::p₀ i) (j i) (next (d i)))
  have ms (t : Bool) : Mask b (fun i=>(v i).q) (fun i=>(v i).mark (p₀ i) (d i) t) :=
    Q (!t) (markCode D)
  have fill (t : Bool) {xs : ∀ i,Leg.Batch (v i).q (v i).k ((v i).zone (p₀ i) (d i)) F.K}
      (tail : Batch b B xs) : Batch b B (fun i=>mark t i::deep t i::xs i) := by
    have small : Small b.size (fun i=>(mark t i).body.fee) :=
      (a.bound.mul (ms t).route.size.small).mono fun i=>(v i).fast.scans _ _ _ (h i)
    have head := a.mark p₀ d t h P D A
      (H.congr fun i=>congrArg (2^·) (by have := dep i;omega)) (ms t)
    have dd := tail.cons (v:=deep t) a.lim src (Q t (deepCode D)) (ms t).neg
      (a.fee (p₀:=fun i=>t::p₀ i) (d:=fun i=>next (d i)) (j:=j) H) (child t)
    exact dd.cons (v:=mark t) a.lim src (ms t) (ms t) small head
  have all := (fill false (fill true (nil a.lim))).run a.lim src
  refine select a.lim (Decides.lt N D) ?_ ?_
  · refine (blank (b:=b.onlyWhere (fun i=>2^(j i+1)<d i)) (a.lim.reindex Subtype.val)).congr ?_
    intro i;dsimp only [Engine.body];rw [Homes.Fast.compiled,ite_eq_left i.property];rfl
  · refine (all.reindex (fun i:{i//¬2^(j i+1)<d i}=>i.val)).congr ?_
    intro i
    dsimp only [Engine.body]
    rw [Homes.Fast.compiled,ite_eq_right i.property]
    erw [dite_eq_left (h i.val)]
    rfl
#print axioms Input.step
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
open PaperCompact.LocalSum
def Engine.atPath (t : Engine F.K) (j k : Nat) := Raw.owner (t.height-j) k
def Engine.radius (t : Engine F.K) (d j : Nat) := nextD d (t.height-j)
def Engine.layer (t : Engine F.K) (d j k : Nat) : List Row :=
  (t.body (t.atPath j k) j (t.radius d j)).rows
theorem Engine.lower (t : Engine F.K) (d j k : Nat) (h : j+1≤t.height) (x : Bool) :
    t.layer d j (2*k+x.toNat) = (t.body (x::t.atPath (j+1) k) j (next (t.radius d (j+1)))).rows := by
  have a : t.height-j=t.height-(j+1)+1 := by omega
  have c : decide ((2*k+x.toNat)%2=1)=x := by cases x <;> simp <;> omega
  have e : (2*k+x.toNat)/2=k := by cases x <;> simp <;>omega
  unfold layer radius atPath;rw [a,Raw.owner,c,e,nextD]
def shelf (t : Engine F.K) (d j : Nat) : shelfTy.Cell :=
  Tape.tab (2^(t.height-j)) (fun k=>sequence (t.layer d j k))
abbrev ShelfCode (b : Bench mode ι) (B : ι→Nat) (u : ι→Engine F.K) (r j : ι→Nat) :=
  PolyCan mode B b.size b.tray shelfTy b.env (fun i=>shelf (u i) (r i) (j i))
variable {u : ι→Engine F.K} {r j : ι→Nat}
theorem Supply.fan (a : Supply b B u) (J : b.PolyWord j) :
    b.PolyWord (fun i=>2^((u i).height-j i)) := by
  have e := a.self.height.sub J
  exact e.twoPow e.small (a.self.leaves.small.mono fun _=>Nat.pow_le_pow_right
    (by decide : 0<2) (Nat.sub_le _ _))
theorem Supply.bottom (a : Supply b B u) (r : ι→Nat)
    : ShelfCode b B u r (fun _=>0) := by
  let sz i := 2^((u i).height-0)
  have H := a.fan (.wc 0)
  have l := a.self.lim
  refine PolyCan.tab (t:=.a rowTy) (v:=fun i k=>sequence ((u i).layer (r i) 0 k))
    (up l H.dry) ?_ (H.small.trans l) H.small
  refine (blank (b:=b.scan sz) (l.reindex During.i)).congr ?_
  intro i
  dsimp only [Engine.layer,Engine.body]
  rw [Homes.Fast.compiled];rfl
theorem Supply.advance (a : Supply b B u) (r : ι→Nat)
    (D : b.PolyWord r) (J : b.PolyWord j) (lt : ∀ i,j i<(u i).height)
    (prev : ShelfCode b B u r j) : ShelfCode b B u r (fun i=>j i+1) := by
  have h := a.self.height
  have n := h.sub (J.add (.wc 1))
  have H := a.fan (J.add (.wc 1))
  have l := a.self.lim
  have A := J.twoPow J.small (a.self.leaves.small.mono fun i=>Nat.pow_le_pow_right
    (by decide : 0<2) (Nat.le_of_lt (lt i)))
  refine PolyCan.tab (t:=.a rowTy) (v:=fun i k=>sequence ((u i).layer (r i) (j i+1) k))
    (up l H.dry) ?_ (H.small.trans l) H.small
  let sz i := 2^((u i).height-(j i+1))
  let link := PolyReads.scan b sz
  let y (i : During sz) := (u i.i).atPath (j i.i+1) i.j
  have P : (b.scan sz).PolyWord (fun i=>Raw.number (y i)) :=
    (scanIndex H).congr fun i=>(ownerNumber _ _ i.hj).symm
  have d := nextCode (draw link D) (draw link n)
  have get (t : Bool) : RowsCode (b.scan sz) (fun i=>B i.i)
      (fun i=>((u i.i).body (t::y i) (j i.i) (next ((u i.i).radius (r i.i) (j i.i+1)))).rows) := by
    let idx (i : During sz) := 2*i.j+t.toNat
    have bound (i : During sz) : idx i < 2^((u i.i).height-j i.i) := by
      have e : (u i.i).height-j i.i = (u i.i).height-(j i.i+1)+1 := by have := lt i.i;omega
      have u₀ : i.j<2^((u i.i).height-(j i.i+1)) := i.hj
      rw [e,Nat.pow_succ];unfold idx;cases t <;>simp <;>omega
    have g : (b.scan sz).PolyWord idx := ((WordIn.wc 2).mul (scanIndex H)).add (.wc t.toNat)
    have grab : ShelfCode (b.scan sz) (fun i=>B i.i) (fun i=>u i.i) (fun i=>r i.i)
        (fun i=>j i.i) :=
      Can.pipe Can.first (prev.reindex During.i)
    refine (Can.pick (t:=.a rowTy) (graded:=true) (k:=idx)
      (n:=fun i=>2^((u i.i).height-j i.i)) (fun i k=>sequence ((u i.i).layer (r i.i) (j i.i) k))
      grab (up (l.reindex During.i) g.dry) bound).congr ?_
    intro i
    exact congrArg sequence ((u i.i).lower (r i.i) (j i.i) i.j (lt i.i) t)

  have dep (i : During sz) : (y i).length+(j i.i+1)=(u i.i).height := by
    unfold y;rw [Engine.atPath,ownerLength];have := lt i.i;omega
  exact (a link rfl).step y dep P d (draw link J) (draw link A) get

theorem Supply.table (a : Supply b B u) (r : ι→Nat)
    (D : b.PolyWord r) : ShelfCode b B u r (fun i=>(u i).height) := by
  let n i := (u i).height
  let x i := shelf (u i) (r i)
  have h := a.self.height
  have l := a.self.lim
  refine PolyCan.loop (t:=shelfTy) (v:=x) (up l h.dry) (a.bottom r)
    ?_ (h.small.trans l) h.small
  let link := PolyReads.climbs (t:=shelfTy) b n x
  exact Supply.advance (b:=b.climbs n shelfTy x) (u:=fun i=>u i.i) (B:=fun i=>B i.i) (a.pull link rfl) (fun i=>r i.i) (draw link D)
    (climbIndex (t:=shelfTy) h x) (fun i=>i.hj) (Can.snd Can.second)
theorem Supply.tail (a : Supply b B u) (r : ι→Nat)
    (D : b.PolyWord r) : RowsCode b B (fun i=>((u i).deck.block (u i).s (r i)).rows) := by
  refine (Can.pick (graded:=true) (t:=.a rowTy) (n:=fun i=>2^((u i).height-(u i).height))
    (fun i k=>sequence ((u i).layer (r i) (u i).height k)) (a.table r D) (Can.wc 0)
    (fun _=>Nat.pow_pos (by decide))).congr ?_
  intro i

  unfold Engine.layer Engine.atPath Engine.radius
  rw [Nat.sub_self,Raw.owner,nextD]
  rfl
#print axioms Supply.table
#print axioms Supply.tail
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
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
section
variable (d : Shelf F.K) (h : Nat) (hl : h≤d.H) (x : Nat) (back stop : Bool)
def ending (hl : h≤d.H) (x : Nat) (back stop : Bool) : Engine F.K :=
  ⟨Shared.Tag d.q,2^h,pool d.q,2^h,Raw.width d.v.bits,2*d.G,
    d.v.edgeSelected d.q (d.v.barrier d.low d.n) (d.capDuet h hl).1 (d.capDuet h hl).2.1
      back stop h (2*d.G) d.low d.n (d.rad h x),cubeConstants d.v d.inv⟩
local notation "E" => ending d h hl x back stop

theorem endHeight : (E).height=h := by
  dsimp only [Engine.height,ending,edgeSelected]
  split
  · rfl
  · unfold edgeGraded;split <;>rfl
theorem endCount :
    (E).deck.labels.length = if stop then tails d.q*(if back then 1 else Shared.C d.q) else 1 := by
  have e := d.v.endLabels d.q (d.v.barrier d.low d.n) (d.capDuet h hl).1 back stop
  dsimp only [ending,edgeSelected]
  split
  · exact e
  · unfold edgeGraded;split <;>exact e
omit F in
theorem allGrades {K Y : Type} [Lean.Grind.CommRing K] {H M R W g : Nat}
    (a : Wire.Deck K Y H M R W g) (p₀ : Path) (lt : p₀.length≤a.height) (z : Control) :
    a.allPlus.homes.gradeAt p₀ z = 2^(a.height-p₀.length) := by
  have eq : (leaves p₀ (a.height-p₀.length)).map (fun p => a.allPlus.score p z) =
      (leaves p₀ (a.height-p₀.length)).map (fun _ => (1:Int)) := by
    apply List.map_congr_left
    intro p hp
    have l : p.length=a.allPlus.height := by
      change p.length=a.height
      rw [(Single.depth _ _).2 p hp];omega
    rw [Wire.Deck.score,ite_eq_left l];rfl
  have sum1 (l : List Path) : (l.map (fun _ => (1:Int))).sum = (l.length:Int) := by
    induction l with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih];omega
  change ((leaves p₀ (a.height-p₀.length)).map (fun p => a.allPlus.score p z)).sum.natAbs = _
  rw [eq,sum1,(Single.depth _ _).1]
  rfl
theorem endGate (p₀ : Path) (lt : p₀.length≤h) (r : Nat) (z : Control) :
    (E).zone p₀ r z = if d.rad h x=0 then decide (r ≤ 2^(h-p₀.length))
      else decide (r≤d.v.load d.low h d.n p₀ z) := by
  let a := d.v.edgeGraded d.q (d.v.barrier d.low d.n) (d.capDuet h hl).1 (d.capDuet h hl).2.1
    back stop h (2*d.G) d.low d.n
  have he : a.height=h := by unfold a edgeGraded; split <;>rfl
  change decide (r≤(E).deck.homes.gradeAt p₀ z) = _
  dsimp only [ending,edgeSelected]
  split
  · rw [allGrades (d.v.endDeck d.q (d.v.barrier d.low d.n) (d.capDuet h hl).1 (d.capDuet h hl).2.1 back stop h (2*d.G)) p₀ lt]
    rfl
  · change decide (r ≤ ((leaves p₀ (a.height-p₀.length)).map (fun p=>a.score p z)).sum.natAbs) = _
    rw [he]
    exact congrArg (fun xs : List Int=>decide (r≤xs.sum.natAbs)) (List.map_congr_left fun p hp=>
      d.v.endScore d.q (d.v.barrier d.low d.n) (d.capDuet h hl).1 (d.capDuet h hl).2.1
        back stop h (2*d.G) d.low d.n z p (by rw [(Single.depth _ _).2 p hp];omega))
end
#print axioms endGate
#print axioms endCount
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
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}
structure Pattern (e : Engine F.K) (d : Shelf F.K) (h t : Nat) : Prop where
  height : e.height=h
  chart : e.q=Score.chart d.v h (pool d.q)
  gate : ∀ p₀:Path, p₀.length≤h → ∀ r z,
    e.zone p₀ r z = if d.rad h t=0 then decide (r ≤ 2^(h-p₀.length))
      else decide (r≤d.v.load d.low h d.n p₀ z)

theorem smallLimit (H : b.PolyWord (fun i=>(e i).height))
    (L : Small b.size (fun i=>(e i).deck.labels.length)) :
    Small b.size (fun i=>(e i).limit) := by
  have a : Small b.size (fun i=>OccupiedCube.Price.vol (2^(e i).height)) := by
    refine ((H.small.add (Small.const _ 1)).pow 42).mono ?_
    intro i
    unfold OccupiedCube.Price.vol OccupiedCube.Price.F
    rw [Nat.log2_two_pow]
    exact Nat.pow_le_pow_left (by omega) _
  exact (L.mul ((Small.const _ 4).mul (((Small.const _ (OccupiedCube.Price.constant 22875)).mul a).add
    (Small.const _ 1)))).add (Small.const _ 1)

theorem supply (pat : ∀ i,Pattern (e i) (d i) (h i) (t i)) (lim : Small B b.size)
    (H : b.PolyWord h)
    (rt : Score.Router b (fun i=>(d i).v) (fun i=>(d i).low) h
      (fun i=>(d i).n) (fun i=>(d i).q) (fun i=>(d i).W) (fun i=>labels (d i).q))
    (T : b.PolyWord t) (L : Small b.size (fun i=>(e i).deck.labels.length))
    (Y : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
      c.size=(fun i=>b.size (u i)) → Marked c (fun i=>B (u i)) (fun i=>e (u i))) :
    Supply b B e := by
  have H₀ := H.congr fun i=>(pat i).height.symm
  have A := smallLimit (e:=e) H₀ L
  intro κ c u link same
  have lm : Small (fun i=>B (u i)) c.size := by rw [same];exact lim.reindex u
  have sl : Small c.size (fun i=>(e (u i)).limit) := by rw [same];exact A.reindex u
  have R := draw link rt.raw
  refine ⟨lm,draw link H₀,(draw link rt.input.strip.page.count).congr
    (fun i=>congrArg (2^·) (pat (u i)).height.symm),sl,
    R.congr (fun i=>congrArg Codec.size (pat (u i)).chart.symm),?_,Y link same⟩
  intro p₀ r P le N D
  have eq := funext fun i=> (pat (u i)).chart
  have le₀ (i : κ) : (p₀ i).length≤h (u i) := Nat.le_trans (le i) (Nat.le_of_eq (pat _).height)
  have size : c.PolyWord (fun i=>2^(h (u i)-(p₀ i).length)) :=
    N.congr (fun i=>by rw [(pat _).height])
  have f := gateCode (p₀:=p₀) (n:=fun i=>pool (d (u i)).q)
    (inputMove link same rt.input) R P le₀ size D
  rw [eq]
  refine ⟨R,?_⟩
  let m i := (Score.chart (d (u i)).v (h (u i)) (pool (d (u i)).q)).size
  let l := PolyReads.scan c m
  have test := draw l (draw link (rt.clock T))
  have val := draw l ((WordIn.wc 1).sub (size.cmp D))
  refine ⟨(PolyCan.branch test.dry val.dry f.test.dry).congr ?_,
    (Small.const _ 1).mono (fun i=>Bool.toNat_le _)⟩
  intro i
  rw [(pat (u i.i)).gate _ (le₀ i.i)]
  change (if (d (u i.i)).rad (h (u i.i)) (t (u i.i))=0 then _ else _) = _
  split
  · next y =>
    have rule (a b : Nat) : 1-(if a<b then 1 else 0)=(decide (b≤a)).toNat := by
      by_cases h : b≤a
      · rw [decide_eq_true h,ite_eq_right (by omega)];rfl
      · rw [decide_eq_false h,ite_eq_left (by omega)];rfl
    exact rule _ _
  · rfl
#print axioms supply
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
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}

theorem launch (H : b.PolyWord (fun i=>2^h i)) (R : b.PolyWord t) :
    b.PolyWord (fun i=>launchRadius (h i) (t i)) := by
  refine ⟨PolyCan.branch R.dry H.dry R.dry,(H.small.add R.small).mono ?_⟩
  intro i
  unfold launchRadius
  split
  · exact Nat.le_add_right _ _
  · exact Nat.le_add_left _ _

theorem Supply.cost (a : Supply b B e) (r : ι→Nat) :
    Small b.size (fun i=>((e i).deck.block (e i).s (r i)).fee) :=
  a.self.fee (p₀:=fun _=>[]) (d:=r) (j:=fun i=>(e i).height) a.self.leaves

def Authorized (b : Bench mode ι) (B : ι→Nat) (e : ι→Engine F.K) : Prop :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) → Marked c (fun i=>B (u i)) (fun i=>e (u i))

variable (d : ι→Shelf F.K) (bound : ∀ i,h i≤(d i).H)
  (back stop : Bool)
set_option quotPrecheck false
local notation "E" => fun i=>ending (d i) (h i) (bound i) (t i) back stop
theorem endingSupply (lim : Small B b.size) (G : Duet.Geometry d b h)
    (H : b.PolyWord h) (T : b.PolyWord t) (Y : Authorized b B (E)) :
    Supply b B (E) := by
  refine supply (d:=d) (h:=h) (t:=t) (e:=E)
    (fun i=>⟨endHeight _ _ _ _ _ _,rfl,endGate _ _ _ _ _ _⟩) lim H G.grid T ?_ Y
  have tail := (G.base.cnt.add (Small.const _ 1)).mul (G.base.y.small.mul G.base.r.small)
  refine ((tail.mul (G.base.y.small.add (Small.const _ 1))).add (Small.const _ 1)).mono ?_
  intro i
  rw [endCount]
  have le : Shared.C (d i).q ≤ Shared.Y (d i).q :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (show 128≤256 from by decide))
  split
  · refine Nat.le_trans (Nat.mul_le_mul_left _ ?_) (Nat.le_add_right _ _)
    split <;> omega
  · omega
#print axioms endingSupply
#print axioms Supply.cost
#print axioms launch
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
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
theorem double {g w n m : ι→Nat}
    (v : ∀ i,Port.Box F.K (k i) (w i) (g i)) (lim : Small B b.size)
    (p : ∀ i,0<n i) (q : ∀ i,0<m i) (W : b.PolyWord w)
    (N : b.PolyWord n) (M : b.PolyWord m)
    (Y : Cold.BoxCode b B v) (sf : Small b.size (fun i=>(v i).fee)) :
    Cold.BoxCode b B (fun i=>((v i).across (p i)).across (q i)) := by
  have first := Cold.across lim p W N Y sf
  have cost : Small b.size (fun i=>((v i).across (p i)).fee) := (N.small.mul sf).mono
    fun i=>Nat.le_of_eq ((v i).acrossFee (p i) 1 id).1
  exact Cold.across lim q (N.mul W) M first cost

theorem sameRows {k m n g : Nat} (v:Port.Box F.K k m g) (eq:m=n) :
    (Sheet.resize v eq).rows=v.rows := by subst n;rfl

def interior (d : Shelf F.K) (h : Nat) (hl : h≤d.H) (x : Nat) (back stop : Bool) :=
  d.v.endBody d.q (g0:=d.G) (d.v.barrier d.low d.n) (d.capDuet h hl).1 (d.capDuet h hl).2.1
    back stop h d.low d.n (d.rad h x) (cubeConstants d.v d.inv)
theorem inside (d : Shelf F.K) (h : Nat) (hl : h≤d.H) (x : Nat) (back stop : Bool) :
    (interior d h hl x back stop).rows=((ending d h hl x back stop).deck.block
      (ending d h hl x back stop).s (launchRadius h (d.rad h x))).rows := by
  unfold interior endBody
  rw [sameRows]
  rfl

variable (d : ι→Shelf F.K) (pos : ∀ i,0<h i) (bound : ∀ i,h i≤(d i).H)
  (back stop : Bool)
set_option quotPrecheck false
local notation "E" => fun i=>ending (d i) (h i) (bound i) (t i) back stop
local notation "Body" => fun i=>interior (d i) (h i) (bound i) (t i) back stop
def bank (d : Shelf F.K) :=
  Codec.bank (Twin.digits d.W 17) (fun _=>Twin.blank d.W) (Shared.ticks d.q)
theorem bankCode (G : Duet.Geometry d b h) :
    b.PolyWord (fun i=>(bank (d i)).size) := by
  refine ((G.grid.scale.div G.grid.label).div G.base.plain).congr ?_
  intro i
  rw [Nat.mul_div_cancel_left _ (G.grid.pos i),Nat.mul_div_cancel_left _ (shortChart _).pos]
  rfl

theorem edgeNative (lim : Small B b.size) (G : Duet.Geometry d b h)
    (H : b.PolyWord h) (T : b.PolyWord t) (Y : Authorized b B (E)) :
    RowsCode b B (fun i=>(((d i).pieces (h i) (pos i) (bound i) (t i)).edge back stop).rows) := by
  have a : Supply b B (E) := endingSupply d bound back stop lim G H T Y
  have radius := G.grid.clock T
  have r := launch (h:=h) G.grid.input.strip.page.count radius
  have c := Supply.tail (B:=B) (u:=E) a _ r
  have sf := Supply.cost (B:=B) (e:=E) a (fun i=>launchRadius (h i) ((d i).rad (h i) (t i)))
  have Z : Cold.BoxCode b B (Body) := c.congr fun i=>congrArg sequence (inside _ _ _ _ _ _).symm
  have cost : Small b.size (fun i=>(Body i).fee) := sf.mono fun i=>by
    unfold Port.Box.fee
    rw [inside]
    exact Nat.le_refl _
  exact double (Body) lim (fun i=>(bank (d i)).pos) (fun i=>(rankChart (d i).q).pos)
    (G.grid.route radius).size (bankCode d G) G.base.full Z cost
#print axioms double
#print axioms bankCode
#print axioms edgeNative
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
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static
section
variable (d : Shelf F.K) (h : Nat) (hl : h≤d.H) (x : Nat) (i : Fin (Shared.ticks d.q))
set_option quotPrecheck false
local notation "A" => d.v.barrier d.low d.n
local notation "Cap" => d.capDuet h hl
def moving (hl : h≤d.H) (x : Nat) (i : Fin (Shared.ticks d.q)) : Engine F.K :=
  ⟨Trailer d.q × d.v.Incidence,2^h,pool d.q,2^h,Raw.width d.v.bits,2*d.G,
    d.v.selectMoving d.q (A) d.fit (d.capDuet h hl).1 (d.capDuet h hl).2.1 i h d.n d.low (d.rad h x),
    cubeConstants d.v d.inv⟩
local notation "E" => moving d h hl x i
theorem moveBound : (E).deck.labels.length ≤ Shared.Y d.q ^ 3 * 2048 := by
  have l : (E).deck.labels.length=(d.v.movingList d.q (A) i).length := by
    dsimp only [moving,selectMoving]
    split
    · rfl
    · unfold gradedRow; split <;>rfl
  rw [l,d.v.moveCount]
  refine Nat.le_trans (d.v.linkCap d.q (A) (Cap).2.1 d.lo (Cap).2.2.1 i _) ?_
  change 2^(617*d.q.b+11) ≤ (2^(256*d.q.b))^3 * 2^11
  rw [←Nat.pow_mul,←Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem movePattern : Pattern (E) d h x := by
  refine ⟨d.v.launchHeight d.q (A) d.fit (Cap).1 (Cap).2.1 i h d.n d.low (d.rad h x),rfl,?_⟩
  intro p₀ lt r z
  let a := d.v.gradedRow d.q (A) d.fit (Cap).1 (Cap).2.1 i h (2*d.G) d.low d.n
  have he : a.height=h := d.v.gradedHeight d.q (A) d.fit (Cap).1 (Cap).2.1 i h (2*d.G) d.low d.n
  change decide (r≤(E).deck.homes.gradeAt p₀ z) = _
  dsimp only [moving,selectMoving]
  split
  · rw [allGrades (d.v.patternAt d.q (A) d.fit (Cap).1 (Cap).2.1 i h (2*d.G)).deck p₀ lt]
    rfl
  · change decide (r ≤ ((leaves p₀ (a.height-p₀.length)).map (fun p=>a.score p z)).sum.natAbs) = _
    rw [he]
    exact congrArg (fun xs : List Int=>decide (r≤xs.sum.natAbs)) (List.map_congr_left fun p hp=>
      d.v.gradeEntry d.q (A) d.fit (Cap).1 (Cap).2.1 i h (2*d.G) d.low d.n p
        (by rw [(Single.depth _ _).2 p hp];omega) z)
end
variable (d : ι→Shelf F.K) (bound : ∀ i,h i≤(d i).H)
  (tick : ∀ i,Fin (Shared.ticks (d i).q))
set_option quotPrecheck false
local notation "E" => fun i=>moving (d i) (h i) (bound i) (t i) (tick i)
theorem movingSupply (lim : Small B b.size) (G : Duet.Geometry d b h)
    (H : b.PolyWord h) (T : b.PolyWord t) (Y : Authorized b B (E)) :
    Supply b B (E) :=
  supply (d:=d) (h:=h) (t:=t) (e:=E) (fun _=>movePattern _ _ _ _ _) lim H G.grid T
    (((G.base.y.small.pow 3).mul (Small.const _ 2048)).mono fun _=>moveBound _ _ _ _ _) Y
#print axioms movingSupply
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
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}
open EntryClock.Contact EntryClock.Contact.Phase EntryClock.Contact.Phase.Static

theorem Supply.stack (a : Supply b B e) (r : ι→Nat) (R : b.PolyWord r)
    (N : b.PolyWord n) (pos : ∀ i,0<n i) :
    RowsCode b B (fun i=>(((e i).deck.block (e i).s (r i)).across (pos i)).rows) := by
  have X := a.self
  have size := (X.gates (p₀:=fun _=>[]) (by exact .wc 0)
    (fun _=>Nat.zero_le _) (X.leaves.congr fun _=>rfl) R).route.size
  exact Cold.across (v:=fun i=>(e i).deck.block (e i).s (r i))
    X.lim pos size N (a.tail r R) (a.cost r)

def mover (d : Shelf F.K) (h : Nat) (hl : h≤d.H) (x : Nat) (i : Fin (Shared.ticks d.q)) :=
  d.v.moverBox d.q (d.v.barrier d.low d.n) d.fit (d.capDuet h hl).1 (d.capDuet h hl).2.1
    i h d.n (cubeConstants d.v d.inv) d.low (d.rad h x)
theorem moverRows (d : Shelf F.K) (h : Nat) (hl : h≤d.H) (x : Nat) (i : Fin (Shared.ticks d.q)) :
    (mover d h hl x i).rows=(((moving d h hl x i).deck.block
      (moving d h hl x i).s (launchRadius h (d.rad h x))).across (Twin.digits d.W 17).pos).rows := by
  unfold mover moverBox
  rw [sameRows]
  rfl
variable (d : ι→Shelf F.K) (bound : ∀ i,h i≤(d i).H)
  (tick : ∀ i,Fin (Shared.ticks (d i).q))
set_option quotPrecheck false
local notation "E" => fun i=>moving (d i) (h i) (bound i) (t i) (tick i)
theorem moverNative (lim : Small B b.size) (G : Duet.Geometry d b h)
    (H : b.PolyWord h) (T : b.PolyWord t)
    (D : b.PolyWord (fun i=>(Twin.digits (d i).W 17).size)) (Y : Authorized b B (E)) :
    RowsCode b B (fun i=>(mover (d i) (h i) (bound i) (t i) (tick i)).rows) := by
  have a : Supply b B (E) := movingSupply d bound tick lim G H T Y
  have r := launch (h:=h) G.grid.input.strip.page.count (G.grid.clock T)
  have rows := Supply.stack (B:=B) (e:=E) a _ r D (fun i=>(Twin.digits (d i).W 17).pos)
  exact rows.congr fun _=>congrArg sequence (moverRows _ _ _ _ _).symm

#print axioms Supply.stack
#print axioms moverNative
end
end HalitZiyaKARTALNative71.Edge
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
set_option quotPrecheck false
variable (k : Nat) (pos0 : 0<k) (bound : k≤d.H)
local notation "E" => labels d.q
local notation "AL" => Codec.all (2^k) (pool d.q) (2^k) (Raw.width d.v.bits)
local notation "All" => Codec.bank (Twin.digits d.W 17) (fun _=>Twin.blank d.W) (Shared.ticks d.q)
local notation "A" => d.v.barrier d.low d.n
local notation "S" => cubeConstants d.v d.inv
local notation "R" => d.useRow k pos0 bound
local notation "Z" => d.z k pos0 bound
local notation "Cap" => d.capDuet k bound
local notation "Room" => And.right (Meter.homeWidth d.v.large d.lo d.eq bound
    (w:=d.W) (g0:=d.G) rfl rfl)
variable (clock : Nat) (back : Bool)
local notation "Rad" => d.rad k clock
local notation "Key" => Twin.digits d.W 17
local notation "Cut" => d.v.retained d.low k d.n (Rad)
local notation "N" => Route.size (AL) (Cut)
variable (hm : 0<d.span k clock) (j : Fin (Shared.ticks d.q))

local notation "Nz" => d.liveTick k clock hm
local notation "Keep" => retain (AL) (Cut) (Nz)
local notation "Full" => d.tickLeaf k pos0 bound clock back j
local notation "hs" => List.map Raw.number (leaves [] k)

def stillTick : Port.Box K (2*d.G) (Twin.volume (Static.chart (2^k) (pool d.q)) d.W) d.G :=
  if back then d.v.returnStage d.q (Cap).2.1 j (hs) (distinctHomes k) (insideHomes k)
    (Nat.le_of_eq (countHomes k)) (Room) (markerRoom d.q) (R) (Z) (S)
  else d.v.stationaryAt d.q (A) (Cap).1 (Cap).2.1 j k (Room) (R) (Z) (S)

local notation "Sub" => Sheet.body (2^k) (2^k) (Raw.width d.v.bits)
local notation "Part" => Sheet.keep (Cut)
local notation "D" => (indices (Sub) (Part)).length
local notation "free" => d.v.stillRetained k d.n d.low (Rad)
include hm pos0 bound in
theorem secLive : 0<(D) := d.v.sections d.q k d.n (Z) d.low (Rad) (Nz)
local notation "Sec" => d.secLive k pos0 bound clock hm
def tickAxis := Sheet.exchange (Cut) (Z) (Sec) (Nz) (free)
local notation "Ax" => d.tickAxis k pos0 bound clock hm
local notation "Still" => fun flag=>d.stillTick k pos0 bound flag j
local notation "Body" => fun flag=>d.tickBody k pos0 bound clock flag hm j

theorem backMix : (Body) true = Sheet.sandwich (Ax) (((Still) true).across (Sec))
    (congrArg ((D) * ·) (Z).size) := rfl

include pos0 bound in
theorem frontDim : (D)*Twin.volume (Static.chart (2^k) (pool d.q)) d.W=(Key).size*(N) :=
  (congrArg ((D) * ·) (Z).size.symm).trans (Sheet.card (Cut) (Z) (free)).symm

include hm in
theorem stageFee (seen : clock=0 ∨ d.Q≤(2^k)^4) : ((Still) back).fee ≤ d.ceiling k := by
  have f := d.bodyFee k pos0 bound clock back hm j seen
  apply Nat.le_trans (Nat.le_mul_of_pos_left _ (Sec))
  apply Nat.le_trans (Nat.le_of_eq (((Still) back).acrossFee (Sec) 0 id).1.symm)
  apply Nat.le_trans _ f
  cases back
  · let mv := d.v.moverBox d.q (A) d.fit (Cap).1 (Cap).2.1 j k d.n (S) d.low (Rad)
    have e := (Sheet.togetherInvoice (Ax) mv (((Still) false).across (Sec))
      (d.frontDim k pos0 bound clock) 0 id).1
    exact Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_left ..)
      (Nat.le_add_right ..)) (Nat.le_add_left ..)) (Nat.le_of_eq e.symm)
  · have e := (Sheet.sandCost (Ax) (((Still) true).across (Sec))
      (congrArg ((D) * ·) (Z).size) 0 id).1
    exact Nat.le_trans (Nat.le_add_left ..) (Nat.le_of_eq e.symm)
#print axioms stillTick
#print axioms backMix
#print axioms stageFee
end Shelf
end EntryClock.Instance.Copies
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
open EntryClock.Contact.Phase
local notation "Still" => fun i=>(d i).stillTick (h i) (pos i) (bound i) back (j i)
local notation "Body" => fun i=>(d i).tickBody (h i) (pos i) (bound i) (t i) back (hm i) (j i)
local notation "Ax" => fun i=>(d i).tickAxis (h i) (pos i) (bound i) (t i) (hm i)
local notation "Sec" => fun i=>(d i).secLive (h i) (pos i) (bound i) (t i) (hm i)
local notation "Mv" => fun i=>Edge.moving (d i) (h i) (bound i) (t i) (j i)

theorem tickMovement (g : Geometry d b h) (clock : b.PolyWord t) :
    Cold.Moving b (Ax) :=
  exchangeMoves (h:=fun i=>2^h i) (m:=fun i=>pool (d i).q) (w0:=fun i=>(d i).W)
    (r:=fun i=>Raw.width (d i).v.bits) (f:=Cut) (Sec)
    (fun i=>(d i).liveTick (h i) (t i) (hm i))
    (fun i=>(d i).v.stillRetained (h i) (d i).n (d i).low ((d i).rad (h i) (t i)))
    (g.grid.route (g.grid.clock clock)) (sectionPick d g clock) (marksSize d g) (keySize d g)

theorem tickCore (lim : Small B b.size) (g : Geometry d b h) (clock : b.PolyWord t)
    (seen : ∀ i,t i=0 ∨ (d i).Q≤(2^h i)^4)
    (Y : Cold.BoxCode b B (Still))
    (mv : back=false → Edge.Authorized b B (Mv)) :
    Cold.BoxCode b B (Body) := by
  have L0 := (sectionPick d g clock).size
  have W : b.PolyWord (fun i=>Twin.volume (Static.chart (2^h i) (pool (d i).q)) (d i).W) :=
    ((marksSize d g).mul (keySize d g)).congr fun i=>
      ((d i).z (h i) (pos i) (bound i)).size
  have X := tickMovement d pos bound hm g clock
  have sf := (smallShelf d g.grid g.large).mono
    (fun i=>(d i).stageFee (h i) (pos i) (bound i) (t i) back (hm i) (j i) (seen i))
  have y := Cold.across lim (Sec) W L0 Y sf
  cases back
  · have h0 := g.grid.input.strip.page.count
    have H : b.PolyWord h := (h0.logarithm h0.small).congr fun _=>Nat.log2_two_pow
    have z := Edge.moverNative d bound j lim g H clock (keySize d g) (mv rfl)
    have cost := (smallShelf d g.grid g.large).mono
      (fun i=>(d i).bodyFee (h i) (pos i) (bound i) (t i) false (hm i) (j i) (seen i))
    exact forwardMix (a:=fun i=>Edge.mover (d i) (h i) (bound i) (t i) (j i)) X lim
      (fun i=>(d i).frontDim (h i) (pos i) (bound i) (t i)) z y cost
  · let stage i := (d i).stillTick (h i) (pos i) (bound i) true (j i)
    have cost : Small b.size (fun i=>((stage i).across ((Sec) i)).fee) :=
      (L0.small.mul sf).mono fun i=>Nat.le_of_eq ((stage i).acrossFee ((Sec) i) 0 id).1
    exact X.sand lim (fun i=>congrArg (_ * ·) ((d i).z (h i) (pos i) (bound i)).size) y cost

#print axioms tickMovement
#print axioms tickCore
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
namespace Blend

section
variable {g d l : Nat}
def origin (v : Nat→Term F.K k d g) (j : Nat) :=
  Port.total j (fun r=>(v r).2.rows.length)
def feed (v : Nat→Term F.K k d g) (i j : Nat) : Port.Edge F.K :=
  ⟨(v j).2.dest (origin v j) 0,(v j).1.rank i,(v j).1.weight i,0⟩
def slice (v : Nat→Term F.K k d g) (j : Nat) := (v j).2.place (origin v j) 0

theorem terms (v : Nat→Term F.K k d g) (n i : Nat) :
    stage ((List.range n).map v) 0 = chunk (slice v) n ∧
    feeders ((List.range n).map v) 0 i = (List.range n).map (feed v i) := by
  have aux (a t : Nat) :
      stage ((List.range' a t).map v) (origin v a) = (List.range' a t).flatMap (slice v) ∧
      feeders ((List.range' a t).map v) (origin v a) i = (List.range' a t).map (feed v i) := by
    induction t generalizing a with
    | zero => exact ⟨rfl,rfl⟩
    | succ t ih =>
      have next := ih (a+1)
      have e : origin v a+(v a).2.rows.length=origin v (a+1) := rfl
      simp only [List.range'_succ,List.map_cons,Port.Box.stage,feeders,List.flatMap_cons,
        place_length,e,next.1,next.2]
      exact ⟨rfl,rfl⟩
  have eq : List.range' 0 n = List.range n := by
    apply List.ext_getElem
    · simp
    · intros;simp
  simpa only [eq,chunk,show origin v 0=0 from rfl] using aux 0 n
end

variable {U : ι→Nat} {f : ι→Nat→Nat}
theorem offsets (lim : Small b.size U) (N : b.WordIn U n) (sn : Small U n)
    (A : Each b U n f) (sf : Small (fun j:During n=>U j.i) (fun j=>f j.i j.j)) :
    Each b U n (fun i j=>Port.total j (f i)) := by
  let p (j:During n) := j.j
  let e (j:During p) : During n := ⟨j.i.i,j.j,Nat.lt_trans j.hj j.i.hj⟩
  have bound : Small (fun j:During n=>U j.i) p := sn.during
  have r : Each (b.scan n) (fun j=>U j.i) p (fun j=>f j.i) :=
    ⟨Can.pipe (Can.pair Can.first.fst Can.second) (A.dry.reindex e),A.small.reindex e⟩
  refine Wrap.sumCode (scanIndex N) bound r ?_
  obtain ⟨l,cap⟩ := sf
  refine ((bound.mul ((Small.poly U l).reindex During.i)).mono ?_).trans
    (show Small (b.scan n).size (fun i=>U i.i) from ?_)
  · intro j
    have le (a : Nat) (ha : a≤j.j) : Port.total a (f j.i) ≤ a*(U j.i+2)^l := by
      induction a with
      | zero=>simp [Port.total]
      | succ a ih=>
        rw [Port.total,Nat.succ_mul]
        exact Nat.add_le_add (ih (by omega)) (cap ⟨j.i,a,Nat.lt_trans ha j.hj⟩)
    exact le j.j (Nat.le_refl _)
  · exact lim.reindex During.i
#print axioms terms
#print axioms offsets
end Blend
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
namespace Blend

variable {B k0 g : ι→Nat} (v : ∀ i,Nat→Term F.K (k0 i) (m i) (g i))
set_option quotPrecheck false
local notation "term" => fun i:During n=>v i.i i.j
local notation "Q" => Shell.larger b B

theorem feeds (lim : Small B b.size) (N : b.PolyWord n)
    (L : Each (Q) b.size n (fun i j=>(v i j).2.rows.length))
    (X : Each (Q) b.size n (fun i j=>origin (v i) j))
    (W : FeedCode (b.scan n) (fun i=>((term) i).1)) :
    PolyCan mode (fun j:During m=>B j.i) (fun j=>b.size j.i)
      (b.scan m).tray edgesTy (b.scan m).env
      (fun j=>edges ((List.range (n j.i)).map (feed (v j.i) j.j))) := by
  let count (j:During m) := n j.i
  let arity (j:During n) := m j.i
  let u (j:During count) : During n := ⟨j.i.i,j.j,j.hj⟩
  let f (j:During count) : During arity := ⟨u j,j.i.j,j.i.hj⟩
  have size := draw (PolyReads.scan b m) N
  let c := (b.scan m).scan count
  let d (j:During count) := b.size j.i.i
  let s0 (j:During count) := B j.i.i
  have bound : Small s0 d := (lim.reindex During.i).reindex During.i
  have src0 := Active.tau X.dry L.dry X.small L.small
  have src : PolyCan mode s0 d c.tray w c.env
      (fun j=>(v j.i.i j.j).2.dest (origin (v j.i.i) j.j) 0) :=
    Can.pipe (Can.pair Can.first.fst Can.second) (src0.reindex u)
  have rank : PolyCan mode s0 d c.tray w c.env
      (fun j=>(v j.i.i j.j).1.rank j.i.j) :=
    PolyCan.weaken (Can.pipe (Can.pair (Can.pair Can.first.fst Can.second) Can.first.snd)
      (W.1.reindex f)) bound (.self _)
  have weight : PolyCan mode s0 d c.tray sc c.env
      (fun j=>(v j.i.i j.j).1.weight j.i.j) :=
    PolyCan.weaken (Can.pipe (Can.pair (Can.pair Can.first.fst Can.second) Can.first.snd)
      (W.2.reindex f)) bound (.self _)
  refine Active.listing (t:=edgeTy) edge _ (lim.reindex During.i)
    (PolyCan.weaken size.dry (lim.reindex During.i) (.self _))
    size.small (fun _=>by rw [List.length_map,List.length_range]) ?_
  refine ((src.pair rank).pair ((Can.wc 0).pair weight)).congr ?_
  intro j
  rw [List.getElem_map,List.getElem_range]
  rfl
#print axioms feeds
end Blend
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
namespace Blend

variable {B k0 g : ι→Nat} (v : ∀ i,Nat→Term F.K (k0 i) (m i) (g i))
set_option quotPrecheck false
local notation "term" => fun i:During n=>v i.i i.j
local notation "Q" => Shell.larger b B
theorem mixed (lim : Small B b.size) (M : b.PolyWord m) (N : b.PolyWord n)
    (pos : ∀ i,0<m i)
    (W : FeedCode (b.scan n) (fun i=>((term) i).1))
    (Y : Cold.BoxCode (b.scan n) (fun i=>B i.i) (fun i=>((term) i).2))
    (fee : Small (b.scan n).size (fun i=>((term) i).2.fee)) :
    Cold.BoxCode b B (fun i=>Port.Box.mix ((List.range (n i)).map (v i))) := by
  let c := Shell.larger b B
  have size : c.WordIn b.size n := ⟨PolyCan.weaken N.dry lim (.self _),N.small.trans lim⟩
  have sl : Small (fun i:During n=>b.size i.i) (fun i=>((term) i).2.rows.length) :=
    fee.mono fun i=>Rows.Raw.listSize _
  have lc : ListCode (c.scan n) (fun i=>b.size i.i) (fun i=>((term) i).2.rows) := ⟨Y,sl⟩
  have L := lc.len (lim.reindex During.i)
  have start := offsets (f:=fun i j=>(v i j).2.rows.length) lim size N.small L sl
  have p := Active.place (A:=fun i:During n=>(v i.i i.j).2) (lim.reindex During.i)
    start.dry start.small Y fee
  have rows := Duet.concatenated (b:=c) (U:=b.size) lim size N.small
    (fun i=>slice (v i)) ⟨p,fee.mono fun i=>by
      rw [slice,place_length]
      exact Rows.Raw.listSize _⟩
  let r i := Port.Box.join ((List.range (n i)).map (v i)) (pos i)
  have law i j := terms (v i) (n i) j
  have out := feeds v lim N L start W
  have sides : PolyCan mode B b.size b.tray edgeNet b.env (fun i=>net (r i)) := by
    refine PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges ((r i).edges j)) (PolyCan.weaken M.dry lim (.self _))
      (out.congr ?_) (M.small.trans lim) M.small
    intro j
    exact congrArg edges (law j.i j.j).2.symm
  have last : Duet.ListCode c b.size (fun i=>[r i]) :=
    ⟨Active.singleton (t:=rowTy) opcode r
      (((Can.wc 0).pair (Can.wc 1)).pair ((PolyCan.weaken (M.div (.wc 1)).dry lim (.self _)).pair sides)),Small.const _ 1⟩
  refine (rows.concat last lim).code.congr ?_
  intro i
  apply congrArg sequence
  unfold Port.Box.mix
  dsimp only
  rw [dite_eq_left (pos i),←(law i 0).1]
  rfl
#print axioms mixed
end Blend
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
namespace Blend

variable {B k0 g : ι→Nat}
theorem finite {U : ι→Nat} {ty : Ty} (a : Nat) (f : Nat → ι → ty.Cell)
    (Y : ∀ j,j<a→b.PolyMoves U ty (f j))
    (X : b.WordIn U n) (h : ∀ i,n i<a) :
    b.PolyMoves U ty (fun i=>f (n i) i) := by
  induction a generalizing f n with
  | zero=>exact ⟨0,.inert _ _,0,0,fun i=>False.elim (Nat.not_lt_zero _ (h i))⟩
  | succ a ih=>
    by_cases p : a=0
    · refine (Y 0 (by omega)).congr ?_
      intro i;rw [show n i=0 from by specialize h i;omega]
    have next := ih (fun j=>f (j+1)) (fun j hj=>Y _ (by omega)) (X.sub (.wc 1))
      (fun i=>by specialize h i;omega)
    refine (PolyCan.branch X.dry (Y 0 (by omega)) next).congr ?_
    intro i
    split
    · rename_i h₀;rw [h₀]
    · rw [Nat.sub_add_cancel (by omega)]

section
variable {σ : Type} (xs : List σ) (base : σ)
def pick (j : Nat) := if h : j<xs.length then xs[j] else base
omit F in
theorem pickMem (j : Nat) (h : j<xs.length) : pick xs base j∈xs := by
  rw [pick,dite_eq_left h];exact List.getElem_mem h

omit F in
theorem mapped {α : Type} (f : σ→α) :
    (List.range xs.length).map (fun j=>f (pick xs base j))=xs.map f := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have a : i<xs.length := by simpa using hj
    rw [List.getElem_map,List.getElem_range,List.getElem_map,pick,dite_eq_left a]
end

omit F in
theorem feeMem {K : Type} {k m g : Nat} {q : Term K k m g} {xs : List (Term K k m g)}
    (h : q∈xs) : q.2.fee ≤ expense xs := by
  induction xs with
  | nil=>contradiction
  | cons a xs ih=>
    rw [expense]
    rcases List.mem_cons.mp h with e|i
    · rw [e]; exact Nat.le_add_right ..
    exact Nat.le_trans (ih i) (Nat.le_add_left ..)

#print axioms finite
#print axioms mapped
#print axioms feeMem
end Blend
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
namespace Blend

variable {B k0 g : ι→Nat}
variable {σ : Type} (xs : List σ) (base : σ)
    (v : ∀ i,σ→Term F.K (k0 i) (m i) (g i))
set_option quotPrecheck false
local notation "N" => fun _:ι=>xs.length
local notation "term" => fun i:During (N)=>v i.i (pick xs base i.j)

theorem fixedFeeds (W : ∀ a,a∈xs→FeedCode b (fun i=>(v i a).1)) :
    FeedCode (b.scan (N)) (fun i=>((term) i).1) := by
  let c := b.scan (N)
  let rows (i:During (N)) := m i.i
  let src (i:During rows) : During m := ⟨i.i.i,i.j,i.hj⟩
  have h : (c.scan rows).PolyWord (fun i=>i.i.j) :=
    (Bench.scanIndex (b:=b) (WordIn.wc xs.length)).transfer (.scan c rows)
  constructor
  · refine finite xs.length (ty:=w) (fun r i=>(v i.i.i (pick xs base r)).1.rank i.j)
      ?_ h (fun i=>i.i.hj)
    intro r hr
    exact Can.pipe (Can.pair Can.first.fst Can.second)
      ((W _ (pickMem xs base r hr)).1.reindex src)
  · refine finite xs.length (ty:=sc) (fun r i=>(v i.i.i (pick xs base r)).1.weight i.j)
      ?_ h (fun i=>i.i.hj)
    intro r hr
    exact Can.pipe (Can.pair Can.first.fst Can.second)
      ((W _ (pickMem xs base r hr)).2.reindex src)

include base in
theorem fixed (lim : Small B b.size) (M : b.PolyWord m) (pos : ∀ i,0<m i)
    (W : ∀ a,a∈xs→FeedCode b (fun i=>(v i a).1))
    (Y : ∀ a,a∈xs→Cold.BoxCode b B (fun i=>(v i a).2))
    (sf : Small b.size (fun i=>(Port.Box.mix (xs.map (v i))).fee)) :
    Cold.BoxCode b B (fun i=>Port.Box.mix (xs.map (v i))) := by
  have fee : Small (b.scan (N)).size (fun i=>((term) i).2.fee) :=
    (sf.reindex During.i).mono fun i=>by
      rw [mix_fee _ (pos i.i)]
      exact Nat.le_trans (feeMem (List.mem_map.mpr
        ⟨_,pickMem xs base i.j i.hj,rfl⟩)) (Nat.le_add_right ..)
  let c := Shell.larger b B
  have h : (c.scan (N)).WordIn (fun i=>b.size i.i) (fun i=>i.j) :=
    Bench.scanIndex (WordIn.wc xs.length)
  have rows : Cold.BoxCode (b.scan (N)) (fun i=>B i.i) (fun i=>((term) i).2) := by
    refine finite xs.length (ty:=.a rowTy)
      (fun j i=>sequence (v i.i (pick xs base j)).2.rows) ?_ h (fun i=>i.hj)
    intro j hj
    exact Active.lift (Y _ (pickMem xs base j hj)) (N)
  have code := mixed (fun i j=>v i (pick xs base j)) lim M (.wc xs.length) pos
    (fixedFeeds xs base v W) rows fee
  exact code.congr fun i=>congrArg (fun z=>sequence (Port.Box.mix z).rows) (mapped xs base (v i))

#print axioms fixedFeeds
#print axioms fixed
end Blend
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
variable {B g k0 w0 : ι→Nat} (p : ∀ i,Twin.Use (g i) (w0 i) (n i))
    (f : ∀ i,Feed F.K (Twin.span (n i) (w0 i)))
set_option quotPrecheck false
local notation "M" => fun i=>Twin.span (n i) (w0 i)

theorem callCode (k : ι→Nat) (lim : Small B b.size) (N : b.PolyWord (M))
    (W : b.PolyWord w0) (Y : FeedCode b f) :
    Cold.BoxCode b B (fun i=>Twin.call (p i) (f i) (k i)) := by
  let r i := Twin.flank (w0 i) 0 (n i) (p i).pos (f i).rank (f i).weight
  have size := ((WordIn.wc 4).mul W).pow2 (N.small.mono fun i=>Nat.le_mul_of_pos_left _ (p i).pos)
  have out : (b.scan (M)).Computes edgesTy (fun j=>edges ((r j.i).edges j.j)) :=
    Active.singleton (t:=edgeTy) edge (fun j:During (M)=>⟨0,(f j.i).rank j.j,(f j.i).weight j.j,0⟩)
      (((Can.wc 0).pair Y.1).pair ((Can.wc 0).pair Y.2))
  have mesh := Bench.tab (t:=edgesTy) N (fun i j=>edges ((r i).edges j)) out
  exact PolyCan.weaken (Active.singleton (t:=rowTy) opcode r
    ((W.dry.pair size.dry).pair ((N.div size).dry.pair mesh))) lim (Small.self _)

theorem pairCode (lim : Small B b.size) (N : b.PolyWord (M)) (W : b.PolyWord w0) (Y : FeedCode b f)
    {v : ∀ i,Port.Box F.K (k0 i) (Twin.span (n i) (w0 i))}
    (Z : Cold.BoxCode b B v) (sf : Small b.size (fun i=>(Twin.pair (p i) (f i) (v i)).fee)) :
    Cold.BoxCode b B (fun i=>Twin.pair (p i) (f i) (v i)) := by
  have a := callCode p f k0 lim N W Y
  have z := callCode p (fun i=>oneFeed ((M) i)) k0 lim N W ⟨Can.second,Can.one⟩
  have v0 : Cold.BoxCode b B (fun i=>(v i).liftTo (g i)) := Z
  have prev : Small b.size (fun i=>((Twin.call (p i) (f i) (k0 i)).serial ((v i).liftTo (g i))).fee) :=
    sf.mono fun i=>by simp only [Twin.pair,Port.Box.serial_fee];exact Nat.le_add_right ..
  exact Active.serial lim (Active.serial lim a v0 prev) z sf

#print axioms callCode
#print axioms pairCode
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
variable {X : ι→Type} {a : ∀ i,Codec (X i)} {B g k0 w0 : ι→Nat}
    (p : ∀ i,Twin.Use (g i) (w0 i) (Twin.outer (a i) (w0 i)).size)
    (z : ∀ i,Twin.Source (a i) (w0 i))
    (body : ∀ i,Slot → Port.Box F.K (k0 i) (Twin.volume (a i) (w0 i)))
    (bare : ∀ i,Port.Box F.K (k0 i) (Twin.volume (a i) (w0 i)))
    (back : Bool)
set_option quotPrecheck false
local notation "M" => fun i=>Twin.volume (a i) (w0 i)
local notation "P" => fun i=>Phase.program (p i) (z i) (body i) (bare i) back
def slots (back : Bool) : List (Option Slot) := none :: (Phase.use back).map some
def entry (i : ι) : Option Slot → Term F.K (k0 i) (Twin.volume (a i) (w0 i)) (g i)
  | none=>Phase.plain (bare i)
  | some y=>Twin.Job.term (p i) (z i) (Phase.job (body i) y)

local notation "term" => entry p z body bare
local notation "xs" => slots back
theorem toSlots (i : ι) :
    Port.Box.mix ((xs).map ((term) i)) = ((P) i) := by
  simp only [slots,List.map_cons,List.map_map,Phase.program,Phase.terms]
  rfl

theorem compileProgram (lim : Small B b.size) (N : b.PolyWord (M)) (W : b.PolyWord w0)
    (e : ∀ r,r∈Phase.use back→FeedCode b (fun i=>
      (Phase.read r).slot.start (z i) (Phase.read r).sign))
    (u : ∀ r,r∈Phase.use back→FeedCode b (fun i=>
      (Phase.read r).slot.stop (z i) (Phase.read r).sign))
    (Y : ∀ r,r∈Phase.use back→Cold.BoxCode b B (fun i=>body i r))
    (Z : Cold.BoxCode b B bare)
    (sf : Small b.size (fun i=>((P) i).fee)) :
    Cold.BoxCode b B (P) := by
  have pos i : 0<(M) i := Nat.mul_pos (p i).pos (Nat.two_pow_pos _)
  have bound : Small b.size (fun i=>(Port.Box.mix ((xs).map ((term) i))).fee) :=
    sf.mono fun i=>Nat.le_of_eq (congrArg Port.Box.fee (toSlots p z body bare back i))
  have cost (r) (hr : r∈Phase.use back) :
      Small b.size (fun i=>((term) i (some r)).2.fee) := by
    refine bound.mono ?_
    intro i
    rw [mix_fee _ (pos i)]
    exact Nat.le_trans (Blend.feeMem (List.mem_map.mpr ⟨some r,
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,hr,rfl⟩),rfl⟩)) (Nat.le_add_right ..)
  have wf : ∀ y,y∈(xs)→FeedCode b (fun i=>((term) i y).1) := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact ⟨Can.second,Can.one⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact u r hr
  have rows : ∀ y,y∈(xs)→Cold.BoxCode b B (fun i=>((term) i y).2) := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact Z
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    exact pairCode p _ lim N W (e r hr) (Y r hr) (cost r hr)
  have got := Blend.fixed (xs) none (term) lim N pos wf rows bound
  exact got.congr fun i=>congrArg (fun a=>sequence (Port.Box.rows a)) (toSlots p z body bare back i)
#print axioms compileProgram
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

variable {w0 : ι→Nat} {f : ∀ i,Keys (w0 i)}
def KeyCode (b : Bench mode ι) {w0 : ι→Nat} (f : ∀ i,Keys (w0 i)) :=
  ∀ j : Nat,b.PolyWord (fun i=>(f i j).val)
local notation "D" => fun i=>Chirp.M (w0 i)

theorem readKeys (D0 : b.PolyWord (D)) (X : b.PolyWord n) (d : Nat) :
    KeyCode b (fun i=>(Twin.digits (w0 i) d).read (n i)) := by
  induction d generalizing n with
  | zero => intro j;exact .wc 0
  | succ d ih=>
    intro j
    cases j with
    | zero => exact (X.residue D0).residue D0
    | succ j => exact ih (X.div D0) j

theorem keyRank (D0 : b.PolyWord (D)) (Y : KeyCode b f) (d : Nat) :
    b.PolyWord (fun i=>((Twin.digits (w0 i) d).rank (f i)).val) := by
  induction d generalizing f with
  | zero=>exact .wc 0
  | succ d ih=>
    have h := ih (f:=fun i=>Codec.tail (f i)) (fun j=>Y (j+1))
    exact (h.mul D0).add (Y 0)

theorem KeyCode.turn (Y : KeyCode b f) (a d : Nat) :
    KeyCode b (fun i=>Twin.turn a d (f i)) :=
  fun j=>Y (if j=a then d else if j=d then a else j)

theorem KeyCode.start (Y : KeyCode b f) :
    KeyCode b (fun i=>Codec.cons (Twin.blank (w0 i)) (f i)) := by
  intro j
  cases j with
  | zero=>exact .wc 0
  | succ j=>exact Y j

theorem KeyCode.edit (Y : KeyCode b f) (D0 : b.PolyWord (D)) (a : Nat) (X : b.PolyWord n) :
    KeyCode b (fun i=>KeySpace.set (f i) a (n i)) := by
  intro j
  by_cases h : j=a
  · exact (X.residue D0).congr fun _=>by simp only [KeySpace.set,ite_eq_left h]
  · exact (Y j).congr fun _=>by simp only [KeySpace.set,ite_eq_right h]

theorem KeyCode.shear (Y : KeyCode b f) (W : b.PolyWord w0) (D0 : b.PolyWord (D)) (a d : Nat) :
    KeyCode b (fun i=>KeySpace.shear (f i) a d) := by
  have p := (WordIn.wc 2).mul W
  have X := Gate.xorCode p p.small D0.small (Y d) (Y a) (fun i=>(f i d).isLt) (fun i=>(f i a).isLt)
  exact Y.edit D0 d X
#print axioms readKeys
#print axioms keyRank
#print axioms KeyCode.shear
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
variable {X : ι→Type} {a : ∀ i,Codec (X i)} {B g k0 w0 : ι→Nat}
local notation "D" => fun i=>Chirp.M (w0 i)
local notation "M" => fun i=>Twin.volume (a i) (w0 i)
local notation "Z" => fun i=>Twin.Source.plain (a i) (w0 i)

theorem digitSize (D0 : b.PolyWord (D)) (d : Nat) :
    b.PolyWord (fun i=>(Twin.digits (w0 i) d).size) := by
  induction d with
  | zero=>exact .wc 1
  | succ d ih=>exact ih.mul D0

theorem digitWord (N : b.PolyWord (M)) (W : b.PolyWord w0) : b.PolyWord (D) := by
  refine ((WordIn.wc 2).mul W).pow2 (N.small.mono ?_)
  intro i
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide : 2≤4)))
    (Nat.le_mul_of_pos_left _ (Twin.outer (a i) (w0 i)).pos)

theorem signCode {f : ∀ i,Keys (w0 i)} (r : Phase) (W : b.PolyWord w0) (D0 : b.PolyWord (D))
    (Y : KeyCode b f) : b.Computes sc (fun i=>r.sign (f i)) := by
  have h : Small b.size (fun i=>2^w0 i) :=
    D0.small.mono fun i=>Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by decide))
  unfold Phase.sign
  cases r.marked
  · exact Can.one
  · exact Wrap.chirp W W.small h (Y 0)

theorem start (r : Phase) (N : b.PolyWord (M)) (W : b.PolyWord w0) :
    FeedCode b (fun i=>r.slot.start ((Z) i) r.sign) := by
  let c := b.scan (M)
  have R := Bench.scanIndex N
  have D0 := (digitWord N W).transfer (.scan b (M))
  have w1 := W.transfer (.scan b (M))
  have mul := D0.mul D0
  have width : c.PolyWord (fun i=>2^(4*w0 i.i)) := mul.congr fun i=>by
    rw [Chirp.M,←Nat.pow_add,show 2*w0 i.i+2*w0 i.i=4*w0 i.i by omega]
  let pt (i:During (M)) := r.slot.point (a i.i) (w0 i.i) (i.j/2^(4*w0 i.i)) (i.j%2^(4*w0 i.i))
  have d15 := digitSize D0 15
  have hi := R.div width
  have lo := R.residue width
  have middle := readKeys D0 (hi.residue d15) 15
  have base := ((middle.start.start.turn 1 r.slot.j).turn 0 r.slot.i)
  have keys : KeyCode c (fun i=>(pt i).2) :=
    (base.edit D0 r.slot.j (lo.div D0)).edit D0 r.slot.i (lo.residue D0)
  have rank : c.PolyWord (fun i=>((a i.i).rank (pt i).1).val) := by
    refine (hi.div d15).congr ?_
    intro i
    have lt : i.j/2^(4*w0 i.i) < (Twin.outer (a i.i) (w0 i.i)).size :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr i.hj
    exact ((a i.i).rank_read _ ((Nat.div_lt_iff_lt_mul (Twin.digits (w0 i.i) 15).pos).mpr lt)).symm
  have out := keyRank D0 (keys.shear w1 D0 r.slot.i r.slot.j) 17
  exact ⟨((rank.mul (digitSize D0 17)).add out).dry,signCode r w1 D0 keys⟩

#print axioms signCode
#print axioms start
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
variable {X : ι→Type} {a : ∀ i,Codec (X i)} {B g k0 w0 : ι→Nat}
local notation "D" => fun i=>Chirp.M (w0 i)
local notation "M" => fun i=>Twin.volume (a i) (w0 i)
local notation "Z" => fun i=>Twin.Source.plain (a i) (w0 i)

theorem stop (r : Phase) (N : b.PolyWord (M)) (W : b.PolyWord w0) :
    FeedCode b (fun i=>r.slot.stop ((Z) i) r.sign) := by
  let c := b.scan (M)
  have R := Bench.scanIndex N
  have D0 := (digitWord N W).transfer (.scan b (M))
  have w1 := W.transfer (.scan b (M))
  have mul := D0.mul D0
  have width : c.PolyWord (fun i=>2^(4*w0 i.i)) := mul.congr fun i=>by
    rw [Chirp.M,←Nat.pow_add,show 2*w0 i.i+2*w0 i.i=4*w0 i.i by omega]
  let pt (i:During (M)) := ((Z) i.i).chart.read i.j
  let tg (i:During (M)) := r.slot.toggle (pt i)
  have d17 := digitSize D0 17
  have keys := readKeys D0 (R.residue d17) 17
  have mask : KeyCode c (fun i=>(tg i).2) := keys.shear w1 D0 r.slot.i r.slot.j
  have work := (mask.turn 0 r.slot.i).turn 1 r.slot.j
  have cut : KeyCode c (fun i=>(r.slot.cut (w0 i.i) (tg i)).2) :=
    fun j=>work (j+1+1)
  have rank : c.PolyWord (fun i=>((a i.i).rank (pt i).1).val) := by
    refine (R.div d17).congr ?_
    intro i
    have lt : i.j < (Twin.space (a i.i) (w0 i.i)).size :=
      Nat.lt_of_lt_of_eq i.hj (Twin.size _ _).symm
    exact ((a i.i).rank_read _ ((Nat.div_lt_iff_lt_mul (Twin.digits (w0 i.i) 17).pos).mpr lt)).symm
  have hi := (rank.mul (digitSize D0 15)).add (keyRank D0 cut 15)
  have lo := ((mask r.slot.j).mul D0).add (mask r.slot.i)
  exact ⟨((hi.mul width).add lo).dry,signCode r w1 D0 mask⟩

#print axioms stop
end TwinRows
end
end HalitZiyaKARTALNative71.Duet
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

namespace Active
open EntryClock.Instance.Ribbon
variable {U n m k g : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

open Port.Box
variable {z : ι→Nat→F.K}

def Coeff (mode : Bool) (B U : ι→Nat) (s : Ty) (x : ι→s.Cell) (m : ι→Nat)
    (z : ι→Nat→F.K) :=
  PolyCan mode B U s (.a sc) x (fun i=>Tape.tab (m i) (z i))

theorem scaleEdges {es : ι→List (Port.Edge F.K)} {M : ι→Nat}
    (limit : Small B U) (Z : Coeff mode B U s x m z)
    (Y : PolyCan mode B U s edgesTy x (fun i=>edges (es i)))
    (sM : Small U M) (size : ∀ i,(es i).length ≤ M i)
    (ok : ∀ i e,e∈es i → e.src=0 → e.rank<m i) :
    PolyCan mode B U s edgesTy x (fun i=>edges ((es i).map (scaledEdge (z i)))) := by
  let l i := (es i).length
  have sl : Small U l := sM.mono size
  refine listing (t:=edgeTy) edge _ limit (length Y (sl.trans limit)) sl
    (fun i=>List.length_map _) ?_
  let e (j:During l) := (es j.i)[j.j]'j.hj
  have read : PolyCan mode (fun j:During l=>B j.i) (fun j=>U j.i) (p s w) edgeTy
      (fun j=>(x j.i,j.j)) (fun j=>edge (e j)) :=
    ((lift Y l).look Can.second).congr (fun j=>listPick _ _ _ _ j.hj)
  have t := (lift Z l).look read.fst.snd
  have val := PolyCan.branch read.fst.fst (Can.mul read.snd.snd t) read.snd.snd
  refine (read.fst.pair (read.snd.fst.pair val)).congr ?_
  intro j
  rw [List.getElem_map]
  change (((e j).src,(e j).rank),((e j).mask,
    if (e j).src=0 then (e j).coeff*(Tape.tab (m j.i) (z j.i)).look (e j).rank sc.pad
    else (e j).coeff)) = edge (scaledEdge (z j.i) (e j))
  split
  · next h =>
    rw [Tape.look_tab,ite_eq_left (ok j.i _ (List.getElem_mem j.hj) h)]
    simp only [edge,scaledEdge,ite_eq_left h]
  · next h => simp only [edge,scaledEdge,ite_eq_right h]

theorem scaleOne {r : ι→Row} {M : ι→Nat}
    (limit : Small B U) (Z : Coeff mode B U s x m z)
    (Y : PolyCan mode B U s rowTy x (fun i=>opcode (r i)))
    (sM : Small U M) (size : ∀ i,HalitZiyaKARTALNative71.single (r i) ≤ M i)
    (ok : ∀ i j, j<(r i).size → ∀ e∈(r i).edges j,e.src=0 → e.rank<m i) :
    PolyCan mode B U s rowTy x (fun i=>opcode (scaled (z i) (r i))) := by
  let d i := (r i).size
  have sd : Small U d := sM.mono fun i=>Nat.le_trans (Nat.le_add_right ..) (size i)
  have E : PolyCan mode (fun j:During d=>B j.i) (fun j=>U j.i) (p s w) edgesTy
      (fun j=>(x j.i,j.j)) (fun j=>edges ((r j.i).edges j.j)) := by
    refine ((lift Y.snd.snd d).look Can.second).congr ?_
    intro j
    change (net (r j.i)).look j.j edgesTy.pad = _
    rw [net,Tape.look_tab,ite_eq_left j.hj]
  have out := scaleEdges (m:=fun j:During d=>m j.i) (z:=fun j=>z j.i) (limit.reindex During.i) (lift Z d) E
    (sM.reindex During.i)
    (fun j=>Nat.le_trans (entryBound (fun i=>((r j.i).edges i).length) j.hj)
      (Nat.le_trans (Nat.le_add_left ..) (size j.i)))
    (fun j=>ok j.i _ j.hj)
  have D : PolyCan mode B U s w x d := Y.snd.snd.len (sd.trans limit)
  exact Y.fst.pair (Y.snd.fst.pair
    (PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges ((scaled (z i) (r i)).edges j)) D out
      (sd.trans limit) sd))
#print axioms scaleOne
end Active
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

namespace Active
open EntryClock.Instance.Ribbon
variable {U n m k g : ι→Nat}
  {A C : ∀ i, Port.Box F.K (k i) (m i) (g i)}

open Port.Box
variable {z : ι→Nat→F.K}
theorem baseRank {g D : Nat} (xs : List Row) {p : Nat} {a : Port.Shape}
    (good : Port.Good g D xs p a) (r : Row) (h : r∈xs) (j : Nat) (hj : j<r.size)
    (e : Port.Edge F.K) (he : e∈r.edges j) (hs : e.src=0) : e.rank<a 0 := by
  induction xs generalizing a p with
  | nil => cases h
  | cons q qs ih =>
    rcases List.mem_cons.mp h with u|u
    · subst q
      simpa only [hs] using (good.1.2 _ hj _ he).2.1
    · have l := ih good.2 u
      simpa only [Port.put,Nat.zero_ne_add_one,ite_false] using l

theorem scaledCode {v : ∀ i, Port.Box F.K (k i) (m i)} (limit : Small B U)
    (Z : Coeff mode B U s x m z)
    (Y : Code mode B U s x v) (sa : Small U (fun i=>(v i).fee)) :
    Code mode B U s x (fun i=>(v i).weigh (z i)) := by
  let len i := (v i).rows.length
  have sl : Small U len := sa.mono fun _=>Rows.Raw.listSize _
  have L := length (t:=rowTy) (f:=opcode) (ys:=fun i=>(v i).rows) Y (sl.trans limit)
  let r (j:During len) := (v j.i).rows[j.j]'j.hj
  have read : PolyCan mode (fun j:During len=>B j.i) (fun j=>U j.i) (p s w) rowTy
      (fun j=>(x j.i,j.j)) (fun j=>opcode (r j)) :=
    ((lift Y len).look Can.second).congr (fun j=>listPick _ _ _ _ j.hj)
  have mx (j:During len) : HalitZiyaKARTALNative71.single (r j) ≤ (v j.i).fee := by
    have eq := chargeRead (v j.i).rows (Port.scans 1) j.hj
    have le := entryBound (chargeAt (v j.i).rows (Port.scans 1)) j.hj
    rw [eq,←nativeTotal,chargeTotal,Port.scans,Nat.one_mul] at le
    exact le
  have q := scaleOne (m:=fun j:During len=>m j.i) (z:=fun j=>z j.i)
    (limit.reindex During.i) (lift Z len) read (sa.reindex During.i) mx
    (fun j=>baseRank _ (v j.i).good _ (List.getElem_mem j.hj))
  have u : PolyCan mode B U s (.a rowTy) x (fun i=>sequence ((v i).rows.map (Port.Box.scaled (z i)))) := by
    refine listing (t:=rowTy) opcode _ limit L sl (fun _=>List.length_map _) (q.congr ?_)
    intro j
    rw [List.getElem_map]
  exact u
#print axioms scaledCode
end Active
end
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
  {B m n k : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}
open Port.Box
section
variable {m k : Nat}
def feed (v : Nat→Term F.K k m) (l i j : Nat) : Port.Edge F.K :=
  ⟨Port.tau (j*l) 0 l,i,(v j).1.weight i,0⟩
def slice (v : Nat→Term F.K k m) (l j : Nat) := (v j).2.place (j*l) 0

theorem terms (v : Nat→Term F.K k m) (l n i : Nat)
    (all : ∀ j,j<n → (v j).2.rows.length=l ∧ (v j).1.rank i=i) :
    stage ((List.range n).map v) 0 = Duet.chunk (slice v l) n ∧
    feeders ((List.range n).map v) 0 i = (List.range n).map (feed v l i) := by
  have aux (a t : Nat) (lt : a+t≤n) :
      stage ((List.range' a t).map v) (a*l) = (List.range' a t).flatMap (slice v l) ∧
      feeders ((List.range' a t).map v) (a*l) i = (List.range' a t).map (feed v l i) := by
    induction t generalizing a with
    | zero => exact ⟨rfl,rfl⟩
    | succ t ih =>
      obtain ⟨len,rk⟩ := all a (by omega)
      have next := ih (a+1) (by omega)
      simp only [List.range'_succ,List.map_cons,Port.Box.stage,feeders,List.flatMap_cons,
        place_length,len,←Nat.succ_mul,next.1,next.2,dest,rk]
      exact ⟨rfl,rfl⟩
  have eq : List.range' 0 n = List.range n := by
    apply List.ext_getElem
    · simp
    · intros;simp
  simpa only [eq,Nat.zero_mul,Duet.chunk] using aux 0 n (Nat.le_of_eq (Nat.zero_add n))
end

variable {l : ι→Nat}

def TermCoeff (b : Bench mode ι) (B m n : ι→Nat) (z : ι→Nat→Nat→F.K) :=
  Active.Coeff mode (fun i:During n=>B i.i) (fun i=>b.size i.i)
    (b.scan n).tray (b.scan n).env (fun i=>m i.i) (fun i=>z i.i i.j)

theorem termFeeds (v : ∀ i,Nat→Term F.K (k i) (m i)) (lim : Small B b.size)
    (N : b.PolyWord n) (L : (Shell.larger b B).WordIn b.size l)
    (W : TermCoeff b B m n (fun i j=>(v i j).1.weight)) :
    PolyCan mode (fun j:During m=>B j.i) (fun j=>b.size j.i)
      (b.scan m).tray edgesTy (b.scan m).env
      (fun j=>edges ((List.range (n j.i)).map (feed (v j.i) (l j.i) j.j))) := by
  let count (j:During m) := n j.i
  let q := PolyReads.scan b m
  have size := draw q N
  have pos := scanIndex size
  let c := (b.scan m).scan count
  let U (j:During count) := b.size j.i.i
  let V (j:During count) := B j.i.i
  have bound : Small V U := (lim.reindex During.i).reindex During.i
  have y : PolyCan mode V U c.tray (.a sc) c.env
      (fun j=>Tape.tab (m j.i.i) (v j.i.i j.j).1.weight) := by
    unfold TermCoeff Active.Coeff at W
    exact Can.pipe (Can.pair Can.first.fst Can.second) (W.reindex
      (fun j:During count=>(⟨j.i.i,j.j,j.hj⟩ : During n)))
  have read : PolyCan mode V U c.tray sc c.env
      (fun j=>(v j.i.i j.j).1.weight j.i.j) := by
    refine (Can.look y Can.first.snd).congr ?_
    intro j
    erw [Tape.look_tab,ite_eq_left j.i.hj]
    rfl
  have ll : (Shell.larger c V).WordIn U (fun j=>l j.i.i) := (L.transfer (.scan _ m)).transfer (.scan ((Shell.larger b B).scan m) count)
  have jj : (Shell.larger c V).WordIn U (fun j=>j.j) := ⟨up bound pos.dry,pos.small.trans bound⟩
  have start := jj.mul ll
  have src := Active.tau start.dry ll.dry start.small ll.small
  refine Active.listing (t:=edgeTy) edge _ (lim.reindex During.i) (up (lim.reindex During.i) size.dry)
    size.small (fun _=>by rw [List.length_map,List.length_range]) ?_
  refine ((src.pair Can.first.snd).pair ((Can.wc 0).pair read)).congr ?_
  intro j
  rw [List.getElem_map,List.getElem_range]
  rfl
#print axioms terms
#print axioms termFeeds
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
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}
open Port.Box
variable {l : ι→Nat}
theorem mixedCode (v : ∀ i,Nat→Term F.K (k i) (m i)) (lim : Small B b.size)
    (M : b.PolyWord m) (N : b.PolyWord n) (L : (Shell.larger b B).WordIn b.size l)
    (pos : ∀ i,0<m i)
    (all : ∀ i j,j<n i→(v i j).2.rows.length=l i ∧ (v i j).1.rank=id)
    (W : TermCoeff b B m n (fun i j=>(v i j).1.weight))
    (Y : RowsCode (b.scan n) (fun i=>B i.i) (fun i=>(v i.i i.j).2.rows))
    (fee : Small (b.scan n).size (fun i=>(v i.i i.j).2.fee)) :
    RowsCode b B (fun i=>(Port.Box.mix ((List.range (n i)).map (v i))).rows) := by
  let c := Shell.larger b B
  have size : c.WordIn b.size n := ⟨up lim N.dry,N.small.trans lim⟩
  have start := (scanIndex size).mul (L.transfer (.scan _ n))
  have p := Active.place (A:=fun i:During n=>(v i.i i.j).2) (lim.reindex During.i)
    start.dry start.small Y fee
  have rows := Duet.concatenated (b:=c) (U:=b.size) lim size N.small
    (fun i=>slice (v i) (l i)) ⟨p,fee.mono fun i=>by
      rw [slice,place_length]
      exact Rows.Raw.listSize _⟩
  let r i := join ((List.range (n i)).map (v i)) (pos i)
  have law i j := terms (v i) (l i) (n i) j (fun a h=>⟨(all i a h).1,congrFun (all i a h).2 j⟩)
  have out := termFeeds v lim N L W
  have sides : PolyCan mode B b.size b.tray edgeNet b.env (fun i=>net (r i)) := by
    refine PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges ((r i).edges j)) (up lim M.dry)
      (out.congr ?_) (M.small.trans lim) M.small
    intro j
    exact congrArg edges (law j.i j.j).2.symm
  have last : Duet.ListCode c b.size (fun i=>[r i]) :=
    ⟨Active.singleton (t:=rowTy) opcode r
      (((Can.wc 0).pair (Can.wc 1)).pair ((up lim (M.div (.wc 1)).dry).pair sides)),Small.const _ 1⟩
  refine (rows.concat last lim).code.congr ?_
  intro i
  apply congrArg sequence
  unfold Port.Box.mix
  dsimp only
  rw [dite_eq_left (pos i),←(law i 0).1]
  rfl
#print axioms mixedCode
end
end HalitZiyaKARTALNative71.Edge
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed
open OccupiedCube OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.RecodeNative
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B m n k x y : ι→Nat} {X : ι→Type} (a : ∀ i,Codec (X i))
set_option maxHeartbeats 1000000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section

def Table (b : Bench mode ι) (B m : ι→Nat) (f : ι→Port.Chart.Map) :=
  PolyCan mode B b.size b.tray (.a (.p w w)) b.env
    (fun i=>Tape.tab (m i) (fun j=>((f i).rank j,(f i).mask j)))

theorem tabulate (lim : Small B b.size) (M : b.PolyWord m) (f : ι→Port.Chart.Map)
    (rank : (b.scan m).PolyWord (fun j=>(f j.i).rank j.j))
    (mask : PolyCan mode (fun j:During m=>B j.i) (fun j=>b.size j.i) (b.scan m).tray w (b.scan m).env
      (fun j=>(f j.i).mask j.j)) : Table b B m f :=
  PolyCan.tab (t:=.p w w) (v:=fun i j=>((f i).rank j,(f i).mask j)) (up lim M.dry)
    ((up (lim.reindex During.i) rank.dry).pair mask) (M.small.trans lim) M.small
#print axioms tabulate
end
end HalitZiyaKARTALNative71.RecodeNative
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71.RecodeNative
open Outer Active Port.Chart
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B U m n k x y : ι→Nat} {s t : Ty} {z : ι→s.Cell}
  {f g : ι→Port.Chart.Map}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 512
noncomputable section

abbrev W (mode : Bool) (B U : ι→Nat) {s : Ty} (z : ι→s.Cell) (x : ι→Nat) :=
  PolyCan mode B U s w z x
abbrev Grid (mode : Bool) (B U : ι→Nat) {s : Ty} (z : ι→s.Cell)
    (m : ι→Nat) (f : ι→Port.Chart.Map) :=
  PolyCan mode B U s (.a (.p w w)) z
    (fun i=>Tape.tab (m i) (fun j=>((f i).rank j,(f i).mask j)))
structure Bound (mode : Bool) (B U : ι→Nat) {s : Ty} (z : ι→s.Cell) (k : ι→Nat) : Prop where
  lim : Small B U
  code : W mode B U z k
  small : Small U k
  room : Small B (fun i=>2^k i)
theorem Bound.xor (a : Bound mode B U z k)
    (X : W mode B U z x) (Y : W mode B U z y)
    (hx : ∀i,x i<2^k i) (hy : ∀i,y i<2^k i) :
    W mode B U z (fun i=>x i ^^^ y i) := by
  let c : Bench mode ι := ⟨B,s,z⟩
  exact (Gate.xorCode (b:=c) (S:=U) (x:=x) (y:=y)
    ⟨a.code,a.small.trans a.lim⟩ a.small a.room
    ⟨X,a.room.mono (fun i=>Nat.le_of_lt (hx i))⟩
    ⟨Y,a.room.mono (fun i=>Nat.le_of_lt (hy i))⟩ hx hy).dry

theorem Bound.during (a : Bound mode B U z k) (n : ι→Nat) :
    Bound mode (fun j:During n=>B j.i) (fun j=>U j.i) (s:=.p s w)
      (fun j=>(z j.i,j.j)) (fun j=>k j.i) :=
  ⟨a.lim.reindex During.i,lift a.code n,a.small.reindex During.i,a.room.reindex During.i⟩
#print axioms Bound.xor
end
end HalitZiyaKARTALNative71.RecodeNative
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71.RecodeNative
open Outer Active Port.Chart
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B U m n k x y : ι→Nat} {s t : Ty} {z : ι→s.Cell}
  {f g : ι→Port.Chart.Map}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 512
noncomputable section

theorem remap (a : Bound mode B U z k) (fit : ∀ i,Fits (f i) (m i) (k i))
    (T : Grid mode B U z m f) (e : ι→Port.Edge F.K)
    (E : PolyCan mode B U s edgeTy z (fun i=>edge (e i)))
    (ok : ∀ i,(e i).src=0 → (e i).rank<m i) (mask : ∀ i,(e i).mask<2^k i) :
    PolyCan mode B U s edgeTy z (fun i=>edge (Port.Chart.edge (f i) (e i))) := by
  let A i := if (e i).rank<m i then ((f i).rank (e i).rank,(f i).mask (e i).rank) else (0,0)
  have read : PolyCan mode B U s (.p w w) z A := by
    refine (T.look E.fst.snd).congr ?_
    intro i
    rw [Tape.look_tab]
    rfl
  have h (i : ι) : (A i).2<2^k i := by
    unfold A
    split
    · next lt => exact (fit i _ lt).2
    · exact Nat.two_pow_pos _
  have R := a.xor (x:=fun i=>(e i).mask) E.snd.fst read.snd mask h
  refine (PolyCan.branch E.fst.fst ((E.fst.fst.pair read.fst).pair (R.pair E.snd.snd)) E).congr ?_
  intro i
  by_cases t : (e i).src=0
  · simp only [edge,Port.Chart.edge,t,ite_true,A,ok i t]
  · simp only [edge,Port.Chart.edge,t,ite_false]
#print axioms remap
end
end HalitZiyaKARTALNative71.RecodeNative
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71.RecodeNative
open Outer Active Port.Chart
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B U m n k x y : ι→Nat} {s t : Ty} {z : ι→s.Cell}
  {f g : ι→Port.Chart.Map}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 512
noncomputable section

theorem mapCodes {α : Type} (label : α→t.Cell) (xs : ι→List α) (op : ι→α→α)
    (lim : Small B U) (small : Small U (fun i=>(xs i).length))
    (code : PolyCan mode B U s (.a t) z (fun i=>vec label (xs i).toArray))
    (point : let l i := (xs i).length
             let item (j:During l) := (xs j.i)[j.j]'j.hj
             let atIndex (v : During l→α) :=
               PolyCan mode (fun j:During l=>B j.i) (fun j=>U j.i) (.p s w) t
                (fun j=>(z j.i,j.j)) (fun j=>label (v j))
             atIndex item → atIndex (fun j=>op j.i (item j))) :
    PolyCan mode B U s (.a t) z (fun i=>vec label ((xs i).map (op i)).toArray) := by
  let l i := (xs i).length
  have len := Active.length code (small.trans lim)
  refine listing label (fun i=>(xs i).map (op i)) lim len small (fun i=>List.length_map _) ?_
  have p := point (((Active.lift code l).look Can.second).congr (fun j=>listPick _ _ _ _ j.hj))
  exact p.congr fun j=>by rw [List.getElem_map]

theorem inList (a : Bound mode B U z k) (fit : ∀ i,Fits (f i) (m i) (k i))
    (T : Grid mode B U z m f) (es : ι→List (Port.Edge F.K))
    (E : PolyCan mode B U s edgesTy z (fun i=>edges (es i)))
    (small : Small U (fun i=>(es i).length))
    (ok : ∀ i,∀ e∈es i,(e.src=0 → e.rank<m i) ∧ e.mask<2^k i) :
    PolyCan mode B U s edgesTy z (fun i=>edges ((es i).map (Port.Chart.edge (f i)))) := by
  let l i := (es i).length
  refine mapCodes (t:=edgeTy) edge es (fun i=>Port.Chart.edge (f i)) a.lim small E ?_
  intro _ _ _ read
  exact remap (a.during l) (fun j=>fit j.i) (Active.lift T l) _ read
    (fun j=>(ok _ _ (List.getElem_mem j.hj)).1) (fun j=>(ok _ _ (List.getElem_mem j.hj)).2)
#print axioms inList
end
end HalitZiyaKARTALNative71.RecodeNative
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71.RecodeNative
open Outer Active Port.Chart
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B U m n k x y : ι→Nat} {s t : Ty} {z : ι→s.Cell}
  {f g : ι→Port.Chart.Map}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 512
noncomputable section

theorem outList (a : Bound mode B U z k)
    (X : W mode B U z x) (hx : ∀ i,x i<2^k i) (es : ι→List (Port.Edge F.K))
    (E : PolyCan mode B U s edgesTy z (fun i=>edges (es i)))
    (small : Small U (fun i=>(es i).length))
    (ok : ∀ i,∀ e∈es i,e.mask<2^k i) :
    PolyCan mode B U s edgesTy z (fun i=>edges ((es i).map (Port.Chart.shift (x i)))) := by
  let l i := (es i).length
  refine mapCodes (t:=edgeTy) edge es (fun i=>Port.Chart.shift (x i)) a.lim small E ?_
  intro _ _ _ read
  have Y := (a.during l).xor (Active.lift X l) read.snd.fst (fun j=>hx j.i)
    (fun j=>ok j.i _ (List.getElem_mem j.hj))
  exact read.fst.pair (Y.pair read.snd.snd)

variable {r : ι→Row}
def Clean (m k : Nat) (r : Row) :=
  ∀ j,j<r.size → ∀e∈r.edges j,(e.src=0 → e.rank<m) ∧ e.mask<2^k

theorem span (h : Small U (fun i=>single (r i))) : Small U (fun i=>(r i).size) :=
  h.mono fun _=>Nat.le_add_right ..

theorem groupSize (h : Small U (fun i=>single (r i))) (j : ι→Nat) (ok : ∀i,j i<(r i).size) :
    Small U (fun i=>((r i).edges (j i)).length) :=
  h.mono fun i=>Nat.le_trans (entryBound (fun l=>((r i).edges l).length) (ok i)) (Nat.le_add_left ..)
#print axioms outList
end
end HalitZiyaKARTALNative71.RecodeNative
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71.RecodeNative
open Outer Active Port.Chart
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B U m n k x y : ι→Nat} {s t : Ty} {z : ι→s.Cell}
  {f g : ι→Port.Chart.Map}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 512
noncomputable section

variable {r : ι→Row}
theorem readEdges (R : PolyCan mode B U s rowTy z (fun i=>opcode (r i))) (J : W mode B U z x)
    (ok : ∀i,x i<(r i).size) :
    PolyCan mode B U s edgesTy z (fun i=>edges ((r i).edges (x i))) := by
  refine (R.snd.snd.look J).congr ?_
  intro i
  change (net (r i)).look (x i) edgesTy.pad = _
  rw [net,Tape.look_tab,ite_eq_left (ok i)]

theorem inputRow (a : Bound mode B U z k) (fit : ∀ i,Fits (f i) (m i) (k i))
    (T : Grid mode B U z m f) (R : PolyCan mode B U s rowTy z (fun i=>opcode (r i)))
    (small : Small U (fun i=>single (r i)))
    (good : ∀ i,Clean (m i) (k i) (r i)) :
    PolyCan mode B U s rowTy z (fun i=>opcode (input (f i) (r i))) := by
  let d i := (r i).size
  have sd := span small
  have l : W mode B U z d := R.snd.snd.len (sd.trans a.lim)
  have out := inList (a.during d) (fun j=>fit j.i) (Active.lift T d)
    (fun j=>(r j.i).edges j.j)
    (readEdges (r:=fun j:During d=>r j.i) (x:=During.j) (Active.lift R d) Can.second (fun j=>j.hj))
    (groupSize (r:=fun j:During d=>r j.i) (small.reindex During.i) During.j (fun j=>j.hj))
    (fun j=>good j.i j.j j.hj)
  exact R.fst.pair (R.snd.fst.pair (PolyCan.tab (t:=edgesTy)
    (v:=fun i j=>edges ((input (f i) (r i)).edges j)) l out (sd.trans a.lim) sd))
#print axioms inputRow
end
end HalitZiyaKARTALNative71.RecodeNative
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71.RecodeNative
open Outer Active Port.Chart
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B U m n k x y : ι→Nat} {s t : Ty} {z : ι→s.Cell}
  {f g : ι→Port.Chart.Map}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 512
noncomputable section

variable {r : ι→Row}
theorem outputRow (a : Bound mode B U z k) (fit : ∀ i,Fits (f i) (m i) (k i))
    (T : Grid mode B U z m f) (R : PolyCan mode B U s rowTy z (fun i=>opcode (r i)))
    (small : Small U (fun i=>single (r i))) (eq : ∀ i,(r i).size=m i)
    (good : ∀ i,Clean (m i) (k i) (r i)) :
    PolyCan mode B U s rowTy z (fun i=>opcode (output (f i) (r i))) := by
  let d i := (r i).size
  have sd := span small
  have l : W mode B U z d := R.snd.snd.len (sd.trans a.lim)
  let p (j:During d) := (f j.i).rank j.j
  let w0 (j:During d) := (f j.i).mask j.j
  have lt (j:During d) : j.j<m j.i := (eq j.i) ▸ j.hj
  have pos (j:During d) : p j<(r j.i).size := by rw [eq];exact (fit j.i _ (lt j)).1
  have data : PolyCan mode (fun j:During d=>B j.i) (fun j=>U j.i) (.p s w) (.p w w)
      (fun j=>(z j.i,j.j)) (fun j=>(p j,w0 j)) := by
    refine ((Active.lift T d).look Can.second).congr ?_
    intro j
    rw [Tape.look_tab,ite_eq_left (lt j)]
  have out := outList (a.during d) data.snd (fun j=>(fit j.i _ (lt j)).2)
    (fun j=>(r j.i).edges (p j))
    (readEdges (r:=fun j:During d=>r j.i) (x:=p) (Active.lift R d) data.fst pos)
    (groupSize (r:=fun j:During d=>r j.i) (small.reindex During.i) p pos)
    (fun j e he=>(good j.i _ (pos j) e he).2)
  exact R.fst.pair (R.snd.fst.pair (PolyCan.tab (t:=edgesTy)
    (v:=fun i j=>edges ((output (f i) (r i)).edges j)) l out (sd.trans a.lim) sd))

theorem outputClean {k m : Nat} {f : Port.Chart.Map} {r : Row}
    (fit : Fits f m k) (eq : r.size=m) (ok : Clean m k r) : Clean m k (output f r) := by
  intro j hj e he
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp he
  have h := fit j (by change j<r.size at hj;omega)
  have e0 := ok _ (by rw [eq];exact h.1) d hd
  exact ⟨e0.1,Nat.xor_lt_two_pow h.2 e0.2⟩
#print axioms outputRow
#print axioms outputClean
end
end HalitZiyaKARTALNative71.RecodeNative
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71.RecodeNative
open Outer Active Port.Chart
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B U m n k x y : ι→Nat} {s t : Ty} {z : ι→s.Cell}
  {f g : ι→Port.Chart.Map}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 512
noncomputable section

theorem allClean {n k m g : Nat} {rs : List Row} {sh : Port.Shape}
    (good : Port.Good g (2^k) rs n sh) (init : sh 0=m) :
    ∀ r∈rs,Clean m k r ∧ single r ≤ Port.bill (Port.scans 1) rs := by
  induction rs generalizing n sh with
  | nil => simp
  | cons a rs ih =>
    intro r hr
    rw [Port.bill,Port.scans,Nat.one_mul]
    rcases List.mem_cons.mp hr with h|h
    · subst r
      refine ⟨?_,Nat.le_add_right ..⟩
      intro j hj e he
      have E := good.1.2 _ hj _ he
      exact ⟨fun t=>by rw [←init,←t];exact E.2.1,E.2.2⟩
    · have ih0 := ih good.2 (by simp [Port.put,init]) _ h
      exact ⟨ih0.1,Nat.le_trans ih0.2 (Nat.le_add_left ..)⟩

theorem lastCost {K M : Nat} (p : Port.Box.Frame K M) (v : Port.Box.Body F.K K M) :
    single (output p.dst v.last) = single v.last := by
  have perm : Inverse p.dst v.last.size := by rw [v.size];exact p.perm
  unfold single
  rw [Port.Chart.count _ _ perm]
  rfl
#print axioms allClean
#print axioms lastCost
end
end HalitZiyaKARTALNative71.RecodeNative
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71.RecodeNative
open Outer Active Port.Chart
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B U m n k x y : ι→Nat} {s t : Ty} {z : ι→s.Cell}
  {f g : ι→Port.Chart.Map}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 512
noncomputable section

variable (v : ∀ i,Port.Box.Body F.K (k i) (m i)) (lim : Small B b.size)
    (fee : Small b.size (fun i=>(v i).box.fee))
    (code : RowsCode b B (fun i=>(v i).box.rows))
include fee in
theorem lengthSmall : Small b.size (fun i=>(v i).init.length) :=
  fee.mono fun i=>Nat.le_trans (by simp [Port.Box.Body.box]) (Rows.Raw.listSize (v i).box.rows)
include lim fee code in
theorem lengthCode : W mode B b.size b.env (fun i=>(v i).init.length) := by
  have r : Small b.size (fun i=>(v i).box.rows.length) := fee.mono fun _=>Rows.Raw.listSize _
  have A := Active.length (f:=opcode) (ys:=fun i=>(v i).box.rows) code (r.trans lim)
  exact (A.wsub (Can.wc 1) (r.trans lim).sub).congr fun i=>by simp [Port.Box.Body.box]

include lim fee code in
theorem lastCode : PolyCan mode B b.size b.tray rowTy b.env (fun i=>opcode (v i).last) := by
  refine (code.look (lengthCode v lim fee code)).congr ?_
  intro i
  rw [sequence,listPick _ _ _ _ (by simp [Port.Box.Body.box])]
  simp [Port.Box.Body.box]

include lim fee code in
theorem initCode : RowsCode b B (fun i=>(v i).init) := by
  refine listing (t:=rowTy) opcode (fun i=>(v i).init) lim (lengthCode v lim fee code)
    (lengthSmall v fee) (fun _=>rfl) ?_
  refine ((Active.lift code (fun i=>(v i).init.length)).look Can.second).congr ?_
  intro j
  have h : j.j<(v j.i).init.length := j.hj
  rw [sequence,listPick _ _ _ _ (by simp [Port.Box.Body.box];omega)]
  simp only [Port.Box.Body.box,List.getElem_append_left h]
#print axioms lastCode
#print axioms initCode
end
end HalitZiyaKARTALNative71.RecodeNative
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open Pro8.JointSelector (Line)
open Pro8.JordanTape
namespace HalitZiyaKARTALNative71.RecodeNative
open Outer Active Port.Chart
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B U m n k x y : ι→Nat} {s t : Ty} {z : ι→s.Cell}
  {f g : ι→Port.Chart.Map}
set_option maxHeartbeats 1100000
set_option maxRecDepth 3600
set_option synthInstance.maxSize 512
noncomputable section

theorem rechart (v : ∀ i,Port.Box.Body F.K (k i) (m i))
    (p : ∀ i,Port.Box.Frame (k i) (m i))
    (lim : Small B b.size) (K : b.PolyWord k) (room : Small B (fun i=>2^k i))
    (fee : Small b.size (fun i=>(v i).box.fee))
    (code : Outer.RowsCode b B (fun i=>(v i).box.rows))
    (src : Table b B m (fun i=>(p i).src)) (dst : Table b B m (fun i=>(p i).dst)) :
    RowsCode b B (fun i=>((v i).rechart (p i).src (p i).dst (p i).left (p i).right).rows) := by
  have a : Bound mode B b.size b.env k := ⟨lim,up lim K.dry,K.small,room⟩
  have clean i := allClean (v i).good rfl
  have ep i := clean i (v i).last (by simp)
  have c : Small b.size (fun i=>single (v i).last) := fee.mono fun i=>(ep i).2
  have last := outputRow a (fun i=>(p i).right) dst (lastCode v lim fee code) c
    (fun i=>(v i).size) (fun i=>(ep i).1)
  have d : Small b.size (fun i=>single (output (p i).dst (v i).last)) :=
    c.mono fun i=>Nat.le_of_eq (lastCost _ _)
  have fin := inputRow a (fun i=>(p i).left) src last d
    (fun i=>outputClean (p i).right (v i).size (ep i).1)
  let n i := (v i).init.length
  let r (j:During n) := (v j.i).init[j.j]'j.hj
  have init : RowsCode b B (fun i=>(v i).init.map (input (p i).src)) := by
    refine mapCodes (t:=rowTy) opcode (fun i=>(v i).init) (fun i=>input (p i).src)
      lim (lengthSmall v fee) (initCode v lim fee code) ?_
    intro _ _ _ read
    have h (j:During n) := clean j.i (r j) (List.mem_append_left _ (List.getElem_mem j.hj))
    exact inputRow (a.during n) (fun j=>(p j.i).left) (Active.lift src n) read
      ((fee.reindex During.i).mono fun j=>(h j).2) (fun j=>(h j).1)
  exact Active.append (t:=rowTy) opcode (ys:=fun i=>(v i).init.map (input (p i).src))
    (zs:=fun i=>[input (p i).src (output (p i).dst (v i).last)]) lim init
    (Active.singleton (t:=rowTy) opcode _ fin)
    ((lengthSmall v fee).mono fun i=>Nat.le_of_eq (List.length_map _)) (.const _ 1)
#print axioms rechart
end
end HalitZiyaKARTALNative71.RecodeNative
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
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}
open Port.Box
open Port.Box.Fan
section
variable {m k : Nat} {Y : Type} (a : Y→Packet F.K k m)
  (w : Y→Nat→Pairing F.K)
def pickTerm (xs : List Y) (j : Nat) : Term F.K k m :=
  if h : j/4 < xs.length then
    let y := xs[j/4]
    (a y).fan.outer (a y).chart (w y (j%4))
  else (⟨fun _=>0,id,fun _ h=>h⟩,Port.Box.skip)
theorem listTerms (four : ∀ y,(a y).coeff=[w y 0,w y 1,w y 2,w y 3]) (xs : List Y) :
    (xs.map a).flatMap Packet.ops =
      (List.range (xs.length*4)).map (pickTerm a w xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have e : List.range ((y::ys).length*4) =
        [0,1,2,3] ++ (List.range (ys.length*4)).map (fun j=>j+4) := by
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm,List.range_add]
      simp only [Nat.add_comm 4];rfl
    rw [List.map_cons,List.flatMap_cons,e,List.map_append,ih,List.map_map]
    congr 1
    · rw [Packet.ops,four]
      rfl
    · apply List.map_congr_left
      intro j hj
      have h := List.mem_range.mp hj
      have h0 : j/4<ys.length := by omega
      have h1 : (j+4)/4 < (y::ys).length := by rw [List.length_cons];omega
      simp only [Function.comp_apply,pickTerm,dite_eq_left h0,dite_eq_left h1]
      have e₁ : (y::ys)[(j+4)/4] = ys[j/4] := by
        simp only [show (j+4)/4 = j/4+1 by omega,List.getElem_cons_succ]
      rw [e₁,show (j+4)%4 = j%4 by omega]
end
theorem singleTerm (a : ∀ i,Packet F.K (k i) (m i)) (w₀ : ι→Pairing F.K)
    (lim : Small B b.size) (K : b.PolyWord k) (room : Small B (fun i=>2^k i))
    (fee : Small b.size (fun i=>(a i).fan.body.box.fee))
    (code : RowsCode b B (fun i=>(a i).fan.body.box.rows))
    (src : RecodeNative.Table b B m (fun i=>(a i).chart.src))
    (dst : RecodeNative.Table b B m (fun i=>(a i).chart.dst))
    (w1 : Active.Coeff mode B b.size b.tray b.env m (fun i=>(w₀ i).2)) :
    RowsCode b B (fun i=>((a i).fan.outer (a i).chart (w₀ i)).2.rows) := by
  have re := RecodeNative.rechart (fun i=>(a i).fan.body) (fun i=>(a i).chart)
    lim K room fee code src dst
  exact Active.scaledCode (v:=fun i=>(a i).fan.prog (a i).chart)
    (z:=fun i=>(w₀ i).2) lim w1 re
    (fee.mono fun i=>Nat.le_of_eq ((a i).fan.cost (a i).chart))

theorem outerLen {m k : Nat} (a:Packet F.K k m) (w₀ : Pairing F.K) :
    (a.fan.outer a.chart w₀).2.rows.length=a.fan.body.box.rows.length := by
  simp only [outer,Port.Box.weigh,List.length_map,prog,Body.rechart,
    Port.Chart.wrap,Body.box,List.length_append,List.length_cons,List.length_nil]
#print axioms listTerms
#print axioms outerLen
#print axioms singleTerm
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
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}
open Port.Box
open Port.Box.Fan
structure Tables (b : Bench mode ι) (B : ι→Nat)
    (a : ∀ i,Port.Box.Frame (k i) (m i)) (w : ι→Pairing F.K) : Prop where
  src : RecodeNative.Table b B m (fun i=>(a i).src)
  dst : RecodeNative.Table b B m (fun i=>(a i).dst)
  wt : Active.Coeff mode B b.size b.tray b.env m (fun i=>(w i).1)
  scale : Active.Coeff mode B b.size b.tray b.env m (fun i=>(w i).2)

variable {Y : ι→Type} (xs : ∀ i,List (Y i)) (a : ∀ i,Y i→Packet F.K (k i) (m i))
  (r : ∀ i,Y i→Nat→Pairing F.K)
set_option quotPrecheck false
abbrev batches (i : ι) := (xs i).length*4
def chooseLabel (j : During (batches xs)) : Y j.i :=
  (xs j.i)[j.j/4]'(by have h := j.hj;unfold batches at h;omega)
local notation "N" => batches xs
local notation "J" => During (N)
local notation "A" => fun j:J=>a j.i (chooseLabel xs j)
local notation "W" => fun j:J=>r j.i (chooseLabel xs j) (j.j%4)
local notation "V" => fun i=>pickTerm (a i) (r i) (xs i)

theorem termMatch (j : J) : (V j.i j.j)= (A j).fan.outer (A j).chart (W j) := by
  unfold pickTerm
  have h := j.hj
  unfold batches at h
  dsimp only
  rw [dite_eq_left (show j.j/4<(xs j.i).length by omega)]
  rfl

theorem packetMix (lim : Small B b.size) (M : b.PolyWord m) (K : b.PolyWord k)
    (room : Small B (fun i=>2^k i)) (pos : ∀ i,0<m i)
    (L : b.PolyWord (fun i=>(xs i).length)) (rs : ι→List Row) (code : Enrolled b B rs)
    (eq : ∀ i y,(a i y).fan.body.box.rows=rs i)
    (four : ∀ i y,(a i y).coeff=[r i y 0,r i y 1,r i y 2,r i y 3])
    (fee : Small (b.scan (N)).size (fun j=>(A j).fan.body.box.fee))
    (t : Tables (b.scan (N)) (fun i=>B i.i) (fun j=>(A j).chart) (W)) :
    RowsCode b B (fun i=>(Packet.emit ((xs i).map (a i))).rows) := by
  have z : RowsCode (b.scan (N)) (fun i=>B i.i) (fun j=>(A j).fan.body.box.rows) :=
    (Active.lift code.code (N)).congr fun _=>congrArg sequence (eq _ _).symm
  have part := singleTerm (A) (W) (lim.reindex During.i) (draw (PolyReads.scan b (N)) K)
    (room.reindex During.i) fee z t.src t.dst t.scale
  have law := termMatch xs a r
  have rows : RowsCode (b.scan (N)) (fun i=>B i.i) (fun i=>(V i.i i.j).2.rows) :=
    part.congr fun i=>congrArg (fun v=>sequence v.2.rows) (law i).symm
  have weight : TermCoeff b B m (N) (fun i j=>(V i j).1.weight) := by
    unfold TermCoeff Active.Coeff
    have wt := t.wt
    unfold Active.Coeff at wt
    exact wt.congr fun i=>congrArg (fun v=>Tape.tab (m i.i) v.1.weight) (law i).symm
  have cap : Small (b.scan (N)).size (fun i=>(V i.i i.j).2.fee) := fee.mono fun i=>by
    rw [law i]
    change (((A i).fan.prog (A i).chart).weigh (W i).2).fee ≤ _
    rw [weigh_fee,Port.Box.Fan.cost]
    exact Nat.le_refl _
  have uniform (i : ι) (j : Nat) (hj : j<(N i)) :
      (V i j).2.rows.length=(rs i).length ∧ (V i j).1.rank=id := by
    have entry : (V i j) = (A (⟨i,j,hj⟩:J)).fan.outer (A (⟨i,j,hj⟩:J)).chart
        (W (⟨i,j,hj⟩:J)) := law ⟨i,j,hj⟩
    rw [entry,outerLen,eq]
    exact ⟨rfl,rfl⟩
  have u := mixedCode (n:=N) (V) lim M (L.mul (.wc 4)) (code.length lim) pos uniform weight rows cap
  refine u.congr ?_
  intro i
  apply congrArg sequence
  dsimp only [Packet.emit]
  rw [listTerms (a i) (r i) (four i)]
#print axioms packetMix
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
namespace Blend

variable {B k0 g : ι→Nat} (v : ∀ i,Nat→Term F.K (k0 i) (m i) (g i))
set_option quotPrecheck false
local notation "term" => fun i:During n=>v i.i i.j
local notation "Q" => Shell.larger b B

open Outer
def UniformFeeds (b : Bench mode ι) (B n : ι→Nat) :=
  (∀ i j,j<n i → (v i j).1.rank=id) ∧
  Edge.TermCoeff b B m n (fun i j=>(v i j).1.weight)

theorem feedTable (lim : Small B b.size) (N : b.PolyWord n)
    (L : Each (Q) b.size n (fun i j=>(v i j).2.rows.length))
    (X : Each (Q) b.size n (fun i j=>origin (v i) j))
    (W : UniformFeeds v b B n) :
    PolyCan mode (fun j:During m=>B j.i) (fun j=>b.size j.i)
      (b.scan m).tray edgesTy (b.scan m).env
      (fun j=>edges ((List.range (n j.i)).map (feed (v j.i) j.j))) := by
  let count (j:During m) := n j.i
  let u (j:During count) : During n := ⟨j.i.i,j.j,j.hj⟩
  have size := draw (PolyReads.scan b m) N
  let c := (b.scan m).scan count
  let d (j:During count) := b.size j.i.i
  let s0 (j:During count) := B j.i.i
  have src0 := Active.tau X.dry L.dry X.small L.small
  have src : PolyCan mode s0 d c.tray w c.env
      (fun j=>(v j.i.i j.j).2.dest (origin (v j.i.i) j.j) 0) :=
    Can.pipe (Can.pair Can.first.fst Can.second) (src0.reindex u)
  have W0 := W.2
  unfold Edge.TermCoeff Active.Coeff at W0
  have y : PolyCan mode s0 d c.tray (.a sc) c.env
      (fun j=>Tape.tab (m j.i.i) (v j.i.i j.j).1.weight) :=
    Can.pipe (Can.pair Can.first.fst Can.second) (W0.reindex u)
  have weight : PolyCan mode s0 d c.tray sc c.env
      (fun j=>(v j.i.i j.j).1.weight j.i.j) := by
    refine (Can.look y Can.first.snd).congr ?_
    intro j
    erw [Tape.look_tab,ite_eq_left j.i.hj]
    rfl
  refine Active.listing (t:=edgeTy) edge _ (lim.reindex During.i)
    (PolyCan.weaken size.dry (lim.reindex During.i) (.self _))
    size.small (fun _=>by rw [List.length_map,List.length_range]) ?_
  refine ((src.pair Can.first.snd).pair ((Can.wc 0).pair weight)).congr ?_
  intro j
  rw [List.getElem_map,List.getElem_range]
  change _ = edge (feed (v j.i.i) j.i.j j.j)
  rw [feed,W.1 _ _ j.hj]
  rfl
#print axioms feedTable
theorem tableMixed (lim : Small B b.size) (M : b.PolyWord m) (N : b.PolyWord n)
    (pos : ∀ i,0<m i)
    (W : UniformFeeds v b B n)
    (Y : Cold.BoxCode (b.scan n) (fun i=>B i.i) (fun i=>((term) i).2))
    (fee : Small (b.scan n).size (fun i=>((term) i).2.fee)) :
    Cold.BoxCode b B (fun i=>Port.Box.mix ((List.range (n i)).map (v i))) := by
  let c := Shell.larger b B
  have size : c.WordIn b.size n := ⟨PolyCan.weaken N.dry lim (.self _),N.small.trans lim⟩
  have sl : Small (fun i:During n=>b.size i.i) (fun i=>((term) i).2.rows.length) :=
    fee.mono fun i=>Rows.Raw.listSize _
  have lc : ListCode (c.scan n) (fun i=>b.size i.i) (fun i=>((term) i).2.rows) := ⟨Y,sl⟩
  have L := lc.len (lim.reindex During.i)
  have start := offsets (f:=fun i j=>(v i j).2.rows.length) lim size N.small L sl
  have p := Active.place (A:=fun i:During n=>(v i.i i.j).2) (lim.reindex During.i)
    start.dry start.small Y fee
  have rows := Duet.concatenated (b:=c) (U:=b.size) lim size N.small
    (fun i=>slice (v i)) ⟨p,fee.mono fun i=>by
      rw [slice,place_length]
      exact Rows.Raw.listSize _⟩
  let r i := Port.Box.join ((List.range (n i)).map (v i)) (pos i)
  have law i j := terms (v i) (n i) j
  have out := feedTable v lim N L start W
  have sides : PolyCan mode B b.size b.tray edgeNet b.env (fun i=>net (r i)) := by
    refine PolyCan.tab (t:=edgesTy) (v:=fun i j=>edges ((r i).edges j)) (PolyCan.weaken M.dry lim (.self _))
      (out.congr ?_) (M.small.trans lim) M.small
    intro j
    exact congrArg edges (law j.i j.j).2.symm
  have last : Duet.ListCode c b.size (fun i=>[r i]) :=
    ⟨Active.singleton (t:=rowTy) opcode r
      (((Can.wc 0).pair (Can.wc 1)).pair ((PolyCan.weaken (M.div (.wc 1)).dry lim (.self _)).pair sides)),Small.const _ 1⟩
  refine (rows.concat last lim).code.congr ?_
  intro i
  apply congrArg sequence
  unfold Port.Box.mix
  dsimp only
  rw [dite_eq_left (pos i),←(law i 0).1]
  rfl
#print axioms tableMixed
end Blend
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
  {B : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}
open Port.Box
open Port.Box.Fan
open OccupiedCube OccupiedCube.Dense
structure Tile  where
  e : Engine F.K
  p₀ : Path
  d : Nat
  t : Bool
  dep : p₀.length<e.height
  pos : 0<Route.size e.q (e.mark p₀ d t)
  pop : Nonempty e.Y
namespace Tile
variable (u : Tile (F:=F))
abbrev labels := u.e.deck.labels
abbrev m := Route.size u.e.q (u.e.mark u.p₀ u.d u.t)
abbrev paths := leaves (u.t::u.p₀) (u.e.deck.homes.depth (u.t::u.p₀))
abbrev n := u.paths.length
abbrev col (y : u.e.Y) := u.e.deck.single.col u.p₀ u.d u.t u.dep u.pos y
abbrev sel := OccupiedCube.Dense.Shell.selector u.e.s u.e.k 22875

theorem divides : 2^(2*u.n) ∣ u.m := by
  obtain ⟨y⟩ := u.pop
  let v := u.col y
  change _ ∣ (retain u.e.q (u.e.mark u.p₀ u.d u.t) u.pos).size
  rw [v.space.iso.equal]
  change _ ∣ v.outer.size * (Codec.word u.n).size * (Codec.word u.n).size
  rw [word_size,Nat.mul_assoc,← Nat.pow_add,Nat.two_mul]
  exact Nat.dvd_mul_left _ _

abbrev cube := sibling u.e.s u.sel (Nat.le_refl 22875) u.n u.m u.pos u.divides
abbrev pack (y : u.e.Y) := Single.make u.e.s u.sel (Nat.le_refl 22875) (u.col y)
abbrev pairs (y : u.e.Y) (x : Nat) := ((u.pack y).coeff[x]?).getD (fun _=>0,fun _=>0)
theorem four (y : u.e.Y) : (u.pack y).coeff =
    [u.pairs y 0,u.pairs y 1,u.pairs y 2,u.pairs y 3] := rfl
theorem packEq (y : u.e.Y) : (u.pack y).fan.body.box=u.cube.box := u.cube.body_eq
theorem code : u.e.fast.code u.p₀ u.d u.t = (Packet.emit (u.labels.map u.pack)).rows := by
  change (Packet.emit (if h:u.p₀.length<u.e.height ∧ 0<u.m then
    u.labels.map (fun y=>Single.make u.e.s u.sel (Nat.le_refl 22875)
      (u.e.deck.single.col u.p₀ u.d u.t h.1 h.2 y)) else [])).rows=_
  rw [dite_eq_left (And.intro u.dep u.pos)]
theorem depth : u.n = 2^(u.e.height-(u.p₀.length+1)) := (Single.depth _ _).1
end Tile
#print axioms Tile.code
#print axioms Tile.packEq
#print axioms Tile.depth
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
  {B : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}
open Port.Box
open Port.Box.Fan
open OccupiedCube OccupiedCube.Dense

namespace Tile
variable (u : ι→Tile (F:=F))
set_option quotPrecheck false
local notation "X" => fun i=>(u i).labels
local notation "A" => fun i=>(u i).pack
local notation "W" => fun i=>(u i).pairs
local notation "N" => batches (X)
local notation "Y" => chooseLabel (X)
local notation "J" => During (N)
abbrev Plan (b : Bench mode ι) (B : ι→Nat) :=
  Tables (b.scan (N)) (fun i=>B i.i) (fun j=>((u j.i).pack (Y j)).chart)
    (fun j=>(u j.i).pairs (Y j) (j.j%4))
abbrev Build (b : Bench mode ι) (B : ι→Nat) :=
  DenseCode.Node (fun i=>(u i).e.s) (fun i=>(u i).sel) (Nat.le_refl 22875)
    b B (fun i=>(u i).n)

theorem billSmall (M : b.PolyWord (fun i=>(u i).m)) (L : b.PolyWord (fun i=>(u i).n)) :
    Small b.size (fun i=>(u i).cube.box.fee) := by
  have v : Small b.size (fun i=>Price.vol (u i).n) := by
    refine ((L.small.add (Small.const _ 1)).pow 42).mono ?_
    intro i
    unfold Price.vol Price.F
    have := Nat.log2_le_self (u i).n
    exact Nat.pow_le_pow_left (by omega) _
  refine (M.small.mul ((Small.const _ (Price.constant 22875)).mul v)).mono ?_
  intro i
  exact Nat.le_trans (u i).cube.fee (Nat.mul_le_mul_left _ (Price.bound _ _))

theorem program (lim : Small B b.size) (M : b.PolyWord (fun i=>(u i).m))
    (L : b.PolyWord (fun i=>(u i).n)) (Count : b.PolyWord (fun i=>(u i).labels.length))
    (K : b.PolyWord (fun i=>(u i).e.k)) (room : Small B (fun i=>2^(u i).e.k))
    (node : Build u b B) (t : Plan u b B) :
    RowsCode b B (fun i=>(u i).e.fast.code (u i).p₀ (u i).d (u i).t) := by
  have fee := billSmall u M L
  have code : Enrolled b B (fun i=>(u i).cube.box.rows) :=
    ⟨DenseCode.siblingFromNode (fun i=>(u i).e.s) (fun i=>(u i).sel) (Nat.le_refl 22875)
      (fun i=>(u i).pos) (fun i=>(u i).divides) lim M L node,
      fee.mono (fun _=>Rows.Raw.listSize _)⟩
  have eq (i : ι) (y : (u i).e.Y) :
      ((u i).pack y).fan.body.box.rows=(u i).cube.box.rows :=
    congrArg Port.Box.rows ((u i).packEq y)
  refine (packetMix (X) (A) (W) lim M K room (fun i=>(u i).pos) Count _ code eq
    (fun i=>(u i).four) ?_ t).congr fun i=>congrArg sequence (u i).code.symm
  exact (fee.reindex During.i).mono fun j=>
    Nat.le_of_eq (congrArg Port.Box.fee ((u j.i).packEq _))
#print axioms program
end Tile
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
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}
open Port.Box
open Port.Box.Fan
variable {Y : ι→Type} (xs : ∀ i,List (Y i)) (a : ∀ i,Y i→Packet F.K (k i) (m i))
  (r : ∀ i,Y i→Nat→Pairing F.K)
set_option quotPrecheck false
local notation "N" => batches xs
local notation "J" => During (N)
local notation "A" => fun j:J=>a j.i (chooseLabel xs j)
local notation "W" => fun j:J=>r j.i (chooseLabel xs j) (j.j%4)
local notation "V" => fun i=>pickTerm (a i) (r i) (xs i)
theorem varPacket (lim : Small B b.size) (M : b.PolyWord m) (K : b.PolyWord k)
    (room : Small B (fun i=>2^k i)) (pos : ∀ i,0<m i)
    (L : b.PolyWord (fun i=>(xs i).length))
    (z : RowsCode (b.scan (N)) (fun i=>B i.i) (fun j=>(A j).fan.body.box.rows))
    (four : ∀ i y,(a i y).coeff=[r i y 0,r i y 1,r i y 2,r i y 3])
    (fee : Small (b.scan (N)).size (fun j=>(A j).fan.body.box.fee))
    (t : Tables (b.scan (N)) (fun i=>B i.i) (fun j=>(A j).chart) (W)) :
    RowsCode b B (fun i=>(Packet.emit ((xs i).map (a i))).rows) := by
  have part := singleTerm (A) (W) (lim.reindex During.i) (draw (PolyReads.scan b (N)) K)
    (room.reindex During.i) fee z t.src t.dst t.scale
  have law := termMatch xs a r
  have rows : RowsCode (b.scan (N)) (fun i=>B i.i) (fun i=>(V i.i i.j).2.rows) :=
    part.congr fun i=>congrArg (fun v=>sequence v.2.rows) (law i).symm
  have weight : TermCoeff b B m (N) (fun i j=>(V i j).1.weight) := by
    unfold TermCoeff Active.Coeff
    have wt := t.wt
    unfold Active.Coeff at wt
    exact wt.congr fun i=>congrArg (fun v=>Tape.tab (m i.i) v.1.weight) (law i).symm
  have cap : Small (b.scan (N)).size (fun i=>(V i.i i.j).2.fee) := fee.mono fun i=>by
    rw [law i]
    change (((A i).fan.prog (A i).chart).weigh (W i).2).fee ≤ _
    rw [weigh_fee,Port.Box.Fan.cost]
    exact Nat.le_refl _
  have uniform (i : ι) (j : Nat) (hj : j<(N i)) :
      (V i j).1.rank=id := by
    have entry : (V i j) = (A (⟨i,j,hj⟩:J)).fan.outer (A (⟨i,j,hj⟩:J)).chart
        (W (⟨i,j,hj⟩:J)) := law ⟨i,j,hj⟩
    rw [entry]
    rfl
  have u := Duet.Blend.tableMixed (n:=N) (V) lim M (L.mul (.wc 4)) pos ⟨uniform,weight⟩ rows cap
  refine u.congr ?_
  intro i
  apply congrArg sequence
  dsimp only [Packet.emit]
  rw [listTerms (a i) (r i) (four i)]
#print axioms varPacket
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
variable {X : ι→Type} {a : ∀ i,Codec (X i)} {B g k0 w0 : ι→Nat}
local notation "D" => fun i=>Chirp.M (w0 i)
local notation "M" => fun i=>Twin.volume (a i) (w0 i)
local notation "Z" => fun i=>Twin.Source.plain (a i) (w0 i)

open OccupiedCube.Substitute
variable {q : ι→Nat}
    (p : ∀ i,Twin.Use (g i) (w0 i) (Twin.outer (a i) (w0 i)).size)
    (s0 : ι→Scalars F.K)
    (inner : ∀ i,Slot → Phase.BlockList (a i) F.K (k0 i) (w0 i) (q i))
    (extra : ∀ i,Phase.BlockList (a i) F.K (k0 i) (w0 i) (q i)) (back : Bool)

def Packets (b : Bench mode ι) (B : ι→Nat) :=
  Cold.BoxCode b B (fun i=>Packet.emit ((extra i).emit (s0 i)).jobs)

theorem moduleCode (Y : Packets s0 extra b B) :
    Cold.BoxCode b B (fun i=>((extra i).emit (s0 i)).moduleBox) :=
  Cold.resize (fun i=>((extra i).emit (s0 i)).exactSize) Y

local notation "P" => fun i=>Phase.produce (p i) ((Z) i) (s0 i) (inner i) (extra i) back

theorem produce (lim : Small B b.size) (N : b.PolyWord (M)) (W : b.PolyWord w0)
    (Y : ∀ r,r∈Phase.use back→Packets s0 (fun i=>inner i r) b B)
    (E : Packets s0 extra b B)
    (sf : Small b.size (fun i=>((P) i).fee)) :
    Cold.BoxCode b B (P) :=
  compileProgram p (Z) (fun i y=>((inner i y).emit (s0 i)).moduleBox)
    (fun i=>((extra i).emit (s0 i)).moduleBox) back lim N W
    (fun r _=>start (Phase.read r) N W) (fun r _=>stop (Phase.read r) N W)
    (fun r hr=>moduleCode s0 (fun i=>inner i r) (Y r hr))
    (moduleCode s0 extra E) sf

#print axioms produce
end TwinRows
end
end HalitZiyaKARTALNative71.Duet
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

open Dense Wrap

theorem toNatWord (v : ι→Parity.Word) (L : b.PolyWord n) (N : Small b.size (fun i=>2^n i))
    (bits : (b.scan n).PolyWord (fun j=>(v j.i j.j).toNat)) :
    b.PolyWord (fun i=>((Codec.word (n i)).rank (v i)).val) := by
  have H : Layout b b.size n (fun _=>1) :=
    ⟨L,L.small,⟨.wc 1,.const _ 1,.const _ 2⟩,by simpa only [Nat.mul_one]⟩
  refine (packCode H (f:=fun i j=>(v i j).toNat)
    (fun i j _=>by cases v i j <;> decide) bits).congr ?_
  intro i
  rw [Codec.word,bankWord Codec.bit false _ 1 _ rfl]
  simp only [bitNat]

theorem bankRead {Y : Type} (q : Codec Y) (z : Y) {m j : Nat} (r : Nat) (lt : j<m) :
    (Codec.bank q z m).read r j=q.read (r/q.size^j%q.size) := by
  induction m generalizing j r with
  | zero => omega
  | succ m ih =>
    cases j with
    | zero => rw [Nat.pow_zero,Nat.div_one];rfl
    | succ j =>
      change (Codec.bank q z m).read (r/q.size) j=_
      rw [ih _ (by omega),Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm q.size]
#print axioms toNatWord
#print axioms bankRead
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

open Dense Wrap

open Price OccupiedCube.Lenses

def index (r d j : Nat) := r/2^(j*d)%2^d

theorem auxBit (n x j : Nat) (h : j<controlSize n) :
    (extract (Price.m n-1) 1 ((aux n).read x) j).toNat =
    index x (Price.m n-1) (j/(Price.m n-1))/2^(j%(Price.m n-1))%2 := by
  have pos : 0<Price.m n-1 := by unfold controlSize at h;exact Nat.pos_of_ne_zero (fun z=>by rw [z,Nat.mul_zero] at h;omega)
  rw [OccupiedCube.Lenses.extract,Dense.aux,bankRead _ _ _ ((Nat.div_lt_iff_lt_mul pos).mpr h)]
  change ((Codec.word (Price.m n-1)).read
    (x/(Codec.word (Price.m n-1)).size^(j/(Price.m n-1))%(Codec.word (Price.m n-1)).size)
    (j%(Price.m n-1))).toNat = _
  rw [word_size,← Nat.pow_mul,Nat.mul_comm (Price.m n-1),readBit _ _ _ (Nat.mod_lt _ pos)]
  rfl

def group (n : Nat) := helpers n+Q n^7
theorem cellSize (n : Nat) : (cell n).size=2^group n := by
  change (Codec.word (helpers n)).size * (Codec.word (Q n^7)).size=_
  rw [word_size,word_size,← Nat.pow_add];rfl
theorem bankCell (n x j : Nat) (h : j<Price.m n) :
    (banks n).read x j=(cell n).read (index x (group n) j) := by
  rw [banks,bankRead _ _ _ h,cellSize,← Nat.pow_mul,Nat.mul_comm (group n)];rfl

theorem rowBit (n x j : Nat) (h : j<rowSize n) :
    (extract (Q n^7) 0 (fun i=>((banks n).read x i).2) j).toNat =
    (index x (group n) (j/(Q n^7))%2^(Q n^7))/2^(j%(Q n^7))%2 := by
  have pos := Nat.pow_pos (n:=7) (qpos n)
  simp only [OccupiedCube.Lenses.extract,Nat.add_zero]
  rw [bankCell _ _ _ ((Nat.div_lt_iff_lt_mul pos).mpr h)]
  change ((Codec.word (Q n^7)).read
    (index x (group n) (j/(Q n^7))%(Codec.word (Q n^7)).size) (j%(Q n^7))).toNat = _
  rw [word_size,readBit _ _ _ (Nat.mod_lt _ pos)]
theorem helperBit (n x j : Nat) (h : j<helperSize n) :
    (extract (helpers n) 0 (fun i=>((banks n).read x i).1) j).toNat =
    (index x (group n) (j/(helpers n))/2^(Q n^7))/2^(j%(helpers n))%2 := by
  have pos : 0<helpers n := by
    unfold helperSize at h
    exact Nat.pos_of_ne_zero (fun z=>by rw [z,Nat.mul_zero] at h;omega)
  simp only [OccupiedCube.Lenses.extract,Nat.add_zero]
  rw [bankCell _ _ _ ((Nat.div_lt_iff_lt_mul pos).mpr h)]
  change ((Codec.word (helpers n)).read
    (index x (group n) (j/(helpers n))/(Codec.word (Q n^7)).size) (j%(helpers n))).toNat = _
  rw [word_size,readBit _ _ _ (Nat.mod_lt _ pos)]
#print axioms helperBit
#print axioms rowBit
#print axioms auxBit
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

open Dense Wrap

open Price OccupiedCube.Lenses

structure Space (b : Bench mode ι) (n : ι→Nat) : Prop where
  dim : b.PolyWord n
  cap : Small b.size (fun i=>2^n i)
  big : ∀ i,12 ≤ grade (n i)

theorem Space.pull {c : Bench mode κ} {u : κ→ι} (d : Space b n) (f : c.FreeReads b u) :
    Space c (fun i=>n (u i)) :=
  ⟨draw (b:=c) (q:=b) (f:=u) ⟨f.1.toPoly _, f.2⟩ d.dim,(d.cap.reindex u).trans f.covers,fun i=>d.big (u i)⟩

theorem Space.size (d : Space b n) (X : b.PolyWord x) (le : ∀ i,x i ≤ n i) :
    b.PolyWord (fun i=>2^x i) :=
  X.pow2 (d.cap.mono fun i=>Nat.pow_le_pow_right (by decide) (le i))
theorem Space.axis (d : Space b n) (q : Axis) :
    b.PolyWord (fun i=>2^q.width (n i)) :=
  d.size (width q d.dim d.cap) (fun i=>Nat.le_of_lt (q.smaller _ (d.big i)))
theorem Space.quota (d : Space b n) : b.PolyWord (fun i=>Q (n i)) :=
  d.size (grading d.dim) (fun _=>Nat.le_trans (Nat.div_le_self _ _) (Nat.log2_le_self _))
theorem Space.cells (d : Space b n) : b.PolyWord (fun i=>Price.m (n i)) :=
  (WordIn.wc 32).mul (powerFixed d.quota 2)
theorem Space.help (d : Space b n) : b.PolyWord (fun i=>helpers (n i)) :=
  ((WordIn.wc 35).mul ((WordIn.wc (2^11)).mul (powerFixed d.quota 4))).mul (powerFixed d.quota 3)

theorem Space.room (d : Space b n) (i : ι) :
    controlSize (n i) + Price.m (n i) * group (n i) ≤ n i := by
  have x := Price.fits (n i) (d.big i)
  have y := Price.decrease (n i) (d.big i)
  rw [Spectators.split_bits] at x
  unfold group
  rw [Nat.mul_add]
  change controlSize _ + (helperSize _ + rowSize _) ≤ _
  omega
#print axioms Space.room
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

open Dense Wrap

open Price OccupiedCube.Lenses

variable {d j v : ι→Nat}
theorem Space.indexed (a : Space b n) (X : b.PolyWord x) (D : b.PolyWord d)
    (J : b.PolyWord j) (le : ∀ i,j i<Price.m (n i))
    (fit : ∀ i,Price.m (n i)*d i≤n i) :
    b.PolyWord (fun i=>index (x i) (d i) (j i)) := by
  have c := a.size D (fun i=>Nat.le_trans (Nat.le_mul_of_pos_left _ (Spectators.mpos _)) (fit i))
  have p := a.size (J.mul D) (fun i=>Nat.le_trans
    (Nat.mul_le_mul_right _ (Nat.le_of_lt (le i))) (fit i))
  exact (X.div p).residue c

theorem Space.lowBit (a : Space b n) (X : b.PolyWord x) (D : b.PolyWord d)
    (J : b.PolyWord j) (pos : ∀ i,0<d i) (fit : ∀ i,Price.m (n i)*d i≤n i) :
    b.PolyWord (fun i=>x i / 2^(j i%d i)%2) := by
  have p := a.size (J.residue D) (fun i=>Nat.le_trans (Nat.le_of_lt
    (Nat.mod_lt _ (pos i))) (Nat.le_trans (Nat.le_mul_of_pos_left _ (Spectators.mpos _)) (fit i)))
  exact (X.div p).residue (.wc 2)
#print axioms Space.indexed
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

open Dense Wrap

open Price OccupiedCube.Lenses

theorem Space.controlWord (a : Space b n) (X : b.PolyWord x) :
    b.PolyWord (fun i=>((Codec.word (controlSize (n i))).rank
      (OccupiedCube.Lenses.extract (Price.m (n i)-1) 1 ((aux (n i)).read (x i)))).val) := by
  let d i := controlSize (n i)
  have D : b.PolyWord d := width .control a.dim a.cap
  refine toNatWord _ D (a.axis .control).small ?_
  let f : (b.scan d).FreeReads b During.i := .scan b d
  have b0 := a.pull f
  have W := b0.cells.sub (.wc 1)
  have J := Bench.scanIndex D
  have hj (i:During d) : i.j<Price.m (n i.i)*(Price.m (n i.i)-1) := i.hj
  have p (i:During d) : 0<(Price.m (n i.i)-1) :=
    Nat.pos_of_ne_zero (fun z=>by have t := hj i;rw [z,Nat.mul_zero] at t;omega)
  have l (i:During d) : i.j/(Price.m (n i.i)-1)<Price.m (n i.i) :=
    (Nat.div_lt_iff_lt_mul (p i)).mpr (hj i)
  have r (i:During d) : controlSize (n i.i) ≤ n i.i :=
    Nat.le_of_lt (Axis.smaller _ (a.big i.i) .control)
  have v := b0.indexed (X.transfer f) W (J.div W) l r
  refine (b0.lowBit v W J p r).congr ?_
  intro i
  exact (auxBit _ _ _ (hj i)).symm

theorem Space.rowWord (a : Space b n) (X : b.PolyWord x) :
    b.PolyWord (fun i=>((Codec.word (rowSize (n i))).rank
      (OccupiedCube.Lenses.extract (Q (n i)^7) 0 (fun t=> ((banks (n i)).read (x i) t).2))).val) := by
  let d i := rowSize (n i)
  have D : b.PolyWord d := width .rows a.dim a.cap
  refine toNatWord _ D (a.axis .rows).small ?_
  let f : (b.scan d).FreeReads b During.i := .scan b d
  have b0 := a.pull f
  have W := powerFixed b0.quota 7
  have J := Bench.scanIndex D
  have hj (i:During d) : i.j<Price.m (n i.i)*(Q (n i.i)^7) := i.hj
  have p (i:During d) : 0<(Q (n i.i)^7) :=
    Nat.pos_of_ne_zero (fun z=>by have t := hj i;rw [z,Nat.mul_zero] at t;omega)
  have l (i:During d) : i.j/(Q (n i.i)^7)<Price.m (n i.i) :=
    (Nat.div_lt_iff_lt_mul (p i)).mpr (hj i)
  have r (i:During d) : rowSize (n i.i) ≤ n i.i :=
    Nat.le_of_lt (Axis.smaller _ (a.big i.i) .rows)
  have bulk := b0.help.add (powerFixed b0.quota 7)
  have data := b0.indexed (X.transfer f) bulk (J.div W) l
    (fun i=>Nat.le_trans (Nat.le_add_left ..) (a.room i.i))
  have block := b0.size (powerFixed b0.quota 7) (fun i=>Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Spectators.mpos (n i.i)))
    (Nat.le_of_lt (Axis.smaller _ (a.big i.i) .rows)))
  have v := data.residue block
  refine (b0.lowBit v W J p r).congr ?_
  intro i
  exact (rowBit _ _ _ (hj i)).symm

theorem Space.helperWord (a : Space b n) (X : b.PolyWord x) :
    b.PolyWord (fun i=>((Codec.word (helperSize (n i))).rank
      (OccupiedCube.Lenses.extract (helpers (n i)) 0 (fun t=> ((banks (n i)).read (x i) t).1))).val) := by
  let d i := helperSize (n i)
  have D : b.PolyWord d := width .helpers a.dim a.cap
  refine toNatWord _ D (a.axis .helpers).small ?_
  let f : (b.scan d).FreeReads b During.i := .scan b d
  have b0 := a.pull f
  have W := b0.help
  have J := Bench.scanIndex D
  have hj (i:During d) : i.j<Price.m (n i.i)*(helpers (n i.i)) := i.hj
  have p (i:During d) : 0<(helpers (n i.i)) :=
    Nat.pos_of_ne_zero (fun z=>by have t := hj i;rw [z,Nat.mul_zero] at t;omega)
  have l (i:During d) : i.j/(helpers (n i.i))<Price.m (n i.i) :=
    (Nat.div_lt_iff_lt_mul (p i)).mpr (hj i)
  have r (i:During d) : helperSize (n i.i) ≤ n i.i :=
    Nat.le_of_lt (Axis.smaller _ (a.big i.i) .helpers)
  have bulk := b0.help.add (powerFixed b0.quota 7)
  have data := b0.indexed (X.transfer f) bulk (J.div W) l
    (fun i=>Nat.le_trans (Nat.le_add_left ..) (a.room i.i))
  have block := b0.size (powerFixed b0.quota 7) (fun i=>Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Spectators.mpos (n i.i)))
    (Nat.le_of_lt (Axis.smaller _ (a.big i.i) .rows)))
  have v := data.div block
  refine (b0.lowBit v W J p r).congr ?_
  intro i
  exact (helperBit _ _ _ (hj i)).symm

#print axioms Space.helperWord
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

open Dense Wrap

open Price OccupiedCube.Lenses

theorem Space.bankSize (a : Space b n) : b.PolyWord (fun i=>(banks (n i)).size) := by
  have d := a.cells.mul (a.help.add (powerFixed a.quota 7))
  refine (a.size d (fun i=>Nat.le_trans (Nat.le_add_left ..) (a.room i))).congr ?_
  intro i
  rw [banks,Codec.bank_size,cellSize,←Nat.pow_mul,Nat.mul_comm (group (n i))]
  rfl

theorem Space.auxSize (a : Space b n) : b.PolyWord (fun i=>(Dense.aux (n i)).size) := by
  refine (a.axis .control).congr ?_
  intro i
  rw [Dense.aux,Codec.bank_size]
  change 2^controlSize (n i)=(Codec.word (Price.m (n i)-1)).size ^ Price.m (n i)
  rw [word_size,←Nat.pow_mul,Nat.mul_comm (Price.m (n i)-1)]
  rfl

theorem Space.tagCode (a : Space b n) (X : b.PolyWord x) (ok : ∀ i,x i<(chart (n i)).size) :
    b.PolyWord (fun i=>((tag (n i)).rank ((chart (n i)).read (x i)).1.rank).val) := by
  have P := a.size a.dim (fun _=>Nat.le_refl _)
  refine ((X.div P).div (a.auxSize.mul a.bankSize)).congr ?_
  intro i
  have t : x i/(Codec.word (n i)).size<(tag (n i)).size*((Dense.aux (n i)).size*(banks (n i)).size) :=
    (Nat.div_lt_iff_lt_mul (Codec.word (n i)).pos).mpr (ok i)
  have l := (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Dense.aux (n i)).pos (banks (n i)).pos)).mpr t
  rw [←word_size]
  exact ((tag (n i)).rank_read _ l).symm
#print axioms Space.tagCode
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

open Dense Wrap

open Price OccupiedCube.Lenses

theorem Space.roll (a : Space b n) (q : Axis)
    (X : b.PolyWord x) (ok : ∀ i,x i<(chart (n i)).size) :
    b.PolyWord (fun i=>(q.toLow (n i) (x i)).val) := by
  have T := a.tagCode X ok
  have P := (a.size a.dim (fun _=>Nat.le_refl _)).congr (fun i=>(word_size (n i)).symm)
  have Z : b.PolyWord (fun i=>((Codec.word (n i)).rank
      ((chart (n i)).read (x i)).2).val) :=
    (X.residue P).congr fun i=>((Codec.word (n i)).rank_read _
      (Nat.mod_lt _ (Codec.word (n i)).pos)).symm
  have A := a.auxSize
  have B0 := a.bankSize
  have loc := (X.div P).residue (A.mul B0)
  have C := a.controlWord (loc.div B0)
  have R := a.rowWord (loc.residue B0)
  have H := a.helperWord (loc.residue B0)
  have c := (a.axis .control).congr fun i=>(word_size (controlSize (n i))).symm
  have r := (a.axis .rows).congr fun i=>(word_size (rowSize (n i))).symm
  have h := (a.axis .helpers).congr fun i=>(word_size (helperSize (n i))).symm
  cases q
  · exact (((T.mul (P.mul (r.mul h))).add ((Z.mul (r.mul h)).add ((R.mul h).add H))).mul c).add C
  · exact (((T.mul (P.mul (c.mul h))).add ((Z.mul (c.mul h)).add ((C.mul h).add H))).mul r).add R
  · exact (((T.mul (P.mul (c.mul r))).add ((Z.mul (c.mul r)).add ((C.mul r).add R))).mul h).add H
#print axioms Space.roll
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

open Dense Wrap

open Price OccupiedCube.Lenses

theorem Space.unroll (a : Space b n) (q : Axis)
    (X : b.PolyWord x) (ok : ∀ i,x i<(chart (n i)).size) :
    b.PolyWord (fun i=>(q.toFull (n i) (x i)).val) := by
  let l i := (chart (n i)).size
  have L : b.PolyWord l := chartCode a.dim a.cap
  let f : (b.scan l).FreeReads b During.i := .scan b l
  let out i := (q.toFull (n i) (x i)).val
  let val i j := if j=out i then out i else 0
  have ht (i:ι) : out i<l i := (q.toFull (n i) (x i)).isLt
  have eq (i:ι) : Port.total (l i) (val i)=out i := by
    unfold val
    rw [Port.Chart.delta,ite_eq_left (ht i)]
  have J := Bench.scanIndex L
  have A := X.transfer f
  have Y := (a.pull f).roll q J (fun i=>i.hj)
  have E := (A.sub Y).add (Y.sub A)
  have point : Each b b.size l val := by
    refine ⟨(PolyCan.branch E.dry J.dry (Can.wc 0)).congr ?_,?_⟩
    · intro i
      have iff : x i.i=(q.toLow (n i.i) i.j).val ↔ i.j=out i.i :=
        (q.invert (n i.i)).pair _ _ i.hj (ok i.i)
      change (if x i.i - (q.toLow (n i.i) i.j).val +
        ((q.toLow (n i.i) i.j).val - x i.i)=0 then i.j else 0)=val _ _
      unfold val
      split <;> split <;> omega
    · refine (L.small.reindex During.i).mono fun i=>?_
      unfold val
      split
      · exact Nat.le_of_lt (ht _)
      · exact Nat.zero_le _
  exact (Wrap.sumCode (f:=val) L L.small point (L.small.mono (fun i=>by rw [eq];exact Nat.le_of_lt (ht i)))).congr eq
#print axioms Space.unroll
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

open Dense Wrap

open Price OccupiedCube.Lenses

theorem Space.fused (a : Space b n) (q : Axis) {D : Nat} {c : ι→F.K}
    (p : ∀ i,Program (q.width (n i)) (c i) (k i) (chart (n i)).size D)
    (lim : Small B b.size) (K : b.PolyWord k) (room : Small B (fun i=>2^k i))
    (code : RowsCode b B (fun i=>(p i).box.rows)) :
    RowsCode b B (fun i=>(q.fused (n i) (p i)).rows) := by
  let frame (i:ι) : Port.Box.Frame (k i) (chart (n i)).size :=
    ⟨_,_,q.fits_in _ _,q.fits_out _ _,q.invert _⟩
  have L := chartCode a.dim a.cap
  have cost := priceBound (D:=D) (width q a.dim a.cap).small
  let f := FreeReads.scan b (fun i=>(chart (n i)).size)
  have P := a.pull f
  have J := Bench.scanIndex L
  refine RecodeNative.rechart (fun i=>(p i).body) frame lim K room ?_ ?_ ?_ ?_
  · exact (L.small.mul cost).mono fun i=>by rw [(p i).body_eq];exact (p i).fee
  · exact code.congr (fun i=>congrArg (fun z=>sequence (Port.Box.rows z)) (p i).body_eq.symm)
  · exact RecodeNative.tabulate lim L _ (P.unroll q J (fun i=>i.hj)) (Can.wc 0)
  · exact RecodeNative.tabulate lim L _ (P.roll q J (fun i=>i.hj)) (Can.wc 0)
#print axioms Space.fused
end
end HalitZiyaKARTALNative71.DenseCode
end


section
open OAI.PowerSaving hiding Line
open OAI.PowerSaving.RAM Venue Ty Bench SumRing
open EntryClock PaperCompact Graph.Signed Graph.Signed.Stationary
open PaperCompact.Cross OccupiedCube.Substitute
namespace HalitZiyaKARTALNative71.Edge
open Outer
variable [F : Venue] {ι κ : Type} {mode : Bool} {b : Bench mode ι}
  {B : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}
open Port.Box
open Port.Box.Fan
set_option quotPrecheck false
section
variable (v : ι→Engine F.K) (y : ∀ i,(v i).Y) (p₀ : ι→Path) (z : ι→Control)
local notation "Wire" => fun i=>(v i).deck.wire (p₀ i) (y i)
structure Local (b : Bench mode ι) (B : ι→Nat) : Prop where
  digit : b.PolyWord (fun i=>((Wire i).digit (z i)).toNat)
  move : b.PolyWord (fun i=>((v i).q.rank ((Wire i).move (z i))).val)
  bit : b.PolyWord (fun i=>((Wire i).bit (v i).deck.two (z i)).toNat)
  swap : b.PolyWord (fun i=>((v i).q.rank ((Wire i).swap (v i).deck.two (z i))).val)
  weight : b.Computes sc (fun i=>((v i).deck.entry (p₀ i) (y i)).c (z i))
  data : PolyCan mode B b.size b.tray w b.env
    (fun i=>(v i).deck.data (p₀ i) (y i) (z i).2.2)
end

structure Source (b : Bench mode ι) (B : ι→Nat) (v : ι→Engine F.K) : Prop where
  lim : Small B b.size
  room : Small B (fun i=>2^(v i).k)
  K : b.PolyWord (fun i=>(v i).k)
  half : b.Computes sc (fun i=>(v i).s.c)
  length : b.PolyWord (fun i=>(v i).deck.labels.length)
  pop : ∀ i,Nonempty (v i).Y
  wires : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ {j : κ→Nat} {p₀ : κ→Path} {z : κ→Control},
    c.PolyWord j → ∀ (hj : ∀ i,j i<(v (u i)).deck.labels.length),
    c.PolyWord (fun i=>Raw.number (p₀ i)) → (∀ i,(p₀ i).length=(v (u i)).height) →
    c.PolyWord (fun i=>((v (u i)).q.rank (z i)).val) → (∀ i,(v (u i)).q.ok (z i)) →
    Local (fun i=>v (u i)) (fun i=>(v (u i)).deck.labels[j i]'(hj i))
      p₀ z c (fun i=>B (u i))

abbrev Node (b : Bench mode ι) (B : ι→Nat) (v : ι→Engine F.K) :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ {m n : κ→Nat}, c.PolyWord m → c.PolyWord n →
    (∀ i,0<m i) → (∀ i,2^(2*n i) ∣ m i) →
    DenseCode.Node (fun i=>(v (u i)).s)
      (fun i=>OccupiedCube.Dense.Shell.selector (v (u i)).s (v (u i)).k 22875)
      (Nat.le_refl 22875) c (fun i=>B (u i)) n
#print axioms Source
#print axioms Node
end
end HalitZiyaKARTALNative71.Edge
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

open Dense Wrap

open Price OccupiedCube.Lenses


def RunShell (mode : Bool) :=
  ∀ {ι : Type} {b : Bench mode ι} {B k n : ι→Nat}
    (s : ι→Scalars F.K) (v : ∀ i, Supply (n i) (s i).c (k i) 22875),
    Small B b.size → Space b n → b.PolyWord k → Small B (fun i=>2^k i) →
    b.Computes sc (fun i=>(s i).c) →
    (∀ q : Axis, RowsCode b B (fun i=>((v i).slot q).rows)) →
    RowsCode b B (fun i=>(Dense.Shell.node (s i) (n i) (v i)).box.rows)

theorem fromShell (s : ι→Scalars F.K) (rule : RunShell (F:=F) mode)
    (lim : Small B b.size) (K : b.PolyWord k) (room : Small B (fun i=>2^k i))
    (half : b.Computes sc (fun i=>(s i).c)) (N : Small b.size (fun i=>2^n i)) :
    Node s (fun i=>Dense.Shell.selector (s i) (k i) 22875) (Nat.le_refl 22875) b B n := by
  intro κ c u j read same le J a0 code
  have lm : Small (fun i=>B (u i)) c.size := by rw [same];exact lim.reindex u
  have z : Space c j := ⟨J,(N.reindex u).trans read.size |>.mono
    (fun i=>Nat.pow_le_pow_right (by decide) (le i)),a0⟩
  let prev i l := build (s (u i)) (Dense.Shell.selector (s (u i)) (k (u i)) 22875)
    (Nat.le_refl 22875) l
  let v i := supply (j i) (a0 i) (fun l _=>prev i l)
  refine rule (fun i=>s (u i)) v lm z (draw read K) (room.reindex u) (pull read half) ?_
  intro q
  exact z.fused q (fun i=>provide (j i) (a0 i) (fun l _=>prev i l) q)
    lm (draw read K) (room.reindex u) (code q)
#print axioms fromShell
end
end HalitZiyaKARTALNative71.DenseCode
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

def StillCode (b : Bench mode ι) (B : ι→Nat) :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ (back : Bool) (j : ∀ i,Fin (Shared.ticks (d (u i)).q)), c.PolyWord (fun i=>(j i).val) →
    Cold.BoxCode c (fun i=>B (u i)) (fun i=>
      (d (u i)).stillTick (h (u i)) (pos (u i)) (bound (u i)) back (j i))

def MotionCode (time : ι→Nat) (b : Bench mode ι) (B : ι→Nat) :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ (j : ∀ i,Fin (Shared.ticks (d (u i)).q)), c.PolyWord (fun i=>(j i).val) →
    Edge.Authorized c (fun i=>B (u i)) (fun i=>
      Edge.moving (d (u i)) (h (u i)) (bound (u i)) (time (u i)) (j i))

include hm in
theorem layers (lim : Small B b.size) (g : Geometry d b h) (clock : b.PolyWord t)
    (seen : ∀ i,t i=0 ∨ (d i).Q≤(2^h i)^4)
    (patch : PatchCode d bound t b B)
    (st : StillCode d pos bound b B) (mv : MotionCode d bound t b B) :
    InOrder (P) (Larger) b.size back := by
  refine layerInOrder d pos bound lim g clock hm seen patch
    (tickCodes d pos bound hm lim g clock seen ?_) back
  intro κ c u link same flag z Z
  exact tickCore (fun i=>d (u i)) (fun i=>pos (u i)) (fun i=>bound (u i))
    (fun i=>hm (u i)) flag z (by rw [same];exact lim.reindex u)
    (g.via link same) (draw link clock) (fun i=>seen (u i))
    (st link same flag z Z) (fun _=>mv link same z Z)

#print axioms layers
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
namespace Block
omit F
variable {K : Type} [Lean.Grind.CommRing K] {a : Codec Control} {T : Route.Set} {k N : Nat}
  (s : Scalars K) (v : Phase.Block K k N a T)
abbrev pairs (x : Nat) := ((Phase.bake s v).coeff[x]?).getD (fun _=>0,fun _=>0)
theorem four : (Phase.bake s v).coeff =
    [pairs s v 0,pairs s v 1,pairs s v 2,pairs s v 3] := rfl
theorem divides : 2^(2*v.n) ∣ Route.size a T := by
  change _ ∣ (retain a T v.pos).size
  rw [v.column.space.iso.equal]
  change _ ∣ v.column.outer.size * (Codec.word v.n).size * (Codec.word v.n).size
  rw [word_size,Nat.mul_assoc,← Nat.pow_add,Nat.two_mul]
  exact Nat.dvd_mul_left _ _
abbrev cube := sibling s (Dense.Shell.selector s k 22875) (Nat.le_refl _) v.n _ v.pos (divides v)
theorem packEq : (Phase.bake s v).fan.body.box=(cube s v).box := (cube s v).body_eq
end Block

variable {a : ι→Codec Control} {T : ι→Route.Set} {N : ι→Nat}
  (s : ι→Scalars F.K)
  (v : ∀ i,Phase.Block F.K (k i) (N i) (a i) (T i))
set_option quotPrecheck false
local notation "M0" => fun i=>Route.size (a i) (T i)
local notation "L0" => fun i=>(v i).n
local notation "A" => fun i=>Phase.bake (s i) (v i)

theorem blockCode (rule : DenseCode.RunShell (F:=F) mode)
    (lim : Small B b.size) (K : b.PolyWord k) (room : Small B (fun i=>2^k i))
    (half : b.Computes sc (fun i=>(s i).c))
    (M : b.PolyWord (M0)) (L : b.PolyWord (L0)) :
    RowsCode b B (fun i=>(A i).fan.body.box.rows) ∧
    Small b.size (fun i=>(A i).fan.body.box.fee) := by
  have sz : Small b.size (fun i=>2^(v i).n) :=
    M.small.mono fun i=>Nat.le_trans (Nat.pow_le_pow_right (by decide)
      (show (v i).n≤2*(v i).n by omega)) (Nat.le_of_dvd (v i).pos (Block.divides (v i)))
  have z := DenseCode.siblingFromNode s (fun i=>Dense.Shell.selector (s i) (k i) 22875)
    (Nat.le_refl 22875) (fun i=>(v i).pos) (fun i=>Block.divides (v i)) lim M L (DenseCode.fromShell s rule lim K room half sz)
  have u : Small b.size (fun i=>Price.vol (v i).n) := by
    refine ((L.small.add (Small.const _ 1)).pow 42).mono ?_
    intro i
    unfold Price.vol Price.F
    have := Nat.log2_le_self (v i).n
    exact Nat.pow_le_pow_left (by omega) _
  refine ⟨z.congr (fun i=>congrArg (fun x=>sequence x.rows) (Block.packEq (s i) (v i)).symm),?_⟩
  refine (M.small.mul ((Small.const _ (Price.constant 22875)).mul u)).mono ?_
  intro i
  rw [Block.packEq]
  exact Nat.le_trans (Block.cube (s i) (v i)).fee (Nat.mul_le_mul_left _ (Price.bound _ _))

#print axioms Block.four
#print axioms Block.divides
#print axioms Block.packEq
#print axioms blockCode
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
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
open Port.Box Port.Box.Fan
open EntryClock.Contact OccupiedCube OccupiedCube.Dense

variable {a : ι→Codec Control} {T : ι→Route.Set} {N : ι→Nat}
  (s : ι→Scalars F.K)
  (xs : ∀ i,List (Phase.Block F.K (k i) (N i) (a i) (T i)))
set_option quotPrecheck false
local notation "M0" => fun i=>Route.size (a i) (T i)
local notation "P" => fun i=>Phase.bake (s i) (a:=a i) (T:=T i) (N:=N i) (k:=k i)
local notation "M4" => batches xs

def Ready (b : Bench mode ι) (B : ι→Nat) (s : ι→Scalars F.K)
    (v : ∀ i,Phase.Block F.K (k i) (N i) (a i) (T i)) (l : ι→Nat) :=
  b.PolyWord (fun i=>(v i).n) ∧
  Tables b B (fun i=>(Phase.bake (s i) (v i)).chart)
    (fun i=>Block.pairs (s i) (v i) (l i))

def Listed (b : Bench mode ι) (B : ι→Nat) :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ {j l : κ→Nat}, c.PolyWord j → ∀ h : ∀ i,j i<(xs (u i)).length,
    c.PolyWord l → (∀ i,l i<4) →
    Ready c (fun i=>B (u i)) (fun i=>s (u i)) (fun i=>(xs (u i))[j i]'(h i)) l

theorem blockRows (rule : DenseCode.RunShell (F:=F) mode)
    (lim : Small B b.size) (K : b.PolyWord k) (room : Small B (fun i=>2^k i))
    (half : b.Computes sc (fun i=>(s i).c)) (M : b.PolyWord (M0)) (pos : ∀ i,0<(M0 i))
    (L : b.PolyWord (fun i=>(xs i).length)) (z : Listed s xs b B) :
    RowsCode b B (fun i=>(Packet.emit ((xs i).map (Phase.bake (s i)))).rows) := by
  have link := PolyReads.scan b (M4)
  have J := scanIndex (L.mul (.wc 4))
  have h (j : During (M4)) : j.j/4<(xs j.i).length := by
    have h := j.hj
    unfold batches at h
    omega
  have t := z link rfl (J.div (.wc 4)) h (J.residue (.wc 4)) (fun _=>Nat.mod_lt _ (by decide))
  have p := blockCode (fun i=>s i.i) (chooseLabel xs) rule (lim.reindex During.i)
    (draw link K) (room.reindex During.i) (pull link half) (draw link M) t.1
  exact varPacket xs (fun i=>Phase.bake (s i)) (fun i=>Block.pairs (s i)) lim M K room pos L
    p.1 (fun i=>Block.four (s i)) p.2 t.2

#print axioms blockRows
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
  {B n m : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}

open OccupiedCube OccupiedCube.Parity
variable {a : ι→Codec Control} {p₀ : ∀ i,Pivot (a i) (n i)}
  {c : Bench mode κ} {u : κ→ι} {z : ι→Control}

structure Act (b : Bench mode ι) (p₀ : ∀ i,Pivot (a i) (n i)) : Prop where
  size : b.PolyWord (fun i=>(a i).size)
  dim : b.PolyWord n
  width : b.PolyWord (fun i=>2^n i)
  ops : ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ {j : κ→Nat} {z : κ→Control}, c.PolyWord j → (∀ i,j i<n (u i)) →
    c.PolyWord (fun i=>((a (u i)).rank (z i)).val) → (∀ i,(a (u i)).ok (z i)) →
    c.PolyWord (fun i=>((p₀ (u i)).read (z i) (j i)).toNat) ∧
    c.PolyWord (fun i=>((a (u i)).rank ((p₀ (u i)).move (j i) (z i))).val)

theorem Act.pull (h : Act b p₀) (link : c.PolyReads b u)
    (same : c.size=(fun i=>b.size (u i))) : Act c (fun i=>p₀ (u i)) := by
  refine ⟨draw link h.size,draw link h.dim,draw link h.width,?_⟩
  intro ρ q f j eq
  exact h.ops (j.next link) (by rw [eq,same])

theorem choice {β : ι→Bool} {x y : ι→Nat}
    (f : b.PolyWord (fun i=>(β i).toNat)) (X : b.PolyWord x) (Y : b.PolyWord y) :
    b.PolyWord (fun i=>if β i then x i else y i) := by
  refine ⟨(PolyCan.branch f.dry Y.dry X.dry).congr ?_,(X.small.add Y.small).mono ?_⟩
  · intro i;cases β i <;> rfl
  · intro i;split <;> omega

theorem Act.clear (h : Act b p₀) (rank : b.PolyWord (fun i=>((a i).rank (z i)).val))
    (ok : ∀ i,(a i).ok (z i)) :
    b.PolyWord (fun i=>((a i).rank ((p₀ i).clear (z i))).val) := by
  let x i j := (p₀ i).act ((p₀ i).read (z i)) (z i) j
  let r i j := ((a i).rank (x i j)).val
  let c := b.climbs n w r
  let link := PolyReads.climbs (t:=w) b n r
  refine ⟨PolyCan.loop (t:=w) (v:=r) h.dim.dry rank.dry ?_ h.dim.small h.dim.small,
    h.size.small.mono (fun _=>Nat.le_of_lt (Fin.isLt _))⟩
  have j := climbIndex (t:=w) h.dim r
  have cur : c.PolyWord (fun i=>r i.i i.j) :=
    ⟨Can.second.snd,(h.size.small.reindex During.i).mono fun _=>Nat.le_of_lt (Fin.isLt _)⟩
  have bit := (h.ops link rfl (z:=fun i=>z i.i) j (fun i=>i.hj) (draw link rank)
    (fun i=>ok i.i)).1
  have move := (h.ops link rfl (z:=fun i=>x i.i i.j) j (fun i=>i.hj) cur
    (fun i=>(p₀ i.i).valid _ (ok i.i) _ (Nat.le_of_lt i.hj))).2
  refine (choice bit move cur).dry.congr ?_
  intro i
  unfold r x
  rw [Pivot.act]
  split <;> rfl
#print axioms Act.clear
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
  {B n m : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}

open OccupiedCube OccupiedCube.Parity
variable {a : ι→Codec Control} {p₀ : ∀ i,Pivot (a i) (n i)}
  {c : Bench mode κ} {u : κ→ι} {z : ι→Control}

theorem eqW {x y : ι→Nat} (X : b.PolyWord x) (Y : b.PolyWord y) :
    b.PolyWord (fun i=>(decide (x i=y i)).toNat) := by
  refine ((WordIn.wc 1).sub ((X.cmp Y).add (Y.cmp X))).congr ?_
  intro i
  split <;> split <;> by_cases e:x i=y i
    <;> first | omega | rw [decide_eq_true e];rfl | rw [decide_eq_false e];rfl

omit F in
theorem quietIs {a : Codec Control} {n : Nat} (p : Pivot a n)
    {x : Control} (hx : a.ok x) :
    p.quiet x = decide ((a.rank (p.clear x)).val=(a.rank x).val) := by
  have iff : p.quiet x = true ↔ (a.rank (p.clear x)).val=(a.rank x).val := by
    constructor
    · intro eq
      have act (j : Nat) : p.act OccupiedCube.Dense.blank x j = x := by
        induction j with
        | zero=>rfl
        | succ j ih=>rw [Pivot.act];exact ih
      rw [Pivot.clear,(p.quiet_iff hx).mp eq,act]
    · intro eq
      have h := congrArg a.read eq
      rw [a.read_rank _ (show a.ok (p.clear x) from p.valid _ hx _ (Nat.le_refl _)),a.read_rank _ hx] at h
      exact (congrArg p.quiet h).symm.trans (p.cleared hx)
  exact Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq];exact iff)

theorem Act.mask (h : Act b p₀) : Mask b a (fun i=>(p₀ i).quiet) := by
  refine ⟨h.size,?_⟩
  let q i := (a i).size
  let z (j:During q) := (a j.i).read j.j
  have Z := (scanIndex h.size).congr (y:=fun j=>((a j.i).rank (z j)).val)
    (fun j=>((a j.i).rank_read _ j.hj).symm)
  have L := (h.pull (.scan b q) rfl).clear (z:=z) Z (fun j=>(a j.i).valid _ j.hj)
  exact (eqW L Z).congr fun j=>congrArg Bool.toNat (quietIs (p₀ j.i) ((a j.i).valid _ j.hj)).symm

theorem Act.word (h : Act b p₀) (rank : b.PolyWord (fun i=>((a i).rank (z i)).val))
    (ok : ∀ i,(a i).ok (z i)) :
    b.PolyWord (fun i=>((Codec.word (n i)).rank ((p₀ i).read (z i))).val) := by
  have lay : Wrap.Layout b b.size n (fun _=>1) :=
    ⟨h.dim,h.dim.small,⟨.wc 1,.const _ 1,.const _ 2⟩,h.width.small.mono
      (fun i=>by rw [Nat.mul_one];exact Nat.le_refl _)⟩
  let r := PolyReads.scan b n
  have bits := (h.ops r rfl (z:=fun j=>z j.i) (scanIndex h.dim)
     (fun j=>j.hj) (draw r rank) (fun j=>ok j.i)).1
  refine (Wrap.packCode (f:=fun i j=>((p₀ i).read (z i) j).toNat)
    lay (fun i j _=>Nat.lt_succ_of_le (Bool.toNat_le _)) bits).congr ?_
  intro i
  rw [Codec.word,Wrap.bankWord Codec.bit false _ 1 _ rfl]
  apply Port.total_congr
  intro j _
  dsimp only
  cases (p₀ i).read (z i) j <;> rfl
#print axioms Act.mask
#print axioms Act.word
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
  {B n m : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}

open OccupiedCube OccupiedCube.Parity
variable {a : ι→Codec Control} {p₀ : ∀ i,Pivot (a i) (n i)}
  {c : Bench mode κ} {u : κ→ι} {z : ι→Control}
variable {p₁ : ∀ i,Pivot (p₀ i).rest (n i)}

theorem Mask.position {f : ι→Control→Bool} (h : Mask b a f)
    (pos : ∀ i,0<Route.size (a i) (f i)) (rank : b.PolyWord (fun i=>((a i).rank (z i)).val)) :
    b.PolyWord (fun i=>((retain (a i) (f i) (pos i)).rank (z i)).val) :=
  (h.route.rank (z:=z) rank).residue h.route.size

theorem Mask.original {f : ι→Control→Bool} (h : Mask b a f)
    (pos : ∀ i,0<Route.size (a i) (f i))
    (rank : b.PolyWord (fun i=>((retain (a i) (f i) (pos i)).rank (z i)).val))
    (ok : ∀ i,(retain (a i) (f i) (pos i)).ok (z i)) :
    b.PolyWord (fun i=>((a i).rank (z i)).val) := by
  refine (h.route.readRaw pos rank).congr ?_
  intro i
  rw [Codec.read_rank _ _ (ok i)]

theorem Act.remainder (h : Act b p₀) (rank : b.PolyWord (fun i=>((a i).rank (z i)).val))
    (ok : ∀ i,(a i).ok (z i)) :
    b.PolyWord (fun i=>((p₀ i).rest.rank ((p₀ i).clear (z i))).val) :=
  Mask.position (z:=fun i=>(p₀ i).clear (z i)) h.mask (fun i=>(p₀ i).nonempty) (h.clear rank ok)

theorem Act.dest (h : Act b p₀) (s : Act b p₁)
    (J : b.PolyWord m) (lt : ∀ i,m i<(a i).size) :
    b.PolyWord (fun i=>((p₀ i).both (p₁ i)).dst (m i)) := by
  let x i := (a i).read (m i)
  let y i := (p₀ i).clear (x i)
  have rank : b.PolyWord (fun i=>((a i).rank (x i)).val) :=
    J.congr (fun i=>((a i).rank_read _ (lt i)).symm)
  have ok (i : ι) : (a i).ok (x i) := (a i).valid _ (lt i)
  have mid (i : ι) : (p₀ i).rest.ok (y i) := ((p₀ i).split.forward _ (ok i)).1
  have high := h.remainder rank ok
  have left := s.remainder (z:=y) high mid
  have v := s.word (z:=y) high mid
  have w := h.word rank ok
  have d : b.PolyWord (fun i=>(Codec.word (n i)).size) :=
    h.width.congr (fun _=>(Dense.word_size _).symm)
  exact (((left.mul d).add v).mul d).add w
#print axioms Mask.original
#print axioms Act.dest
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
  {B n m : ι→Nat}
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
set_option synthInstance.maxSize 512
noncomputable section
open EntryClock.Instance EntryClock.Instance.Copies Graph
open PhaseClock Shared KeySpace Graph.Signed.Stationary.Grid

open OccupiedCube OccupiedCube.Parity
variable {a : ι→Codec Control} {p₀ : ∀ i,Pivot (a i) (n i)}
  {c : Bench mode κ} {u : κ→ι} {z : ι→Control}

variable {Y : ι→Type} {e : ∀ i,Codec (Y i)}
  {r : ∀ i,Recode (a i) (e i)}
theorem inverseRank (M : b.PolyWord (fun i=>(a i).size))
    (x : b.PolyWord n) (lt : ∀ i,n i<(a i).size)
    (y : (b.scan (fun i=>(a i).size)).PolyWord (fun j=>(r j.i).dst j.j)) :
    b.PolyWord (fun i=>(r i).src (n i)) := by
  let m i := (a i).size
  let src i := (r i).src (n i)
  let state i j := if src i < j then src i else 0
  have orig (i : ι) : src i < m i := Fin.isLt _
  have step (i : During m) : state i.i (i.j+1) =
      if (r i.i).dst i.j = n i.i then i.j else state i.i i.j := by
    have h := (r i.i).pair i.j (n i.i) i.hj ((r i.i).equal ▸ lt i.i)
    change _ ↔ i.j=src i.i at h
    unfold state
    split <;> split <;> first | omega | split <;> omega
  have endp : b.Computes w (fun i=>state i (m i)) := by
    refine PolyCan.loop (t:=w) (v:=state) M.dry ((Can.wc 0).congr ?_) ?_ M.small M.small
    · intro i;unfold state;rw [ite_eq_right (Nat.not_lt_zero _)]
    let c := b.climbs m w state
    have link : c.FreeReads (b.scan m) id := ⟨Can.pair Can.first Can.second.fst,.self _⟩
    have idx := climbIndex (t:=w) M state
    have test := eqW (b:=c) (y.transfer link) (x.transfer (.climbs (t:=w) b m state))
    have cur : c.PolyWord (fun i=>state i.i i.j) := by
      refine ⟨Can.second.snd,(M.small.reindex During.i).mono ?_⟩
      intro i;unfold state;split
      · exact Nat.le_of_lt (orig i.i)
      · exact Nat.zero_le _
    exact (choice test idx cur).dry.congr (fun i=>by simpa only [decide_eq_true_eq] using (step i).symm)
  exact ⟨endp.congr (fun i=>ite_eq_left (orig i)),M.small.mono fun i=>Nat.le_of_lt (orig i)⟩

#print axioms inverseRank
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

open OccupiedCube OccupiedCube.Parity
variable {a : ι→Codec Control} {p₀ : ∀ i,Pivot (a i) (n i)}
  {c : Bench mode κ} {u : κ→ι} {z : ι→Control}

variable {Y : ι→Type} {e : ∀ i,Codec (Y i)}
  {r : ∀ i,Recode (a i) (e i)}
set_option quotPrecheck false
local notation "M" => fun i=>(a i).size
local notation "J" => During (M)
variable (f : ∀ i,Y i→Nat) (safe : ∀ i y,(e i).ok y→f i y<2^k i)
local notation "R" => fun i=>(r i).frame (f i) (safe i)

theorem chartTables (lim : Small B b.size)
    (size : b.PolyWord (M))
    (y : (b.scan (M)).PolyWord (fun j=>(r j.i).dst j.j))
    (code : PolyCan mode (fun j:J=>B j.i) (b.scan (M)).size
      (b.scan (M)).tray w (b.scan (M)).env
      (fun j=>f j.i ((r j.i).put ((a j.i).read j.j)))) :
    RecodeNative.Table b B (M) (fun i=>(R i).src) ∧
    RecodeNative.Table b B (M) (fun i=>(R i).dst) := by
  have tab := RecodeNative.tabulate lim size (fun i=>(R i).dst) y code
  let c := b.scan (M)
  let n (i : J) := (a i.i).size
  have link : (c.scan n).FreeReads c (fun j=>(⟨j.i.i,j.j,j.hj⟩:J)) :=
    ⟨Can.pair Can.first.fst Can.second,Small.self _⟩
  have pos := inverseRank (b:=c) (a:=fun j=>a j.i) (e:=fun j=>e j.i) (r:=fun j=>r j.i)
    (draw (.scan b (M)) size) (scanIndex size) (fun j=>j.hj) (y.transfer link)
  refine ⟨RecodeNative.tabulate lim size _ pos ?_,tab⟩
  have tape : PolyCan mode B b.size b.tray (.a w) b.env
      (fun i=>Tape.tab ((a i).size) (fun j=>f i ((r i).put ((a i).read j)))) :=
    PolyCan.tab (t:=w) (v:=fun i j=>f i ((r i).put ((a i).read j))) (up lim size.dry) code
      (size.small.trans lim) size.small
  refine (Can.look (Active.lift tape (M)) (up (lim.reindex During.i) pos.dry)).congr ?_
  intro j
  have h := (e j.i).valid j.j ((r j.i).equal ▸ j.hj)
  have h0 : (r j.i).src j.j < (a j.i).size := Fin.isLt _
  rw [Tape.look_tab,ite_eq_left h0]
  change f j.i ((r j.i).put ((a j.i).read ((r j.i).src j.j))) = f j.i ((e j.i).read j.j)
  rw [Recode.src,(a j.i).read_rank _ ((r j.i).backward _ h),(r j.i).right _ h]
#print axioms chartTables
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
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}

open OccupiedCube OccupiedCube.Parity
variable {a : ι→Codec Control} {p₀ : ∀ i,Pivot (a i) (n i)}
  {c : Bench mode κ} {u : κ→ι} {z : ι→Control}

theorem dispCode (δ : ι→Nat→Control→Nat)
    (lim : Small B b.size) (K : b.PolyWord k) (N : b.PolyWord n)
    (room : Small B (fun i=>2^k i))
    (safe : ∀ i j,j<n i→δ i j (z i)<2^k i)
    (bits : (b.scan n).PolyWord (fun j=>((p₀ j.i).read (z j.i) j.j).toNat))
    (data : PolyCan mode (fun j:During n=>B j.i) (b.scan n).size (b.scan n).tray w (b.scan n).env
      (fun j=>δ j.i j.j (z j.i))) :
    PolyCan mode B b.size b.tray w b.env (fun i=>(p₀ i).disp (δ i) (z i) (n i)) := by
  let state i := (p₀ i).disp (δ i) (z i)
  let val (j:During n) := if (p₀ j.i).read (z j.i) j.j then δ j.i j.j (z j.i) else 0
  have lt (j:During n) : val j < 2^k j.i := by
    unfold val;split
    · exact safe _ _ j.hj
    · exact Nat.two_pow_pos _
  have bound (i) (t : Nat) (ht : t≤n i) : state i t < 2^k i := by
    induction t with
    | zero=>exact Nat.two_pow_pos _
    | succ t ih=>exact Nat.xor_lt_two_pow (ih (by omega)) (lt ⟨i,t,ht⟩)
  have weight : PolyCan mode (fun j:During n=>B j.i) (b.scan n).size (b.scan n).tray w (b.scan n).env val := by
    refine (PolyCan.branch (up (lim.reindex During.i) bits.dry) (Can.wc 0) data).congr ?_
    intro j
    unfold val
    cases (p₀ j.i).read (z j.i) j.j <;> rfl
  let c := Shell.larger b B
  have n0 : c.WordIn b.size n := ⟨up lim N.dry,N.small.trans lim⟩
  have k0 : c.WordIn b.size k := ⟨up lim K.dry,K.small.trans lim⟩
  refine Bench.loopPoly (t:=w) n0 N.small state (Can.wc 0) ?_
  let a := c.climbs n w state
  let U (j:During n) := b.size j.i
  have acc : a.WordIn U (fun i=>state i.i i.j) :=
    ⟨Can.second.snd,(room.reindex During.i).mono fun j=>Nat.le_of_lt (bound _ _ (Nat.le_of_lt j.hj))⟩
  have payload : a.WordIn U val :=
    ⟨Can.pipe (Can.pair Can.first Can.second.fst) weight,
      (room.reindex During.i).mono fun j=>Nat.le_of_lt (lt j)⟩
  have link : a.FreeReads c During.i := .climbs _ _ _
  exact (Gate.xorCode (b:=a) (k0.transfer link) (K.small.reindex During.i)
    (room.reindex During.i) acc payload (fun j=>bound _ _ (Nat.le_of_lt j.hj)) lt).dry
#print axioms dispCode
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
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}
open OccupiedCube.Triangle Port.Box.Fan
theorem scalarSum (f : ι→Nat→F.K) (N : b.PolyWord n)
    (Y : (b.scan n).Computes sc (fun i=>f i.i i.j)) :
    b.Computes sc (fun i=>sum (f i) (n i)) := by
  let g i := sum (f i)
  refine PolyCan.loop (t:=sc) (v:=g) N.dry Can.zero ?_ N.small N.small
  exact Can.add Can.second.snd (Can.pipe (Can.pair Can.first Can.second.fst) Y)

def pairValues (d e a c : F.K) (j : Nat) : F.K × F.K :=
  if j=0 then (d+a*e,c) else if j=1 then (-c,d-a*e)
  else if j=2 then (-c*a,e) else (-c*e,a)

theorem pairCode (x : ι→Nat→Bool) (y : ι→Nat→F.K) {c : ι→F.K}
    (C : b.Computes sc c) (J : b.PolyWord m) (N : b.PolyWord n)
    (X : (b.scan n).PolyWord (fun i=>(x i.i i.j).toNat))
    (Y : (b.scan n).Computes sc (fun i=>y i.i i.j)) :
    b.Computes (p sc sc) (fun i=>pairValues (sum (y i) (n i))
      (sum (fun j=>if x i j then y i j else -y i j) (n i))
      (sum (fun j=>if x i j then 1 else 0) (n i)) (c i) (m i)) := by
  have d := scalarSum y N Y
  have e := scalarSum (fun i j=>if x i j then y i j else -y i j) N
    ((PolyCan.branch X.dry (PolyCan.neg Y) Y).congr fun i=>by cases x i.i i.j <;> rfl)
  have a := scalarSum (fun i j=>if x i j then 1 else 0) N
    ((PolyCan.branch (t:=sc) X.dry Can.zero Can.one).congr fun i=>by cases x i.i i.j <;> rfl)
  have c0 := PolyCan.neg C
  have v := Can.mul a e
  have other := PolyCan.branch (J.sub (.wc 2)).dry ((Can.mul c0 a).pair e) ((Can.mul c0 e).pair a)
  have lower := PolyCan.branch (J.sub (.wc 1)).dry (c0.pair (Can.sub d v)) other
  refine (PolyCan.branch J.dry ((Can.add d v).pair C) lower).congr ?_
  intro i
  unfold pairValues
  repeat
    first | rfl | omega | split
#print axioms pairCode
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
variable {d : ι→Shelf F.K} {h t : ι→Nat} {e : ι→Engine F.K}
namespace Tile
variable (v : Tile (F:=F)) (j : Nat) (lt : j<v.n)
include lt in
theorem fullPath : (home v.paths j).length=v.e.height := by
  have dep := v.dep
  rw [(Single.depth _ _).2 _ (Wire.atLeaf _ lt)]
  change (v.t::v.p₀).length+(v.e.height-(v.t::v.p₀).length)=_
  rw [List.length_cons];omega

include lt in
theorem pathNumber :
    Raw.number (home v.paths j)=(2*Raw.number v.p₀+v.t.toNat)*v.n+j := by
  let p := v.t::v.p₀
  let n := v.e.deck.homes.depth p
  have size : v.n=2^n := (Single.depth _ _).1
  have eq := traversal p n
  have e := congrArg (fun xs : List Nat=>xs[j]?) eq
  rw [List.getElem?_map,List.getElem?_eq_getElem (show j<(leaves p n).length from lt),
    List.getElem?_eq_getElem (by rw [List.length_range'];exact Nat.lt_of_lt_of_eq lt size),
    List.getElem_range',Option.map_some,Nat.one_mul] at e
  unfold Grid.home
  rw [dite_eq_left (show j<v.paths.length from lt),size]
  exact Option.some.inj e
#print axioms fullPath
#print axioms pathNumber
end Tile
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
variable {a : ι→Codec Control} {p₀ : ∀ i,Pivot (a i) (n i)}
  {p₁ : ∀ i,Pivot (p₀ i).rest (n i)}
  {δ : ι→Nat→Control→Nat} {coeff : ι→Nat→Control→F.K}

structure StepCode (b : Bench mode ι) (B : ι→Nat)
    (p₀ : ∀ i,Pivot (a i) (n i)) (p₁ : ∀ i,Pivot (p₀ i).rest (n i))
    (δ : ι→Nat→Control→Nat) (coeff : ι→Nat→Control→F.K)
    (j : ι→Nat) (z : ι→Control) : Prop where
  digit : b.PolyWord (fun i=>((p₀ i).read (z i) (j i)).toNat)
  move : b.PolyWord (fun i=>((a i).rank ((p₀ i).move (j i) (z i))).val)
  spare : (∀ i,(p₀ i).rest.ok (z i)) →
    b.PolyWord (fun i=>((p₁ i).read (z i) (j i)).toNat) ∧
    b.PolyWord (fun i=>((a i).rank ((p₁ i).move (j i) (z i))).val)
  weight : b.Computes sc (fun i=>coeff i (j i) (z i))
  data : PolyCan mode B b.size b.tray w b.env (fun i=>δ i (j i) (z i))

def Steps (b : Bench mode ι) (B : ι→Nat)
    (p₀ : ∀ i,Pivot (a i) (n i)) (p₁ : ∀ i,Pivot (p₀ i).rest (n i))
    (δ : ι→Nat→Control→Nat) (coeff : ι→Nat→Control→F.K) : Prop :=
  ∀ {κ : Type} {c : Bench mode κ} {u : κ→ι}, c.PolyReads b u →
    c.size=(fun i=>b.size (u i)) →
    ∀ {j : κ→Nat} {z : κ→Control}, c.PolyWord j → (∀ i,j i<n (u i)) →
    c.PolyWord (fun i=>((a (u i)).rank (z i)).val) → (∀ i,(a (u i)).ok (z i)) →
    StepCode c (fun i=>B (u i)) (fun i=>p₀ (u i)) (fun i=>p₁ (u i))
      (fun i=>δ (u i)) (fun i=>coeff (u i)) j z

theorem Steps.acts (steps : Steps b B p₀ p₁ δ coeff)
    (M : b.PolyWord (fun i=>(a i).size)) (N : b.PolyWord n) :
    Act b p₀ ∧ Act b p₁ := by
  have D := N.pow2 (M.small.mono fun i=>by
    rw [(p₀ i).split.equal,← OccupiedCube.Dense.word_size]
    exact Nat.le_mul_of_pos_left _ (p₀ i).rest.pos)
  have first : Act b p₀ := by
    refine ⟨M,N,D,?_⟩
    intro κ c u link same j z J lt X ok
    have h := steps link same (z:=z) J lt X ok
    exact ⟨h.digit,h.move⟩
  refine ⟨first,first.mask.route.size,N,D,?_⟩
  intro κ c u link same j z J lt X ok
  have mask := first.mask.pull link
  have R := Mask.original (z:=z) mask (fun i=>(p₀ (u i)).nonempty) X ok
  have h := (steps link same (z:=z) J lt R (fun i=>(ok i).1)).spare ok
  exact ⟨h.1,Mask.position (z:=fun i=>(p₁ (u i)).move (j i) (z i)) mask
    (fun i=>(p₀ (u i)).nonempty) h.2⟩

#print axioms Steps.acts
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
open OccupiedCube OccupiedCube.Parity OccupiedCube.Triangle

def choosePair (xs : List (Pairing F.K)) (j : Nat) :=
  xs[j]?.getD (fun _=>0,fun _=>0)

theorem pairPoint (n : Nat) (x : Control→Word) (y : Nat→Control→F.K)
    (read : Nat→Control) (c : F.K) (j : Nat) (lt : j<4) (i : Nat) :
    pairValues (totalAt n y (read i)) (signedAt n x y (read i))
      (onesAt n x F.K (read i)) c j =
    ((choosePair (coeffs n x y read c) j).1 i,(choosePair (coeffs n x y read c) j).2 i) := by
  have cases4 : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases4 with rfl|rfl|rfl|rfl <;> rfl

variable {x : ι→Control→Word} {y : ι→Nat→Control→F.K}
  {read : ι→Nat→Control} {c : ι→F.K} {lane : ι→Nat}
local notation "A" => fun i=>choosePair (coeffs (n i) (x i) (y i) (read i) (c i)) (lane i)
local notation "S" => fun j:During m=>n j.i
local notation "I" => During (S)

theorem coeffCode (lim : Small B b.size) (M : b.PolyWord m)
    (N : b.PolyWord n) (C : b.Computes sc c) (J : b.PolyWord lane) (lt : ∀ i,lane i<4)
    (X : ((b.scan m).scan (S)).PolyWord
      (fun j:I=>((x j.i.i) (read j.i.i j.i.j) j.j).toNat))
    (Y : ((b.scan m).scan (S)).Computes sc
      (fun j:I=>y j.i.i j.j (read j.i.i j.i.j))) :
    Active.Coeff mode B b.size b.tray b.env m (fun i=>(A i).1) ∧
    Active.Coeff mode B b.size b.tray b.env m (fun i=>(A i).2) := by
  let r := PolyReads.scan b m
  have pair := pairCode (fun j:During m=>x j.i (read j.i j.j))
    (fun (j:During m) t=>y j.i t (read j.i j.j))
    (Bench.pull r C) (draw r J) (draw r N) X Y
  have both := pair.congr (fun j=>pairPoint (n j.i) (x j.i) (y j.i) (read j.i) (c j.i)
    (lane j.i) (lt j.i) j.j)
  exact ⟨PolyCan.tab (t:=sc) (v:=fun i=>(A i).1) (up lim M.dry)
      (up (lim.reindex During.i) both.fst) (M.small.trans lim) M.small,
    PolyCan.tab (t:=sc) (v:=fun i=>(A i).2) (up lim M.dry)
      (up (lim.reindex During.i) both.snd) (M.small.trans lim) M.small⟩
#print axioms pairPoint
#print axioms coeffCode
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
open OccupiedCube OccupiedCube.Parity
abbrev pivotFrame {a : Codec Control} {n k : Nat} (p₀ : Pivot a n)
    (p₁ : Pivot p₀.rest n) (δ : Nat→Control→Nat)
    (safe : ∀ j, j<n → ∀ x,a.ok x → δ j x < 2^k) :=
  (p₀.both p₁).frame (fun y=>p₀.disp δ ((p₀.both p₁).get y) n)
    (fun _ h=>p₀.safe δ safe ((p₀.both p₁).backward _ h) n (Nat.le_refl _))

variable {a : ι→Codec Control} {p₀ : ∀ i,Pivot (a i) (n i)}
  {p₁ : ∀ i,Pivot (p₀ i).rest (n i)}
  {δ : ι→Nat→Control→Nat} {coeff : ι→Nat→Control→F.K}
  {c : ι→F.K} {lane : ι→Nat}

theorem pivotTables (lim : Small B b.size) (K : b.PolyWord k)
    (room : Small B (fun i=>2^k i)) (M : b.PolyWord (fun i=>(a i).size))
    (N : b.PolyWord n) (C : b.Computes sc c) (J : b.PolyWord lane) (lt : ∀ i,lane i<4)
    (steps : Steps b B p₀ p₁ δ coeff)
    (safe : ∀ i j, j<n i → ∀ x,(a i).ok x → δ i j x < 2^k i) :
    Tables b B (fun i=>pivotFrame (p₀ i) (p₁ i) (δ i) (safe i))
      (fun i=>choosePair (coeffs (n i) (p₀ i).read (coeff i) (a i).read (c i)) (lane i)) := by
  let m i := (a i).size
  let s (j:During m) := n j.i
  let v (j:During m) := (a j.i).read j.j
  have V (j:During m) := (a j.i).valid j.j j.hj
  let r := PolyReads.scan b m
  let t := PolyReads.scan (b.scan m) s
  have idx := scanIndex M
  have rank := idx.congr (y:=fun j=>((a j.i).rank (v j)).val)
    (fun j=>((a j.i).rank_read j.j j.hj).symm)
  have step := steps (t.next r) rfl (z:=fun j=>v j.i) (scanIndex (draw r N))
    (fun j=>j.hj) (draw t rank) (fun j=>V j.i)
  have wt := coeffCode (x:=fun i=>(p₀ i).read) (y:=coeff) (read:=fun i=>(a i).read)
    lim M N C J lt step.digit step.weight
  have sh := dispCode (z:=v) (p₀:=fun j=>p₀ j.i) (fun j=>δ j.i)
    (lim.reindex During.i) (draw r K) (draw r N) (room.reindex During.i)
    (fun j l hl=>safe j.i l hl _ (V j)) step.digit step.data
  have acts := steps.acts M N
  have dest := (acts.1.pull r rfl).dest (acts.2.pull r rfl) idx (fun j=>j.hj)
  let iso i := (p₀ i).both (p₁ i)
  have tab := chartTables (r:=iso) (k:=k)
    (fun i y=>(p₀ i).disp (δ i) ((iso i).get y) (n i))
    (fun i _ h=>(p₀ i).safe (δ i) (safe i) ((iso i).backward _ h) _ (Nat.le_refl _))
    lim M dest (sh.congr fun j=>congrArg (fun z=>(p₀ j.i).disp (δ j.i) z (n j.i))
      ((iso j.i).left _ (V j)).symm)
  exact ⟨tab.1,tab.2,wt.1,wt.2⟩
#print axioms pivotTables
end
end HalitZiyaKARTALNative71.Edge
end
