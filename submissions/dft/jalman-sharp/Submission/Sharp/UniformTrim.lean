import Submission.Sharp.UniformCover
import Submission.Sharp.SweepBand
import Submission.Sharp.UniformSets

set_option autoImplicit false

set_option maxRecDepth 7800

/-! # Running an indexed sequence in either order -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 90000

namespace Flow
variable {X : Type}

def up (A : ℕ → X → X) : ℕ → X → X
  | 0 => id
  | k+1 => A k ∘ up A k

def down (A : ℕ → X → X) : ℕ → X → X
  | 0 => id
  | k+1 => down A k ∘ A k

theorem down_succ (A : ℕ → X → X) (k : ℕ) :
    down A (k+1) = A 0 ∘ down (fun j => A (j+1)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [down,ih,down]
    rfl
end Flow

variable {ι : Type} {mode : Bool} {b : Bench mode ι} {X Z : ι → Type} {x : Space b X}
    {z : Space b Z} {n d : ι → ℕ}

variable {A : ∀ i, ℕ → Transfer (X i) (X i)}
    {cost : ι → ℕ → ℕ}

theorem Does.up (hn : b.PolyWord n)
    (h : Does (x.via (Space.fin hn).base) (x.via (Space.fin hn).base)
      (fun j => d j.1) (fun j => A j.1 j.2.val) (fun j => cost j.1 j.2.val)) :
    Does x x d (fun i => Flow.up (A i) (n i))
      (fun i => ∑ j ∈ range (n i), cost i j) := by
  refine (Does.repeat hn (fun i => Flow.up (A i)) (fun i j => A i j.val)
    (fun i j => cost i j.val) (fun _ => rfl) (fun _ _ => rfl) h).mono fun i => ?_
  rw [sum_range]

theorem Does.down (hn : b.PolyWord n)
    (h : Does (x.via (Space.fin hn).base) (x.via (Space.fin hn).base)
      (fun j => d j.1) (fun j => A j.1 j.2.val) (fun j => cost j.1 j.2.val)) :
    Does x x d (fun i => Flow.down (A i) (n i))
      (fun i => ∑ j ∈ range (n i), cost i j) := by
  let s := Space.fin hn
  have rev : s.scan.PolyReads s.scan (fun j => ⟨j.1,j.2.rev⟩) :=
    s.select s.base _ (((draw s.base hn).sub s.token).sub (.wc 1))
  let e i k := Flow.down (fun z => A i (z+(n i-k))) k
  have step (i) (j : Fin (n i)) : e i (j.val+1) = A i j.rev.val ∘ e i j.val := by
    unfold e
    rw [Flow.down_succ]
    congr 1
    · exact congrArg (A i) (by simp [Fin.val_rev])
    · apply congrArg (fun t => Flow.down t j.val)
      funext a
      exact congrArg (A i) (by omega)
  refine ((Does.repeat hn e (fun i j => A i j.rev.val)
    (fun i j => cost i j.rev.val) (fun _ => rfl) step (h.via rev)).mono ?_).congr ?_
  · intro i
    rw [sum_range]
    exact (Equiv.sum_comp (Fin.revPerm : Fin (n i) ≃ Fin (n i)) (fun j : Fin (n i) => cost i j.val)).le
  · intro i; simp [e]
end
end Sharp.Uniform

/-! # Two lanes of wires and switching them on a computable subset -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 90000
section
variable {X : Type}

def lanes (a b : X → ℂ) : Bool × X → ℂ := fun z => if z.1 then b z.2 else a z.2
def left (v : Bool × X → ℂ) (x : X) := v (false,x)
def right (v : Bool × X → ℂ) (x : X) := v (true,x)

@[simp] theorem left_lanes (a b : X → ℂ) : left (lanes a b) = a := rfl
@[simp] theorem right_lanes (a b : X → ℂ) : right (lanes a b) = b := rfl
end

variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {X Y Z : ι → Type}
    {x : Space b X} {y : Space b Y} {z : Space b Z} {d W : ι → ℕ} {f : κ → ι}

variable {A B : Transform X Y} {V : ι → ℕ}

abbrev Space.lanes (x : Space b X) := (Space.fixed Bool).prod x

theorem Func.lane (x : Space b X) (l : Bool) :
    Func x x.lanes (fun _ u => (l,u)) :=
  Func.pair (x:=x) (y:=Space.fixed Bool) (z:=x) (F:=fun _ _ => l) (H:=fun _ => _root_.id)
    ⟨fun _ _ _ => .wc ((Fintype.equivFin Bool) l).val⟩ (Func.id x)

namespace Does

theorem lanes (h : Does x y d A W) (g : Does x y d B V) :
    Does x y.lanes d (fun i v => Uniform.lanes (A i v) (B i v)) (fun i => W i+V i) :=
  h.zip g

theorem left (x : Space b X) : Does x.lanes x d (fun _ => Uniform.left) (fun _ => 0) :=
  wire (Func.lane x false)

theorem right (x : Space b X) : Does x.lanes x d (fun _ => Uniform.right) (fun _ => 0) :=
  wire (Func.lane x true)

theorem merge {P : ∀ i, Y i → Prop} [∀ i, DecidablePred (P i)]
    (p : Pred y P) (h : Does x y d A W) (g : Does x y d B V) :
    Does x y d (fun i v j => if P i j then A i v j else B i v j) (fun i => W i+V i) := by
  let choose i j := if P i j then false else true
  have c : Func y y.lanes (fun i j => (choose i j,j)) := by
    refine Func.pair (F:=choose) (H:=fun _ => _root_.id) ?_ (Func.id _)
    constructor
    intro κ c f e u a
    refine (iteN (p.get e u a) (.wc ((Fintype.equivFin Bool) false).val)
      (.wc ((Fintype.equivFin Bool) true).val)).congr fun i => ?_
    unfold choose
    split <;> rfl
  refine ((h.lanes g).post c).congr fun i => ?_
  funext v j
  rw [Function.comp_apply]
  unfold choose
  split <;> rfl

theorem insert {F : ∀ i, X i → Y i} (h : Func x y F) (inj : ∀ i, Function.Injective (F i)) :
    Does x y d (fun i v j => (source (F i) j).elim 0 v) (fun _ => 0) :=
  ⟨_,h.source inj,fun _ => ⟨funext fun _ => funext fun _ => Plan.route_eval ..,
    Plan.route_within _ _,(Plan.route_price _).le⟩⟩
end Does
end
end Sharp.Uniform

/-! # Moving data between Boolean initial intervals -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 110000
open Schedule.Sweep

open scoped Matrix
set_option synthInstance.maxSize 1200

namespace Bands
variable {n h k H : ℕ} {X : Type} [Fintype X] [DecidableEq X]

abbrev State (n h : ℕ) (X : Type) := Low n h × X
abbrev Vec (n h : ℕ) (X : Type) := State n h X → ℂ

def cut (h : ℕ) (v : Vec n k X) : Vec n h X := fun p =>
  if e : p.1.val.card ≤ k then v (⟨p.1.val,e⟩,p.2) else 0
omit [Fintype X] [DecidableEq X] in
@[simp] theorem cut_same (v : Vec n k X) : cut k v = v := by
  funext p
  rw [cut,dite_eq_left p.1.property]
omit [Fintype X] [DecidableEq X] in
@[simp] theorem cut_zero : cut h (0 : Vec n k X) = 0 := by
  funext p
  simp [cut]
omit [Fintype X] [DecidableEq X] in
theorem cut_cut (v : Vec n k X) (ok : h ≤ H ∨ k ≤ H) :
    cut h (cut H v) = cut h v := by
  funext p
  have := p.1.property
  simp only [cut]
  split_ifs <;> first | rfl | omega
omit [Fintype X] [DecidableEq X] in
theorem cut_add (v w : Vec n k X) : cut h (v+w) = cut h v + cut h w := by
  funext p
  simp only [cut,Pi.add_apply]
  split <;> simp
end Bands
end
end Sharp.Uniform

/-! # Computing the subset labels of a sweep in setup -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 120000
open Schedule.Sweep
set_option synthInstance.maxSize 1200

namespace Bands
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {n H : ι → ℕ} {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}

structure Frame (b : Bench mode ι) (n : ι → ℕ) : Prop where
  word : b.PolyWord n
  cap : Small b.size fun i => 2^n i

namespace Frame
variable (a : Frame b n)

include a in
theorem via (e : c.PolyReads b f) : Frame c (fun i => n (f i)) :=
  ⟨draw e a.word,(a.cap.reindex _).trans e.size⟩
include a in
theorem height : b.PolyWord fun i => top (n i) :=
  (a.word.div (.wc 2)).add ((Pro8.SpinBlock.sqrt a.word).add (.wc 1))

abbrev index := Space.fin a.word
abbrev all := a.index.sets a.cap

theorem limited (h : b.PolyWord H) : Pred a.all (fun i p => p.card ≤ H i) := by
  constructor
  intro κ c f e u r
  have m : Mask (a.index.via e) u := Mask.fromRank
    (cap:=(a.cap.reindex _).trans e.size) r
  exact Decides.le m.card (draw e h)

theorem centered : Pred a.all (fun _ p => central p) := by
  constructor
  intro κ c f e u r
  have m : Mask (a.index.via e) u := Mask.fromRank
    (cap:=(a.cap.reindex _).trans e.size) r
  have ht := draw e a.height
  exact (Decides.le m.card ht).both (Decides.le m.compl.card ht)

abbrev low (h : b.PolyWord H) : Space b (fun i => Low (n i) (H i)) :=
  (a.limited h).sub

abbrev core : Space b (fun i => Core (n i)) := a.centered.sub

abbrev room (x : Space b X) (h : b.PolyWord H) :
    Space b (fun i => State (n i) (H i) (X i)) := (a.low h).prod x

theorem read (h : b.PolyWord H) {u : ∀ i, Low (n i) (H i)}
    (r : b.PolyWord fun i => (a.low h).rank i (u i)) :
    Mask a.index (fun i => (u i).val) :=
  Mask.fromRank (cap:=a.cap) ((a.limited h).forget.get (PolyReads.along b id) u r)

theorem coreRead {u : ∀ i, Core (n i)}
    (r : b.PolyWord fun i => a.core.rank i (u i)) :
    Mask a.index (fun i => (u i).val) :=
  Mask.fromRank (cap:=a.cap) (a.centered.forget.get (PolyReads.along b id) u r)

theorem coreIn : Func a.core (a.low a.height)
    (fun _ p => ⟨p.val,p.property.1⟩) := by
  constructor
  intro κ c f e u r
  have m := (a.via e).coreRead (u:=u) r
  exact ((a.via e).limited (a.via e).height).lift
    (u:=fun i => ⟨(u i).val,(u i).property.1⟩) (m.rank (a.via e).cap)

theorem coreOut : Func a.core (a.low a.height)
    (fun _ p => ⟨p.valᶜ,p.property.2⟩) := by
  constructor
  intro κ c f e u r
  have m := (a.via e).coreRead (u:=u) r
  exact ((a.via e).limited (a.via e).height).lift
    (u:=fun i => ⟨(u i).valᶜ,(u i).property.2⟩) (m.compl.rank (a.via e).cap)
end Frame
end Bands
end
end Sharp.Uniform

/-! # Free restriction and reinsertion on a Boolean interval -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 120000
open Schedule.Sweep
set_option synthInstance.maxSize 1200

namespace Bands
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {n H k : ι → ℕ} {X : ι → Type}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {x : Space b X}

section
variable {n k H : ℕ} {X : Type}

def extend (le : k ≤ H) : State n k X → State n H X := fun p =>
  (⟨p.1.val,p.1.property.trans le⟩,p.2)

theorem extend_inj (le : k ≤ H) :
    Function.Injective (extend (n:=n) (X:=X) le) := by
  intro p q e
  exact Prod.ext (Subtype.ext (congrArg (fun j : State n H X => j.1.val) e))
    (congrArg (fun j : State n H X => j.2) e)

theorem cut_small (le : k ≤ H) (v : Vec n H X) : v ∘ extend le = cut k v := by
  funext p
  rw [cut,dite_eq_left (p.1.property.trans le)]
  rfl

theorem cut_large (le : k ≤ H) (v : Vec n k X) :
    (fun p => (source (extend le) p).elim 0 v) = cut H v := by
  funext p
  by_cases e : p.1.val.card ≤ k
  · let s : State n k X := (⟨p.1.val,e⟩,p.2)
    have g : source (extend le) p = some s := source_at _ (extend_inj le) s
    rw [g,cut,dite_eq_left e]
    rfl
  have a : ¬ ∃ u : State n k X, extend le u = p := by
    rintro ⟨u,rfl⟩
    exact e u.1.property
  rw [source,dite_eq_right a,cut,dite_eq_right e]
  rfl
end

variable {d : ι → ℕ}

namespace Frame
variable (a : Frame b n) (x : Space b X) (h : b.PolyWord H) (p : b.PolyWord k)
    (le : ∀ i, k i ≤ H i)

omit [(i : ι) → Fintype (X i)] [(i : ι) → DecidableEq (X i)] in
theorem extend : Func (a.room x p) (a.room x h) (fun i => Bands.extend (le i)) := by
  have g : Func (a.low p) (a.low h)
      (fun i u => ⟨u.val,u.property.trans (le i)⟩) := by
    constructor
    intro κ c f e u r
    have m := (a.via e).read (draw e p) (u:=u) r
    exact ((a.via e).limited (draw e h)).lift
      (u:=fun i => ⟨(u i).val,(u i).property.trans (le _)⟩) (m.rank (a.via e).cap)
  exact g.prod (Func.id x)
include le in
omit [(i : ι) → Fintype (X i)] [(i : ι) → DecidableEq (X i)] in
theorem restrict :
    Does (a.room x h) (a.room x p) d (fun i => cut (k i)) (fun _ => 0) :=
  (Does.wire (a.extend x h p le)).congr fun i => funext (cut_small (le i))
include le in
omit [(i : ι) → Fintype (X i)] [(i : ι) → DecidableEq (X i)] in
theorem insert :
    Does (a.room x p) (a.room x h) d (fun i => cut (H i)) (fun _ => 0) :=
  (Does.insert (a.extend x h p le) (fun _ => extend_inj _)).congr fun i =>
    funext (cut_large (le i))
include p in
omit [(i : ι) → Fintype (X i)] [(i : ι) → DecidableEq (X i)] in
theorem present :
    Pred (a.room x h) (fun i u => u.1.val.card ≤ k i) := by
  constructor
  intro κ c f e u r
  have v := (Func.fst (a.low h) x).get e u r
  have m := (a.via e).read (draw e h) (u:=fun j => (u j).1) v
  exact Decides.le m.card (draw e p)
end Frame
end Bands
end
end Sharp.Uniform
