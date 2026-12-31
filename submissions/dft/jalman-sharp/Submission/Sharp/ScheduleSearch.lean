import Submission.Sharp.ScheduleCapacity
import Submission.Sharp.UniformSets

set_option autoImplicit false

set_option maxHeartbeats 1300000
set_option maxRecDepth 7200

/-! # Polynomially accessible data for the finite search -/
namespace Sharp.Uniform.TinySearch
open OAI.PowerSaving RAM Ty Bench
open Finset

open scoped Matrix Kronecker
noncomputable section
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {g : μ → κ} {U K N T M : ι → ℕ}

structure Setup (b : Bench mode ι) (U K N T M : ι → ℕ) : Prop where
  range : ∀ i, RangeOK (U i) (K i) (N i) (T i) (M i)
  budget : Small b.size (fun i => 2^(U i^100))
  bits : b.PolyWord K
  labels : b.PolyWord N
  stages : b.PolyWord T
  terms : b.PolyWord M

namespace Setup
variable (s : Setup b U K N T M)

include s

theorem via (e : c.PolyReads b f) : Setup c (U ∘ f) (K ∘ f) (N ∘ f) (T ∘ f) (M ∘ f) :=
  ⟨fun _ => s.range _,(s.budget.reindex f).trans e.size,draw e s.bits,draw e s.labels,
    draw e s.stages,draw e s.terms⟩

theorem small {x : ι → ℕ} {m : ℕ} (h : ∀ i, High (U i) m (x i)) (u : m ≤ 100) :
    Small b.size x := s.budget.mono fun i => (h i).finish (s.range i).two u

theorem active_space : Small b.size fun i => 2^N i :=
  s.small (fun i => (Low.first (s.range i).N).power) (by decide)

theorem bit_space : Small b.size fun i => 2^K i :=
  s.small (fun i => (Low.first (s.range i).letters).power) (by decide)

theorem grid_space : Small b.size fun i => 9^(N i*N i) :=
  s.small (fun i => (s.range i).grid) (by decide)

theorem term_space : Small b.size fun i => (9^(N i*N i)*2^K i)^M i :=
  s.small (fun i => (s.range i).terms) (by decide)

theorem board_space : Small b.size fun i =>
    (2^N i*(9^(N i*N i)*(9^(N i*N i)*2^K i)^M i))^T i :=
  s.small (fun i => (s.range i).boards) (by decide)

theorem radix_space : Small b.size fun i => radix (K i) (N i) (T i) (M i) :=
  s.small (fun i => (s.range i).traces) (by decide)

theorem sheet_space : Small b.size fun i =>
    (radix (K i) (N i) (T i) (M i) * radix (K i) (N i) (T i) (M i)) ^
      (dims (K i) (N i)*dims (K i) (N i)) :=
  s.small (fun i => (s.range i).sheet) (by decide)

theorem trace_space : Small b.size fun i =>
    ((radix (K i) (N i) (T i) (M i) * radix (K i) (N i) (T i) (M i)) ^
      (dims (K i) (N i)*dims (K i) (N i))) ^ (T i+1) :=
  s.small (fun i => (s.range i).tables) (by decide)

theorem den_space {t : ι → ℕ} (h : ∀ i, t i ≤ T i) :
    Small b.size fun i => 4^t i := by
  apply s.small (m:=5) _ (by decide)
  intro i
  have g : Low (U i) 4 4 := le_trans (show 4 ≤ 12 by decide) (Low.twelve (s.range i).two)
  exact g.high.pow (Low.first ((h i).trans (s.range i).T))

theorem dim_word : b.PolyWord fun i => dims (K i) (N i) :=
  s.labels.mul (powerPoly (.wc 2) s.bits s.bit_space)

theorem radix_word : b.PolyWord fun i => radix (K i) (N i) (T i) (M i) := by
  have a : b.PolyWord fun i => stepBound (K i) (N i) (M i) :=
    s.dim_word.mul ((WordIn.wc 12).mul ((WordIn.wc 2).add (s.terms.mul (.wc 12))))
  have g : b.PolyWord fun i => base (K i) (N i) (M i) :=
    (WordIn.wc 1).add (s.dim_word.mul a)
  exact (powerPoly g s.stages (s.radix_space.mono fun _ => Nat.le_succ _)).add (.wc 1)
end Setup
end
end Sharp.Uniform.TinySearch

/-! # Mixed-radix enumeration of boards and product certificates -/
namespace Sharp.Uniform.TinySearch
open OAI.PowerSaving RAM Ty Bench
open Finset
open Sharp.Schedule.Regular (Bits)
open scoped Matrix Kronecker
noncomputable section
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {U K N T M : ι → ℕ}

namespace Setup
variable (s : Setup b U K N T M)

def kSpace := Space.fin s.bits
def nSpace := Space.fin s.labels
def tSpace := Space.fin s.stages
def mSpace := Space.fin s.terms
def time := Space.fin (s.stages.add (.wc 1))

def masks : Space b (fun i => Bits (K i)) := s.kSpace.sets s.bit_space
def selectors : Space b (fun i => Finset (Fin (N i))) := s.nSpace.sets s.active_space
def points : Space b (fun i => Point (K i) (N i)) := s.nSpace.prod s.masks

def grid : Space b (fun i => Grid (N i)) :=
  (s.nSpace.prod s.nSpace).arr (Space.fin (.wc 9)) s.grid_space

def termsCode : Space b (fun i => Fin (M i) → Term (K i) (N i)) :=
  s.mSpace.arr (s.grid.prod s.masks) s.term_space

def raw : Space b (fun i => Raw (K i) (N i) (M i)) :=
  s.selectors.prod (s.grid.prod s.termsCode)

def board : Space b (fun i => Board (K i) (N i) (T i) (M i)) :=
  s.tSpace.arr s.raw s.board_space

def counters := (Space.fin s.radix_word).prod (Space.fin s.radix_word)

def sheet := (s.points.prod s.points).arr s.counters s.sheet_space

def trace : Space b (fun i => Trace (K i) (N i) (T i) (M i)) :=
  s.time.arr s.sheet s.trace_space
end Setup

structure At {X : ι → Type} (x : Space b X) (a : ∀ i, X i) : Prop where
  word : b.PolyWord fun i => x.rank i (a i)

namespace At
variable {X Y : ι → Type} {x : Space b X} {y : Space b Y}
  {u v : ∀ i, X i} {z : ∀ i, Y i} {a : ∀ i, X i × Y i} {w : ∀ i, X i → Y i}

theorem via (h : At x u) (e : c.PolyReads b f) :
    At (x.via e) (fun j => u (f j)) := ⟨draw e h.word⟩

theorem left (h : At (x.prod y) a) : At x (fun i => (a i).1) :=
  ⟨Space.fst (a:=a) h.word⟩

theorem right (h : At (x.prod y) a) : At y (fun i => (a i).2) :=
  ⟨Space.snd (a:=a) h.word⟩

theorem pair (h : At x u) (r : At y z) : At (x.prod y) (fun i => (u i,z i)) :=
  ⟨Space.pair h.word r.word⟩

theorem eq (h : At x u) (r : At x v) : b.Decides fun i => u i = v i :=
  Space.eq h.word r.word

theorem read {cap : Small b.size fun i => y.n i ^ x.n i}
    (h : At (x.arr y cap) w) (r : At x u) : At y (fun i => w i (u i)) :=
  ⟨Space.read (u:=u) (v:=w) h.word r.word⟩

theorem mask [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    {S : ∀ i, Finset (X i)} {cap : Small b.size fun i => 2^x.n i}
    (h : At (x.sets cap) S) : Mask x S :=
  Mask.fromRank h.word
end At
end
end Sharp.Uniform.TinySearch

/-! # Access to the fields of a candidate -/
namespace Sharp.Uniform.TinySearch
open OAI.PowerSaving RAM Ty Bench
open Finset
open Sharp.Schedule.Regular (Bits)
open scoped Matrix Kronecker
noncomputable section
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {g : μ → κ} {U K N T M : ι → ℕ}

variable {s : Setup b U K N T M}
  {a : ∀ i, Board (K i) (N i) (T i) (M i)}
  {z : ∀ i, Trace (K i) (N i) (T i) (M i)}
  {u : ∀ i, Raw (K i) (N i) (M i)}
  {g₀ : ∀ i, Grid (N i)}
  {l : ∀ i, Bits (K i)}
  {j : ∀ i, Fin (M i)} {t : ∀ i, Fin (T i)}
  {x y : ∀ i, Fin (N i)}

theorem stage_at (h : At s.board a) (w : b.PolyWord fun i => (t i).val) :
    At s.raw (fun i => a i (t i)) :=
  h.read (u:=t) ⟨w⟩

theorem control_at (h : At s.raw u) : At s.grid (fun i => (u i).2.1) := h.right.left

theorem active_at (h : At s.raw u) : Mask s.nSpace (fun i => (u i).1) := h.left.mask

theorem coefficient_at (h : At s.raw u) (w : b.PolyWord fun i => (j i).val) :
    At s.grid (fun i => ((u i).2.2 (j i)).1) :=
  (h.right.right.read (u:=j) ⟨w⟩).left

theorem letters_at (h : At s.raw u) (w : b.PolyWord fun i => (j i).val) :
    At s.masks (fun i => ((u i).2.2 (j i)).2) :=
  (h.right.right.read (u:=j) ⟨w⟩).right

theorem mask_at (h : At s.masks l) : Mask s.kSpace l := h.mask

theorem number_at (h : At s.grid g₀) (a : b.PolyWord fun i => (x i).val)
    (w : b.PolyWord fun i => (y i).val) :
    b.PolyWord fun i => (g₀ i (x i,y i)).val := by
  have v : At s.nSpace x := ⟨a⟩
  have r : At s.nSpace y := ⟨w⟩
  exact (h.read (v.pair r)).word

theorem scalar_at (h : At s.grid g₀) (a : b.PolyWord fun i => (x i).val)
    (w : b.PolyWord fun i => (y i).val) :
    Weight b fun i => parse (g₀ i) (x i) (y i) := by
  refine (Weight.pair (number_at h a w) (.wc 4) (.wc 2) (fun _ => by decide)).congr ?_
  intro i
  simp [parse,rational]

theorem sheet_at (h : At s.trace z) {t : ∀ i, Fin (T i+1)}
    (r : b.PolyWord fun i => (t i).val) :
    At s.sheet (fun i => z i (t i)) :=
  h.read (u:=t) ⟨r⟩

theorem numerator_at (h : At s.trace z) {t : ∀ i, Fin (T i+1)}
    (r : b.PolyWord fun i => (t i).val)
    {x y : ∀ i, Point (K i) (N i)} (a : At s.points x) (v : At s.points y) :
    At s.counters (fun i => z i (t i) (x i,y i)) :=
  (sheet_at h r).read (a.pair v)

theorem value_at (h : At s.trace z) {t : ∀ i, Fin (T i+1)}
    (r : b.PolyWord fun i => (t i).val)
    {x y : ∀ i, Point (K i) (N i)} (a : At s.points x) (v : At s.points y) :
    Weight b fun i => value (z i) (t i) (x i) (y i) := by
  have g := numerator_at h r a v
  have den := powerPoly (.wc 4) r (s.den_space (fun i => Nat.le_of_lt_succ (t i).isLt))
  refine (Weight.pair g.left.word g.right.word den (fun _ => by positivity)).congr ?_
  intro i
  simp [value]
  rfl
end
end Sharp.Uniform.TinySearch

/-! # Reconstructing the selected template on any setup bench -/
namespace Sharp.Uniform.TinySearch
open OAI.PowerSaving RAM Ty Bench
open Finset
open Sharp.Schedule.Regular (Bits)
open scoped Matrix Kronecker
noncomputable section
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {f : κ → ι}
    {g : μ → κ} {U K N T M : ι → ℕ}

variable {s : Setup b U K N T M} {a : ∀ i, Board (K i) (N i) (T i) (M i)}
    {z : ∀ i, Trace (K i) (N i) (T i) (M i)} {u : ∀ i, Raw (K i) (N i) (M i)}
    {l : ∀ i, Bits (K i)} {j : ∀ i, Fin (M i)} {t : ∀ i, Fin (T i)} {x y : ∀ i, Fin (N i)}

theorem listed_at (h : At s.masks l) (z : ∀ i, Fin (listing (l i)).length)
    (w : b.PolyWord fun i => (z i).val) :
    b.PolyWord fun i => ((listing (l i)).get (z i)).val := by
  have sel : Pred s.kSpace (fun i j => j ∈ l i) := mask_at h
  let u (i : ι) : {j // j ∈ l i} :=
    ⟨(listing (l i)).get (z i),(rank_get (l i) (z i)).1⟩
  have g : b.PolyWord fun i => sel.sub.rank i (u i) :=
    w.congr fun i => (rank_get (l i) (z i)).2.symm
  exact sel.forget.get (PolyReads.along b id) u g

theorem known_stage (h : At s.raw u) : Slot.Known b (fun i => decode (u i)) := by
  refine ⟨?_,?_,s.terms,?_,?_,?_⟩
  · intro v r
    exact (active_at h).mem (u:=v) r
  · intro v w r a
    exact scalar_at (control_at h) r a
  · intro j v w r x y
    exact scalar_at (x:=fun i => (v i).val) (y:=fun i => (w i).val) (coefficient_at h r) x y
  · intro j r
    exact (mask_at (letters_at h r)).card.congr fun i => (list_size _).symm
  intro j z r w
  exact listed_at (letters_at h r) z w

theorem known_tile (h : At s.board a) : Tile.Known b (fun i => tile (a i)) := by
  refine ⟨s.labels,s.stages,?_⟩
  intro κ c f e t w
  have h' : At (s.via e).board (fun i => a (f i)) := h.via e
  exact known_stage (stage_at h' (t:=t) w)
end
end Sharp.Uniform.TinySearch

/-! # Bounded searches and exact tests on the enumerated data -/
namespace Sharp.Uniform.TinySearch
open OAI.PowerSaving RAM Ty Bench
open Finset

open scoped Matrix Kronecker
noncomputable section
variable {ι κ μ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ} {d : Bench mode μ}
    {f : κ → ι} {g : μ → κ}

variable {X Y : ι → Type} {x : Space b X} {y : Space b Y} {P : ∀ i, X i → Prop}

theorem pick (h : Pred x P) (w : ∀ i, ∃ u, P i u) :
    ∃ u : ∀ i, X i, At x u ∧ ∀ i, P i (u i) := by
  classical
  let minimal (i : ι) (u : X i) := P i u ∧ ∀ v, P i v → x.rank i u ≤ x.rank i v
  have d : Pred x minimal := by
    constructor
    intro κ c f e u a
    refine (h.get e u a).both ?_
    refine Pred.all (x:=x.via e) (P:=fun i v => P (f i) v → x.rank (f i) (u i) ≤ x.rank (f i) v) ?_
    constructor
    intro μ d g t v l
    have p := h.get (t.next e) v l
    exact (p.both (Decides.lt l (draw t a))).neg.of_iff fun _ => by simp [Space.rank,Space.via]; rfl
  have z (i : ι) : ∃ u, minimal i u := by
    have r : ∃ m, ∃ u, P i u ∧ x.rank i u=m := by
      obtain ⟨v,g⟩ := w i
      exact ⟨_,v,g,rfl⟩
    obtain ⟨v,g,l⟩ := Nat.find_spec r
    exact ⟨v,g,fun u hu => l.le.trans (Nat.find_min' r ⟨u,hu,rfl⟩)⟩
  choose u hu using z
  refine ⟨u,⟨d.find hu ?_⟩,fun i => (hu i).1⟩
  intro i v hv
  exact (x.id i).injective (Fin.ext (le_antisymm (hv.2 _ (hu i).1) ((hu i).2 _ hv.1)))

theorem sqrt_word {n : ι → ℕ} (h : b.PolyWord n) :
    b.PolyWord fun i => (n i).sqrt := by
  let x := Space.fin (h.add (.wc 1))
  let test (i : ι) (v : Fin (n i+1)) :=
    v.val*v.val ≤ n i ∧ n i < (v.val+1)*(v.val+1)
  have d : Pred x test := by
    constructor
    intro κ c f e v a
    have l : c.PolyWord (fun i => (v i).val) := a
    have w := l.add (.wc 1)
    exact (Decides.le (l.mul l) (draw e h)).both (Decides.lt (draw e h) (w.mul w))
  let u (i : ι) : Fin (n i+1) := ⟨(n i).sqrt,by have g := Nat.sqrt_le (n i); nlinarith⟩
  have g (i) : test i (u i) := ⟨Nat.sqrt_le _,Nat.lt_succ_sqrt _⟩
  refine d.find g ?_
  intro i v hv
  apply Fin.ext
  have t := g i
  unfold test at hv t
  by_contra ne
  rcases lt_or_gt_of_ne ne with v|v <;> nlinarith

theorem matrices {A B : Mat X Y} (h : Entry x y A) (g : Entry x y B) :
    b.Decides fun i => A i = B i := by
  have d : Pred (x.prod y) (fun i t => A i t.1 t.2 = B i t.1 t.2) := by
    constructor
    intro κ c f e u a
    have l := Space.fst (x:=x.via e) (y:=y.via e) (a:=u) a
    have r := Space.snd (x:=x.via e) (y:=y.via e) (a:=u) a
    exact (h.get e _ _ l r).eq (g.get e _ _ l r)
  refine d.all.of_iff fun i => ⟨?_,fun t => Matrix.ext fun j l => t (j,l)⟩
  intro e
  simp [e]

theorem widths [∀ i, Fintype (Y i)] {A : Mat X Y} (h : Entry x y A) :
    b.Decides fun i => width (A i) 1 := by
  refine Pred.all (x:=x) (P:=fun i u => (univ.filter fun v => A i u v ≠ 0).card ≤ 1) ?_
  constructor
  intro κ c f e u a
  have d : Pred (y.via e) (fun i v => A (f i) (u i) v ≠ 0) := by
    constructor
    intro μ d g t v r
    exact (h.get (t.next e) _ _ (draw t a) r).isZero.neg
  exact Decides.le d.card (.wc 1)

theorem sparse [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] {A : Mat X Y}
    (h : Entry x y A) : b.Decides fun i => Sparse (A i) 1 :=
  (widths h).both (widths h.transpose)
end
end Sharp.Uniform.TinySearch
