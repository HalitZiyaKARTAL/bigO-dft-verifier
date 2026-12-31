import Submission.Sharp.UniformCover
import Submission.Sharp.StarCount

set_option autoImplicit false

/-! # Completing partial matchings after doubling the labels

Use one source and one target copy of the vertex set. A labeled edge
swaps the two corresponding vertices. Unmatched vertices are fixed.
We never need to compute an arbitrary perfect matching.
-/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset
noncomputable section
set_option maxHeartbeats 820000
set_option maxRecDepth 6000

structure Matching {X : Type} (R : X → X → Prop) : Prop where
  symm : ∀ {u v}, R u v → R v u
  single : ∀ {u v w}, R u v → R u w → v = w

namespace Matching
open Classical
variable {X : Type} {R : X → X → Prop}

def pick (R : X → X → Prop) (u : X) := if h : ∃ v, R u v then h.choose else u

theorem choose (h : Matching R) {u v : X} (p : R u v) : pick R u = v := by
  have s : ∃ v, R u v := ⟨v,p⟩
  rw [pick,dite_eq_left s]
  exact h.single s.choose_spec p

theorem inv (h : Matching R) : Function.Involutive (pick R) := by
  intro u
  by_cases p : ∃ v, R u v
  · obtain ⟨v,p⟩ := p
    rw [h.choose p,h.choose (h.symm p)]
  · have s : pick R u = u := dite_eq_right p
    rw [s,s]

def swap (h : Matching R) : Equiv.Perm X := h.inv.toPerm

theorem graph (h : Matching R) (u v : X) :
    v = h.swap u ↔ R u v ∨ ((¬∃ a, R u a) ∧ v=u) := by
  change v = pick R u ↔ _
  by_cases p : ∃ a, R u a
  · obtain ⟨a,p⟩ := p
    rw [h.choose p]
    exact ⟨fun e => .inl (e.symm ▸ p),fun g => g.elim (fun r => h.single r p)
      fun n => (n.1 ⟨a,p⟩).elim⟩
  · rw [pick,dite_eq_right p]
    exact ⟨fun e => .inr ⟨p,e⟩,fun g => g.elim (fun r => (p ⟨v,r⟩).elim) And.right⟩
end Matching

def cross {X : Type} (R : X → X → Prop) (u v : Bool × X) : Prop :=
  (u.1 = false ∧ v.1 = true ∧ R v.2 u.2) ∨ (v.1 = false ∧ u.1 = true ∧ R u.2 v.2)

theorem cross_match {X : Type} {R : X → X → Prop}
    (row : ∀ a b c, R a b → R a c → b=c) (col : ∀ a b c, R b a → R c a → b=c) :
    Matching (cross R) := by
  constructor
  · exact fun p => p.symm
  · rintro ⟨a,u⟩ ⟨b,v⟩ ⟨c,w⟩
    cases a <;> cases b <;> cases c <;> simp [cross]
    · exact col u v w
    · exact row u v w
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {X : ι → Type} {x : Space b X} {R : ∀ i, X i → X i → Prop}

theorem Matching.uniform (h : ∀ i, Matching (R i))
    (p : Pred (x.prod x) (fun i t => R i t.1 t.2)) :
    Func x x (fun i => (h i).swap) := by
  constructor
  intro κ c f e u a
  have edge : Pred (x.via e) (fun j v => R (f j) (u j) v) :=
    ⟨fun z v l => p.get (z.next e) (fun j => (u _,v j))
      (Space.pair (x:=x.via (z.next e)) (y:=x.via (z.next e)) (draw z a) l)⟩
  refine (x.via e).choice _ ?_
  intro μ d g z v l
  have direct := edge.get z v l
  have unused := (decidesVia edge.some z).neg
  have same := Space.eq (x:=x.via (z.next e)) (u:=v) (u':=fun i => u (g i)) l (draw z a)
  refine (direct.neg.both (unused.both same).neg).neg.of_iff ?_
  intro i
  rw [(h _).graph]
  tauto
end
end Sharp.Uniform

/-! # A computable weighted permutation decomposition -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {X : ι → Type} {x : Space b X}
    {A : Mat X X}

def Space.doubled (x : Space b X) : Space b (fun i => Bool × X i) :=
  (Space.fixed Bool).prod x

def doubled {X : Type} (A : Matrix X X ℚ) : Matrix (Bool × X) (Bool × X) ℚ :=
  Matrix.of fun u v => if u.1 = true ∧ v.1 = false then A u.2 v.2 else 0

namespace Coloring

variable {κ : Type} {c : Bench mode κ}

theorem boolKnown {u : κ → Bool} (a : c.PolyWord fun i => (Fintype.equivFin Bool (u i)).val)
    (w : Bool) : c.Decides fun i => u i = w :=
  (Decides.eq a (.wc ((Fintype.equivFin Bool) w).val)).of_iff fun _ =>
    (Fintype.equivFin Bool).apply_eq_iff_eq.symm.trans Fin.ext_iff
end Coloring
end
end Sharp.Uniform

/-! # Computable families of weighted matchings -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7800
variable {ι : Type} {mode : Bool} {b : Bench mode ι}
    {k t : ι → ℕ} {X : ι → Type} {x : Space b X} {A : Mat X X}
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

structure Pairs (x : Space b X) (A : Mat X X) (k : ι → ℕ) where
  perm : ∀ i, Fin (k i) → Equiv.Perm (X i)
  weight : ∀ i, Fin (k i) → X i → ℚ
  eqn : ∀ i y x, A i y x = ∑ j, if y = perm i j x then weight i j x else 0
  size : b.PolyWord k
  pos : ∀ i, 0 < k i
  varying : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, ∀ e : c.PolyReads b f,
    ∀ {p : ∀ j, Fin (k (f j))}, c.PolyWord (fun j => (p j).val) →
    Func (x.via e) (x.via e) (fun j => perm (f j) (p j))
  weighted : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ {p : ∀ j, Fin (k (f j))}, c.PolyWord (fun j => (p j).val) →
    ∀ {u : ∀ j, X (f j)}, c.PolyWord (fun j => x.rank (f j) (u j)) →
    Weight c (fun j => weight (f j) (p j) (u j))

def Pairs.pairing (h : Pairs x A k) (i : ι) :
    Stars.Matching (k i) (0 : Matrix (X i) (X i) ℚ) where
  perm := h.perm i
  weight _ _ := 0
  entries := by simp
  eqn := by simp

def toll {X : Type} {k d : ℕ} (L : Stars.Alphabet k d) (w : Fin k → X → ℚ)
    (x : Stars.Symbol k d X) := L.atLeaf 0 (fun p => w p x.2.2) x.1
end
end Sharp.Uniform

/-! # Composing partial monomial matrices without common denominators -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7800
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {X Y : ι → Type} {x : Space b X}
    {y : Space b Y}

variable [∀ i, Fintype (X i)]

abbrev Matrices (Y X : ι → Type) := ∀ i, Y i → Matrix (X i) (X i) ℚ

structure Lines (y : Space b Y) (x : Space b X) (M : Matrices Y X) : Prop where
  coeff : Entry (x.via y.base) (x.via y.base) (fun j => M j.1 j.2)
  sparse : ∀ i j, Sparse (M i j) 1
end
end Sharp.Uniform
