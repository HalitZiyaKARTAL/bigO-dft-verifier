import Submission.Sharp.UniformScalars
import Submission.Sharp.ScheduleMark

set_option autoImplicit false

/-! # Interface for the common control schedule

The same finite template is valid for every family of commuting
involutions. Its control and scalar data can be reconstructed in the
polynomial setup budget at the small widths used by the reduction.
-/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Sharp.Clock (word)
open scoped Kronecker
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 6500

structure Slot (k L : ℕ) where
  active : Finset (Fin L)
  mono : Matrix (Fin L) (Fin L) ℚ
  n : ℕ
  P : Fin n → Matrix active active ℚ
  w : Fin n → List (Fin k)

structure Tile (k : ℕ) where
  size : ℕ
  len : ℕ
  stage : Fin len → Slot k size
variable {k L r : ℕ}

def Slot.step (s : Slot k L) {X : Type} [Fintype X] [DecidableEq X]
    (V : Fin k → Matrix X X ℚ) : Schedule.Step (Fin L) X where
  active := s.active
  R := ∑ j, s.P j ⊗ₖ word V (s.w j)
  mono := s.mono

structure Slot.Valid (s : Slot k L) (p : ℕ) : Prop where
  mono : Sparse s.mono 1
  bound : s.n ≤ 2^p
  sparse : ∀ j, Sparse (s.P j) 1
  den : ∀ j u v, Den 2 (s.P j u v)
  length : ∀ j, (s.w j).length ≤ p
  distinct : ∀ j, (s.w j).Nodup

structure Tile.Valid (a : Tile (r*r)) (C : ℕ) : Prop where
  pos : 0 < a.size
  size : a.size ≤ 2^(C*r*r)
  len : a.len ≤ 2^(C*(r.log2+1)^2)
  active : ∑ t, Real.sqrt ((a.stage t).active.card : ℝ) ≤ C * Real.sqrt a.size
  valid : ∀ t, (a.stage t).Valid (C*r)
  works : ∀ (X : Type) [Fintype X] [DecidableEq X] (V : Fin (r*r) → Matrix X X ℚ),
    (∀ i, V i * V i = 1) → (∀ i j, V i * V j = V j * V i) →
    (∀ t, ((a.stage t).step V).R * ((a.stage t).step V).R = 1) ∧
    (List.ofFn fun t => ((a.stage t).step V).eval).prod =
      (1 : Matrix (Fin a.size) (Fin a.size) ℚ) ⊗ₖ word V (List.finRange (r*r))
variable {ι : Type} {mode : Bool} {K N : ι → ℕ}

structure Slot.Known (b : Bench mode ι) (s : ∀ i, Slot (K i) (N i)) : Prop where
  active : ∀ u : ∀ i, Fin (N i), b.PolyWord (fun i => (u i).val) →
    b.Decides fun i => u i ∈ (s i).active
  mono : ∀ u v : ∀ i, Fin (N i),
    b.PolyWord (fun i => (u i).val) → b.PolyWord (fun i => (v i).val) →
    Weight b fun i => (s i).mono (u i) (v i)
  n : b.PolyWord fun i => (s i).n
  P : ∀ j : ∀ i, Fin (s i).n, ∀ u v : ∀ i, (s i).active,
    b.PolyWord (fun i => (j i).val) → b.PolyWord (fun i => (u i).val.val) →
    b.PolyWord (fun i => (v i).val.val) → Weight b fun i => (s i).P (j i) (u i) (v i)
  length : ∀ j : ∀ i, Fin (s i).n, b.PolyWord (fun i => (j i).val) →
    b.PolyWord fun i => ((s i).w (j i)).length
  letter : ∀ j : ∀ i, Fin (s i).n, ∀ z : ∀ i, Fin ((s i).w (j i)).length,
    b.PolyWord (fun i => (j i).val) → b.PolyWord (fun i => (z i).val) →
    b.PolyWord fun i => (((s i).w (j i)).get (z i)).val

structure Tile.Known (b : Bench mode ι) (a : ∀ i, Tile (K i)) : Prop where
  size : b.PolyWord fun i => (a i).size
  len : b.PolyWord fun i => (a i).len
  stage : ∀ {κ : Type} {c : Bench mode κ} {f : κ → ι}, c.PolyReads b f →
    ∀ t : ∀ j, Fin (a (f j)).len, c.PolyWord (fun j => (t j).val) →
      Slot.Known c (fun j => (a (f j)).stage (t j))
end
end Sharp.Uniform
