import Submission.Sharp.PDeckMake
import Submission.Sharp.PDeckOuter

set_option autoImplicit false

/-! # A batch of paired Walsh chirps with sharp aggregate price -/
namespace Sharp.Uniform.Zed
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 360000
set_option maxRecDepth 7800
open Sharp.Uniform.Zed.Team

set_option synthInstance.maxSize 2400
variable {ι : Type} {mode : Bool} {b : Bench mode ι} {m d g : ι → ℕ} {w : ι → Token}
    {I J C : ι → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)] [∀ i, Fintype (C i)]
    [∀ i, DecidableEq (C i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)] [∀ i, Nonempty (C i)]
    {z : Space b C} {r : ∀ i, Recipe (m i) (I i) (C i) (J i)}

open Sharp.Uniform.Recipe
variable {T U : ι → Type} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Fintype (U i)]
    [∀ i, DecidableEq (U i)] {t : Space b T} {y : Space b U} {p W : ι → ℕ}

variable {R : ι → ℕ} {B : ℕ}
    {A : ∀ i, Tile (R i*R i)}

namespace Panel
open Sharp.Uniform.Zed.Team
variable {q : ι → ℕ}
variable {D : ℕ} {ρ : Tariff ι}

def extra (B m : ℕ) := (4*B+1)*m

def pool (B r m : ℕ) := m.log2 + 1 + 4*(B*r)*(B*r)

namespace Deck
variable (l : Deck b A m B) {h' : Sheet l.root.index w}

theorem space (i : ι) :
    2^m i * l.round.pads.n i * l.round.pads.n i ≤ 2^extra B (m i) := by
  have g := pad_bound (l.round.valid i) (sq_fit l.big (R i) (l.length i))
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left (2^m i) g) g).trans
  rw [← pow_add,← pow_add]
  exact Nat.le_of_eq (by congr 1; unfold extra; ring)
include l in
theorem compact (i : ι) :
    m i * menuSize (B*R i) (menuSize (B*R i) 1) ≤ 2^pool B (R i) (m i) := by
  rw [pool,pow_add]
  exact Nat.mul_le_mul Nat.lt_log2_self.le (menu_bound (Nat.mul_pos l.big (l.hr i)))

theorem size (i : ι) : B*R i*(B*R i) ≤ pool B (R i) (m i) := by
  unfold pool
  rw [Nat.mul_assoc 4]
  omega
variable [∀ i, Nonempty (T i)]

theorem solve (paid : Bulk ρ t h' q d D)
    (few : ∀ i, pool B (R i) (m i) ≤ q i)
    (fit : ∀ i, 2^extra B (m i)*h'.page.n i ≤ 2^d i)
    (room : ∀ i, 2^extra B (m i)*t.n i ≤ y.n i)
    (budget : ∀ i, 36*B*B*(m i).sqrt*unitRate D (ρ.price i) ≤ W i*(R i*R i)) :
    Copies h'.page y ρ.d (fun i => Abel.RowBatch.power (m i) (w i).A)
      (fun i => 2*W i) := by
  let z := l.root.all.prod t
  let v i := unitRate D (ρ.price i)
  have ok : l.Supported h' z ρ.d v :=
    bottom paid (fun _ => Nat.le_refl _) (fun i => (Deck.size (m:=m) (B:=B) (R:=R) i).trans (few i))
      (fun i => (l.compact i).trans (Nat.pow_le_pow_right (by decide) (few i)))
      (fun i => (Nat.mul_le_mul_right _ ((Nat.mul_assoc _ _ _).ge.trans (l.space i))).trans
        (fit i))
  have p (i) : 0 < z.n i := Nat.mul_pos (Nat.two_pow_pos _) (t.positive i)
  have g := l.first (h':=h') ok p (fun i => rate_pos (ρ.pos i)) budget
  refine g.cover y (fun i => Nat.mul_pos (Nat.mul_pos (p i)
    (l.round.pads_pos i)) (l.round.pads_pos i)) ?_
  intro i
  change 2^m i * t.n i * l.round.pads.n i * l.round.pads.n i ≤ _
  rw [mul_right_comm _ (t.n i),mul_right_comm _ (t.n i)]
  exact (Nat.mul_le_mul_right _ (l.space i)).trans (room i)
end Deck
end Panel
end
end Sharp.Uniform.Zed
