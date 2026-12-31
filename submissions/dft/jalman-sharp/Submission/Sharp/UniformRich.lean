import Submission.Sharp.UniformAlphabet
import Submission.Sharp.ScheduleTiny

set_option autoImplicit false

/-! # Exposing the encoded alphabet in the tiny template search -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 160000
set_option maxRecDepth 7800

def Rich : Prop :=
  ∃ C D : ℕ, 1 ≤ C ∧ 1 ≤ D ∧
  ∀ {ι : Type} {mode : Bool} (b : Bench mode ι) (r : ι → ℕ), b.PolyWord r →
    (∀ i, 1 ≤ r i) → Small b.size (fun i => 2^(2^(D*r i*r i))) →
    ∃ a : ∀ i, Tile (r i*r i), Tile.Known b a ∧
      (∀ i, (a i).Valid C) ∧ ∀ i t, ((a i).stage t).Inked

namespace TinySearch

theorem inked {k N M : ℕ} (u : Raw k N M) : (decode u).Inked :=
  ⟨fun i j => ⟨u.2.1 (i,j),rfl⟩,
   fun t i j => ⟨(u.2.2 t).1 (i.val,j.val),rfl⟩⟩

theorem Search.rich {ι : Type} {mode : Bool} {b : Bench mode ι} {R : ι → ℕ}
    {C : ℕ} (s : Search b C R) (h : Found C) :
    ∃ a : ∀ i, Tile (R i*R i), Tile.Known b a ∧
      (∀ i, (a i).Valid (2*C)) ∧ ∀ i t, ((a i).stage t).Inked := by
  obtain ⟨z,r,g⟩ := pick s.shape_test (fun i => fits_some h _ (s.lo i))
  have a : b.PolyWord fun i => (z i).1.val := r.left.word
  have w : b.PolyWord fun i => (z i).2.val := r.right.word
  have q := s.params a w (fun i => Nat.le_of_lt_succ (z i).1.isLt)
    (fun i => Nat.le_of_lt_succ (z i).2.isLt)
  obtain ⟨u,e,v⟩ := pick (board_pred q s.length C) (fun i => (g i).2)
  exact ⟨fun i => tile (u i),known_tile e,fun i => result (g i).1 (v i),
    fun i t => inked (u i t)⟩
end TinySearch
open TinySearch in
theorem rich : Rich := by
  obtain ⟨C,c,h⟩ := found Schedule.shortBounded
  refine ⟨2*C,100*C,by omega,by omega,?_⟩
  intro ι mode b r w p s
  have y : Search b C r := ⟨c,w,p,s.mono (fun i => (budget_eq C (r i)).symm.le)⟩
  exact y.rich h
end
end Sharp.Uniform
