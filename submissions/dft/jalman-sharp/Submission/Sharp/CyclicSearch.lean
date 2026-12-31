import Submission.Sharp.CyclicTarget

set_option autoImplicit false

/-! # Uniform synthesis of exact circuits for all small leaves -/
namespace Sharp.Cyclic
open OAI.PowerSaving RAM Ty Bench ReelKit AxisTensor Spectral

noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
open Sharp.Uniform
open Finset
open Synthesis

theorem search {A h j N₀ : ℕ} (leaf : Leaf A h j N₀) : Search j N₀ := by
  obtain ⟨k,fit⟩ := Synthesis.Elementary.total A h
  refine ⟨k,A+1,?_⟩
  intro ι mode b s g M _ q z p u l t v
  let C := catalog (M:=M) A h g.total q z (v.mono fun i => fit _ _)
  have d (i : ι) (a : ℕ) (ha : a < (s i).l) : (s i).r a ∣ order (M i) :=
    Nat.dvd_factorial ((s i).pos ⟨a,ha⟩) ((u i a ha).trans (by omega))
  have m := known g C d
  refine (m.run ?_).mono ?_
  · intro i
    exact Witness.complete (s i).good.extent_pos (Nat.factorial_pos _)
      (Nat.dvd_factorial (by decide : 0 < 2) (by have := p i; omega))
      (leaf (s i) (M i) (p i) (u i) (l i) (t i)) le_rfl
  intro i
  change allowance A (s i).N + (s i).N ≤ _
  rw [allowance,Nat.mul_succ _ A]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) _
end
end Sharp.Cyclic
