import Submission.Sharp.UniformSets

set_option autoImplicit false

/-! # Polynomially sized label spaces -/
namespace Sharp.Uniform
open OAI.PowerSaving RAM Ty Bench
open Finset

noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 7800
variable {ι κ : Type} {mode : Bool} {b : Bench mode ι} {c : Bench mode κ}
    {X Y : ι → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] {f : κ → ι}

def FiniteBudget (b : Bench mode ι) (X : ι → Type) [∀ i, Fintype (X i)] :=
  Small b.size (fun i => Fintype.card (X i))

namespace FiniteBudget

theorem via (h : FiniteBudget b X) (e : c.PolyReads b f) :
    FiniteBudget c (fun i => X (f i)) := (Small.reindex h f).trans e.size

theorem embed (h : FiniteBudget b Y) (e : ∀ i, X i ↪ Y i) : FiniteBudget b X :=
  Small.mono h fun i => Fintype.card_le_of_injective _ (e i).injective
variable [∀ i, DecidableEq (X i)]

theorem array (h : FiniteBudget b (fun i => X i → Y i)) (x : Space b X) (y : Space b Y) :
    Small b.size fun i => y.n i ^ x.n i :=
  Small.mono h fun i => by rw [Fintype.card_fun,x.card,y.card]

theorem one (h : FiniteBudget b (fun i => X i → Y i)) (p : ∀ i, Nonempty (X i)) :
    FiniteBudget b Y := h.embed fun i => ⟨fun u _ => u,by
  obtain ⟨a⟩ := p i
  exact fun _ _ e => congrFun e a⟩
end FiniteBudget

theorem Space.positive [∀ i, Nonempty (X i)] (x : Space b X) (i : ι) : 0 < x.n i := by
  rw [← x.card]
  exact Fintype.card_pos
end
end Sharp.Uniform
