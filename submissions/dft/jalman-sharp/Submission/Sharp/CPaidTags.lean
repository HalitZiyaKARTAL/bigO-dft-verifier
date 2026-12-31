import Submission.Sharp.CShareMix

set_option autoImplicit false

/-! # Reordering the auxiliary registers of a commuting computation -/
namespace Sharp.Abel
set_option synthInstance.maxSize 2048
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
variable {X I J : Type} {K : Type} {n b k m : ℕ}
variable {ζ : ℂ} {τ σ : ℕ}
  [Fintype I] [DecidableEq I] {f : Flag I}
  [Fintype X] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  {R A B : Sq X}

namespace CPaid

theorem mix (a : CPaid ζ f R A n τ) (b : CPaid ζ f R B m σ) :
    CPaid ζ f R (Shared.mix A B) (2*(n+m)+1) (2*(τ+σ)+1) := by
  have t := (((a.mul b).add (b.mul a)).smul CWeak.half)
  exact (t.mono (by omega)).grow (by omega)
open Sharp.Abel.Shared

theorem pair (a : CPaid ζ f (tag J (tag K R)) (tag J (tag K A)) n τ) :
    CPaid ζ f (tag (J × K) R) (tag (J × K) A) n τ := by
  refine (a.reindex (Equiv.prodAssoc J K X).symm).of_eq ?_ ?_ <;>
    ext ⟨⟨i,k⟩,x⟩ ⟨⟨j,l⟩,y⟩ <;>
    by_cases ij : i=j <;> simp [Matrix.reindex_apply,tag,Matrix.one_apply,ij]

theorem swap (H : Sq K) (a : CPaid ζ f (tag J (tag K R)) (tag J (H ⊗ₖ A)) n τ) :
    CPaid ζ f (tag K (tag J R)) (H ⊗ₖ tag J A) n τ := by
  refine (a.reindex (interchange J K X)).of_eq ?_ ?_ <;>
    ext ⟨k,i,x⟩ ⟨l,j,y⟩ <;>
    simp [Matrix.reindex_apply,interchange,tag] <;> exact mul_left_comm _ _ _

theorem swap_pair (a : CPaid ζ f (tag J (tag K R)) (tag J (tag K A)) n τ) :
    CPaid ζ f (tag K (tag J R)) (tag K (tag J A)) n τ := swap 1 a

theorem untie (a : CPaid ζ f (tag J R) (tag J A) n τ) (K : Type)
    [Fintype K] [DecidableEq K] :
    CPaid ζ f (tag J (tag K R)) (tag J (tag K A)) n τ := swap_pair (a.copies K)
end CPaid
end
end Sharp.Abel
