import Submission.Sharp.CSharing

set_option autoImplicit false

/-! # Copies of commuting circuits and spectral height bounds -/
namespace Sharp.Abel
set_option synthInstance.maxSize 2048
open Finset
open scoped Classical Matrix Kronecker
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 7200
variable {X Y I J : Type} {n p b k m : ℕ}
variable {ζ : ℂ} {τ : ℕ}

namespace CPaid
variable [Fintype I] [DecidableEq I] [Fintype X] {f : Flag I} {A R : Sq X}

theorem of_rate (h : CRate ζ f A n τ) :
    CPaid ζ f (0:Sq X) A n τ := by
  obtain ⟨M,s,p⟩ := h.proof
  refine ⟨M,s,p,?_⟩
  rw [Matrix.kronecker_zero]
  exact Commute.zero_right _

def interchange (I J X : Type) : (I × J × X) ≃ (J × I × X) :=
  ⟨fun z => (z.2.1,z.1,z.2.2),fun z => (z.2.1,z.1,z.2.2),fun _ => rfl,fun _ => rfl⟩

theorem copies (h : CPaid ζ f R A n τ) (J : Type) [Fintype J] [DecidableEq J] :
    CPaid ζ f ((1:Sq J) ⊗ₖ R) ((1:Sq J) ⊗ₖ A) n τ := by
  obtain ⟨M,s,p,g⟩ := h
  let e := interchange J I X
  refine ⟨Matrix.reindex e e ((1:Sq J) ⊗ₖ M),?_,?_,?_⟩
  · intro i j le
    ext ⟨x,y⟩ ⟨z,w⟩
    have a := congrArg (fun N : Sq X => N y w) (s i j le)
    by_cases ij : i=j <;> by_cases xz : x=z <;>
      simp [Flag.change_apply,Matrix.reindex_apply,e,interchange,ij,xz] at a ⊢ <;> exact a
  · apply ((p.copies J).reindex e e).mono
    rw [Fintype.card_prod]
    exact le_of_eq (by ring)

  · have r : ((1:Sq I) ⊗ₖ ((1:Sq J) ⊗ₖ R)) =
        Matrix.reindex e e ((1:Sq J) ⊗ₖ ((1:Sq I) ⊗ₖ R)) := by
      ext ⟨i,j,x⟩ ⟨k,l,y⟩
      simp [Matrix.reindex_apply,e,interchange]
      exact mul_left_comm _ _ _
    rw [r]
    change _*_=_*_
    rw [Matrix.reindex_apply,Matrix.reindex_apply,Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv,(Shared.kron_comm (Commute.refl (1:Sq J)) g).eq]
end CPaid

namespace Spectrum
variable [Fintype X] [DecidableEq X] (S : Spectrum X)

theorem lift_add (A B : X → Sq Y) :
    S.lift (fun ξ => A ξ + B ξ) = S.lift A + S.lift B := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [scalar_apply,mul_add,add_mul,sum_add_distrib]

theorem lift_smul (r : ℂ) (A : X → Sq Y) :
    S.lift (fun ξ => r • A ξ) = r • S.lift A := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [lift_apply,Matrix.smul_apply,smul_eq_mul,S.scalar_smul]

theorem lift_kron (A : Sq I) (B : X → Sq Y) :
    S.lift (fun ξ => A ⊗ₖ B ξ) =
      Matrix.reindex (Equiv.prodAssoc I Y X).symm (Equiv.prodAssoc I Y X).symm
        (A ⊗ₖ S.lift B) := by
  ext ⟨⟨i,y⟩,x⟩ ⟨⟨j,z⟩,w⟩
  simp [Matrix.reindex_apply,S.scalar_smul]

theorem lift_bound {m : ℕ} (A : X → Sq Y) (b : ∀ ξ, CBound ζ (A ξ) m)
    (u : CBound ζ S.U τ) (v : CBound ζ S.V τ) :
    CBound ζ (S.lift A) (Fintype.card X*(τ+m+τ+1)) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  rw [lift_apply,scalar_apply,←card_univ]
  exact CWeak.sum _ fun ξ _ => ((v _ _).mul (b ξ _ _)).mul (u _ _)
end Spectrum
end
end Sharp.Abel
