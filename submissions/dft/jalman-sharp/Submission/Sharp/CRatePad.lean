import Submission.Sharp.CRate

set_option autoImplicit false

namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
open scoped Kronecker
variable {X I J : Type} {n m : ℕ}

set_option synthInstance.maxSize 1024
variable {τ : ℕ}
variable {ζ : ℂ}

section
variable {K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype K] [DecidableEq K] [Fintype X] {A : Matrix X X ℂ} {f : Flag K}

namespace CRate

theorem trim (h : CRate ζ f ((1:Matrix I I ℂ) ⊗ₖ A) n τ) (e : J ↪ I)
    (le : Fintype.card I ≤ m*Fintype.card J) :
    CRate ζ f ((1:Matrix J J ℂ) ⊗ₖ A) (m*n) τ := by
  let r := Prod.map e (id : X → X)
  have eq : ((1:Matrix I I ℂ) ⊗ₖ A).submatrix r r = (1:Matrix J J ℂ) ⊗ₖ A := by
    ext ⟨i,x⟩ ⟨j,y⟩
    simp [Matrix.one_apply,r]
  apply ((h.proof.submatrix r r (e.injective.prodMap Function.injective_id)).of_eq eq).rate
  have u := Nat.mul_le_mul_right n (Nat.mul_le_mul_left (Fintype.card K)
    (Nat.mul_le_mul_right (Fintype.card X) le))
  simp only [Fintype.card_prod]
  exact u.trans (le_of_eq (by ring))

theorem multiple (h : CRate ζ f ((1:Matrix I I ℂ) ⊗ₖ A) n τ) (J : Type)
    [Fintype J] [DecidableEq J] :
    CRate ζ f ((1:Matrix (J × I) (J × I) ℂ) ⊗ₖ A) n τ := by
  let e := (Equiv.prodAssoc J I X).symm
  apply ((h.copies J).reindex e e).of_eq
  ext ⟨⟨j,i⟩,x⟩ ⟨⟨j',i'⟩,y⟩
  by_cases u : j=j' <;> by_cases v : i=i' <;>
    simp [e,Matrix.reindex_apply,u,v]

theorem rounds {a b : ℕ} (pa : 0<a) (le : a≤b) :
    b ≤ (b/a+1)*a ∧ (b/a+1)*a ≤ 2*b := by
  have small := Nat.div_mul_le_self b a
  have exactsum := Nat.mod_add_div b a
  rw [mul_comm a] at exactsum
  have lt := Nat.mod_lt b pa
  rw [add_mul,one_mul]
  omega

theorem pad (h : CRate ζ f ((1:Matrix I I ℂ) ⊗ₖ A) n τ)
    (pi : 0 < Fintype.card I) (le : Fintype.card I ≤ Fintype.card J) :
    CRate ζ f ((1:Matrix J J ℂ) ⊗ₖ A) (2*n) τ := by
  let R := Fin (Fintype.card J / Fintype.card I + 1)
  have u : Fintype.card J ≤ Fintype.card (R × I) ∧ Fintype.card (R × I) ≤ 2*Fintype.card J := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact rounds pi le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le u.1
  exact (h.multiple R).trim e u.2

theorem asUnit : CRate ζ (Flag.flat Unit) A n τ ↔ CCircuit ζ A (Fintype.card X*n) τ := by
  constructor
  · intro h
    have g := CFlagged.flat_iff.mp h.proof
    simp only [Fintype.card_unit,one_mul] at g
    apply (g.submatrix (Prod.mk ()) (Prod.mk ()) (fun i j e => Prod.mk.inj e |>.2)).of_eq
    ext i j
    simp
  · exact fun h => h.rate _ le_rfl

theorem flat_iff : CRate ζ (Flag.flat I) A n τ ↔
    CRate ζ (Flag.flat Unit) ((1:Matrix I I ℂ) ⊗ₖ A) n τ := by
  rw [asUnit,Fintype.card_prod,CRate,CFlagged.flat_iff]

theorem pad_flat (h : CRate ζ (Flag.flat I) A n τ)
    (pi : 0 < Fintype.card I) (le : Fintype.card I ≤ Fintype.card J) :
    CRate ζ (Flag.flat J) A (2*n) τ :=
  flat_iff.mpr ((flat_iff.mp h).pad pi le)
end CRate
end
end
end Sharp.Abel
