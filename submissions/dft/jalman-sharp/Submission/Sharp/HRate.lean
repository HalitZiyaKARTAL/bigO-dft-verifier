import Submission.Sharp.HPrice

set_option autoImplicit false

/-! # Per-entry τ prices on a prescribed auxiliary register -/
namespace Sharp
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
open scoped Kronecker
variable {X Y I J : Type} {n m : ℕ}

open Cluster
variable [Fintype I] [DecidableEq I] {f : Flag I}
  [Fintype X] {A B : Matrix X X ℚ}
variable {τ σ : ℕ}

theorem HFlagged.flat_iff {Y : Type} {A : Matrix Y X ℚ} :
    HFlagged (Flag.flat I) A n τ ↔ HCircuit ((1 : Matrix I I ℚ) ⊗ₖ A) n τ := by
  constructor
  · rintro ⟨M,h,p⟩
    apply p.of_eq
    ext ⟨i,y⟩ ⟨j,x⟩
    have e := congrArg (fun C : Matrix Y X ℚ => C y x) (h i j (le_refl 0))
    by_cases ij : i = j <;> simpa [Flag.change_apply,Flag.flat,Matrix.one_apply,
      ite_mul,mul_ite,ij] using e
  · exact fun h => ⟨_,Flag.Spec.copy _ _,h⟩

def HRate {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
    (f : Flag I) (A : Matrix X X ℚ) (n τ : ℕ) : Prop :=
  HFlagged f A (Fintype.card I * Fintype.card X * n) τ

theorem HFlagged.rate (h : HFlagged f A m τ) (le : m ≤ Fintype.card I * Fintype.card X * n) :
    HRate f A n τ := h.mono le

theorem HCircuit.rate (h : HCircuit A m τ) (f : Flag I) (le : m ≤ Fintype.card X * n) :
    HRate f A n τ := (h.flag f).rate (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ le)

namespace HRate

theorem proof (h : HRate f A n τ) : HFlagged f A (Fintype.card I * Fintype.card X * n) τ := h

theorem price {b : ℕ} (h : HRate f A n τ) (p : 0 < Fintype.card I)
    (u : Fintype.card I ≤ b) (v : f.len ≤ b) : HPrice A n b τ :=
  h.proof.price p u v le_rfl

theorem mono (h : HRate f A n τ) (hg : n ≤ m) : HRate f A m τ := h.proof.rate (Nat.mul_le_mul_left _ hg)

theorem grow (h : HRate f A n τ) (le : τ ≤ σ) : HRate f A n σ := h.proof.grow le

theorem of_eq (h : HRate f A n τ) (he : A = B) : HRate f B n τ := he ▸ h

theorem mul (h : HRate f A n τ) (k : HRate f B m σ) : HRate f (A*B) (n+m) (τ+σ) :=
  (h.proof.mul k.proof).rate (by rw [mul_add])

theorem add (h : HRate f A n τ) (k : HRate f B m σ) : HRate f (A+B) (n+m+1) (τ+σ) :=
  (h.proof.add k.proof).rate (by rw [mul_add,mul_add,mul_one])

theorem smul (h : HRate f A n τ) {r : ℚ} (w : Weak σ r) : HRate f (r • A) n (τ+σ) := h.proof.smul w

theorem neg (h : HRate f A n τ) : HRate f (-A) n τ := h.proof.neg

theorem sub (h : HRate f A n τ) (k : HRate f B m σ) : HRate f (A-B) (n+m+1) (τ+σ) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem reindex [Fintype Y] (h : HRate f A n τ) (r c : X ≃ Y) :
    HRate f (Matrix.reindex r c A) n τ :=
  (h.proof.reindex r c).rate (by rw [Fintype.card_congr r])

theorem copies (h : HRate f A n τ) (J : Type) [Fintype J] [DecidableEq J] :
    HRate f ((1 : Matrix J J ℚ) ⊗ₖ A) n τ :=
  (h.proof.copies J).rate (by rw [Fintype.card_prod]; exact le_of_eq (by ring))

theorem copyRight (h : HRate f A n τ) (J : Type) [Fintype J] [DecidableEq J] :
    HRate f (A ⊗ₖ (1 : Matrix J J ℚ)) n τ :=
  (h.proof.copyRight J).rate (by rw [Fintype.card_prod]; exact le_of_eq (by ring))

theorem fold [Fintype J] [DecidableEq J] (h : HRate f ((1 : Matrix J J ℚ) ⊗ₖ A) n τ) :
    HRate (f.prod (Flag.flat J)) A n τ :=
  h.proof.fold.rate (by simp only [Fintype.card_prod,mul_assoc,le_refl])

theorem extract [Fintype J] [DecidableEq J] [Fintype Y] {B : Matrix Y Y ℚ}
    (h : HRate f B n τ) (r c : J × X → Y) (hc : Function.Injective c)
    (he : B.submatrix r c = (1 : Matrix J J ℚ) ⊗ₖ A)
    (hu : Fintype.card Y ≤ m * Fintype.card J * Fintype.card X) :
    HRate (f.prod (Flag.flat J)) A (m*n) τ := by
  apply fold
  apply ((h.proof.submatrix r c hc).of_eq he).rate
  rw [Fintype.card_prod]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)).trans (le_of_eq (by ring))

theorem one [DecidableEq X] (f : Flag I) : HRate f (1 : Matrix X X ℚ) 0 0 :=
  HCircuit.one.rate _ (by simp)

theorem zero (f : Flag I) : HRate f (0 : Matrix X X ℚ) 0 0 :=
  HCircuit.zero.rate _ (by simp)

theorem cheap (f : Flag I) (w : HBound A τ) (h : ∀ i j k, A i j ≠ 0 → A i k ≠ 0 → j = k) : HRate f A 0 τ :=
  (HCircuit.cheap w h).rate _ (by simp)

theorem diagonal [DecidableEq X] (f : Flag I) {v : X → ℚ} (w : ∀ i, Weak τ (v i)) : HRate f (Matrix.diagonal v) 0 τ :=
  (HCircuit.diagonal w).rate _ (by simp)
end HRate
end
end Sharp
