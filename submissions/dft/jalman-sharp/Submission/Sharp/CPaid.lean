import Submission.Sharp.CSpectrum
import Submission.Sharp.CRate

set_option autoImplicit false

namespace Sharp.Abel
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
open scoped Kronecker
variable {X Y I J : Type} {n m : ℕ}
variable {τ σ : ℕ}

set_option synthInstance.maxSize 1024
variable {ζ : ℂ}
variable [Fintype I] [DecidableEq I] [Fintype X] {f : Flag I} {A B R : Sq X}
  [Fintype J] [DecidableEq J] [Fintype Y] {a p : ℕ}

def CPaid (ζ : ℂ) (f : Flag I) (R A : Sq X) (p τ : ℕ) : Prop :=
  ∃ M, f.Spec M A ∧ CCircuit ζ M (Fintype.card I * Fintype.card X * p) τ ∧
       Commute M ((1 : Sq I) ⊗ₖ R)
omit [DecidableEq I] in
theorem Shared.kron_comm {A B : Sq I} {C D : Sq X} (h : Commute A B) (u : Commute C D) :
    Commute (A ⊗ₖ C) (B ⊗ₖ D) := by
  change _ * _ = _ * _
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,h.eq,u.eq]

namespace CPaid
theorem rate (h : CPaid ζ f R A n τ) : CRate ζ f A n τ := by
  obtain ⟨M,s,c,_⟩ := h
  exact ⟨M,s,c⟩

theorem mono (h : CPaid ζ f R A n τ) (u : n ≤ m) : CPaid ζ f R A m τ := by
  obtain ⟨M,s,c,e⟩ := h
  exact ⟨M,s,c.mono (Nat.mul_le_mul_left _ u),e⟩

theorem grow (h : CPaid ζ f R A n τ) (le : τ ≤ σ) : CPaid ζ f R A n σ := by
  obtain ⟨M,s,c,e⟩ := h
  exact ⟨M,s,c.grow le,e⟩

theorem of_eq (h : CPaid ζ f R A n τ) {R' : Sq X} (e : R = R') (d : A = B) :
    CPaid ζ f R' B n τ := e ▸ d ▸ h

theorem mul (h : CPaid ζ f R A n τ) (k : CPaid ζ f R B m σ) : CPaid ζ f R (A*B) (n+m) (τ+σ) := by
  obtain ⟨M,s,c,e⟩ := h
  obtain ⟨N,t,d,g⟩ := k
  exact ⟨_,s.mul t,by rw [mul_add]; exact c.mul d,e.mul_left g⟩

theorem add (h : CPaid ζ f R A n τ) (k : CPaid ζ f R B m σ) : CPaid ζ f R (A+B) (n+m+1) (τ+σ) := by
  obtain ⟨M,s,c,e⟩ := h
  obtain ⟨N,t,d,g⟩ := k
  refine ⟨_,s.add t,(c.add d).mono ?_,e.add_left g⟩
  rw [Fintype.card_prod,mul_add,mul_add,mul_one]

theorem smul (h : CPaid ζ f R A n τ) {r : ℂ} (w : CWeak ζ σ r) : CPaid ζ f R (r • A) n (τ+σ) := by
  obtain ⟨M,s,c,e⟩ := h
  exact ⟨_,s.smul r,c.smul w,e.smul_left r⟩

theorem sub (h : CPaid ζ f R A n τ) (k : CPaid ζ f R B m σ) : CPaid ζ f R (A-B) (n+m+1) (τ+σ) := by
  simpa only [neg_one_smul,sub_eq_add_neg,Nat.add_zero] using h.add (k.smul (CWeak.one (t:=0)).neg)

theorem exact [DecidableEq X] (f : Flag I) (h : CCircuit ζ A (Fintype.card X*n) τ) (e : Commute A R) :
    CPaid ζ f R A n τ :=
  ⟨_,.copy f _,by rw [mul_assoc]; exact h.copies I,Shared.kron_comm (.refl _) e⟩

theorem reindex (h : CPaid ζ f R A n τ) (e : X ≃ Y) :
    CPaid ζ f (Matrix.reindex e e R) (Matrix.reindex e e A) n τ := by
  obtain ⟨M,s,c,u⟩ := h
  let α := (Equiv.refl I).prodCongr e
  have z : (1:Sq I) ⊗ₖ (Matrix.reindex e e R) =
      Matrix.reindex α α ((1:Sq I) ⊗ₖ R) := rfl
  refine ⟨Matrix.reindex α α M,s.submatrix e.symm e.symm,?_,?_⟩
  · rw [←Fintype.card_congr e]
    exact c.reindex α α
  · rw [z]
    change _*_=_*_
    rw [Matrix.reindex_apply,Matrix.reindex_apply,Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv,u.eq]
variable {K : Type} [Fintype K] [DecidableEq K]

theorem commute_three (M : Sq (I × J × X)) (R : Sq X) :
    Commute M ((1 : Sq I) ⊗ₖ ((1 : Sq J) ⊗ₖ R)) ↔
    ∀ (i j : I) (a b : J) (x y : X),
      (∑ z, M (i,a,x) (j,b,z)*R z y) = ∑ z, R x z * M (i,a,z) (j,b,y) := by
  have eq (i j : I) (a b : J) (x y : X) :
      (M * ((1 : Sq I) ⊗ₖ ((1 : Sq J) ⊗ₖ R))) (i,a,x) (j,b,y) =
      ∑ z, M (i,a,x) (j,b,z)*R z y := by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]
  have rev (i j : I) (a b : J) (x y : X) :
      (((1 : Sq I) ⊗ₖ ((1 : Sq J) ⊗ₖ R)) * M) (i,a,x) (j,b,y) =
      ∑ z, R x z * M (i,a,z) (j,b,y) := by
    simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]
  constructor
  · intro h i j a b x y
    rw [←eq,←rev,h.eq]
  · intro h
    change _*_=_*_
    ext ⟨i,a,x⟩ ⟨j,b,y⟩
    rw [eq,rev,h]

theorem restrict {A : Sq J}
    (h : CPaid ζ f ((1:Sq J) ⊗ₖ R) (A ⊗ₖ B) n τ)
    (r c : K → J) (hc : Function.Injective c)
    (eq : A.submatrix r c = (1 : Sq K))
    (size : Fintype.card J ≤ m * Fintype.card K) :
    CPaid ζ f ((1:Sq K) ⊗ₖ R) ((1:Sq K) ⊗ₖ B) (m*n) τ := by
  obtain ⟨M,s,p,u⟩ := h
  let row := Prod.map r (id : X → X)
  let col := Prod.map c (id : X → X)
  have e : (A ⊗ₖ B).submatrix row col = (1:Sq K) ⊗ₖ B := by rw [←eq];rfl
  have g := s.submatrix row col
  rw [e] at g
  refine ⟨_,g,?_,?_⟩
  · apply (p.submatrix _ _ (Function.injective_id.prodMap (hc.prodMap Function.injective_id))).mono
    rw [Fintype.card_prod,Fintype.card_prod]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ size))).trans
      (le_of_eq (by ring))
  · rw [commute_three] at u ⊢
    intro i j a b x y
    exact u i j (r a) (c b) x y

theorem aux [DecidableEq Y] (h : CRate ζ f A n τ) (R : Sq Y) [DecidableEq X] :
    CPaid ζ f ((1 : Sq X) ⊗ₖ R) (A ⊗ₖ (1 : Sq Y)) n τ := by
  obtain ⟨M,s,p⟩ := h.proof
  let e := Equiv.prodAssoc I X Y
  refine ⟨Matrix.reindex e e (M ⊗ₖ (1 : Sq Y)),?_,?_,?_⟩
  · intro i j le
    ext ⟨x,y⟩ ⟨z,w⟩
    have a := congrArg (fun N : Sq X => N x z) (s i j le)
    by_cases ij : i=j <;> by_cases yw : y=w <;>
      simp [Flag.change_apply,Matrix.reindex_apply,e,ij,yw] at a ⊢ <;> exact a
  · apply ((p.copyRight Y).reindex e e).mono
    rw [Fintype.card_prod]
    exact le_of_eq (by ring)
  · rw [commute_three]
    intro i j a b x y
    simp [Matrix.reindex_apply,e,Matrix.one_apply,ite_mul,mul_ite,mul_comm]
end CPaid
end
end Sharp.Abel
