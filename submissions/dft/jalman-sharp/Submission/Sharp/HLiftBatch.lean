import Submission.Sharp.LiftPadding
import Submission.Sharp.HPrice

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

-- Sharp.HLiftPiece
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {I : Type} {n m : ℕ}

variable {τ ρ : ℕ}
variable {a b k p : ℕ}

namespace Batch
variable [Fintype I] [DecidableEq I]

theorem pack_hcost (v : Coeff) (b : ∀ i, Weak 0 (v i)) :
    HCircuit (pack I v) (Fintype.card (I × I) * 4) 0 := by
  apply HCircuit.bound
  · intro i j
    simp only [pack,Matrix.of_apply]
    split
    · exact b _
    · exact Weak.zero
  intro i
  let f (p : Bool × Bool) : Grid I := ((p.1,i.1),(p.2,i.2))
  have small : (univ.filter (fun j => pack I v i j ≠ 0)) ⊆ univ.image f := by
    intro x hx
    have e : i = coords x := by
      by_contra out
      exact (mem_filter.mp hx).2 (ite_eq_right out)
    subst i
    exact mem_image.mpr ⟨quadrant x,mem_univ _,rfl⟩
  exact (card_le_card small).trans (card_image_le.trans (by simp))

theorem unpack_hcost (u : Coeff) (b : ∀ i, Weak 0 (u i)) : HCircuit (unpack I u) 0 0 := by
  apply HCircuit.cheap
  · intro i j
    simp only [unpack,Matrix.of_apply]
    split
    · exact b _
    · exact Weak.zero
  intro x j k hj hk
  have a : j = coords x := by by_contra e; exact hj (ite_eq_right e)
  have b : k = coords x := by by_contra e; exact hk (ite_eq_right e)
  exact a.trans b.symm

theorem piece_hcost {u v : Coeff} (bu : ∀ i, Weak 0 (u i)) (bv : ∀ i, Weak 0 (v i)) {A : Matrix I I ℚ}
    (h : HCircuit (A ⊗ₖ (1 : Matrix I I ℚ)) n τ) :
    HCircuit (piece u v A) (n+Fintype.card (I × I)*4) τ := by
  have p := ((unpack_hcost u bu).mul h).mul (pack_hcost v bv)
  rwa [factorization,zero_add,zero_add] at p

theorem seven_hcost (h : ∀ A : Matrix I I ℚ, HBound A (τ+τ+1) →
      HCircuit (A ⊗ₖ (1 : Matrix I I ℚ)) n ρ)
    (A : Matrix (Bool × I) (Bool × I) ℚ) (a : HBound A τ) :
    HCircuit (A ⊗ₖ (1 : Matrix (Bool × I) (Bool × I) ℚ))
      (7*n + 52*Fintype.card I^2) (7*ρ) := by
  rw [← seven_eq]
  have b (i j : Bool) : HBound (part A i j) τ := a.submatrix _ _
  have m {u v : Coeff} {M : Matrix I I ℚ} (s : HBound M (τ+τ+1))
      (bu : ∀ i, Weak 0 (u i)) (bv : ∀ i, Weak 0 (v i)) :=
    piece_hcost bu bv (h M s)
  unfold seven
  refine ((((((((m ((b _ _).add (b _ _)) ?_ ?_).add
    (m ((b _ _).add (b _ _)) ?_ ?_)).add (m ((b _ _).grow (by omega)) ?_ ?_)).add
    (m ((b _ _).grow (by omega)) ?_ ?_)).add
    (m ((b _ _).add (b _ _)) ?_ ?_)).add (m ((b _ _).sub (b _ _)) ?_ ?_)).add
    (m ((b _ _).sub (b _ _)) ?_ ?_)).mono ?_).grow (le_of_eq (by ring))
  all_goals first
    | (rintro ⟨x,y⟩; cases x <;> cases y <;> exact (by
        first | exact Weak.zero | exact Weak.one))
    | (simp only [Grid,Fintype.card_prod,Fintype.card_bool]; exact le_of_eq (by ring))
end Batch
end
end Sharp

-- Sharp.HLiftBatch
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X I : Type} {n m : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable {τ ρ : ℕ}
variable {a b c p r : ℕ}

namespace Batch
variable [Fintype I] [DecidableEq I] [Fintype X]

section
variable [DecidableEq X]

theorem hchange (e : I ≃ X) (h : ∀ A : Matrix I I ℚ, HBound A τ →
    HCircuit (A ⊗ₖ (1 : Matrix I I ℚ)) n ρ) (A : Matrix X X ℚ) (u : HBound A τ) :
    HCircuit (A ⊗ₖ (1 : Matrix X X ℚ)) n ρ := by
  have r := h (A.submatrix e e) (u.submatrix e e)
  apply (r.reindex (e.prodCongr e) (e.prodCongr e)).of_eq
  ext ⟨x,y⟩ ⟨z,w⟩
  simp [Matrix.reindex_apply,Matrix.one_apply]

def strHeight (m τ : ℕ) := 7^m*(2^m*(τ+1))

theorem hcore (m : ℕ) (A : Matrix (Fin (2^m)) (Fin (2^m)) ℚ) (u : HBound A τ) :
    HCircuit (A ⊗ₖ (1 : Matrix (Fin (2^m)) (Fin (2^m)) ℚ)) (cost m) (strHeight m τ) := by
  induction m generalizing τ with
  | zero =>
    apply HCircuit.cheap
    · exact (u.kron (HBound.one (t:=0))).grow (by simp [strHeight])
    intro _ _ _ _ _
    have _ : Subsingleton (Fin (2^0)) := Fintype.card_le_one_iff_subsingleton.mp (by simp)
    exact Subsingleton.elim ..
  | succ m ih =>
    let e : Bool × Fin (2^m) ≃ Fin (2^(m+1)) :=
      Fintype.equivOfCardEq (by simp [pow_succ,mul_comm])
    refine hchange e ?_ A u
    intro M b
    exact ((seven_hcost (fun N a => ih N a) M b).mono
      (by rw [Fintype.card_fin]; exact recurrence m)).grow (le_of_eq (by
        simp only [strHeight,pow_succ]; ring))

theorem hstrassen (h : Fintype.card I = 2^m) (A : Matrix I I ℚ) (u : HBound A τ) :
    HCircuit (A ⊗ₖ (1 : Matrix I I ℚ)) (20*7^m) (strHeight m τ) :=
  (hchange (Fintype.equivOfCardEq (by rw [Fintype.card_fin,h])) (hcore m) A u).mono
    (Nat.sub_le ..)
end

theorem hfrom_rectangle {R C : Type} [Fintype C] {A : Matrix X X ℚ} (r : R → X) (c : C → X)
    (hc : Function.Injective c) (zr : ∀ x ∉ Set.range r, ∀ y, A x y = 0)
    (zc : ∀ y ∉ Set.range c, ∀ x, A x y = 0)
    (small : HCircuit (A.submatrix r c) n τ) : HCircuit A n τ := by
  intro V _ _ v
  refine ((small V (v ∘ c)).input (by rintro _ ⟨i,rfl⟩; exact ⟨c i,rfl⟩)).relabel (s:=0) ?_
  rintro _ ⟨x,rfl⟩
  by_cases e : x ∈ Set.range r
  · obtain ⟨i,rfl⟩ := e
    apply HWire.base
    refine ⟨i,?_⟩
    apply Fintype.sum_of_injective c hc
    · intro y hy
      simp [zc _ hy]
    · intro y
      rfl
  · left
    simp [act,zr x e]

theorem hpadded {R C : Finset X} (h : Fintype.card I = 2^m)
    (hr : R.card ≤ 2^m) (hc : C.card ≤ 2^m) (A : Matrix X X ℚ) (w : HBound A τ)
    (z : ∀ x y, x ∉ R ∨ y ∉ C → A x y = 0) :
    HCircuit (A ⊗ₖ (1 : Matrix I I ℚ)) (20*7^m) (strHeight m τ) := by
  obtain ⟨r⟩ : Nonempty (R ↪ I) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_coe,h])
  obtain ⟨c⟩ : Nonempty (C ↪ I) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_coe,h])
  let e := r.prodMap c
  let f (p : R × C) := A p.1.1 p.2.1
  let u := Function.extend e f (fun _ => (0:ℚ))
  let B := Matrix.of fun x y : I => u (x,y)
  have ok (x : R) (y : C) : B (r x) (c y) = A x.1 y.1 :=
    e.injective.extend_apply f (fun _ => (0:ℚ)) (x,y)
  let s : R × I → X × I := fun x => (x.1.1,x.2)
  let t : C × I → X × I := fun y => (y.1.1,y.2)
  have ht : Function.Injective t := by
    intro x y eq
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (congrArg (Prod.snd : X × I → I) eq)
  apply hfrom_rectangle s t ht
  · rintro ⟨x,i⟩ out ⟨y,j⟩
    have n : x ∉ R := fun e => out ⟨(⟨x,e⟩,i),rfl⟩
    simp [z x y (.inl n)]
  · rintro ⟨y,j⟩ out ⟨x,i⟩
    have n : y ∉ C := fun e => out ⟨(⟨y,e⟩,j),rfl⟩
    simp [z x y (.inr n)]
  let g := Function.Embedding.refl I
  have a : HBound B τ := by
    intro i j
    change Weak τ (Function.extend e f (fun _ => (0:ℚ)) (i,j))
    unfold Function.extend
    split
    · exact w _ _
    · exact Weak.zero
  apply ((hstrassen h B a).submatrix (r.prodMap g) (c.prodMap g) (c.prodMap g).injective).of_eq
  ext ⟨x,i⟩ ⟨y,j⟩
  change B (r x) (c y) * (1:Matrix I I ℚ) i j = A x.1 y.1 * _
  rw [ok]
end Batch
end
end Sharp
