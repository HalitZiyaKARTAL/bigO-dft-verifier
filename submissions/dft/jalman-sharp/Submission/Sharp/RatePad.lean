import Submission.Sharp.ClusterShared
import Submission.Sharp.Tower
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

/-! # Per-entry prices on a prescribed auxiliary register -/
namespace Sharp
open Finset
noncomputable section

variable {I J : Type}

open Cluster
variable [Fintype I] [DecidableEq I]

theorem Flag.prod_flat (I J : Type) [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] :
    (flat I).prod (flat J) = flat (I × J) := by
  simp [prod,flat]
end
end Sharp

/-! # A sum of local operators on a product space -/
namespace Sharp
open Finset
noncomputable section

variable {X Y I : Type}

namespace Sites
open Function Cluster
variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] {A B : Matrix X X ℚ}

def put (i : I) (A : Matrix X X ℚ) : Matrix (I → X) (I → X) ℚ :=
  Matrix.of fun x y => if update x i (y i) = y then A (x i) (y i) else 0

def total (I : Type) [Fintype I] [DecidableEq I] (A : Matrix X X ℚ) :
    Matrix (I → X) (I → X) ℚ := ∑ i, put i A
omit [Fintype X] in
theorem put_apply (i : I) (A : Matrix X X ℚ) (x y : I → X) :
    put i A x y = if update x i (y i) = y then A (x i) (y i) else 0 := rfl
omit [Fintype X] in
theorem total_apply (I : Type) [Fintype I] [DecidableEq I] (A : Matrix X X ℚ)
    (x y : I → X) : total I A x y = ∑ i, put i A x y := by rw [total,Matrix.sum_apply]

theorem put_mul_apply (i : I) (A : Matrix X X ℚ) (M : Matrix (I → X) Y ℚ)
    (x : I → X) (y : Y) :
    (put i A * M) x y = ∑ z, A (x i) z * M (update x i z) y := by
  rw [Matrix.mul_apply]
  have e : (∑ z ∈ univ.image (update x i), put i A x z * M z y) =
      ∑ z, put i A x z * M z y := by
    apply sum_subset (subset_univ _)
    intro z _ no
    have ne : update x i (z i) ≠ z := fun h => no (mem_image.mpr ⟨_,mem_univ _,h⟩)
    simp [put_apply,ne]
  rw [← e,sum_image (update_injective x i).injOn]
  simp [put_apply]

theorem put_mul (i : I) (A B : Matrix X X ℚ) :
    put i A * put i B = put i (A*B) := by
  ext x y
  rw [put_mul_apply]
  by_cases h : update x i (y i) = y <;> simp [put_apply,h,Matrix.mul_apply]

theorem put_comm {i j : I} (h : i ≠ j) (A B : Matrix X X ℚ) :
    put i A * put j B = put j B * put i A := by
  conv_lhs => rhs; rw [← mul_one (put j B)]
  conv_rhs => rhs; rw [← mul_one (put i A)]
  ext x y
  rw [put_mul_apply,put_mul_apply]
  simp only [put_mul_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro u _
  rw [update_comm h]
  simp [h,h.symm,mul_left_comm]
omit [Fintype X] in
theorem total_sub (I : Type) [Fintype I] [DecidableEq I] (A B : Matrix X X ℚ) :
    total I (A-B) = total I A - total I B := by
  ext x y
  simp only [total_apply,Matrix.sub_apply,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [put_apply,Matrix.sub_apply]
  split <;> simp
omit [Fintype X] in
theorem total_add (I : Type) [Fintype I] [DecidableEq I] (A B : Matrix X X ℚ) :
    total I (A+B) = total I A + total I B := by
  ext x y
  simp only [total_apply,Matrix.add_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [put_apply,Matrix.add_apply]
  split <;> simp
omit [Fintype X] in
theorem total_smul (I : Type) [Fintype I] [DecidableEq I] (r : ℚ) (A : Matrix X X ℚ) :
    total I (r • A) = r • total I A := by
  ext x y
  simp [total_apply,put_apply,mul_sum,mul_ite]

def bracket (A B : Matrix X X ℚ) := A*B-B*A

theorem total_bracket (I : Type) [Fintype I] [DecidableEq I] (A B : Matrix X X ℚ) :
    total I (bracket A B) = bracket (total I A) (total I B) := by
  unfold bracket total
  rw [Matrix.sum_mul,Matrix.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_sum,Matrix.sum_mul,← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)]
  · rw [put_mul,put_mul]
    ext x y
    simp only [put_apply,Matrix.sub_apply]
    split <;> simp
  intro j _ ne
  rw [put_comm ne.symm,sub_self]
omit [Fintype X] in
theorem total_diag (I : Type) [Fintype I] [DecidableEq I] (d : X → ℚ) :
    total I (Matrix.diagonal d) =
      Matrix.diagonal (fun x : I → X => ∑ i, d (x i)) := by
  ext x y
  by_cases e : x = y
  · subst y; simp [total_apply,put_apply]
  rw [Matrix.diagonal_apply_ne _ e,total_apply]
  apply sum_eq_zero
  intro i _
  by_cases p : x i = y i
  · simp [put_apply,← p,e]
  · simp [put_apply,Matrix.diagonal_apply_ne _ p]
end Sites
end
end Sharp

/-! # Tensor product over a finite set of rows -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y Z I J : Type}

variable [Fintype I] [DecidableEq I]

def tensor (A : I → Matrix Y X ℚ) : Matrix (I → Y) (I → X) ℚ :=
  Matrix.of fun y x => ∏ i, A i (y i) (x i)
omit [DecidableEq I] in
@[simp] theorem tensor_apply (A : I → Matrix Y X ℚ) (y : I → Y) (x : I → X) :
    tensor A y x = ∏ i, A i (y i) (x i) := rfl
omit [DecidableEq I] in
theorem tensor_one [DecidableEq X] :
    tensor (fun _ : I => (1 : Matrix X X ℚ)) = 1 := by
  ext x y
  simp [Matrix.one_apply,prod_boole,funext_iff]

theorem tensor_mul [Fintype Y] (A : I → Matrix Z Y ℚ) (B : I → Matrix Y X ℚ) :
    tensor A * tensor B = tensor (fun i => A i * B i) := by
  ext z x
  simp only [tensor_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum (κ := fun _ => Y)]
  simp [prod_mul_distrib]
omit [DecidableEq I] in
theorem tensor_smul (a : I → ℚ) (A : I → Matrix Y X ℚ) :
    tensor (fun i => a i • A i) = (∏ i, a i) • tensor A := by
  ext
  simp [prod_mul_distrib]
omit [DecidableEq I] in
theorem tensor_diagonal [DecidableEq X] (d : I → X → ℚ) :
    tensor (fun i => Matrix.diagonal (d i)) =
      Matrix.diagonal (fun x : I → X => ∏ i, d i (x i)) := by
  ext x y
  simp [Matrix.diagonal_apply,prod_ite_zero,funext_iff]
omit [DecidableEq I] in
theorem tensor_kron (A : I → Matrix Y X ℚ) (B : I → Matrix J Z ℚ) :
    Matrix.reindex (Equiv.arrowProdEquivProdArrow I (fun _ => Y) (fun _ => J))
      (Equiv.arrowProdEquivProdArrow I (fun _ => X) (fun _ => Z))
      (tensor fun i => (A i) ⊗ₖ (B i)) =
       (tensor A) ⊗ₖ (tensor B) := by
  ext y x
  simp [Matrix.reindex_apply,Equiv.arrowProdEquivProdArrow,prod_mul_distrib]

theorem tensor_point [Fintype X] [DecidableEq X] (i : I) (A : Matrix X X ℚ) :
    tensor (fun j => if j=i then A else 1) = Sites.put i A := by
  ext x y
  rw [tensor_apply,← mul_prod_erase univ _ (mem_univ i)]
  have eq : (∏ j ∈ univ.erase i, (if j=i then A else 1) (x j) (y j)) =
      ∏ j ∈ univ.erase i, if x j = y j then (1:ℚ) else 0 := by
    apply prod_congr rfl
    intro j hj
    rw [ite_eq_right (mem_erase.mp hj).1,Matrix.one_apply]
  rw [eq,prod_boole,Sites.put_apply]
  simp [Function.update_eq_iff,mul_ite]

theorem tensor_single [Fintype X] [Fintype Y] (A : I → Matrix Y X ℚ)
    (h : ∀ i, width (A i) 1) : width (tensor A) 1 := by
  apply width.of_single
  intro i j k hj hk
  funext x
  apply (h x).single (i x)
  · exact fun e => hj (prod_eq_zero (mem_univ x) e)
  · exact fun e => hk (prod_eq_zero (mem_univ x) e)

theorem Sparse.tensor [Fintype X] [Fintype Y] (A : I → Matrix Y X ℚ)
    (h : ∀ i, Sparse (A i) 1) : Sparse (tensor A) 1 :=
  ⟨tensor_single A (fun i => (h i).rows),tensor_single _ (fun i => (h i).cols)⟩

theorem Sparse.put [Fintype X] [DecidableEq X] {A : Matrix X X ℚ} (h : Sparse A 1)
    (i : I) : Sparse (Sites.put i A) 1 := by
  rw [← tensor_point]
  apply Sparse.tensor
  intro j
  split
  · exact h
  · exact Sparse.one
end
end Sharp
