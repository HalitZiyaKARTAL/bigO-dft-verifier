import Submission.Sharp.HWeak
import Mathlib.Basic.Complex.Basic
import Submission.Sharp.Tower
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

/-! # Bounded rational expressions over a supplied complex root -/
namespace Sharp
open Finset
noncomputable section

variable {I : Type} {n : ℕ}

variable {t s v h a : ℕ}

inductive CWeak (ζ : ℂ) : ℕ → ℂ → Prop
  | rat {t : ℕ} {x : ℚ} : Weak t x → CWeak ζ t (x:ℂ)
  | root : CWeak ζ 1 ζ
  | neg {t x} : CWeak ζ t x → CWeak ζ t (-x)
  | mul {t s x y} : CWeak ζ t x → CWeak ζ s y → CWeak ζ (t+s) (x*y)
  | add {t s x y} : CWeak ζ t x → CWeak ζ s y → CWeak ζ (t+s+1) (x+y)
  | mono {t s x} : CWeak ζ t x → t ≤ s → CWeak ζ s x

namespace CWeak
variable {ζ x : ℂ}

theorem zero : CWeak ζ t 0 := by simpa using (rat (ζ:=ζ) (Weak.zero (t:=t)))
theorem one : CWeak ζ t 1 := by simpa using (rat (ζ:=ζ) (Weak.one (t:=t)))

theorem nat (h : n ≤ 2^t) : CWeak ζ t (n:ℂ) := by simpa using rat (ζ:=ζ) (Weak.nat h)
theorem cast (n : ℕ) : CWeak ζ n (n:ℂ) := nat Nat.lt_two_pow_self.le
theorem inv_nat (h : n ≤ 2^t) : CWeak ζ t (n:ℂ)⁻¹ := by simpa using rat (ζ:=ζ) (Weak.nat h).inv
theorem half : CWeak ζ 1 (1/2) := by simpa [one_div] using rat (ζ:=ζ) Weak.two.inv

theorem pow (hx : CWeak ζ t x) (n : ℕ) : CWeak ζ (n*t) (x^n) := by
  induction n with
  | zero => rw [pow_zero];exact one
  | succ n ih => rw [pow_succ,Nat.succ_mul];exact ih.mul hx

theorem sum (z : Finset I) {v : I → ℂ} (hv : ∀ i ∈ z, CWeak ζ t (v i)) :
    CWeak ζ (z.card*(t+1)) (∑ i ∈ z, v i) := by
  classical
  induction z using Finset.induction_on with
  | empty => rw [sum_empty]; exact zero
  | @insert i z ne ih =>
    rw [sum_insert ne,card_insert_of_notMem ne]
    exact ((hv i (mem_insert_self ..)).add (ih (fun j h => hv j (mem_insert_of_mem h)))).mono
      (le_of_eq (by ring))

theorem prod (z : Finset I) {v : I → ℂ} (hv : ∀ i ∈ z, CWeak ζ t (v i)) :
    CWeak ζ (z.card*t) (∏ i ∈ z, v i) := by
  classical
  induction z using Finset.induction_on with
  | empty => rw [prod_empty]; exact one
  | @insert i z ne ih =>
    rw [prod_insert ne,card_insert_of_notMem ne]
    exact ((hv i (mem_insert_self ..)).mul (ih (fun j h => hv j (mem_insert_of_mem h)))).mono
      (le_of_eq (by ring))
end CWeak
end
end Sharp

-- Sharp.CTensor
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
open scoped Kronecker
variable {X Y Z I J : Type} {n m : ℕ}

def Sparse {Y X : Type} [Fintype X] [Fintype Y] (A : Matrix Y X ℂ) (t : ℕ) : Prop :=
  (∀ i, (univ.filter fun j => A i j ≠ 0).card ≤ t) ∧
  (∀ j, (univ.filter fun i => A i j ≠ 0).card ≤ t)
section
variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J] {A : Matrix Y X ℂ}

def width {X Y : Type} [Fintype X] (A : Matrix Y X ℂ) (n : ℕ) : Prop :=
  ∀ i, (univ.filter fun j => A i j ≠ 0).card ≤ n

theorem Sparse.rows (h : Sparse A n) : width A n := h.1
theorem Sparse.cols (h : Sparse A n) : width A.transpose n := h.2

theorem Sparse.transpose (h : Sparse A n) : Sparse A.transpose n := ⟨h.2,h.1⟩

theorem Sparse.mono (h : Sparse A n) (u : n ≤ m) : Sparse A m :=
  ⟨fun _ => (h.1 _).trans u, fun _ => (h.2 _).trans u⟩
omit [Fintype Y] in
theorem width.single (h : width A 1) (i : Y) (j k : X)
    (hj : A i j ≠ 0) (hk : A i k ≠ 0) : j = k :=
  card_le_one.mp (h i) j (mem_filter.mpr ⟨mem_univ _,hj⟩) k (mem_filter.mpr ⟨mem_univ _,hk⟩)
omit [Fintype Y] in
theorem width.of_single (h : ∀ i j k, A i j ≠ 0 → A i k ≠ 0 → j = k) :
    width A 1 := fun i => card_le_one.mpr fun _ a _ b =>
  h i _ _ (mem_filter.mp a).2 (mem_filter.mp b).2

theorem Sparse.one [DecidableEq X] : Sparse (1 : Matrix X X ℂ) 1 := by
  have u : width (1 : Matrix X X ℂ) 1 := width.of_single
    (by intro i j k a b; simp [Matrix.one_apply] at a b; exact a.symm.trans b)
  exact ⟨u,by change width (1 : Matrix X X ℂ).transpose 1; rwa [Matrix.transpose_one]⟩
omit [Fintype Y] in
theorem width.sum (A : I → Matrix Y X ℂ) (n : ℕ) (h : ∀ i, width (A i) n) :
    width (∑ i, A i) (Fintype.card I * n) := by
  classical
  intro y
  let s := fun i => univ.filter fun x => A i y x ≠ 0
  calc
    _ ≤ (univ.biUnion s).card := by
      apply card_le_card
      intro x hx
      by_contra nh
      apply (mem_filter.mp hx).2
      rw [Matrix.sum_apply]
      exact sum_eq_zero fun i _ => by
        by_contra ne
        exact nh (mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,ne⟩⟩)
    _ ≤ ∑ i, (s i).card := card_biUnion_le
    _ ≤ _ := by simpa using sum_le_sum (s := (univ : Finset I)) (fun i _ => h i y)

theorem Sparse.sum (A : I → Matrix Y X ℂ) (n : ℕ) (h : ∀ i, Sparse (A i) n) :
    Sparse (∑ i, A i) (Fintype.card I * n) := by
  refine ⟨width.sum A _ (fun i => (h i).rows),?_⟩
  change width (∑ i, A i).transpose _
  simpa [Matrix.transpose_sum] using width.sum (fun i => (A i).transpose) _ (fun i => (h i).cols)
omit [Fintype Y] [Fintype I] in
theorem width.kron {C : Matrix I J ℂ} (h : width A n) (u : width C m) :
    width (A ⊗ₖ C) (n*m) := by
  rintro ⟨y,i⟩
  have le := Nat.mul_le_mul (h y) (u i)
  rw [← card_product] at le
  apply le_trans (card_le_card _) le
  rintro ⟨x,j⟩ e
  simpa [mul_ne_zero_iff] using e

theorem Sparse.kron {C : Matrix I J ℂ} (h : Sparse A n) (u : Sparse C m) :
    Sparse (A ⊗ₖ C) (n*m) := ⟨h.rows.kron u.rows,h.cols.kron u.cols⟩
omit [Fintype Z] in
theorem width.mul {C : Matrix Z Y ℂ} (u : width C m) (h : width A n) :
    width (C*A) (m*n) := by
  classical
  intro z
  let s := univ.filter fun y => C z y ≠ 0
  let t := fun y => univ.filter fun x => A y x ≠ 0
  calc
    _ ≤ (s.biUnion t).card := by
      apply card_le_card
      intro x hx
      by_contra no
      apply (mem_filter.mp hx).2
      rw [Matrix.mul_apply]
      apply sum_eq_zero
      intro y _
      by_cases cy : C z y = 0
      · simp [cy]
      have ax : A y x = 0 := by
        by_contra ny
        exact no (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,cy⟩,mem_filter.mpr ⟨mem_univ _,ny⟩⟩)
      simp [ax]
    _ ≤ ∑ y ∈ s, (t y).card := card_biUnion_le
    _ ≤ ∑ _ ∈ s, n := sum_le_sum fun y _ => h y
    _ ≤ _ := by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ (u z)

theorem Sparse.mul {C : Matrix Z Y ℂ} (u : Sparse C m) (h : Sparse A n) :
    Sparse (C*A) (m*n) := by
  refine ⟨u.rows.mul h.rows,?_⟩
  change width (C*A).transpose _
  rw [Matrix.transpose_mul,mul_comm]
  exact h.cols.mul u.cols
end

namespace Sites
open Function
variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] {A B : Matrix X X ℂ}

def put (i : I) (A : Matrix X X ℂ) : Matrix (I → X) (I → X) ℂ :=
  Matrix.of fun x y => if update x i (y i) = y then A (x i) (y i) else 0
omit [Fintype X] in
theorem put_apply (i : I) (A : Matrix X X ℂ) (x y : I → X) :
    put i A x y = if update x i (y i) = y then A (x i) (y i) else 0 := rfl

theorem put_mul_apply (i : I) (A : Matrix X X ℂ) (M : Matrix (I → X) Y ℂ)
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

theorem put_mul (i : I) (A B : Matrix X X ℂ) :
    put i A * put i B = put i (A*B) := by
  ext x y
  rw [put_mul_apply]
  by_cases h : update x i (y i) = y <;> simp [put_apply,h,Matrix.mul_apply]

theorem put_comm {i j : I} (h : i ≠ j) (A B : Matrix X X ℂ) :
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

def bracket (A B : Matrix X X ℂ) := A*B-B*A
end Sites

section
variable [Fintype I] [DecidableEq I]

def tensor (A : I → Matrix Y X ℂ) : Matrix (I → Y) (I → X) ℂ :=
  Matrix.of fun y x => ∏ i, A i (y i) (x i)
omit [DecidableEq I] in
@[simp] theorem tensor_apply (A : I → Matrix Y X ℂ) (y : I → Y) (x : I → X) :
    tensor A y x = ∏ i, A i (y i) (x i) := rfl
omit [DecidableEq I] in
theorem tensor_one [DecidableEq X] :
    tensor (fun _ : I => (1 : Matrix X X ℂ)) = 1 := by
  ext x y
  simp [Matrix.one_apply,prod_boole,funext_iff]

theorem tensor_mul [Fintype Y] (A : I → Matrix Z Y ℂ) (B : I → Matrix Y X ℂ) :
    tensor A * tensor B = tensor (fun i => A i * B i) := by
  ext z x
  simp only [tensor_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum (κ := fun _ => Y)]
  simp [prod_mul_distrib]
omit [DecidableEq I] in
theorem tensor_smul (a : I → ℂ) (A : I → Matrix Y X ℂ) :
    tensor (fun i => a i • A i) = (∏ i, a i) • tensor A := by
  ext
  simp [prod_mul_distrib]
omit [DecidableEq I] in
theorem tensor_diagonal [DecidableEq X] (d : I → X → ℂ) :
    tensor (fun i => Matrix.diagonal (d i)) =
      Matrix.diagonal (fun x : I → X => ∏ i, d i (x i)) := by
  ext x y
  simp [Matrix.diagonal_apply,prod_ite_zero,funext_iff]
omit [DecidableEq I] in
theorem tensor_kron (A : I → Matrix Y X ℂ) (B : I → Matrix J Z ℂ) :
    Matrix.reindex (Equiv.arrowProdEquivProdArrow I (fun _ => Y) (fun _ => J))
      (Equiv.arrowProdEquivProdArrow I (fun _ => X) (fun _ => Z))
      (tensor fun i => (A i) ⊗ₖ (B i)) =
       (tensor A) ⊗ₖ (tensor B) := by
  ext y x
  simp [Matrix.reindex_apply,Equiv.arrowProdEquivProdArrow,prod_mul_distrib]

theorem tensor_point [Fintype X] [DecidableEq X] (i : I) (A : Matrix X X ℂ) :
    tensor (fun j => if j=i then A else 1) = Sites.put i A := by
  ext x y
  rw [tensor_apply,← mul_prod_erase univ _ (mem_univ i)]
  have eq : (∏ j ∈ univ.erase i, (if j=i then A else 1) (x j) (y j)) =
      ∏ j ∈ univ.erase i, if x j = y j then (1:ℂ) else 0 := by
    apply prod_congr rfl
    intro j hj
    rw [ite_eq_right (mem_erase.mp hj).1,Matrix.one_apply]
  rw [eq,prod_boole,Sites.put_apply]
  simp [Function.update_eq_iff,mul_ite]

theorem tensor_single [Fintype X] [Fintype Y] (A : I → Matrix Y X ℂ)
    (h : ∀ i, width (A i) 1) : width (tensor A) 1 := by
  apply width.of_single
  intro i j k hj hk
  funext x
  apply (h x).single (i x)
  · exact fun e => hj (prod_eq_zero (mem_univ x) e)
  · exact fun e => hk (prod_eq_zero (mem_univ x) e)

theorem Sparse.tensor [Fintype X] [Fintype Y] (A : I → Matrix Y X ℂ)
    (h : ∀ i, Sparse (A i) 1) : Sparse (tensor A) 1 :=
  ⟨tensor_single A (fun i => (h i).rows),tensor_single _ (fun i => (h i).cols)⟩

theorem Sparse.put [Fintype X] [DecidableEq X] {A : Matrix X X ℂ} (h : Sparse A 1)
    (i : I) : Sparse (Sites.put i A) 1 := by
  rw [← tensor_point]
  apply Sparse.tensor
  intro j
  split
  · exact h
  · exact Sparse.one

theorem tensor_list [DecidableEq X] [Fintype X] (A : J → I → Matrix X X ℂ) (w : List J) :
    (w.map fun j => tensor (A j)).prod =
      tensor (fun i => (w.map fun j => A j i).prod) := by
  induction w with
  | nil => simp [tensor_one]
  | cons j w ih => simp only [List.map_cons,List.prod_cons,ih,tensor_mul]
end
end
end Sharp.Abel

-- Sharp.CBound
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y Z I J : Type}

variable {t s v k e r h a : ℕ}
open scoped Classical
open Abel
variable {ζ : ℂ}

def CBound (ζ : ℂ) (A : Matrix Y X ℂ) (t : ℕ) := ∀ i j, CWeak ζ t (A i j)

namespace CBound
variable {A : Matrix Y X ℂ} {B : Matrix Z Y ℂ} {F : Matrix I J ℂ}

theorem grow (h : CBound ζ A t) (le : t ≤ s) : CBound ζ A s := fun i j => (h i j).mono le

theorem zero : CBound ζ (0 : Matrix Y X ℂ) t := fun _ _ => CWeak.zero

theorem diagonal [DecidableEq X] {v : X → ℂ} (h : ∀ i, CWeak ζ t (v i)) :
    CBound ζ (Matrix.diagonal v) t := by
  intro i j
  rw [Matrix.diagonal_apply]
  split
  · exact h _
  · exact CWeak.zero

theorem one [DecidableEq X] : CBound ζ (1 : Matrix X X ℂ) t := diagonal fun _ => CWeak.one

theorem smul {c : ℂ} (h : CBound ζ A t) (hc : CWeak ζ s c) : CBound ζ (c • A) (s+t) :=
  fun i j => hc.mul (h i j)

theorem kron (h : CBound ζ A t) (h' : CBound ζ F s) : CBound ζ (A ⊗ₖ F) (t+s) :=
  fun i j => (h i.1 j.1).mul (h' i.2 j.2)

theorem tensor [Fintype I] {D : I → Matrix Y X ℂ} (h : ∀ i, CBound ζ (D i) t) :
    CBound ζ (Abel.tensor D) (Fintype.card I*t) := by
  intro i j
  rw [tensor_apply,←card_univ]
  exact CWeak.prod _ fun a _ => h a _ _

theorem put [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
    {A : Matrix X X ℂ} (h : CBound ζ A t) (i : I) : CBound ζ (Sites.put i A) t := by
  intro x y
  rw [Sites.put_apply]
  split
  · exact h _ _
  · exact CWeak.zero

theorem transpose (h : CBound ζ A t) : CBound ζ A.transpose t := fun i j => h j i

theorem submatrix (h : CBound ζ A t) (r : I → Y) (c : J → X) :
    CBound ζ (A.submatrix r c) t := fun i j => h (r i) (c j)

theorem sum (z : Finset I) {D : I → Matrix Y X ℂ} (h : ∀ i ∈ z, CBound ζ (D i) t) :
    CBound ζ (∑ i ∈ z, D i) (z.card*(t+1)) := by
  intro i j
  rw [Matrix.sum_apply]
  exact CWeak.sum _ fun k e => h k e _ _

theorem all [Fintype I] {D : I → Matrix Y X ℂ} (h : ∀ i, CBound ζ (D i) t) :
    CBound ζ (∑ i, D i) (Fintype.card I*(t+1)) := by
  rw [←card_univ]
  exact sum _ fun i _ => h i

theorem mul [Fintype Y] (h : CBound ζ B s) (h' : CBound ζ A t) :
    CBound ζ (B * A) (Fintype.card Y*(s+t+1)) := by
  intro i j
  rw [Matrix.mul_apply,←card_univ]
  exact CWeak.sum _ fun k _ => (h i k).mul (h' k j)
end CBound
end
end Sharp
