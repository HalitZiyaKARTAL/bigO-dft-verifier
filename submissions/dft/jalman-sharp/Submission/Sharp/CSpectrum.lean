import Submission.Sharp.CBound

set_option autoImplicit false

/-! # Operators preserving private frequencies -/
namespace Sharp.Abel
open Finset
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
open scoped Kronecker
variable {X Y Z I J : Type} {l : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable [Fintype X] [DecidableEq X]

abbrev Sq (X : Type) := Matrix X X ℂ

structure Spectrum (X : Type) [Fintype X] [DecidableEq X] where
  U : Matrix X X ℂ
  V : Matrix X X ℂ
  uv : U * V = 1
  vu : V * U = 1

namespace Spectrum
variable (S : Spectrum X)

def scalar (v : X → ℂ) : Matrix X X ℂ := S.V * Matrix.diagonal v * S.U

def Phase (v : X → ℂ) : Prop := Sparse (S.scalar v) 1

def lift (A : X → Matrix Y Z ℂ) : Matrix (Y × X) (Z × X) ℂ :=
  Matrix.of fun y z => S.scalar (fun i => A i y.1 z.1) y.2 z.2

theorem scalar_apply (v : X → ℂ) (x y : X) :
    S.scalar v x y = ∑ i, (S.V x i * v i) * S.U i y := by
  rw [scalar,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

theorem scalar_smul (c : ℂ) (v : X → ℂ) :
    S.scalar (fun i => c * v i) = c • S.scalar v := by
  ext x y
  rw [scalar_apply,Matrix.smul_apply,smul_eq_mul,scalar_apply,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem scalar_const (c : ℂ) : S.scalar (fun _ => c) = c • (1 : Matrix X X ℂ) := by
  have a : S.scalar (fun _ => 1) = (1 : Matrix X X ℂ) := by
    change S.V * (1 : Matrix X X ℂ) * S.U = _
    rw [mul_one,S.vu]
  simpa only [a,mul_one] using S.scalar_smul c (fun _ => 1)

@[simp] theorem scalar_one : S.scalar (fun _ => 1) = 1 := by rw [scalar_const,one_smul]
@[simp] theorem scalar_zero : S.scalar (fun _ => 0) = 0 := by rw [scalar_const,zero_smul]

theorem scalar_mul (v w : X → ℂ) : S.scalar (fun i => v i * w i) = S.scalar v * S.scalar w := by
  unfold scalar
  rw [← Matrix.diagonal_mul_diagonal]
  simp only [mul_assoc]
  rw [← mul_assoc S.U S.V,S.uv,one_mul]

theorem scalar_sum [Fintype I] (v : I → X → ℂ) :
    S.scalar (fun i => ∑ j, v j i) = ∑ j, S.scalar (v j) := by
  ext x y
  simp only [scalar_apply,mul_sum,sum_mul,Matrix.sum_apply]
  rw [sum_comm]

@[simp] theorem lift_apply (A : X → Matrix Y Z ℂ) (y : Y) (z : Z) (x w : X) :
    S.lift A (y,x) (z,w) = S.scalar (fun i => A i y z) x w := rfl

theorem lift_const (A : Matrix Y Z ℂ) : S.lift (fun _ => A) = A ⊗ₖ (1 : Matrix X X ℂ) := by
  ext ⟨y,x⟩ ⟨z,w⟩
  rw [lift_apply,scalar_const]
  rfl

theorem lift_scaled (A : Matrix Y Z ℂ) (v : X → ℂ) :
    S.lift (fun i => v i • A) = A ⊗ₖ S.scalar v := by
  ext ⟨y,x⟩ ⟨z,w⟩
  simp only [lift_apply,Matrix.smul_apply,smul_eq_mul,mul_comm _ (A y z),scalar_smul]
  rfl

theorem lift_sum [Fintype I] (A : I → X → Matrix Y Z ℂ) :
    S.lift (fun i => ∑ j, A j i) = ∑ j, S.lift (A j) := by
  ext ⟨y,x⟩ ⟨z,w⟩
  simp only [lift_apply,Matrix.sum_apply]
  rw [S.scalar_sum (fun j i => A j i y z),Matrix.sum_apply]

theorem lift_mul [Fintype J] (A : X → Matrix Y J ℂ) (B : X → Matrix J Z ℂ) :
    S.lift (fun i => A i * B i) = S.lift A * S.lift B := by
  ext ⟨y,x⟩ ⟨z,w⟩
  rw [lift_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.mul_apply,lift_apply]
  rw [S.scalar_sum (fun j i => A i y j * B i j z),Matrix.sum_apply]
  apply sum_congr rfl
  intro j _
  rw [S.scalar_mul (fun i => A i y j) (fun i => B i j z),Matrix.mul_apply]

theorem lift_one [DecidableEq Y] : S.lift (fun _ => (1 : Matrix Y Y ℂ)) = 1 := by
  rw [S.lift_const,Matrix.one_kronecker_one]

theorem lift_comm [Fintype Y] (A B : X → Matrix Y Y ℂ) (h : ∀ i, Commute (A i) (B i)) :
    Commute (S.lift A) (S.lift B) := by
  change _ * _ = _ * _
  rw [← S.lift_mul,← S.lift_mul]
  congr 1
  exact funext fun i => (h i).eq
end Spectrum

namespace Spectrum
variable {S : Spectrum X} {v w : X → ℂ}
  {A : X → Matrix Y Z ℂ}

theorem Phase.const (S : Spectrum X) (c : ℂ) : S.Phase (fun _ => c) := by
  rw [Phase,scalar_const]
  constructor
  · apply width.of_single
    intro x y z a b
    simp [Matrix.one_apply] at a b
    exact a.1.symm.trans b.1
  · change width (c • (1 : Matrix X X ℂ)).transpose 1
    apply width.of_single
    intro x y z a b
    simp [Matrix.one_apply] at a b
    exact a.1.trans b.1.symm

theorem Phase.mul (h : S.Phase v) (g : S.Phase w) : S.Phase (fun i => v i * w i) := by
  rw [Phase,scalar_mul]
  exact Sparse.mul h g

theorem Phase.prod (s : Finset I) (u : I → X → ℂ) (h : ∀ i ∈ s, S.Phase (u i)) :
    S.Phase (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .const _ _
  | @insert i s ne ih =>
    simp only [prod_insert ne]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

structure Pattern (S : Spectrum X) (A : X → Matrix Y Z ℂ) : Prop where
  phase : ∀ y z, S.Phase (fun i => A i y z)
  row : ∀ y z u i j, A i y z ≠ 0 → A j y u ≠ 0 → z = u
  col : ∀ y z u i j, A i y z ≠ 0 → A j u z ≠ 0 → y = u

theorem exists_entry {x y : X} (h : S.scalar v x y ≠ 0) : ∃ i, v i ≠ 0 := by
  by_contra! hn
  have hv : v = fun _ => 0 := funext hn
  simp [hv] at h
variable [Fintype Y] [Fintype Z]

theorem Pattern.sparse (h : S.Pattern A) : Sparse (S.lift A) 1 := by
  constructor
  · apply width.of_single
    rintro ⟨y,x⟩ ⟨z,w⟩ ⟨u,v⟩ a b
    rw [lift_apply] at a b
    obtain ⟨i,hi⟩ := exists_entry a
    obtain ⟨j,hj⟩ := exists_entry b
    have e := h.row y z u i j hi hj
    subst u
    exact Prod.ext rfl (Sparse.rows (h.phase y z) |>.single _ _ _ a b)
  · change width (S.lift A).transpose 1
    apply width.of_single
    rintro ⟨z,w⟩ ⟨y,x⟩ ⟨u,v⟩ a b
    rw [Matrix.transpose_apply,lift_apply] at a b
    obtain ⟨i,hi⟩ := exists_entry a
    obtain ⟨j,hj⟩ := exists_entry b
    have e := h.col y z u i j hi hj
    subst u
    exact Prod.ext rfl (Sparse.cols (h.phase y z) |>.single _ _ _ a b)

theorem Pattern.const (S : Spectrum X) (M : Matrix Y Z ℂ) (h : Sparse M 1) :
    S.Pattern (fun _ => M) :=
  ⟨fun _ _ => .const _ _,fun _ _ _ _ _ => h.rows.single _ _ _,fun _ _ _ _ _ => h.cols.single _ _ _⟩
omit [Fintype Y] [Fintype Z] in
theorem Pattern.kron {B : X → Matrix I J ℂ} (h : S.Pattern A) (g : S.Pattern B) :
    S.Pattern (fun i => A i ⊗ₖ B i) := by
  constructor
  · rintro ⟨y,j⟩ ⟨z,k⟩
    exact (h.phase y z).mul (g.phase j k)
  · rintro ⟨y,a⟩ ⟨z,b⟩ ⟨u,c⟩ i j p q
    simp at p q
    exact Prod.ext (h.row _ _ _ _ _ p.1 q.1) (g.row _ _ _ _ _ p.2 q.2)
  · rintro ⟨y,a⟩ ⟨z,b⟩ ⟨u,c⟩ i j p q
    simp at p q
    exact Prod.ext (h.col _ _ _ _ _ p.1 q.1) (g.col _ _ _ _ _ p.2 q.2)
omit [Fintype Y] [Fintype Z] in
theorem Pattern.tensor [Fintype I] {M : I → X → Matrix Y Z ℂ} (h : ∀ i, S.Pattern (M i)) :
    S.Pattern (fun x => Sharp.Abel.tensor fun i => M i x) := by
  constructor
  · exact fun y z => Phase.prod _ _ (fun i _ => (h i).phase (y i) (z i))
  · intro y z u i j a b
    funext l
    exact (h l).row _ _ _ i j (fun e => a (prod_eq_zero (mem_univ l) e))
      (fun e => b (prod_eq_zero (mem_univ l) e))
  · intro y z u i j a b
    funext l
    exact (h l).col _ _ _ i j (fun e => a (prod_eq_zero (mem_univ l) e))
      (fun e => b (prod_eq_zero (mem_univ l) e))
end Spectrum
end
end Sharp.Abel
