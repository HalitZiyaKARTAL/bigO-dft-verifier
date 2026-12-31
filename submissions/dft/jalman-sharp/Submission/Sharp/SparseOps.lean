import Submission.Sharp.CircuitOps

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

/-! # Triangular interference on copies of a linear map -/
namespace Sharp
open Finset
noncomputable section

variable {X Y I J : Type}
variable {V : Type} [AddCommGroup V] [Module ℚ V]

structure Flag (I : Type) [Fintype I] [DecidableEq I] where
  U : Matrix I I ℚ
  V : Matrix I I ℚ
  uv : U * V = 1
  vu : V * U = 1
  rank : I → ℕ
  len : ℕ
  lt : ∀ i, rank i < len
variable [Fintype I] [DecidableEq I]

def block (M : Matrix (I × Y) (J × X) ℚ) (i : I) (j : J) : Matrix Y X ℚ :=
  M.submatrix (Prod.mk i) (Prod.mk j)

def Flag.flat (I : Type) [Fintype I] [DecidableEq I] : Flag I :=
  ⟨1,1,mul_one _,mul_one _,fun _ => 0,1,fun _ => Nat.zero_lt_one⟩

def Flag.change (f : Flag I) (M : Matrix (I × Y) (I × X) ℚ) (i j : I) : Matrix Y X ℚ :=
  ∑ u, ∑ v, (f.U i u * f.V v j) • block M u v

def Flag.Spec (f : Flag I) (M : Matrix (I × Y) (I × X) ℚ) (A : Matrix Y X ℚ) : Prop :=
  ∀ i j, f.rank i ≤ f.rank j → f.change M i j = if i = j then A else 0
end
end Sharp

/-! # Calculation in the hidden basis -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y Z I J : Type}

variable {K : Type} [Fintype I] [DecidableEq I] {f : Flag I} {M : Matrix (I × Y) (I × X) ℚ}
    {A B : Matrix Y X ℚ}

omit [Fintype I] [DecidableEq I] in
@[simp] theorem block_apply (M : Matrix (I × Y) (J × X) ℚ) (i : I) (j : J) (y : Y) (x : X) :
    block M i j y x = M (i,y) (j,x) := rfl
omit [Fintype I] [DecidableEq I] in
theorem block_mul [Fintype J] [Fintype Y]
    (A : Matrix (I × Z) (J × Y) ℚ) (B : Matrix (J × Y) (K × X) ℚ)
    (i : I) (k : K) : block (A * B) i k = ∑ j, block A i j * block B j k := by
  ext
  simp [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]
omit [Fintype I] [DecidableEq I] in
theorem block_kron (A : Matrix I J ℚ) (B : Matrix Y X ℚ) (i : I) (j : J) :
    block (A ⊗ₖ B) i j = A i j • B := rfl

theorem Flag.change_apply (f : Flag I) (M : Matrix (I × Y) (I × X) ℚ) (i j : I) (y : Y) (x : X) :
    f.change M i j y x = ∑ u, ∑ v, f.U i u * f.V v j * M (u,y) (v,x) := by
  simp [change,Matrix.sum_apply]

theorem Flag.change_eq [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : Flag I) (M : Matrix (I × Y) (I × X) ℚ) (i j : I) :
    f.change M i j =
      block ((f.U ⊗ₖ 1) * (M * (f.V ⊗ₖ 1))) i j := by
  rw [block_mul]
  unfold change
  apply sum_congr rfl
  intro u _
  rw [block_mul,block_kron,Matrix.mul_sum]
  apply sum_congr rfl
  intro v _
  rw [block_kron,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_smul,
    Matrix.mul_one,smul_smul]

theorem Flag.change_mul [Fintype X] [Fintype Y] [Fintype Z]
    (f : Flag I) (L : Matrix (I × Z) (I × Y) ℚ) (M : Matrix (I × Y) (I × X) ℚ) (i j : I) :
    f.change (L * M) i j = ∑ k, f.change L i k * f.change M k j := by
  classical
  simp_rw [change_eq]
  rw [← block_mul]
  have e : (f.V ⊗ₖ (1 : Matrix Y Y ℚ)) * (f.U ⊗ₖ (1 : Matrix Y Y ℚ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul,f.vu,mul_one,Matrix.one_kronecker_one]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc (f.V ⊗ₖ _),e,Matrix.one_mul]

theorem Flag.change_copy (f : Flag I) (A : Matrix Y X ℚ) (i j : I) :
    f.change ((1 : Matrix I I ℚ) ⊗ₖ A) i j = if i = j then A else 0 := by
  have hv : ∑ u, f.U i u * f.V u j = if i = j then 1 else 0 := by
    rw [← Matrix.mul_apply,f.uv,Matrix.one_apply]
  simp only [change,block_kron,Matrix.one_apply,ite_smul,one_smul,zero_smul,smul_ite,
    smul_zero,sum_ite_eq,mem_univ,ite_true]
  rw [← sum_smul,hv,ite_smul,one_smul,zero_smul]

theorem Flag.Spec.diag (h : f.Spec M A) (i : I) : f.change M i i = A := by
  simpa using h i i le_rfl

theorem Flag.Spec.off (h : f.Spec M A) {i j : I} (r : f.rank i ≤ f.rank j)
    (ne : i ≠ j) : f.change M i j = 0 := by simpa [ne] using h _ _ r

theorem Flag.Spec.mul [Fintype X] [Fintype Y] [Fintype Z] {C : Matrix Z Y ℚ}
    {L : Matrix (I × Z) (I × Y) ℚ} (hl : f.Spec L C) (hm : f.Spec M A) :
    f.Spec (L * M) (C * A) := by
  intro i j ij
  rw [Flag.change_mul,sum_eq_single_of_mem i (mem_univ _)]
  · rw [hl.diag,hm _ _ ij]
    split <;> simp
  intro k _ ne
  by_cases h : f.rank i ≤ f.rank k
  · rw [hl.off h ne.symm,Matrix.zero_mul]
  have p : f.rank k < f.rank j := lt_of_lt_of_le (lt_of_not_ge h) ij
  rw [hm.off p.le (fun e => p.ne (congrArg _ e)),Matrix.mul_zero]
end
end Sharp

/-! # Composition using one common flag -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y Z I J : Type}

variable [Fintype I] [DecidableEq I] {f : Flag I} {M N : Matrix (I × Y) (I × X) ℚ}
    {A B : Matrix Y X ℚ}

theorem Flag.Spec.add (ha : f.Spec M A) (hb : f.Spec N B) : f.Spec (M + N) (A + B) := by
  intro i j le
  have h : f.change (M + N) i j = f.change M i j + f.change N i j := by
    ext
    simp [Flag.change_apply, mul_add, sum_add_distrib]
  rw [h, ha _ _ le, hb _ _ le]
  split <;> simp

theorem Flag.Spec.smul (ha : f.Spec M A) (a : ℚ) : f.Spec (a • M) (a • A) := by
  intro i j le
  have h : f.change (a • M) i j = a • f.change M i j := by
    ext
    simp only [Flag.change_apply,Matrix.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    ring
  rw [h,ha _ _ le,smul_ite,smul_zero]

theorem Flag.Spec.submatrix (ha : f.Spec M A) (r : Z → Y) (c : J → X) :
    f.Spec (M.submatrix (Prod.map id r) (Prod.map id c)) (A.submatrix r c) := by
  intro i j le
  have h : f.change (M.submatrix (Prod.map id r) (Prod.map id c)) i j =
      (f.change M i j).submatrix r c := by
    ext
    simp [Flag.change_apply]
  rw [h,ha _ _ le]
  split <;> rfl

theorem Flag.Spec.copy (f : Flag I) (A : Matrix Y X ℚ) :
    f.Spec ((1 : Matrix I I ℚ) ⊗ₖ A) A := fun i j _ => f.change_copy A i j
end
end Sharp

/-! # Lexicographic product of auxiliary flags -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y I J : Type} {l : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable [Fintype I] [DecidableEq I] {f : Flag I} {M : Matrix (I × Y) (I × X) ℚ}
    {A B : Matrix Y X ℚ}

variable [Fintype J] [DecidableEq J] {g : Flag J}

def Flag.prod (f : Flag I) (g : Flag J) : Flag (I × J) where
  U := f.U ⊗ₖ g.U
  V := f.V ⊗ₖ g.V
  uv := by rw [← Matrix.mul_kronecker_mul,f.uv,g.uv,Matrix.one_kronecker_one]
  vu := by rw [← Matrix.mul_kronecker_mul,f.vu,g.vu,Matrix.one_kronecker_one]
  rank := fun p => f.rank p.1 * g.len + g.rank p.2
  len := f.len * g.len
  lt := by
    rintro ⟨i,j⟩
    have h := Nat.mul_le_mul_right g.len (f.lt i)
    rw [Nat.succ_mul] at h
    exact lt_of_lt_of_le (Nat.add_lt_add_left (g.lt j) _) h

theorem Flag.prod_rank {i k : I} {j l : J}
    (h : (f.prod g).rank (i,j) ≤ (f.prod g).rank (k,l)) :
    f.rank i ≤ f.rank k ∧ (i = k → g.rank j ≤ g.rank l) := by
  change f.rank i * g.len + g.rank j ≤ f.rank k * g.len + g.rank l at h
  constructor
  · by_contra! lt
    have p := Nat.mul_le_mul_right g.len lt
    rw [Nat.succ_mul] at p
    have q := g.lt l
    omega
  · rintro rfl
    exact Nat.le_of_add_le_add_left h

def unnest (M : Matrix (I × J × Y) (I × J × X) ℚ) :
    Matrix ((I × J) × Y) ((I × J) × X) ℚ :=
  M.submatrix (Equiv.prodAssoc I J Y) (Equiv.prodAssoc I J X)

theorem Flag.change_prod (f : Flag I) (g : Flag J)
    (M : Matrix (I × J × Y) (I × J × X) ℚ) (i k : I) (j l : J) :
    (f.prod g).change (unnest M) (i,j) (k,l) = g.change (f.change M i k) j l := by
  ext y x
  simp only [Flag.change_apply,Flag.prod,Fintype.sum_prod_type,Matrix.kronecker_apply,
    unnest,Matrix.submatrix_apply,Equiv.prodAssoc_apply,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro z _
  ring

theorem Flag.Spec.nest {M : Matrix (I × J × Y) (I × J × X) ℚ}
    {B : Matrix (J × Y) (J × X) ℚ} (hm : f.Spec M B) (hb : g.Spec B A) :
    (f.prod g).Spec (unnest M) A := by
  rintro ⟨i,j⟩ ⟨k,l⟩ le
  obtain ⟨ik,jl⟩ := Flag.prod_rank le
  rw [Flag.change_prod,hm i k ik]
  by_cases eq : i = k
  · subst k
    simp [hb j l (jl rfl)]
  · simp [eq,Flag.change,block]
end
end Sharp

/-! # Support sizes under addition, tensor products and matrix products -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y Z I J : Type} {n m : ℕ}

variable [Fintype X] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J] {A : Matrix Y X ℚ}

def width {X Y : Type} [Fintype X] (A : Matrix Y X ℚ) (n : ℕ) : Prop :=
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

theorem Sparse.one [DecidableEq X] : Sparse (1 : Matrix X X ℚ) 1 := by
  have u : width (1 : Matrix X X ℚ) 1 := width.of_single
    (by intro i j k a b; simp [Matrix.one_apply] at a b; exact a.symm.trans b)
  exact ⟨u,by change width (1 : Matrix X X ℚ).transpose 1; rwa [Matrix.transpose_one]⟩
omit [Fintype Y] in
theorem width.sum (A : I → Matrix Y X ℚ) (n : ℕ) (h : ∀ i, width (A i) n) :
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

theorem Sparse.sum (A : I → Matrix Y X ℚ) (n : ℕ) (h : ∀ i, Sparse (A i) n) :
    Sparse (∑ i, A i) (Fintype.card I * n) := by
  refine ⟨width.sum A _ (fun i => (h i).rows),?_⟩
  change width (∑ i, A i).transpose _
  simpa [Matrix.transpose_sum] using width.sum (fun i => (A i).transpose) _ (fun i => (h i).cols)
omit [Fintype Y] [Fintype I] in
theorem width.kron {C : Matrix I J ℚ} (h : width A n) (u : width C m) :
    width (A ⊗ₖ C) (n*m) := by
  rintro ⟨y,i⟩
  have le := Nat.mul_le_mul (h y) (u i)
  rw [← card_product] at le
  apply le_trans (card_le_card _) le
  rintro ⟨x,j⟩ e
  simpa [mul_ne_zero_iff] using e

theorem Sparse.kron {C : Matrix I J ℚ} (h : Sparse A n) (u : Sparse C m) :
    Sparse (A ⊗ₖ C) (n*m) := ⟨h.rows.kron u.rows,h.cols.kron u.cols⟩
omit [Fintype Z] in
theorem width.mul {C : Matrix Z Y ℚ} (u : width C m) (h : width A n) :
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

theorem Sparse.mul {C : Matrix Z Y ℚ} (u : Sparse C m) (h : Sparse A n) :
    Sparse (C*A) (m*n) := by
  refine ⟨u.rows.mul h.rows,?_⟩
  change width (C*A).transpose _
  rw [Matrix.transpose_mul,mul_comm]
  exact h.cols.mul u.cols
end
end Sharp
