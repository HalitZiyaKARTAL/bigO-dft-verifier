import Submission.Sharp.CCircuit

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

-- Sharp.CFlag
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
open scoped Kronecker
variable {X Y Z I J : Type} {l : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

structure Flag (I : Type) [Fintype I] [DecidableEq I] where
  U : Matrix I I ℂ
  V : Matrix I I ℂ
  uv : U * V = 1
  vu : V * U = 1
  rank : I → ℕ
  len : ℕ
  lt : ∀ i, rank i < len
section
variable [Fintype I] [DecidableEq I]

def block (M : Matrix (I × Y) (J × X) ℂ) (i : I) (j : J) : Matrix Y X ℂ :=
  M.submatrix (Prod.mk i) (Prod.mk j)

def Flag.flat (I : Type) [Fintype I] [DecidableEq I] : Flag I :=
  ⟨1,1,mul_one _,mul_one _,fun _ => 0,1,fun _ => Nat.zero_lt_one⟩

def Flag.change (f : Flag I) (M : Matrix (I × Y) (I × X) ℂ) (i j : I) : Matrix Y X ℂ :=
  ∑ u, ∑ v, (f.U i u * f.V v j) • block M u v

def Flag.Spec (f : Flag I) (M : Matrix (I × Y) (I × X) ℂ) (A : Matrix Y X ℂ) : Prop :=
  ∀ i j, f.rank i ≤ f.rank j → f.change M i j = if i = j then A else 0
end

section
variable {K : Type} [Fintype I] [DecidableEq I] {f : Flag I} {M : Matrix (I × Y) (I × X) ℂ}
    {A B : Matrix Y X ℂ}

omit [Fintype I] [DecidableEq I] in
@[simp] theorem block_apply (M : Matrix (I × Y) (J × X) ℂ) (i : I) (j : J) (y : Y) (x : X) :
    block M i j y x = M (i,y) (j,x) := rfl
omit [Fintype I] [DecidableEq I] in
theorem block_mul [Fintype J] [Fintype Y]
    (A : Matrix (I × Z) (J × Y) ℂ) (B : Matrix (J × Y) (K × X) ℂ)
    (i : I) (k : K) : block (A * B) i k = ∑ j, block A i j * block B j k := by
  ext
  simp [Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]
omit [Fintype I] [DecidableEq I] in
theorem block_kron (A : Matrix I J ℂ) (B : Matrix Y X ℂ) (i : I) (j : J) :
    block (A ⊗ₖ B) i j = A i j • B := rfl

theorem Flag.change_apply (f : Flag I) (M : Matrix (I × Y) (I × X) ℂ) (i j : I) (y : Y) (x : X) :
    f.change M i j y x = ∑ u, ∑ v, f.U i u * f.V v j * M (u,y) (v,x) := by
  simp [change,Matrix.sum_apply]

theorem Flag.change_eq [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : Flag I) (M : Matrix (I × Y) (I × X) ℂ) (i j : I) :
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
    (f : Flag I) (L : Matrix (I × Z) (I × Y) ℂ) (M : Matrix (I × Y) (I × X) ℂ) (i j : I) :
    f.change (L * M) i j = ∑ k, f.change L i k * f.change M k j := by
  classical
  simp_rw [change_eq]
  rw [← block_mul]
  have e : (f.V ⊗ₖ (1 : Matrix Y Y ℂ)) * (f.U ⊗ₖ (1 : Matrix Y Y ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul,f.vu,mul_one,Matrix.one_kronecker_one]
  rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_assoc (f.V ⊗ₖ _),e,Matrix.one_mul]

theorem Flag.change_copy (f : Flag I) (A : Matrix Y X ℂ) (i j : I) :
    f.change ((1 : Matrix I I ℂ) ⊗ₖ A) i j = if i = j then A else 0 := by
  have hv : ∑ u, f.U i u * f.V u j = if i = j then 1 else 0 := by
    rw [← Matrix.mul_apply,f.uv,Matrix.one_apply]
  simp only [change,block_kron,Matrix.one_apply,ite_smul,one_smul,zero_smul,smul_ite,
    smul_zero,sum_ite_eq,mem_univ,ite_true]
  rw [← sum_smul,hv,ite_smul,one_smul,zero_smul]

theorem Flag.Spec.diag (h : f.Spec M A) (i : I) : f.change M i i = A := by
  simpa using h i i le_rfl

theorem Flag.Spec.off (h : f.Spec M A) {i j : I} (r : f.rank i ≤ f.rank j)
    (ne : i ≠ j) : f.change M i j = 0 := by simpa [ne] using h _ _ r

theorem Flag.Spec.mul [Fintype X] [Fintype Y] [Fintype Z] {C : Matrix Z Y ℂ}
    {L : Matrix (I × Z) (I × Y) ℂ} (hl : f.Spec L C) (hm : f.Spec M A) :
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

section
variable [Fintype I] [DecidableEq I] {f : Flag I} {M N : Matrix (I × Y) (I × X) ℂ}
    {A B : Matrix Y X ℂ}

theorem Flag.Spec.add (ha : f.Spec M A) (hb : f.Spec N B) : f.Spec (M + N) (A + B) := by
  intro i j le
  have h : f.change (M + N) i j = f.change M i j + f.change N i j := by
    ext
    simp [Flag.change_apply, mul_add, sum_add_distrib]
  rw [h, ha _ _ le, hb _ _ le]
  split <;> simp

theorem Flag.Spec.smul (ha : f.Spec M A) (a : ℂ) : f.Spec (a • M) (a • A) := by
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

theorem Flag.Spec.copy (f : Flag I) (A : Matrix Y X ℂ) :
    f.Spec ((1 : Matrix I I ℂ) ⊗ₖ A) A := fun i j _ => f.change_copy A i j
end

section
variable [Fintype I] [DecidableEq I] {f : Flag I} {M : Matrix (I × Y) (I × X) ℂ}
    {A B : Matrix Y X ℂ}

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

def unnest (M : Matrix (I × J × Y) (I × J × X) ℂ) :
    Matrix ((I × J) × Y) ((I × J) × X) ℂ :=
  M.submatrix (Equiv.prodAssoc I J Y) (Equiv.prodAssoc I J X)

theorem Flag.change_prod (f : Flag I) (g : Flag J)
    (M : Matrix (I × J × Y) (I × J × X) ℂ) (i k : I) (j l : J) :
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

theorem Flag.Spec.nest {M : Matrix (I × J × Y) (I × J × X) ℂ}
    {B : Matrix (J × Y) (J × X) ℂ} (hm : f.Spec M B) (hb : g.Spec B A) :
    (f.prod g).Spec (unnest M) A := by
  rintro ⟨i,j⟩ ⟨k,l⟩ le
  obtain ⟨ik,jl⟩ := Flag.prod_rank le
  rw [Flag.change_prod,hm i k ik]
  by_cases eq : i = k
  · subst k
    simp [hb j l (jl rfl)]
  · simp [eq,Flag.change,block]
end

theorem Flag.prod_flat (I J : Type) [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] :
    (flat I).prod (flat J) = flat (I × J) := by
  simp [prod,flat]
end
end Sharp.Abel

-- Sharp.CFlagged
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
open scoped Kronecker
variable {X Y Z I J : Type} {n m : ℕ}

variable {τ σ : ℕ}
variable {ζ : ℂ}

section
variable [Fintype I] [DecidableEq I] {f : Flag I} {A B : Matrix Y X ℂ} [Fintype X]

def CFlagged (ζ : ℂ) (f : Flag I) (A : Matrix Y X ℂ) (n t : ℕ) : Prop :=
  ∃ M, f.Spec M A ∧ CCircuit ζ M n t

theorem CCircuit.flag (ha : CCircuit ζ A n τ) (f : Flag I) :
    CFlagged ζ f A (Fintype.card I * n) τ := ⟨_,.copy f _,ha.copies I⟩

namespace CFlagged
theorem mono (ha : CFlagged ζ f A n τ) (e : n ≤ m) : CFlagged ζ f A m τ := by
  obtain ⟨M,h,g⟩ := ha
  exact ⟨_,h,g.mono e⟩

theorem grow (ha : CFlagged ζ f A n τ) (e : τ ≤ σ) : CFlagged ζ f A n σ := by
  obtain ⟨M,h,g⟩ := ha
  exact ⟨_,h,g.grow e⟩

theorem of_eq (ha : CFlagged ζ f A n τ) (h : A = B) : CFlagged ζ f B n τ := h ▸ ha

theorem mul [Fintype Y] [Fintype Z] {C : Matrix Z Y ℂ}
    (hc : CFlagged ζ f C m σ) (ha : CFlagged ζ f A n τ) : CFlagged ζ f (C * A) (m+n) (σ+τ) := by
  obtain ⟨L,hl,p⟩ := hc
  obtain ⟨M,hm,q⟩ := ha
  exact ⟨_,hl.mul hm,p.mul q⟩

theorem add [Fintype Y] (ha : CFlagged ζ f A n τ) (hb : CFlagged ζ f B m σ) :
    CFlagged ζ f (A + B) (n+m+Fintype.card I * Fintype.card Y) (τ+σ) := by
  obtain ⟨M,hm,p⟩ := ha
  obtain ⟨N,hn,q⟩ := hb
  exact ⟨_,hm.add hn,by simpa only [Fintype.card_prod] using p.add q⟩

theorem smul (ha : CFlagged ζ f A n τ) {a : ℂ} (w : CWeak ζ σ a) : CFlagged ζ f (a • A) n (τ+σ) := by
  obtain ⟨M,h,p⟩ := ha
  exact ⟨_,h.smul a,p.smul w⟩

theorem neg (ha : CFlagged ζ f A n τ) : CFlagged ζ f (-A) n τ := by
  simpa using ha.smul (CWeak.one (t:=0)).neg

theorem submatrix [Fintype Z] (ha : CFlagged ζ f A n τ) (r : J → Y) (c : Z → X)
    (inj : Function.Injective c) : CFlagged ζ f (A.submatrix r c) n τ := by
  obtain ⟨M,h,p⟩ := ha
  exact ⟨_,h.submatrix r c,p.submatrix _ _ (Function.Injective.prodMap Function.injective_id inj)⟩

theorem reindex (ha : CFlagged ζ f A n τ) [Fintype Z] (r : Y ≃ J) (c : X ≃ Z) :
    CFlagged ζ f (Matrix.reindex r c A) n τ :=
  ha.submatrix _ _ c.symm.injective

theorem cheap (f : Flag I) (w : CBound ζ A τ) (h : ∀ i j k, A i j ≠ 0 → A i k ≠ 0 → j = k) :
    CFlagged ζ f A 0 τ := by simpa using (CCircuit.cheap w h).flag f

theorem diagonal [DecidableEq X] (f : Flag I) {v : X → ℂ} (w : ∀ i, CWeak ζ τ (v i)) :
    CFlagged ζ f (Matrix.diagonal v) 0 τ := by simpa using (CCircuit.diagonal w).flag f
end CFlagged

variable [Fintype J] [DecidableEq J] {g : Flag J}

theorem CFlagged.parallel (A : J → Matrix Y X ℂ) (cost : J → ℕ)
    (p : ∀ j, CFlagged ζ f (A j) (cost j) τ) :
    CFlagged ζ f (Matrix.blockDiagonal A) (∑ j, cost j) τ := by
  choose M h g using p
  let r := Equiv.prodAssoc I Y J
  let c := Equiv.prodAssoc I X J
  refine ⟨_,?_,(CCircuit.parallel M cost g).reindex r c⟩
  intro i j le
  ext ⟨y,u⟩ ⟨x,v⟩
  by_cases h' : u = v
  · subst v
    have e := congrArg (fun B : Matrix Y X ℂ => B y x) (h u i j le)
    by_cases ij : i = j <;> simpa [Flag.change_apply,Matrix.reindex_apply,r,c,ij] using e
  · by_cases ij : i = j <;> simp [Flag.change_apply,Matrix.reindex_apply,r,c,ij,h',Matrix.blockDiagonal_apply]

theorem CFlagged.copyRight (ha : CFlagged ζ f A n τ) (J : Type) [Fintype J] [DecidableEq J] :
    CFlagged ζ f (A ⊗ₖ (1 : Matrix J J ℂ)) (Fintype.card J * n) τ := by
  have h := parallel (fun _ : J => A) (fun _ => n) (fun _ => ha)
  rw [sum_const,card_univ,smul_eq_mul] at h
  apply h.of_eq
  ext ⟨y,i⟩ ⟨x,j⟩
  simp [Matrix.blockDiagonal_apply,Matrix.one_apply,mul_ite]

theorem CFlagged.copies (ha : CFlagged ζ f A n τ) (J : Type) [Fintype J] [DecidableEq J] :
    CFlagged ζ f ((1 : Matrix J J ℂ) ⊗ₖ A) (Fintype.card J * n) τ := by
  apply ((ha.copyRight J).reindex (Equiv.prodComm Y J) (Equiv.prodComm X J)).of_eq
  ext ⟨i,y⟩ ⟨j,x⟩
  simp [Matrix.reindex_apply,mul_comm]

theorem CFlagged.nest {B : Matrix (J × Y) (J × X) ℂ}
    (h : CFlagged ζ f B n τ) (hb : g.Spec B A) : CFlagged ζ (f.prod g) A n τ := by
  obtain ⟨M,hm,p⟩ := h
  exact ⟨_,hm.nest hb,p.submatrix _ _ (Equiv.prodAssoc _ _ _).injective⟩

theorem CFlagged.fold {A : Matrix Y X ℂ}
    (h : CFlagged ζ f ((1 : Matrix J J ℂ) ⊗ₖ A) n τ) :
    CFlagged ζ (f.prod (Flag.flat J)) A n τ :=
  h.nest (Flag.Spec.copy _ _)

theorem CFlagged.left (h : CFlagged ζ f A n τ) (g : Flag J) :
    CFlagged ζ (f.prod g) A (Fintype.card J * n) τ :=
  (h.copies J).nest (Flag.Spec.copy _ _)

theorem CFlagged.right (f : Flag I) (h : CFlagged ζ g A n τ) :
    CFlagged ζ (f.prod g) A (Fintype.card I * n) τ := by
  obtain ⟨M,hm,p⟩ := h
  exact (p.flag f).nest hm
end

section
variable [Fintype X] {A B : Matrix Y X ℂ} {a b : ℕ}

def CBudget (ζ : ℂ) {X Y : Type} [Fintype X] (A : Matrix Y X ℂ) (g a τ : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (f : Flag I),
    0 < Fintype.card I ∧ Fintype.card I ≤ a ∧ f.len ≤ a ∧
    CFlagged ζ f A (Fintype.card I * g) τ

theorem CFlagged.budget [Fintype I] [DecidableEq I] {f : Flag I}
    (h : CFlagged ζ f A n τ) (pos : 0 < Fintype.card I) (size : Fintype.card I ≤ a)
    (len : f.len ≤ a) (hg : n ≤ Fintype.card I * m) : CBudget ζ A m a τ :=
  ⟨I,_,_,f,pos,size,len,h.mono hg⟩

theorem CCircuit.budget_one (h : CCircuit ζ A n τ) : CBudget ζ A n 1 τ :=
  (h.flag (Flag.flat Unit)).budget (by simp) (by simp) le_rfl le_rfl

namespace CBudget

theorem mono (h : CBudget ζ A n a τ) (hg : n ≤ m) (ha : a ≤ b) : CBudget ζ A m b τ := by
  obtain ⟨I,fi,di,f,p,u,v,q⟩ := h
  exact q.budget p (u.trans ha) (v.trans ha) (Nat.mul_le_mul_left _ hg)

theorem grow (h : CBudget ζ A n a τ) (le : τ ≤ σ) : CBudget ζ A n a σ := by
  obtain ⟨I,fi,di,f,p,u,v,q⟩ := h
  exact ⟨_,_,_,_,p,u,v,q.grow le⟩

theorem of_eq (h : CBudget ζ A n a τ) (he : A = B) : CBudget ζ B n a τ := he ▸ h

theorem both {L : Matrix Z J ℂ} [Fintype J] (h : CBudget ζ A n a τ) (k : CBudget ζ L m b σ) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (f : Flag I),
      0 < Fintype.card I ∧ Fintype.card I ≤ a*b ∧ f.len ≤ a*b ∧
      CFlagged ζ f A (Fintype.card I * n) τ ∧ CFlagged ζ f L (Fintype.card I * m) σ := by
  obtain ⟨I,fi,di,f,p,u,v,q⟩ := h
  obtain ⟨K,fk,dk,g,r,s,t,z⟩ := k
  refine ⟨I × K,_,_,f.prod g,?_,?_,Nat.mul_le_mul v t,?_,?_⟩
  · rw [Fintype.card_prod]; exact Nat.mul_pos p r
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul u s
  · rw [Fintype.card_prod,mul_comm (Fintype.card I),mul_assoc]
    exact q.left g
  · rw [Fintype.card_prod,mul_assoc]
    exact z.right f

theorem mul [Fintype Y] [Fintype Z] {C : Matrix Z Y ℂ}
    (h : CBudget ζ C m b σ) (k : CBudget ζ A n a τ) : CBudget ζ (C * A) (m+n) (b*a) (σ+τ) := by
  obtain ⟨I,fi,di,f,p,u,v,q,z⟩ := h.both k
  exact (q.mul z).budget p u v (by rw [mul_add])

theorem add [Fintype Y] (h : CBudget ζ A n a τ) (k : CBudget ζ B m b σ) :
    CBudget ζ (A+B) (n+m+Fintype.card Y) (a*b) (τ+σ) := by
  obtain ⟨I,fi,di,f,p,u,v,q,z⟩ := h.both k
  exact (q.add z).budget p u v (by simp only [mul_add,le_refl])

theorem submatrix [Fintype Z] (h : CBudget ζ A n a τ) (r : J → Y) (c : Z → X)
    (inj : Function.Injective c) : CBudget ζ (A.submatrix r c) n a τ := by
  obtain ⟨I,fi,di,f,p,u,v,q⟩ := h
  exact ⟨_,_,_,_,p,u,v,q.submatrix r c inj⟩

theorem reindex [Fintype Z] (h : CBudget ζ A n a τ) (r : Y ≃ J) (c : X ≃ Z) :
    CBudget ζ (Matrix.reindex r c A) n a τ := h.submatrix _ _ c.symm.injective

theorem fold [Fintype J] [DecidableEq J]
    (h : CBudget ζ ((1 : Matrix J J ℂ) ⊗ₖ A) n a τ)
    (hp : 0 < Fintype.card J) (hn : n ≤ Fintype.card J * m) :
    CBudget ζ A m (a*Fintype.card J) τ := by
  obtain ⟨I,fi,di,f,p,u,v,q⟩ := h
  apply q.fold.budget
  · rw [Fintype.card_prod]; exact Nat.mul_pos p hp
  · rw [Fintype.card_prod]; exact Nat.mul_le_mul_right _ u
  · change f.len * 1 ≤ _
    exact Nat.mul_le_mul v hp
  · rw [Fintype.card_prod,mul_assoc]
    exact Nat.mul_le_mul_left _ hn
end CBudget
end
end
end Sharp.Abel

-- Sharp.CRate
namespace Sharp.Abel
open scoped Classical
open Finset
noncomputable section
open scoped Kronecker
variable {X Y I J : Type} {n m : ℕ}

variable {τ σ : ℕ}
variable {ζ : ℂ}

section
def CPrice (ζ : ℂ) {X : Type} [Fintype X] (A : Matrix X X ℂ) (p a τ : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (f : Flag I) (g : ℕ),
    0 < Fintype.card I ∧ Fintype.card I ≤ a ∧ f.len ≤ a ∧
    CFlagged ζ f A g τ ∧ g ≤ Fintype.card I * Fintype.card X * p
variable [Fintype X] {A B : Matrix X X ℂ} {a b : ℕ}

theorem CPrice.budget (h : CPrice ζ A n a τ) : CBudget ζ A (Fintype.card X * n) a τ := by
  obtain ⟨I,fi,di,f,g,p,u,v,q,hg⟩ := h
  exact q.budget p u v (by rwa [← mul_assoc])

theorem CBudget.price {m : ℕ} (h : CBudget ζ A m a τ) (hg : m ≤ Fintype.card X * n) :
    CPrice ζ A n a τ := by
  obtain ⟨I,fi,di,f,p,u,v,q⟩ := h
  exact ⟨I,fi,di,f,_,p,u,v,q,by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hg⟩

theorem CCircuit.price (h : CCircuit ζ A m τ) (hg : m ≤ Fintype.card X * n) :
    CPrice ζ A n 1 τ := h.budget_one.price hg

theorem CFlagged.price [Fintype I] [DecidableEq I] {f : Flag I} (h : CFlagged ζ f A m τ)
    (p : 0 < Fintype.card I) (u : Fintype.card I ≤ a) (v : f.len ≤ a)
    (hg : m ≤ Fintype.card I * Fintype.card X * n) : CPrice ζ A n a τ :=
  ⟨I,_,_,f,m,p,u,v,h,hg⟩

namespace CPrice

theorem mono (h : CPrice ζ A n a τ) (hg : n ≤ m) (ha : a ≤ b) : CPrice ζ A m b τ :=
  (h.budget.mono (Nat.mul_le_mul_left _ hg) ha).price le_rfl

theorem grow (h : CPrice ζ A n a τ) (le : τ ≤ σ) : CPrice ζ A n a σ :=
  (h.budget.grow le).price le_rfl

theorem of_eq (h : CPrice ζ A n a τ) (he : A = B) : CPrice ζ B n a τ := he ▸ h

theorem reindex [Fintype Y] (h : CPrice ζ A n a τ) (r c : X ≃ Y) :
    CPrice ζ (Matrix.reindex r c A) n a τ :=
  (h.budget.reindex r c).price (by rw [Fintype.card_congr r])

theorem fold [Fintype J] [DecidableEq J] (h : CPrice ζ ((1 : Matrix J J ℂ) ⊗ₖ A) n a τ)
    (hp : 0 < Fintype.card J) : CPrice ζ A n (a * Fintype.card J) τ :=
  (h.budget.fold hp (m := Fintype.card X * n) (by rw [Fintype.card_prod,mul_assoc])).price le_rfl
end CPrice
end

section
variable [Fintype I] [DecidableEq I] {f : Flag I}
  [Fintype X] {A B : Matrix X X ℂ}
variable {τ σ : ℕ}

theorem CFlagged.flat_iff {Y : Type} {A : Matrix Y X ℂ} :
    CFlagged ζ (Flag.flat I) A n τ ↔ CCircuit ζ ((1 : Matrix I I ℂ) ⊗ₖ A) n τ := by
  constructor
  · rintro ⟨M,h,p⟩
    apply p.of_eq
    ext ⟨i,y⟩ ⟨j,x⟩
    have e := congrArg (fun C : Matrix Y X ℂ => C y x) (h i j (le_refl 0))
    by_cases ij : i = j <;> simpa [Flag.change_apply,Flag.flat,Matrix.one_apply,
      ite_mul,mul_ite,ij] using e
  · exact fun h => ⟨_,Flag.Spec.copy _ _,h⟩

def CRate (ζ : ℂ) {I X : Type} [Fintype I] [DecidableEq I] [Fintype X]
    (f : Flag I) (A : Matrix X X ℂ) (n τ : ℕ) : Prop :=
  CFlagged ζ f A (Fintype.card I * Fintype.card X * n) τ

theorem CFlagged.rate (h : CFlagged ζ f A m τ) (le : m ≤ Fintype.card I * Fintype.card X * n) :
    CRate ζ f A n τ := h.mono le

theorem CCircuit.rate (h : CCircuit ζ A m τ) (f : Flag I) (le : m ≤ Fintype.card X * n) :
    CRate ζ f A n τ := (h.flag f).rate (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ le)

namespace CRate

theorem proof (h : CRate ζ f A n τ) : CFlagged ζ f A (Fintype.card I * Fintype.card X * n) τ := h

theorem price {b : ℕ} (h : CRate ζ f A n τ) (p : 0 < Fintype.card I)
    (u : Fintype.card I ≤ b) (v : f.len ≤ b) : CPrice ζ A n b τ :=
  h.proof.price p u v le_rfl

theorem mono (h : CRate ζ f A n τ) (hg : n ≤ m) : CRate ζ f A m τ := h.proof.rate (Nat.mul_le_mul_left _ hg)

theorem grow (h : CRate ζ f A n τ) (le : τ ≤ σ) : CRate ζ f A n σ := h.proof.grow le

theorem of_eq (h : CRate ζ f A n τ) (he : A = B) : CRate ζ f B n τ := he ▸ h

theorem mul (h : CRate ζ f A n τ) (k : CRate ζ f B m σ) : CRate ζ f (A*B) (n+m) (τ+σ) :=
  (h.proof.mul k.proof).rate (by rw [mul_add])

theorem add (h : CRate ζ f A n τ) (k : CRate ζ f B m σ) : CRate ζ f (A+B) (n+m+1) (τ+σ) :=
  (h.proof.add k.proof).rate (by rw [mul_add,mul_add,mul_one])

theorem smul (h : CRate ζ f A n τ) {r : ℂ} (w : CWeak ζ σ r) : CRate ζ f (r • A) n (τ+σ) := h.proof.smul w

theorem neg (h : CRate ζ f A n τ) : CRate ζ f (-A) n τ := h.proof.neg

theorem sub (h : CRate ζ f A n τ) (k : CRate ζ f B m σ) : CRate ζ f (A-B) (n+m+1) (τ+σ) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem reindex [Fintype Y] (h : CRate ζ f A n τ) (r c : X ≃ Y) :
    CRate ζ f (Matrix.reindex r c A) n τ :=
  (h.proof.reindex r c).rate (by rw [Fintype.card_congr r])

theorem copies (h : CRate ζ f A n τ) (J : Type) [Fintype J] [DecidableEq J] :
    CRate ζ f ((1 : Matrix J J ℂ) ⊗ₖ A) n τ :=
  (h.proof.copies J).rate (by rw [Fintype.card_prod]; exact le_of_eq (by ring))

theorem copyRight (h : CRate ζ f A n τ) (J : Type) [Fintype J] [DecidableEq J] :
    CRate ζ f (A ⊗ₖ (1 : Matrix J J ℂ)) n τ :=
  (h.proof.copyRight J).rate (by rw [Fintype.card_prod]; exact le_of_eq (by ring))

theorem fold [Fintype J] [DecidableEq J] (h : CRate ζ f ((1 : Matrix J J ℂ) ⊗ₖ A) n τ) :
    CRate ζ (f.prod (Flag.flat J)) A n τ :=
  h.proof.fold.rate (by simp only [Fintype.card_prod,mul_assoc,le_refl])

theorem extract [Fintype J] [DecidableEq J] [Fintype Y] {B : Matrix Y Y ℂ}
    (h : CRate ζ f B n τ) (r c : J × X → Y) (hc : Function.Injective c)
    (he : B.submatrix r c = (1 : Matrix J J ℂ) ⊗ₖ A)
    (hu : Fintype.card Y ≤ m * Fintype.card J * Fintype.card X) :
    CRate ζ (f.prod (Flag.flat J)) A (m*n) τ := by
  apply fold
  apply ((h.proof.submatrix r c hc).of_eq he).rate
  rw [Fintype.card_prod]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu)).trans (le_of_eq (by ring))

theorem one [DecidableEq X] (f : Flag I) : CRate ζ f (1 : Matrix X X ℂ) 0 0 :=
  CCircuit.one.rate _ (by simp)

theorem cheap (f : Flag I) (w : CBound ζ A τ) (h : ∀ i j k, A i j ≠ 0 → A i k ≠ 0 → j = k) : CRate ζ f A 0 τ :=
  (CCircuit.cheap w h).rate _ (by simp)

theorem diagonal [DecidableEq X] (f : Flag I) {v : X → ℂ} (w : ∀ i, CWeak ζ τ (v i)) : CRate ζ f (Matrix.diagonal v) 0 τ :=
  (CCircuit.diagonal w).rate _ (by simp)
end CRate
end
end
end Sharp.Abel
