import Submission.Sharp.DigitTray

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

/-! # Walsh characters on an arbitrary finite set of bit positions -/
namespace Sharp
open Finset
noncomputable section

variable {I J : Type} {n : ℕ}

namespace Walsh
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

abbrev Bits (I : Type) := I → ZMod 2

def pair (x y : ZMod 2) : ℚ := if x ≠ 0 ∧ y ≠ 0 then -1 else 1

def base : Matrix (ZMod 2) (ZMod 2) ℚ := Matrix.of pair

def H (I : Type) [Fintype I] : Matrix (Bits I) (Bits I) ℚ := tensor fun _ => base
omit [DecidableEq I] in
theorem H_apply (x y : Bits I) : H I x y = ∏ i, pair (x i) (y i) := rfl

theorem card (I : Type) [Fintype I] [DecidableEq I] : Fintype.card (Bits I) = 2^Fintype.card I := by
  rw [Fintype.card_fun,ZMod.card]

theorem cases_bit (x : ZMod 2) : x=0 ∨ x=1 := by
  by_cases h : x=0
  · exact .inl h
  · exact .inr (Binary.dichotomy x h)

theorem pair_add (x y z : ZMod 2) : pair (x+y) z = pair x z * pair y z := by
  rcases cases_bit x with rfl|rfl <;> rcases cases_bit y with rfl|rfl <;>
    rcases cases_bit z with rfl|rfl <;> norm_num [pair,CharTwo.add_self_eq_zero]
  decide

theorem pair_comm (x y : ZMod 2) : pair x y = pair y x := by simp [pair,and_comm]

theorem base_square : base * base = (2:ℚ) • (1 : Matrix (ZMod 2) (ZMod 2) ℚ) := by
  ext x y
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  have e : (∑ z : ZMod 2, base x z * base z y) =
      pair x 0 * pair 0 y + pair x 1 * pair 1 y := by
    exact Fin.sum_univ_two (fun z => base x z * base z y)
  rw [e]
  rcases cases_bit x with rfl|rfl <;> rcases cases_bit y with rfl|rfl <;> norm_num [pair]
omit [DecidableEq I] in
theorem symm (x y : Bits I) : H I x y = H I y x := by
  simp only [H_apply]
  exact prod_congr rfl fun _ _ => pair_comm ..
omit [DecidableEq I] in
theorem add (x y z : Bits I) : H I (x+y) z = H I x z * H I y z := by
  simp [H_apply,pair_add,prod_mul_distrib]
omit [DecidableEq I] in
theorem add_right (x y z : Bits I) : H I x (y+z) = H I x y * H I x z := by
  rw [symm,add,symm y,symm z]
omit [DecidableEq I] in
@[simp] theorem zero_left (x : Bits I) : H I 0 x = 1 := by simp [H_apply,pair]
omit [DecidableEq I] in
@[simp] theorem zero_right (x : Bits I) : H I x 0 = 1 := by rw [symm,zero_left]
omit [Fintype I] [DecidableEq I] in
theorem cancel (x : Bits I) : x+x = 0 := by
  funext i; exact CharTwo.add_self_eq_zero _
omit [DecidableEq I] in
@[simp] theorem same (x y : Bits I) : H I x y * H I x y = 1 := by
  rw [← add,cancel,zero_left]

theorem square (I : Type) [Fintype I] [DecidableEq I] :
    H I * H I = ((2:ℚ)^Fintype.card I) • (1 : Matrix (Bits I) (Bits I) ℚ) := by
  rw [H,tensor_mul]
  simp_rw [base_square]
  rw [tensor_smul,tensor_one,prod_const,card_univ]

theorem orthogonal (x y : Bits I) :
    ∑ z, H I x z * H I z y = if x = y then (2:ℚ)^Fintype.card I else 0 := by
  rw [← Matrix.mul_apply,square,Matrix.smul_apply,Matrix.one_apply]
  simp [mul_ite]

def maskEquiv (n : ℕ) : Cube n ≃ Finset (Fin n) where
  toFun := Binary.mask
  invFun s i := if i ∈ s then 1 else 0
  left_inv := by
    intro x
    ext i
    by_cases h : x i = 0
    · simp [h]
    · simp [Binary.dichotomy _ h]
  right_inv := by intro s;ext i;simp

theorem mask_eq (x y : Cube n) : H (Fin n) x y = walsh n (Binary.mask x) (Binary.mask y) := by
  rw [H_apply]
  simp only [pair,← prod_filter]
  have e : (univ.filter fun i => x i ≠ 0 ∧ y i ≠ 0) = Binary.mask x ∩ Binary.mask y := by
    ext
    simp
  rw [e,prod_const]
  rfl

theorem mask_reindex (n : ℕ) :
    H (Fin n) = Matrix.reindex (maskEquiv n).symm (maskEquiv n).symm (walsh n) := by
  ext; exact mask_eq ..
omit [DecidableEq I] [DecidableEq J] in
theorem relabel (e : I ≃ J) :
    Matrix.reindex (e.arrowCongr (Equiv.refl _)) (e.arrowCongr (Equiv.refl _)) (H I) = H J := by
  ext x y
  simp only [Matrix.reindex_apply,Matrix.submatrix_apply,H_apply]
  exact e.prod_comp fun j => pair (x j) (y j)
end Walsh
end
end Sharp

/-! # One simultaneous translation and modulation of two cells -/
namespace Sharp
open Finset
noncomputable section

variable {Y I : Type}

namespace Cell
open Walsh Binary
variable {b : ℕ} [Fintype Y] [DecidableEq Y] {u v w : Y}

abbrev Row (Y : Type) (b : ℕ) := Y → Cube b

def toggle (u v : Y) (y : Cube b) (z : Row Y b) : Row Y b :=
  fun a => if a = u ∨ a = v then z a + y else z a
omit [Fintype Y] in
@[simp] theorem toggle_twice (u v : Y) (y : Cube b) (z : Row Y b) :
    toggle u v y (toggle u v y z) = z := by
  funext i
  unfold toggle
  split <;> simp [cancel_right]
omit [Fintype Y] in
theorem toggle_one (u v : Y) (y : Cube b) (z : Row Y b) :
    toggle u v y z u = z u + y := by simp [toggle]
omit [Fintype Y] in
theorem toggle_two (u v : Y) (y : Cube b) (z : Row Y b) :
    toggle u v y z v = z v + y := by simp [toggle]
omit [Fintype Y] in
theorem toggle_sum (u v : Y) (y : Cube b) (z : Row Y b) :
    toggle u v y z u + toggle u v y z v = z u + z v := by
  rw [toggle_one,toggle_two,add_add_add_comm,Binary.cancel,add_zero]
omit [Fintype Y] in
theorem toggle_three (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (y : Cube b) (z : Row Y b) :
    toggle u v y (toggle u w y z) = toggle v w y z := by
  funext i
  by_cases cu : i = u
  · subst i; simp [toggle,uv,uw,cancel_right]
  by_cases cv : i = v
  · subst i; simp [toggle,cu,vw]
  simp [toggle,cu,cv]

def D (u v : Y) (x y : Cube b) : Matrix (Row Y b) (Row Y b) ℚ :=
  Matrix.of fun a z => if a = toggle u v y z then H (Fin b) x (z u+z v) else 0

theorem D_apply (u v : Y) (x y : Cube b) (a z : Row Y b) :
    D u v x y a z = if a = toggle u v y z then H (Fin b) x (z u+z v) else 0 := rfl

theorem D_symm (u v : Y) (x y : Cube b) : (D u v x y).transpose = D u v x y := by
  ext a z
  by_cases e : a = toggle u v y z
  · subst a; simp [D_apply,toggle_sum]
  have zne : z ≠ toggle u v y a := by intro h; rw [h,toggle_twice] at e;exact e rfl
  simp [D_apply,zne,e]

theorem mul_D (A : Matrix I (Row Y b) ℚ) (u v : Y) (x y : Cube b)
    (i : I) (z : Row Y b) :
    (A * D u v x y) i z = A i (toggle u v y z) * H (Fin b) x (z u+z v) := by
  simp [Matrix.mul_apply,D_apply,mul_ite]

theorem D_mul (A : Matrix (Row Y b) I ℚ) (u v : Y) (x y : Cube b)
    (z : Row Y b) (i : I) :
    (D u v x y * A) z i = H (Fin b) x (z u+z v) * A (toggle u v y z) i := by
  rw [← D_symm u v x y]
  simp [Matrix.mul_apply,D_apply,ite_mul]

theorem D_square (u v : Y) (x y : Cube b) : D u v x y * D u v x y = 1 := by
  ext a z
  rw [mul_D,D_apply,toggle_twice,toggle_sum,ite_mul,Matrix.one_apply]
  simp

theorem D_pair (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) (x y : Cube b) :
    D u v x y * D u w x y = H (Fin b) x y • D v w x y := by
  ext a z
  rw [mul_D,D_apply,toggle_three uv uw vw,Matrix.smul_apply,D_apply,smul_eq_mul,
    ite_mul,mul_ite,zero_mul,mul_zero,toggle_one]
  split
  swap; · rfl
  rw [← Walsh.add_right,← Walsh.add_right]
  have p : toggle u w y z v = z v := by simp [toggle,uv.symm,vw]
  rw [p]
  congr 1
  calc
    _ = (z u + z u) + (y + (z v+z w)) := by ac_rfl
    _ = _ := by rw [Binary.cancel,zero_add]
end Cell
end
end Sharp

/-! # A common cell change of basis for each type of move -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {Y : Type}

namespace Cell
open Walsh Binary
variable {b : ℕ} [Fintype Y] [DecidableEq Y] {u v w : Y}

abbrev Side (v : Y) (b : ℕ) := {i : Y // i ≠ v} → Cube b

def side (u v : Y) (z : Row Y b) : Side v b :=
  fun i => if i.val = u then z i.val + z v else z i.val

def split (u v : Y) (b : ℕ) : Row Y b ≃ Cube b × Side v b where
  toFun z := (z v,side u v z)
  invFun s i := if h : i = v then s.1 else
    if i = u then s.2 ⟨i,h⟩ + s.1 else s.2 ⟨i,h⟩
  left_inv := by
    intro z
    funext i
    by_cases e : i = v
    · subst i; simp
    by_cases p : i = u
    · subst i; simp [side,e,Binary.cancel_right]
    · simp [side,p,e]
  right_inv := by
    rintro ⟨a,r⟩
    apply Prod.ext
    · simp
    · funext i
      rcases i with ⟨i,h⟩
      by_cases p : i = u
      · subst i; simp [side,h,Binary.cancel_right]
      · simp [side,p,h]
omit [Fintype Y] in
theorem sum_eq (h : u ≠ v) {z w : Row Y b} (e : side u v z = side u v w) :
    z u + z v = w u + w v := by simpa [side] using congrFun e ⟨u,h⟩
omit [Fintype Y] in
theorem side_toggle (u v : Y) (y : Cube b) (z : Row Y b) :
    side u v (toggle u v y z) = side u v z := by
  funext i
  by_cases e : i.val = u
  · simp [side,e,toggle_sum]
  · simp [side,e,toggle,i.property]

def W (u v : Y) (b : ℕ) : Matrix (Row Y b) (Row Y b) ℚ :=
  Matrix.of fun z w => if side u v z = side u v w then H (Fin b) (z v) (w v) else 0

theorem W_apply (u v : Y) (z w : Row Y b) :
    W u v b z w = if side u v z = side u v w then H (Fin b) (z v) (w v) else 0 := rfl

theorem W_eq (u v : Y) (b : ℕ) :
    W u v b = (H (Fin b) ⊗ₖ (1 : Matrix (Side v b) (Side v b) ℚ)).submatrix
      (split u v b) (split u v b) := by
  ext z w
  simp [split,W_apply,Matrix.one_apply,mul_ite]

theorem W_square (u v : Y) (b : ℕ) :
    W u v b * W u v b = ((2:ℚ)^b) • (1 : Matrix (Row Y b) (Row Y b) ℚ) := by
  rw [W_eq,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul,Walsh.square,
    Fintype.card_fin,mul_one,Matrix.smul_kronecker,Matrix.one_kronecker_one]
  ext z w
  simp [Matrix.one_apply,(split u v b).injective.eq_iff]

def color (u v : Y) (x y : Cube b) (z : Row Y b) :=
  H (Fin b) x (z u+z v) * H (Fin b) y (z v)

theorem change (h : u ≠ v) (x y : Cube b) :
    D u v x y * W u v b = W u v b * Matrix.diagonal (color u v x y) := by
  ext z a
  rw [D_mul,Matrix.mul_diagonal,W_apply,W_apply,side_toggle,toggle_two,Walsh.add]
  by_cases e : side u v z = side u v a
  · rw [ite_eq_left e,ite_eq_left e,color,sum_eq h e]
    ring
  · simp [e]
end Cell
end
end Sharp

/-! # One cell transform, simultaneously on every physical row -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {Y I : Type}

namespace Cell
open Walsh Binary
variable {b : ℕ} [Fintype Y] [DecidableEq Y] {u v w : Y}
variable [Fintype I] [DecidableEq I]

def splitAll (u v : Y) (b : ℕ) (I : Type) :
    (I → Row Y b) ≃ Bits (I × Fin b) × (I → Side v b) :=
  ((Equiv.refl I).arrowCongr (split u v b)).trans
    ((Equiv.arrowProdEquivProdArrow I (fun _ => Cube b) (fun _ => Side v b)).trans
      ((Equiv.curry I (Fin b) (ZMod 2)).symm.prodCongr (Equiv.refl _)))

def common (u v : Y) (b : ℕ) (I : Type) [Fintype I] :
    Matrix (I → Row Y b) (I → Row Y b) ℚ :=
  tensor (fun _ : I => W u v b)
omit [DecidableEq I] in
theorem common_eq (u v : Y) (b : ℕ) :
    common u v b I =
      (H (I × Fin b) ⊗ₖ (1 : Matrix (I → Side v b) (I → Side v b) ℚ)).submatrix
        (splitAll u v b I) (splitAll u v b I) := by
  ext z w
  simp only [common,tensor_apply,W_apply,prod_ite_zero,Matrix.submatrix_apply]
  change _ = H (I × Fin b) (fun i => z i.1 v i.2) (fun i => w i.1 v i.2) *
    (1 : Matrix (I → Side v b) (I → Side v b) ℚ)
      (fun i => side u v (z i)) (fun i => side u v (w i))
  simp [Matrix.one_apply,mul_ite,funext_iff,H_apply,Fintype.prod_prod_type]

theorem common_square (u v : Y) (b : ℕ) :
    common u v b I * common u v b I = ((2:ℚ)^(Fintype.card I*b)) • 1 := by
  rw [common,tensor_mul]
  simp_rw [W_square]
  rw [tensor_smul,tensor_one,prod_const,card_univ,← pow_mul,mul_comm b]
end Cell
end
end Sharp

/-! # Operators preserving private frequencies -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y Z I J : Type}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable [Fintype X] [DecidableEq X]

structure Spectrum (X : Type) [Fintype X] [DecidableEq X] where
  U : Matrix X X ℚ
  V : Matrix X X ℚ
  uv : U * V = 1
  vu : V * U = 1

namespace Spectrum
variable (S : Spectrum X)

def scalar (v : X → ℚ) : Matrix X X ℚ := S.V * Matrix.diagonal v * S.U

def Phase (v : X → ℚ) : Prop := Sparse (S.scalar v) 1

def lift (A : X → Matrix Y Z ℚ) : Matrix (Y × X) (Z × X) ℚ :=
  Matrix.of fun y z => S.scalar (fun i => A i y.1 z.1) y.2 z.2

theorem scalar_apply (v : X → ℚ) (x y : X) :
    S.scalar v x y = ∑ i, (S.V x i * v i) * S.U i y := by
  rw [scalar,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal]

theorem scalar_smul (c : ℚ) (v : X → ℚ) :
    S.scalar (fun i => c * v i) = c • S.scalar v := by
  ext x y
  rw [scalar_apply,Matrix.smul_apply,smul_eq_mul,scalar_apply,mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem scalar_const (c : ℚ) : S.scalar (fun _ => c) = c • (1 : Matrix X X ℚ) := by
  have a : S.scalar (fun _ => 1) = (1 : Matrix X X ℚ) := by
    change S.V * (1 : Matrix X X ℚ) * S.U = _
    rw [mul_one,S.vu]
  simpa only [a,mul_one] using S.scalar_smul c (fun _ => 1)

@[simp] theorem scalar_one : S.scalar (fun _ => 1) = 1 := by rw [scalar_const,one_smul]
@[simp] theorem scalar_zero : S.scalar (fun _ => 0) = 0 := by rw [scalar_const,zero_smul]

theorem scalar_mul (v w : X → ℚ) : S.scalar (fun i => v i * w i) = S.scalar v * S.scalar w := by
  unfold scalar
  rw [← Matrix.diagonal_mul_diagonal]
  simp only [mul_assoc]
  rw [← mul_assoc S.U S.V,S.uv,one_mul]

theorem scalar_sum [Fintype I] (v : I → X → ℚ) :
    S.scalar (fun i => ∑ j, v j i) = ∑ j, S.scalar (v j) := by
  ext x y
  simp only [scalar_apply,mul_sum,sum_mul,Matrix.sum_apply]
  rw [sum_comm]

@[simp] theorem lift_apply (A : X → Matrix Y Z ℚ) (y : Y) (z : Z) (x w : X) :
    S.lift A (y,x) (z,w) = S.scalar (fun i => A i y z) x w := rfl

theorem lift_const (A : Matrix Y Z ℚ) : S.lift (fun _ => A) = A ⊗ₖ (1 : Matrix X X ℚ) := by
  ext ⟨y,x⟩ ⟨z,w⟩
  rw [lift_apply,scalar_const]
  rfl

theorem lift_scaled (A : Matrix Y Z ℚ) (v : X → ℚ) :
    S.lift (fun i => v i • A) = A ⊗ₖ S.scalar v := by
  ext ⟨y,x⟩ ⟨z,w⟩
  simp only [lift_apply,Matrix.smul_apply,smul_eq_mul,mul_comm _ (A y z),scalar_smul]
  rfl

theorem lift_sum [Fintype I] (A : I → X → Matrix Y Z ℚ) :
    S.lift (fun i => ∑ j, A j i) = ∑ j, S.lift (A j) := by
  ext ⟨y,x⟩ ⟨z,w⟩
  simp only [lift_apply,Matrix.sum_apply]
  rw [S.scalar_sum (fun j i => A j i y z),Matrix.sum_apply]

theorem lift_mul [Fintype J] (A : X → Matrix Y J ℚ) (B : X → Matrix J Z ℚ) :
    S.lift (fun i => A i * B i) = S.lift A * S.lift B := by
  ext ⟨y,x⟩ ⟨z,w⟩
  rw [lift_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.mul_apply,lift_apply]
  rw [S.scalar_sum (fun j i => A i y j * B i j z),Matrix.sum_apply]
  apply sum_congr rfl
  intro j _
  rw [S.scalar_mul (fun i => A i y j) (fun i => B i j z),Matrix.mul_apply]

theorem lift_one [DecidableEq Y] : S.lift (fun _ => (1 : Matrix Y Y ℚ)) = 1 := by
  rw [S.lift_const,Matrix.one_kronecker_one]

theorem lift_comm [Fintype Y] (A B : X → Matrix Y Y ℚ) (h : ∀ i, Commute (A i) (B i)) :
    Commute (S.lift A) (S.lift B) := by
  change _ * _ = _ * _
  rw [← S.lift_mul,← S.lift_mul]
  congr 1
  exact funext fun i => (h i).eq
end Spectrum
end
end Sharp

/-! # Recognizing sparse maps after restoring the data coordinates -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y Z I J : Type} {l : ℕ}

variable [Fintype X] [DecidableEq X]

namespace Spectrum
variable {S : Spectrum X} {v w : X → ℚ}
  {A : X → Matrix Y Z ℚ}

theorem Phase.const (S : Spectrum X) (c : ℚ) : S.Phase (fun _ => c) := by
  rw [Phase,scalar_const]
  constructor
  · apply width.of_single
    intro x y z a b
    simp [Matrix.one_apply] at a b
    exact a.1.symm.trans b.1
  · change width (c • (1 : Matrix X X ℚ)).transpose 1
    apply width.of_single
    intro x y z a b
    simp [Matrix.one_apply] at a b
    exact a.1.trans b.1.symm

theorem Phase.mul (h : S.Phase v) (g : S.Phase w) : S.Phase (fun i => v i * w i) := by
  rw [Phase,scalar_mul]
  exact Sparse.mul h g

theorem Phase.prod (s : Finset I) (u : I → X → ℚ) (h : ∀ i ∈ s, S.Phase (u i)) :
    S.Phase (fun x => ∏ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .const _ _
  | @insert i s ne ih =>
    simp only [prod_insert ne]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

structure Pattern (S : Spectrum X) (A : X → Matrix Y Z ℚ) : Prop where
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

theorem Pattern.const (S : Spectrum X) (M : Matrix Y Z ℚ) (h : Sparse M 1) :
    S.Pattern (fun _ => M) :=
  ⟨fun _ _ => .const _ _,fun _ _ _ _ _ => h.rows.single _ _ _,fun _ _ _ _ _ => h.cols.single _ _ _⟩
omit [Fintype Y] [Fintype Z] in
theorem Pattern.kron {B : X → Matrix I J ℚ} (h : S.Pattern A) (g : S.Pattern B) :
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
theorem Pattern.tensor [Fintype I] {M : I → X → Matrix Y Z ℚ} (h : ∀ i, S.Pattern (M i)) :
    S.Pattern (fun x => Sharp.tensor fun i => M i x) := by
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
end Sharp

/-! # Off-diagonal digit moves and the local erasure identity -/
namespace Sharp
open Finset
noncomputable section

variable {X Y : Type}

namespace Cell
open Walsh Binary
variable {b : ℕ} [Fintype Y] [DecidableEq Y] {u v w : Y}

def tick (u v : Y) (x y : Cube b) : Matrix (Row Y b) (Row Y b) ℚ :=
  if u = v then 1 else D u v x y

def hue (u v : Y) (x y : Cube b) (z : Row Y b) : ℚ :=
  if u = v then 1 else color u v x y z

theorem diagonalize (u v : Y) (x y : Cube b) :
    tick u v x y * W u v b = W u v b * Matrix.diagonal (hue u v x y) := by
  by_cases e : u = v
  · have h : Matrix.diagonal (hue u v x y) = 1 := by
      ext a c
      simp [hue,e,Matrix.diagonal_apply,Matrix.one_apply]
    rw [h,tick,ite_eq_left e,one_mul,mul_one]
  · have h : hue u v x y = color u v x y := by ext; simp [hue,e]
    rw [h,tick,ite_eq_right e,change e]

abbrev Bank (Y : Type) (b : ℕ) := Row (Option Y) b
abbrev Point (Y : Type) (b : ℕ) := Y × Bank Y b

def cap (u : Y) (x y : Cube b) : Matrix (Bank Y b) (Bank Y b) ℚ :=
  tick none (some u) x y

def stepWeight (u v : Y) : ℚ := if u = v then 0 else -1

def C (Y : Type) [Fintype Y] [DecidableEq Y] (x y : Cube b) :
    Matrix (Point Y b) (Point Y b) ℚ :=
  Matrix.of fun a z => stepWeight a.1 z.1 * tick (some a.1) (some z.1) x y a.2 z.2

def B (Y : Type) [Fintype Y] [DecidableEq Y] (x y : Cube b) :
    Matrix (Point Y b) (Point Y b) ℚ :=
  Matrix.of fun a z => (cap a.1 x y * cap z.1 x y) a.2 z.2

@[simp] theorem cap_eq (u : Y) (x y : Cube b) : cap u x y = D none (some u) x y := by
  simp [cap,tick]

theorem identity (Y : Type) [Fintype Y] [DecidableEq Y] (x y : Cube b) :
    C Y x y = H (Fin b) x y • (1 - B Y x y) := by
  ext ⟨u,z⟩ ⟨v,w⟩
  by_cases uv : u = v
  · subst v
    simp [C,B,stepWeight,Matrix.one_apply,D_square]
  · have ne : (some u : Option Y) ≠ some v := fun h => uv (Option.some.inj h)
    have hl := D_pair (u:=none) (v:=some u) (w:=some v) (by simp) (by simp) ne x y
    simp [C,B,stepWeight,tick,uv,hl,← mul_assoc]
omit [Fintype Y] in
theorem phase [Fintype X] [DecidableEq X] {S : Spectrum X} {x y : X → Cube b}
    (px : ∀ z, S.Phase (fun i => H (Fin b) (x i) z))
    (py : ∀ z, S.Phase (fun i => H (Fin b) (y i) z)) (u v : Y) (z : Row Y b) :
    S.Phase (fun i => hue u v (x i) (y i) z) := by
  by_cases e : u = v
  · simp only [hue,e,ite_true];exact .const _ _
  · simp only [hue,ite_eq_right e,color]; exact (px _).mul (py _)
end Cell
end
end Sharp

/-! # The one-word expansion for a private chirp -/
namespace Sharp
open Finset
noncomputable section

variable {Y I : Type}

namespace Digit
variable [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
open Majority Cell Binary
variable {h q b : ℕ}

abbrev Pool (I Y : Type) (b : ℕ) := Space I Y (Bank Y b)

def sign (x y : ℕ → Cube b) (a : ℕ) := Walsh.H (Fin b) (x a) (y a)
def chirp (q : ℕ) (x y : ℕ → Cube b) := ∏ a ∈ range q, sign x y a

theorem signs (x y : ℕ → Cube b) (a : ℕ) :
    sign x y a = 1 ∨ sign x y a = -1 := by
  have p : sign x y a * sign x y a = 1 := Walsh.same _ _
  have t : (sign x y a -1)*(sign x y a +1) = 0 := by
    rw [sub_mul,mul_add,p]; ring
  rcases mul_eq_zero.mp t with e | e
  · exact Or.inl (sub_eq_zero.mp e)
  · right; linarith

theorem put_one (i : I) : Sites.put i (1 : Matrix Y Y ℚ) = 1 := by
  rw [←tensor_point]
  simp [tensor_one]

theorem put_signed (i : I) (k : ℚ) (B : Matrix Y Y ℚ) :
    Sites.put i (k • (1-B)) = k • (1-Sites.put i B) := by
  conv_rhs => rw [← put_one (Y:=Y) i]
  ext x y
  simp only [Sites.put_apply,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul]
  split <;> simp

def main (t : Placement I h) (Y : Type) [Fintype Y] [DecidableEq Y]
    (x y : ℕ → Cube b) := atRow t fun a => C Y (x a) (y a)
def erase (t : Placement I h) (Y : Type) [Fintype Y] [DecidableEq Y]
    (x y : ℕ → Cube b) := atRow t fun a => B Y (x a) (y a)

theorem main_eq (t : Placement I h) (Y : Type) [Fintype Y] [DecidableEq Y]
    (x y : ℕ → Cube b) :
    main t Y x y = signed (sign x y) (erase t Y x y) := by
  funext z
  ext u v
  simp only [main,erase,atRow,signed,Cell.identity,put_signed,sign,
    Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.smul_apply,Matrix.sub_apply,
    Matrix.one_apply,Equiv.apply_eq_iff_eq]

theorem local_chirp (t : Placement I h) (Y : Type) [Fintype Y] [DecidableEq Y]
    (q : ℕ) (x y : ℕ → Cube b) :
    (good h q).val (main t Y x y) - (chirp q x y) • (bad h q).val (erase t Y x y) =
    (chirp q x y) • (1 : Matrix (Pool I Y b) (Pool I Y b) ℚ) := by
  rw [main_eq,Majority.identity h q _ (signs _ _),smul_add,chirp,add_sub_cancel_right]
end Digit
end
end Sharp

/-! # Decomposing a term into digit and cell operations -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {Y I : Type}

namespace Digit
variable [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
open Majority Cell Binary
variable {h b : ℕ}
variable {A : Finset I} {w : Record} {t : Placement I h}

abbrev Kind (Y : Type) := Option Y × Option Y

def plan (a d : Cut A Y) (i : I) : Kind Y :=
  if hi : i ∈ A then (some (a ⟨i,hi⟩),some (d ⟨i,hi⟩)) else (none,none)

def single (a : Cut A Y) (i : I) : Kind Y :=
  if hi : i ∈ A then (none,some (a ⟨i,hi⟩)) else (none,none)

def movement (k : I → Kind Y) (col : I → ℕ) (x y : ℕ → Cube b) (i : I) :=
  tick (k i).1 (k i).2 (x (col i)) (y (col i))

def moves (k : I → Kind Y) (col : I → ℕ) (x y : ℕ → Cube b) :=
  tensor (movement k col x y)

def coeff (a d : Cut A Y) (i : I) : ℚ :=
  if hi : i ∈ A then stepWeight (a ⟨i,hi⟩) (d ⟨i,hi⟩) else 1

def gain (a d : Cut A Y) := ∏ i, coeff a d i

theorem main_read (p : t.Fits w) {col : I → ℕ} (hc : ∀ z ∈ w, col (t.row z.1) = z.2)
    (Y : Type) [Fintype Y] [DecidableEq Y] (x y : ℕ → Cube b) :
    Majority.read w (main t Y x y) =
    ∑ a : Cut (t.sites w) Y, ∑ d : Cut (t.sites w) Y,
       part a d ⊗ₖ (gain a d • moves (plan a d) col x y) := by
  rw [main,read_tray p hc]
  let G := fun i (u v : Y) => stepWeight u v • tick (some u) (some v) (x (col i)) (y (col i))
  refine (expand (t.sites w) G).trans ?_
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro d _
  rw [gain,moves,←tensor_smul]
  apply congrArg (Matrix.kronecker (part a d))
  apply congrArg tensor
  funext i
  by_cases hi : i ∈ t.sites w
  · simp only [slab,G,hi,dite_true,coeff,movement,plan]
  · simp [slab,hi,coeff,movement,plan,tick]

theorem erase_read (p : t.Fits w) {col : I → ℕ} (hc : ∀ z ∈ w, col (t.row z.1) = z.2)
    (Y : Type) [Fintype Y] [DecidableEq Y] (x y : ℕ → Cube b) :
    Majority.read w (erase t Y x y) =
    ∑ a : Cut (t.sites w) Y, ∑ d : Cut (t.sites w) Y,
       part a d ⊗ₖ (moves (single a) col x y * moves (single d) col x y) := by
  rw [erase,read_tray p hc]
  let G := fun i (u v : Y) => cap u (x (col i)) (y (col i)) * cap v (x (col i)) (y (col i))
  refine (expand (t.sites w) G).trans ?_
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro d _
  rw [moves,moves,tensor_mul]
  apply congrArg (Matrix.kronecker (part a d))
  apply congrArg tensor
  funext i
  by_cases hi : i ∈ t.sites w
  · simp only [slab,G,hi,dite_true,Cell.cap,movement,single]
  · simp [slab,hi,movement,single,tick]
end Digit
end
end Sharp

/-! # Packing the full erasure list into the original digits -/
namespace Sharp
open Finset
noncomputable section

variable {Y I J : Type}

namespace Digit
variable [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
open Majority Cell Binary
variable {h q : ℕ}
variable {A : Finset I} {t : Placement I h}
variable [Fintype J]

structure Packing (A : J → Finset I) (Y : Type) where
  embed : (Σ j, Live (A j) Y) ↪ (I → Y)

namespace Packing
variable {U : J → Finset I}

def slice (p : Packing U Y) (j : J) : Live (U j) Y ↪ (I → Y) :=
  (Function.Embedding.sigmaMk j).trans p.embed
omit [Fintype I] [Fintype J] [Fintype Y] [DecidableEq Y] in
omit [DecidableEq I] in
theorem distinct (p : Packing U Y) {j k : J} (ne : j ≠ k)
    (x : Live (U j) Y) (y : Live (U k) Y) :
    p.slice j x ≠ p.slice k y := fun e =>
  ne (congrArg Sigma.fst (p.embed.injective e))

theorem capacity (Y : Type) [Fintype Y] [DecidableEq Y]
    (size : Fintype.card Y = 2^32) (room : q ≤ Fintype.card I)
    (few : Fintype.card J ≤ 2^(14*q)) (many : ∀ j, q < 2*(U j).card) :
    Fintype.card (Σ j, Live (U j) Y) ≤ Fintype.card (I → Y) := by
  rw [Fintype.card_sigma,Fintype.card_fun,size,←pow_mul]
  have each (j : J) : Fintype.card (Live (U j) Y) ≤ 2^(32 * Fintype.card I - 14*q) := by
    rw [live_card,size,← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have := many j
    omega
  apply (sum_le_sum fun j _ => each j).trans
  rw [sum_const,card_univ,smul_eq_mul]
  apply (Nat.mul_le_mul_right _ few).trans
  rw [←pow_add,Nat.add_sub_of_le (by omega)]

theorem exists_pack (Y : Type) [Fintype Y] [DecidableEq Y]
    (size : Fintype.card Y = 2^32) (room : q ≤ Fintype.card I)
    (few : Fintype.card J ≤ 2^(14*q)) (many : ∀ j, q < 2*(U j).card) :
    Nonempty (Packing U Y) :=
  (Function.Embedding.nonempty_of_card_le (capacity Y size room few many)).map Packing.mk
end Packing
end Digit
end
end Sharp
