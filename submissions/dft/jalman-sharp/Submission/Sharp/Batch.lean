import Submission.Sharp.RowSubset
import Submission.Sharp.TaylorBound

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

/-! # Products of independent spectral changes -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X Y I : Type}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Fintype I] [DecidableEq I]
    {b : ℕ}

namespace Spectrum
variable (S : Spectrum X) (T : Spectrum Y)

def pair : Spectrum (X × Y) where
  U := S.U ⊗ₖ T.U
  V := S.V ⊗ₖ T.V
  uv := by rw [←Matrix.mul_kronecker_mul,S.uv,T.uv,Matrix.one_kronecker_one]
  vu := by rw [←Matrix.mul_kronecker_mul,S.vu,T.vu,Matrix.one_kronecker_one]

theorem pair_mul (v : X → ℚ) (w : Y → ℚ) :
    (S.pair T).scalar (fun i => v i.1 * w i.2) = S.scalar v ⊗ₖ T.scalar w := by
  have d : Matrix.diagonal (fun i : X × Y => v i.1 * w i.2) =
      Matrix.diagonal v ⊗ₖ Matrix.diagonal w := by
    ext ⟨x,y⟩ ⟨a,b⟩
    by_cases e : x=a <;> by_cases h : y=b <;> simp [e,h]
  simp only [scalar,d,pair,Matrix.mul_kronecker_mul]

theorem first (v : X → ℚ) (h : S.Phase v) : (S.pair T).Phase (fun i => v i.1) := by
  have g := S.pair_mul T v (fun _ => 1)
  simp only [mul_one,T.scalar_one] at g
  rw [Phase,g]
  exact Sparse.kron h Sparse.one

theorem second (w : Y → ℚ) (h : T.Phase w) : (S.pair T).Phase (fun i => w i.2) := by
  have g := S.pair_mul T (fun _ => 1) w
  simp only [one_mul,S.scalar_one] at g
  rw [Phase,g]
  exact Sparse.kron Sparse.one h

def rows (I : Type) [Fintype I] [DecidableEq I] : Spectrum (I → X) where
  U := tensor (fun _ : I => S.U)
  V := tensor (fun _ : I => S.V)
  uv := by rw [tensor_mul];simp [S.uv,tensor_one]
  vu := by rw [tensor_mul];simp [S.vu,tensor_one]

theorem across (v : I → X → ℚ) :
    (S.rows I).scalar (fun i => ∏ j, v j (i j)) = tensor (fun j => S.scalar (v j)) := by
  simp only [scalar,rows,← tensor_diagonal,tensor_mul]

theorem one_row (i : I) (v : X → ℚ) :
    (S.rows I).scalar (fun x => v (x i)) = Sites.put i (S.scalar v) := by
  rw [←tensor_point]
  let w := fun j : I => if j=i then v else (fun _ => (1:ℚ))
  have u : (fun x => v (x i)) = (fun x : I → X => ∏ j, w j (x j)) := by
    funext x
    rw [prod_eq_single_of_mem i (mem_univ _)]
    · simp [w]
    · intro j _ ne
      simp [w,ne]
  rw [u,S.across w]
  apply congrArg tensor
  funext j
  by_cases e : j=i <;> simp [w,e]

theorem row_phase (i : I) (v : X → ℚ) (h : S.Phase v) :
    (S.rows I).Phase (fun x => v (x i)) := by
  rw [Phase,S.one_row]
  exact Sparse.put h _
end Spectrum
end
end Sharp

/-! # Single-frequency multipliers in a Walsh basis -/
namespace Sharp
open Finset
noncomputable section

variable {I : Type}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
variable [Fintype I] [DecidableEq I] {b : ℕ}

namespace Walsh

def spec (I : Type) [Fintype I] [DecidableEq I] : Spectrum (Bits I) where
  U := H I
  V := ((2:ℚ)^Fintype.card I)⁻¹ • H I
  uv := by rw [Algebra.mul_smul_comm,square,inv_smul_smul₀ (by positivity)]
  vu := by rw [Algebra.smul_mul_assoc,square,inv_smul_smul₀ (by positivity)]

theorem translate (z x y : Bits I) :
    (spec I).scalar (fun a => H I a z) x y = if x+z=y then 1 else 0 := by
  rw [Spectrum.scalar_apply]
  simp only [spec,Matrix.smul_apply,smul_eq_mul]
  have eq (a : Bits I) :
      ((2:ℚ)^Fintype.card I)⁻¹ * H I x a * H I a z * H I a y =
      ((2:ℚ)^Fintype.card I)⁻¹ * (H I (x+z) a * H I a y) := by
    rw [add,symm z]
    ring
  simp_rw [eq]
  rw [←mul_sum,orthogonal]
  split <;> simp

theorem phase (z : Bits I) :
    (spec I).Phase (fun a => H I a z) := by
  constructor
  · apply width.of_single
    intro x y u a b
    simp [translate] at a b
    exact a.symm.trans b
  · apply width.of_single
    intro x y u a b
    change (spec I).scalar (fun a => H I a z) y x ≠ 0 at a
    change (spec I).scalar (fun a => H I a z) u x ≠ 0 at b
    simp [translate] at a b
    exact add_right_cancel (a.trans b.symm)

def twin (I : Type) [Fintype I] [DecidableEq I] := (spec I).pair (spec I)
abbrev Two (I : Type) := Bits I × Bits I

def mult (I : Type) [Fintype I] [DecidableEq I] :=
  (twin I).scalar (fun a => H I a.1 a.2)

theorem mult_apply (x y u v : Bits I) :
    mult I (x,y) (u,v) =
    ((2:ℚ)^Fintype.card I)⁻¹ * H I (x+u) (y+v) := by
  let c := (2:ℚ)^Fintype.card I
  rw [mult,Spectrum.scalar_apply,Fintype.sum_prod_type]
  have eq (a d : Bits I) :
      (twin I).V (x,y) (a,d) * H I a d * (twin I).U (a,d) (u,v) =
      (c⁻¹ * c⁻¹ * H I (x+u) a) * (H I a d * H I d (y+v)) := by
    simp only [twin,Spectrum.pair,spec,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,c]
    rw [add,add_right,symm u,symm y]
    ring
  simp_rw [eq,←mul_sum,orthogonal]
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  dsimp [c]
  field_simp

theorem mult_square : mult I * mult I = 1 := by
  unfold mult
  rw [←Spectrum.scalar_mul]
  simp only [same,Spectrum.scalar_one]
end Walsh
end
end Sharp

/-! # Exchanging a two-register chirp for one Walsh transform -/
namespace Sharp
open Finset
noncomputable section

variable {I : Type}

variable [Fintype I] [DecidableEq I]

namespace Walsh

def twist (I : Type) [Fintype I] [DecidableEq I] :=
  Matrix.diagonal fun u : Two I => H I u.1 u.2

def join (I : Type) : Two I ≃ Bits (I ⊕ I) :=
  (Equiv.sumArrowEquivProdArrow I I (ZMod 2)).symm

def switch (I : Type) : Two I ≃ Bits (I ⊕ I) :=
  (Equiv.prodComm _ _).trans (join I)

def crossed (I : Type) [Fintype I] :=
  (H (I ⊕ I)).submatrix (join I) (switch I)
omit [DecidableEq I] in
theorem cross_entry (x y u v : Bits I) :
    crossed I (x,y) (u,v) = H I x v * H I y u := by
  rw [crossed,Matrix.submatrix_apply,H_apply,Fintype.prod_sum_type]
  rfl

theorem twist_square : twist I * twist I = 1 := by
  rw [twist,Matrix.diagonal_mul_diagonal]
  simp only [same]
  rfl

theorem mul_cross : mult I =
    ((2:ℚ)^Fintype.card I)⁻¹ • (twist I * crossed I * twist I) := by
  ext ⟨x,y⟩ ⟨u,v⟩
  rw [mult_apply,Matrix.smul_apply,smul_eq_mul,twist,
    Matrix.mul_diagonal,Matrix.diagonal_mul,cross_entry,add,add_right,add_right,symm y]
  ring

theorem cross_mul : crossed I = (2:ℚ)^Fintype.card I • (twist I * mult I * twist I) := by
  rw [mul_cross,Algebra.mul_smul_comm,Algebra.smul_mul_assoc,
    smul_inv_smul₀ (by positivity)]
  rw [←mul_assoc,←mul_assoc,twist_square,one_mul,mul_assoc,twist_square,mul_one]
end Walsh
end
end Sharp

/-! # Fusing tensor powers of Walsh chirps into a wider chirp -/
namespace Sharp
open Finset
noncomputable section

variable {X I : Type}

variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I]

namespace RowBatch
open Marker Schedule

open Walsh

def fuse (I X : Type) : (I → Two X) ≃ Two (I × X) :=
  (Equiv.arrowProdEquivProdArrow I (fun _ => Bits X) (fun _ => Bits X)).trans
    ((Equiv.curry I X (ZMod 2)).symm.prodCongr (Equiv.curry I X (ZMod 2)).symm)

theorem fused (x y : I → Two X) :
    mult (I × X) (fuse I X x) (fuse I X y) =
    tensor (fun _ : I => mult X) x y := by
  rw [show fuse I X x = ((fuse I X x).1,(fuse I X x).2) from rfl,
    show fuse I X y = ((fuse I X y).1,(fuse I X y).2) from rfl,
    mult_apply,H_apply,Fintype.prod_prod_type,tensor_apply]
  have e (i : I) : mult X (x i) (y i) = ((2:ℚ)^Fintype.card X)⁻¹ *
      ∏ j, Walsh.pair ((x i).1 j + (y i).1 j) ((x i).2 j + (y i).2 j) :=
    mult_apply _ _ _ _
  simp_rw [e]
  rw [prod_mul_distrib,prod_const,card_univ,inv_pow,← pow_mul,Fintype.card_prod,
    Nat.mul_comm (Fintype.card X)]
  rfl

theorem packed (I X : Type) [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] :
    Matrix.reindex (fuse I X).symm (fuse I X).symm (mult (I × X)) =
    tensor (fun _ : I => mult X) := by
  ext x y
  exact fused x y
end RowBatch
end
end Sharp

/-! # Concatenating independent Walsh transforms with a shared auxiliary flag -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {I J : Type}

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

open Marker

namespace Walsh
theorem separate (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] :
    Matrix.reindex (Equiv.sumArrowEquivProdArrow I J (ZMod 2))
      (Equiv.sumArrowEquivProdArrow I J (ZMod 2)) (H (I ⊕ J)) = H I ⊗ₖ H J := by
  ext x y
  rw [Matrix.reindex_apply,Matrix.submatrix_apply,H_apply,Fintype.prod_sum_type]
  rfl
end Walsh
end
end Sharp
