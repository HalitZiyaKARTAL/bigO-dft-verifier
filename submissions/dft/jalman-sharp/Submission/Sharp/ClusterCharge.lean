import Submission.Sharp.RatePad

set_option autoImplicit false

set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-! # Anticommuting signed permutations on binary controls -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster

variable {n : ℕ}

def gammaPerm (i : Fin n) : Equiv.Perm (Cube n) := Equiv.addRight (bit i)

def signBit (x : ZMod 2) : ℚ := if x=0 then 1 else -1

theorem signBit_add (x y : ZMod 2) : signBit (x+y) = signBit x * signBit y := by
  by_cases p : x=0
  · simp [signBit,p]
  by_cases q : y=0
  · simp [signBit,q]
  rw [Binary.dichotomy x p,Binary.dichotomy y q,CharTwo.add_self_eq_zero]
  simp [signBit]

def gammaSign (i : Fin n) (x : Cube n) : ℚ :=
  ∏ j ∈ Iio i, signBit (x j)

def gamma (i : Fin n) := signed (gammaPerm i) (gammaSign i)

theorem gammaSign_add (i : Fin n) (x y : Cube n) :
    gammaSign i (x+y) = gammaSign i x * gammaSign i y := by
  simp [gammaSign,signBit_add,prod_mul_distrib]

theorem gammaSign_square (i : Fin n) (x : Cube n) : gammaSign i x * gammaSign i x = 1 := by
  rw [← gammaSign_add,Binary.cancel]
  simp [gammaSign,signBit]

theorem gammaSign_unit (i : Fin n) (x : Cube n) :
    gammaSign i x = 1 ∨ gammaSign i x = -1 := by
  have u : (gammaSign i x - 1) * (gammaSign i x + 1) = 0 := by
    nlinarith [gammaSign_square i x]
  rcases mul_eq_zero.mp u with h|h
  · exact .inl (sub_eq_zero.mp h)
  · exact .inr (eq_neg_of_add_eq_zero_left h)

theorem gammaSign_bit (i j : Fin n) :
    gammaSign i (bit j) = if j < i then -1 else 1 := by
  have h (t : Fin n) : signBit (bit j t) = if t=j then -1 else 1 := by
    by_cases e : t=j <;> simp [signBit,bit,e]
  simp [gammaSign,h]

theorem gamma_step (i j : Fin n) (x : Cube n) :
    gammaSign i (gammaPerm j x) = gammaSign i x * (if j < i then -1 else 1) := by
  change gammaSign i (x+bit j) = _
  rw [gammaSign_add,gammaSign_bit]

theorem gamma_mul (i j : Fin n) (x y : Cube n) :
    (gamma i * gamma j) x y = if x = y+bit j+bit i then
      gammaSign i (gammaPerm j y) * gammaSign j y else 0 := by
  simp [Matrix.mul_apply,gamma,signed,mul_ite,ite_mul]
  rfl

theorem gamma_sq (i : Fin n) : gamma i * gamma i = 1 := by
  ext x y
  rw [gamma_mul,Binary.cancel_right,gamma_step,Matrix.one_apply]
  simp [gammaSign_square]

theorem gamma_anti (i j : Fin n) (h : i ≠ j) :
    gamma i * gamma j = -(gamma j * gamma i) := by
  ext x y
  rw [Matrix.neg_apply,gamma_mul,gamma_mul,gamma_step,gamma_step,add_right_comm y (bit i)]
  rcases lt_or_gt_of_ne h with p|p <;> split <;>
    simp [not_lt_of_ge p.le,mul_comm]
end Cluster
end
end Sharp

/-! # Recovering an ordered product by two signed sums -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster
open scoped Kronecker
variable {X T : Type} {n : ℕ}

def plain (U : Fin n → Matrix X X ℚ) :=
  (1 : Matrix (Cube n) (Cube n) ℚ) ⊗ₖ (∑ i, U i)

def tagged (U : Fin n → Matrix X X ℚ) :=
  ∑ i, gamma i ⊗ₖ U i

theorem plain_sum (U : Fin n → Matrix X X ℚ) :
    plain U = ∑ i, (1 : Matrix (Cube n) (Cube n) ℚ) ⊗ₖ U i := by
  ext i j
  simp [plain,Matrix.sum_apply,mul_sum]
variable [Fintype X]

private theorem pair_sum (U V : Fin n → Matrix X X ℚ) :
    (∑ i, U i)*(∑ j, V j) = ∑ i, ∑ j, U i * V j := by
  rw [sum_mul]
  simp [mul_sum]

private theorem pair_rev (U V : Fin n → Matrix X X ℚ) :
    (∑ j, V j)*(∑ i, U i) = ∑ i, ∑ j, V j * U i := by
  rw [pair_sum,sum_comm]

private theorem mixed (i j : Fin n) (A B : Matrix X X ℚ) (cross : i ≠ j → Commute A B) :
    let I := (1 : Matrix (Cube n) (Cube n) ℚ)
    (I ⊗ₖ A) * (I ⊗ₖ B) - (I ⊗ₖ B) * (I ⊗ₖ A) +
      (gamma i ⊗ₖ A) * (gamma j ⊗ₖ B) + (gamma j ⊗ₖ B) * (gamma i ⊗ₖ A) =
      if j=i then (2:ℚ) • (I ⊗ₖ (A*B)) else 0 := by
  dsimp only
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,one_mul]
  by_cases e : j=i
  · subst j
    rw [ite_eq_left rfl,gamma_sq]
    ext x y
    simp [Matrix.smul_apply]
    ring
  · rw [ite_eq_right e,gamma_anti j i e,(cross (Ne.symm e)).eq,sub_self,zero_add]
    ext x y
    simp

theorem ordered (U V : Fin n → Matrix X X ℚ)
    (cross : ∀ i j, i ≠ j → Commute (U i) (V j)) :
    (1 : Matrix (Cube n) (Cube n) ℚ) ⊗ₖ (∑ i, U i * V i) =
      (1/2:ℚ) • (plain U * plain V - plain V * plain U + tagged U * tagged V + tagged V * tagged U) := by
  let M (i : Fin n) := (1 : Matrix (Cube n) (Cube n) ℚ) ⊗ₖ U i
  let N (i : Fin n) := (1 : Matrix (Cube n) (Cube n) ℚ) ⊗ₖ V i
  let S (i : Fin n) := gamma i ⊗ₖ U i
  let T (i : Fin n) := gamma i ⊗ₖ V i
  rw [plain_sum,plain_sum,tagged,tagged,pair_sum M N,pair_rev M N,pair_sum S T,pair_rev S T]
  have z (i j : Fin n) :
      M i * N j - N j * M i + S i * T j + T j * S i =
        if j=i then (2:ℚ) • ((1 : Matrix (Cube n) (Cube n) ℚ) ⊗ₖ (U i * V j)) else 0 :=
    mixed i j _ _ (cross i j)
  simp_rw [← sum_sub_distrib,← sum_add_distrib,z]
  change plain (fun i => U i * V i) = _
  rw [plain_sum]
  simp [Finset.smul_sum,smul_smul]
end Cluster
end
end Sharp

/-! # Pricing a decorated family under one step of the ordered identity -/
namespace Sharp
open Finset
noncomputable section
namespace Cluster
open scoped Kronecker
variable {X : Type} {R : ℕ}

namespace Ordered
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] {h a b : ℕ}
    {U : Fin R → Matrix X X ℚ}

omit [Fintype I] in
theorem signed_one : signed (Equiv.refl I) (fun _ => 1) = 1 := by
  ext x y
  by_cases h : x=y <;> simp [signed,Matrix.one_apply,h]

theorem signed_sparse (P : Equiv.Perm I) (w : I → ℚ) : Sparse (signed P w) 1 := by
  constructor
  · apply width.of_single
    intro i j k a b
    by_cases h : i=P j
    · by_cases e : i=P k
      · exact P.injective (h.symm.trans e)
      · exact False.elim (b (by simp [signed,e]))
    · exact False.elim (a (by simp [signed,h]))
  · apply width.of_single
    intro i j k a b
    by_cases h : j=P i
    · by_cases e : k=P i
      · exact h.trans e.symm
      · exact False.elim (b (by simp [signed,e]))
    · exact False.elim (a (by simp [signed,h]))
variable [DecidableEq J]

omit [Fintype I] in
theorem signed_kron (P : Equiv.Perm I) (w : I → ℚ) (Q : Equiv.Perm J) (v : J → ℚ) :
    signed P w ⊗ₖ signed Q v =
      signed (P.prodCongr Q) (fun x => w x.1 * v x.2) := by
  ext ⟨x,y⟩ ⟨z,t⟩
  simp only [Matrix.kroneckerMap_apply,signed,Matrix.of_apply,Equiv.prodCongr_apply]
  split_ifs <;> simp_all
omit [DecidableEq X] [Fintype X] [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem assoc (A : Fin R → Matrix I I ℚ) (B : Fin R → Matrix J J ℚ)
    (U : Fin R → Matrix X X ℚ) :
    Matrix.reindex (Equiv.prodAssoc I J X) (Equiv.prodAssoc I J X)
      (∑ i, (A i ⊗ₖ B i) ⊗ₖ U i) = ∑ i, A i ⊗ₖ (B i ⊗ₖ U i) := by
  ext x y
  simp [Matrix.reindex_apply,Matrix.sum_apply,mul_assoc]
end Ordered
end Cluster
end
end Sharp
