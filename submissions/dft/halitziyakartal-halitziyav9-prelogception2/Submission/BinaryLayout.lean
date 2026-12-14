import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Factorization
import Submission.CostCalculus
import Submission.RAM

section
set_option linter.all false

section


namespace OAI
namespace PowerSaving
open Matrix Finset

section Coordinatewise
variable {ι S : Type*} [Fintype ι] [CommSemiring S] {A B C : ι → Type*}

def digitProd (P : ∀ i, Matrix (A i) (B i) S) : Matrix (∀ i, A i) (∀ i, B i) S :=
  Matrix.of fun a b => ∏ i, P i (a i) (b i)

@[simp] theorem digitProd_apply (P : ∀ i, Matrix (A i) (B i) S) (a : ∀ i, A i) (b : ∀ i, B i) :
    digitProd P a b = ∏ i, P i (a i) (b i) := rfl

section Diag
variable [∀ i, DecidableEq (A i)] [DecidableEq (∀ i, A i)]

theorem prod_ite_eqs (a b : ∀ i, A i) (g : ι → S) :
    ∏ i, (if a i = b i then g i else 0) = if a = b then ∏ i, g i else 0 := by
  rw [Finset.prod_ite_zero]
  exact if_congr (by simp [funext_iff]) rfl rfl


theorem digitProd_diagonal (w : ∀ i, A i → S) :
    digitProd (fun i => diagonal (w i)) = diagonal (fun a => ∏ i, w i (a i)) := by
  ext a b
  rw [digitProd_apply, diagonal_apply, ← prod_ite_eqs]
  exact prod_congr rfl fun i _ => diagonal_apply _ _ _

theorem digitProd_one : digitProd (fun i => (1 : Matrix (A i) (A i) S)) = 1 := by
  simpa only [diagonal_one, prod_const_one] using digitProd_diagonal (fun (i : ι) (_ : A i) => (1:S))

end Diag


theorem digitProd_mul [∀ i, Fintype (B i)] [DecidableEq ι]
    (P : ∀ i, Matrix (A i) (B i) S) (Q : ∀ i, Matrix (B i) (C i) S) :
    digitProd P * digitProd Q = digitProd (fun i => P i * Q i) := by
  ext a c
  simp only [mul_apply, digitProd_apply]
  rw [Finset.prod_univ_sum]
  exact Fintype.sum_congr _ _ fun t => (prod_mul_distrib).symm

end Coordinatewise

end PowerSaving
end OAI

namespace OAI
namespace PowerSaving.Binary
open Finset Matrix

abbrev F := ZMod 2
abbrev Space (α : Type*) := α → F

lemma bit_cases (x : F) : x=0 ∨ x=1 :=
  match x with
  | 0 => .inl rfl
  | 1 => .inr rfl

@[simp] theorem cancel (x : F) : x+x=0 := CharTwo.add_self_eq_zero x



section Dot
variable {α : Type*} [Fintype α]





variable [DecidableEq α]



end Dot

end PowerSaving.Binary
end OAI

namespace OAI
namespace PowerSaving.Binary
open Matrix Finset Complex
noncomputable section









variable {α : Type*} [Fintype α]


def ca : ℂ := (1+I)/2
def cb : ℂ := (1-I)/2
def littleC : Matrix F F ℂ := fun i j => if i=j then ca else cb


abbrev CMat (α : Type*) := Matrix (Space α) (Space α) ℂ
def rippleMat (α : Type*) [Fintype α] : CMat α := digitProd fun _ => littleC


variable [DecidableEq α]













end
end PowerSaving.Binary
end OAI

namespace OAI
namespace PowerSaving.ReelKit
open Finset

theorem sum_blocks {M : Type*} [AddCommMonoid M] (q b : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (q*b), f i = ∑ j ∈ range q, ∑ i ∈ range b, f (j*b + i) := by
  rw [← Fin.sum_univ_eq_sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type,
    ← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_congr _ _ fun j => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i => f (j*b + i))]
  exact Fintype.sum_congr _ _ fun i => by simp [finProdFinEquiv, add_comm, mul_comm]

end PowerSaving.ReelKit
end OAI
end

end

section

namespace OAI.PowerSaving.Binary
open Finset

abbrev Bits (k : ℕ) := Space (Fin k)

def bitLayout : Layout F := Layout.std 2

noncomputable def bits (k : ℕ) : Layout (Bits k) := (Layout.std k).digits bitLayout

@[simp] theorem bits_len (k : ℕ) : (bits k).n = 2^k := rfl


theorem bits_div (k : ℕ) (x : Bits k) (i : Fin k) : ((bits k).loc x / 2^i.val)%2 = (x i).val :=
  Layout.digits_entry _ _ x i

lemma bits_lt (k : ℕ) (a : Bits k) : (bits k).loc a < 2^k := (bits k).bd a



theorem bits_loc_xor (k : ℕ) (a b : Bits k) :
    (bits k).loc (a+b) = (bits k).loc a ^^^ (bits k).loc b := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor]
  by_cases hj : j < k
  · simp only [Nat.testBit_eq_decide_div_mod_eq,
      bits_div k (a+b) ⟨j,hj⟩, bits_div k a ⟨j,hj⟩, bits_div k b ⟨j,hj⟩,
      Pi.add_apply]
    rcases bit_cases (a ⟨j,hj⟩) with ha | ha <;>
      rcases bit_cases (b ⟨j,hj⟩) with hb | hb <;> simp [ha,hb]
  · have bound (c : Bits k) : (bits k).loc c < 2^j :=
      (bits_lt k c).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    simp [Nat.testBit_lt_two_pow (bound (a+b)),
      Nat.testBit_lt_two_pow (bound a), Nat.testBit_lt_two_pow (bound b)]
end OAI.PowerSaving.Binary

end
