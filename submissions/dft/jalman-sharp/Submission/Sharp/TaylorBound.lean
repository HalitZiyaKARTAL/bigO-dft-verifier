import Submission.Sharp.Paid
import Submission.Sharp.ScheduleMark

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 1024

/-! # The actual error matrix is nilpotent with the promised exponent -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X I : Type} {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℚ V]

namespace Taylor
open Marker Schedule
variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] {f : Flag I} {M : Sq (I × X)}
    {A : Sq X} {k h : ℕ}

theorem recover (h : ∀ i j, f.change M i j = 0) : M = 0 := by
  let U := f.U ⊗ₖ (1:Sq X)
  let V := f.V ⊗ₖ (1:Sq X)
  have left : V * U = 1 := by
    rw [show V * U = (f.V*f.U) ⊗ₖ ((1:Sq X)*1) from (Matrix.mul_kronecker_mul ..).symm,
      f.vu,mul_one,Matrix.one_kronecker_one]
  have z : U * (M * V) = 0 := by
    ext ⟨i,x⟩ ⟨j,y⟩
    have e := h i j
    rw [Flag.change_eq] at e
    exact congrArg (fun A : Sq X => A x y) e
  calc
    M = V*(U*(M*V))*U := by rw [← mul_assoc V,left,one_mul,mul_assoc,left,mul_one]
    _ = 0 := by rw [z,mul_zero,zero_mul]

theorem height (h : f.Spec M 0) (n : ℕ) (i j : I)
    (lt : f.rank i < f.rank j + n) : f.change (M^n) i j = 0 := by
  induction n generalizing i j with
  | zero =>
    rw [add_zero] at lt
    rw [pow_zero,← Matrix.one_kronecker_one,f.change_copy]
    exact ite_eq_right (fun e => (Nat.ne_of_lt lt) (congrArg f.rank e))
  | succ n ih =>
    rw [pow_succ,Flag.change_mul]
    apply sum_eq_zero
    intro k _
    by_cases a : f.rank k ≤ f.rank j
    · rw [h k j a]
      simp
    · rw [ih i k (by omega),zero_mul]

theorem nilpotent (h : f.Spec M 0) : M^f.len = 0 :=
  recover (f:=f) fun i j => height h _ _ _ (by have := f.lt i;omega)

theorem error (h : f.Spec M A) : ((1:Sq I) ⊗ₖ A - M)^f.len = 0 := by
  apply nilpotent (f:=f)
  have g := (Flag.Spec.copy f A).add (h.smul (-1))
  simpa [sub_eq_add_neg] using g
end Taylor
end
end Sharp

/-! # Exact Taylor correction of an arbitrary polynomial -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X I : Type} {n : ℕ}

namespace Taylor
open Marker Schedule
variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] {A B D : Sq X} {k h p d s : ℕ}

def jet (A : Sq X) (d : ℕ) (c : ℕ → ℚ) (j : ℕ) : Sq X :=
  ∑ i ∈ range (d+1), (c i * ↑(i.choose j)) • (A^(i-j))

def eval (D : Sq X) (G : ℕ → Sq X) (h : ℕ) :=
  ∑ j ∈ range h, D^j * G j

theorem power (u : Commute D A) (z : D^h = 0) (k : ℕ) :
    (D+A)^k = ∑ j ∈ range h, (k.choose j : ℚ) • (D^j*A^(k-j)) := by
  rw [u.add_pow]
  have mult (s : Sq X) (n : ℕ) : s * (n:Sq X) = n • s :=
    (Nat.cast_commute n s).eq.symm.trans (nsmul_eq_mul n s).symm
  simp only [Nat.cast_smul_eq_nsmul,mult]
  by_cases e : k+1 ≤ h
  · apply sum_subset (range_mono e)
    intro j _ nj
    have lt : k<j := by simp at nj;omega
    rw [Nat.choose_eq_zero_of_lt lt,zero_smul]
  · symm
    apply sum_subset (range_mono (le_of_not_ge e))
    intro j _ nj
    have le : h≤j := by simpa using nj
    rw [pow_eq_zero_of_le le z,zero_mul,smul_zero]

theorem expansion (u : Commute D A) (z : D^h = 0) (d : ℕ) (c : ℕ → ℚ) :
    poly (D+A) d c = eval D (jet A d c) h := by
  unfold Schedule.poly eval jet
  simp_rw [power u z,smul_sum,mul_sum,smul_smul,Algebra.mul_smul_comm]
  rw [sum_comm]

theorem shifted (u : Commute B A) (z : (B-A)^h = 0) (d : ℕ) (c : ℕ → ℚ) :
    poly B d c = eval (B-A) (jet A d c) h := by
  simpa only [sub_add_cancel] using expansion (u.sub_left (.refl _)) z d c

theorem eval_succ (D : Sq X) (G : ℕ → Sq X) (h : ℕ) :
    eval D G (h+1) = D * eval D (fun j => G (j+1)) h + G 0 := by
  unfold eval
  rw [sum_range_succ',pow_zero,one_mul,mul_sum]
  simp_rw [pow_succ',mul_assoc]

theorem poly_tensor (A : Sq X) (d : ℕ) (c : ℕ → ℚ) (I : Type) [Fintype I] [DecidableEq I] :
    poly ((1:Sq I) ⊗ₖ A) d c = (1:Sq I) ⊗ₖ poly A d c := by
  have p (j : ℕ) : ((1:Sq I) ⊗ₖ A)^j = (1:Sq I) ⊗ₖ (A^j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,ih,←Matrix.mul_kronecker_mul,one_mul,pow_succ]
  ext
  simp [Schedule.poly,p,Matrix.sum_apply,mul_sum,mul_left_comm]
end Taylor
end
end Sharp

/-! # Generating all powers once and combining them by Horner's method -/
namespace Sharp
open Finset
noncomputable section

variable {X : Type}
variable {V : Type} [AddCommGroup V] [Module ℚ V]

namespace Taylor
open Marker Schedule
variable [Fintype X] [DecidableEq X] {A : Sq X} {k d s : ℕ}

variable {v : X → V}

def pile (A : Sq X) (d : ℕ) (v : X → V) : Set V :=
  {a | ∃ k ≤ d, a ∈ Set.range (act (A^k) v)}
omit [DecidableEq X] in
theorem act_sum (A : ℕ → Sq X) (s : Finset ℕ) (v : X → V) (x : X) :
    act (∑ i ∈ s, A i) v x = ∑ i ∈ s, act (A i) v x := by
  simp only [act,Matrix.sum_apply,sum_smul]
  rw [sum_comm]
end Taylor
end
end Sharp

/-! # Corrected and uncorrected polynomial costs on the same registers -/
namespace Sharp
open Finset
noncomputable section

namespace Taylor
open Marker Schedule
variable {q h p d : ℕ}

def cost (d h p q : ℕ) := d*p + h*(p + q + d + 3)
end Taylor
end
end Sharp
