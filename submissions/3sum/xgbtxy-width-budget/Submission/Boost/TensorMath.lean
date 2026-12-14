/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Conv
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

noncomputable section
open scoped Classical
namespace Boost.Tensor

variable {s l : ℕ} {D : Domain} {A : Type} [Fintype A] [DecidableEq A]

def row (M : Fin s → A → A → ℤ) (t : ℕ) (u x : Fin s → A) : ℤ :=
  ∏ i, if i.val < t then M i (u i) (x i) else if u i = x i then 1 else 0

def stage (M : Fin s → A → A → ℤ) (f : (Fin s → A) → ℤ) (t : ℕ) (u : Fin s → A) : ℤ :=
  ∑ x, row M t u x * f x

omit [Fintype A] in
theorem row_full (M : Fin s → A → A → ℤ) (u x : Fin s → A) :
    row M s u x = ∏ i, M i (u i) (x i) := by
  simp [row]

theorem stage_zero (M : Fin s → A → A → ℤ) (f : (Fin s → A) → ℤ) (u : Fin s → A) :
    stage M f 0 u = f u := by
  simp only [stage, row, Nat.not_lt_zero, if_false]
  simp_rw [Fintype.prod_ite_zero]
  simp [← funext_iff]

theorem row_succ (M : Fin s → A → A → ℤ) (j : Fin s) (u x : Fin s → A) :
    row M (j.val + 1) u x =
      ∑ a, M j (u j) a * row M j.val (Function.update u j a) x := by
  rw [Finset.sum_eq_single (x j)]
  · unfold row
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ (fun i => if i.val < j.val then
          M i (Function.update u j (x j) i) (x i) else
          if Function.update u j (x j) i = x i then 1 else 0) (Finset.mem_univ j)]
    simp only [Nat.lt_succ_self, if_true, lt_self_iff_false, if_false, Function.update_self, one_mul]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    have ne := (Finset.mem_erase.mp hi).1
    have ne' : i.val ≠ j.val := fun h => ne (Fin.ext h)
    simp [Function.update_of_ne ne, show i.val < j.val + 1 ↔ i.val < j.val by omega]
  · intro a _ ha
    unfold row
    rw [Finset.prod_eq_zero (Finset.mem_univ j), mul_zero]
    simp [ha]
  · simp

theorem stage_succ (M : Fin s → A → A → ℤ) (f : (Fin s → A) → ℤ)
    (j : Fin s) (u : Fin s → A) :
    stage M f (j.val + 1) u =
      ∑ a, M j (u j) a * stage M f j.val (Function.update u j a) := by
  unfold stage
  simp_rw [row_succ, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

abbrev fw (K : Kernel l D) (v : Fin s → Fin K.terms) := fun j => K.fw (v j)
abbrev bw (K : Kernel l D) (v : Fin s → Fin K.terms) := fun j => K.bw (v j)

def oneTerm (K : Kernel l D) (v : Fin s → Fin K.terms) (f g : (Fin s → D.W) → ℤ)
    (z : Fin s → D.W) : ℤ :=
  stage (bw K v) (fun u => stage (fw K v) f s u * stage (fw K v) g s u) s z

theorem coeff (K : Kernel l D) (x y z : Fin s → D.W)
    (hx : ∀ j, x j ∈ D.src) (hy : ∀ j, y j ∈ D.src) (hz : ∀ j, z j ∈ D.tgt) :
    (∑ v : Fin s → Fin K.terms, ∑ u : Fin s → D.W,
      row (bw K v) s z u * (row (fw K v) s u x * row (fw K v) s u y)) =
      if ∀ j, D.add (x j) (y j) (z j) then (K.scale : ℤ)^s else 0 := by
  calc
    _ = ∏ j, ∑ i : Fin K.terms, ∑ a : D.W,
        K.bw i (z j) a * (K.fw i a (x j) * K.fw i a (y j)) := by
      rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [Fintype.prod_sum]
      simp only [row_full, Finset.prod_mul_distrib, fw, bw]
    _ = _ := by
      simp_rw [fun j => K.correct _ (hx j) _ (hy j) _ (hz j)]
      rw [Fintype.prod_ite_zero]
      simp

omit [DecidableEq A] in
private theorem sum_swap {B C : Type} [Fintype B] [Fintype C] (f : A → B → C → ℤ) :
    (∑ i, ∑ j, ∑ k, f i j k) = ∑ j, ∑ k, ∑ i, f i j k := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]

theorem contract (K : Kernel l D) (f g : (Fin s → D.W) → ℤ) (z : Fin s → D.W)
    (hf : ∀ x, f x ≠ 0 → ∀ j, x j ∈ D.src) (hg : ∀ y, g y ≠ 0 → ∀ j, y j ∈ D.src)
    (hz : ∀ j, z j ∈ D.tgt) :
    (∑ v : Fin s → Fin K.terms, oneTerm K v f g z) = (K.scale : ℤ)^s * D.conv f g z := by
  unfold oneTerm stage Domain.conv
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext v
    rw [sum_swap]
  rw [sum_swap]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases fx : f x = 0
  · simp [fx]
  by_cases gy : g y = 0
  · simp [gy]
  have aux (a b c d e : ℤ) : a * (b * d * (c * e)) = a * (b * c) * (d * e) := by
    ac_rfl
  simp_rw [aux, ← Finset.sum_mul]
  rw [coeff K x y z (hf x fx) (hg y gy) hz]
  split <;> simp

end Boost.Tensor
