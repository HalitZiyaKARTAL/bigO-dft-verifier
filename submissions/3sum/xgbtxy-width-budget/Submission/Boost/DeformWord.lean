/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.DeformInterpolate

noncomputable section
open scoped Classical
namespace Boost.Cone.Deform

open Finset

set_option maxHeartbeats 1000000

variable {m : ℕ}

def rel (x z : Word m) : Prop := ∀ i, below (x i) (z i)

def terms (m : ℕ) : ℕ := length m * 30 + 1

def forward (k : Fin (terms m)) (u x : Word m) : ℤ :=
  ∏ i, fw k.val (u i) (x i)

def backward (k : Fin (terms m)) (z u : Word m) : ℤ :=
  sample (length m * 30) k.val * ∏ i, bw k.val (z i) (u i)

def scale (m : ℕ) : ℕ := (length m * 30).factorial * 2 ^ length m

theorem scale_pos (m : ℕ) : 0 < scale m :=
  Nat.mul_pos (Nat.factorial_pos _) (by positivity)

theorem forward_supp (k : Fin (terms m)) (u x : Word m) (h : forward k u x ≠ 0) : rel x u := by
  intro i
  exact fw_supp _ _ _ ((prod_ne_zero_iff.mp h) i (mem_univ _))

theorem backward_supp (k : Fin (terms m)) (z u : Word m) (h : backward k z u ≠ 0) : rel u z := by
  intro i
  exact bw_supp _ _ _ ((prod_ne_zero_iff.mp (right_ne_zero_of_mul h)) i (mem_univ _))

theorem one_sample (k : Fin (terms m)) (x y z : Word m) :
    (∑ u : Word m, backward k z u * (forward k u x * forward k u y)) =
      sample (length m * 30) k.val * ∏ i,
        ∑ d, coeff d (x i) (y i) (z i) * (k.val : ℤ) ^ capped d (x i) (y i) (z i) := by
  simp_rw [← eval_eq, Fintype.prod_sum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [backward, forward, prod_mul_distrib, mul_assoc]

theorem correct (x y z : Word m) :
    (∑ k : Fin (terms m), ∑ u : Word m, backward k z u * (forward k u x * forward k u y)) =
      if (domain m).add x y z then (scale m : ℤ) else 0 := by
  simp_rw [one_sample]
  refine Eq.trans (extract_product (fun i d => coeff d (x i) (y i) (z i))
    (fun i d => capped d (x i) (y i) (z i)) (fun _ _ => min_le_right _ _)) ?_
  simp_rw [top_coeff, Fintype.prod_ite_zero]
  by_cases h : (domain m).add x y z
  · rw [if_pos h, if_pos (show ∀ i, label (x i) + label (y i) = label (z i) from h)]
    simp [scale]
  · rw [if_neg h, if_neg (show ¬ ∀ i, label (x i) + label (y i) = label (z i) from h), mul_zero]

end Boost.Cone.Deform
