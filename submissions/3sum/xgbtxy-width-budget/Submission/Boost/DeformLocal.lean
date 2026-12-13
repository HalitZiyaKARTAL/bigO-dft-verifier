/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.DeformData

namespace Boost.Cone.Deform

open Finset

set_option maxHeartbeats 1000000

def fw (q : ℤ) (u x : Letter) : ℤ :=
  q ^ (9 - height x) * (fwZero u x * q ^ 4 + fwOne u x)

def bw (q : ℤ) (z u : Letter) : ℤ :=
  q ^ height z * (bwZero z u * q ^ 4 + bwOne z u)

theorem fw_supp (q : ℤ) (u x : Letter) (h : fw q u x ≠ 0) : below x u := by
  by_contra hn
  obtain ⟨h₀, h₁, _⟩ := support x u hn
  simp [fw, h₀, h₁] at h

theorem bw_supp (q : ℤ) (z u : Letter) (h : bw q z u ≠ 0) : below u z := by
  by_contra hn
  obtain ⟨_, _, h₀, h₁⟩ := support u z hn
  simp [bw, h₀, h₁] at h

theorem degree_eq (d : Fin 4) (x y z : Letter) :
    degree d x y z = height z + (9 - height x) + (9 - height y) + (12 - 4*d.val) := by
  have := height_bound x
  have := height_bound y
  unfold degree
  omega

theorem channel_eval (q : ℤ) (x y z u : Letter) :
    bw q z u * (fw q u x * fw q u y) =
      ∑ d, channel d x y z u * q ^ degree d x y z := by
  simp only [degree_eq, pow_add, Fin.sum_univ_four, fw, bw, channel]
  norm_num [Fin.ext_iff]
  ring

def capped (d : Fin 4) (x y z : Letter) : ℕ := min (degree d x y z) 30

theorem cap_coeff (d : Fin 4) (x y z : Letter) (q : ℤ) :
    coeff d x y z * q ^ degree d x y z = coeff d x y z * q ^ capped d x y z := by
  rcases le_or_gt (degree d x y z) 30 with h|h
  · rw [capped, min_eq_left h]
  · rw [(checked x y z).1 d h, zero_mul, zero_mul]

theorem eval_eq (q : ℤ) (x y z : Letter) :
    (∑ u, bw q z u * (fw q u x * fw q u y)) =
      ∑ d, coeff d x y z * q ^ capped d x y z := by
  simp_rw [channel_eval]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [← sum_mul, ← cap_coeff, coeff, sum14_eq]

theorem top_coeff (x y z : Letter) :
    (∑ d, if capped d x y z = 30 then coeff d x y z else 0) =
      if label x + label y = label z then 2 else 0 := by
  calc
    _ = ∑ d, if degree d x y z = 30 then coeff d x y z else 0 := by
      refine sum_congr rfl fun d _ => ?_
      rcases le_or_gt (degree d x y z) 30 with h|h
      · rw [capped, min_eq_left h]
      · simp [(checked x y z).1 d h]
    _ = _ := by rw [Fin.sum_univ_four]; exact (checked x y z).2

end Boost.Cone.Deform
