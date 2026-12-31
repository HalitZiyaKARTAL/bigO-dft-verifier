import Submission.Transfer

set_option autoImplicit false

/-! # Natural-log form of the time bound -/
namespace Sharp.Cyclic
open Filter Asymptotics
noncomputable section

def RealWork (W overhead : ℕ → ℕ) : Prop :=
  (fun n : ℕ => (W n : ℝ)) =O[atTop]
    (fun n : ℕ => (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) * (overhead n : ℝ))

private lemma log2_min : 2/3 ≤ Real.log (2:ℝ) := by
  have hh := Real.le_log_one_add_of_nonneg (show (0:ℝ)≤1 by norm_num)
  norm_num at *
  exact hh

theorem lg_bound {n : ℕ} (h : 0 < n) : (n.log2 : ℝ) ≤ 2 * Real.log n := by
  have z : (2 : ℝ)^n.log2 ≤ n := by exact_mod_cast Nat.log2_self_le h.ne'
  have h' := Real.log_le_log (by positivity) z
  rw [Real.log_pow] at h'
  linarith [mul_le_mul_of_nonneg_left log2_min (Nat.cast_nonneg (α:=ℝ) n.log2)]

/-- Big O comparison with the natural logarithm, preserving the overhead. -/
theorem compare_work {W R : ℕ → ℕ} {C : ℕ}
    (h : ∃ N, ∀ ⦃n : ℕ⦄, N ≤ n → W n ≤ C*n*(n.log2.sqrt+1)*R n) : RealWork W R := by
  obtain ⟨N,H⟩ := h
  apply IsBigO.of_bound ((C:ℝ)*2*Real.sqrt 2)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2] with n hn h2
  have pos : 0 < n := by omega
  have l : 0 < n.log2 := (Nat.le_log2 (by omega)).mpr h2
  have p : 0 < n.log2.sqrt := Nat.sqrt_pos.mpr l
  have ln : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast pos)
  have root : (↑(n.log2.sqrt+1) : ℝ) ≤ 2*(Real.sqrt 2*Real.sqrt (Real.log (n:ℝ))) := by
    rw [← Real.sqrt_mul (by norm_num)]
    calc
      _ ≤ 2*(n.log2.sqrt:ℝ) := by exact_mod_cast (show n.log2.sqrt+1 ≤ 2*n.log2.sqrt by omega)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt (lg_bound pos))) (by norm_num)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (C:ℝ)*n*↑(n.log2.sqrt+1)*(R n:ℝ) := by exact_mod_cast H hn
    _ ≤ (C:ℝ)*n*(2*(Real.sqrt 2*Real.sqrt (Real.log (n:ℝ))))*(R n:ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left root (by positivity)) (by positivity)
    _ = _ := by ring
end
end Sharp.Cyclic
