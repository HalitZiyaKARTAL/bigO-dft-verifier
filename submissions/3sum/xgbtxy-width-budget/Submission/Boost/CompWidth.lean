/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CompRun

namespace Boost.RAM
open EndStatement

theorem bigO_poly {T : ℕ → ℕ} {r : Rat} (h : BigO T r) :
    ∃ k, ∀ n, T n ≤ (n+2)^k := by
  obtain ⟨K,hK⟩ := h
  let c := K + T 0 + T 1 + 1
  refine ⟨c+r.num.toNat,fun n => ?_⟩
  have hc : c ≤ (n+2)^c := (Nat.lt_two_pow_self (n := c)).le.trans
    (Nat.pow_le_pow_left (by omega) _)
  rw [Nat.pow_add]
  by_cases hn : n ≥ 2
  · have ht : T n ≤ T n ^ r.den := Nat.le_self_pow r.den_nz _
    apply (ht.trans (hK n hn)).trans
    exact Nat.mul_le_mul ((show K ≤ c by dsimp [c]; omega).trans hc)
      (Nat.pow_le_pow_left (by omega) _)
  · have ht : T n ≤ c := by
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> dsimp [c] <;> omega
    exact (ht.trans hc).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))

theorem size_pow (n : ℕ) : n+2 ≤ 2^(2*(n.log2+1)) := by
  have hn : n < 2^(n.log2+1) := by
    rw [Nat.log2_eq_log_two]; exact Nat.lt_pow_succ_log_self (by decide) n
  have hp : 0 < 2^(n.log2+1) := Nat.pow_pos (by decide)
  apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show n.log2+1+1 ≤ 2*(n.log2+1) by omega))
  rw [Nat.pow_succ]; omega

theorem space_pow (n d k t : ℕ) (h : t ≤ (n+2)^k) :
    block n d + 1 + t * block n d ≤ (n+2)^(k+(d+1)+2) := by
  have hb := block_size n d
  have hb' : block n d ≤ (n+2)^k * block n d := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
  have ht := Nat.mul_le_mul_right (block n d) h
  have hp : 4 ≤ (n+2)^2 := Nat.pow_le_pow_left (by omega : 2 ≤ n+2) 2
  rw [Nat.pow_add,Nat.pow_add]
  change _ ≤ (n+2)^k * block n d * (n+2)^2
  apply le_trans _ (Nat.mul_le_mul_left _ hp); omega

theorem space_width {T : ℕ → ℕ} {r : Rat} (d : ℕ) (h : BigO T r) :
    ∃ b : ℕ, 0 < b ∧ ∀ n W : ℕ, b * (n.log2+1) ≤ W → 0 < W ∧
      block n d + 1 + T n * block n d ≤ 2^(W-1) := by
  obtain ⟨k,hk⟩ := bigO_poly h
  let D := k+(d+1)+2
  refine ⟨D*2+1,by omega,fun n W hw => ?_⟩
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at hw
  refine ⟨by omega,(space_pow n d k _ (hk n)).trans ?_⟩
  apply le_trans (Nat.pow_le_pow_left (size_pow n) D)
  rw [← Nat.pow_mul,Nat.mul_comm _ D]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end Boost.RAM
