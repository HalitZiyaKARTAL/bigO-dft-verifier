/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.CompBuild
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Boost.RAM

def fuel (n t k : ℕ) := (t + 1) * (n.log2+2)^k

variable {n t u k l d B len : ℕ}

theorem fuel_ge (n t k) : 1 ≤ fuel n t k :=
  Nat.mul_pos (Nat.zero_lt_succ t) (Nat.pow_pos (by omega))

theorem fuel_const (n c) : c ≤ fuel n 0 c := by
  simp only [fuel,Nat.zero_add,Nat.one_mul]
  exact (Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left (by omega) _)

theorem fuel_le (ht : t ≤ u) (hk : k ≤ l) : fuel n t k ≤ fuel n u l :=
  Nat.mul_le_mul (Nat.succ_le_succ ht) (Nat.pow_le_pow_right (by omega) hk)

theorem fuel_bump (n t k) : 32 * fuel n t k ≤ fuel n t (k+5) := by
  rw [Nat.mul_comm 32,fuel,fuel,Nat.pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2 ≤ n.log2+2) 5)

theorem fuel_seq (n t u k l) : fuel n t k + fuel n u l + 9 ≤ fuel n (t+u) (k+l+5) := by
  have hx : fuel n t k ≤ fuel n (t+u) (k+l) := fuel_le (by omega) (by omega)
  have hy : fuel n u l ≤ fuel n (t+u) (k+l) := fuel_le (by omega) (by omega)
  have := fuel_ge n (t+u) (k+l)
  exact le_trans (by omega) (fuel_bump n (t+u) (k+l))

theorem fuel_mono (h : t ≤ fuel n u l) (k) : fuel n t k ≤ fuel n u (l+k+5) := by
  have h' := fuel_ge n u l
  apply le_trans _ (fuel_bump _ _ _)
  rw [fuel,fuel, Nat.pow_add, ← Nat.mul_assoc (u+1), ← Nat.mul_assoc 32]
  exact Nat.mul_le_mul_right _ (show t+1 ≤ 32 * fuel n u l by omega)

theorem fuel_sum (n k : ℕ) (t : Fin len → ℕ) :
    (∑ i, (fuel n (t i) k + 20)) + 20 ≤ fuel n (∑ i, (t i + 1)) (k+5) := by
  have h : (∑ i, (fuel n (t i) k + 20)) ≤ ∑ i, 21 * fuel n (t i) k := by
    exact Finset.sum_le_sum (fun i _ => by have := fuel_ge n (t i) k; omega)
  rw [← Finset.mul_sum] at h
  have hh : (∑ i, fuel n (t i) k) = (∑ i, (t i+1)) * (n.log2+2)^k := by
    rw [Finset.sum_mul]; rfl
  rw [hh] at h
  apply le_trans _ (fuel_bump _ _ _)
  have hpow : 0 < (n.log2 + 2)^k := Nat.pow_pos (by omega)
  rw [fuel, Nat.add_mul,Nat.one_mul]; omega

theorem fuel_iter (n k : ℕ) (t : Fin len → ℕ) :
    iterCost (fun i => fuel n (t i) k) ≤ fuel n (∑ i, (t i + 1)) (k+5) := by
  apply le_trans _ (fuel_sum n k t)
  dsimp only [iterCost,countCost]
  have h : (∑ i, (6 + (6 + (fuel n (t i) k + 1)) + 3 + 2)) ≤
      ∑ i, (fuel n (t i) k + 20) := Finset.sum_le_sum (fun i _ => by omega)
  omega

theorem fuel_build (n k : ℕ) (t : Fin len → ℕ) (hu : u ≤ 7) :
    buildCost (fun i => fuel n (t i) k) u ≤ fuel n (∑ i, (t i + 1)) (k+5) := by
  apply le_trans _ (fuel_sum n k t)
  dsimp only [buildCost,countCost]
  have h : (∑ i, (6 + (fuel n (t i) k + (u + 1)) + 3 + 2)) ≤
      ∑ i, (fuel n (t i) k + 20) := Finset.sum_le_sum (fun i _ => by omega)
  omega

theorem gap (h : (n+2)^d < B) (hk : k ≤ d) : (n+2)^k < B :=
  (Nat.pow_le_pow_right (by omega) hk).trans_lt h

theorem gap_one (h : (n+2)^d < B) : 1 < B := (Nat.one_le_pow _ _ (by omega)).trans_lt h

theorem gap_log (h : (n+2)^2 < B) : 2*(n+1) ≤ B := by
  rw [Nat.pow_two,Nat.add_mul] at h; omega

end Boost.RAM
