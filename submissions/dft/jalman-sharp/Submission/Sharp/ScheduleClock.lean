import Submission.Sharp.ScheduleMark
import Submission.Sharp.Thin

set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

/-! # Costing an individual active set in a short product schedule -/
namespace Sharp
open Finset
noncomputable section
open scoped Kronecker
variable {X I : Type} {n : ℕ}

namespace Schedule
open Clock Cluster
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] {C k d e P : ℕ}
    {F : Fin k → Matrix X X ℚ} {s : Step I X}

theorem Step.Valid.sparse (h : s.Valid F P)
    (u : ∀ w, w.length ≤ P → Sparse (word F w) (2^d)) :
    Sparse s.R (2^(P+d)) := by
  obtain ⟨_,_,n,M,w,cap,p,v,eq⟩ := h
  rw [eq,pow_add]
  have e := Sparse.sum (fun i => M i ⊗ₖ word F (w i)) (1*2^d) fun i =>
    (p i).kron (u _ (v i))
  rw [Fintype.card_fin,one_mul] at e
  exact e.mono (Nat.mul_le_mul_right _ cap)

theorem active_bound (S : List (Step I X))
    (u : (S.map fun z => Real.sqrt (z.active.card : ℝ)).sum ≤ C * Real.sqrt (Fintype.card I)) :
    (S.map fun z => z.active.card).sum ≤ C * Fintype.card I := by
  have aux (L : List (Step I X)) :
      (((L.map fun z => z.active.card).sum:ℕ) : ℝ) ≤
        (L.map fun z => Real.sqrt (z.active.card : ℝ)).sum * Real.sqrt (Fintype.card I) := by
    induction L with
    | nil => simp
    | cons z L ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.cast_add,add_mul]
      apply add_le_add _ ih
      have h := Real.sqrt_le_sqrt (show (z.active.card : ℝ) ≤ Fintype.card I from
        by exact_mod_cast card_le_univ z.active)
      exact (Real.mul_self_sqrt (by positivity : 0 ≤ (z.active.card:ℝ))).symm.le.trans
        (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  have b := (aux S).trans (mul_le_mul_of_nonneg_right u (Real.sqrt_nonneg _))
  rw [mul_assoc,Real.mul_self_sqrt (by positivity)] at b
  exact_mod_cast b
end Schedule
end
end Sharp

/-! # From short products and adjacency to the clock's interior operator -/
namespace Sharp
open Finset
noncomputable section

variable {X I : Type} {m l : ℕ}

namespace Schedule
open Clock Cluster
variable [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] {C r t d e a : ℕ}
    {s : Step I X}

theorem clock_labels (C r m e a b : ℕ) (hc : C ≤ m) (hr : r ≤ m)
    (s : a ≤ 2^(C*(r.log2+1)^2)) (card : b ≤ 2^m) :
    tower e (m+2)^a * b ≤ tower (e+10) (m+2) := by
  have x : C ≤ tower 2 (m+2) := (hc.trans (Nat.le_add_right _ _)).trans (tower.input ..)
  have y : r.log2+1 ≤ tower 0 (m+2) := by
    have := Nat.log2_le_self r; rw [tower_zero]; omega
  have z : (r.log2+1)^2 ≤ tower 2 (m+2) := by rw [pow_two];exact tower.mul y y
  have u : a ≤ tower 5 (m+2) := s.trans (Nat.pow_le_pow_right (by decide) (tower.mul x z))
  have v : b ≤ tower 1 (m+2) := card.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m 2))
  exact (tower.mul' (tower.pow' (le_rfl : tower e (m+2) ≤ _) u) v).trans
    (tower.depth _ (by omega))

theorem clock_fit {B : ℕ} (p : 1 ≤ B) (c : 1 ≤ C) (rd : r ≤ d)
    (fit : B*(C+1)^2 * d^2 ≤ m) :
    C ≤ B*(C+1)^2 ∧ C*r*r ≤ m ∧ B*((C*r+d)^2) ≤ m := by
  have le : C ≤ B*(C+1)^2 := (by nlinarith : C ≤ (C+1)^2).trans (Nat.le_mul_of_pos_left _ p)
  have b := Nat.mul_le_mul le (Nat.pow_le_pow_left rd 2)
  have q : C*r+d ≤ (C+1)*d := by rw [add_mul,one_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_left _ rd) _
  refine ⟨le,by rw [mul_assoc,← pow_two];exact b.trans fit,?_⟩
  exact (Nat.mul_le_mul_left B (Nat.pow_le_pow_left q 2)).trans
    (by rw [mul_pow,← mul_assoc];exact fit)

theorem clock_price {B : ℕ} (rd : r ≤ d) :
    C * (B * (C*r+d)*t) ≤ B*(C+1)^2*d*t := by
  have l : C*r+d ≤ (C+1)*d := by rw [add_mul,one_mul];exact Nat.add_le_add_right (Nat.mul_le_mul_left _ rd) _
  exact (Nat.mul_le_mul (show C ≤ C+1 by omega)
    (Nat.mul_le_mul_right t (Nat.mul_le_mul_left B l))).trans (le_of_eq (by ring))
end Schedule
end
end Sharp
