/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.Bulk

noncomputable section
namespace Boost.Bulk

variable {l : ℕ} {D : Domain} {I : Type} {n j s : I → ℕ} (C : Cover l D)

theorem charge (hj : ∀ i, j i ≤ s i) (hn : ∀ i, n i < 2^(1097334*l*s i)) :
    Within n (fun i => Fintype.card (Fin C.maps) ^ j i * expense l (n i) (j i) (capacity l (n i) (j i)))
      (fun i => meter l (s i)) := by
  have hm (i : I) : Fintype.card (Fin C.maps) ^ j i ≤ 2^(l*s i) := by
    rw [Fintype.card_fin,pow_mul]
    exact (Nat.pow_le_pow_left C.maps_le _).trans (Nat.pow_le_pow_right (by positivity) (hj i))
  have hp (b : ℕ) (i : I) : (2 : ℕ)^(b*l*j i) ≤ 2^(b*l*s i) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (hj i))
  let M := fun i => Fintype.card (Fin C.maps) ^ j i
  let f := fun i => M i * n i
  let g := fun i => M i * 2^(2106642*l*j i)
  let h := fun i => M i * (capacity l (n i) (j i) * 2^(189757*l*j i))
  have hw : Within n (f+g+h) (fun i => meter l (s i)) := by
    apply Within.add
    · apply Within.add
      · apply Within.of_le
        intro i
        refine (Nat.mul_le_mul (hm i) (hn i).le).trans ?_
        rw [← pow_add,meter]
        apply Nat.pow_le_pow_right (by decide)
        ring_nf
        omega
      · apply Within.of_le
        intro i
        refine (Nat.mul_le_mul (hm i) (hp 2106642 i)).trans ?_
        rw [← pow_add,meter]
        apply Nat.pow_le_pow_right (by decide)
        ring_nf
        omega
    · apply Within.of_le
      intro i
      have hc : capacity l (n i) (j i) ≤ 2^(1097334*l*s i) * 2^(819548*l*s i) := by
        rw [capacity,← pow_mul]
        exact Nat.mul_le_mul (hn i).le (hp 819548 i)
      refine (Nat.mul_le_mul (hm i) (Nat.mul_le_mul hc (hp 189757 i))).trans ?_
      rw [← pow_add,← pow_add,← pow_add,meter]
      apply Nat.pow_le_pow_right (by decide)
      ring_nf
      omega
  simpa only [f,g,h,M,Pi.add_def,expense,mul_add] using hw

theorem capacity_le (l n j : ℕ) : capacity l n j ≤ expense l n j (capacity l n j) :=
  (Nat.le_mul_of_pos_right _ (by positivity : 0 < (2 : ℕ)^(189757*l*j))).trans (Nat.le_add_left ..)

end Boost.Bulk
