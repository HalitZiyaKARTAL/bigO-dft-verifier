/- Copyright (c) 2026 Tao He. Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Boost.LiftCore
import Submission.Boost.PairCollision

noncomputable section
open scoped Classical
namespace Boost.Lift
open Finset ThreeSum TernarySignedDigits TernarySignedReduction TernarySignedModes
open TernarySignedLayout TernaryCarryCode

variable {κ b p : ℕ} (u : Input κ) (s t w q : ℕ)

theorem bounded (hb : 0 < b) : (trial b u s t w q).Bounded (2^b) :=
  ⟨fun i _ => left_bound hb u i, fun i _ => right_bound hb u i⟩

theorem tags (b : ℕ) : (trial b u s t w q).Tags := by
  refine ⟨⟨width κ b u.n, by unfold dim; omega⟩,
    ⟨width κ b u.n + 1, by unfold dim; omega⟩, ?_, ?_⟩
  · intro a _
    simp [trial, left, flatten, feature, leftRaw]
  · intro a _
    simp [trial, right, flatten, feature, rightRaw]

theorem sum_bound (hb : 0 < b) (i j : Fin u.n) (l : Fin (dim κ b u.n)) :
    ((left b u i + right b u j) l).natAbs ≤ 2*2^b := by
  rw [two_mul]
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (left_bound hb u i l) (right_bound hb u j l))

theorem modes (hb : 0 < b) (hp : 4*2^b < p) : (trial b u s t w q).Modes p := by
  intro a _ c _ a' _ c' _ he
  change mode _ (left _ _ _) + mode _ (right _ _ _) = mode _ (left _ _ _) + mode _ (right _ _ _)
  rw [← mode_add, ← mode_add]
  congr 1
  by_contra hne
  apply Paired.diff_nonzero (sum_bound u hb a c) (sum_bound u hb a' c') (p := p) (by omega) hne
  funext j
  apply sub_eq_zero.mpr
  simp only [Pi.add_apply, Int.cast_add]
  exact he j

theorem scalar_eq_iff (hb : 0 < b) (i j k : Fin u.n) :
    mode (2^b) (left b u i) + mode (2^b) (right b u j) = mode (2^b) (target b u q k) ↔
    left b u i + right b u j = target b u q k := by
  rw [← mode_add]
  exact ⟨mode_inj (sum_bound u hb i j) (fun l => (target_bound hb u q k l).trans (by omega)),
    fun he => congrArg (mode (2^b)) he⟩

theorem input_abs (i : Fin u.n) : |u.x i| ≤ ((u.n^κ : ℕ) : ℤ) := by
  rw [← Int.natCast_natAbs]
  exact_mod_cast u.mag i

theorem sum_iff (hb : 0 < b) (i j k : Fin u.n) :
    u.x i + u.x j + u.x k = 0 ↔ ∃ q : Fin (2^width κ b u.n), digit 2 q.val 0 = 0 ∧
      mode (2^b) (left b u i) + mode (2^b) (right b u j) = mode (2^b) (target b u q.val k) := by
  have hj : |-(u.x j)| ≤ ((u.n^κ : ℕ) : ℤ) := by rw [abs_neg]; exact input_abs u j
  have hd := original_difference_iff (input_abs u k) (input_abs u i) hj (capacity κ u.n hb)
  rw [carryCatalog_eq_codes] at hd
  rw [show u.x i + u.x j + u.x k = 0 ↔ -u.x j - u.x i = u.x k by omega, hd]
  simp only [scalar_eq_iff u _ hb]
  simp only [left, right, target]
  constructor
  · rintro ⟨carry, hcarry, he⟩
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hcarry
    exact ⟨⟨q, mem_range.mp (mem_filter.mp hq).1⟩, (mem_filter.mp hq).2, flatten_sum.mpr he⟩
  · rintro ⟨q, hz, he⟩
    exact ⟨_, mem_image.mpr ⟨q.val, mem_filter.mpr ⟨mem_range.mpr q.isLt, hz⟩, rfl⟩, flatten_sum.mp he⟩

theorem input_iff (hb : 0 < b) : u.yes ↔
    ∃ s t w : Fin (colors u.n), ∃ q : Fin (2^width κ b u.n),
      let T := trial b u s.val t.val w.val q.val
      ∃ i ∈ T.Ls, ∃ j ∈ T.Rs, ∃ k ∈ T.Us, T.l i + T.r j = T.u k := by
  simp only [trial, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨i, j, k, hij, hjk, hik, he⟩
    obtain ⟨s, hsi, hsj⟩ := separate hij
    obtain ⟨t, hti, htk⟩ := separate hik
    obtain ⟨w, hwj, hwk⟩ := separate hjk
    obtain ⟨q, hz, hq⟩ := (sum_iff u hb i j k).mp he
    exact ⟨s, t, w, q, i, ⟨hsi, hti⟩, j, ⟨hsj, hwj⟩, k, ⟨htk, hwk, hz⟩, hq⟩
  · rintro ⟨s, t, w, q, i, ⟨hsi, hti⟩, j, ⟨hsj, hwj⟩, k, ⟨htk, hwk, hz⟩, he⟩
    exact ⟨i, j, k, fun h => hsj (h ▸ hsi), fun h => hwk (h ▸ hwj), fun h => htk (h ▸ hti),
      (sum_iff u hb i j k).mpr ⟨q, hz, he⟩⟩

end Boost.Lift
