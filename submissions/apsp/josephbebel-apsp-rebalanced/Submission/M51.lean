module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Bool.Count
public import Mathlib.Data.List.Iterate
public import Mathlib.Data.Nat.Log
public import Submission.M32
public import Submission.M33
public import Submission.M34
public import Submission.M35
public import Submission.M46

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# Section 2.4.3, second half: Lemma 11

Few leaves contribute to a sparse set `U` of output strings.  From Section 2.4.3 on, `L = 19m`
(`N0_nineteen_mul`), and powers of 2 stand for powers of `D = 4^m`: `2^m = √D`
(`two_pow_eq_sqrt_D`), and the factor `2^{-m/9} = D^{-1/18}` is called `saving m`
(`saving_eq_D_rpow`).

* First inequality (`Lemma11.first_inequality`).  The leaves of `Leaves(U)` of order `d` number at
  most `|U| α_d`, charging each string for its leaves, and at most `β_d`, the number of all leaves
  of that order (`card_Leaves_filter_order_le`).  Sum the smaller bound over `0 ≤ d ≤ m`.
* Second inequality, for `L = 19m` (`Lemma11.second_inequality`).  Use `|U| α_d` for the orders
  `d ≤ m/9` and `β_d` for the others (`card_Leaves_le_split`).  The orders `d ≤ m/9` give
  `∑ α_d < 2^m · 2^{-m/9}` by the binomial theorem (`sum_alpha_small_orders_lt`); the orders
  `d > m/9` give `∑ β_d < 2 · 2^{-m/9} M` by equation (5) and a geometric series
  (`sum_beta_large_orders_lt`).
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

/-! ### The parameters from Section 2.4.3 on -/

/-- Section 2.4.3: "From now on, we fix L = 19m, so that N₀ = 3^{18m}". -/
theorem N0_nineteen_mul (m : ℕ) : N0 (19 * m) m = 3 ^ (18 * m) := by
  unfold N0
  congr 1
  omega

/-- `M` is positive when `m ≤ L`. -/
theorem M_pos {L m : ℕ} (hmL : m ≤ L) : 0 < M L m :=
  Nat.mul_pos (Nat.choose_pos hmL) (Nat.pow_pos (Nat.pow_pos (by decide)))

/-- `D = 4^m = 2^{2m}`. -/
private theorem D_eq_two_pow (m : ℕ) : (D m : ℝ) = (2 : ℝ) ^ (2 * m) := by
  rw [D, pow_mul]
  norm_num

/-- Section 2.4.3: "Recall that D = 4^m, so 2^m = √D". -/
theorem two_pow_eq_sqrt_D (m : ℕ) : (2 : ℝ) ^ m = Real.sqrt (D m) := by
  rw [D_eq_two_pow, pow_mul', Real.sqrt_sq (by positivity)]

/-- The factor `2^{-m/9}` of Sections 2.4.3 and 2.4.4, by which the costs of the algorithm of
Theorem 5 lie below `N²`. -/
noncomputable def saving (m : ℕ) : ℝ := (2 : ℝ) ^ (-(m : ℝ) / 9)

/-- `2^{-m/9}` is positive. -/
theorem saving_pos (m : ℕ) : 0 < saving m :=
  Real.rpow_pos_of_pos two_pos _

/-- `2^{-m/9} ≤ 1`. -/
theorem saving_le_one (m : ℕ) : saving m ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos one_le_two
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr m.cast_nonneg) (by norm_num))

/-- `2^{-m/9} · 2^{m/9} = 1`. -/
theorem saving_mul_two_rpow (m : ℕ) : saving m * (2 : ℝ) ^ ((m : ℝ) / 9) = 1 := by
  rw [saving, ← Real.rpow_add two_pos, show -(m : ℝ) / 9 + (m : ℝ) / 9 = 0 by ring, Real.rpow_zero]

/-- Section 2.4.3: "and 2^{-m/9} = D^{-1/18}." -/
theorem saving_eq_D_rpow (m : ℕ) : saving m = (D m : ℝ) ^ (-(1 / 18 : ℝ)) := by
  rw [saving, D_eq_two_pow, ← Real.rpow_natCast 2 (2 * m), ← Real.rpow_mul two_pos.le]
  congr 1
  push_cast
  ring

/-! ### The first inequality -/

/-- In the proof of Lemma 11: "We bound the number of leaves of order d in Leaves(U) in two
ways: by |U| α_d, charging each output string of U for its leaves of order d, and by β_d, the number
of all leaves of order d." Quoted again in Section 4.3: "At every order d, the pruned recursion of
Section 2.4 visits at most min{|U| α_d, β_d} leaves". -/
theorem card_Leaves_filter_order_le {L m : ℕ} (U : Finset (OutStr L))
    (hU : ∀ w ∈ U, (innerSetO w).card = m) (d : ℕ) :
    ((Leaves U).filter fun τ => order m τ = d).card ≤ min (U.card * alpha m d) (beta L m d) := by
  refine le_min ?_ ?_
  · -- Charge each output string of U for its leaves of order d.
    calc _ ≤ (U.biUnion fun w =>
            univ.filter fun τ : Leaf L => Leaf.Contributes τ w ∧ order m τ = d).card := by
          refine card_le_card fun τ hτ => ?_
          obtain ⟨hτU, hτd⟩ := mem_filter.mp hτ
          obtain ⟨w, hw, hc⟩ := mem_Leaves.mp hτU
          exact mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨mem_univ _, hc, hτd⟩⟩
      _ ≤ U.card * alpha m d :=
          card_biUnion_le_card_mul _ _ _ fun w hw =>
            (sec2_card_contributing_of_order w (hU w hw) d).le
  · -- There are only β_d leaves of order d in all.
    rcases U.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · simp [Leaves]
    have hmL : m ≤ L := by
      have h := card_le_univ (innerSetO w₀)
      rwa [hU w₀ hw₀, Fintype.card_fin] at h
    rcases le_or_gt d m with hd | hd
    · rw [← card_filter_order_eq hmL d hd]
      exact card_le_card (filter_subset_filter _ (subset_univ _))
    · -- No leaf has an order above m.
      have hempty : ((Leaves U).filter fun τ => order m τ = d) = ∅ := by
        refine filter_false_of_mem fun τ _ h => ?_
        have hle := order_le m τ
        omega
      rw [hempty]
      exact Nat.zero_le _

/-- **Lemma 11**, first inequality.  "For every set U of output strings whose inner sets have
exactly m elements, |Leaves(U)| ≤ ∑_{d=0}^{m} min{|U| α_d, β_d}". -/
theorem Lemma11.first_inequality {L m : ℕ} (U : Finset (OutStr L))
    (hU : ∀ w ∈ U, (innerSetO w).card = m) :
    (Leaves U).card ≤ ∑ d ∈ range (m + 1), min (U.card * alpha m d) (beta L m d) := by
  -- Every leaf of `Leaves(U)` has an order between 0 and m.
  have hord : ∀ τ ∈ Leaves U, 0 ≤ order m τ := by
    intro τ hτ
    obtain ⟨w, hw, hc⟩ := mem_Leaves.mp hτ
    exact order_nonneg (hU w hw) hc
  have hmaps : ∀ τ ∈ Leaves U, (order m τ).toNat ∈ range (m + 1) := by
    intro τ _
    have hle := order_le m τ
    rw [mem_range]
    omega
  -- Sum the smaller of the two bounds over the orders.
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_le_sum fun d _ => le_trans ?_ (card_Leaves_filter_order_le U hU d)
  refine card_le_card fun τ hτ => ?_
  obtain ⟨hτU, hτd⟩ := mem_filter.mp hτ
  have hnonneg := hord τ hτU
  exact mem_filter.mpr ⟨hτU, by omega⟩

/-! ### The second inequality -/

/-- Equation (5) over the reals: `β_d ≤ M 2^{-d}` for `0 ≤ d ≤ m` and `L = 19m`. -/
private theorem beta_le_M_mul (m d : ℕ) (hd : d ≤ m) :
    (beta (19 * m) m d : ℝ) ≤ (M (19 * m) m : ℝ) * (1 / 2 : ℝ) ^ d := by
  have h : (2 : ℝ) ^ d * (beta (19 * m) m d : ℝ) ≤ (M (19 * m) m : ℝ) := by
    exact_mod_cast eq_5 m d hd
  rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  linarith

/-- By (5), the orders `d ≥ a` contribute `∑ β_d ≤ M ∑_{d ≥ a} 2^{-d} < 2 · 2^{-a} M`. -/
private theorem sum_beta_lt_of_subset (m a : ℕ) (s : Finset ℕ) (hs : s ⊆ Ico a (m + 1)) :
    ((∑ d ∈ s, beta (19 * m) m d : ℕ) : ℝ) < 2 * (1 / 2 : ℝ) ^ a * (M (19 * m) m : ℝ) := by
  have hM : (0 : ℝ) < (M (19 * m) m : ℝ) := by exact_mod_cast M_pos (show m ≤ 19 * m by omega)
  push_cast
  calc ∑ d ∈ s, (beta (19 * m) m d : ℝ)
      ≤ ∑ d ∈ s, (M (19 * m) m : ℝ) * (1 / 2 : ℝ) ^ d :=
        sum_le_sum fun d hd =>
          beta_le_M_mul m d (by have := mem_Ico.mp (hs hd); omega)
    _ ≤ ∑ d ∈ Ico a (m + 1), (M (19 * m) m : ℝ) * (1 / 2 : ℝ) ^ d :=
        sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
    _ = (M (19 * m) m : ℝ) * ∑ d ∈ Ico a (m + 1), (1 / 2 : ℝ) ^ d := (mul_sum _ _ _).symm
    _ < (M (19 * m) m : ℝ) * (2 * (1 / 2 : ℝ) ^ a) :=
        mul_lt_mul_of_pos_left
          ((geom_sum_Ico_lt_of_lt_one (by norm_num) (by norm_num) a _).trans_eq (by ring)) hM
    _ = 2 * (1 / 2 : ℝ) ^ a * (M (19 * m) m : ℝ) := by ring

/-- In the proof of Lemma 11: "The orders d > m/9 contribute at most
∑_{d>m/9} β_d ≤ M ∑_{d>m/9} 2^{-d} < 2 · 2^{-m/9} M by (5)." -/
theorem sum_beta_large_orders_lt (m : ℕ) :
    ((∑ d ∈ (range (m + 1)).filter (fun d => m < 9 * d), beta (19 * m) m d : ℕ) : ℝ)
      < 2 * saving m * (M (19 * m) m : ℝ) := by
  -- The orders d > m/9 are the orders d ≥ ⌊m/9⌋ + 1.
  have hs : (range (m + 1)).filter (fun d => m < 9 * d) ⊆ Ico (m / 9 + 1) (m + 1) := by
    intro d hd
    obtain ⟨hdm, hd9⟩ := mem_filter.mp hd
    rw [mem_range] at hdm
    rw [mem_Ico]
    omega
  refine (sum_beta_lt_of_subset m (m / 9 + 1) _ hs).trans_le ?_
  have hpow : (1 / 2 : ℝ) ^ (m / 9 + 1) ≤ saving m := by
    have hfloor : (m : ℝ) ≤ 9 * ((m / 9 + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : m ≤ 9 * (m / 9 + 1))
    rw [show (1 / 2 : ℝ) ^ (m / 9 + 1) = (2 : ℝ) ^ (-((m / 9 + 1 : ℕ) : ℝ)) by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  -- Multiply `hpow` by `2` and by `M`.
  gcongr

/-- One term of the display in the proof of Lemma 11: `binom(m, d) 9^d = binom(m, d) 72^d 8^{-d}`,
which is at most `72^{m/9} binom(m, d) 8^{-d}` for `d ≤ m/9`.  The factor `1^{m-d}` makes the right
side a term of the expansion of `(1/8 + 1)^m`. -/
private theorem alpha_le (m d : ℕ) (hd : 9 * d ≤ m) :
    (alpha m d : ℝ)
      ≤ (72 : ℝ) ^ ((m : ℝ) / 9) * ((1 / 8 : ℝ) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) := by
  have hd' : (9 : ℝ) * d ≤ m := by exact_mod_cast hd
  have hpow : (72 : ℝ) ^ d ≤ (72 : ℝ) ^ ((m : ℝ) / 9) := by
    rw [← Real.rpow_natCast (72 : ℝ) d]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  calc (alpha m d : ℝ) = (72 : ℝ) ^ d * ((1 / 8 : ℝ) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) := by
        rw [alpha, one_pow, mul_one, ← mul_assoc, ← mul_pow]
        push_cast
        norm_num [mul_comm]
    _ ≤ _ := by gcongr

/-- The first two steps of the display in the proof of Lemma 11:
`∑_{d ≤ m/9} binom(m, d) 9^d ≤ 72^{m/9} ∑_{d=0}^{m} binom(m, d) 8^{-d} = 72^{m/9} (9/8)^m`. -/
private theorem sum_alpha_small_orders_le_aux (m : ℕ) :
    ((∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), alpha m d : ℕ) : ℝ)
      ≤ (72 : ℝ) ^ ((m : ℝ) / 9) * (9 / 8 : ℝ) ^ m := by
  push_cast
  calc ∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), (alpha m d : ℝ)
      ≤ ∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m),
          (72 : ℝ) ^ ((m : ℝ) / 9) * ((1 / 8 : ℝ) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) :=
        sum_le_sum fun d hd => alpha_le m d (mem_filter.mp hd).2
    _ ≤ ∑ d ∈ range (m + 1),
          (72 : ℝ) ^ ((m : ℝ) / 9) * ((1 / 8 : ℝ) ^ d * 1 ^ (m - d) * (m.choose d : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
    _ = (72 : ℝ) ^ ((m : ℝ) / 9) * (9 / 8 : ℝ) ^ m := by
        rw [← mul_sum, ← add_pow]
        norm_num

/-- The display in the proof of Lemma 11: "∑_{d ≤ m/9} binom(m, d) 9^d ≤ 72^{m/9}
∑_{d=0}^{m} binom(m, d) 8^{-d} = 72^{m/9} (9/8)^m = (72 · (9/8)^9)^{m/9} < 256^{m/9} = 2^m ·
2^{-m/9}".

NOTE.  The strict inequality needs `m ≥ 1`, which is fixed in Section 2.3.3; for `m = 0` both ends
are 1. -/
theorem sum_alpha_small_orders_lt (m : ℕ) (hm : 1 ≤ m) :
    ((∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), alpha m d : ℕ) : ℝ)
      < (2 : ℝ) ^ m * saving m := by
  have hm9 : (0 : ℝ) < (m : ℝ) / 9 := by
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    positivity
  refine (sum_alpha_small_orders_le_aux m).trans_lt ?_
  -- 72^{m/9} (9/8)^m = (72 · (9/8)^9)^{m/9}
  have hleft : (72 : ℝ) ^ ((m : ℝ) / 9) * (9 / 8 : ℝ) ^ m
      = (72 * (9 / 8 : ℝ) ^ 9) ^ ((m : ℝ) / 9) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast (9 / 8 : ℝ) 9,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (9 / 8 : ℝ) m]
    congr 2
    push_cast
    ring
  -- 256^{m/9} = 2^m · 2^{-m/9}
  have hright : (256 : ℝ) ^ ((m : ℝ) / 9) = (2 : ℝ) ^ m * saving m := by
    rw [saving, show (256 : ℝ) = (2 : ℝ) ^ ((8 : ℕ) : ℝ) by rw [Real.rpow_natCast]; norm_num,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_add (by norm_num)]
    congr 1
    push_cast
    ring
  rw [hleft, ← hright]
  -- `72 · (9/8)^9 < 208 < 256`.
  exact Real.rpow_lt_rpow (by positivity) (by norm_num) hm9

/-- The bound of `sum_alpha_small_orders_lt` with `≤`, which also holds for `m = 0`. -/
private theorem sum_alpha_small_orders_le (m : ℕ) :
    ((∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), alpha m d : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ m * saving m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [alpha, saving]
  · exact (sum_alpha_small_orders_lt m hm).le

/-- In the proof of Lemma 11: "We use |U| α_d for the orders d ≤ m/9 and β_d for the orders
d > m/9". -/
private theorem card_Leaves_le_split {L m : ℕ} (U : Finset (OutStr L))
    (hU : ∀ w ∈ U, (innerSetO w).card = m) :
    (Leaves U).card
      ≤ U.card * ∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), alpha m d
        + ∑ d ∈ (range (m + 1)).filter (fun d => m < 9 * d), beta L m d := by
  refine (Lemma11.first_inequality U hU).trans ?_
  rw [← sum_filter_add_sum_filter_not (range (m + 1)) (fun d => 9 * d ≤ m), mul_sum]
  refine add_le_add (sum_le_sum fun d _ => min_le_left _ _) ?_
  rw [filter_congr fun d _ => (not_le (a := 9 * d) (b := m))]
  exact sum_le_sum fun d _ => min_le_right _ _

/-- **Lemma 11**, second inequality.
"and if L = 19m, then |Leaves(U)| ≤ 2^{-m/9} (2^m |U| + 2M)." -/
theorem Lemma11.second_inequality {m : ℕ} (U : Finset (OutStr (19 * m)))
    (hU : ∀ w ∈ U, (innerSetO w).card = m) :
    ((Leaves U).card : ℝ) ≤ saving m * ((2 : ℝ) ^ m * (U.card : ℝ) + 2 * (M (19 * m) m : ℝ)) := by
  have hsplit : ((Leaves U).card : ℝ)
      ≤ (U.card : ℝ) * ((∑ d ∈ (range (m + 1)).filter (fun d => 9 * d ≤ m), alpha m d : ℕ) : ℝ)
        + ((∑ d ∈ (range (m + 1)).filter (fun d => m < 9 * d), beta (19 * m) m d : ℕ) : ℝ) := by
    exact_mod_cast card_Leaves_le_split U hU
  have hsmall :=
    mul_le_mul_of_nonneg_left (sum_alpha_small_orders_le m) (Nat.cast_nonneg (α := ℝ) U.card)
  have hlarge := (sum_beta_large_orders_lt m).le
  calc ((Leaves U).card : ℝ) ≤ _ := hsplit
    _ ≤ (U.card : ℝ) * ((2 : ℝ) ^ m * saving m) + 2 * saving m * (M (19 * m) m : ℝ) :=
        add_le_add hsmall hlarge
    _ = _ := by ring

/-- **Lemma 11**, both inequalities together.  "For every set U of output strings whose inner
sets have exactly m elements, |Leaves(U)| ≤ ∑_{d=0}^{m} min{|U| α_d, β_d}, and if L = 19m,
then |Leaves(U)| ≤ 2^{-m/9} (2^m |U| + 2M)." -/
theorem lemma_11 {L m : ℕ} (U : Finset (OutStr L)) (hU : ∀ w ∈ U, (innerSetO w).card = m) :
    (Leaves U).card ≤ ∑ d ∈ range (m + 1), min (U.card * alpha m d) (beta L m d)
      ∧ (L = 19 * m →
          ((Leaves U).card : ℝ)
            ≤ (2 : ℝ) ^ (-(m : ℝ) / 9) * ((2 : ℝ) ^ m * (U.card : ℝ) + 2 * (M L m : ℝ))) := by
  refine ⟨Lemma11.first_inequality U hU, ?_⟩
  rintro rfl
  exact Lemma11.second_inequality U hU

end ThreeSumApsp

end
end

section

/-!
# Section 2.4.4: the two consequences of `N ≥ D^18`

Here `L = 19m`, `D = 4^m`, `N₀ = 3^{18m}` and `K = binom(19m, m)`.

* First consequence: `K₀ N₀ ≤ K N₀ ≤ D^18 ≤ N` (`K_mul_N0_le`, `K0_mul_N0_le`), so the padding at
  most doubles `N` (`padN_le_two_mul_of_D_pow_le`).  It follows from `binom(L, m) ≤ (eL/m)^m`
  (`Nat.choose_le_exp_mul_div_pow`) and `19e · 3^18 < 4^18` (`nineteen_mul_exp_mul_three_pow_lt`).
* Second consequence, equation (6): `10^L ≤ 2^{-m/9} N N₀` (`eq_6`).  It follows from
  `10^19 · 2^{1/9} / 3^18 < 4^18` (`ten_pow_mul_two_rpow_div_three_pow_lt`), raised to the power `m`
  (`ten_pow_div_N0_le`).
-/

public section

open Finset

namespace ThreeSumApsp

/-- Section 2.4.4: "using the general bound binom(L, m) ≤ (eL/m)^m, we have
K = binom(19m, m) ≤ (19e)^m".  The general bound is `Nat.choose_le_exp_mul_div_pow`.

NOTE.  The printed bound divides by `m`.  In Lean a quotient by 0 is 0 and `0^0 = 1`, so for `m = 0`
both sides are 1 and no hypothesis `m ≥ 1` is needed. -/
theorem K_le_pow (m : ℕ) : (K (19 * m) m : ℝ) ≤ (19 * Real.exp 1) ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [K]
  · have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    have hbase : Real.exp 1 * ((19 * m : ℕ) : ℝ) / (m : ℝ) = 19 * Real.exp 1 := by
      push_cast
      field_simp
    exact hbase ▸ Nat.choose_le_exp_mul_div_pow (19 * m) m

/-- Section 2.4.4: "19e · 3^18 < 4^18". -/
theorem nineteen_mul_exp_mul_three_pow_lt : 19 * Real.exp 1 * (3 : ℝ) ^ 18 < (4 : ℝ) ^ 18 := by
  calc 19 * Real.exp 1 * (3 : ℝ) ^ 18 < 19 * 2.7182818286 * (3 : ℝ) ^ 18 := by
        gcongr
        exact Real.exp_one_lt_d9
    _ < (4 : ℝ) ^ 18 := by norm_num

/-- `4^{18m} = D^18`. -/
private theorem four_pow_eq (m : ℕ) : ((4 : ℝ) ^ 18) ^ m = (D m : ℝ) ^ 18 := by
  rw [D, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← pow_mul, mul_comm]

/-- Section 2.4.4: "so K N₀ ≤ (19e · 3^18)^m ≤ 4^{18m}", and `4^{18m} = D^18`. -/
theorem K_mul_N0_le_D_pow (m : ℕ) : K (19 * m) m * N0 (19 * m) m ≤ D m ^ 18 := by
  have hK := K_le_pow m
  have key : (K (19 * m) m : ℝ) * (N0 (19 * m) m : ℝ) ≤ (D m : ℝ) ^ 18 := by
    calc (K (19 * m) m : ℝ) * (N0 (19 * m) m : ℝ)
        ≤ (19 * Real.exp 1) ^ m * ((3 : ℝ) ^ 18) ^ m := by
          rw [N0_nineteen_mul m]
          push_cast
          rw [pow_mul]
          exact mul_le_mul_of_nonneg_right hK (by positivity)
      _ = (19 * Real.exp 1 * (3 : ℝ) ^ 18) ^ m := (mul_pow _ _ _).symm
      _ ≤ ((4 : ℝ) ^ 18) ^ m :=
          pow_le_pow_left₀ (by positivity) nineteen_mul_exp_mul_three_pow_lt.le m
      _ = (D m : ℝ) ^ 18 := four_pow_eq m
  exact_mod_cast key

/-- Section 2.4.4, the first consequence of `N ≥ D^18`: "K N₀ ≤ D^18 ≤ N." -/
theorem K_mul_N0_le (m N : ℕ) (hN : D m ^ 18 ≤ N) : K (19 * m) m * N0 (19 * m) m ≤ N :=
  (K_mul_N0_le_D_pow m).trans hN

/-- Section 2.4.4, the first consequence of `N ≥ D^18`: "and hence K₀ N₀ ≤ K N₀ ≤ D^18 ≤ N." -/
theorem K0_mul_N0_le (m N : ℕ) (hN : D m ^ 18 ≤ N) : K0 (19 * m) m * N0 (19 * m) m ≤ N :=
  (Nat.mul_le_mul_right _ (Nat.sqrt_le_self _)).trans (K_mul_N0_le m N hN)

/-- Section 2.4.4: "This means the padding at most doubles N". -/
theorem padN_le_two_mul_of_D_pow_le (m N : ℕ) (hN : D m ^ 18 ≤ N) : padN (19 * m) m N ≤ 2 * N :=
  padN_le_two_mul (19 * m) m N (K0_mul_N0_le m N hN)

/-- Section 2.4.4: "10^19 · 2^{1/9} / 3^18 < 4^18". -/
theorem ten_pow_mul_two_rpow_div_three_pow_lt :
    (10 : ℝ) ^ 19 * (2 : ℝ) ^ (1 / 9 : ℝ) / (3 : ℝ) ^ 18 < (4 : ℝ) ^ 18 := by
  have htwo : (2 : ℝ) ^ (1 / 9 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 9 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  rw [div_lt_iff₀ (by positivity)]
  calc (10 : ℝ) ^ 19 * (2 : ℝ) ^ (1 / 9 : ℝ) ≤ (10 : ℝ) ^ 19 * 2 :=
        mul_le_mul_of_nonneg_left htwo (by positivity)
    _ < (4 : ℝ) ^ 18 * (3 : ℝ) ^ 18 := by norm_num

/-- Section 2.4.4: "so 10^L · 2^{m/9} / N₀ ≤ D^18", for `L = 19m`. -/
theorem ten_pow_div_N0_le (m : ℕ) :
    (10 : ℝ) ^ (19 * m) * (2 : ℝ) ^ ((m : ℝ) / 9) / (N0 (19 * m) m : ℝ) ≤ (D m : ℝ) ^ 18 := by
  have hroot : (2 : ℝ) ^ ((m : ℝ) / 9) = ((2 : ℝ) ^ (1 / 9 : ℝ)) ^ m := by
    rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  calc (10 : ℝ) ^ (19 * m) * (2 : ℝ) ^ ((m : ℝ) / 9) / (N0 (19 * m) m : ℝ)
      = ((10 : ℝ) ^ 19 * (2 : ℝ) ^ (1 / 9 : ℝ) / (3 : ℝ) ^ 18) ^ m := by
        rw [N0_nineteen_mul m, hroot]
        push_cast
        rw [pow_mul, pow_mul, div_pow, mul_pow]
    _ ≤ ((4 : ℝ) ^ 18) ^ m := pow_le_pow_left₀ (by positivity)
        ten_pow_mul_two_rpow_div_three_pow_lt.le m
    _ = (D m : ℝ) ^ 18 := four_pow_eq m

/-- **Equation (6)**, the second consequence of `N ≥ D^18`: "10^L ≤ 2^{-m/9} N N₀", for
`L = 19m`. -/
theorem eq_6 (m N : ℕ) (hN : D m ^ 18 ≤ N) :
    (10 : ℝ) ^ (19 * m) ≤ (2 : ℝ) ^ (-(m : ℝ) / 9) * (N : ℝ) * (N0 (19 * m) m : ℝ) := by
  have hN0 : (0 : ℝ) < (N0 (19 * m) m : ℝ) := by exact_mod_cast N0_pos _ _
  have hN' : (D m : ℝ) ^ 18 ≤ (N : ℝ) := by exact_mod_cast hN
  have h := (ten_pow_div_N0_le m).trans hN'
  rw [div_le_iff₀ hN0] at h
  calc (10 : ℝ) ^ (19 * m)
      = (10 : ℝ) ^ (19 * m) * (2 : ℝ) ^ ((m : ℝ) / 9) * saving m := by
        rw [mul_assoc, mul_comm _ (saving m), saving_mul_two_rpow, mul_one]
    _ ≤ (N : ℝ) * (N0 (19 * m) m : ℝ) * saving m :=
        mul_le_mul_of_nonneg_right h (saving_pos m).le
    _ = saving m * (N : ℝ) * (N0 (19 * m) m : ℝ) := by ring

end ThreeSumApsp

end
end

section

/-!
# Section 2.4.4: the remaining minutiae and the word size

* Minutiae.  The `K₀²` subsets, the tiles and the positions of `W` number `O(N² / D^{1/18})` in all
  (`minutiae_total_le`), because `K ≤ N` (`K_le_of_D_pow_le`), there are at most `4N²/N₀` tiles
  (`card_tiles_mul_N0_le`), `|W| ≤ 2^{-m} N²`, and `N, N₀ ≥ 2^{m/9}` (`two_rpow_le_of_D_pow_le`,
  `two_rpow_le_N0`).
* Word size.  An entry of an input array is an entry of `X` or `Y` or 0 (`abs_bandArrayL_le`,
  `abs_bandArrayR_le`); an encoded number is a `±1` combination of at most `7^L` of them
  (`abs_encodingL_le`, `abs_encodingR_le`); a value of `Pruned` is a sum of at most `10^L` products
  of two encoded numbers (`abs_Pruned_le`); and `10^L ≤ N²` by equation (6) (`ten_pow_le_sq`).
-/

public section

open Finset

namespace ThreeSumApsp

/-! ### The remaining minutiae -/

/-- `2^{m/9} ≤ 2^m`. -/
private theorem two_rpow_ninth_le (m : ℕ) : (2 : ℝ) ^ ((m : ℝ) / 9) ≤ (2 : ℝ) ^ m := by
  rw [← Real.rpow_natCast]
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

/-- A number that is at least `2^{m/9}` is at least 1 after multiplication by `2^{-m/9}`. -/
private theorem one_le_saving_mul {m : ℕ} {x : ℝ} (hx : (2 : ℝ) ^ ((m : ℝ) / 9) ≤ x) :
    1 ≤ saving m * x := by
  rw [← saving_mul_two_rpow m]
  exact mul_le_mul_of_nonneg_left hx (saving_pos m).le

/-- Section 2.4.4, in "the remaining minutiae": "K ≤ N". -/
theorem K_le_of_D_pow_le (m N : ℕ) (hN : D m ^ 18 ≤ N) : K (19 * m) m ≤ N :=
  (Nat.le_mul_of_pos_right _ (N0_pos _ _)).trans (K_mul_N0_le m N hN)

/-- Section 2.4.4, in "the remaining minutiae": "there are at most 4N²/N₀ tiles", where `N` is the
padded size. -/
theorem card_tiles_mul_N0_le {L m : ℕ} (hmL : m ≤ L) (N : ℕ) :
    (tiles L m N).card * N0 L m ≤ 4 * padN L m N ^ 2 := by
  -- `N₀ ≤ K N₀² = M`, and there are at most `4N²/M` tiles.
  refine le_trans (Nat.mul_le_mul_left _ ?_) (card_tiles_mul_M_le L m N)
  calc N0 L m = 1 * N0 L m ^ 1 := by ring
    _ ≤ K L m * N0 L m ^ 2 :=
        Nat.mul_le_mul (Nat.choose_pos hmL) (Nat.pow_le_pow_right (N0_pos L m) (by norm_num))

/-- Section 2.4.4, in "the remaining minutiae": `N ≥ 2^{m/9}`. -/
theorem two_rpow_le_of_D_pow_le (m N : ℕ) (hN : D m ^ 18 ≤ N) :
    (2 : ℝ) ^ ((m : ℝ) / 9) ≤ (N : ℝ) := by
  -- `2^{m/9} ≤ 2^m ≤ 4^{18m} = D^18 ≤ N`.
  have hpow : 2 ^ m ≤ N :=
    calc 2 ^ m ≤ 4 ^ m := Nat.pow_le_pow_left (by norm_num) m
      _ ≤ (4 ^ m) ^ 18 := Nat.le_self_pow (by norm_num) _
      _ ≤ N := hN
  exact (two_rpow_ninth_le m).trans (by exact_mod_cast hpow)

/-- Section 2.4.4, in "the remaining minutiae": `N₀ ≥ 2^{m/9}`. -/
theorem two_rpow_le_N0 (m : ℕ) : (2 : ℝ) ^ ((m : ℝ) / 9) ≤ (N0 (19 * m) m : ℝ) := by
  -- `2^{m/9} ≤ 2^m ≤ 3^{18m} = N₀`.
  have hpow : 2 ^ m ≤ N0 (19 * m) m :=
    calc 2 ^ m ≤ 3 ^ m := Nat.pow_le_pow_left (by norm_num) m
      _ ≤ 3 ^ (19 * m - m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact (two_rpow_ninth_le m).trans (by exact_mod_cast hpow)

/-- The three counts of "the remaining minutiae" (Section 2.4.4), one by one: the subsets in the
table, the tiles, and the positions of `W`. -/
private theorem minutiae_parts (m N : ℕ) (W : Finset (Fin N × Fin N)) (hN : D m ^ 18 ≤ N)
    (hW : W.card * 2 ^ m ≤ N ^ 2) :
    (K (19 * m) m : ℝ) ≤ saving m * (N : ℝ) ^ 2
      ∧ ((tiles (19 * m) m N).card : ℝ) ≤ 4 * saving m * (padN (19 * m) m N : ℝ) ^ 2
      ∧ (W.card : ℝ) ≤ saving m * (N : ℝ) ^ 2 := by
  have hc := saving_pos m
  refine ⟨?_, ?_, ?_⟩
  · -- The subsets in the table: `K ≤ N ≤ 2^{-m/9} N²`.
    calc (K (19 * m) m : ℝ) ≤ N := by exact_mod_cast K_le_of_D_pow_le m N hN
      _ ≤ saving m * N * N :=
          le_mul_of_one_le_left N.cast_nonneg (one_le_saving_mul (two_rpow_le_of_D_pow_le m N hN))
      _ = saving m * (N : ℝ) ^ 2 := by ring
  · -- The tiles: at most `4N²/N₀ ≤ 4 · 2^{-m/9} N²`.
    have hT : ((tiles (19 * m) m N).card : ℝ) * N0 (19 * m) m
        ≤ 4 * (padN (19 * m) m N : ℝ) ^ 2 := by
      exact_mod_cast card_tiles_mul_N0_le (show m ≤ 19 * m by omega) N
    calc ((tiles (19 * m) m N).card : ℝ)
        ≤ (tiles (19 * m) m N).card * (saving m * N0 (19 * m) m) :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_saving_mul (two_rpow_le_N0 m))
      _ = saving m * ((tiles (19 * m) m N).card * N0 (19 * m) m) := by ring
      _ ≤ saving m * (4 * (padN (19 * m) m N : ℝ) ^ 2) := by gcongr
      _ = 4 * saving m * (padN (19 * m) m N : ℝ) ^ 2 := by ring
  · -- The positions: `|W| ≤ 2^{-m} N² ≤ 2^{-m/9} N²`.
    have hW' : (W.card : ℝ) * (2 : ℝ) ^ m ≤ (N : ℝ) ^ 2 := by exact_mod_cast hW
    calc (W.card : ℝ) = saving m * (W.card * (2 : ℝ) ^ ((m : ℝ) / 9)) := by
          rw [mul_left_comm, saving_mul_two_rpow, mul_one]
      _ ≤ saving m * (W.card * (2 : ℝ) ^ m) := by gcongr; exact two_rpow_ninth_le m
      _ ≤ saving m * (N : ℝ) ^ 2 := by gcongr

/-- Section 2.4.4: "O(L) operations per subset, per tile, and per position of W, which is
O(L 2^{-m/9} N²) in all": the number of these objects, with the `K₀²` subsets counted as at most
`K`, as the paper does ("as K ≤ N").  Here `N` is the size of the input.  The constant is
`18 = 1 + 16 + 1`, because the padding at most doubles `N`. -/
theorem minutiae_total_le (m N : ℕ) (W : Finset (Fin N × Fin N)) (hN : D m ^ 18 ≤ N)
    (hW : W.card * 2 ^ m ≤ N ^ 2) :
    ((K (19 * m) m + (tiles (19 * m) m N).card + W.card : ℕ) : ℝ)
      ≤ 18 * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 := by
  obtain ⟨hK, hT, hW'⟩ := minutiae_parts m N W hN hW
  have hc := saving_pos m
  have hpad : (padN (19 * m) m N : ℝ) ≤ 2 * (N : ℝ) := by
    exact_mod_cast padN_le_two_mul_of_D_pow_le m N hN
  have hsq : saving m * (padN (19 * m) m N : ℝ) ^ 2 ≤ saving m * (2 * (N : ℝ)) ^ 2 := by gcongr
  rw [← saving_eq_D_rpow]
  push_cast
  -- `K + |tiles| + |W| ≤ c N² + 4 c (2N)² + c N² = 18 c N²` with `c = 2^{-m/9}`.
  linarith [hK, hT, hW', hsq]

/-! ### The word size -/

/-- The subsets in the table are distinct (Section 2.3.4), so a sum over the table that selects the
subset `Q` is one of its terms or 0. -/
private theorem sum_table_eq_zero_or {L m : ℕ} {A : Type*} [AddCommMonoid A] (lay : Layout L m)
    (F : Fin (K0 L m) × Fin (K0 L m) → A) (Q : Finset (Fin L)) :
    (∑ gh, if lay.table gh = Q then F gh else 0) = 0
      ∨ ∃ gh, (∑ gh', if lay.table gh' = Q then F gh' else 0) = F gh := by
  by_cases hQ : ∃ gh, lay.table gh = Q
  · obtain ⟨gh, rfl⟩ := hQ
    exact .inr ⟨gh, by simp [lay.table_injective.eq_iff]⟩
  · exact .inl (sum_eq_zero fun gh _ => if_neg (not_exists.mp hQ gh))

/-- Section 2.4.4, word size: "The input entries are of this size, by assumption." Every entry of
the input array of a row band is an entry of `X` or 0.

NOTE.  `0 ≤ A` is needed only when `N = 0`. -/
theorem abs_bandArrayL_le {L m N : ℕ} (lay : Layout L m) {X : Matrix (Fin N) (Fin (D m)) ℤ} {A : ℤ}
    (hA : 0 ≤ A) (hX : ∀ I k, |X I k| ≤ A) (β : ℕ) (u : LeftStr L) :
    |bandArrayL lay X β u| ≤ A := by
  unfold bandArrayL arrayL bandFamilyL
  split_ifs with h
  · rcases sum_table_eq_zero_or lay (fun gh => rowBlock lay X (β * K0 L m + gh.1)) (innerSetL u)
      with hzero | ⟨gh, hgh⟩
    · rw [hzero]
      simpa using hA
    · rw [hgh]
      unfold rowBlock padRows
      split_ifs
      · exact hX _ _
      · simpa using hA
  · simpa using hA

/-- Section 2.4.4, word size: "The input entries are of this size, by assumption." Every entry of
the input array of a column band is an entry of `Y` or 0.

NOTE.  `0 ≤ B` is needed only when `N = 0`. -/
theorem abs_bandArrayR_le {L m N : ℕ} (lay : Layout L m) {Y : Matrix (Fin (D m)) (Fin N) ℤ} {B : ℤ}
    (hB : 0 ≤ B) (hY : ∀ k J, |Y k J| ≤ B) (β : ℕ) (v : RightStr L) :
    |bandArrayR lay Y β v| ≤ B := by
  unfold bandArrayR arrayR bandFamilyR
  split_ifs with h
  · rcases sum_table_eq_zero_or lay (fun gh => colBlock lay Y (β * K0 L m + gh.2)) (innerSetR v)
      with hzero | ⟨gh, hgh⟩
    · rw [hzero]
      simpa using hB
    · rw [hgh]
      unfold colBlock padCols
      split_ifs
      · exact hY _ _
      · simpa using hB
  · simpa using hB

/-- A combination of the entries of an array, with a product of coefficients 0, 1 or -1 for each
entry, is at most the number of entries times the largest absolute value of an entry. -/
theorem abs_encodeWith_le {α : Type} [Fintype α] {c : Term → α → ℤ} (hc : ∀ lam s, |c lam s| ≤ 1)
    {L : ℕ} {a : (Fin L → α) → ℤ} {A : ℤ} (ha : ∀ u, |a u| ≤ A) (τ : Leaf L) :
    |encodeWith c τ a| ≤ Fintype.card (Fin L → α) * A := by
  have h := abs_sum_mul_le univ (c := fun u => ∏ ℓ, c (τ ℓ) (u ℓ))
    (fun u _ => abs_prod_le_one _ fun ℓ _ => hc _ _) fun u _ => ha u
  simpa only [encodeWith, mul_comm, card_univ] using h

/-- Section 2.4.4, word size: "Every number in an encoding […] is a ±1 combination of at most 7^L
input entries", so its absolute value is at most `7^L` times the largest absolute value of an input
entry.  For the encoding of `a`. -/
theorem abs_encodingL_le {L : ℕ} {a : LeftStr L → ℤ} {A : ℤ} (ha : ∀ u, |a u| ≤ A) (τ : Leaf L) :
    |encodingL a τ| ≤ 7 ^ L * A := by
  have h := abs_encodeWith_le abs_phi_le_one ha τ
  rw [card_leftStr] at h
  exact_mod_cast h

/-- Section 2.4.4, word size: "Every number in an encoding […] is a ±1 combination of at most 7^L
input entries".  For the encoding of `b`. -/
theorem abs_encodingR_le {L : ℕ} {b : RightStr L → ℤ} {B : ℤ} (hb : ∀ v, |b v| ≤ B) (τ : Leaf L) :
    |encodingR b τ| ≤ 7 ^ L * B := by
  have h := abs_encodeWith_le abs_psi_le_one hb τ
  rw [card_rightStr] at h
  exact_mod_cast h

/-- Section 2.4.4, word size: "every value computed by Pruned is a sum of at most 10^L products of
two encoded numbers". -/
theorem abs_Pruned_le {n : ℕ} (encA encB : Leaf n → ℤ) (A B : ℤ) (hA : ∀ τ, |encA τ| ≤ A)
    (hB : ∀ τ, |encB τ| ≤ B) (S : Finset (OutStr n)) (w : OutStr n) :
    |Pruned n encA encB S w| ≤ 10 ^ n * (A * B) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA fun _ => Term.P0)
  have hAB : 0 ≤ A * B := mul_nonneg hA0 ((abs_nonneg _).trans (hB fun _ => Term.P0))
  -- The value is 0, or the sum over some of the `10^n` leaves of the product of the two numbers
  -- looked up there.
  rw [Pruned_eq_restrictTo_sum]
  simp only [restrictTo]
  split_ifs
  · calc |∑ τ : Leaf n with Leaf.Contributes τ w, encA τ * encB τ|
        ≤ (univ.filter fun τ : Leaf n => Leaf.Contributes τ w).card * (A * B) :=
          abs_sum_le_card_mul _ fun τ _ => by
            rw [abs_mul]
            exact mul_le_mul (hA τ) (hB τ) (abs_nonneg _) hA0
      _ ≤ 10 ^ n * (A * B) := by
          gcongr
          exact_mod_cast (card_le_univ _).trans_eq (card_vertex n)
  · rw [abs_zero]
    positivity

/-- Section 2.4.4, word size: "10^L ≤ N² by (6)", for `L = 19m` and `N ≥ D^18`. -/
theorem ten_pow_le_sq (m N : ℕ) (hN : D m ^ 18 ≤ N) : 10 ^ (19 * m) ≤ N ^ 2 := by
  -- `N₀ ≤ K N₀ ≤ N` and `2^{-m/9} ≤ 1`, so equation (6) gives `10^L ≤ N N₀ ≤ N²`.
  have hN0 : (N0 (19 * m) m : ℝ) ≤ N := by
    exact_mod_cast (Nat.le_mul_of_pos_left _ (Nat.choose_pos (by omega))).trans
      (K_mul_N0_le m N hN)
  have hc := saving_le_one m
  have hreal : (10 : ℝ) ^ (19 * m) ≤ (N : ℝ) ^ 2 :=
    calc (10 : ℝ) ^ (19 * m) ≤ saving m * N * N0 (19 * m) m := eq_6 m N hN
      _ ≤ 1 * N * N := by gcongr
      _ = (N : ℝ) ^ 2 := by ring
  exact_mod_cast hreal

end ThreeSumApsp

end
end

section

/-!
# Section 2.4.4: the algorithm of Theorem 5, its correctness and its three totals

The algorithm encodes the input arrays of all bands and then runs `Pruned(W_T)` on every tile `T`
with `W_T ≠ ∅`, where `W_T` is the set of the output strings of the wanted positions in `T`.

* Correctness (`Theorem5.correctness`): by Lemmas 10 and 7 the run on a tile returns the output of
  `Full` at the strings of `W_T`, and by Lemma 9, through the tiling, that output is the entry of
  `XY`.
* The encodings have `O(N² / D^{1/18})` entries in all, by equation (6)
  (`encodings_total_le`).
* The runs visit `O(N² / D^{1/18})` leaves in all (`Theorem5.total_leaves`): sum the second
  inequality of Lemma 11 over the tiles (`sum_card_Leaves_le`), with `∑_T |W_T| ≤ |W|`
  (`sum_card_wantedStrings_le`) and `∑_T M ≤ 4N²` (`sum_M_le`).
* The sets passed to the calls have total size at most `L + 1` times that, by Lemma 10
  (`Theorem5.total_sets`; no later proof uses this).
-/

public section

open Finset

namespace ThreeSumApsp

/-- Section 2.4.4: "Each wanted position (I, J) ∈ W lies in one tile T": the tile of a position is
one of the tiles. -/
theorem tile_mem_tiles {L m N : ℕ} (hmL : m ≤ L) (I J : Fin N) :
    (bandOf L m I, bandOf L m J) ∈ tiles L m N :=
  mem_product.mpr ⟨mem_range.mpr (bandOf_lt_numBands hmL N I I.2),
    mem_range.mpr (bandOf_lt_numBands hmL N J J.2)⟩

/-- Section 2.4.4: a wanted position "is indexed by one output string of T": its output string is in
the set `W_T` of its tile. -/
theorem outStrOfPos_mem_wantedStrings {L m N : ℕ} (lay : Layout L m) (W : Finset (Fin N × Fin N))
    {I J : Fin N} (hIJ : (I, J) ∈ W) :
    outStrOfPos lay I J ∈ wantedStrings lay W (bandOf L m I) (bandOf L m J) :=
  mem_image.mpr ⟨(I, J), mem_filter.mpr ⟨hIJ, rfl, rfl⟩, rfl⟩

/-- Section 2.4.3: the sets passed to `Pruned` "consist only of […] output strings of length L whose
inner sets […] have exactly m elements". -/
theorem card_innerSetO_of_mem_wantedStrings {L m N : ℕ} (lay : Layout L m)
    (W : Finset (Fin N × Fin N)) (β β' : ℕ) (w : OutStr L) (hw : w ∈ wantedStrings lay W β β') :
    (innerSetO w).card = m := by
  obtain ⟨IJ, -, rfl⟩ := mem_image.mp hw
  exact card_innerSetO_outStrOfPos lay IJ.1 IJ.2

/-- **Proof of Theorem 5**, correctness of the algorithm.  "for each tile T with W_T ≠ ∅,
we run Pruned(W_T), and report, for each (I, J) ∈ W, the value at its output string. This is correct
by Lemmas 9 and 10." The run on the tile of `(I, J)` reads the encodings of the input arrays of its
row band and its column band.  This holds for all `m ≤ L`. -/
theorem Theorem5.correctness {L m N : ℕ} (lay : Layout L m) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (W : Finset (Fin N × Fin N)) (I J : Fin N)
    (hIJ : (I, J) ∈ W) :
    Pruned L (encodingL (bandArrayL lay X (bandOf L m I)))
        (encodingR (bandArrayR lay Y (bandOf L m J)))
        (wantedStrings lay W (bandOf L m I) (bandOf L m J)) (outStrOfPos lay I J)
      = (X * Y) I J := by
  -- Lemma 10, with Lemma 7: `Pruned` returns the output of `Full` restricted to the set passed to
  -- it.
  rw [Pruned_eq_restrictTo_Full, restrictTo_of_mem (outStrOfPos_mem_wantedStrings lay W hIJ)]
  -- Lemma 9, through the tiling of Section 2.3.4.
  exact Full_bandArray_eq_mul lay X Y I J

/-- Theorem 5 and Section 2.4.4: "|W| ≤ N²/√D = 2^{-m} N²".  In the statements below this
hypothesis is written without a square root, as `|W| · 2^m ≤ N²`. -/
theorem le_sq_div_sqrt_D_iff (m N w : ℕ) :
    (w : ℝ) ≤ (N : ℝ) ^ 2 / Real.sqrt (D m) ↔ w * 2 ^ m ≤ N ^ 2 := by
  rw [← two_pow_eq_sqrt_D, le_div_iff₀ (by positivity)]
  exact_mod_cast Iff.rfl

/-- The number of bands times `N₀` is at most the padded size, because `K₀ ≥ 1`. -/
private theorem numBands_mul_N0_le {L m : ℕ} (hmL : m ≤ L) (N : ℕ) :
    numBands L m N * N0 L m ≤ padN L m N :=
  Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (K0_pos hmL))

/-- Section 2.4.4: "By (6), the encodings cost (2N/K₀N₀) · O(10^L) = O(2^{-m/9} N²) operations": the
encodings of the input arrays of all row bands and all column bands have at most `4 N² / D^{1/18}`
entries in all.  Here `N` is the size of the input, which the padding at most doubles. -/
theorem encodings_total_le (m N : ℕ) (hN : D m ^ 18 ≤ N) :
    ((2 * numBands (19 * m) m N * 10 ^ (19 * m) : ℕ) : ℝ)
      ≤ 4 * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 := by
  have hbands : (numBands (19 * m) m N : ℝ) * N0 (19 * m) m ≤ 2 * N := by
    exact_mod_cast (numBands_mul_N0_le (by omega) N).trans (padN_le_two_mul_of_D_pow_le m N hN)
  have heq6 : (10 : ℝ) ^ (19 * m) ≤ saving m * N * N0 (19 * m) m := eq_6 m N hN
  have hc := saving_pos m
  rw [← saving_eq_D_rpow]
  push_cast
  calc 2 * (numBands (19 * m) m N : ℝ) * 10 ^ (19 * m)
      ≤ 2 * numBands (19 * m) m N * (saving m * N * N0 (19 * m) m) := by gcongr
    _ = 2 * saving m * (N * (numBands (19 * m) m N * N0 (19 * m) m)) := by ring
    _ ≤ 2 * saving m * (N * (2 * N)) := by gcongr
    _ = 4 * saving m * (N : ℝ) ^ 2 := by ring

/-- Section 2.4.4: "Each position of W lands in one set W_T, so ∑_T |W_T| ≤ |W|". -/
theorem sum_card_wantedStrings_le {L m N : ℕ} (lay : Layout L m) (W : Finset (Fin N × Fin N)) :
    ∑ T ∈ tiles L m N, (wantedStrings lay W T.1 T.2).card ≤ W.card := by
  have hmap : ∀ IJ ∈ W, (bandOf L m IJ.1, bandOf L m IJ.2) ∈ tiles L m N := fun IJ _ =>
    tile_mem_tiles lay.hmL IJ.1 IJ.2
  rw [card_eq_sum_card_fiberwise hmap]
  refine sum_le_sum fun T _ => ?_
  refine card_image_le.trans (le_of_eq ?_)
  congr 1
  refine filter_congr fun IJ _ => ?_
  exact (Prod.ext_iff (x := (bandOf L m IJ.1, bandOf L m IJ.2)) (y := T)).symm

/-- Section 2.4.4: "there are at most 4N²/M tiles, so ∑_T M ≤ 4N²", where `N` is the padded size. -/
theorem sum_M_le (L m N : ℕ) : ∑ _T ∈ tiles L m N, M L m ≤ 4 * padN L m N ^ 2 := by
  rw [sum_const, smul_eq_mul]
  exact card_tiles_mul_M_le L m N

/-- Section 2.4.4, the display: "by Lemma 11 summed over the tiles",
`∑_T |Leaves(W_T)| ≤ 2^{-m/9} (2^m |W| + 2 ∑_T M)`. -/
theorem sum_card_Leaves_le {m N : ℕ} (lay : Layout (19 * m) m) (W : Finset (Fin N × Fin N)) :
    ((∑ T ∈ tiles (19 * m) m N, (Leaves (wantedStrings lay W T.1 T.2)).card : ℕ) : ℝ)
      ≤ saving m * ((2 : ℝ) ^ m * (W.card : ℝ)
          + 2 * ((∑ _T ∈ tiles (19 * m) m N, M (19 * m) m : ℕ) : ℝ)) := by
  have hc := saving_pos m
  have hsum : ((∑ T ∈ tiles (19 * m) m N, (wantedStrings lay W T.1 T.2).card : ℕ) : ℝ)
      ≤ (W.card : ℝ) := by
    exact_mod_cast sum_card_wantedStrings_le lay W
  push_cast at hsum ⊢
  calc ∑ T ∈ tiles (19 * m) m N, ((Leaves (wantedStrings lay W T.1 T.2)).card : ℝ)
      ≤ ∑ T ∈ tiles (19 * m) m N, saving m
          * ((2 : ℝ) ^ m * ((wantedStrings lay W T.1 T.2).card : ℝ) + 2 * (M (19 * m) m : ℝ)) :=
        sum_le_sum fun T _ =>
          Lemma11.second_inequality _ (card_innerSetO_of_mem_wantedStrings lay W T.1 T.2)
    _ = saving m
          * ((2 : ℝ) ^ m * ∑ T ∈ tiles (19 * m) m N, ((wantedStrings lay W T.1 T.2).card : ℝ)
              + 2 * ∑ _T ∈ tiles (19 * m) m N, (M (19 * m) m : ℝ)) := by
        rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ _ := by gcongr

/-- **Proof of Theorem 5**, the number of leaves in terms of the `N` and `D` of the theorem (`N` is
the size of the input, not the padded size).  Since `N ≥ D^18 ≥ K₀ N₀`, the padding at most doubles
`N`, so `2^m |W| + 2 ∑_T M ≤ N² + 32 N²`. -/
theorem Theorem5.total_leaves {m N : ℕ} (lay : Layout (19 * m) m) (W : Finset (Fin N × Fin N))
    (hN : D m ^ 18 ≤ N) (hW : W.card * 2 ^ m ≤ N ^ 2) :
    ((∑ T ∈ tiles (19 * m) m N, (Leaves (wantedStrings lay W T.1 T.2)).card : ℕ) : ℝ)
      ≤ 33 * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 := by
  have hc := saving_pos m
  have hWN : (2 : ℝ) ^ m * (W.card : ℝ) ≤ (N : ℝ) ^ 2 := by
    rw [mul_comm]
    exact_mod_cast hW
  have hM : ((∑ _T ∈ tiles (19 * m) m N, M (19 * m) m : ℕ) : ℝ) ≤ 16 * (N : ℝ) ^ 2 := by
    have hpad := Nat.pow_le_pow_left (padN_le_two_mul_of_D_pow_le m N hN) 2
    exact_mod_cast (sum_M_le (19 * m) m N).trans (by linarith)
  refine (sum_card_Leaves_le lay W).trans ?_
  rw [← saving_eq_D_rpow]
  calc saving m
          * ((2 : ℝ) ^ m * (W.card : ℝ) + 2 * ((∑ _T ∈ tiles (19 * m) m N, M (19 * m) m : ℕ) : ℝ))
      ≤ saving m * ((N : ℝ) ^ 2 + 2 * (16 * (N : ℝ) ^ 2)) := by gcongr
    _ = 33 * saving m * (N : ℝ) ^ 2 := by ring

/-- Lemma 10 summed over the tiles: the total size of the sets handled by the pruned recursions is
at most `L + 1` times the total number of leaves. -/
private theorem sum_totalSize_le {m N : ℕ} (lay : Layout (19 * m) m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (W : Finset (Fin N × Fin N)) :
    ((∑ T ∈ tiles (19 * m) m N,
        Pruned.totalSize (encodingL (bandArrayL lay X T.1)) (encodingR (bandArrayR lay Y T.2))
          (wantedStrings lay W T.1 T.2) : ℕ) : ℝ)
      ≤ ((19 * m + 1 : ℕ) : ℝ)
        * ((∑ T ∈ tiles (19 * m) m N, (Leaves (wantedStrings lay W T.1 T.2)).card : ℕ) : ℝ) := by
  have h : ∑ T ∈ tiles (19 * m) m N,
        Pruned.totalSize (encodingL (bandArrayL lay X T.1)) (encodingR (bandArrayR lay Y T.2))
          (wantedStrings lay W T.1 T.2)
      ≤ (19 * m + 1) * ∑ T ∈ tiles (19 * m) m N, (Leaves (wantedStrings lay W T.1 T.2)).card := by
    rw [mul_sum]
    exact sum_le_sum fun T _ => Lemma10.total_size _ _ _
  exact_mod_cast h

/-- **Proof of Theorem 5**, the total size of the sets, in the `N` and `D` of the theorem. -/
theorem Theorem5.total_sets {m N : ℕ} (lay : Layout (19 * m) m) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (W : Finset (Fin N × Fin N)) (hN : D m ^ 18 ≤ N)
    (hW : W.card * 2 ^ m ≤ N ^ 2) :
    ((∑ T ∈ tiles (19 * m) m N,
        Pruned.totalSize (encodingL (bandArrayL lay X T.1)) (encodingR (bandArrayR lay Y T.2))
          (wantedStrings lay W T.1 T.2) : ℕ) : ℝ)
      ≤ ((19 * m + 1 : ℕ) : ℝ) * (33 * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2) :=
  (sum_totalSize_le lay X Y W).trans
    (mul_le_mul_of_nonneg_left (Theorem5.total_leaves lay W hN hW) (Nat.cast_nonneg _))

end ThreeSumApsp

end
end

section

/-!
# After the sort: the codes of a tile are a segment (pure)

Section 2.4.4: "locate the output strings, and sort the sets W_T".  The wanted positions are (I i, J
i) for i < w.  Routine wanted gives each of them the number of its tile and the code of its output
string; routine sortWanted gives a permutation π of the numbers 0, …, w - 1 that sorts them by tile
and, within a tile, by code, and the table START of the numbers of positions in earlier tiles.  This
file shows what the rest of the program uses: the codes of tile number z stand, in the order of π,
in the places START[z], …, START[z+1] - 1; they are the strictly increasing list Spec.codesOf W_T;
and the value that the pruned recursion finds at such a place is the wanted entry of X Y.  No
program occurs here.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## A list that is sorted by a key -/

namespace Sorted

/-- A list sorted by t is the entries with t < z followed by the others. -/
theorem eq_filter_append (t : ℕ → ℕ) (z : ℕ) : ∀ (l : List ℕ), (l.Pairwise fun a b => t a ≤ t b) →
    l = (l.filter fun a => t a < z) ++ l.filter fun a => ¬ t a < z
  | [], _ => rfl
  | a :: l, h => by
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    by_cases ha : t a < z
    · rw [List.filter_cons_of_pos (by simpa using ha), List.filter_cons_of_neg (by simpa using ha),
        List.cons_append, ← eq_filter_append t z l htail]
    · have hall : ∀ b ∈ l, ¬ t b < z := fun b hb => by have := hhead b hb; omega
      rw [List.filter_cons_of_neg (by simpa using ha), List.filter_cons_of_pos (by simpa using ha),
        List.filter_eq_nil_iff.mpr (fun b hb => by simpa using hall b hb),
        List.filter_eq_self.mpr (fun b hb => by simpa using hall b hb), List.nil_append]

/-- In a list sorted by t, the entries with t = z are a segment. -/
theorem segment_eq_filter (t : ℕ → ℕ) (z : ℕ) (l : List ℕ) (h : l.Pairwise fun a b => t a ≤ t b) :
    (l.drop (l.filter fun a => t a < z).length).take
        ((l.filter fun a => t a < z + 1).length - (l.filter fun a => t a < z).length)
      = l.filter fun a => t a = z := by
  have hbelow := eq_filter_append t z l h
  have hsorted : (l.filter fun a => ¬ t a < z).Pairwise fun a b => t a ≤ t b :=
    h.sublist List.filter_sublist
  have hrest := eq_filter_append t (z + 1) _ hsorted
  have hequal : ((l.filter fun a => ¬ t a < z).filter fun a => t a < z + 1)
      = l.filter fun a => t a = z := by
    rw [List.filter_filter]
    refine List.filter_congr fun a _ => ?_
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [hequal] at hrest
  rw [List.length_filter_lt_succ, Nat.add_sub_cancel_left]
  have key : ∀ A E G : List ℕ, ((A ++ (E ++ G)).drop A.length).take E.length = E := by
    intro A E G
    rw [List.drop_left, List.take_left]
  have hl : l = (l.filter fun a => t a < z) ++ ((l.filter fun a => t a = z) ++
      (l.filter fun a => ¬ t a < z).filter fun a => ¬ t a < z + 1) := by
    rw [← hrest]
    exact hbelow
  have hmiddle := key (l.filter fun a => t a < z) (l.filter fun a => t a = z)
    ((l.filter fun a => ¬ t a < z).filter fun a => ¬ t a < z + 1)
  rw [← hl] at hmiddle
  exact hmiddle

end Sorted

/-! ## The setting -/

/-- The number of the tile of position number i. -/
def tileNo (p : Par) (I J : ℕ → ℕ) (i : ℕ) : ℕ := I i / (p.K0 * p.N0) * p.nB + J i / (p.K0 * p.N0)

/-- The code of the output string of position number i. -/
def codeNo (p : Par) (I J : ℕ → ℕ) (i : ℕ) : ℕ := outCodeOfPos p.L p.m (I i) (J i)

/-- START[z]: the number of positions in tiles with a number below z. -/
def startNo (p : Par) (w : ℕ) (I J : ℕ → ℕ) (z : ℕ) : ℕ :=
  ((List.range w).filter fun i => tileNo p I J i < z).length

/-- The codes in the places START[z], …, START[z+1] - 1 of the sorted order. -/
def tileCodes (p : Par) (w : ℕ) (I J : ℕ → ℕ) (π : List ℕ) (z : ℕ) : List ℕ :=
  ((π.drop (startNo p w I J z)).take (startNo p w I J (z + 1) - startNo p w I J z)).map
    (codeNo p I J)

/-- The set W of the wanted positions. -/
def wantedSet (N w : ℕ) (I J : ℕ → ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun q => ∃ i < w, I i = q.1 ∧ J i = q.2

/-- What is known after wanted and sortWanted: w different positions, and a permutation that sorts
them by tile and code. -/
structure SortedPre (p : Par) (w : ℕ) (I J : ℕ → ℕ) (π : List ℕ) : Prop where
  hmL : p.m ≤ p.L
  hI : ∀ i < w, I i < p.N
  hJ : ∀ i < w, J i < p.N
  inj : ∀ i < w, ∀ j < w, I i = I j → J i = J j → i = j
  perm : π.Perm (List.range w)
  sorted : (π.map fun i => tileNo p I J i * 10 ^ p.L + codeNo p I J i).Pairwise (· ≤ ·)

variable {p : Par} {w : ℕ} {I J : ℕ → ℕ} {π : List ℕ}

/-- The number of a tile is below nT. -/
theorem tileNo_lt_nT (hmL : p.m ≤ p.L) {i : ℕ} (hI : I i < p.N) (hJ : J i < p.N) :
    tileNo p I J i < p.nT :=
  Nat.mul_add_lt_mul (bandOf_lt_numBands hmL p.N _ hI) (bandOf_lt_numBands hmL p.N _ hJ)

/-- A code is below 10^L. -/
theorem codeNo_lt_pow (hmL : p.m ≤ p.L) (i : ℕ) : codeNo p I J i < 10 ^ p.L := by
  rw [codeNo, ← codeO_outStrOfPos hmL]
  exact codeO_lt _

/-- No position lies in a tile with a number below 0. -/
theorem startNo_zero (p : Par) (w : ℕ) (I J : ℕ → ℕ) : startNo p w I J 0 = 0 := by
  simp [startNo]

/-- START[z + 1] counts the positions of tile z as well. -/
theorem startNo_succ (p : Par) (w : ℕ) (I J : ℕ → ℕ) (z : ℕ) :
    startNo p w I J (z + 1)
      = startNo p w I J z + ((List.range w).filter fun i => tileNo p I J i = z).length :=
  List.length_filter_lt_succ _ z _

/-- The table START increases. -/
theorem startNo_mono (p : Par) (w : ℕ) (I J : ℕ → ℕ) (z : ℕ) :
    startNo p w I J z ≤ startNo p w I J (z + 1) := by
  rw [startNo_succ]
  omega

namespace SortedPre

/-! ## Tiles and codes -/

/-- The number of a band is below nB. -/
theorem band_lt (h : SortedPre p w I J π) {x : ℕ} (hx : x < p.N) : x / (p.K0 * p.N0) < p.nB :=
  bandOf_lt_numBands h.hmL p.N x hx

/-- The number of a tile is below nT. -/
theorem tileNo_lt (h : SortedPre p w I J π) {i : ℕ} (hi : i < w) : tileNo p I J i < p.nT :=
  tileNo_lt_nT h.hmL (h.hI i hi) (h.hJ i hi)

/-- The code of a position is the code of its output string. -/
theorem decodeO_codeNo (h : SortedPre p w I J π) (i : ℕ) :
    decodeO p.L (codeNo p I J i) = outStrOfPos (stdLayout h.hmL) (I i) (J i) := by
  rw [codeNo, ← codeO_outStrOfPos h.hmL, decodeO_codeO]

/-- A code is below 10^L. -/
theorem codeNo_lt (h : SortedPre p w I J π) (i : ℕ) : codeNo p I J i < 10 ^ p.L :=
  codeNo_lt_pow h.hmL i

/-- Two positions of the same tile with the same code have the same number. -/
theorem index_eq (h : SortedPre p w I J π) {i j : ℕ} (hi : i < w) (hj : j < w)
    (ht : tileNo p I J i = tileNo p I J j)
    (hc : codeNo p I J i = codeNo p I J j) : i = j := by
  obtain ⟨hbandI, hbandJ⟩ :=
    Nat.mul_add_inj_of_lt (h.band_lt (h.hJ i hi)) (h.band_lt (h.hJ j hj)) ht
  have hstring : outStrOfPos (stdLayout h.hmL) (I i) (J i)
      = outStrOfPos (stdLayout h.hmL) (I j) (J j) := by
    rw [← h.decodeO_codeNo, ← h.decodeO_codeNo, hc]
  obtain ⟨hrow, hcol⟩ := outStrOfPos_injective (stdLayout h.hmL) _ _ _ _ hbandI hbandJ hstring
  exact h.inj i hi j hj hrow hcol

/-- π lists the numbers below w. -/
theorem mem_iff (h : SortedPre p w I J π) {i : ℕ} : i ∈ π ↔ i < w := by
  rw [h.perm.mem_iff, List.mem_range]

/-- π has w entries. -/
theorem length_eq (h : SortedPre p w I J π) : π.length = w := by
  rw [h.perm.length_eq, List.length_range]

/-- No number occurs twice in π. -/
theorem nodup (h : SortedPre p w I J π) : π.Nodup := h.perm.symm.nodup List.nodup_range

/-- π is sorted by tile. -/
theorem sorted_tile (h : SortedPre p w I J π) :
    π.Pairwise fun a b => tileNo p I J a ≤ tileNo p I J b := by
  refine (List.pairwise_map.mp h.sorted).imp fun {a b} hab => ?_
  by_contra hlt
  have htiles : (tileNo p I J b + 1) * 10 ^ p.L ≤ tileNo p I J a * 10 ^ p.L :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at htiles
  have hcode := h.codeNo_lt b
  omega

/-- START[z] is also the number of entries of π in tiles with a number below z. -/
theorem length_filter_lt (h : SortedPre p w I J π) (z : ℕ) :
    (π.filter fun i => tileNo p I J i < z).length = startNo p w I J z :=
  (h.perm.filter _).length_eq

/-- The numbers of the positions of tile z, in the sorted order, are a segment of π. -/
theorem segment (h : SortedPre p w I J π) (z : ℕ) :
    (π.drop (startNo p w I J z)).take (startNo p w I J (z + 1) - startNo p w I J z)
      = π.filter fun i => tileNo p I J i = z := by
  rw [← h.length_filter_lt, ← h.length_filter_lt]
  exact Sorted.segment_eq_filter _ z π h.sorted_tile

/-- The codes of tile z are the codes of the entries of π in tile z. -/
theorem tileCodes_eq (h : SortedPre p w I J π) (z : ℕ) :
    tileCodes p w I J π z = (π.filter fun i => tileNo p I J i = z).map (codeNo p I J) := by
  rw [tileCodes, h.segment]

/-- The codes of tile z are the codes of the positions in tile z. -/
theorem mem_tileCodes (h : SortedPre p w I J π) {z c : ℕ} :
    c ∈ tileCodes p w I J π z ↔ ∃ i < w, tileNo p I J i = z ∧ codeNo p I J i = c := by
  simp only [h.tileCodes_eq, List.mem_map, List.mem_filter, h.mem_iff, decide_eq_true_eq]
  exact ⟨fun ⟨i, ⟨hi, ht⟩, hc⟩ => ⟨i, hi, ht, hc⟩, fun ⟨i, hi, ht, hc⟩ => ⟨i, ⟨hi, ht⟩, hc⟩⟩

/-! ## The table START -/

/-- All w positions lie in tiles with a number below nT. -/
theorem startNo_last (h : SortedPre p w I J π) : startNo p w I J p.nT = w := by
  rw [startNo, List.filter_eq_self.mpr, List.length_range]
  intro i hi
  simpa using h.tileNo_lt (List.mem_range.mp hi)

/-! ## The codes of a tile -/

/-- Tile z has START[z + 1] - START[z] codes. -/
theorem length_tileCodes (h : SortedPre p w I J π) (z : ℕ) :
    (tileCodes p w I J π z).length = startNo p w I J (z + 1) - startNo p w I J z := by
  rw [h.tileCodes_eq, List.length_map, startNo_succ, Nat.add_sub_cancel_left]
  exact (h.perm.filter _).length_eq

/-- The codes of a tile are below 10^L. -/
theorem tileCodes_lt (h : SortedPre p w I J π) (z : ℕ) :
    ∀ x ∈ tileCodes p w I J π z, x < 10 ^ p.L := by
  intro x hx
  obtain ⟨i, -, -, rfl⟩ := h.mem_tileCodes.mp hx
  exact h.codeNo_lt i

/-- The codes of a tile are strictly increasing. -/
theorem tileCodes_sorted (h : SortedPre p w I J π) (z : ℕ) :
    (tileCodes p w I J π z).Pairwise (· < ·) := by
  rw [h.tileCodes_eq, List.pairwise_map]
  have hpairs : (π.filter fun i => tileNo p I J i = z).Pairwise fun a b =>
      tileNo p I J a * 10 ^ p.L + codeNo p I J a ≤ tileNo p I J b * 10 ^ p.L + codeNo p I J b
        ∧ a ≠ b :=
    ((List.pairwise_map.mp h.sorted).and h.nodup).sublist List.filter_sublist
  refine hpairs.imp_of_mem fun {a b} ha hb hab => ?_
  obtain ⟨haπ, haz⟩ := List.mem_filter.mp ha
  obtain ⟨hbπ, hbz⟩ := List.mem_filter.mp hb
  have htileA : tileNo p I J a = z := by simpa using haz
  have htileB : tileNo p I J b = z := by simpa using hbz
  obtain ⟨hle, hne⟩ := hab
  rw [htileA, htileB] at hle
  have hne' : codeNo p I J a ≠ codeNo p I J b := fun hc =>
    hne (h.index_eq (h.mem_iff.mp haπ) (h.mem_iff.mp hbπ) (htileA.trans htileB.symm) hc)
  omega

/-- The codes of the tile (β, β') are the increasing list of the codes of the set W_T. -/
theorem tileCodes_eq_codesOf (h : SortedPre p w I J π) {β β' : ℕ} (hβ' : β' < p.nB) :
    tileCodes p w I J π (β * p.nB + β')
      = codesOf (wantedStrings (stdLayout h.hmL) (wantedSet p.N w I J) β β') := by
  refine (h.tileCodes_sorted _).eq_of_mem_iff (pairwise_codesOf _) fun c => ?_
  rw [h.mem_tileCodes, mem_codesOf]
  simp only [wantedStrings, Finset.mem_image, Finset.mem_filter, wantedSet, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨i, hi, ht, rfl⟩
    obtain ⟨hbandI, hbandJ⟩ := Nat.mul_add_inj_of_lt (h.band_lt (h.hJ i hi)) hβ' ht
    refine ⟨_, ⟨(⟨I i, h.hI i hi⟩, ⟨J i, h.hJ i hi⟩), ⟨⟨i, hi, rfl, rfl⟩, hbandI, hbandJ⟩, rfl⟩, ?_⟩
    exact codeO_outStrOfPos h.hmL (I i) (J i)
  · rintro ⟨s, ⟨⟨I', J'⟩, ⟨⟨i, hi, hrow, hcol⟩, hbandI, hbandJ⟩, rfl⟩, rfl⟩
    simp only at hrow hcol hbandI hbandJ
    refine ⟨i, hi, ?_, ?_⟩
    · rw [tileNo, hrow, hcol]
      change bandOf p.L p.m I' * p.nB + bandOf p.L p.m J' = _
      rw [hbandI, hbandJ]
    · rw [codeNo, hrow, hcol]
      exact (codeO_outStrOfPos h.hmL I' J').symm

/-- The place START[z] + k of the sorted order holds the position whose code is the k-th code of
tile z. -/
theorem getElem_tileCodes (h : SortedPre p w I J π) (z : ℕ) {k : ℕ}
    (hk : k < (tileCodes p w I J π z).length) :
    ∃ hlt : startNo p w I J z + k < π.length,
      (tileCodes p w I J π z)[k] = codeNo p I J π[startNo p w I J z + k] ∧
        tileNo p I J π[startNo p w I J z + k] = z := by
  have hk' : k < ((π.drop (startNo p w I J z)).take
      (startNo p w I J (z + 1) - startNo p w I J z)).length := by
    simpa [tileCodes] using hk
  have hlt : startNo p w I J z + k < π.length := by
    rw [List.length_take, List.length_drop] at hk'
    omega
  have hentry : ((π.drop (startNo p w I J z)).take (startNo p w I J (z + 1) - startNo p w I J z))[k]
      = π[startNo p w I J z + k] := by
    rw [List.getElem_take, List.getElem_drop]
  refine ⟨hlt, ?_, ?_⟩
  · simp only [tileCodes, List.getElem_map, hentry]
  · have hmem : π[startNo p w I J z + k] ∈ π.filter fun i => tileNo p I J i = z := by
      rw [← h.segment, ← hentry]
      exact List.getElem_mem _
    simpa using (List.mem_filter.mp hmem).2

/-! ## The value -/

/-- The value that the pruned recursion on the tile (β, β') finds at the k-th code of the tile is
the entry of X Y at the position whose number stands at the place START[z] + k of the sorted order,
where z = β nB + β' is the number of the tile (β, β'). -/
theorem tile_value (h : SortedPre p w I J π) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) {β β' : ℕ} (hβ' : β' < p.nB) {k i : ℕ}
    (hk : k < (tileCodes p w I J π (β * p.nB + β')).length)
    (hi : π[startNo p w I J (β * p.nB + β') + k]? = some i) (hiw : i < w) :
    (prunedList (arrT (encodingL (bandArrayL (stdLayout h.hmL) X β)))
        (arrT (encodingR (bandArrayR (stdLayout h.hmL) Y β'))) p.L 0
        (tileCodes p w I J π (β * p.nB + β'))).getD k 0
      = (X * Y) ⟨I i, h.hI i hiw⟩ ⟨J i, h.hJ i hiw⟩ := by
  obtain ⟨hlt, hcode, htile⟩ := h.getElem_tileCodes _ hk
  rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hi
  rw [hi] at hcode htile
  obtain ⟨hbandI, hbandJ⟩ := Nat.mul_add_inj_of_lt (h.band_lt (h.hJ i hiw)) hβ' htile
  have hW : ((⟨I i, h.hI i hiw⟩, ⟨J i, h.hJ i hiw⟩) : Fin p.N × Fin p.N) ∈ wantedSet p.N w I J := by
    simp only [wantedSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, hiw, rfl, rfl⟩
  have hvalue := Theorem5.correctness (stdLayout h.hmL) X Y (wantedSet p.N w I J) ⟨I i, h.hI i hiw⟩
    ⟨J i, h.hJ i hiw⟩ hW
  have hbandI' : bandOf p.L p.m (I i) = β := hbandI
  have hbandJ' : bandOf p.L p.m (J i) = β' := hbandJ
  simp only [hbandI', hbandJ'] at hvalue
  have hk' : k < (codesOf (wantedStrings (stdLayout h.hmL) (wantedSet p.N w I J) β β')).length := by
    rw [← h.tileCodes_eq_codesOf hβ']
    exact hk
  have hcode' : (codesOf (wantedStrings (stdLayout h.hmL) (wantedSet p.N w I J) β β'))[k]
      = codeNo p I J i := by
    rw [← hcode]
    congr 1
    exact (h.tileCodes_eq_codesOf hβ').symm
  rw [h.tileCodes_eq_codesOf hβ', prunedList_root, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hk', Option.map_some, Option.getD_some, hcode', h.decodeO_codeNo]
  exact hvalue

/-- The pruned recursion on a tile returns one value for each code. -/
theorem length_prunedList (h : SortedPre p w I J π) (EA EB : Leaf p.L → ℤ) {β β' : ℕ}
    (hβ' : β' < p.nB) :
    (prunedList (arrT EA) (arrT EB) p.L 0 (tileCodes p w I J π (β * p.nB + β'))).length
      = (tileCodes p w I J π (β * p.nB + β')).length := by
  rw [h.tileCodes_eq_codesOf hβ', prunedList_root, List.length_map]

/-- Every place of the sorted order lies in the segment of one tile. -/
theorem exists_place (h : SortedPre p w I J π) {i : ℕ} (hi : i < w) :
    ∃ β < p.nB, ∃ β' < p.nB, ∃ k < (tileCodes p w I J π (β * p.nB + β')).length,
      i = startNo p w I J (β * p.nB + β') + k := by
  -- START increases from 0 to w, so i lies between two consecutive entries.
  have key : ∀ n, i < startNo p w I J n →
      ∃ z < n, startNo p w I J z ≤ i ∧ i < startNo p w I J (z + 1) := by
    intro n
    induction n with
    | zero =>
      intro hzero
      rw [startNo_zero] at hzero
      omega
    | succ n ih =>
      intro hlt
      by_cases hearlier : i < startNo p w I J n
      · obtain ⟨z, hz, hz'⟩ := ih hearlier
        exact ⟨z, by omega, hz'⟩
      · exact ⟨n, by omega, by omega, hlt⟩
  obtain ⟨z, hz, hfrom, hto⟩ := key p.nT (by rw [h.startNo_last]; exact hi)
  have hz' : z < p.nB * p.nB := hz
  have hnB : 0 < p.nB := by
    rcases Nat.eq_zero_or_pos p.nB with hzero | hzero
    · rw [hzero] at hz'
      omega
    · exact hzero
  have hdec : z / p.nB * p.nB + z % p.nB = z := Nat.div_add_mod' z p.nB
  refine ⟨z / p.nB, Nat.div_lt_of_lt_mul hz', z % p.nB, Nat.mod_lt _ hnB, i - startNo p w I J z, ?_,
    ?_⟩
  · rw [hdec, h.length_tileCodes]
    omega
  · rw [hdec]
    omega

end SortedPre

end Light.Sec2

end
end

section

/-!
# Theorem 5: an instance of the task, in the terms of Section 2

An instance of the thin matrix product is given by lists in the memory. This file reads them as the
matrices X and Y and the set W of Section 2, and has the facts that link the two descriptions.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-- The first matrix of an instance. -/
def ThinX (x : ThinInst) (m : ℕ) : Matrix (Fin x.N) (Fin (D m)) ℤ :=
  fun i j => x.X.getD (i * D m + j) 0

/-- The second matrix of an instance. -/
def ThinY (x : ThinInst) (m : ℕ) : Matrix (Fin (D m)) (Fin x.N) ℤ :=
  fun i j => x.Y.getD (i * x.N + j) 0

/-- The set of the wanted positions of an instance. -/
def ThinW (x : ThinInst) : Finset (Fin x.N × Fin x.N) :=
  Finset.univ.filter fun q => ((q.1 : ℕ), (q.2 : ℕ)) ∈ x.WI.zip x.WJ

/-- The regime of Theorem 5, in terms of the sizes: D = 4^m with m ≥ 1, N ≥ D^18, and at
most N²/√D wanted positions. -/
structure Regime (N D w m : ℕ) : Prop where
  hm : 1 ≤ m
  hD : D = 4 ^ m
  hN : D ^ 18 ≤ N
  hw : w * 2 ^ m ≤ N ^ 2

/-- N ≥ D^18, with D written as the paper's D = 4^m. -/
theorem Regime.pow_le {N D w m : ℕ} (h : Regime N D w m) : ThreeSumApsp.D m ^ 18 ≤ N := by
  have hN := h.hN
  rwa [h.hD] at hN

/-- The sizes are in the regime of Theorem 5, for some m. -/
def InRegime (N D w : ℕ) : Prop := ∃ m : ℕ, Regime N D w m

/-- The regime of Theorem 5, for an instance. -/
abbrev Regime5 (x : ThinInst) (m : ℕ) : Prop := Regime x.N x.D x.w m

/-- The row of the wanted position number i. -/
def thinI (x : ThinInst) (i : ℕ) : ℕ := x.WI.getD i 0

/-- The column of the wanted position number i. -/
def thinJ (x : ThinInst) (i : ℕ) : ℕ := x.WJ.getD i 0

variable {x : ThinInst} {m : ℕ} {μ : ℕ → ℤ} {fr : ℕ}

/-- A list of n k numbers in the memory is an n × k matrix, row by row. -/
theorem matAt_getD {n k a : ℕ} {l : List ℤ} (h : Seg μ a l) (hlen : l.length = n * k) :
    MatAt μ a (fun (i : Fin n) (j : Fin k) => l.getD (i * k + j) 0) := fun i j => by
  rw [Nat.add_assoc]
  exact h.getD (hlen ▸ Nat.mul_add_lt_mul i.isLt j.isLt) 0

/-- The first matrix lies in the memory, row by row. -/
theorem matAt_thinX (hD : x.D = 4 ^ m) (hpre : x.Pre μ fr) : MatAt μ x.x (ThinX x m) :=
  matAt_getD hpre.segX (hpre.lenX.trans (by rw [hD]; rfl))

/-- The second matrix lies in the memory, row by row. -/
theorem matAt_thinY (hD : x.D = 4 ^ m) (hpre : x.Pre μ fr) : MatAt μ x.y (ThinY x m) :=
  matAt_getD hpre.segY (hpre.lenY.trans (by rw [hD]; rfl))

/-- The entries of the first matrix are bounded by U. -/
theorem abs_thinX_le (hpre : x.Pre μ fr) (i : Fin x.N) (j : Fin (D m)) : |ThinX x m i j| ≤ x.U := by
  exact hpre.leX.abs_getD_le (by positivity) _

/-- The entries of the second matrix are bounded by U. -/
theorem abs_thinY_le (hpre : x.Pre μ fr) (i : Fin (D m)) (j : Fin x.N) : |ThinY x m i j| ≤ x.U := by
  exact hpre.leY.abs_getD_le (by positivity) _

/-- The entry asked for by the task is the entry of the product of the two matrices. -/
theorem thinEntry_eq_mul (hD : x.D = 4 ^ m) (I J : Fin x.N) :
    thinEntry x.N x.D x.X x.Y I J = (ThinX x m * ThinY x m) I J := by
  have hDm : x.D = D m := hD
  unfold thinEntry
  rw [hDm, List.sum_map_range, Finset.sum_range, Matrix.mul_apply]
  rfl

section positions

variable {i : ℕ}

/-- A number of a wanted position is an index of the list of the rows. -/
theorem _root_.Light.ThinInst.Pre.lt_lenWI (hpre : x.Pre μ fr) (hi : i < x.w) : i < x.WI.length :=
  hi.trans_eq hpre.lenWI.symm

/-- A number of a wanted position is an index of the list of the columns. -/
theorem _root_.Light.ThinInst.Pre.lt_lenWJ (hpre : x.Pre μ fr) (hi : i < x.w) : i < x.WJ.length :=
  hi.trans_eq hpre.lenWJ.symm

/-- A number of a wanted position is an index of the list of the positions. -/
theorem _root_.Light.ThinInst.Pre.lt_lenZip (hpre : x.Pre μ fr) (hi : i < x.w) :
    i < (x.WI.zip x.WJ).length := by
  simp [hpre.lenWI, hpre.lenWJ, hi]

theorem thinI_eq (h : i < x.WI.length) : thinI x i = x.WI[i] := List.getD_eq_getElem _ _ h

theorem thinJ_eq (h : i < x.WJ.length) : thinJ x i = x.WJ[i] := List.getD_eq_getElem _ _ h

/-- The rows of the wanted positions are rows of the matrix. -/
theorem thinI_lt (hpre : x.Pre μ fr) (hi : i < x.w) : thinI x i < x.N := by
  rw [thinI_eq (hpre.lt_lenWI hi)]
  exact hpre.ltWI _ (List.getElem_mem _)

/-- The columns of the wanted positions are columns of the matrix. -/
theorem thinJ_lt (hpre : x.Pre μ fr) (hi : i < x.w) : thinJ x i < x.N := by
  rw [thinJ_eq (hpre.lt_lenWJ hi)]
  exact hpre.ltWJ _ (List.getElem_mem _)

/-- The rows of the wanted positions, in the memory. -/
theorem mem_thinI (hpre : x.Pre μ fr) (hi : i < x.w) : μ (x.wi + i) = (thinI x i : ℕ) := by
  rw [thinI_eq (hpre.lt_lenWI hi), hpre.segWI i (by simpa using hpre.lt_lenWI hi),
    List.getElem_map]

/-- The columns of the wanted positions, in the memory. -/
theorem mem_thinJ (hpre : x.Pre μ fr) (hi : i < x.w) : μ (x.wj + i) = (thinJ x i : ℕ) := by
  rw [thinJ_eq (hpre.lt_lenWJ hi), hpre.segWJ i (by simpa using hpre.lt_lenWJ hi),
    List.getElem_map]

end positions

/-- The wanted positions are different. -/
theorem thin_inj (hpre : x.Pre μ fr) :
    ∀ i < x.w, ∀ j < x.w, thinI x i = thinI x j → thinJ x i = thinJ x j → i = j := by
  intro i hi j hj hrow hcol
  rw [thinI_eq (hpre.lt_lenWI hi), thinI_eq (hpre.lt_lenWI hj)] at hrow
  rw [thinJ_eq (hpre.lt_lenWJ hi), thinJ_eq (hpre.lt_lenWJ hj)] at hcol
  refine (hpre.nodup.getElem_inj_iff (hi := hpre.lt_lenZip hi) (hj := hpre.lt_lenZip hj)).1 ?_
  rw [List.getElem_zip, List.getElem_zip, hrow, hcol]

/-- The set of the wanted positions, from the two functions. -/
theorem thinW_eq_wantedSet (hpre : x.Pre μ fr) :
    ThinW x = wantedSet x.N x.w (thinI x) (thinJ x) := by
  ext q
  simp only [ThinW, wantedSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem h
    have hi' : i < x.WI.length ∧ i < x.WJ.length := by simpa using hi
    rw [List.getElem_zip] at he
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    exact ⟨i, by rw [← hpre.lenWI]; exact hi'.1, by rw [thinI_eq hi'.1, e1],
      by rw [thinJ_eq hi'.2, e2]⟩
  · rintro ⟨i, hi, e1, e2⟩
    rw [thinI_eq (hpre.lt_lenWI hi)] at e1
    rw [thinJ_eq (hpre.lt_lenWJ hi)] at e2
    have : ((q.1 : ℕ), (q.2 : ℕ)) = (x.WI.zip x.WJ)[i]'(hpre.lt_lenZip hi) := by
      rw [List.getElem_zip, e1, e2]
    rw [this]
    exact List.getElem_mem _

/-- There is one answer for each wanted position. -/
theorem length_thinOut (hpre : x.Pre μ fr) : (thinOut x.N x.D x.X x.Y x.WI x.WJ).length = x.w := by
  simp [thinOut, hpre.lenWI, hpre.lenWJ]

/-- The answer number i. -/
theorem getD_thinOut (hpre : x.Pre μ fr) {i : ℕ} (hi : i < x.w) :
    (thinOut x.N x.D x.X x.Y x.WI x.WJ).getD i 0
      = thinEntry x.N x.D x.X x.Y (thinI x i) (thinJ x i) := by
  rw [thinI_eq (hpre.lt_lenWI hi), thinJ_eq (hpre.lt_lenWJ hi)]
  unfold thinOut
  rw [List.getD_eq_getElem _ _ (by simpa using hpre.lt_lenZip hi), List.getElem_map,
    List.getElem_zip]

end Light.Sec2

end
end

section

/-!
# The wanted entries of a thin matrix product, as inner products

X is an N × D matrix at the address x and Y a D × N matrix at y, both row by row, with entries of
absolute value at most U; the cells from wi and from wj on hold the rows and the columns of w wanted
positions.  thinBrute(N, D, w, U, x, y, wi, wj, out, fr) computes every wanted entry (XY)[I, J] as
the inner product of row I of X and column J of Y, and writes it to the cells from out on.  It is
right on every instance for which D U² fits in a word, so that no partial sum overflows; it is what
the solver of Theorem 5 falls back to outside the regime of the theorem.  At most
40 (w + 1) (D + 1) steps.

bruteInner_spec treats the inner product: after t rounds the sum holds the first t terms
(brutePartial), which stay within a word (abs_brutePartial_le).  bruteRound_spec treats one wanted
position, and thinBrute_spec the loop over the positions.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Brute

/-- Local 10 of thinBrute: the number of the position. -/
abbrev Pos : ℕ := 10
/-- Local 11 of thinBrute: the index t of the inner product. -/
abbrev Idx : ℕ := 11
/-- Local 12 of thinBrute: the address of X[I, t]. -/
abbrev CellX : ℕ := 12
/-- Local 13 of thinBrute: the address of Y[t, J]. -/
abbrev CellY : ℕ := 13
/-- Local 14 of thinBrute: the sum. -/
abbrev Sum : ℕ := 14

end Brute

open ThinArg Brute

/-- The inner product. -/
def bruteInner : Stmt :=
  .while (v Idx <' v Cols) (
    .set Sum (v Sum +' M (v CellX) *' M (v CellY)) ;;
    .set CellX (v CellX +' k 1) ;;
    .set CellY (v CellY +' v Rows) ;;
    .set Idx (v Idx +' k 1))

/-- One wanted position: the inner product, the store, and the step to the next position. -/
def bruteRound : Stmt :=
  .set Idx (k 0) ;;
  .set CellX (v AdrX +' M (v AdrWI +' v Pos) *' v Cols) ;;
  .set CellY (v AdrY +' M (v AdrWJ +' v Pos)) ;;
  .set Sum (k 0) ;;
  bruteInner ;;
  .store (v AdrOut +' v Pos) (v Sum) ;;
  .set Pos (v Pos +' k 1)

/-- thinBrute(N, D, w, U, x, y, wi, wj, out, fr). -/
def thinBruteBody : Stmt :=
  .while (v Pos <' v Wanted) bruteRound

/-- The locals of thinBrute: the arguments, the number i of the position, the index t, the two
addresses px and py, and the sum s.  In the place of U stands whatever number u has been passed: the
program never reads it. -/
def bruteLocs (x : ThinInst) (u : ℤ) (fr i t px py : ℕ) (s : ℤ) : List ℤ :=
  [(x.N : ℤ), (x.D : ℤ), (x.w : ℤ), u, (x.x : ℤ), (x.y : ℤ), (x.wi : ℤ), (x.wj : ℤ), (x.out : ℤ),
    (fr : ℤ), (i : ℤ), (t : ℤ), (px : ℤ), (py : ℤ), s]

/-! ## The partial sums -/

/-- The first n terms of the inner product. -/
def brutePartial (N D : ℕ) (X Y : List ℤ) (I J n : ℕ) : ℤ :=
  ((List.range n).map fun t => X.getD (I * D + t) 0 * Y.getD (t * N + J) 0).sum

/-- One more term. -/
theorem brutePartial_succ (N D : ℕ) (X Y : List ℤ) (I J n : ℕ) :
    brutePartial N D X Y I J (n + 1)
      = brutePartial N D X Y I J n + X.getD (I * D + n) 0 * Y.getD (n * N + J) 0 := by
  simp [brutePartial, List.range_succ]

/-- A term of the inner product is at most U². -/
theorem abs_bruteTerm_le {X Y : List ℤ} {U : ℕ} (hX : AbsLe X U) (hY : AbsLe Y U) (a b : ℕ) :
    |X.getD a 0 * Y.getD b 0| ≤ (U * U : ℕ) := by
  rw [abs_mul]
  push_cast
  exact mul_le_mul (hX.abs_getD_le (by positivity) a) (hY.abs_getD_le (by positivity) b)
    (abs_nonneg _) (by positivity)

/-- The first n terms add up to at most n U². -/
theorem abs_brutePartial_le {N D : ℕ} {X Y : List ℤ} {U : ℕ} (hX : AbsLe X U) (hY : AbsLe Y U)
    (I J n : ℕ) : |brutePartial N D X Y I J n| ≤ n * (U * U : ℕ) := by
  induction n with
  | zero => simp [brutePartial]
  | succ n ih =>
    rw [brutePartial_succ]
    calc |brutePartial N D X Y I J n + X.getD (I * D + n) 0 * Y.getD (n * N + J) 0|
        ≤ |brutePartial N D X Y I J n| + |X.getD (I * D + n) 0 * Y.getD (n * N + J) 0| :=
          abs_add_le _ _
      _ ≤ n * (U * U : ℕ) + (U * U : ℕ) := add_le_add ih (abs_bruteTerm_le hX hY _ _)
      _ = ((n + 1 : ℕ) : ℤ) * (U * U : ℕ) := by push_cast; ring

/-! ## The program -/

/-- **The inner product** of row I of X and column J of Y. -/
theorem bruteInner_spec (std : Std lim) (x : ThinInst) {μ : ℕ → ℤ} {fr i I J : ℕ} {u : ℤ}
    (segX : Seg μ x.x x.X) (segY : Seg μ x.y x.Y) (lX : x.X.length = x.N * x.D)
    (lY : x.Y.length = x.D * x.N) (bX : AbsLe x.X x.U) (bY : AbsLe x.Y x.U) (hI : I < x.N)
    (hJ : J < x.N) (roomX : x.x + x.N * x.D < lim.space) (roomY : x.y + x.D * x.N + x.N < lim.space)
    (hword : ((x.D * (x.U * x.U) : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d bruteInner ⟨frame (bruteLocs x u fr i 0 (x.x + I * x.D) (x.y + J) 0), μ⟩
      (24 * x.D + 4) fun σ' => σ' = ⟨frame (bruteLocs x u fr i x.D (x.x + I * x.D + x.D)
        (x.y + x.D * x.N + J) (brutePartial x.N x.D x.X x.Y I J x.D)), μ⟩ := by
  have hw := std.space_le
  have h100 := std.const_le
  have hID := Nat.mul_add_le_mul hI (le_refl x.D)
  unfold bruteInner
  refine Ends.whileBlock (fun t σ => σ = ⟨frame (bruteLocs x u fr i t (x.x + I * x.D + t)
    (x.y + t * x.N + J) (brutePartial x.N x.D x.X x.Y I J t)), μ⟩) x.D
    (by simp [brutePartial]) ?round ?done
  case round =>
    rintro t _ ht rfl
    have htN := Nat.mul_add_le_mul ht (le_refl x.N)
    have rX : μ (x.x + I * x.D + t) = x.X.getD (I * x.D + t) 0 := by
      rw [Nat.add_assoc]
      exact segX.getD (by omega) 0
    have rY : μ (x.y + t * x.N + J) = x.Y.getD (t * x.N + J) 0 := by
      rw [Nat.add_assoc]
      exact segY.getD (by omega) 0
    have hmono : ∀ n ≤ x.D, ((n : ℤ) * (x.U * x.U : ℕ)) ≤ lim.word := fun n hn =>
      le_trans (by exact_mod_cast Nat.mul_le_mul_right (x.U * x.U) hn) hword
    have hsum := abs_le.mp ((abs_brutePartial_le (N := x.N) (D := x.D) bX bY I J (t + 1)).trans
      (by exact_mod_cast hmono (t + 1) (by omega)))
    have hterm := abs_le.mp ((abs_bruteTerm_le bX bY (I * x.D + t) (t * x.N + J)).trans
      (by simpa using hmono 1 (by omega)))
    have hnext := brutePartial_succ x.N x.D x.X x.Y I J t
    rw [hnext] at hsum
    generalize x.X.getD (I * x.D + t) 0 = a, x.Y.getD (t * x.N + J) 0 = b at *
    generalize hpx : x.x + I * x.D + t = px at *
    generalize hpy : x.y + t * x.N + J = py at *
    have hpx' : (px : ℤ) + 1 = x.x + I * x.D + (t + 1) := by rw [← hpx]; push_cast; ring
    have hpy' : (py : ℤ) + x.N = x.y + (t + 1) * x.N + J := by rw [← hpy]; push_cast; ring
    exact ⟨by simp, by simp [bruteLocs]; omega,
      by light_side [bruteLocs, rX, rY],
      by simp [bruteLocs, update_frame_setLocal, rX, rY, hnext, hpx', hpy']⟩
  case done =>
    rintro _ rfl
    exact ⟨by simp, by simp [bruteLocs], rfl⟩

/-- Before position i: the locals are as in bruteLocs, with anything in the scratch locals, the
entries of the positions before i are in the output, and nothing else has changed. -/
def BruteInv (x : ThinInst) (μ : ℕ → ℤ) (u : ℤ) (fr i : ℕ) (σ : State) : Prop :=
  ∃ (t px py : ℕ) (s : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame (bruteLocs x u fr i t px py s), μ'⟩
    ∧ (∀ j < i, μ' (x.out + j) = thinEntry x.N x.D x.X x.Y (thinI x j) (thinJ x j))
    ∧ SameOutside μ μ' x.out x.w

/-- **One wanted position.** -/
theorem bruteRound_spec (std : Std lim) {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ} {u : ℤ}
    (hpre : x.Pre μ fr) (hsp : fr + x.N + 1 ≤ lim.space)
    (hword : ((x.D * (x.U * x.U) : ℕ) : ℤ) ≤ lim.word) {i : ℕ} (hi : i < x.w) {σ : State}
    (h : BruteInv x μ u fr i σ) :
    Ends lim P d bruteRound σ (24 * x.D + 33) (BruteInv x μ u fr (i + 1)) := by
  obtain ⟨t, px, py, s, μ', rfl, hdone, hfr⟩ := h
  have hw := std.space_le
  have h100 := std.const_le
  have hbelow := And.intro hpre.belowX (And.intro hpre.belowY (And.intro hpre.belowWI
    (And.intro hpre.belowWJ hpre.belowOut)))
  have hI := thinI_lt hpre hi
  have hJ := thinJ_lt hpre hi
  have segX : Seg μ' x.x x.X :=
    hpre.segX.of_sameOutside hfr (by rw [hpre.lenX]; exact hpre.apartX.symm)
  have segY : Seg μ' x.y x.Y :=
    hpre.segY.of_sameOutside hfr (by rw [hpre.lenY]; exact hpre.apartY.symm)
  have rI : μ' (x.wi + i) = (thinI x i : ℕ) := by
    rw [hfr _ (by rcases hpre.apartWI with h | h <;> omega)]
    exact mem_thinI hpre hi
  have rJ : μ' (x.wj + i) = (thinJ x i : ℕ) := by
    rw [hfr _ (by rcases hpre.apartWJ with h | h <;> omega)]
    exact mem_thinJ hpre hi
  have hID := Nat.mul_add_le_mul hI (le_refl x.D)
  have hND : x.N ≤ x.D * x.N := Nat.le_mul_of_pos_left _ hpre.D_pos
  unfold bruteRound bruteLocs
  -- t := 0; px := x + mem[wi + i] * D; py := y + mem[wj + i]; s := 0
  light_set 0
  light_set (x.x + thinI x i * x.D : ℕ) using rI
  light_set (x.y + thinJ x i : ℕ) using rJ
  light_set 0
  -- the inner product
  refine Ends.next (24 * x.D + 4) ((bruteInner_spec std x (i := i) segX segY hpre.lenX hpre.lenY
    hpre.leX hpre.leY hI hJ (by omega) (by omega) hword).mono le_rfl ?_)
  rintro _ rfl
  unfold bruteLocs
  -- mem[out + i] := s; i := i + 1
  light_store (x.out + i) (brutePartial x.N x.D x.X x.Y (thinI x i) (thinJ x i) x.D)
  light_set (i + 1 : ℕ)
  refine ⟨_, _, _, _, _, rfl, fun j hj => ?_,
    hfr.update ⟨by omega, by omega⟩ _⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · rw [Function.update_of_ne (by omega)]
    exact hdone j hlt
  · rw [Function.update_self]
    rfl

/-- **The brute force is right on every instance** for which D U² fits in a word.  It needs N + 1
cells above the free pointer only as room for addresses that are formed and never used. -/
theorem thinBrute_spec (std : Std lim) (x : ThinInst) (μ : ℕ → ℤ) (fr : ℕ) (u : ℤ)
    (hpre : x.Pre μ fr) (hsp : fr + x.N + 1 ≤ lim.space)
    (hword : ((x.D * (x.U * x.U) : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d thinBruteBody
      ⟨frame [(x.N : ℤ), (x.D : ℤ), (x.w : ℤ), u, (x.x : ℤ), (x.y : ℤ), (x.wi : ℤ), (x.wj : ℤ),
        (x.out : ℤ), (fr : ℤ)], μ⟩
      (40 * ((x.w + 1) * (x.D + 1))) fun σ' => thinTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  unfold thinBruteBody
  refine Ends.whileConst (BruteInv x μ u fr) x.w (24 * x.D + 33) ?start ?round ?done ?time
  case start =>
    exact ⟨0, 0, 0, 0, μ, by rw [← frame_append_zeros _ 5]; rfl, fun j hj => absurd hj (by omega),
      SameOutside.refl⟩
  case round =>
    intro i σ hi h
    refine ⟨?_, ?_, bruteRound_spec std hpre hsp hword hi h⟩ <;>
      obtain ⟨t, px, py, s, μ', rfl, -, -⟩ := h
    · simp
    · simpa [bruteLocs] using hi
  case done =>
    rintro _ ⟨t, px, py, s, μ', rfl, hdone, hfr⟩
    refine ⟨by simp, by simp [bruteLocs], fun i hi => ?_, fun a ha => hfr a ha.2⟩
    have hi' : i < x.w := by rwa [length_thinOut hpre] at hi
    change μ' (x.out + i) = _
    rw [hdone i hi', ← getD_thinOut hpre hi', List.getD_eq_getElem _ _ hi]
  case time =>
    have hleft : x.w * (4 + (24 * x.D + 33)) = 24 * (x.w * x.D) + 37 * x.w := by ring
    have hright : (x.w + 1) * (x.D + 1) = x.w * x.D + x.w + x.D + 1 := by ring
    simp
    omega

end Light.Sec2

end
end

section

/-!
# The regime of Theorem 5

"Let D ≥ 4 be a power of four and N ≥ D^18 … a set W of at most N²/√D positions".  The procedure
regime(N, D, w), where w is the number of positions in W, tests whether the sizes of an instance are
in this regime.  It returns the exponent m with D = 4^m if they are, and 0 if they are not.  With
√D = 2^m, the condition on W reads w 2^m ≤ N².

The program has these parts, each with its own lemma.  regimeExp multiplies by four until D is
reached, which gives the only candidate m = ⌈log₄ D⌉ together with 4^m and 2^m = √D.  regimePow
compares D^18 with N by at most eighteen multiplications, none of which exceeds N D (but for the
first product, which is D).  regimeTests combines the four tests, the last two of which are
regimeSizes.  That the candidate is the only one is RegimeAnswer.zero.
-/

@[expose] public section

namespace Light.Sec2

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The number r is the exponent m of the regime if the sizes are in the regime, and 0 if not. -/
def RegimeAnswer (N D w : ℕ) (r : ℤ) : Prop :=
  (∃ m : ℕ, Regime N D w m ∧ r = m) ∨ (r = 0 ∧ ¬ InRegime N D w)

/-- regime(N, D, w) changes no cell.  It returns m if 1 ≤ m, D = 4^m, D^18 ≤ N and w 2^m ≤ N², and
0 if there is no such m. -/
def RegimeSpec (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (N D w : ℕ) (μ : ℕ → ℤ), ((4 * D + N * D + w * D + N * N + 100 : ℕ) : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth →
    Meets lim P pRegime d [N, D, w] μ (c * (D + 1)) fun r μ' => μ' = μ ∧ RegimeAnswer N D w r

/-! ## The local variables -/

namespace RegimeLocal

/-- The argument N. -/
abbrev Rows : ℕ := 0
/-- The argument D. -/
abbrev Cols : ℕ := 1
/-- The argument w. -/
abbrev Wanted : ℕ := 2
/-- The power 4^m. -/
abbrev PowFour : ℕ := 3
/-- The power 2^m. -/
abbrev PowTwo : ℕ := 4
/-- The exponent m. -/
abbrev Expo : ℕ := 5
/-- The result. -/
abbrev Result : ℕ := 6
/-- A power of D. -/
abbrev Power : ℕ := 7
/-- The exponent of that power. -/
abbrev Count : ℕ := 8
/-- 1 as long as no power of D has exceeded N, then 0. -/
abbrev Fits : ℕ := 9

end RegimeLocal

open RegimeLocal

/-! ## The text -/

/-- The search for the exponent m, with 4^m and 2^m. -/
def regimeExp : Stmt :=
  .while (v PowFour <' v Cols) (
    .set PowFour (v PowFour *' k 4) ;;
    .set PowTwo (v PowTwo *' k 2) ;;
    .set Expo (v Expo +' k 1))

/-- One round of regimePow: if the next power of D exceeds N, give up; if not, go on to it. -/
def regimePowRound : Stmt :=
  .ite (v Rows <' v Power *' v Cols)
    (.set Fits (k 0) ;; .set Count (k 18))
    (.set Power (v Power *' v Cols) ;; .set Count (v Count +' k 1))

/-- The test D^18 ≤ N: the power of D is at most N unless it is D^0. -/
def regimePow : Stmt :=
  .set Power (k 1) ;;
  .set Count (k 0) ;;
  .set Fits (k 1) ;;
  .while (v Count <' k 18) regimePowRound

/-- The last two tests, after regimePow: D^18 ≤ N and w 2^m ≤ N².  If both hold, the result becomes
m. -/
def regimeSizes : Stmt :=
  .ite (v Fits =' k 1)
    (.ite (v Rows *' v Rows <' v Wanted *' v PowTwo) .skip (.set Result (v Expo)))
    .skip

/-- The four tests: 4^m = D, m ≥ 1, D^18 ≤ N and w 2^m ≤ N².  If all hold, the result becomes m. -/
def regimeTests : Stmt :=
  .ite (v PowFour =' v Cols)
    (.ite (k 0 <' v Expo) (regimePow ;; regimeSizes) .skip)
    .skip

/-- regime(N, D, w). -/
def regimeBody : Stmt :=
  .set PowFour (k 1) ;;
  .set PowTwo (k 1) ;;
  .set Expo (k 0) ;;
  regimeExp ;;
  .set Result (k 0) ;;
  regimeTests ;;
  .set Rows (v Result)

/-- The constant of the running time. -/
def cRegime : ℕ := 400

/-! ## What the procedure returns -/

/-- The only candidate for the exponent is ⌈log₄ D⌉: if it fails one of the tests, the sizes are not
in the regime. -/
theorem RegimeAnswer.zero {N D w : ℕ} (h : ¬ Regime N D w (Nat.clog 4 D)) :
    RegimeAnswer N D w 0 := by
  refine Or.inr ⟨rfl, ?_⟩
  rintro ⟨m, reg⟩
  obtain rfl : m = Nat.clog 4 D := by rw [reg.hD, Nat.clog_pow 4 m (by norm_num)]
  exact h reg

/-! ## The exponent -/

/-- regimeExp ends with 4^m, 2^m and m in the locals 3, 4 and 5, for m = ⌈log₄ D⌉. -/
theorem regimeExp_spec (N D w : ℕ) (hword : ((4 * D + 100 : ℕ) : ℤ) ≤ lim.word) (μ : ℕ → ℤ) :
    Ends lim P d regimeExp ⟨frame [(N : ℤ), D, w, 1, 1, 0], μ⟩ (16 * Nat.clog 4 D + 4) fun σ' =>
      σ' = ⟨frame [(N : ℤ), D, w, ((4 ^ Nat.clog 4 D : ℕ) : ℤ), ((2 ^ Nat.clog 4 D : ℕ) : ℤ),
        (Nat.clog 4 D : ℕ)], μ⟩ := by
  push_cast at hword
  -- while p < D: p := 4 p; r := 2 r; m := m + 1.  Before round i: p = 4^i, r = 2^i, m = i.
  refine Ends.whileBlock
    (fun i σ => σ = ⟨frame [(N : ℤ), D, w, ((4 ^ i : ℕ) : ℤ), ((2 ^ i : ℕ) : ℤ), (i : ℕ)], μ⟩)
    (Nat.clog 4 D) (by simp) ?round ?done
  case round =>
    rintro i _ hi rfl
    have hlt : 4 ^ i < D := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 hi
    have hroot : 2 ^ i ≤ 4 ^ i := Nat.pow_le_pow_left (by omega) i
    have hexp : i < 4 ^ i := Nat.lt_pow_self (by norm_num)
    rw [pow_succ 4 i, pow_succ 2 i]
    generalize 4 ^ i = p at *
    generalize 2 ^ i = r at *
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    have hle := Nat.le_pow_clog (b := 4) (by norm_num) D
    generalize 4 ^ Nat.clog 4 D = p at *
    exact ⟨by light_side, by light_side, rfl⟩

/-! ## The eighteenth power -/

/-- The states of the loop of regimePow.  The memory and the locals below 7 are as at the start.
Either the loop is still counting: local 8 is an exponent j ≤ 18, local 7 is D^j, which is at most N
unless j = 0, and local 9 is 1.  Or it has stopped because a power exceeded N: local 8 is 18 and
local 9 is 0. -/
def PowInv (N D : ℕ) (loc μ : ℕ → ℤ) (σ : State) : Prop :=
  σ.mem = μ ∧ (∀ x < 7, σ.loc x = loc x) ∧
    ((∃ j : ℕ, j ≤ 18 ∧ σ.loc 8 = j ∧ σ.loc 9 = 1 ∧ σ.loc 7 = ((D ^ j : ℕ) : ℤ) ∧
        (j = 0 ∨ D ^ j ≤ N)) ∨
      (σ.loc 8 = 18 ∧ σ.loc 9 = 0 ∧ N < D ^ 18))

/-- A round of regimePow keeps PowInv and brings local 8 closer to 18. -/
theorem regimePowRound_spec {N D : ℕ} (hD : 1 ≤ D)
    (hword : (4 * D + N * D + 100 : ℤ) ≤ lim.word) {μ loc : ℕ → ℤ} (e0 : loc 0 = N)
    (e1 : loc 1 = D) {σ : State} (hinv : PowInv N D loc μ σ) (htest : (v 8 <' k 18).Holds σ) :
    Ends lim P d regimePowRound σ 14 fun σ' =>
      PowInv N D loc μ σ' ∧ 18 - (σ'.loc 8).toNat < 18 - (σ.loc 8).toNat := by
  unfold regimePowRound Rows Cols Power Count Fits
  obtain ⟨loc', μ'⟩ := σ
  obtain ⟨hmem, hkept, hcase⟩ := hinv
  dsimp only at hmem hkept hcase
  subst hmem
  have hN := (hkept 0 (by omega)).trans e0
  have hDloc := (hkept 1 (by omega)).trans e1
  obtain ⟨j, -, hexp, hok, hpow, hle⟩ | ⟨hexp, -, -⟩ := hcase
  swap
  · simp [hexp] at htest
  have hj : j < 18 := by simpa [hexp] using htest
  have hnext : D ^ j * D ≤ 4 * D + N * D := by
    rcases hle with rfl | hle
    · simp
      omega
    · exact (Nat.mul_le_mul_right D hle).trans (Nat.le_add_left _ _)
  have hsucc : D ^ (j + 1) = D ^ j * D := pow_succ D j
  have hmono : D ^ (j + 1) ≤ D ^ 18 := Nat.pow_le_pow_right hD hj
  generalize D ^ j = q at *
  have hnextZ : (q : ℤ) * D ≤ 4 * D + N * D := by exact_mod_cast hnext
  have hq0 : (0 : ℤ) ≤ (q : ℤ) * D := by positivity
  have hsafe : (v 0 <' v 7 *' v 1).Safe lim ⟨loc', μ'⟩ := by
    simp [hpow, hDloc, abs_le, -abs_mul]
    omega
  by_cases hlt : N < q * D
  · -- ok := 0; j := 18
    have hltZ : (N : ℤ) < q * D := by exact_mod_cast hlt
    refine Ends.block (.ite_pos ⟨by simp; omega, ⟨rfl, fun x hx => ?_,
      Or.inr ⟨by simp, by simp, by omega⟩⟩, by simp [hexp]; omega⟩
      (by simp [hN, hpow, hDloc]; omega) hsafe)
    simp only [Stmt.after, Function.update_apply]
    split_ifs <;> first | omega | exact hkept x hx
  · -- q := q D; j := j + 1
    have hgeZ : (q : ℤ) * D ≤ N := by exact_mod_cast not_lt.1 hlt
    refine Ends.block (.ite_neg ⟨by light_side [hpow, hDloc, hexp],
      ⟨rfl, fun x hx => ?_, Or.inl ⟨j + 1, hj, by simp [hexp], by simp [hok],
        by simp [hpow, hDloc, hsucc], Or.inr (by omega)⟩⟩, by simp [hexp]; omega⟩
      (by simp [hN, hpow, hDloc]; omega) hsafe)
    simp only [Stmt.after, Function.update_apply]
    split_ifs <;> first | omega | exact hkept x hx

/-- regimePow leaves the memory and the locals below 7 as they are.  Afterwards local 9 is 1 if
D^18 ≤ N and 0 if not. -/
theorem regimePow_spec (N D : ℕ) (hD : 1 ≤ D)
    (hword : ((4 * D + N * D + 100 : ℕ) : ℤ) ≤ lim.word) (μ : ℕ → ℤ) (loc : ℕ → ℤ)
    (e0 : loc 0 = N) (e1 : loc 1 = D) :
    Ends lim P d regimePow ⟨loc, μ⟩ 334 fun σ' =>
      σ'.mem = μ ∧ (∀ x < 7, σ'.loc x = loc x) ∧
        ((σ'.loc 9 = 1 ∧ D ^ 18 ≤ N) ∨ (σ'.loc 9 = 0 ∧ N < D ^ 18)) := by
  push_cast at hword
  have hND : (0 : ℤ) ≤ (N : ℤ) * D := by positivity
  unfold regimePow Power Count Fits
  -- q := 1; j := 0; ok := 1
  refine Ends.setThen (Ends.setThen (Ends.setThen ?_))
  -- while j < 18: one round
  refine Ends.whileVariant (PowInv N D loc μ) (fun σ => 18 - (σ.loc 8).toNat) 14
    ?start ?safe (fun σ => regimePowRound_spec hD hword e0 e1) ?done (by simp)
  case start =>
    refine ⟨rfl, fun x hx => ?_, Or.inl ⟨0, by omega, by simp, by simp, by simp, Or.inl rfl⟩⟩
    simp only [Function.update_apply]
    split_ifs <;> omega
  case safe =>
    rintro σ -
    light_side
  case done =>
    rintro ⟨loc', μ'⟩ ⟨hmem, hkept, hcase⟩ htest
    dsimp only at hmem hkept hcase
    obtain ⟨j, hj, hexp, hok, -, hle⟩ | ⟨-, hok, hlt⟩ := hcase
    · obtain rfl : j = 18 := by
        have : ¬ j < 18 := by simpa [hexp] using htest
        omega
      exact ⟨hmem, hkept, Or.inl ⟨hok, by omega⟩⟩
    · exact ⟨hmem, hkept, Or.inr ⟨hok, hlt⟩⟩

/-! ## The four tests -/

/-- regimeSizes, started after the first two tests have succeeded and regimePow has run, puts the
answer into local 6. -/
theorem regimeSizes_spec {N D w : ℕ} (hword : (w * D + N * N + 100 : ℤ) ≤ lim.word)
    (hm : 0 < Nat.clog 4 D) (hD : D = 4 ^ Nat.clog 4 D) {loc μ : ℕ → ℤ} (hN : loc 0 = N)
    (hwanted : loc 2 = w) (hroot : loc 4 = ((2 ^ Nat.clog 4 D : ℕ) : ℤ))
    (hexp : loc 5 = (Nat.clog 4 D : ℕ)) (hres : loc 6 = 0)
    (hpow : (loc 9 = 1 ∧ D ^ 18 ≤ N) ∨ (loc 9 = 0 ∧ N < D ^ 18)) :
    Ends lim P d regimeSizes ⟨loc, μ⟩ 14 fun σ' =>
      σ'.mem = μ ∧ RegimeAnswer N D w (σ'.loc 6) := by
  have hwD : (0 : ℤ) ≤ (w : ℤ) * D := by positivity
  have hNN : (0 : ℤ) ≤ (N : ℤ) * N := by positivity
  have hno : ¬ Regime N D w (Nat.clog 4 D) → RegimeAnswer N D w (loc 6) :=
    fun h => hres.symm ▸ .zero h
  have hwr : w * 2 ^ Nat.clog 4 D ≤ w * D := by
    conv_rhs => rw [hD]
    exact Nat.mul_le_mul_left w (Nat.pow_le_pow_left (by omega) _)
  -- if ok = 1
  refine Ends.iteLast (fun hok => ?_) (fun hok => Ends.skip ⟨rfl, hno fun h => ?_⟩)
    (by simp; omega)
  swap
  · obtain ⟨hone, -⟩ | ⟨-, hlt⟩ := hpow
    · exact hok (by simpa using hone)
    · exact absurd h.hN (by omega)
  have hpow18 : D ^ 18 ≤ N := by
    obtain ⟨-, hle⟩ | ⟨hzero, -⟩ := hpow
    · exact hle
    · simp [hzero] at hok
  -- if N N < w r then skip else result := m
  obtain ⟨r, hr⟩ : ∃ r, 2 ^ Nat.clog 4 D = r := ⟨_, rfl⟩
  rw [hr] at hroot hwr
  have hwrZ : (w : ℤ) * r ≤ w * D := by exact_mod_cast hwr
  have hwr0 : (0 : ℤ) ≤ (w : ℤ) * r := by positivity
  refine Ends.iteLast (fun hmany => Ends.skip ⟨rfl, hno fun h => ?_⟩)
    (fun hmany => Ends.setLast ⟨rfl, Or.inl ⟨_, ⟨hm, hD, hpow18, ?_⟩, by simp [hexp]⟩⟩)
    (by light_side [hN, hwanted, hroot])
  · have hlt : (N : ℤ) * N < w * r := by simpa [hN, hwanted, hroot] using hmany
    have hle := h.hw
    rw [hr, pow_two] at hle
    exact absurd hle (not_le.2 (by exact_mod_cast hlt))
  · have hle : ¬ (N : ℤ) * N < w * r := by simpa [hN, hwanted, hroot] using hmany
    rw [hr, pow_two]
    exact_mod_cast not_lt.1 hle

/-- regimeTests, started with 4^m, 2^m and m for m = ⌈log₄ D⌉ in the locals 3 to 5 and with 0 in
local 6, puts the answer into local 6. -/
theorem regimeTests_spec (N D w : ℕ)
    (hword : ((4 * D + N * D + w * D + N * N + 100 : ℕ) : ℤ) ≤ lim.word) (μ : ℕ → ℤ) :
    Ends lim P d regimeTests
      ⟨frame [(N : ℤ), D, w, ((4 ^ Nat.clog 4 D : ℕ) : ℤ), ((2 ^ Nat.clog 4 D : ℕ) : ℤ),
        (Nat.clog 4 D : ℕ), 0], μ⟩ 356
      fun σ' => σ'.mem = μ ∧ RegimeAnswer N D w (σ'.loc 6) := by
  push_cast at hword
  have hND : (0 : ℤ) ≤ (N : ℤ) * D := by positivity
  have hwD : (0 : ℤ) ≤ (w : ℤ) * D := by positivity
  have hNN : (0 : ℤ) ≤ (N : ℤ) * N := by positivity
  -- if p = D
  refine Ends.iteLast (fun hfour => ?_) fun hfour =>
    Ends.skip ⟨rfl, .zero fun reg =>
      hfour (by simpa using congrArg (Nat.cast (R := ℤ)) reg.hD.symm)⟩
  have hD : D = 4 ^ Nat.clog 4 D := by
    have : ((4 ^ Nat.clog 4 D : ℕ) : ℤ) = D := by simpa using hfour
    exact_mod_cast this.symm
  -- if 0 < m
  refine Ends.iteLast (fun hpos => ?_) fun hpos =>
    Ends.skip ⟨rfl, .zero fun reg => hpos (by simpa using Nat.lt_of_succ_le reg.hm)⟩
  have hm : 0 < Nat.clog 4 D := by simpa using hpos
  -- the test D^18 ≤ N
  light_piece (regimePow_spec N D (hD ▸ Nat.pow_pos (by norm_num)) (by push_cast; omega) μ _
    (by simp) (by simp)) with ⟨loc', μ'⟩ ⟨hmem, hkept, hpow⟩
  dsimp only at hmem hkept hpow
  subst hmem
  -- the last two tests
  exact (regimeSizes_spec (by omega) hm hD (by simpa using hkept 0 (by omega))
    (by simpa using hkept 2 (by omega)) (by simpa using hkept 4 (by omega))
    (by simpa using hkept 5 (by omega)) (by simpa using hkept 6 (by omega)) hpow).mono
      (by simp) fun _ h => h

/-! ## The whole procedure -/

/-- **regime** meets its specification. -/
theorem regime_entry (hP : P[pRegime]? = some regimeBody) : RegimeSpec lim P cRegime := by
  unfold cRegime
  intro N D w μ hword d _
  refine .of_body hP ?_
  have hexp : Nat.clog 4 D ≤ D := Nat.clog_le_of_le_pow (Nat.lt_pow_self (by norm_num)).le
  have hword' := hword
  push_cast at hword'
  have hND : (0 : ℤ) ≤ (N : ℤ) * D := by positivity
  have hwD : (0 : ℤ) ≤ (w : ℤ) * D := by positivity
  have hNN : (0 : ℤ) ≤ (N : ℤ) * N := by positivity
  -- p := 1; r := 1; m := 0
  light_set 1
  light_set 1
  light_set 0
  -- the search for the exponent
  refine Ends.next _ ((regimeExp_spec N D w (by push_cast; omega) μ).mono le_rfl ?_)
    (by simp; omega)
  rintro _ rfl
  -- result := 0
  light_set 0
  -- the four tests
  refine Ends.next _ ((regimeTests_spec N D w hword μ).mono le_rfl ?_) (by simp; omega)
  rintro ⟨loc', μ'⟩ ⟨hmem, hanswer⟩
  -- return result
  exact Ends.setLast ⟨hmem, by simpa using hanswer⟩ (by simp) (by simp; omega)

end Light.Sec2

end
end

section

/-!
# Theorem 5 in the light language: the limits

Section 2.4.4, "Word size": all numbers that the algorithm forms have polynomially many values, so
they fit in a word; the same holds for the addresses.  This file has no program in it.  For L = 19m,
D = 4^m with m ≥ 1, N ≥ D^18 and w wanted positions with w · 2^m ≤ N² it shows:

* the input, the output and the work area together have at most N^4 cells (`cells_le_pow_four`);
* the powers b^{L+1} with b ≤ 10 are at most N³, and the square of the number of bands is at most
  N^4 (`pow_succ_le_cube`, `numBands_succ_sq_le`).
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-- The parameters of Theorem 5: L = 19m. -/
def thm5Par (m N : ℕ) : Par := ⟨19 * m, m, N⟩

section facts

variable {m N : ℕ}

/-- N ≥ 4^18. -/
theorem four_pow_eighteen_le (hm : 1 ≤ m) (hN : D m ^ 18 ≤ N) : 4 ^ 18 ≤ N :=
  (Nat.pow_le_pow_left (show 4 ≤ D m from by
    unfold D
    calc 4 = 4 ^ 1 := rfl
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm) 18).trans hN

/-- N ≥ 1. -/
theorem one_le_of_D_pow_le (hN : D m ^ 18 ≤ N) : 1 ≤ N :=
  (Nat.one_le_pow _ _ (Nat.pow_pos (by norm_num))).trans hN

/-- L + 2 ≤ N. -/
theorem levels_add_two_le (hm : 1 ≤ m) (hN : D m ^ 18 ≤ N) : 19 * m + 2 ≤ N := by
  have h1 : 19 * m + 1 < 2 ^ (19 * m + 1) := Nat.lt_two_pow_self
  have h2 : 2 ^ (19 * m + 1) ≤ 2 ^ (36 * m) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (36 * m) = D m ^ 18 := by
    unfold D
    rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul, ← pow_mul]
    congr 1
    ring
  omega

/-- D ≤ N. -/
theorem D_le_of_D_pow_le (hN : D m ^ 18 ≤ N) : D m ≤ N :=
  (Nat.le_self_pow (by norm_num) _).trans hN

/-- 10^L ≤ N². -/
theorem ten_pow_levels_le_sq (hN : D m ^ 18 ≤ N) : 10 ^ (19 * m) ≤ N ^ 2 :=
  ten_pow_le_sq m N hN

/-- 7^L ≤ N². -/
theorem seven_pow_levels_le_sq (hN : D m ^ 18 ≤ N) : 7 ^ (19 * m) ≤ N ^ 2 :=
  (Nat.pow_le_pow_left (by norm_num) _).trans (ten_pow_levels_le_sq hN)

/-- K ≤ N. -/
theorem K_levels_le (hN : D m ^ 18 ≤ N) : K (19 * m) m ≤ N := K_le_of_D_pow_le m N hN

/-- K₀² ≤ N. -/
theorem K0_sq_levels_le (hN : D m ^ 18 ≤ N) : K0 (19 * m) m * K0 (19 * m) m ≤ N :=
  (Nat.sqrt_le _).trans (K_levels_le hN)

/-- D^{-1/18} ≤ 1. -/
theorem D_rpow_neg_le_one (m : ℕ) : (D m : ℝ) ^ (-(1 / 18 : ℝ)) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast Nat.one_le_pow _ _ (by norm_num))
    (by norm_num)

/-- The encodings of all the row bands have at most 2 N² cells. -/
theorem numBands_mul_ten_pow_le (hN : D m ^ 18 ≤ N) : numBands (19 * m) m N * 10 ^ (19 * m) ≤ 2 * N
    ^ 2 := by
  have h := encodings_total_le m N hN
  have h2 : 4 * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 ≤ 4 * (N : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right (D_rpow_neg_le_one m)
      (show (0 : ℝ) ≤ 4 * (N : ℝ) ^ 2 by positivity)
    linarith
  have h3 : ((2 * numBands (19 * m) m N * 10 ^ (19 * m) : ℕ) : ℝ) ≤ ((4 * N ^ 2 : ℕ) : ℝ) := by
    push_cast at h ⊢
    linarith
  have h4 : 2 * numBands (19 * m) m N * 10 ^ (19 * m) ≤ 4 * N ^ 2 := by exact_mod_cast h3
  rw [Nat.mul_assoc] at h4
  omega

/-- There are at most 16 N² tiles. -/
theorem numBands_sq_le (hN : D m ^ 18 ≤ N) :
    numBands (19 * m) m N * numBands (19 * m) m N ≤ 16 * N ^ 2 := by
  have h := card_tiles_mul_N0_le (show m ≤ 19 * m by omega) N
  have hc : (tiles (19 * m) m N).card = numBands (19 * m) m N * numBands (19 * m) m N := by
    simp [tiles]
  have hp := padN_le_two_mul_of_D_pow_le m N hN
  have hp2 : padN (19 * m) m N ^ 2 ≤ (2 * N) ^ 2 := Nat.pow_le_pow_left hp 2
  have h0 : (tiles (19 * m) m N).card ≤ (tiles (19 * m) m N).card * N0 (19 * m) m :=
    Nat.le_mul_of_pos_right _ (N0_pos _ _)
  rw [hc] at h0 h
  have e : (2 * N) ^ 2 = 4 * N ^ 2 := by ring
  omega

/-- There are at most 2N bands. -/
theorem numBands_le_two_mul (hN : D m ^ 18 ≤ N) : numBands (19 * m) m N ≤ 2 * N := by
  have hp := padN_le_two_mul_of_D_pow_le m N hN
  have hb : 0 < bandSize (19 * m) m := Nat.mul_pos (K0_pos (by omega)) (N0_pos _ _)
  exact (Nat.le_mul_of_pos_right _ hb).trans hp

/-- w ≤ N². -/
theorem le_sq_of_mul_two_pow_le {w : ℕ} (hw : w * 2 ^ m ≤ N ^ 2) : w ≤ N ^ 2 :=
  (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by norm_num))).trans hw

end facts

/-! ## The number of cells -/

/-- The work area, written out. -/
theorem cells5_eq (p : Par) (w : ℕ) :
    p.cells5 w = 32 + 4 * (p.L + 1) + (p.L + 2) + 140 + p.KK * p.L + 2 * p.N + p.N * p.Lo
      + p.D * p.m + 2 * (p.nB * p.T) + 2 * p.S7 + (6 * w + w * p.L + 2 * p.nT + 12)
      + p.L * (3 * w + 11) := by
  simp only [Par.cells5, Par.end5, Par.aSTK, Par.aSV, Par.aSC, Par.aSTART, Par.aCNT, Par.aPERM2,
    Par.aPERM, Par.aDGT, Par.aCODE, Par.aTID, Par.sharedEnd, Par.aZS, Par.aARR, Par.aENCB,
    Par.aENCA, Par.aDIG4, Par.aDIG3, Par.aBLOCK, Par.aBAND, Par.aMASK, Par.aPSI, Par.aPHI, Par.aPAS,
    Par.aP10, Par.aP7, Par.aP4, Par.aP3]
  ring

/-- The work area starts at the free pointer. -/
theorem end5_eq (p : Par) (fr w : ℕ) : p.end5 fr w = fr + p.cells5 w := by
  simp only [Par.cells5, Par.end5, Par.aSTK, Par.aSV, Par.aSC, Par.aSTART, Par.aCNT, Par.aPERM2,
    Par.aPERM, Par.aDGT, Par.aCODE, Par.aTID, Par.sharedEnd, Par.aZS, Par.aARR, Par.aENCB,
    Par.aENCA, Par.aDIG4, Par.aDIG3, Par.aBLOCK, Par.aBAND, Par.aMASK, Par.aPSI, Par.aPHI, Par.aPAS,
    Par.aP10, Par.aP7, Par.aP4, Par.aP3]
  ring

/-- **The space**: the input (3 + 2 N D + 2 w cells), the output (w cells) and the work area have at
most N^4 cells together. -/
theorem cells_le_pow_four {m N w : ℕ} (hm : 1 ≤ m) (hN : D m ^ 18 ≤ N) (hw : w * 2 ^ m ≤ N ^ 2) :
    3 + 2 * (N * D m) + 3 * w + (thm5Par m N).cells5 w ≤ N ^ 4 := by
  have h300 : 300 ≤ N := le_trans (by norm_num) (four_pow_eighteen_le hm hN)
  have hL := levels_add_two_le hm hN
  have hsq : 300 * N ≤ N * N := Nat.mul_le_mul_right N h300
  have hcube : 300 * (N * N) ≤ N * (N * N) := Nat.mul_le_mul_right (N * N) h300
  have hfourth : 300 * (N * (N * N)) ≤ N ^ 4 := by
    have e : N ^ 4 = N * (N * (N * N)) := by ring
    rw [e]
    exact Nat.mul_le_mul_right _ h300
  have hsqN : N ^ 2 = N * N := sq N
  have hinput : N * D m ≤ N * N := Nat.mul_le_mul_left N (D_le_of_D_pow_le hN)
  have hmask : K0 (19 * m) m * K0 (19 * m) m * (19 * m) ≤ N * N :=
    Nat.mul_le_mul (K0_sq_levels_le hN) (by omega)
  have hdig3 : N * (19 * m - m) ≤ N * N := Nat.mul_le_mul_left N (by omega)
  have hdig4 : D m * m ≤ N * N := Nat.mul_le_mul (D_le_of_D_pow_le hN) (by omega)
  have henc := numBands_mul_ten_pow_le hN
  have harr := seven_pow_levels_le_sq hN
  have htiles := numBands_sq_le hN
  have hwanted := le_sq_of_mul_two_pow_le hw
  have hdigits : w * (19 * m) ≤ N * (N * N) := by
    calc w * (19 * m) ≤ N * N * N := Nat.mul_le_mul (by omega) (by omega)
      _ = N * (N * N) := by ring
  have hstack : 19 * m * (3 * w + 11) ≤ 3 * (N * (N * N)) + 11 * N := by
    calc 19 * m * (3 * w + 11) ≤ N * (3 * (N * N) + 11) := Nat.mul_le_mul (by omega) (by omega)
      _ = 3 * (N * (N * N)) + 11 * N := by ring
  -- Each area has at most a few N³ cells, and 300 N³ ≤ N⁴.
  rw [cells5_eq]
  simp only [thm5Par, Par.KK, Par.K0, Par.Lo, Par.D, Par.nB, Par.T, Par.S7, Par.nT]
  omega

/-! ## The word -/

section word

variable {m N : ℕ}

/-- The powers of N increase. -/
theorem pow_le_pow_of_D_pow_le (hN : D m ^ 18 ≤ N) {a b : ℕ} (hab : a ≤ b) : N ^ a ≤ N ^ b :=
  Nat.pow_le_pow_right (one_le_of_D_pow_le hN) hab

/-- 10^{L+1} ≤ N³. -/
theorem ten_pow_succ_le_cube (hm : 1 ≤ m) (hN : D m ^ 18 ≤ N) : 10 ^ (19 * m + 1) ≤ N ^ 3 := by
  have h10 : 10 ≤ N := le_trans (by norm_num) (four_pow_eighteen_le hm hN)
  calc 10 ^ (19 * m + 1) = 10 ^ (19 * m) * 10 := pow_succ _ _
    _ ≤ N ^ 2 * N := Nat.mul_le_mul (ten_pow_levels_le_sq hN) h10
    _ = N ^ 3 := by ring

/-- b^{L+1} ≤ N³ for every base b ≤ 10. -/
theorem pow_succ_le_cube (hm : 1 ≤ m) (hN : D m ^ 18 ≤ N) {b : ℕ} (hb : b ≤ 10) :
    b ^ (19 * m + 1) ≤ N ^ 3 :=
  (Nat.pow_le_pow_left hb _).trans (ten_pow_succ_le_cube hm hN)

/-- (nB + 1)² ≤ N^4. -/
theorem numBands_succ_sq_le (hm : 1 ≤ m) (hN : D m ^ 18 ≤ N) :
    (numBands (19 * m) m N + 1) * (numBands (19 * m) m N + 1) ≤ N ^ 4 := by
  have h3 : 3 ≤ N := le_trans (by norm_num) (four_pow_eighteen_le hm hN)
  have h1 : numBands (19 * m) m N + 1 ≤ N * N := by
    have := numBands_le_two_mul hN
    have : 3 * N ≤ N * N := Nat.mul_le_mul_right N h3
    omega
  calc (numBands (19 * m) m N + 1) * (numBands (19 * m) m N + 1)
      ≤ N * N * (N * N) := Nat.mul_le_mul h1 h1
    _ = N ^ 4 := by ring

end word

end Light.Sec2

end
end

section

/-!
# The encodings of all bands of one matrix (Section 2.4.1)

Section 2.4.1: "We compute the encodings of the input arrays of all row bands and all column bands
[...], and every tile reads its two encodings from these."  encodeBands does this for one of the two
matrices: for each band β it calls bandArray, which forms the input array of the band at arr, and
encode, which leaves its encoding in the T = 10^L cells from enc + β T.

The loop is treated once, for callees that are described by what they do here (`encodeBands_proc`).
The two entries, for the row bands of X and for the column bands of Y, put in the specifications of
bandArray and encode for their side.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program}

namespace Bands

/-- The local variables of `encodeBands`.  The arguments: `Levels` = L, `Size` = m, `Rows` = N,
`Cols` = D, `NumBlocks` = K0, `Width` = N0, `Cells` = S7 = 7^L, `Leaves` = T = 10^L and `NumBands` =
nB are the sizes of the layout; `Side` says which of the two matrices stands at `Source`, with the
steps `StepRow` and `StepCol`; `MaskTable`, `Digits3` and `Digits4` are the tables that
`bandArray` reads, `Table`, `Pow7` and `Pow10` those that `encode` reads; `Arr` and `Scratch` are
scratch areas, and the encodings are written from `Enc` on.  Then `BandNo` = β, and `Res` takes the
results of the calls. -/
abbrev Levels : ℕ := 0
@[inherit_doc Levels] abbrev Size : ℕ := 1
@[inherit_doc Levels] abbrev Rows : ℕ := 2
@[inherit_doc Levels] abbrev Cols : ℕ := 3
@[inherit_doc Levels] abbrev NumBlocks : ℕ := 4
@[inherit_doc Levels] abbrev Width : ℕ := 5
@[inherit_doc Levels] abbrev Cells : ℕ := 6
@[inherit_doc Levels] abbrev Leaves : ℕ := 7
@[inherit_doc Levels] abbrev NumBands : ℕ := 8
@[inherit_doc Levels] abbrev Side : ℕ := 9
@[inherit_doc Levels] abbrev Source : ℕ := 10
@[inherit_doc Levels] abbrev StepRow : ℕ := 11
@[inherit_doc Levels] abbrev StepCol : ℕ := 12
@[inherit_doc Levels] abbrev MaskTable : ℕ := 13
@[inherit_doc Levels] abbrev Digits3 : ℕ := 14
@[inherit_doc Levels] abbrev Digits4 : ℕ := 15
@[inherit_doc Levels] abbrev Arr : ℕ := 16
@[inherit_doc Levels] abbrev Scratch : ℕ := 17
@[inherit_doc Levels] abbrev Table : ℕ := 18
@[inherit_doc Levels] abbrev Pow7 : ℕ := 19
@[inherit_doc Levels] abbrev Pow10 : ℕ := 20
@[inherit_doc Levels] abbrev Enc : ℕ := 21
@[inherit_doc Levels] abbrev BandNo : ℕ := 22
@[inherit_doc Levels] abbrev Res : ℕ := 23

end Bands

open Bands in
/-- encodeBands(L, m, N, D, K0, N0, S7, T, nB, side, aA, sI, sK, mask, dig3, dig4, arr, zs, tab, p7,
p10, enc): for each band, the input array is formed at arr and encoded into the T cells from
enc + β T. -/
def encodeBandsBody : Stmt :=
  .for BandNo (v NumBands) (
    .call pBandArray [v Levels, v Size, v Rows, v Cols, v NumBlocks, v Width, v Cells, v BandNo,
      v Side, v Source, v StepRow, v StepCol, v MaskTable, v Digits3, v Digits4, v Arr] Res ;;
    .call pEncode [v Levels, v Arr, v Enc +' v BandNo *' v Leaves, v Scratch, v Table, v Pow7,
      v Pow10] Res)

/-- The time of the loop is at most the constant cB + cE + 50 times the shape of the entries. -/
theorem encodeBands_time (p : Par) (cB cE : ℕ) :
    p.nB * (cB * bandArrayShape p + cE * 10 ^ p.L + 50) + 6
      ≤ (cB + cE + 50) * (p.nB * (p.T + bandArrayShape p) + 1) := by
  have hT : 1 ≤ p.T := Nat.one_le_pow _ _ (by norm_num)
  have hfifty : p.nB * 50 ≤ p.nB * (50 * p.T) := Nat.mul_le_mul_left _ (by omega)
  change p.nB * (cB * bandArrayShape p + cE * p.T + 50) + 6 ≤ _
  calc p.nB * (cB * bandArrayShape p + cE * p.T + 50) + 6
      = p.nB * (cB * bandArrayShape p) + p.nB * (cE * p.T) + p.nB * 50 + 6 := by ring
    _ ≤ p.nB * (cB * bandArrayShape p) + p.nB * (cE * p.T) + p.nB * (50 * p.T) + 6
        + (p.nB * (cB * p.T) + p.nB * ((cE + 50) * bandArrayShape p) + (cB + cE + 44)) := by omega
    _ = (cB + cE + 50) * (p.nB * (p.T + bandArrayShape p) + 1) := by ring

/-! ## The arguments, and what is assumed about them -/

/-- The addresses that encodeBands gets besides that of the matrix.  mask, dig3 and dig4 are the
tables that bandArray reads, tab, p7 and p10 those that encode reads.  arr and zs are scratch, and
the encodings are written from enc on. -/
structure BandsArgs where
  (mask dig3 dig4 arr zs tab p7 p10 enc : ℕ)

/-- The arguments of encodeBands at the sizes of p, for the matrix at aA with the strides sI and
sK. -/
@[simp] def BandsArgs.vals (x : BandsArgs) (p : Par) (side aA sI sK : ℕ) : List ℤ :=
  [p.L, p.m, p.N, p.D, p.K0, p.N0, p.S7, p.T, p.nB, side, aA, sI, sK, x.mask, x.dig3, x.dig4,
    x.arr, x.zs, x.tab, x.p7, x.p10, x.enc]

/-- What encodeBands assumes besides the matrix.  Everything that is read lies below enc: the tables
of bandArray, the 70 coefficients coefs of the side, and the powers of 7 and of 10.  From enc on
follow the encodings and the two scratch areas.  V bounds the entries of the matrix. -/
structure BandsPre (lim : Limits) (p : Par) (μ : ℕ → ℤ) (x : BandsArgs) (coefs : List ℤ) (V : ℤ) :
    Prop where
  tables : BandTables p μ x.mask x.dig3 x.dig4 x.enc
  coef : Seg μ x.tab coefs
  coef_le : x.tab + 70 ≤ x.enc
  p7 : Seg μ x.p7 (powList 7 (p.L + 1))
  p7_le : x.p7 + (p.L + 1) ≤ x.enc
  p10 : Seg μ x.p10 (powList 10 (p.L + 1))
  p10_le : x.p10 + (p.L + 1) ≤ x.enc
  enc_le : x.enc + p.nB * p.T ≤ x.arr
  arr_le : x.arr + p.S7 ≤ x.zs
  zs_le : x.zs + p.S7 ≤ lim.space
  V_nonneg : 0 ≤ V
  word : 7 ^ (p.L + 1) * V ≤ lim.word

variable {p : Par} {x : BandsArgs} {coefs : List ℤ} {V : ℤ} {μ μ' : ℕ → ℤ}

/-- **encodeBands**, at the sizes of `p`, for callees described by what they do here: `HB` says that
`bandArray` leaves the list `A β` at `arr`, within `cB bandArrayShape` steps, `HE` that `encode`
turns it into the list `E β` at `enc + β T`, within `cE 10^L` steps; both in any memory that agrees
with `μ` below `enc`.  Then the lists `E β` stand from `enc` on. -/
theorem encodeBands_proc (std : Std lim) (hP : P[pEncodeBands]? = some encodeBandsBody)
    {d side aA sI sK cB cE : ℕ} {A E : ℕ → List ℤ} (pre : BandsPre lim p μ x coefs V)
    (hd : d < lim.depth) (hE : ∀ β, (E β).length = p.T)
    (HB : ∀ β < p.nB, ∀ μ' : ℕ → ℤ, Kept μ μ' x.enc →
      Meets lim P pBandArray (d + 1)
        [p.L, p.m, p.N, p.D, p.K0, p.N0, p.S7, β, side, aA, sI, sK, x.mask, x.dig3, x.dig4, x.arr]
        μ' (cB * bandArrayShape p) fun _ μ'' =>
          Seg μ'' x.arr (A β) ∧ SameOutside μ' μ'' x.arr p.S7)
    (HE : ∀ β < p.nB, ∀ μ' : ℕ → ℤ, Kept μ μ' x.enc → Seg μ' x.arr (A β) →
      Meets lim P pEncode (d + 1) [p.L, x.arr, (x.enc + β * p.T : ℕ), x.zs, x.tab, x.p7, x.p10] μ'
        (cE * 10 ^ p.L) fun _ μ'' => Seg μ'' (x.enc + β * p.T) (E β) ∧
          SameOutside2 μ' μ'' (x.enc + β * p.T) (10 ^ p.L) x.zs (7 ^ p.L)) :
    Meets lim P pEncodeBands d (x.vals p side aA sI sK) μ
      ((cB + cE + 50) * (p.nB * (p.T + bandArrayShape p) + 1)) fun _ μ' =>
        (∀ β < p.nB, Seg μ' (x.enc + β * p.T) (E β)) ∧
          SameOutside μ μ' x.enc (x.zs + p.S7 - x.enc) := by
  refine .of_body hP (Ends.mono (T := p.nB * (cB * bandArrayShape p + cE * 10 ^ p.L + 50) + 6) ?_
    (encodeBands_time p cB cE) fun _ h => h)
  light_facts pre std
  have hT : p.T = 10 ^ p.L := rfl
  have hS7 : p.S7 = 7 ^ p.L := rfl
  have hnB : p.nB ≤ p.nB * p.T := Nat.le_mul_of_pos_right _ p.one_le_T
  -- for β < nB: the encodings of the bands below β are in place
  refine Ends.forShape
    (fun β r μ' => ⟨frame [p.L, p.m, p.N, p.D, p.K0, p.N0, p.S7, p.T, p.nB, side, aA, sI, sK,
      x.mask, x.dig3, x.dig4, x.arr, x.zs, x.tab, x.p7, x.p10, x.enc, β, r], μ'⟩)
    (fun β μ' => (∀ β' < β, Seg μ' (x.enc + β' * p.T) (E β')) ∧
      SameOutside μ μ' x.enc (x.zs + p.S7 - x.enc))
    p.nB (cB * bandArrayShape p + cE * 10 ^ p.L + 42) 0 ⟨fun β' h => absurd h (by omega), .refl⟩
    ?round (fun _ _ h => h) (by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl)
  rintro β r μ' hβ ⟨hdone, same⟩
  have hβT : β * p.T + p.T ≤ p.nB * p.T := Nat.mul_add_le_mul hβ le_rfl
  -- bandArray(L, m, N, D, K0, N0, S7, β, side, aA, sI, sK, mask, dig3, dig4, arr)
  light_call (HB β hβ μ' (by light_keep)) with r₁ μ₁ ⟨hA, same₁⟩
  -- encode(L, arr, enc + β T, zs, tab, p7, p10)
  light_call (HE β hβ μ₁ (by light_keep) hA) with r₂ μ₂ ⟨hEβ, same₂⟩
  refine ⟨r₂, μ₂, rfl, fun β' hβ' => ?_, by light_keep⟩
  rcases Nat.lt_or_ge β' β with h | h
  · -- The encodings of the earlier bands lie below enc + β T and have not been touched.
    have hβ'T : β' * p.T + p.T ≤ β * p.T := Nat.mul_add_le_mul h le_rfl
    have hlen := hE β'
    exact (hdone β' h).keep
  · obtain rfl : β' = β := by omega
    exact hEβ

/-! ## What is read does not change -/

/-- The tables that bandArray reads, in a memory that agrees below their bound. -/
theorem BandTables.congr_below {p : Par} {μ μ' : ℕ → ℤ} {mask dig3 dig4 e : ℕ}
    (h : BandTables p μ mask dig3 dig4 e) (hlow : ∀ x < e, μ' x = μ x) :
    BandTables p μ' mask dig3 dig4 e where
  hmask := fun s hs => (h.hmask s hs).congr fun i hi => hlow _ (by
    have hrow : s * p.L + p.L ≤ p.KK * p.L := Nat.mul_add_le_mul hs le_rfl
    have hend := h.mask_le
    simp at hi
    omega)
  hdig3 := fun I hI => (h.hdig3 I hI).congr fun i hi => hlow _ (by
    have hrow : I * p.Lo + p.Lo ≤ p.N * p.Lo := Nat.mul_add_le_mul hI le_rfl
    have hend := h.dig3_le
    simp at hi
    omega)
  hdig4 := fun x hx => (h.hdig4 x hx).congr fun i hi => hlow _ (by
    have hrow : x * p.m + p.m ≤ p.D * p.m := Nat.mul_add_le_mul hx le_rfl
    have hend := h.dig4_le
    simp at hi
    omega)
  mask_le := h.mask_le
  dig3_le := h.dig3_le
  dig4_le := h.dig4_le

/-- The tables also lie below every larger bound. -/
theorem BandTables.mono {p : Par} {μ : ℕ → ℤ} {mask dig3 dig4 e e' : ℕ}
    (h : BandTables p μ mask dig3 dig4 e) (hle : e ≤ e') : BandTables p μ mask dig3 dig4 e' :=
  { h with
    mask_le := h.mask_le.trans hle
    dig3_le := h.dig3_le.trans hle
    dig4_le := h.dig4_le.trans hle }

/-- The places of the call of encode for the band β, in a memory that agrees with μ below enc. -/
theorem BandsPre.encodePlaces (pre : BandsPre lim p μ x coefs V) {β : ℕ} (hβ : β < p.nB)
    (hlow : ∀ b < x.enc, μ' b = μ b) :
    EncodePlaces lim p.L p.L x.arr (x.enc + β * p.T) x.zs x.tab x.p7 x.p10 μ' := by
  light_facts pre
  exact
    { n_le := le_rfl
      hp7 := pre.p7.congr fun i hi => hlow _ (by simp at hi; omega)
      hp10 := pre.p10.congr fun i hi => hlow _ (by simp at hi; omega)
      tab_le := by omega
      p7_le := by omega
      p10_le := by omega
      dst_le := by
        have hβT : β * p.T + p.T ≤ p.nB * p.T := Nat.mul_add_le_mul hβ le_rfl
        change x.enc + β * p.T + p.T ≤ x.arr
        omega
      src_le := pre.arr_le
      scr_le := pre.zs_le }

/-! ## The two entries -/

/-- encodeBands for the row bands of X: side = 0, the coefficients φ at tab. -/
def EncodeBandsLSpec (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (p : Par) (hmL : p.m ≤ p.L) (x : BandsArgs) (aX : ℕ) (μ : ℕ → ℤ)
    (X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ) (V : ℤ),
    BandsPre lim p μ x Spec.phiFlat V → MatAt μ aX X → aX + p.N * p.D ≤ x.enc →
    (∀ i j, |X i j| ≤ V) →
    ∀ d, d + (p.L + 2) ≤ lim.depth → Meets lim P pEncodeBands d (x.vals p 0 aX p.D 1) μ
      (c * (p.nB * (p.T + bandArrayShape p) + 1)) fun _ μ' =>
        (∀ β < p.nB, Seg μ' (x.enc + β * p.T)
          (Spec.arrT (encodingL (bandArrayL (Spec.stdLayout hmL) X β)))) ∧
          SameOutside μ μ' x.enc (x.zs + p.S7 - x.enc)

/-- **encodeBands** meets this entry, with every constant from cB + cE + 50 on. -/
theorem encodeBandsL_entry (std : Std lim) (hP : P[pEncodeBands]? = some encodeBandsBody)
    {cB cE c : ℕ} (hB : BandArrayLSpec lim P cB) (hE : EncodeLSpec lim P cE)
    (hc : cB + cE + 50 ≤ c) : EncodeBandsLSpec lim P c := by
  intro p hmL x aX μ X V pre hM hMle hV d hd
  light_facts pre
  refine .mono_const ?_ hc
  refine encodeBands_proc std hP pre (by omega) (fun β => Spec.length_arrT _)
    (A := fun β => Spec.arrL (bandArrayL (Spec.stdLayout hmL) X β))
    (fun β hβ μ' hlow => ?_) fun β hβ μ' hlow hA => ?_
  · simpa using hB p hmL β aX x.mask x.dig3 x.dig4 x.arr μ' X (by omega)
      (hM.congr_below hlow hMle) (by omega) ((pre.tables.congr_below hlow).mono (by omega)) hβ
      _ (by omega)
  · exact hE p.L p.L x.arr (x.enc + β * p.T) x.zs x.tab x.p7 x.p10 μ' _ V
      (pre.encodePlaces hβ hlow)
      (pre.coef.congr fun i hi => hlow _ (by
        have := Spec.length_phiFlat
        omega))
      hA (abs_bandArrayL_le (Spec.stdLayout hmL) pre.V_nonneg hV β) pre.word _ (by omega)

/-- encodeBands for the column bands of Y: side = 1, the coefficients ψ at tab. -/
def EncodeBandsRSpec (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (p : Par) (hmL : p.m ≤ p.L) (x : BandsArgs) (aY : ℕ) (μ : ℕ → ℤ)
    (Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ) (V : ℤ),
    BandsPre lim p μ x Spec.psiFlat V → MatAt μ aY Y → aY + p.D * p.N ≤ x.enc →
    (∀ i j, |Y i j| ≤ V) →
    ∀ d, d + (p.L + 2) ≤ lim.depth → Meets lim P pEncodeBands d (x.vals p 1 aY 1 p.N) μ
      (c * (p.nB * (p.T + bandArrayShape p) + 1)) fun _ μ' =>
        (∀ β < p.nB, Seg μ' (x.enc + β * p.T)
          (Spec.arrT (encodingR (bandArrayR (Spec.stdLayout hmL) Y β)))) ∧
          SameOutside μ μ' x.enc (x.zs + p.S7 - x.enc)

/-- **encodeBands** meets this entry, with every constant from cB + cE + 50 on. -/
theorem encodeBandsR_entry (std : Std lim) (hP : P[pEncodeBands]? = some encodeBandsBody)
    {cB cE c : ℕ} (hB : BandArrayRSpec lim P cB) (hE : EncodeRSpec lim P cE)
    (hc : cB + cE + 50 ≤ c) : EncodeBandsRSpec lim P c := by
  intro p hmL x aY μ Y V pre hM hMle hV d hd
  light_facts pre
  refine .mono_const ?_ hc
  refine encodeBands_proc std hP pre (by omega) (fun β => Spec.length_arrT _)
    (A := fun β => Spec.arrR (bandArrayR (Spec.stdLayout hmL) Y β))
    (fun β hβ μ' hlow => ?_) fun β hβ μ' hlow hA => ?_
  · simpa using hB p hmL β aY x.mask x.dig3 x.dig4 x.arr μ' Y (by omega)
      (hM.congr_below hlow hMle) (by omega) ((pre.tables.congr_below hlow).mono (by omega)) hβ
      _ (by omega)
  · exact hE p.L p.L x.arr (x.enc + β * p.T) x.zs x.tab x.p7 x.p10 μ' _ V
      (pre.encodePlaces hβ hlow)
      (pre.coef.congr fun i hi => hlow _ (by
        have := Spec.length_psiFlat
        omega))
      hA (abs_bandArrayR_le (Spec.stdLayout hmL) pre.V_nonneg hV β) pre.word _ (by omega)

end Light.Sec2

end
end

section

/-!
# The shared stage: everything up to the encodings of all bands

shared(L, m, N, D, aX, aY, b0) fills the shared block of the memory map: the tables of powers, the
coefficients φ and ψ of Schönhage's identity (Section 2.2), the table of the K₀² subsets (Section
2.3.4), band, block and digits of every row, the digits of every column, the encodings of all row
bands of X and of all column bands of Y (Section 2.4.1), and the directory. Theorem 5 and the data
structure of Section 4 both start with it.

The body is a straight line of 36 statements and the 31 stores of the directory. It is cut into
three parts (sharedA, sharedB, sharedC). For each part there are two lemmas: one runs the text
(sharedA_spec, sharedB_spec, sharedC_spec), and one, about memories only, says that what the calls
have written is all there at the end, because each call writes above the areas of the calls before
it (SharedA.of_calls, SharedB.of_calls, SharedReady.of_calls). shared_entry puts the parts together:
if every callee meets its entry with the constant c, then shared runs within 12 c + 600 times
sharedShape (sharedTime_le). The places of the areas are those of Par.places, and their sizes those
of Par.sizes.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program}

/-! ## The local variables -/

namespace Shared

/-- Local 0 of shared: L. -/
abbrev Levels : ℕ := 0
/-- Local 1 of shared: m. -/
abbrev Inner : ℕ := 1
/-- Local 2 of shared: N. -/
abbrev Rows : ℕ := 2
/-- Local 3 of shared: D. -/
abbrev Cols : ℕ := 3
/-- Local 4 of shared: the address of X. -/
abbrev AdrX : ℕ := 4
/-- Local 5 of shared: the address of Y. -/
abbrev AdrY : ℕ := 5
/-- Local 6 of shared: the base address b0 of the block. -/
abbrev Base : ℕ := 6
/-- Local 7 of shared: the address of the powers of 3. -/
abbrev AdrP3 : ℕ := 7
/-- Local 8 of shared: the address of the powers of 4. -/
abbrev AdrP4 : ℕ := 8
/-- Local 9 of shared: the address of the powers of 7. -/
abbrev AdrP7 : ℕ := 9
/-- Local 10 of shared: the address of the powers of 10. -/
abbrev AdrP10 : ℕ := 10
/-- Local 11 of shared: the address of the scratch row of Pascal's triangle. -/
abbrev AdrPas : ℕ := 11
/-- Local 12 of shared: the address of the coefficients φ. -/
abbrev AdrPhi : ℕ := 12
/-- Local 13 of shared: the address of the coefficients ψ. -/
abbrev AdrPsi : ℕ := 13
/-- Local 14 of shared: the address of the table of subsets. -/
abbrev AdrMask : ℕ := 14
/-- Local 15 of shared: the address of the bands of the rows. -/
abbrev AdrBand : ℕ := 15
/-- Local 16 of shared: the address of the blocks of the rows. -/
abbrev AdrBlock : ℕ := 16
/-- Local 17 of shared: the address of the base-3 digits. -/
abbrev AdrDig3 : ℕ := 17
/-- Local 18 of shared: the address of the base-4 digits. -/
abbrev AdrDig4 : ℕ := 18
/-- Local 19 of shared: the address of the encodings of the row bands. -/
abbrev AdrEncA : ℕ := 19
/-- Local 20 of shared: the address of the encodings of the column bands. -/
abbrev AdrEncB : ℕ := 20
/-- Local 21 of shared: the address of the input array of a band. -/
abbrev AdrArr : ℕ := 21
/-- Local 22 of shared: the address of the scratch array of encode. -/
abbrev AdrZs : ℕ := 22
/-- Local 23 of shared: the end of the block. -/
abbrev AdrEnd : ℕ := 23
/-- Local 24 of shared: L - m. -/
abbrev Outer : ℕ := 24
/-- Local 25 of shared: N₀. -/
abbrev BlockRows : ℕ := 25
/-- Local 26 of shared: K. -/
abbrev Subsets : ℕ := 26
/-- Local 27 of shared: K₀. -/
abbrev Root : ℕ := 27
/-- Local 28 of shared: K₀². -/
abbrev Table : ℕ := 28
/-- Local 29 of shared: the number of bands. -/
abbrev Bands : ℕ := 29
/-- Local 30 of shared: 10^L. -/
abbrev Leaves : ℕ := 30
/-- Local 31 of shared: 7^L. -/
abbrev Strings : ℕ := 31
/-- Local 32 of shared: takes the results of calls that return nothing. -/
abbrev Void : ℕ := 32

end Shared

open Shared

/-! ## The text -/

/-- Stores the locals of the list xs into the cells from b0 + i on. -/
def storeLocals : ℕ → List ℕ → Stmt
  | _, [] => .skip
  | i, x :: xs => .store (v Base +' k i) (v x) ;; storeLocals (i + 1) xs

/-- **storeLocals** writes the values of the locals to the cells from base + i on, changes nothing
else, and takes 5 steps for each. -/
theorem storeLocals_spec {d : ℕ} (hw : (lim.space : ℤ) ≤ lim.word) {base : ℕ} (loc : ℕ → ℤ)
    (hbase : loc Base = base) (xs : List ℕ) :
    ∀ (i : ℕ) (μ : ℕ → ℤ), base + i + xs.length ≤ lim.space →
      Ends lim P d (storeLocals i xs) ⟨loc, μ⟩ (5 * xs.length) fun σ' =>
        Seg σ'.mem (base + i) (xs.map loc) ∧ SameOutside μ σ'.mem (base + i) xs.length := by
  induction xs with
  | nil => exact fun i μ _ => Ends.skip ⟨Seg.nil, SameOutside.refl⟩
  | cons x xs ih =>
    intro i μ hsp
    rw [List.length_cons] at hsp ⊢
    have haddr : ((v Base +' k i).val ⟨loc, μ⟩).toNat = base + i := by simp [hbase]
    -- mem[base + i] := x
    refine Ends.storeThen ?_ (by light_side [hbase])
    rw [haddr]
    refine (ih (i + 1) _ (by omega)).mono (by simp; omega) ?_
    rintro σ' ⟨hs, hf⟩
    refine ⟨seg_cons.2 ⟨?_, by rw [Nat.add_assoc]; exact hs⟩, fun b hb => ?_⟩
    · rw [hf (base + i) (Or.inl (by omega)), Function.update_self]
      rfl
    · rw [hf b (by omega), Function.update_of_ne (by omega)]

/-- The first part of shared: the addresses of the first areas, the four tables of powers, and
L - m, N₀, 10^L, 7^L. -/
def sharedA : Stmt :=
  .set AdrP3 (v Base +' k 32) ;;
  .set AdrP4 (v AdrP3 +' (v Levels +' k 1)) ;;
  .set AdrP7 (v AdrP4 +' (v Levels +' k 1)) ;;
  .set AdrP10 (v AdrP7 +' (v Levels +' k 1)) ;;
  .set AdrPas (v AdrP10 +' (v Levels +' k 1)) ;;
  .set AdrPhi (v AdrPas +' (v Levels +' k 2)) ;;
  .set AdrPsi (v AdrPhi +' k 70) ;;
  .set AdrMask (v AdrPsi +' k 70) ;;
  .call pPow [k 3, v Levels, v AdrP3] Void ;;
  .call pPow [k 4, v Levels, v AdrP4] Void ;;
  .call pPow [k 7, v Levels, v AdrP7] Void ;;
  .call pPow [k 10, v Levels, v AdrP10] Void ;;
  .set Outer (v Levels -' v Inner) ;;
  .set BlockRows (M (v AdrP3 +' v Outer)) ;;
  .set Leaves (M (v AdrP10 +' v Levels)) ;;
  .set Strings (M (v AdrP7 +' v Levels)) ;;
  .skip

/-- The second part of shared: K, K₀, K₀², the coefficients, the table of subsets, band, block and
digits of every row, the digits of every column. -/
def sharedB : Stmt :=
  .call pBinom [v Levels, v Inner, v AdrPas] Subsets ;;
  .call pSqrt [v Subsets] Root ;;
  .set Table (v Root *' v Root) ;;
  .call pCoef [v AdrPhi] Void ;;
  .call pSubsets [v Levels, v Inner, v Table, v AdrMask] Void ;;
  .set AdrBand (v AdrMask +' v Table *' v Levels) ;;
  .set AdrBlock (v AdrBand +' v Rows) ;;
  .set AdrDig3 (v AdrBlock +' v Rows) ;;
  .call pCounters [v Rows, v Root, v BlockRows, v AdrBand] Void ;;
  .call pDigits [v Rows, k 3, v Outer, v AdrDig3] Void ;;
  .set AdrDig4 (v AdrDig3 +' v Rows *' v Outer) ;;
  .call pDigits [v Cols, k 4, v Inner, v AdrDig4] Void ;;
  .set AdrEncA (v AdrDig4 +' v Cols *' v Inner) ;;
  .skip

/-- The number of bands: 0 if there is no row, and else one more than the band of the last row. -/
def sharedBands : Stmt :=
  .ite (v Rows =' k 0) (.set Bands (k 0)) (.set Bands (M (v AdrBand +' (v Rows -' k 1)) +' k 1))

/-- The third part of shared: the number of bands, the last addresses, the encodings of all bands,
and the directory. -/
def sharedC : Stmt :=
  sharedBands ;;
  .set AdrEncB (v AdrEncA +' v Bands *' v Leaves) ;;
  .set AdrArr (v AdrEncB +' v Bands *' v Leaves) ;;
  .set AdrZs (v AdrArr +' v Strings) ;;
  .set AdrEnd (v AdrZs +' v Strings) ;;
  .call pEncodeBands [v Levels, v Inner, v Rows, v Cols, v Root, v BlockRows, v Strings, v Leaves,
    v Bands, k 0, v AdrX, v Cols, k 1, v AdrMask, v AdrDig3, v AdrDig4, v AdrArr, v AdrZs, v AdrPhi,
    v AdrP7, v AdrP10, v AdrEncA] Void ;;
  .call pEncodeBands [v Levels, v Inner, v Rows, v Cols, v Root, v BlockRows, v Strings, v Leaves,
    v Bands, k 1, v AdrY, k 1, v Rows, v AdrMask, v AdrDig3, v AdrDig4, v AdrArr, v AdrZs, v AdrPsi,
    v AdrP7, v AdrP10, v AdrEncB] Void ;;
  storeLocals 0 [Levels, Inner, Rows, Cols, Outer, BlockRows, Subsets, Root, Table, Bands, Leaves,
    Strings, AdrX, AdrY, AdrP3, AdrP4, AdrP7, AdrP10, AdrPas, AdrPhi, AdrPsi, AdrMask, AdrBand,
    AdrBlock, AdrDig3, AdrDig4, AdrEncA, AdrEncB, AdrArr, AdrZs, AdrEnd]

/-- shared(L, m, N, D, aX, aY, b0). -/
def sharedBody : Stmt := sharedA ;; sharedB ;; sharedC

/-- The time of the first part, if every callee meets its entry with the constant c. -/
def sharedTimeA (c : ℕ) (p : Par) : ℕ := 4 * (c * (p.L + 1)) + 81

/-- The time of the second part. -/
def sharedTimeB (c : ℕ) (p : Par) : ℕ :=
  c * (p.L + 1) ^ 2 + c * (Nat.sqrt p.K + 1) + c + c * ((p.KK + 1) * (p.L + 1)) + c * (p.N + 1)
    + c * ((p.N + 1) * (p.Lo + 1)) + c * ((p.D + 1) * (p.m + 1)) + 65

/-- The time of the third part. -/
def sharedTimeC (c : ℕ) (p : Par) : ℕ := 2 * (c * (p.nB * (p.T + bandArrayShape p) + 1)) + 236

/-- The locals at the start: the arguments, then zeros. -/
def sharedLoc0 (p : Par) (aX aY b0 : ℕ) : List ℤ :=
  [(p.L : ℤ), (p.m : ℤ), (p.N : ℤ), (p.D : ℤ), (aX : ℤ), (aY : ℤ), (b0 : ℤ), 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The locals after the first part; r is what the last call left in local 32. -/
def sharedLocA (p : Par) (aX aY b0 : ℕ) (r : ℤ) : List ℤ :=
  [(p.L : ℤ), (p.m : ℤ), (p.N : ℤ), (p.D : ℤ), (aX : ℤ), (aY : ℤ), (b0 : ℤ), (p.aP3 b0 : ℤ),
    (p.aP4 b0 : ℤ), (p.aP7 b0 : ℤ), (p.aP10 b0 : ℤ), (p.aPAS b0 : ℤ), (p.aPHI b0 : ℤ),
    (p.aPSI b0 : ℤ), (p.aMASK b0 : ℤ), 0, 0, 0, 0, 0, 0, 0, 0, 0, (p.Lo : ℤ), (p.N0 : ℤ), 0, 0, 0,
    0, (p.T : ℤ), (p.S7 : ℤ), r]

/-- The locals after the second part. -/
def sharedLocB (p : Par) (aX aY b0 : ℕ) (r : ℤ) : List ℤ :=
  [(p.L : ℤ), (p.m : ℤ), (p.N : ℤ), (p.D : ℤ), (aX : ℤ), (aY : ℤ), (b0 : ℤ), (p.aP3 b0 : ℤ),
    (p.aP4 b0 : ℤ), (p.aP7 b0 : ℤ), (p.aP10 b0 : ℤ), (p.aPAS b0 : ℤ), (p.aPHI b0 : ℤ),
    (p.aPSI b0 : ℤ), (p.aMASK b0 : ℤ), (p.aBAND b0 : ℤ), (p.aBLOCK b0 : ℤ), (p.aDIG3 b0 : ℤ),
    (p.aDIG4 b0 : ℤ), (p.aENCA b0 : ℤ), 0, 0, 0, 0, (p.Lo : ℤ), (p.N0 : ℤ), (p.K : ℤ), (p.K0 : ℤ),
    (p.KK : ℤ), 0, (p.T : ℤ), (p.S7 : ℤ), r]

/-- What the first part leaves in the memory. -/
structure SharedA (p : Par) (b0 : ℕ) (μ μ' : ℕ → ℤ) : Prop extends PowTables p b0 μ' where
  same : SameOutside μ μ' (p.aP3 b0) (p.aPAS b0 - p.aP3 b0)

/-- What the second part leaves in the memory. -/
structure SharedB (p : Par) (b0 : ℕ) (μ μ' : ℕ → ℤ) : Prop extends RowTables p b0 μ' where
  same : SameOutside μ μ' (p.aPAS b0) (p.aENCA b0 - p.aPAS b0)

/-- The entries of the routines that the shared stage calls, with their constants. -/
structure SharedCallees (lim : Limits) (P : Program) (c : ℕ) : Prop where
  pow : PowSpec lim P c
  binom : BinomSpec lim P c
  sqrt : SqrtSpec lim P c
  coef : CoefSpec lim P c
  subsets : SubsetsSpec lim P c
  counters : CountersSpec lim P c
  digits : DigitsSpec lim P c
  bandsL : EncodeBandsLSpec lim P c
  bandsR : EncodeBandsRSpec lim P c

/-- The assumption on the word size, in terms of `T = 10^L`. -/
theorem Par.ten_T_le {p : Par} (h10 : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word) :
    10 * (p.T : ℤ) ≤ lim.word := by
  rw [pow_succ, Nat.mul_comm] at h10
  exact_mod_cast h10

/-- What the four calls of the first part leave in the memory: each writes its own area, above the
areas of the calls before it. -/
theorem SharedA.of_calls {p : Par} {b0 : ℕ} {μ μP3 μP4 μP7 μP10 : ℕ → ℤ}
    (sP3 : Seg μP3 (p.aP3 b0) (powList 3 (p.L + 1))) (fP3 : SameOutside μ μP3 (p.aP3 b0) (p.L + 1))
    (sP4 : Seg μP4 (p.aP4 b0) (powList 4 (p.L + 1)))
    (fP4 : SameOutside μP3 μP4 (p.aP4 b0) (p.L + 1))
    (sP7 : Seg μP7 (p.aP7 b0) (powList 7 (p.L + 1)))
    (fP7 : SameOutside μP4 μP7 (p.aP7 b0) (p.L + 1))
    (sP10 : Seg μP10 (p.aP10 b0) (powList 10 (p.L + 1)))
    (fP10 : SameOutside μP7 μP10 (p.aP10 b0) (p.L + 1)) : SharedA p b0 μ μP10 := by
  have hplaces := p.places b0
  have lp : ∀ b, (powList b (p.L + 1)).length = p.L + 1 := fun b => length_powList b _
  refine
    { p3 := sP3.keep (by light_keep [lp])
      p4 := sP4.keep (by light_keep [lp])
      p7 := sP7.keep (by light_keep [lp])
      p10 := sP10
      same := fun x hx => ?_ }
  rw [fP10 x (by omega), fP7 x (by omega), fP4 x (by omega), fP3 x (by omega)]

/-- The entry of pow, for a table of the powers b^0, …, b^L of a base b ≤ 10. -/
theorem SharedCallees.powTable {c : ℕ} (C : SharedCallees lim P c) {p : Par}
    (h10 : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word) (b dst : ℕ) (μ : ℕ → ℤ)
    (one_le : 1 ≤ b := by omega) (le_ten : b ≤ 10 := by omega) (dst_pos : 1 ≤ dst := by omega)
    (dst_le : dst + (p.L + 1) ≤ lim.space := by omega) :
    ∀ d, d ≤ lim.depth → Meets lim P pPow d [b, p.L, dst] μ (c * (p.L + 1)) fun _ μ' =>
      Seg μ' dst (powList b (p.L + 1)) ∧ SameOutside μ μ' dst (p.L + 1) :=
  C.pow b p.L dst μ dst_pos dst_le one_le
    (le_trans (by exact_mod_cast Nat.pow_le_pow_left le_ten _) h10)

/-- **The first part of shared.** -/
theorem sharedA_spec (std : Std lim) {c : ℕ} (C : SharedCallees lim P c) {d : ℕ} {p : Par}
    (hmL : p.m ≤ p.L) {aX aY b0 : ℕ} (hd : d + (p.L + 3) ≤ lim.depth)
    (hsp : p.sharedEnd b0 ≤ lim.space) (h10 : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word)
    (μ : ℕ → ℤ) :
    Ends lim P d sharedA ⟨frame (sharedLoc0 p aX aY b0), μ⟩ (sharedTimeA c p) fun σ' =>
      (∃ r, σ'.loc = frame (sharedLocA p aX aY b0 r)) ∧ SharedA p b0 μ σ'.mem := by
  have hw := std.space_le
  have h100 := std.const_le
  have hplaces := p.places b0
  have hsizes := p.sizes hmL
  have hTw := Par.ten_T_le h10
  unfold sharedA sharedTimeA sharedLoc0
  -- the addresses of the first eight areas
  light_set (p.aP3 b0 : ℕ)
  light_set (p.aP4 b0 : ℕ)
  light_set (p.aP7 b0 : ℕ)
  light_set (p.aP10 b0 : ℕ)
  light_set (p.aPAS b0 : ℕ)
  light_set (p.aPHI b0 : ℕ)
  light_set (p.aPSI b0 : ℕ)
  light_set (p.aMASK b0 : ℕ)
  -- the powers of 3, 4, 7 and 10
  light_call (C.powTable h10 3 (p.aP3 b0) μ) with rP3 μP3 ⟨sP3, fP3⟩
  light_call (C.powTable h10 4 (p.aP4 b0) μP3) with rP4 μP4 ⟨sP4, fP4⟩
  light_call (C.powTable h10 7 (p.aP7 b0) μP4) with rP7 μP7 ⟨sP7, fP7⟩
  light_call (C.powTable h10 10 (p.aP10 b0) μP7) with rP10 μP10 ⟨sP10, fP10⟩
  have hA := SharedA.of_calls sP3 fP3 sP4 fP4 sP7 fP7 sP10 fP10
  -- L - m, and then N₀ = 3^{L-m}, 10^L and 7^L from the tables
  have read : ∀ {b a i : ℕ}, Seg μP10 a (powList b (p.L + 1)) → i ≤ p.L →
      μP10 (a + i) = (b ^ i : ℕ) :=
    fun h hi => by rw [h.get (by rw [length_powList]; omega), getElem_powList]
  have hN0 : μP10 (p.aP3 b0 + p.Lo) = (p.N0 : ℕ) := read hA.p3 (by omega)
  have hT : μP10 (p.aP10 b0 + p.L) = (p.T : ℕ) := read hA.p10 le_rfl
  have hS7 : μP10 (p.aP7 b0 + p.L) = (p.S7 : ℕ) := read hA.p7 le_rfl
  light_set (p.Lo : ℕ)
  light_set (p.N0 : ℕ) using hN0
  light_set (p.T : ℕ) using hT
  light_set (p.S7 : ℕ) using hS7
  exact ⟨⟨rP10, rfl⟩, hA⟩

/-- What the six calls of the second part that write to the memory leave in it (the square root
writes nothing): each writes its own area, above the areas of the calls before it, so that all the
tables are there at the end. -/
theorem SharedB.of_calls {p : Par} {b0 : ℕ} {μ μPas μPhi μMask μBand μDig3 μDig4 : ℕ → ℤ}
    (fPas : SameOutside μ μPas (p.aPAS b0) (p.L + 2))
    (sphi : Seg μPhi (p.aPHI b0) Spec.phiFlat)
    (spsi : Seg μPhi (p.aPHI b0 + 70) Spec.psiFlat)
    (fPhi : SameOutside μPas μPhi (p.aPHI b0) 140)
    (smask : ∀ s < p.KK, SegB μMask (p.aMASK b0 + s * p.L) (Spec.unrank p.L p.m s))
    (fMask : SameOutside μPhi μMask (p.aMASK b0) (p.KK * p.L))
    (sband : ∀ I < p.N, μBand (p.aBAND b0 + I) = (I / (p.K0 * p.N0) : ℕ)
      ∧ μBand (p.aBAND b0 + p.N + I) = (I / p.N0 % p.K0 : ℕ))
    (fBand : SameOutside μMask μBand (p.aBAND b0) (2 * p.N))
    (sdig3 : ∀ I < p.N, SegN μDig3 (p.aDIG3 b0 + I * p.Lo) (ThreeSumApsp.digitList 3 p.Lo (I % 3 ^
        p.Lo)))
    (fDig3 : SameOutside μBand μDig3 (p.aDIG3 b0) (p.N * p.Lo))
    (sdig4 : ∀ x < p.D, SegN μDig4 (p.aDIG4 b0 + x * p.m) (ThreeSumApsp.digitList 4 p.m (x % 4 ^
        p.m)))
    (fDig4 : SameOutside μDig3 μDig4 (p.aDIG4 b0) (p.D * p.m)) : SharedB p b0 μ μDig4 := by
  have hplaces := p.places b0
  have lphi := Spec.length_phiFlat
  have lpsi := Spec.length_psiFlat
  -- The last memory agrees with each earlier one below the area that was written next.
  have lowDig3 : ∀ x < p.aDIG4 b0, μDig4 x = μDig3 x := fun x hx => fDig4 x (Or.inl hx)
  have lowBand : ∀ x < p.aDIG3 b0, μDig4 x = μBand x := fun x hx => by
    rw [lowDig3 x (by omega), fDig3 x (Or.inl hx)]
  have lowMask : ∀ x < p.aBAND b0, μDig4 x = μMask x := fun x hx => by
    rw [lowBand x (by omega), fBand x (Or.inl hx)]
  have lowPhi : ∀ x < p.aMASK b0, μDig4 x = μPhi x := fun x hx => by
    rw [lowMask x (by omega), fMask x (Or.inl hx)]
  refine
    { phi := sphi.congr fun i hi => lowPhi _ (by omega)
      psi := spsi.congr fun i hi => lowPhi _ (by omega)
      mask := fun s hs => (smask s hs).congr fun i hi => lowMask _ ?_
      band := fun I hI => (lowBand _ (by omega)).trans (sband I hI).1
      block := fun I hI => (lowBand _ (by omega)).trans (sband I hI).2
      dig3 := fun I hI => (sdig3 I hI).congr fun i hi => lowDig3 _ ?_
      dig4 := fun x hx => ?_
      same := fun x hx => ?_ }
  · rw [List.length_map, Spec.length_unrank] at hi
    have := Nat.mul_add_lt_mul hs hi
    omega
  · have hi' : i < p.Lo := by simpa [ThreeSumApsp.digitList] using hi
    have := Nat.mul_add_lt_mul hI hi'
    omega
  · have h := sdig4 x hx
    rwa [Nat.mod_eq_of_lt (show x < 4 ^ p.m from hx)] at h
  · show μDig4 x = μ x
    rw [fDig4 x (by omega), fDig3 x (by omega), fBand x (by omega), fMask x (by omega),
      fPhi x (by omega), fPas x (by omega)]

/-- **The second part of shared.** -/
theorem sharedB_spec (std : Std lim) {c : ℕ} (C : SharedCallees lim P c) {d : ℕ} {p : Par}
    (hmL : p.m ≤ p.L) {aX aY b0 : ℕ} (hd : d + (p.L + 3) ≤ lim.depth)
    (hsp : p.sharedEnd b0 ≤ lim.space) (h10 : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word)
    (μ : ℕ → ℤ) (r0 : ℤ) :
    Ends lim P d sharedB ⟨frame (sharedLocA p aX aY b0 r0), μ⟩ (sharedTimeB c p) fun σ' =>
      (∃ r, σ'.loc = frame (sharedLocB p aX aY b0 r)) ∧ SharedB p b0 μ σ'.mem := by
  have hw := std.space_le
  have h100 := std.const_le
  have hplaces := p.places b0
  have hsizes := p.sizes hmL
  have eKK : p.KK = p.K0 * p.K0 := rfl
  have hTw := Par.ten_T_le h10
  unfold sharedB sharedTimeB sharedLocA
  -- K := binom(L, m)
  light_call (C.binom p.L p.m (p.aPAS b0) μ (by omega) hmL
    (le_trans (by exact_mod_cast p.two_pow_le_T) (by omega : (p.T : ℤ) ≤ lim.word)))
    with r μPas ⟨hr, fPas⟩
  obtain rfl : r = (p.K : ℕ) := hr
  -- K₀ := ⌊√K⌋ and K₀²
  light_call (C.sqrt p.K μPas (by push_cast; omega)) with r μPas' ⟨hr, hμ⟩
  obtain rfl : r = (p.K0 : ℕ) := hr
  obtain rfl : μPas = μPas' := hμ.symm
  light_set (p.KK : ℕ)
  -- the coefficients and the table of subsets
  light_call (C.coef (p.aPHI b0) μPas (by omega)) with rPhi μPhi ⟨sphi, spsi, fPhi⟩
  light_call (C.subsets p.L p.m p.KK (p.aMASK b0) μPhi (by omega) hmL p.KK_le_K
    (by push_cast; omega)) with rMask μMask ⟨smask, fMask⟩
  -- band and block of every row
  light_set (p.aBAND b0 : ℕ)
  light_set (p.aBLOCK b0 : ℕ)
  light_set (p.aDIG3 b0 : ℕ)
  light_call (C.counters p.N p.K0 p.N0 (p.aBAND b0) μMask (by omega) (by omega)
    (by omega) (by push_cast; omega)) with rBand μBand ⟨sband, fBand⟩
  -- the digits of every row and of every column
  light_call (C.digits p.N 3 p.Lo (p.aDIG3 b0) μBand (by omega) (by norm_num)
    (by push_cast; omega) (by omega)) with rDig3 μDig3 ⟨sdig3, fDig3⟩
  light_set (p.aDIG4 b0 : ℕ)
  light_call (C.digits p.D 4 p.m (p.aDIG4 b0) μDig3 (by omega) (by norm_num)
    (by push_cast; omega) (by omega)) with rDig4 μDig4 ⟨sdig4, fDig4⟩
  light_set (p.aENCA b0 : ℕ)
  exact ⟨⟨rDig4, rfl⟩,
    .of_calls fPas sphi spsi fPhi smask fMask sband fBand sdig3 fDig3 sdig4 fDig4⟩

/-- What bandArray reads of the tables. -/
theorem SharedTables.bandTables {p : Par} {b0 : ℕ} {μ : ℕ → ℤ} (h : SharedTables p b0 μ) :
    BandTables p μ (p.aMASK b0) (p.aDIG3 b0) (p.aDIG4 b0) (p.aENCA b0) := by
  have hplaces := p.places b0
  exact ⟨h.mask, h.dig3, h.dig4, by omega, by omega, by omega⟩

/-- The addresses that the shared stage hands to encodeBands: the coefficients stand at tab, and the
encodings are written from enc on. -/
@[simp] def Par.bandsArgs (p : Par) (b0 tab enc : ℕ) : BandsArgs where
  mask := p.aMASK b0
  dig3 := p.aDIG3 b0
  dig4 := p.aDIG4 b0
  arr := p.aARR b0
  zs := p.aZS b0
  tab := tab
  p7 := p.aP7 b0
  p10 := p.aP10 b0
  enc := enc

/-- What encodeBands assumes holds once the tables are there, for either of the two areas enc of
encodings. -/
theorem SharedTables.bandsPre {p : Par} {b0 tab enc : ℕ} {μ : ℕ → ℤ} {coefs : List ℤ} {V : ℤ}
    (h : SharedTables p b0 μ) (hsp : p.sharedEnd b0 ≤ lim.space) (hV0 : 0 ≤ V)
    (hVB : 7 ^ (p.L + 1) * V ≤ lim.word) (coef : Seg μ tab coefs) (coef_le : tab + 70 ≤ enc)
    (le_enc : p.aENCA b0 ≤ enc) (enc_le : enc + p.nB * p.T ≤ p.aARR b0) :
    BandsPre lim p μ (p.bandsArgs b0 tab enc) coefs V := by
  have hplaces := p.places b0
  exact
    { tables := h.bandTables.mono le_enc
      coef := coef
      coef_le := coef_le
      p7 := h.p7
      p7_le := show p.aP7 b0 + (p.L + 1) ≤ enc by omega
      p10 := h.p10
      p10_le := show p.aP10 b0 + (p.L + 1) ≤ enc by omega
      enc_le := enc_le
      arr_le := show p.aARR b0 + p.S7 ≤ p.aZS b0 by omega
      zs_le := show p.aZS b0 + p.S7 ≤ lim.space by omega
      V_nonneg := hV0
      word := hVB }

/-- The number of bands, from the band of the last row. -/
theorem nB_eq (p : Par) (hmL : p.m ≤ p.L) :
    (p.N = 0 → p.nB = 0) ∧ (0 < p.N → p.nB = (p.N - 1) / (p.K0 * p.N0) + 1) := by
  have hb : 0 < p.K0 * p.N0 := Nat.mul_pos (K0_pos hmL) (N0_pos _ _)
  have e : p.nB = (p.N + p.K0 * p.N0 - 1) / (p.K0 * p.N0) := rfl
  constructor
  · intro h
    rw [e, h, Nat.zero_add]
    exact Nat.div_eq_of_lt (by omega)
  · intro h
    rw [e, ← Nat.add_div_right _ hb]
    congr 1
    omega

/-- **The number of bands**: 0 if there is no row, and else one more than the band of the last
row. -/
theorem sharedBands_spec (std : Std lim) {d : ℕ} {p : Par} (hmL : p.m ≤ p.L) {aX aY b0 : ℕ}
    (hsp : p.sharedEnd b0 ≤ lim.space) (μ : ℕ → ℤ) (r0 : ℤ) (tb : SharedTables p b0 μ) :
    Ends lim P d sharedBands ⟨frame (sharedLocB p aX aY b0 r0), μ⟩ 13 fun σ' =>
      σ' = ⟨frame (setLocal (sharedLocB p aX aY b0 r0) Bands (p.nB : ℕ)), μ⟩ := by
  have hw := std.space_le
  have h100 := std.const_le
  have hplaces := p.places b0
  obtain ⟨hnB0, hnB1⟩ := nB_eq p hmL
  unfold sharedBands sharedLocB
  refine Ends.iteLast (fun hN => ?_) (fun hN => ?_)
  · -- nB := 0
    have hNzero : p.N = 0 := by simpa using hN
    exact Ends.setTo (p.nB : ℕ) rfl (by simp [hnB0 hNzero]; omega)
  · -- nB := mem[BAND + (N - 1)] + 1
    have hNpos : 0 < p.N := Nat.pos_of_ne_zero (by simpa using hN)
    have hlast := tb.band (p.N - 1) (by omega)
    have haddr : ((p.aBAND b0 : ℤ) + ((p.N : ℤ) - 1)).toNat = p.aBAND b0 + (p.N - 1) := by omega
    have hle : (p.N - 1) / (p.K0 * p.N0) ≤ p.N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
    have hnB := hnB1 hNpos
    generalize (p.N - 1) / (p.K0 * p.N0) = q at hlast hle hnB
    exact Ends.setTo (p.nB : ℕ) rfl (by light_side [haddr, hlast, hnB])

/-- What the two calls of encodeBands and the stores of the directory leave in the memory. -/
theorem SharedReady.of_calls {p : Par} (hmL : p.m ≤ p.L) {aX aY b0 : ℕ}
    {X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ}
    {Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ} {μ μEncA μEncB μDir : ℕ → ℤ}
    (tb : SharedTables p b0 μ)
    (sA : ∀ β < p.nB, Seg μEncA (p.aENCA b0 + β * p.T)
      (Spec.arrT (encodingL (bandArrayL (Spec.stdLayout hmL) X β))))
    (fEncA : SameOutside μ μEncA (p.aENCA b0) (p.sharedEnd b0 - p.aENCA b0))
    (sB : ∀ β < p.nB, Seg μEncB (p.aENCB b0 + β * p.T)
      (Spec.arrT (encodingR (bandArrayR (Spec.stdLayout hmL) Y β))))
    (fEncB : SameOutside μEncA μEncB (p.aENCB b0) (p.sharedEnd b0 - p.aENCB b0))
    (sdir : SegN μDir b0 (dirList p aX aY b0)) (fDir : SameOutside μEncB μDir b0 31) :
    SharedReady p hmL aX aY b0 X Y μDir ∧ SameOutside μ μDir b0 (p.sharedEnd b0 - b0) := by
  have hplaces := p.places b0
  have above : ∀ x, p.aP3 b0 ≤ x → μDir x = μEncB x := fun x hx => fDir x (Or.inr (by omega))
  have tbDir : SharedTables p b0 μDir := tb.congr fun x h1 h2 => by
    rw [above x h1, fEncB x (Or.inl (by omega)), fEncA x (Or.inl h2)]
  refine ⟨{ tbDir with
    dir := sdir
    encA := fun β hβ => (sA β hβ).congr fun i hi => ?_
    encB := fun β hβ => (sB β hβ).congr fun i hi => above _ (by omega) }, fun x hx => ?_⟩
  · rw [Spec.length_arrT] at hi
    have := Nat.mul_add_lt_mul hβ (show i < p.T from hi)
    rw [above _ (by omega), fEncB _ (Or.inl (by omega))]
  · show μDir x = μ x
    rw [fDir x (by omega), fEncB x (by omega), fEncA x (by omega)]

/-- **The third part of shared.** -/
theorem sharedC_spec (std : Std lim) {c : ℕ} (C : SharedCallees lim P c) {d : ℕ} {p : Par}
    (hmL : p.m ≤ p.L) {aX aY b0 : ℕ} (hd : d + (p.L + 3) ≤ lim.depth)
    (hsp : p.sharedEnd b0 ≤ lim.space) (h10 : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word)
    (μ : ℕ → ℤ) (r0 : ℤ) {X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ}
    {Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ} {V : ℤ} (hX : MatAt μ aX X)
    (hY : MatAt μ aY Y) (hXle : aX + p.N * p.D ≤ b0) (hYle : aY + p.D * p.N ≤ b0) (hV0 : 0 ≤ V)
    (hVX : ∀ i j, |X i j| ≤ V) (hVY : ∀ i j, |Y i j| ≤ V) (hVB : 7 ^ (p.L + 1) * V ≤ lim.word)
    (tb : SharedTables p b0 μ) :
    Ends lim P d sharedC ⟨frame (sharedLocB p aX aY b0 r0), μ⟩ (sharedTimeC c p) fun σ' =>
      SharedReady p hmL aX aY b0 X Y σ'.mem ∧ SameOutside μ σ'.mem b0 (p.sharedEnd b0 - b0) := by
  have hw := std.space_le
  have h100 := std.const_le
  have hplaces := p.places b0
  have hsizes := p.sizes hmL
  have hTw := Par.ten_T_le h10
  unfold sharedC sharedTimeC
  -- the number of bands
  refine Ends.next 13 ((sharedBands_spec std hmL hsp μ r0 tb).mono le_rfl ?_)
  rintro _ rfl
  unfold sharedLocB
  -- the last four addresses
  light_set (p.aENCB b0 : ℕ)
  light_set (p.aARR b0 : ℕ)
  light_set (p.aZS b0 : ℕ)
  light_set (p.sharedEnd b0 : ℕ)
  -- the encodings of the row bands of X
  have preA : BandsPre lim p μ (p.bandsArgs b0 (p.aPHI b0) (p.aENCA b0)) Spec.phiFlat V :=
    tb.bandsPre hsp hV0 hVB tb.phi (coef_le := by omega) (le_enc := le_rfl) (enc_le := by omega)
  light_call (C.bandsL p hmL _ aX μ X V preA hX
    (hXle.trans (show b0 ≤ p.aENCA b0 by omega)) hVX) with rEncA μEncA ⟨sA, fEncA⟩
  -- the encodings of the column bands of Y
  have lowEncA : ∀ x < p.aENCA b0, μEncA x = μ x := fun x hx => fEncA x (Or.inl hx)
  have tbEncA : SharedTables p b0 μEncA := tb.congr fun x _ hx => lowEncA x hx
  have hYle' : aY + ThreeSumApsp.D p.m * p.N ≤ p.aENCA b0 := le_trans hYle (by omega)
  have preB : BandsPre lim p μEncA (p.bandsArgs b0 (p.aPSI b0) (p.aENCB b0)) Spec.psiFlat V :=
    tbEncA.bandsPre hsp hV0 hVB tbEncA.psi (coef_le := by omega) (le_enc := by omega)
      (enc_le := by omega)
  light_call (C.bandsR p hmL _ aY μEncA Y V preB (hY.congr_below lowEncA hYle')
    (hYle.trans (show b0 ≤ p.aENCB b0 by omega)) hVY) with rEncB μEncB ⟨sB, fEncB⟩
  -- the directory
  refine (storeLocals_spec hw (base := b0) _ (by simp) _ 0 μEncB (by simp; omega)).mono
    (by simp; omega) ?_
  rintro ⟨_, μDir⟩ ⟨sdir, fDir⟩
  exact SharedReady.of_calls hmL tb sA fEncA sB fEncB (by simpa [SegN, dirList] using sdir)
    (by simpa using fDir)

/-- The time of the shared stage has the shape of its entry. -/
theorem sharedTime_le (c : ℕ) (p : Par) :
    sharedTimeA c p + (sharedTimeB c p + sharedTimeC c p) ≤ (12 * c + 600) * sharedShape p := by
  unfold sharedTimeA sharedTimeB sharedTimeC sharedShape
  -- The terms that are not in the shape: L + 1 ≤ (L + 1)², N + 1 ≤ (N + 1) (L - m + 1), 1 ≤ (L +
  -- 1)².
  have hL : p.L + 1 ≤ (p.L + 1) ^ 2 := Nat.le_self_pow (by omega) _
  have hN : p.N + 1 ≤ (p.N + 1) * (p.Lo + 1) := Nat.le_mul_of_pos_right _ (by omega)
  generalize (p.L + 1) ^ 2 = s, Nat.sqrt p.K + 1 = q, (p.KK + 1) * (p.L + 1) = u,
    (p.N + 1) * (p.Lo + 1) = w, (p.D + 1) * (p.m + 1) = x,
    p.nB * (p.T + bandArrayShape p) = y at hL hN ⊢
  have hcL := Nat.mul_le_mul_left c hL
  have hcN := Nat.mul_le_mul_left c hN
  have hc1 := Nat.mul_le_mul_left c (show 1 ≤ s by omega)
  have hy : c * (y + 1) = c * y + c := Nat.mul_succ c y
  have hright : (12 * c + 600) * (s + q + u + w + x + y) = 12 * (c * s) + 12 * (c * q)
      + 12 * (c * u) + 12 * (c * w) + 12 * (c * x) + 12 * (c * y)
      + 600 * (s + q + u + w + x + y) := by ring
  omega

/-- The tables of the first part are still there after the second part. -/
theorem SharedTables.of_parts {p : Par} {b0 : ℕ} {μ μA μB : ℕ → ℤ} (hA : SharedA p b0 μ μA)
    (hB : SharedB p b0 μA μB) : SharedTables p b0 μB := by
  have hplaces := p.places b0
  have lp : ∀ b, (powList b (p.L + 1)).length = p.L + 1 := fun b => length_powList b _
  exact
    { hB.toRowTables with
      p3 := hA.p3.keep (by light_keep [hB.same, lp])
      p4 := hA.p4.keep (by light_keep [hB.same, lp])
      p7 := hA.p7.keep (by light_keep [hB.same, lp])
      p10 := hA.p10.keep (by light_keep [hB.same, lp]) }

/-- **shared** meets its entry of the map: if every callee meets its entry with the constant c, then
shared does with the constant 12 c + 600. -/
theorem shared_entry (std : Std lim) (hP : P[pShared]? = some sharedBody) {c : ℕ}
    (C : SharedCallees lim P c) {c' : ℕ} (hc : 12 * c + 600 ≤ c') : SharedSpec lim P c' := by
  intro p hmL aX aY b0 μ X Y V pre d hd
  have hplaces := p.places b0
  refine .mono_const (.of_body hP (Ends.mono ?_ (sharedTime_le c p) fun _ h => h)) hc
  rw [← frame_append_zeros [(p.L : ℤ), p.m, p.N, p.D, aX, aY, b0] 26]
  unfold sharedBody
  -- the first part
  light_piece (sharedA_spec std C hmL hd pre.space pre.ten μ) with ⟨locA, μA⟩ ⟨⟨rA, hlocA⟩, hA⟩
  obtain rfl : locA = _ := hlocA
  dsimp only at hA
  -- the second part
  light_piece (sharedB_spec std C hmL hd pre.space pre.ten μA rA) with ⟨locB, μB⟩ ⟨⟨rB, hlocB⟩, hB⟩
  obtain rfl : locB = _ := hlocB
  dsimp only at hB
  -- the third part; the matrices lie below the block, and max V 0 bounds their entries as well
  have low : ∀ x < b0, μB x = μ x := fun x hx => by
    rw [hB.same x (Or.inl (by omega)), hA.same x (Or.inl (by omega))]
  have hVB' : 7 ^ (p.L + 1) * max V 0 ≤ lim.word := by
    rcases le_total V 0 with h | h
    · rw [max_eq_right h, mul_zero]
      exact le_trans (by norm_num) std.const_le
    · rw [max_eq_left h]
      exact pre.seven
  refine (sharedC_spec std C hmL hd pre.space pre.ten μB rB (pre.matX.congr_below low pre.belowX)
    (pre.matY.congr_below low pre.belowY) pre.belowX pre.belowY (le_max_right V 0)
    (fun i j => (pre.absX i j).trans (le_max_left _ _))
    (fun i j => (pre.absY i j).trans (le_max_left _ _)) hVB' (.of_parts hA hB)).mono (by omega) ?_
  rintro σ' ⟨hR, hf⟩
  exact ⟨hR, fun x hx => by rw [hf x hx, hB.same x (by omega), hA.same x (by omega)]⟩

end Light.Sec2

end
end

section

/-!
# The tries of all tiles

Proof of Theorem 30, "Preprocessing": "Finally, we compute the values of all the boxes of each of
the at most 4N²/M tiles". The routine `tile` builds the trie of a tile, and this routine calls it
for every tile. The tiles are taken in row-major order. Three pointers move along: the address of
the encoding of the row band, that of the column band, and the cell for the root of the tile. The
text has three parts, one inside the other: one tile (`allTilesStep`), one row of tiles
(`allTilesRow`), all rows (`allTilesBody`). The invariant `AllTiles.Inv` says what the memory holds
before the tile (β, β'); there is one lemma for each part.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The program -/

namespace AllTiles

/-- The local variables of `allTiles`: the arguments aENCA, aENCB, nB, T, aR, tr, fp, cur, box, L,
mt; the row band β, the column band β', the cell for the root of the tile, the address of the
encoding of the row band, that of the column band, and a local for a result that is not used. -/
abbrev EncA : ℕ := 0
@[inherit_doc EncA] abbrev EncB : ℕ := 1
@[inherit_doc EncA] abbrev Bands : ℕ := 2
@[inherit_doc EncA] abbrev Leaves : ℕ := 3
@[inherit_doc EncA] abbrev RootTab : ℕ := 4
@[inherit_doc EncA] abbrev Tries : ℕ := 5
@[inherit_doc EncA] abbrev Free : ℕ := 6
@[inherit_doc EncA] abbrev Cur : ℕ := 7
@[inherit_doc EncA] abbrev Box : ℕ := 8
@[inherit_doc EncA] abbrev Levels : ℕ := 9
@[inherit_doc EncA] abbrev Last : ℕ := 10
@[inherit_doc EncA] abbrev RowBand : ℕ := 11
@[inherit_doc EncA] abbrev ColBand : ℕ := 12
@[inherit_doc EncA] abbrev RootPtr : ℕ := 13
@[inherit_doc EncA] abbrev RowEnc : ℕ := 14
@[inherit_doc EncA] abbrev ColEnc : ℕ := 15
@[inherit_doc EncA] abbrev Void : ℕ := 16

end AllTiles

open AllTiles in
/-- One tile, and on to the next column band. -/
def allTilesStep : Stmt :=
  .call Proc.tile [v RowEnc, v ColEnc, v RootPtr, v Tries, v Free, v Cur, v Box, v Levels, v Last]
    Void ;;
  .set RootPtr (v RootPtr +' k 1) ;;
  .set ColEnc (v ColEnc +' v Leaves) ;;
  .set ColBand (v ColBand +' k 1)

open AllTiles in
/-- One row of tiles, and on to the first tile of the next row band. -/
def allTilesRow : Stmt :=
  .while (v ColBand <' v Bands) allTilesStep ;;
  .set RowEnc (v RowEnc +' v Leaves) ;;
  .set RowBand (v RowBand +' k 1) ;;
  .set ColBand (k 0) ;;
  .set ColEnc (v EncB)

open AllTiles in
/-- allTiles(aENCA, aENCB, nB, T, aR, tr, fp, cur, box, L, mt). -/
def allTilesBody : Stmt :=
  .set RowBand (k 0) ;;
  .set ColBand (k 0) ;;
  .set RootPtr (v RootTab) ;;
  .set RowEnc (v EncA) ;;
  .set ColEnc (v EncB) ;;
  .set Void (k 0) ;;
  .while (v RowBand <' v Bands) allTilesRow

namespace AllTiles

/-! ## The invariant and one tile -/

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {x : AllTilesArgs} {β β' : ℕ} {σ : State}

/-- The tries and the roots of the tiles before the tile (β, β'). -/
def triesBefore (x : AllTilesArgs) (β β' : ℕ) : TrieStore :=
  allTries x.L x.m x.t (tilesBefore x.nB x.encA x.encB β β')

/-- What the memory μ' holds before the tile (β, β'): the tries and the roots of the tiles before
it; nothing below cur or behind the trie area has changed since μ. -/
structure Mem (μ μ' : ℕ → ℤ) (x : AllTilesArgs) (β β' : ℕ) : Prop where
  trie : TrieMem μ' x.tr x.cap x.fp (triesBefore x β β').cells
  roots : SegN μ' x.aR (triesBefore x β β').roots
  same : SameOn x.Kept μ μ'

/-- The state before the tile (β, β'): the three pointers stand at this tile, and the memory is as
Mem says. -/
def Inv (μ : ℕ → ℤ) (x : AllTilesArgs) (β β' : ℕ) (σ : State) : Prop :=
  ∃ (void : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [x.aENCA, x.aENCB, x.nB, (10 ^ x.L : ℕ), x.aR, x.tr, x.fp, x.cur, x.box, x.L,
      (x.m - x.t : ℕ), β, β', (x.aR + (β * x.nB + β') : ℕ), (x.aENCA + β * 10 ^ x.L : ℕ),
      (x.aENCB + β' * 10 ^ x.L : ℕ), void], μ'⟩ ∧
    Mem μ μ' x β β'

/-- The arguments of the call of `tile` for the tile (β, β'), and the data behind them. -/
def tileArgs (x : AllTilesArgs) (β β' : ℕ) : TileArgs where
  L := x.L
  m := x.m
  t := x.t
  encA := x.encA β
  encB := x.encB β'
  aA := x.aENCA + β * 10 ^ x.L
  aB := x.aENCB + β' * 10 ^ x.L
  tr := x.tr
  cap := x.cap
  fp := x.fp
  cur := x.cur
  box := x.box
  aR := x.aR
  s := triesBefore x β β'
  old := storedAll x.L x.m x.t (tilesBefore x.nB x.encA x.encB β β')
  lo := 1

/-- The surroundings of the tile (β, β'). -/
private theorem tileCtx (C : AllTilesPre lim μ x) (hβ : β < x.nB) (hβ' : β' < x.nB) :
    TileCtx lim x.L x.m x.t (x.encA β) (x.encB β') (x.aENCA + β * 10 ^ x.L)
      (x.aENCB + β' * 10 ^ x.L) x.tr x.cap x.fp x.cur x.box := by
  have horder := C.order
  have hrow := Nat.mul_add_le_mul hβ (le_refl (10 ^ x.L))
  have hcol := Nat.mul_add_le_mul hβ' (le_refl (10 ^ x.L))
  obtain ⟨A, B, hA, hB, hAB⟩ := C.value_le
  generalize β * 10 ^ x.L = a at *
  generalize β' * 10 ^ x.L = b at *
  generalize x.nB * 10 ^ x.L = z at *
  generalize x.nB * x.nB = q at *
  exact
    { std := C.std, ht := C.t_le, hmL := C.m_le, value_le := ⟨A, B, hA β hβ, hB β' hβ', hAB⟩
      pow_le := C.pow_le, layout := by light_order }

/-- Each tile before (β, β') has one root. -/
private theorem length_roots_triesBefore (x : AllTilesArgs) (β β' : ℕ) :
    (triesBefore x β β').roots.length = β * x.nB + β' := by
  rw [triesBefore, length_roots_allTries, length_tilesBefore]

/-- Before the tile (β, β') the memory holds what tile assumes. -/
private theorem tileArgs_pre (C : AllTilesPre lim μ x) (hβ : β < x.nB) (hβ' : β' < x.nB)
    {μ' : ℕ → ℤ} (M : Mem μ μ' x β β') : TilePre lim μ' (tileArgs x β β') := by
  light_facts C
  have hi := Nat.mul_add_lt_mul hβ hβ'
  have hrow := Nat.mul_add_le_mul hβ (le_refl (10 ^ x.L))
  have hcol := Nat.mul_add_le_mul hβ' (le_refl (10 ^ x.L))
  have hlenR := length_roots_triesBefore x β β'
  have hlenT := length_allTries_le x.L x.m x.t (tilesBefore x.nB x.encA x.encB β β')
  rw [length_tilesBefore] at hlenT
  have hroom := Nat.mul_add_le_mul hi (le_refl (11 * (1 + x.L * (boxes x.L x.m x.t).card)))
  have hA : Seg μ' (x.aENCA + β * 10 ^ x.L) (arrT (x.encA β)) :=
    (C.segA β hβ).keep (by light_keep [M.same, length_arrT (x.encA β)])
  have hB : Seg μ' (x.aENCB + β' * 10 ^ x.L) (arrT (x.encB β')) :=
    (C.segB β' hβ').keep (by light_keep [M.same, length_arrT (x.encB β')])
  have hlenT' : (triesBefore x β β').cells.length
      ≤ 1 + (β * x.nB + β') * (11 * (1 + x.L * (boxes x.L x.m x.t).card)) := hlenT
  exact
    { ctx := tileCtx C hβ hβ'
      rep := allTries_rep x.L x.m x.t _
      trie := M.trie
      roots := M.roots
      segA := hA
      segB := hB
      room := by simp only [tileArgs]; omega
      rootsPlace := by simp only [tileArgs, TileArgs.cells]; omega }

/-- The tries after the tile (β, β'). -/
private theorem tries_tileArgs (x : AllTilesArgs) (β β' : ℕ) :
    (tileArgs x β β').tries = triesBefore x β (β' + 1) := by
  rw [triesBefore, tilesBefore_succ, allTries_snoc]
  rfl

/-- The call of `tile` for the tile (β, β') leads from the memory before this tile to the memory
before the next one. -/
private theorem tile_meets (hTile : TileSpec lim P) (C : AllTilesPre lim μ x) (hβ : β < x.nB)
    (hβ' : β' < x.nB) (hd : d + 3 ≤ lim.depth) {μ' : ℕ → ℤ} (M : Mem μ μ' x β β') :
    Meets lim P Proc.tile d [(x.aENCA + β * 10 ^ x.L : ℕ), (x.aENCB + β' * 10 ^ x.L : ℕ),
      (x.aR + (β * x.nB + β') : ℕ), x.tr, x.fp, x.cur, x.box, x.L, (x.m - x.t : ℕ)] μ'
      (tTile x.L x.m x.t) fun _ μ'' => Mem μ μ'' x β (β' + 1) := by
  have horder := C.order
  have hlenR := length_roots_triesBefore x β β'
  have hi := Nat.mul_add_lt_mul hβ hβ'
  have hmeets := hTile _ μ' (tileArgs_pre C hβ hβ' M) _ hd
  rw [← hlenR]
  refine hmeets.mono le_rfl fun _ μ'' ⟨htrie, hroots, same⟩ =>
    ⟨tries_tileArgs x β β' ▸ htrie, tries_tileArgs x β β' ▸ hroots,
      M.same.then same fun c hc => ⟨hc, ?_⟩⟩
  -- a cell below cur or behind the trie area is none of those that tile may change
  have hc' : c < x.cur ∨ x.tr + x.cap ≤ c := hc
  simp only [TileArgs.Kept, tileArgs, Outside]
  omega

/-- One tile: the call, and the pointers move on. -/
private theorem step_spec (hTile : TileSpec lim P) (C : AllTilesPre lim μ x) (hβ : β < x.nB)
    (hβ' : β' < x.nB) (hd : d + 4 ≤ lim.depth) (h : Inv μ x β β' σ) :
    Ends lim P d allTilesStep σ (tTile x.L x.m x.t + 23) (Inv μ x β (β' + 1)) := by
  obtain ⟨void, μ₁, rfl, M⟩ := h
  light_facts C C.std
  -- tile(rowEnc, colEnc, rootPtr, …)
  light_call (tile_meets hTile C hβ hβ' (by omega) M) with void' μ₂ M₂
  -- rootPtr := rootPtr + 1; colEnc := colEnc + leaves; colBand := colBand + 1
  have hptr : x.aR + (β * x.nB + (β' + 1)) = x.aR + (β * x.nB + β') + 1 := by ring
  have hcol : x.aENCB + (β' + 1) * 10 ^ x.L = x.aENCB + β' * 10 ^ x.L + 10 ^ x.L := by ring
  have hi := Nat.mul_add_lt_mul hβ hβ'
  have hcolS := Nat.mul_add_le_mul hβ' (le_refl (10 ^ x.L))
  have hbands : x.nB ≤ x.nB * 10 ^ x.L := Nat.le_mul_of_pos_right _ (by positivity)
  unfold Inv
  rw [hptr, hcol]
  -- names for the products
  generalize β * x.nB + β' = ptr at *
  generalize x.aENCA + β * 10 ^ x.L = row at *
  generalize β' * 10 ^ x.L = off at *
  generalize x.nB * 10 ^ x.L = all at *
  generalize 10 ^ x.L = leaves at *
  light_set (x.aR + ptr + 1 : ℕ)
  light_set (x.aENCB + off + leaves : ℕ)
  light_set (β' + 1 : ℕ)
  exact ⟨void', μ₂, rfl, M₂⟩

/-! ## One row, and all rows -/

/-- One row of tiles. -/
private theorem row_spec (hTile : TileSpec lim P) (C : AllTilesPre lim μ x) (hβ : β < x.nB)
    (hd : d + 4 ≤ lim.depth) (h : Inv μ x β 0 σ) :
    Ends lim P d allTilesRow σ (x.nB * (tTile x.L x.m x.t + 27) + 16) (Inv μ x (β + 1) 0) := by
  light_facts C C.std
  -- while β' < nB: one tile
  refine Ends.next _ (Ends.whileConst (Inv μ x β) x.nB (tTile x.L x.m x.t + 23) h ?round ?done
    le_rfl) (by simp; ring_nf; omega)
  case round =>
    rintro β' σ hβ' hI
    have hstep := step_spec hTile C hβ hβ' hd hI
    obtain ⟨void, μ', rfl, -⟩ := hI
    exact ⟨by simp, by simpa using hβ', hstep⟩
  case done =>
    rintro _ ⟨void, μ', rfl, M⟩
    refine ⟨by simp, by simp, ?_⟩
    -- rowEnc := rowEnc + leaves; rowBand := rowBand + 1; colBand := 0; colEnc := encB
    have hptr : x.aR + ((β + 1) * x.nB + 0) = x.aR + (β * x.nB + x.nB) := by ring
    have hrow : x.aENCA + (β + 1) * 10 ^ x.L = x.aENCA + β * 10 ^ x.L + 10 ^ x.L := by ring
    have hcol : x.aENCB + 0 * 10 ^ x.L = x.aENCB := by ring
    have hrowS := Nat.mul_add_le_mul hβ (le_refl (10 ^ x.L))
    have hbands : x.nB ≤ x.nB * 10 ^ x.L := Nat.le_mul_of_pos_right _ (by positivity)
    have hbefore : triesBefore x β x.nB = triesBefore x (β + 1) 0 := by
      rw [triesBefore, tilesBefore_row, triesBefore]
    have M' : Mem μ μ' x (β + 1) 0 := ⟨hbefore ▸ M.trie, hbefore ▸ M.roots, M.same⟩
    unfold Inv
    rw [hptr, hrow, hcol]
    -- names for the products
    generalize x.aR + (β * x.nB + x.nB) = ptr at *
    generalize β * 10 ^ x.L = off at *
    generalize x.nB * 10 ^ x.L = all at *
    generalize 10 ^ x.L = leaves at *
    light_set (x.aENCA + off + leaves : ℕ)
    light_set (β + 1 : ℕ)
    light_set (0 : ℕ)
    light_set (x.aENCB : ℕ)
    exact ⟨void, μ', rfl, M'⟩

/-- The time of all rows. -/
private theorem time_le (nB T : ℕ) : 12 + (nB * (4 + (nB * (T + 27) + 16)) + 4)
    ≤ nB * (nB * (T + 80) + 40) + 30 := by
  have hrow : nB * (T + 27) ≤ nB * (T + 80) := Nat.mul_le_mul_left _ (by omega)
  have hall : nB * (4 + (nB * (T + 27) + 16)) ≤ nB * (nB * (T + 80) + 40) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end AllTiles

open AllTiles in
/-- **`allTiles`** meets its specification. -/
theorem allTiles_spec {lim : Limits} {P : Program} (hP : P[Proc.allTiles]? = some allTilesBody)
    (hTile : TileSpec lim P) : AllTilesSpec lim P := by
  intro x μ C
  refine fun d hd => ⟨allTilesBody, hP, ?_⟩
  light_facts C.std
  have htime := time_le x.nB (tTile x.L x.m x.t)
  unfold tAllTiles
  -- β := 0; β' := 0; the three pointers at the first tile
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  light_set (x.aR : ℕ)
  light_set (x.aENCA : ℕ)
  light_set (x.aENCB : ℕ)
  light_set 0
  -- while β < nB: one row
  refine Ends.whileConst (fun β => Inv μ x β 0) x.nB (x.nB * (tTile x.L x.m x.t + 27) + 16) ?start
    ?round ?done (by simp; omega)
  case start =>
    refine ⟨0, μ, by simp, ?_, ?_, .refl⟩
    · rw [triesBefore, tilesBefore_zero]
      exact C.trie
    · rw [triesBefore, tilesBefore_zero]
      simp [allTries, SegN, Seg]
  case round =>
    rintro β σ hβ hI
    have hrow := row_spec hTile C hβ hd hI
    obtain ⟨void, μ', rfl, -⟩ := hI
    exact ⟨by simp, by simpa using hβ, hrow⟩
  case done =>
    rintro _ ⟨void, μ', rfl, M⟩
    have hall : triesBefore x x.nB 0 = x.tries := by
      rw [triesBefore, tilesBefore_all, AllTilesArgs.tries]
    exact ⟨by simp, by simp, hall ▸ M.trie, hall ▸ M.roots, M.same⟩

end Light.Sec4

end
end

section

/-!
# Bounds on the partial sums (proof of Theorem 30, "Word size")

"every value we compute is a sum of at most 10^m products of two such numbers".  A routine that adds
up numbers one after the other holds, at every moment, the sum of an initial part of a list.  This
file bounds all these sums, for two encodings whose entries are at most A and B in absolute value.

* What the dynamic program of Lemma 29 computes for a cube with e stars is at most 10^e A B
  (`abs_dpValue_le`), and so is every sum of an initial part of the ten values that it adds up
  for the cube (`abs_dp_partial_sum_le`).
* The numbers that a query adds up stand for disjoint sets of leaves contributing to its output
  string η (the paper's w), of which there are 10^m (`Lemma28.card_leaves`); so every sum of an
  initial part of them is at most 10^m A B (`abs_query_partial_sum_le`).
-/

public section

namespace ThreeSumApsp.Spec

variable {L : ℕ} {encA encB : Leaf L → ℤ} {A B : ℤ} (hA : ∀ τ, |encA τ| ≤ A)
  (hB : ∀ τ, |encB τ| ≤ B)

include hA hB

/-! ## The dynamic program of Lemma 29 -/

/-- A B ≥ 0 for bounds A, B on the two arrays. -/
theorem mul_nonneg_of_abs_le : 0 ≤ A * B :=
  mul_nonneg ((abs_nonneg _).trans (hA fun _ => Term.P0))
    ((abs_nonneg _).trans (hB fun _ => Term.P0))

/-- The product at a leaf is at most A B in absolute value. -/
private theorem abs_mul_le (τ : Leaf L) : |encA τ * encB τ| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul (hA τ) (hB τ) (abs_nonneg _) ((abs_nonneg _).trans (hA τ))

/-- What the dynamic program computes at depth e is at most 10^e A B in absolute value. -/
theorem abs_dpValue_le (e : ℕ) (π : Cube L) : |dpValue encA encB e π| ≤ 10 ^ e * (A * B) := by
  have hAB := mul_nonneg_of_abs_le hA hB
  induction e generalizing π with
  | zero =>
    rw [dpValue, pow_zero, one_mul]
    exact abs_mul_le hA hB _
  | succ e ih =>
    rw [dpValue]
    split_ifs with h
    · calc |∑ lam : Term, dpValue encA encB e (Cube.replace π ((Cube.starLevels π).max' h) lam)|
          ≤ ∑ lam : Term, |dpValue encA encB e (Cube.replace π ((Cube.starLevels π).max' h) lam)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _lam : Term, 10 ^ e * (A * B) := Finset.sum_le_sum fun lam _ => ih _
        _ = 10 ^ (e + 1) * (A * B) := by
            rw [Finset.sum_const, Finset.card_univ, card_term, nsmul_eq_mul]
            push_cast
            ring
    · rw [abs_zero]
      positivity

/-- What the dynamic program on digits computes for a cube at depth e is at most 10^e A B in
absolute value. -/
private theorem abs_dpValueD_le (e : ℕ) (π : Cube L) :
    |dpValueD (arrT encA) (arrT encB) e (digitsC π)| ≤ 10 ^ e * (A * B) := by
  rw [dpValueD_digitsC]
  exact abs_dpValue_le hA hB e π

/-- The ten values that the dynamic program adds up for a box with e + 1 stars (the proof of Lemma
29), the star at position ℓ being replaced by the ten terms in the order of their digits: every sum
of an initial part of them is at most 10^{e+1} A B. -/
theorem abs_dp_partial_sum_le (e : ℕ) (π : Cube L) (ℓ : Fin L) (k : ℕ) :
    |((tenValues (dpValueD (arrT encA) (arrT encB) e) (digitsC π) ℓ).take k).sum|
      ≤ 10 ^ (e + 1) * (A * B) := by
  refine (List.abs_sum_take_map_le (List.range 10) _ (B := 10 ^ e * (A * B))
    (fun d hd => ?_) k).trans
    (le_of_eq ?_)
  · -- each of the ten strings is a cube
    have hd' : d < 10 := List.mem_range.mp hd
    have hcube : (digitsC π).set ℓ d = digitsC (Cube.replace π ℓ (termOfIdx ⟨d, hd'⟩)) := by
      rw [digitsC_replace]
      exact congrArg _ (congrArg Fin.val (termEquiv.apply_symm_apply ⟨d, hd'⟩).symm)
    rw [hcube]
    exact abs_dpValueD_le hA hB e _
  · rw [List.length_range]
    push_cast
    ring

/-! ## A query -/

/-- Every sum of an initial part of the numbers that a query adds up is at most 10^m A B in absolute
value: the numbers stand for disjoint sets of leaves contributing to η, of which there are 10^m. -/
theorem abs_query_partial_sum_le {m t : ℕ} (ht : t ≤ m) {η : OutStr L}
    (hη : (innerSetO η).card = m) (k : ℕ) :
    |((queryTerms m t (arrT encA) (arrT encB) (storedD (arrT encA) (arrT encB))
        (digitsO η)).take k).sum| ≤ 10 ^ m * (A * B) := by
  have hcount : ((lowLeaves m t η).card : ℤ)
      + ∑ π ∈ (Vsets m t η).biUnion (BV η), ((Cube.leaves π).card : ℤ) = 10 ^ m := by
    exact_mod_cast Lemma28.card_leaves m t ht η hη
  refine (List.abs_sum_take_le_sum_abs _ k).trans ?_
  rw [queryTerms, List.map_append, List.sum_append, List.map_map, List.map_map,
    sum_lowList ht hη, sum_boxesOf ht hη]
  calc _ ≤ ∑ _τ ∈ lowLeaves m t η, A * B
        + ∑ π ∈ (Vsets m t η).biUnion (BV η), ((Cube.leaves π).card : ℤ) * (A * B) := by
        refine add_le_add (Finset.sum_le_sum fun τ _ => ?_) (Finset.sum_le_sum fun π _ => ?_)
        · -- a leaf stands for itself
          simp only [Function.comp]
          rw [leafProduct_digitsT]
          exact abs_mul_le hA hB τ
        · -- a box with e stars stands for its 10^e leaves
          simp only [Function.comp, storedD]
          rw [Cube.card_leaves, card_starLevels]
          push_cast
          exact abs_dpValueD_le hA hB _ π
    _ = 10 ^ m * (A * B) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← add_mul, hcount]

end ThreeSumApsp.Spec

end
end

section

/-!
# The boxes with e stars go into the trie of their tile (Lemma 29)

"Given the two encodings of a tile, we can compute the values of all these boxes, and store them in
the trie for that tile, in O(L) time and space per box."  "We compute the values of the boxes in
increasing order of their number of stars."  This routine handles the boxes with e stars.  It goes
through the leaves with between e and m - t symbols P₀ in lexicographic order.  For each of them it
turns the first e nines into stars, which gives the next box with e stars; computes the value of the
box, for e = 0 as the product of the two encoded numbers at its code and for e ≥ 1 as the sum of the
values of ten boxes with e - 1 stars, looked up in the trie of the tile; and inserts the box with
its value into the trie.

1. The first section is about lists only: `fillAt` is the trie array after the first i boxes, and
   `StarBox` collects what the routine needs to know about a box with stars (`exists_starBox`).
2. `FillListArgs` holds the data of one run, `FillListPre` what the routine assumes, and
   `FillList.Callees` the specifications of the routines that are called.  `FillList.Inv` is the
   invariant of the loop, and `FillList.RoundFacts` what is known in a round once the box has been
   written.  A round is the call of starFirst, the value (`value_zero_spec`, `value_succ_spec`,
   `fillValue_spec`) and the end of the round (`tail_spec`); together they are `round_spec`, and
   `body_spec` is the whole run.  `fillList_spec` is the specification.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec

/-! ## The trie array after the first boxes -/

section pure

variable {L m t : ℕ} {encA encB : Leaf L → ℤ} {e tile lo : ℕ} {roots : ℕ → ℕ}
  {old : ℕ × List ℕ → Option ℤ} {T : List ℤ}

/-- The trie array after the first i boxes with e stars. -/
def fillAt (L m t : ℕ) (encA encB : Leaf L → ℤ) (root e : ℕ) (T : List ℤ) (i : ℕ) : List ℤ :=
  fillTrie (arrT encA) (arrT encB) root e ((starBoxes L m t e).take i) T

private theorem fillAt_zero (root : ℕ) : fillAt L m t encA encB root e T 0 = T := by
  simp [fillAt, fillTrie]

private theorem fillAt_length (root : ℕ) :
    fillAt L m t encA encB root e T (nineStrs L e (m - t)).length
      = fillTrie (arrT encA) (arrT encB) root e (starBoxes L m t e) T := by
  rw [fillAt, ← length_starBoxes_eq_length_nineStrs, List.take_length]

/-- One more box: it is inserted with the value computed from the array so far. -/
private theorem fillAt_succ (root : ℕ) {i : ℕ} (hi : i < (nineStrs L e (m - t)).length) :
    fillAt L m t encA encB root e T (i + 1)
      = trieInsert (fillAt L m t encA encB root e T i) root
          (starFirst e (nineStrs L e (m - t))[i])
          (boxValue (arrT encA) (arrT encB) (fillAt L m t encA encB root e T i) root e
            (starFirst e (nineStrs L e (m - t))[i])) := by
  have hi' : i < (starBoxes L m t e).length := by rwa [length_starBoxes_eq_length_nineStrs]
  have hbox : (starBoxes L m t e)[i] = starFirst e (nineStrs L e (m - t))[i] := by simp [starBoxes]
  unfold fillAt fillTrie
  rw [← List.take_append_getElem hi', List.foldl_append, hbox]
  rfl

/-- What the tries hold after the first i boxes. -/
private theorem fillAt_rep (hroot : roots tile ≠ 0)
    (hrep : TrieRep L lo T roots (storedUpTo old tile (arrT encA) (arrT encB) L m t e [])) (i : ℕ) :
    TrieRep L lo (fillAt L m t encA encB (roots tile) e T i) roots
      (storedUpTo old tile (arrT encA) (arrT encB) L m t e ((starBoxes L m t e).take i)) :=
  fillTrie_rep hroot ((starBoxes L m t e).take i) [] T (fun _ hl => List.mem_of_mem_take hl) hrep

/-- The array grows by at most 11 L cells for each box. -/
private theorem length_fillAt_le (root i : ℕ) :
    (fillAt L m t encA encB root e T i).length ≤ T.length + 11 * L * i :=
  (length_fillTrie_le (arrT encA) (arrT encB) root e L ((starBoxes L m t e).take i)
    (fun _ hl => (starBoxes_digits (List.mem_of_mem_take hl)).1) T).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (List.length_take_le _ _)) _)

/-- An entry of the array of an encoding is a value of the encoding. -/
private theorem abs_getD_arrT_le (enc : Leaf L → ℤ) {A : ℤ} (hA : ∀ τ, |enc τ| ≤ A) {c : ℕ}
    (hc : c < 10 ^ L) : |(arrT enc).getD c 0| ≤ A := by
  have hval : (arrT enc).getD c 0 = enc (decodeT L c) :=
    getD_arrStr_of_lt termEquiv enc hc
  rw [hval]
  exact hA _

/-- What the routine needs to know about a box with e + 1 stars. -/
structure StarBox (L : ℕ) (encA encB : Leaf L → ℤ) (Ti : List ℤ) (root e : ℕ) (bx : List ℕ)
    (bound : ℤ) (p : ℕ) : Prop where
  /-- p is the position of the last star. -/
  last : lastStar bx = some p
  lt : p < L
  /-- The ten strings are stored in the trie. -/
  walk : ∀ d < 10, WalkOK Ti root (bx.set p d)
  /-- The partial sums of their values are bounded. -/
  sums : ∀ j, |((tenValues (trieLookup Ti root) bx p).take j).sum| ≤ bound
  value : boxValue (arrT encA) (arrT encB) Ti root (e + 1) bx
    = (tenValues (trieLookup Ti root) bx p).sum

/-- A box with e' + 1 stars, in a trie that holds the boxes with at most e' stars, is as `StarBox`
says. -/
private theorem exists_starBox {e' : ℕ} {Ti : List ℤ} {pre : List (List ℕ)} {bx : List ℕ} {A B : ℤ}
    (hA : ∀ τ, (digitsT τ).count 9 ≤ m → |encA τ| ≤ A)
    (hB : ∀ τ, (digitsT τ).count 9 ≤ m → |encB τ| ≤ B)
    (hrep : TrieRep L lo Ti roots
      (storedUpTo old tile (arrT encA) (arrT encB) L m t (e' + 1) pre))
    (hbx : bx ∈ starBoxes L m t (e' + 1)) :
    ∃ p, StarBox L encA encB Ti (roots tile) e' bx (10 ^ (e' + 1) * (A * B)) p := by
  obtain ⟨p, hp, hset⟩ := exists_lastStar_of_mem_starBoxes hbx
  obtain ⟨π, rfl⟩ := exists_of_mem_starBoxes bx hbx
  have hpL : p < L := by
    have hstar := ((lastStar_eq_some_iff _ _).1 hp).1
    by_contra hc
    rw [List.getD_eq_default _ _ (by rw [length_digitsC]; omega)] at hstar
    omega
  have hstored : ∀ d < 10, storedUpTo old tile (arrT encA) (arrT encB) L m t (e' + 1) pre
      (tile, (digitsC π).set p d)
        = some (dpValueD (arrT encA) (arrT encB) e' ((digitsC π).set p d)) := fun d hd =>
    storedUpTo_of_lt pre (Nat.lt_succ_self e') (hset d hd)
  have hmap : tenValues (trieLookup Ti (roots tile)) (digitsC π) p
      = tenValues (dpValueD (arrT encA) (arrT encB) e') (digitsC π) p :=
    List.map_congr_left fun d hd => hrep.lookup tile _
      (starBoxes_digits (hset d (List.mem_range.1 hd))).2 _ (hstored d (List.mem_range.1 hd))
  refine ⟨p, hp, hpL, fun d hd => hrep.walkOK tile _ (starBoxes_digits (hset d hd)).2 _
    (hstored d hd), fun j => ?_, by rw [boxValue, sumAtLastStar, hp]⟩
  -- the ten boxes have e' stars: the dynamic program reads the encodings only at retained leaves,
  -- where they agree with the clipped encodings, which are bounded everywhere
  have hclip : tenValues (dpValueD (arrT encA) (arrT encB) e') (digitsC π) p
      = tenValues (dpValueD (arrT (clipT m encA)) (arrT (clipT m encB)) e') (digitsC π) p :=
    List.map_congr_left fun d hd => (dpValueD_congr (retAgree_clipT m encA)
      (retAgree_clipT m encB) e' (hset d (List.mem_range.1 hd))).symm
  rw [hmap, hclip]
  exact abs_dp_partial_sum_le (abs_clipT_le hA) (abs_clipT_le hB) e' π ⟨p, hpL⟩ j

end pure

/-! ## The program -/

namespace FillList

/-- The local variables of fillList: the arguments (the number e of stars, the root of the trie of
the tile, the addresses of the two encodings, the base of the trie area, the address of the free
pointer, the addresses of the leaf and of the box, their length, and m - t), whether there is
another leaf, the position of the last star, the value of the box, its code, and results that are
not used. -/
abbrev Stars : ℕ := 0
@[inherit_doc Stars] abbrev Root : ℕ := 1
@[inherit_doc Stars] abbrev EncA : ℕ := 2
@[inherit_doc Stars] abbrev EncB : ℕ := 3
@[inherit_doc Stars] abbrev Area : ℕ := 4
@[inherit_doc Stars] abbrev Free : ℕ := 5
@[inherit_doc Stars] abbrev LeafAt : ℕ := 6
@[inherit_doc Stars] abbrev BoxAt : ℕ := 7
@[inherit_doc Stars] abbrev Len : ℕ := 8
@[inherit_doc Stars] abbrev MaxNines : ℕ := 9
@[inherit_doc Stars] abbrev More : ℕ := 10
@[inherit_doc Stars] abbrev LastStar : ℕ := 11
@[inherit_doc Stars] abbrev Value : ℕ := 12
@[inherit_doc Stars] abbrev Code : ℕ := 13
@[inherit_doc Stars] abbrev Junk : ℕ := 14

end FillList

open FillList

/-- The value of a box without stars: the product of the two encoded numbers at its code. -/
def fillValueZero : Stmt :=
  .call Proc.horner [v BoxAt, v Len] Code ;;
  .set Value (M (v EncA +' v Code) *' M (v EncB +' v Code))

/-- The value of the box: for a box with stars, the sum of ten values looked up in the trie that is
being filled. -/
def fillValue : Stmt :=
  .ite (v Stars =' k 0) fillValueZero
    (.call Proc.sumTen [v Area, v Root, v BoxAt, v Len, v LastStar] Value)

/-- The end of a round: insert the box with its value, and form the next leaf. -/
def fillTailStmt : Stmt :=
  .call Proc.insert [v Area, v Root, v BoxAt, v Len, v Value, v Free] Junk ;;
  .call Proc.nineNext [v LeafAt, v Len, v Stars, v MaxNines] More

/-- One round: the box of the leaf, its value, the insertion, the next leaf. -/
def fillRound : Stmt :=
  .call Proc.starFirst [v LeafAt, v BoxAt, v Len, v Stars] LastStar ;;
  fillValue ;;
  fillTailStmt

/-- fillList(e, root, encA, encB, area, free, leaf, box, len, m - t): start with the least leaf, and
handle one leaf in each round as long as there is another. -/
def fillListBody : Stmt :=
  .call Proc.nineFirst [v LeafAt, v Len, v Stars] Junk ;;
  .set More (k 1) ;;
  .while (v More =' k 1) fillRound

namespace FillListArgs

variable (x : FillListArgs)

/-- The leaves that the run goes through. -/
abbrev leaves : List (List ℕ) := nineStrs x.L x.e (x.m - x.t)

/-- The trie array after the first i boxes. -/
abbrev trieAt (i : ℕ) : List ℤ := fillAt x.L x.m x.t x.encA x.encB x.root x.e x.T i

/-- The value that the routine computes for a box, from the trie array Ti. -/
abbrev value (Ti : List ℤ) (bx : List ℕ) : ℤ :=
  boxValue (arrT x.encA) (arrT x.encB) Ti x.root x.e bx

/-- The locals: the ten arguments, and then More, LastStar, Value, Code and Junk. -/
abbrev locals (more star value code junk : ℤ) : ℕ → ℤ :=
  frame [x.e, x.root, x.aA, x.aB, x.tr, x.fp, x.cur, x.box, x.L, (x.m - x.t : ℕ), more, star, value,
    code, junk]

end FillListArgs

namespace FillList

/-- The routines that fillList calls meet their specifications. -/
structure Callees (lim : Limits) (P : Program) : Prop where
  first : NineFirstSpec lim P
  next : NineNextSpec lim P
  star : StarFirstSpec lim P
  horner : HornerSpec lim P
  insert : InsertSpec lim P
  box : SumTenSpec lim P

/-- The memory ν before round number i: leaf number i, if there is one, is at cur; the first i boxes
have been inserted; the two encodings are in place. -/
structure MemInv (μ : ℕ → ℤ) (x : FillListArgs) (i : ℕ) (ν : ℕ → ℤ) : Prop where
  leaf : ∀ h : i < x.leaves.length, SegN ν x.cur x.leaves[i]
  trie : TrieMem ν x.tr x.cap x.fp (x.trieAt i)
  segA : Seg ν x.aA (arrT x.encA)
  segB : Seg ν x.aB (arrT x.encB)
  same : SameOutsideTile μ ν x.L x.tr x.cap x.fp x.cur x.box

/-- The invariant of the loop, before round number i: the arguments are in place, More says whether
there is a leaf number i, and the memory is as `MemInv` says. -/
def Inv (μ : ℕ → ℤ) (x : FillListArgs) (i : ℕ) (σ : State) : Prop :=
  ∃ (star value code junk : ℤ) (ν : ℕ → ℤ),
    σ = ⟨x.locals (if i < x.leaves.length then 1 else 0) star value code junk, ν⟩ ∧ MemInv μ x i ν

/-- What is known in round number i once the box has been written: l is the leaf, Ti the trie array
before the round, ν the memory. -/
structure RoundFacts (μ : ℕ → ℤ) (x : FillListArgs) (i : ℕ) (l : List ℕ) (Ti : List ℤ)
    (ν : ℕ → ℤ) : Prop where
  leaf_mem : l ∈ x.leaves
  box_mem : starFirst x.e l ∈ starBoxes x.L x.m x.t x.e
  /-- nineNext goes to leaf number i + 1. -/
  next : nineNext x.e (x.m - x.t) l = x.leaves[i + 1]?
  /-- The round inserts the box with its value. -/
  succ : x.trieAt (i + 1) = trieInsert Ti x.root (starFirst x.e l) (x.value Ti (starFirst x.e l))
  /-- The trie holds the boxes with fewer stars and the first i boxes with e stars. -/
  rep : TrieRep x.L x.lo Ti x.roots (x.stored ((starBoxes x.L x.m x.t x.e).take i))
  room : Ti.length + 11 * x.L ≤ x.cap
  trie : TrieMem ν x.tr x.cap x.fp Ti
  segA : Seg ν x.aA (arrT x.encA)
  segB : Seg ν x.aB (arrT x.encB)
  leaf : SegN ν x.cur l
  box : SegN ν x.box (starFirst x.e l)
  same : SameOutsideTile μ ν x.L x.tr x.cap x.fp x.cur x.box

section round

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {x : FillListArgs} {i : ℕ} {l : List ℕ}
  {Ti : List ℤ} {ν : ℕ → ℤ} {more star value code junk : ℤ}

/-- The end of a round: the box is inserted with its value, and the next leaf is formed. -/
private theorem tail_spec (K : Callees lim P) (H : FillListPre lim μ x) (hd : d + 2 ≤ lim.depth)
    (R : RoundFacts μ x i l Ti ν) :
    Ends lim P d fillTailStmt
      ⟨x.locals more star (x.value Ti (starFirst x.e l)) code junk, ν⟩
      (tInsert x.L + tNineNext x.L + 14) (Inv μ x (i + 1)) := by
  have C := H.ctx
  have hlen := length_of_mem_nineStrs R.leaf_mem
  obtain ⟨hbox_len, hbox_digits⟩ := starBoxes_digits R.box_mem
  have hlenA := length_arrT x.encA
  have hlenB := length_arrT x.encB
  have hlayout := C.layout
  have hsame := R.same
  have hmore : (if (nineNext x.e (x.m - x.t) l).isSome then (1 : ℤ) else 0)
      = if i + 1 < x.leaves.length then 1 else 0 := by
    rw [R.next]
    simp
  -- junk := insert(area, root, box, len, value, free)
  light_call (K.insert
    { tr := x.tr, root := x.root, key := x.box, L := x.L, val := x.value Ti (starFirst x.e l),
      fp := x.fp, cap := x.cap, T := Ti, kl := starFirst x.e l } ν
    { trie := R.trie, seg := R.box, len := hbox_len, digits := hbox_digits
      walk := R.rep.insertOK x.tile H.root_ne _ hbox_len hbox_digits
      room := hbox_len ▸ R.room } _ (by omega)) with _ νins ⟨htrie, hins⟩
  dsimp only at htrie hins
  -- more := nineNext(leaf, len, stars, m - t)
  light_call (K.next x.cur x.L x.e (x.m - x.t) l νins R.leaf.keep R.leaf_mem (by omega) _
    (by omega)) with res νnext ⟨hnextLeaf, hres, hnext⟩
  rw [hmore] at hres
  rw [R.next] at hnextLeaf
  refine ⟨_, _, _, _, νnext, by rw [hres]; rfl, fun h => ?_, ?_, R.segA.keep, R.segB.keep,
    by light_keep⟩
  · rwa [List.getElem?_eq_getElem h] at hnextLeaf
  · rw [R.succ]
    exact htrie.keep

/-- The value of a box without stars. -/
private theorem value_zero_spec (K : Callees lim P) (H : FillListPre lim μ x)
    (hd : d + 2 ≤ lim.depth) (he : x.e = 0) (R : RoundFacts μ x i l Ti ν) :
    Ends lim P d fillValueZero ⟨x.locals more star value code junk, ν⟩ (tHorner x.L + 14)
      fun σ' => ∃ code' : ℤ,
        σ' = ⟨x.locals more star (x.value Ti (starFirst x.e l)) code' junk, ν⟩ := by
  have C := H.ctx
  have hw := C.std.space_le
  have hlayout := C.layout
  have hlen := length_of_mem_nineStrs R.leaf_mem
  have hdigits := ((mem_nineStrs l).1 R.leaf_mem).2.1
  obtain ⟨A, B, hA, hB, hword⟩ := C.value_le
  have hbox := R.box
  have hvalue : x.value Ti (starFirst x.e l)
      = (arrT x.encA).getD (ofDigitList 10 l) 0 * (arrT x.encB).getD (ofDigitList 10 l) 0 := by
    rw [FillListArgs.value, he, starFirst_zero, boxValue_zero _ _ Ti x.root hdigits, leafProduct]
  rw [he, starFirst_zero] at hbox
  rw [hvalue]
  have hcode : ofDigitList 10 l < 10 ^ x.L := hlen ▸ ofDigitList_lt l hdigits
  -- the leaf has at most m - t nines: the encodings agree there with the clipped ones
  have hc9 : l.count 9 ≤ x.m := ((mem_nineStrs l).1 R.leaf_mem).2.2.2.trans (Nat.sub_le _ _)
  have hAc : |(arrT x.encA).getD (ofDigitList 10 l) 0| ≤ A := by
    rw [← retAgree_clipT x.m x.encA l hlen hdigits hc9]
    exact abs_getD_arrT_le _ (abs_clipT_le hA) hcode
  have hBc : |(arrT x.encB).getD (ofDigitList 10 l) 0| ≤ B := by
    rw [← retAgree_clipT x.m x.encB l hlen hdigits hc9]
    exact abs_getD_arrT_le _ (abs_clipT_le hB) hcode
  -- code := horner(box, len)
  light_call (K.horner x.box x.L l ν hbox hlen hdigits (by omega) C.pow_le _
    (by omega)) with _ ν' ⟨rfl, hν'⟩
  obtain rfl : ν = ν' := hν'.symm
  generalize ofDigitList 10 l = c at hcode hAc hBc
  have hcellA : ν (x.aA + c) = (arrT x.encA).getD c 0 := R.segA.getD (by rwa [length_arrT]) 0
  have hcellB : ν (x.aB + c) = (arrT x.encB).getD c 0 := R.segB.getD (by rwa [length_arrT]) 0
  -- the product of two encoded numbers fits in a word
  have hprod : |(arrT x.encA).getD c 0 * (arrT x.encB).getD c 0| ≤ lim.word := by
    rw [abs_mul]
    calc |(arrT x.encA).getD c 0| * |(arrT x.encB).getD c 0|
        ≤ A * B := mul_le_mul hAc hBc (abs_nonneg _) ((abs_nonneg _).trans hAc)
      _ ≤ 10 ^ x.m * (A * B) := le_mul_of_one_le_left
          (mul_nonneg_of_abs_le (abs_clipT_le hA) (abs_clipT_le hB)) (one_le_pow₀ (by norm_num))
      _ ≤ lim.word := hword
  generalize (arrT x.encA).getD c 0 = y at hcellA hprod
  generalize (arrT x.encB).getD c 0 = z at hcellB hprod
  -- value := mem[encA + code] * mem[encB + code]
  light_set (y * z) using hcellA, hcellB, abs_le.mp hprod
  exact ⟨c, rfl⟩

/-- The value of a box with stars. -/
private theorem value_succ_spec (K : Callees lim P) (H : FillListPre lim μ x)
    (hd : d + 2 ≤ lim.depth) (he : x.e ≠ 0) (R : RoundFacts μ x i l Ti ν) :
    Ends lim P d (.call Proc.sumTen [v Area, v Root, v BoxAt, v Len, v LastStar] Value)
      ⟨x.locals more ((lastStar (starFirst x.e l)).getD 0 : ℕ) value code junk, ν⟩
      (tSumTen x.L + 7) fun σ' =>
        σ' = ⟨x.locals more ((lastStar (starFirst x.e l)).getD 0 : ℕ)
          (x.value Ti (starFirst x.e l)) code junk, ν⟩ := by
  have C := H.ctx
  obtain ⟨hbox_len, hbox_digits⟩ := starBoxes_digits R.box_mem
  obtain ⟨A, B, hA, hB, hword⟩ := C.value_le
  obtain ⟨e', he'⟩ : ∃ e', x.e = e' + 1 := ⟨x.e - 1, by omega⟩
  have hstars := H.stars_le
  have hrep := R.rep
  have hbox_mem := R.box_mem
  have hbox := R.box
  generalize starFirst x.e l = bx at hbox_mem hbox hbox_len hbox_digits ⊢
  dsimp only [FillListArgs.stored] at hrep
  rw [he'] at hrep hbox_mem
  obtain ⟨p, hstar⟩ := exists_starBox hA hB hrep hbox_mem
  have hle := R.trie.le_cap
  have hlayout := C.layout
  -- the partial sums are at most 10^{e'+1} A B ≤ 10^m A B
  have hbound : (10 : ℤ) ^ (e' + 1) * (A * B) ≤ lim.word :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
      (mul_nonneg_of_abs_le (abs_clipT_le hA) (abs_clipT_le hB))).trans hword
  have hvalue : x.value Ti bx
      = ((List.range 10).map fun d => trieLookup Ti x.root (bx.set p d)).sum := by
    rw [FillListArgs.value, he']
    exact hstar.value
  rw [hvalue, hstar.last]
  -- value := sumTen(area, root, box, len, lastStar)
  light_call (K.box
    { tr := x.tr, root := x.root, box := x.box, L := x.L, p := p, T := Ti, l := bx } ν
    { area := R.trie.seg, seg := hbox, len := hbox_len, star := hbox_len ▸ hstar.lt
      digits := hbox_digits, walk := hstar.walk
      sums := fun j _ => (hstar.sums j).trans hbound } _ (by omega)) with _ ν' ⟨rfl, hν'⟩
  rw [hν']
  rfl

/-- The value of the box. -/
private theorem fillValue_spec (K : Callees lim P) (H : FillListPre lim μ x)
    (hd : d + 2 ≤ lim.depth) (R : RoundFacts μ x i l Ti ν) :
    Ends lim P d fillValue
      ⟨x.locals more ((lastStar (starFirst x.e l)).getD 0 : ℕ) value code junk, ν⟩
      (tHorner x.L + tSumTen x.L + 18) fun σ' => ∃ code' : ℤ,
        σ' = ⟨x.locals more ((lastStar (starFirst x.e l)).getD 0 : ℕ)
          (x.value Ti (starFirst x.e l)) code' junk, ν⟩ := by
  have hword := H.ctx.std.const_le
  -- if stars = 0
  refine Ends.iteLast (fun hz => ?_) (fun hz => ?_)
  · light_piece (value_zero_spec K H hd (by simpa using hz) R)
  · exact (value_succ_spec K H hd (by simpa using hz) R).mono (by light_time) fun _ h => ⟨code, h⟩

/-- One round of the loop handles leaf number i. -/
private theorem round_spec (K : Callees lim P) (H : FillListPre lim μ x) (hd : d + 2 ≤ lim.depth)
    (hi : i < x.leaves.length) (I : MemInv μ x i ν) :
    Ends lim P d fillRound ⟨x.locals more star value code junk, ν⟩ (tFillRound x.L)
      (Inv μ x (i + 1)) := by
  have C := H.ctx
  have hroom : (x.trieAt i).length + 11 * x.L ≤ x.cap := by
    have hlen : (x.trieAt i).length ≤ x.T.length + 11 * x.L * i :=
      length_fillAt_le x.root i
    have hmul : 11 * x.L * (i + 1) ≤ 11 * x.L * x.leaves.length := Nat.mul_le_mul_left _ hi
    have hcap : x.T.length + 11 * x.L * x.leaves.length ≤ x.cap := by
      have hroom := H.room
      rwa [FillListArgs.boxes, length_starBoxes_eq_length_nineStrs] at hroom
    rw [Nat.mul_add_one] at hmul
    omega
  have hlenA := length_arrT x.encA
  have hlenB := length_arrT x.encB
  have hlayout := C.layout
  have hlen := length_of_mem_nineStrs (List.getElem_mem hi)
  have hsame₀ := I.same
  unfold tFillRound
  -- lastStar := starFirst(leaf, box, len, stars)
  light_call (K.star x.cur x.box x.L x.e _ ν (I.leaf hi) hlen (by omega) (by omega)
    (by omega) _ (by omega)) with _ νbox ⟨hbox, rfl, hsame⟩
  have R : RoundFacts μ x i x.leaves[i] (x.trieAt i) νbox :=
    { leaf_mem := List.getElem_mem hi, box_mem := starFirst_mem_starBoxes hi
      next := nineNext_getElem x.L x.e (x.m - x.t) i hi, succ := fillAt_succ x.root hi
      rep := fillAt_rep H.root_ne H.rep i, room := hroom
      trie := I.trie.keep, segA := I.segA.keep, segB := I.segB.keep, leaf := (I.leaf hi).keep
      box := hbox, same := by light_keep }
  -- fillValue
  light_piece (fillValue_spec K H hd R) with _ ⟨code', rfl⟩
  -- fillTailStmt
  light_piece (tail_spec K H hd R)

/-- The whole run. -/
private theorem body_spec (K : Callees lim P) (H : FillListPre lim μ x)
    (hd : d + 2 ≤ lim.depth) :
    Ends lim P d fillListBody ⟨frame x.vals, μ⟩ (tFillList x.L x.leaves.length) fun σ' =>
        TrieMem σ'.mem x.tr x.cap x.fp (x.trieAt x.leaves.length) ∧
          SameOutsideTile μ σ'.mem x.L x.tr x.cap x.fp x.cur x.box := by
  have C := H.ctx
  have hword := C.std.const_le
  have heL : x.e ≤ x.L := by have := C.ht; have := C.hmL; have := H.stars_le; omega
  have hpos := length_nineStrs_pos heL H.stars_le
  have hfirst : (nineStrs x.L x.e (x.m - x.t))[0] = nineFirst x.L x.e := getElem_nineStrs hpos
  have hlayout := C.layout
  have hlenA := length_arrT x.encA
  have hlenB := length_arrT x.encB
  unfold tFillList
  -- junk := nineFirst(leaf, len, stars)
  light_call (K.first x.cur x.L x.e μ heL (by omega) _ (by omega)) with res ν ⟨hleaf, hsame⟩
  -- more := 1
  light_set (1 : ℕ)
  -- while more = 1
  refine Ends.whileConst (Inv μ x) x.leaves.length (tFillRound x.L) ?start ?round ?done ?time
  case start =>
    refine ⟨0, 0, 0, res, ν, by rw [if_pos hpos]; rfl, fun _ => hfirst ▸ hleaf, ?_,
      H.segA.keep, H.segB.keep, by light_keep⟩
    rw [FillListArgs.trieAt, fillAt_zero]
    exact H.trie.keep
  case round =>
    rintro i _ hi ⟨star, value, code, junk, ν', rfl, I⟩
    exact ⟨by simp; omega, by simp [hi], round_spec K H hd hi I⟩
  case done =>
    rintro _ ⟨star, value, code, junk, ν', rfl, I⟩
    exact ⟨by simp; omega, by simp, I.trie, I.same⟩
  case time =>
    -- the test of the loop and a round are the time of one box
    have hstep : (v More =' k 1).cost + 1 + tFillRound x.L = tFillStep x.L := by
      simp [tFillStep]
      omega
    rw [hstep]
    light_time

end round

end FillList

/-- **fillList** inserts the boxes with e stars, with their values, into the trie of their tile. -/
theorem fillList_spec {lim : Limits} {P : Program} (hP : P[Proc.fillList]? = some fillListBody)
    (hFirst : NineFirstSpec lim P) (hNext : NineNextSpec lim P) (hStar : StarFirstSpec lim P)
    (hHorner : HornerSpec lim P) (hInsert : InsertSpec lim P) (hBox : SumTenSpec lim P) :
    FillListSpec lim P := by
  intro x μ pre d hd
  rw [FillListArgs.boxes, length_starBoxes_eq_length_nineStrs, ← fillAt_length]
  exact .of_body hP (body_spec ⟨hFirst, hNext, hStar, hHorner, hInsert, hBox⟩ pre hd)

end Light.Sec4

end
end

section

/-!
# Horner's rule: the code of a string of decimal digits

horner(a, L) returns the number whose L decimal digits, most significant first, are in the cells
from a.  It is used to index an encoding by a leaf (Section 4.3: "The encodings are indexed by the
leaves (Section 2.4.1) […].  Thus reading the product at a leaf […] takes O(L) operations").

After i rounds the routine holds the number formed by the first i digits (`Horner.Inv`).  One more
digit multiplies it by ten and adds the digit (`ofDigitList_take_succ`), and it stays below 10^L
(`ofDigitList_lt`), which fits in a word.  `horner_spec` is the specification.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec

namespace Horner

/-- The local variables of horner: the arguments (the address of the string and its length), the
level, and the number formed so far.  Local 0 also takes the result. -/
abbrev Str : ℕ := 0
@[inherit_doc Str] abbrev Result : ℕ := 0
@[inherit_doc Str] abbrev Len : ℕ := 1
@[inherit_doc Str] abbrev Level : ℕ := 2
@[inherit_doc Str] abbrev Acc : ℕ := 3

/-- Before round i the number formed by the first i digits has been computed.  The memory is not
changed. -/
def Inv (a : ℕ) (l : List ℕ) (μ : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  σ = ⟨frame [a, l.length, i, (ofDigitList 10 (l.take i) : ℕ)], μ⟩

end Horner

open Horner in
/-- horner(str, len): multiply by ten and add the next digit, from the most significant digit on. -/
def hornerBody : Stmt :=
  .set Level (k 0) ;;
  .set Acc (k 0) ;;
  .while (v Level <' v Len) (
    .set Acc (v Acc *' k 10 +' M (v Str +' v Level)) ;;
    .set Level (v Level +' k 1)) ;;
  .set Result (v Acc)

open Horner in
/-- **horner** returns the number with the given decimal digits, and leaves the memory as it
was. -/
theorem horner_spec {lim : Limits} {P : Program} (hP : P[Proc.horner]? = some hornerBody)
    (hs : Std lim) : HornerSpec lim P := by
  rintro a _ l μ hseg rfl hd ha hpow
  refine fun d _ => ⟨hornerBody, hP, ?_⟩
  light_facts hs
  -- every number formed on the way is below 10^L, so it fits in a word
  have hfits : ∀ i ≤ l.length, ((ofDigitList 10 (l.take i) : ℕ) : ℤ) < lim.word := fun i hi => by
    have hlt := ofDigitList_lt (b := 10) (l.take i) fun x hx => hd x (List.mem_of_mem_take hx)
    have hpow' : 10 ^ (l.take i).length ≤ 10 ^ l.length :=
      Nat.pow_le_pow_right (by norm_num) (List.length_take_le' _ _)
    exact lt_of_lt_of_le (by exact_mod_cast hlt.trans_le hpow') hpow
  unfold tHorner
  -- level := 0; acc := 0
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- while level < len
  refine Ends.next _ (Ends.whileBlock (Inv a l μ) l.length ?start ?round ?done (hT := le_rfl))
  case start => rfl
  case round =>
    rintro i _ hi rfl
    have hcell : μ (a + i) = (l.getD i 0 : ℕ) := hseg.read hi
    have hnext : ((ofDigitList 10 (l.take (i + 1)) : ℕ) : ℤ)
        = (ofDigitList 10 (l.take i) : ℕ) * 10 + (l.getD i 0 : ℕ) := by
      exact_mod_cast ofDigitList_take_succ 10 l hi
    have hfit := hfits (i + 1) hi
    generalize l.getD i 0 = digit at hcell hnext
    -- acc := acc * 10 + mem[str + level]; level := level + 1
    refine ⟨by light_side, by light_side, by light_side [hcell], ?_⟩
    simp [Horner.Inv, update_frame_setLocal, hcell, hnext]
  case done =>
    rintro _ rfl
    refine ⟨by light_side, by light_side, ?_⟩
    -- return acc
    light_set (ofDigitList 10 l : ℕ) using List.take_length
    exact ⟨rfl, rfl⟩

end Light.Sec4

end
end

section

/-!
# Inserting a string into a trie (Lemma 29)

"inserting them into the trie also takes O(L) operations per box, and adds at most L vertices per
box."  New vertices are taken from the end of the part of the trie area that is in use, whose length
is kept in the cell fp.  No routine relies on what the free part of the area holds: the eleven cells
of a new vertex are cleared.  Addresses are relative to the base of the area, so the models are
`Spec.trieNew` and `Spec.trieInsert`.

1. `Ends.clearLoop` is the rule for the loop that clears cells.  `TrieMem.new` and `TrieMem.set`
   say what the trie area holds after a new vertex has been cleared and after a cell has been
   written.
2. `newRoot_spec`: a new vertex as a root.
3. `alloc_spec`: a new vertex as a child.  `Insertion.child` is the array after the test for the
   child, and `Insertion.Progress.step` says that the insertion goes on from the child in that
   array.
4. `insert_spec`: the loop goes down one level in each round (`Insertion.Inv`,
   `Insertion.round_spec`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## Clearing cells -/

/-- Writes 0 into the cells from the address in local x up to, and not including, the address in
local y. -/
def clearLoop (x y : ℕ) : Stmt :=
  .while (v x <' v y) (
    .store (v x) (k 0) ;;
    .set x (v x +' k 1))

/-- **The rule for clearLoop.**  The loop clears the n cells from a and changes no local but x. -/
theorem Ends.clearLoop (hs : Std lim) {x y a n T : ℕ} {loc μ : ℕ → ℤ} {Q : State → Prop}
    (hxy : y ≠ x) (hx : loc x = a) (hy : loc y = (a + n : ℕ)) (ha : a + n < lim.space)
    (done : Q ⟨Function.update loc x ((a + n : ℕ) : ℤ), wrote μ a (fun _ => 0) n⟩)
    (hT : n * 11 + 4 ≤ T := by light_time) : Ends lim P d (clearLoop x y) ⟨loc, μ⟩ T Q := by
  light_facts hs
  refine Ends.whileBlock (fun j σ => σ = ⟨Function.update loc x ((a + j : ℕ) : ℤ),
    wrote μ a (fun _ => 0) j⟩) n ?start ?round ?done hT
  case start => rw [wrote_zero, Nat.add_zero, ← hx, Function.update_eq_self]
  case round =>
    rintro j _ hj rfl
    have haddr : ((a : ℤ) + j).toNat = a + j := by omega
    refine ⟨by simp, by simp [hxy, hy]; omega, by light_side, ?_⟩
    rw [← wrote_succ]
    simp [haddr, add_assoc]
  case done =>
    rintro _ rfl
    exact ⟨by simp, by simp [hxy, hy], done⟩

/-- The cells that have been cleared. -/
private theorem seg_wrote_zero (μ : ℕ → ℤ) (a n : ℕ) :
    Seg (wrote μ a (fun _ => 0) n) a (List.replicate n 0) := fun i hi => by
  rw [wrote_done (by simpa using hi), List.getElem_replicate]

/-! ## The trie area -/

section

variable {μ μ₁ : ℕ → ℤ} {tr cap fp : ℕ} {T : List ℤ}

/-- The trie area after a new vertex has been cleared behind the part in use and the free pointer
has been moved. -/
theorem TrieMem.new (h : TrieMem μ tr cap fp T) (hcap : T.length + 11 ≤ cap) :
    TrieMem (Function.update (wrote μ (tr + T.length) (fun _ => 0) 11) fp ((T.length + 11 : ℕ) : ℤ))
        tr cap fp (trieNew T) ∧
      SameOutsideTrie μ
        (Function.update (wrote μ (tr + T.length) (fun _ => 0) 11) fp ((T.length + 11 : ℕ) : ℤ))
        tr cap fp := by
  have hfp := h.fp_out
  have hsame : SameOutside μ (wrote μ (tr + T.length) (fun _ => 0) 11) (tr + T.length) 11 :=
    sameOutside_wrote le_rfl
  refine ⟨⟨?_, ?_, ?_, hfp⟩, fun b ⟨hb, hbfp⟩ => ?_⟩
  · refine Seg.update_out (seg_append.2
      ⟨h.seg.keep, seg_wrote_zero _ _ _⟩) ?_ _
    rw [List.length_append, List.length_replicate]
    omega
  · rw [Function.update_self, length_trieNew]
  · rw [length_trieNew]
    exact hcap
  · rw [Function.update_of_ne hbfp]
    exact hsame b (by omega)

/-- Writing into a cell of the part of the trie area that is in use. -/
theorem TrieMem.set (h : TrieMem μ tr cap fp T) {q : ℕ} (hq : q < T.length) (x : ℤ) :
    TrieMem (Function.update μ (tr + q) x) tr cap fp (T.set q x) ∧
      SameOutsideTrie μ (Function.update μ (tr + q) x) tr cap fp := by
  have hfp := h.fp_out
  have hcap := h.le_cap
  refine ⟨⟨h.seg.update_in hq x, ?_, by simpa using hcap, hfp⟩,
    fun b hb => Function.update_of_ne (by omega) _ _⟩
  rw [Function.update_of_ne (by omega), h.free, List.length_set]

end

/-! ## A new root -/

namespace NewRoot

/-- The local variables of newRoot: the arguments (the base of the trie area and the address of the
free pointer), the address of the new vertex, and the two ends of its cells in the memory.  Local 0
also takes the result. -/
abbrev Area : ℕ := 0
@[inherit_doc Area] abbrev Result : ℕ := 0
@[inherit_doc Area] abbrev Free : ℕ := 1
@[inherit_doc Area] abbrev New : ℕ := 2
@[inherit_doc Area] abbrev From : ℕ := 3
@[inherit_doc Area] abbrev Upto : ℕ := 4

end NewRoot

open NewRoot in
/-- newRoot(area, free): take a new vertex from the end of the part in use, clear its cells, move
the free pointer, and return the address of the vertex. -/
def newRootBody : Stmt :=
  .set New (M (v Free)) ;;
  .set From (v Area +' v New) ;;
  .set Upto (v From +' k 11) ;;
  clearLoop From Upto ;;
  .store (v Free) (v New +' k 11) ;;
  .set Result (v New)

/-- **newRoot** appends a new vertex to the array, and returns its address. -/
theorem newRoot_spec (hP : P[Proc.newRoot]? = some newRootBody) (hs : Std lim) :
    NewRootSpec lim P := by
  intro tr cap fp T μ hT hcap htr hfp
  refine fun d _ => ⟨newRootBody, hP, ?_⟩
  have hfree := hT.free
  light_facts hs
  unfold tNewRoot
  -- new := mem[free]; from := area + new; upto := from + 11
  light_set T.length using hfree
  light_set (tr + T.length : ℕ)
  light_set (tr + T.length + 11 : ℕ)
  -- clear the cells of the new vertex
  refine Ends.next _ (Ends.clearLoop hs (a := tr + T.length) (n := 11) (by decide) rfl rfl
    (by omega) ?_ (hT := le_rfl))
  rw [update_frame_setLocal]
  -- mem[free] := new + 11
  light_store fp (T.length + 11 : ℕ)
  -- return new
  light_set T.length
  exact ⟨rfl, hT.new hcap⟩

/-! ## A new child -/

namespace Insertion

/-- The local variables of insert: the arguments (the base of the trie area, the root, which becomes
the current vertex, the address of the string, its length, the value, the address of the free
pointer), the level, the address of the cell with the pointer to the child, and, for a new vertex,
its address and the two ends of its cells in the memory. -/
abbrev Area : ℕ := 0
@[inherit_doc Area] abbrev Vertex : ℕ := 1
@[inherit_doc Area] abbrev Key : ℕ := 2
@[inherit_doc Area] abbrev Len : ℕ := 3
@[inherit_doc Area] abbrev Value : ℕ := 4
@[inherit_doc Area] abbrev Free : ℕ := 5
@[inherit_doc Area] abbrev Level : ℕ := 6
@[inherit_doc Area] abbrev Cell : ℕ := 7
@[inherit_doc Area] abbrev New : ℕ := 8
@[inherit_doc Area] abbrev From : ℕ := 9
@[inherit_doc Area] abbrev Upto : ℕ := 10

end Insertion

open Insertion

/-- A new vertex as the child in the current cell. -/
def allocStmt : Stmt :=
  .set New (M (v Free)) ;;
  .store (v Cell) (v New) ;;
  .set From (v Area +' v New) ;;
  .set Upto (v From +' k 11) ;;
  clearLoop From Upto ;;
  .store (v Free) (v New +' k 11)

/-- The time of allocStmt. -/
def tAlloc : ℕ := 144

/-- The new vertex becomes the child in the cell q.  Only the last three locals change. -/
private theorem alloc_spec (hs : Std lim) {tr cap fp q p key L i : ℕ} {val x₈ x₉ x₁₀ : ℤ}
    {T : List ℤ} {μ : ℕ → ℤ} (hT : TrieMem μ tr cap fp T) (hq : q < T.length)
    (hcap : T.length + 11 ≤ cap)
    (htr : tr + cap < lim.space) (hfp : fp < lim.space) :
    Ends lim P d allocStmt ⟨frame [tr, p, key, L, val, fp, i, (tr + q : ℕ), x₈, x₉, x₁₀], μ⟩
      tAlloc
      fun σ' => ∃ (y₈ y₉ y₁₀ : ℤ) (μ' : ℕ → ℤ),
        σ' = ⟨frame [tr, p, key, L, val, fp, i, (tr + q : ℕ), y₈, y₉, y₁₀], μ'⟩ ∧
          TrieMem μ' tr cap fp (trieNew (T.set q T.length)) ∧ SameOutsideTrie μ μ' tr cap fp := by
  have hfree := hT.free
  light_facts hs
  obtain ⟨hset, hsame⟩ := hT.set hq (T.length : ℤ)
  have hnew := hset.new (by rw [List.length_set]; exact hcap)
  rw [List.length_set] at hnew
  unfold tAlloc
  -- new := mem[free]
  light_set T.length using hfree
  -- mem[cell] := new
  light_store (tr + q) T.length
  -- from := area + new; upto := from + 11
  light_set (tr + T.length : ℕ)
  light_set (tr + T.length + 11 : ℕ)
  -- clear the cells of the new vertex
  refine Ends.next _ (Ends.clearLoop hs (a := tr + T.length) (n := 11) (by decide) rfl rfl
    (by omega) ?_ (hT := le_rfl))
  rw [update_frame_setLocal]
  -- mem[free] := new + 11
  light_store fp (T.length + 11 : ℕ)
  exact ⟨_, _, _, _, rfl, hnew.1, hsame.trans hnew.2⟩

/-! ## Insertion -/

/-- One round: find the cell with the pointer to the child, make a new child if there is none, and
go down to the child. -/
def insertRound : Stmt :=
  .set Cell (v Area +' v Vertex +' M (v Key +' v Level)) ;;
  .ite (M (v Cell) =' k 0) allocStmt .skip ;;
  .set Vertex (M (v Cell))

/-- insert(area, root, key, len, value, free): go down the string, making new children where there
are none, and write the value into the vertex that is reached. -/
def insertBody : Stmt :=
  Stmt.for Level (v Len) insertRound ;;
  .store (v Area +' v Vertex) (v Value)

namespace Insertion

/-- The pointer to a new child, read back from the array. -/
private theorem getD_trieNew_set {T : List ℤ} {q : ℕ} (hq : q < T.length) (x : ℤ) :
    (trieNew (T.set q x)).getD q 0 = x := by
  rw [trieNew, List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hq),
    List.getElem?_set_self hq]
  rfl

/-- The array after the test for the child in the cell q: a new vertex has been appended if there
was no child. -/
def child (T : List ℤ) (q : ℕ) : List ℤ :=
  if T.getD q 0 = 0 then trieNew (T.set q T.length) else T

/-- After i levels the array is Ti and the current vertex p: what is left is the insertion of the
rest of the string from p. -/
structure Progress (T : List ℤ) (root : ℕ) (kl : List ℕ) (val : ℤ) (i : ℕ) (Ti : List ℤ) (p : ℕ) :
    Prop where
  ok : InsertOK Ti p (kl.drop i)
  eq : trieInsert T root kl val = trieInsert Ti p (kl.drop i) val
  /-- Each level has added at most one vertex. -/
  len : Ti.length ≤ T.length + 11 * i

section

variable {T Ti : List ℤ} {root i p : ℕ} {kl : List ℕ} {val : ℤ}

/-- The current vertex lies inside the array. -/
theorem Progress.inside (h : Progress T root kl val i Ti p) : p + 11 ≤ Ti.length := by
  have hok := h.ok
  generalize kl.drop i = rest at hok
  cases rest with
  | nil => exact hok.2
  | cons x rest => exact hok.2.1

/-- One level down: in the array with the child, the pointer to the child is positive, and the
insertion goes on from the child. -/
theorem Progress.step (h : Progress T root kl val i Ti p) (hi : i < kl.length)
    (hsym : kl[i] < 11) :
    0 < (child Ti (p + kl[i])).getD (p + kl[i]) 0 ∧
      Progress T root kl val (i + 1) (child Ti (p + kl[i]))
        ((child Ti (p + kl[i])).getD (p + kl[i]) 0).toNat := by
  have hin := h.inside
  have hlen := h.len
  have hok := h.ok
  have heq := h.eq
  rw [List.drop_eq_getElem_cons hi] at hok heq
  rw [trieInsert] at heq
  obtain ⟨hpos, -, hbranch⟩ := hok
  unfold child
  by_cases hz : Ti.getD (p + kl[i]) 0 = 0
  · -- there is no child: a new vertex at the end of the array
    rw [if_pos hz] at hbranch heq ⊢
    rw [getD_trieNew_set (by omega), Int.toNat_natCast]
    exact ⟨by omega, hbranch, heq, by rw [length_trieNew, List.length_set]; omega⟩
  · -- the child exists
    rw [if_neg hz] at hbranch heq ⊢
    exact ⟨hbranch.1, hbranch.2, heq, by omega⟩

end

/-- Before round i: the area holds an array Ti, the current vertex is p, and what is left is as
`Progress` says; outside the trie area nothing has changed. -/
def Inv (x : InsertArgs) (μ : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ (Ti : List ℤ) (p : ℕ) (x₇ x₈ x₉ x₁₀ : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [x.tr, p, x.key, x.kl.length, x.val, x.fp, i, x₇, x₈, x₉, x₁₀], μ'⟩ ∧
      Progress x.T x.root x.kl x.val i Ti p ∧ TrieMem μ' x.tr x.cap x.fp Ti ∧
        SameOutsideTrie μ μ' x.tr x.cap x.fp

section

variable {x : InsertArgs} {i p q : ℕ} {x₇ x₈ x₉ x₁₀ : ℤ} {Ti : List ℤ} {μ μ' : ℕ → ℤ}

/-- The time of a round: the cell, the test, a new vertex, and the step down. -/
def tRound : ℕ := tAlloc + 17

/-- The end of a round, once the area holds the array with the child: vertex := mem[cell].  The
conclusion has the form that the rule for counting loops asks for: the loop itself then raises the
level. -/
private theorem down_spec (C : InsertPre lim μ x) {t : ℕ} (ht : 3 ≤ t)
    (hq : q < Ti.length) (hchild : 0 < (child Ti q).getD q 0)
    (hnext : Progress x.T x.root x.kl x.val (i + 1) (child Ti q) ((child Ti q).getD q 0).toNat)
    (hmem : TrieMem μ' x.tr x.cap x.fp (child Ti q))
    (hsame : SameOutsideTrie μ μ' x.tr x.cap x.fp) :
    Ends lim P d (.set Vertex (M (v Cell)))
      ⟨frame [x.tr, p, x.key, x.kl.length, x.val, x.fp, i, (x.tr + q : ℕ), x₈, x₉, x₁₀], μ'⟩ t
      fun σ' => σ'.loc Level = i ∧ Inv x μ (i + 1)
        { σ' with loc := Function.update σ'.loc Level ((i : ℤ) + 1) } := by
  light_facts C hmem
  have hq' : q < (child Ti q).length := by
    unfold child
    split_ifs
    · rw [length_trieNew, List.length_set]
      omega
    · exact hq
  have hread := hmem.seg.getD hq' 0
  generalize (child Ti q).getD q 0 = c at hchild hnext hread
  light_set (c.toNat : ℕ) using hread
  exact ⟨rfl, _, _, _, _, _, _, _, by rw [update_frame_setLocal]; rfl, hnext, hmem, hsame⟩

/-- One round goes down one level, with a new child if there was none. -/
private theorem round_spec (hs : Std lim) (C : InsertPre lim μ x) (hi : i < x.kl.length)
    (hprog : Progress x.T x.root x.kl x.val i Ti p) (hmem : TrieMem μ' x.tr x.cap x.fp Ti)
    (hsame : SameOutsideTrie μ μ' x.tr x.cap x.fp) :
    Ends lim P d insertRound
      ⟨frame [x.tr, p, x.key, x.kl.length, x.val, x.fp, i, x₇, x₈, x₉, x₁₀], μ'⟩ tRound
      fun σ' => σ'.loc Level = i ∧ Inv x μ (i + 1)
        { σ' with loc := Function.update σ'.loc Level ((i : ℤ) + 1) } := by
  have hroom := C.room
  have harea := C.area_in
  have hin := hprog.inside
  light_facts C hmem hprog hs
  have hsym : x.kl[i] < 11 := C.digits _ (List.getElem_mem hi)
  obtain ⟨hchild, hnext⟩ := hprog.step hi hsym
  have hcell : μ' (x.key + i) = (x.kl[i] : ℕ) :=
    (hsame _ ⟨by omega, by omega⟩).trans (C.seg.getElem hi)
  have hq : p + x.kl[i] < Ti.length := by omega
  unfold tRound
  -- cell := area + vertex + mem[key + level]
  light_set (x.tr + (p + x.kl[i]) : ℕ) using hcell
  generalize p + x.kl[i] = q at hchild hnext hq ⊢
  have hptr : μ' (x.tr + q) = Ti.getD q 0 := hmem.seg.getD hq 0
  -- if mem[cell] = 0
  refine Ends.iteThen (fun hz => ?_) (fun hz => ?_) (by light_side)
  · -- there is no child: a new vertex
    have hz' : Ti.getD q 0 = 0 := by
      rw [← hptr]
      simpa using hz
    refine Ends.next _ ((alloc_spec hs hmem hq (by omega) harea C.free_in).mono le_rfl ?_)
    rintro _ ⟨y₈, y₉, y₁₀, μ₂, rfl, hmem₂, hsame₂⟩
    exact down_spec C (by light_time) hq hchild hnext (by rw [child, if_pos hz']; exact hmem₂)
      (hsame.trans hsame₂)
  · -- the child exists
    have hz' : Ti.getD q 0 ≠ 0 := by
      rw [← hptr]
      simpa using hz
    refine Ends.next 0 (Ends.skip ?_)
    exact down_spec C (by light_time) hq hchild hnext (by rw [child, if_neg hz']; exact hmem)
      hsame

end

end Insertion

/-- **insert** stores the value for the string: the area then holds `Spec.trieInsert`. -/
theorem insert_spec (hP : P[Proc.insert]? = some insertBody) (hs : Std lim) :
    InsertSpec lim P := by
  intro x μ pre d _
  refine .of_body hP ?_
  rw [InsertArgs.vals, ← pre.len]
  light_facts hs pre
  unfold tInsert
  -- for level < len
  refine Ends.next _ (Ends.for (Inv x μ) x.kl.length tRound ?start ?round
    ?done ?bound (hT := le_rfl)) (by simp [tRound, tAlloc]; omega)
  case start =>
    exact ⟨x.T, x.root, 0, 0, 0, 0, μ, by rw [update_frame_setLocal, ← frame_append_zeros _ 4]; rfl,
      ⟨pre.walk, rfl, by omega⟩, pre.trie, .refl⟩
  case bound =>
    rintro i _ - - ⟨Ti, p, x₇, x₈, x₉, x₁₀, μ', rfl, -⟩
    simp
  case round =>
    rintro i _ hi - ⟨Ti, p, x₇, x₈, x₉, x₁₀, μ', rfl, hprog, hmem, hsame⟩
    exact round_spec hs pre hi hprog hmem hsame
  case done =>
    rintro _ - ⟨Ti, p, x₇, x₈, x₉, x₁₀, μ', rfl, hprog, hmem, hsame⟩
    have hin := hprog.inside
    have hle := hmem.le_cap
    obtain ⟨hset, hsame'⟩ := hmem.set (q := p) (by omega) x.val
    have heq := hprog.eq
    rw [List.drop_length, trieInsert] at heq
    simp only [tRound, tAlloc]
    -- mem[area + vertex] := value
    light_store (x.tr + p) x.val
    exact ⟨heq ▸ hset, hsame.trans hsame'⟩

end Light.Sec4

end
end

section

/-!
# Looking up a string in a trie (Section 4.3)

"looking up or inserting a box, takes O(L) operations": the routine follows the symbols of the box
down from the root.  A vertex is a block of eleven consecutive cells of the trie area, one for each
symbol, holding the address of the child; a vertex at depth L holds the value in its first cell.
Addresses are relative to the base of the area, so the model is `Spec.trieLookup` on the array T
that the area holds.

The loop goes down one level in each round.  Its invariant (`Lookup.Inv`) says that the walk from
the current vertex along the rest of the string ends where the walk from the root along the whole
string ends, and that it stays inside the array (`Spec.WalkOK`); `Lookup.walk_step` says what one
step down does to both facts.  `lookup_spec` is the specification.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

namespace Lookup

/-- The local variables of lookup: the arguments (the base of the trie area, the root, which becomes
the current vertex, the address of the string and its length) and the level.  Local 0 also takes the
result. -/
abbrev Area : ℕ := 0
@[inherit_doc Area] abbrev Result : ℕ := 0
@[inherit_doc Area] abbrev Vertex : ℕ := 1
@[inherit_doc Area] abbrev Key : ℕ := 2
@[inherit_doc Area] abbrev Len : ℕ := 3
@[inherit_doc Area] abbrev Level : ℕ := 4

end Lookup

open Lookup in
/-- lookup(area, root, key, len): follow the symbols of the string down from the root, and return
the first cell of the vertex that is reached. -/
def lookupBody : Stmt :=
  .set Level (k 0) ;;
  .while (v Level <' v Len) (
    .set Vertex (M (v Area +' v Vertex +' M (v Key +' v Level))) ;;
    .set Level (v Level +' k 1)) ;;
  .set Result (M (v Area +' v Vertex))

namespace Lookup

variable {T : List ℤ} {kl : List ℕ} {p i : ℕ}

/-- One step down: the current vertex lies inside the array, the pointer for the next symbol is
positive, and the walk goes on from the child. -/
private theorem walk_step (hi : i < kl.length) (hok : WalkOK T p (kl.drop i)) :
    p + 11 ≤ T.length ∧ 0 < T.getD (p + kl[i]) 0 ∧
      WalkOK T (T.getD (p + kl[i]) 0).toNat (kl.drop (i + 1)) ∧
      trieWalk T p (kl.drop i) = trieWalk T (T.getD (p + kl[i]) 0).toNat (kl.drop (i + 1)) := by
  rw [List.drop_eq_getElem_cons hi] at hok ⊢
  exact ⟨hok.2.1, hok.2.2.1, hok.2.2.2, rfl⟩

/-- Before round i: the walk from the current vertex p along the rest of the string stays inside the
array and ends where the walk from the root ends.  The memory is not changed. -/
def Inv (tr root key : ℕ) (T : List ℤ) (kl : List ℕ) (μ : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ p : ℕ, σ = ⟨frame [tr, p, key, kl.length, i], μ⟩ ∧ WalkOK T p (kl.drop i) ∧
    trieWalk T root kl = trieWalk T p (kl.drop i)

end Lookup

open Lookup in
/-- **lookup** returns the value stored for the string, and leaves the memory as it was. -/
theorem lookup_spec {lim : Limits} {P : Program} (hP : P[Proc.lookup]? = some lookupBody)
    (hs : Std lim) : LookupSpec lim P := by
  rintro tr root key _ T kl μ hT hkey rfl hd hwalk htr hkeyB
  refine fun d _ => ⟨lookupBody, hP, ?_⟩
  light_facts hs
  unfold tLookup
  -- level := 0
  light_set (0 : ℕ)
  -- while level < len
  refine Ends.next _ (Ends.whileBlock (Inv tr root key T kl μ) kl.length ?start ?round ?done
    (hT := le_rfl))
  case start => exact ⟨root, rfl, hwalk, rfl⟩
  case round =>
    rintro i _ hi ⟨p, rfl, hok, hwk⟩
    obtain ⟨hpT, hpos, hok', hstep⟩ := walk_step hi hok
    have hsym : kl[i] < 11 := hd _ (List.getElem_mem hi)
    have hcell : μ (key + i) = (kl[i] : ℕ) := hkey.getElem hi
    have hnext : μ (tr + (p + kl[i])) = T.getD (p + kl[i]) 0 := hT.getD (by omega) 0
    have haddr : ((tr : ℤ) + p + (kl[i] : ℕ)).toNat = tr + (p + kl[i]) := by omega
    -- vertex := mem[area + vertex + mem[key + level]]; level := level + 1
    refine ⟨by light_side, by light_side, by light_side [hcell],
      (T.getD (p + kl[i]) 0).toNat, ?_, hok', hwk.trans hstep⟩
    rw [Int.toNat_of_nonneg hpos.le]
    simp [update_frame_setLocal, hcell, haddr, hnext]
  case done =>
    rintro _ ⟨p, rfl, hok, hwk⟩
    rw [List.drop_of_length_le le_rfl] at hok hwk
    have hin := hok.2
    have hread : μ (tr + p) = T.getD p 0 := hT.getD (by omega) 0
    refine ⟨by light_side, by light_side, ?_⟩
    -- return mem[area + vertex]
    light_set (T.getD p 0) using hread
    refine ⟨?_, rfl⟩
    rw [trieLookup, hwk]
    rfl

end Light.Sec4

end
end

section

/-!
# The digits of the output string of a position

Proof of Theorem 30, "Query": "Given (I, J), we find its tile from the bands of row I and column J,
the subset Q of its block product, and its output string w (whose variables at the levels outside Q
we read off the row and column of (I, J) within the block product), all in O(L) operations". The
routine walks the mask of the subset: it writes the digit 9 at a level of the subset (levelInner),
and otherwise 3 x + y for the next base-3 digits x and y of the offsets of I and J (levelOuter). The
invariant OutDigits.Inv says what has been written before level l; each of the two branches takes it
from l to l + 1 (OutDigits.inner, OutDigits.outer).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The program -/

namespace OutDigits

/-- The local variables of outDigits: the arguments gI, gJ, dI, dJ, aMASK, K0, L, wd, then the
address of the mask of the subset, the level, and the number of levels outside the subset so far. -/
abbrev BlockI : ℕ := 0
@[inherit_doc BlockI] abbrev BlockJ : ℕ := 1
@[inherit_doc BlockI] abbrev DigitsI : ℕ := 2
@[inherit_doc BlockI] abbrev DigitsJ : ℕ := 3
@[inherit_doc BlockI] abbrev Masks : ℕ := 4
@[inherit_doc BlockI] abbrev Blocks : ℕ := 5
@[inherit_doc BlockI] abbrev Levels : ℕ := 6
@[inherit_doc BlockI] abbrev Dest : ℕ := 7
@[inherit_doc BlockI] abbrev Mask : ℕ := 8
@[inherit_doc BlockI] abbrev Level : ℕ := 9
@[inherit_doc BlockI] abbrev Outer : ℕ := 10

end OutDigits

open OutDigits in
/-- A level of the subset: wd[level] := 9; level := level + 1. -/
def levelInner : Stmt :=
  .store (v Dest +' v Level) (k 9) ;;
  .set Level (v Level +' k 1)

open OutDigits in
/-- A level outside the subset: wd[level] := 3 dI[outer] + dJ[outer]; outer := outer + 1;
level := level + 1. -/
def levelOuter : Stmt :=
  .store (v Dest +' v Level) (k 3 *' M (v DigitsI +' v Outer) +' M (v DigitsJ +' v Outer)) ;;
  .set Outer (v Outer +' k 1) ;;
  .set Level (v Level +' k 1)

open OutDigits in
/-- The walk along the mask: while level < L, treat the level according to mask[level]. -/
def outDigitsWalk : Stmt :=
  .while (v Level <' v Levels) (.ite (M (v Mask +' v Level) =' k 1) levelInner levelOuter)

open OutDigits in
/-- outDigits(gI, gJ, dI, dJ, aMASK, K0, L, wd) writes the L digits of the output string at wd. -/
def outDigitsBody : Stmt :=
  .set Mask (v Masks +' (v BlockI *' v Blocks +' v BlockJ) *' v Levels) ;;
  .set Level (k 0) ;;
  .set Outer (k 0) ;;
  outDigitsWalk

namespace OutDigits

/-! ## The pure side: the digit at one level -/

variable {lim : Limits} {μ : ℕ → ℤ} {x : OutDigitsArgs} {l : ℕ} {σ : State}

/-- The mask has one entry for each level. -/
theorem length_mask : x.mask.length = x.L := length_unrank ..

/-- The output string has one digit for each level. -/
theorem length_digits : x.digits.length = x.L := length_outDigits.trans length_mask

/-- The digit at a level of the subset. -/
theorem getD_digits_inner (C : OutDigitsPre lim μ x) (hl : l < x.L)
    (hb : x.mask.getD l false = true) : x.digits.getD l 0 = 9 :=
  getD_outDigits_of_true (count_unrank C.index_lt) (length_mask.symm ▸ hl) hb

/-- The digit at a level outside the subset, and the room behind the pointer. -/
theorem getD_digits_outer (C : OutDigitsPre lim μ x) (hl : l < x.L)
    (hb : x.mask.getD l false = false) :
    (x.mask.take l).count false < x.L - x.m ∧
      x.digits.getD l 0 = 3 * x.rI.getD ((x.mask.take l).count false) 0
        + x.rJ.getD ((x.mask.take l).count false) 0 := by
  have hl' : l < x.mask.length := length_mask.symm ▸ hl
  have hcount : x.mask.count false = x.L - x.m := count_false_unrank C.index_lt
  exact ⟨hcount ▸ List.count_take_lt hl' false hb,
    getD_outDigits_of_false (C.lenI.trans hcount.symm) (C.lenJ.trans hcount.symm) hl' hb⟩

/-- The mask of the subset lies inside the table of the K0² masks. -/
theorem base_add_le (C : OutDigitsPre lim μ x) : x.base + x.L < lim.space := by
  have := Nat.mul_add_le_mul (Nat.mul_add_lt_mul C.gI_lt C.gJ_lt) (le_refl x.L)
  have := C.spaceMasks
  unfold OutDigitsArgs.base
  omega

/-! ## The invariant and the two branches -/

/-- The state before level l: the first l digits have been written, and no cell outside wd has
changed. -/
def Inv (μ : ℕ → ℤ) (x : OutDigitsArgs) (l : ℕ) (σ : State) : Prop :=
  ∃ μ' : ℕ → ℤ,
    σ = ⟨frame [x.gI, x.gJ, x.dI, x.dJ, x.aMASK, x.k0, x.L, x.wd, x.base, l,
      ((x.mask.take l).count false : ℕ)], μ'⟩ ∧
    SegN μ' x.wd (x.digits.take l) ∧ SameOutside μ μ' x.wd x.L

/-- The cell of the mask that the test of level l reads. -/
theorem read_mask (C : OutDigitsPre lim μ x) {μ' : ℕ → ℤ} (same : SameOutside μ μ' x.wd x.L)
    (hl : l < x.L) : μ' (x.base + l) = if x.mask.getD l false then 1 else 0 := by
  have hlen := length_mask (x := x)
  have hap := C.apartMask
  rw [same (x.base + l) (by omega), C.segMask.read (by simp [hlen, hl]),
    List.getD_eq_getElem _ _ (by simp [hlen, hl]), List.getElem_map,
    List.getD_eq_getElem _ _ (by omega)]
  split_ifs <;> rfl

/-- wd[level] := 9; level := level + 1. -/
theorem inner (C : OutDigitsPre lim μ x) (h : Inv μ x l σ) (hl : l < x.L)
    (hb : x.mask.getD l false = true) : levelInner.Runs lim σ (Inv μ x (l + 1)) := by
  obtain ⟨μ', rfl, seg, same⟩ := h
  light_facts C C.std
  have hnext := seg.take_succ (length_digits.symm ▸ hl)
  have hcount : (x.mask.take (l + 1)).count false = (x.mask.take l).count false := by
    rw [List.count_take_succ_getD x.mask false (length_mask.symm ▸ hl) false, hb]
    rfl
  rw [getD_digits_inner C hl hb] at hnext
  refine ⟨by light_side [levelInner], _, ?_, hnext,
    same.update ⟨by omega, by omega⟩ _⟩
  simp [levelInner, update_frame_setLocal, hcount]

/-- wd[level] := 3 dI[outer] + dJ[outer]; outer := outer + 1; level := level + 1. -/
theorem outer (C : OutDigitsPre lim μ x) (h : Inv μ x l σ) (hl : l < x.L)
    (hb : x.mask.getD l false = false) : levelOuter.Runs lim σ (Inv μ x (l + 1)) := by
  obtain ⟨μ', rfl, seg, same⟩ := h
  light_facts C C.std
  obtain ⟨hlt, hdigit⟩ := getD_digits_outer C hl hb
  -- the two digits that the level reads
  have hreadI : μ' (x.dI + (x.mask.take l).count false)
      = ((x.rI.getD ((x.mask.take l).count false) 0 : ℕ) : ℤ) := by
    have hap := C.apartI
    rw [same _ (by omega)]
    exact C.segI.read (by have := C.lenI; omega)
  have hreadJ : μ' (x.dJ + (x.mask.take l).count false)
      = ((x.rJ.getD ((x.mask.take l).count false) 0 : ℕ) : ℤ) := by
    have hap := C.apartJ
    rw [same _ (by omega)]
    exact C.segJ.read (by have := C.lenJ; omega)
  have hI3 : x.rI.getD ((x.mask.take l).count false) 0 < 3 :=
    List.getD_of_forall_mem (by norm_num) C.ltI _
  have hJ3 : x.rJ.getD ((x.mask.take l).count false) 0 < 3 :=
    List.getD_of_forall_mem (by norm_num) C.ltJ _
  have hnext := seg.take_succ (length_digits.symm ▸ hl)
  have hcount : (x.mask.take (l + 1)).count false = (x.mask.take l).count false + 1 := by
    rw [List.count_take_succ_getD x.mask false (length_mask.symm ▸ hl) false, if_pos hb]
  rw [hdigit] at hnext
  generalize x.rI.getD ((x.mask.take l).count false) 0 = a at hreadI hI3 hnext
  generalize x.rJ.getD ((x.mask.take l).count false) 0 = b at hreadJ hJ3 hnext
  refine ⟨by light_side [levelOuter, hreadI, hreadJ], _, ?_, hnext,
    same.update ⟨by omega, by omega⟩ _⟩
  simp [levelOuter, update_frame_setLocal, hcount, hreadI, hreadJ]

/-- The walk along the mask writes the digits of the output string. -/
theorem walk {P : Program} {d : ℕ} (C : OutDigitsPre lim μ x) :
    Ends lim P d outDigitsWalk
      ⟨frame [x.gI, x.gJ, x.dI, x.dJ, x.aMASK, x.k0, x.L, x.wd, x.base, (0 : ℕ), (0 : ℕ)], μ⟩
      (40 * x.L + 4) fun σ' => SegN σ'.mem x.wd x.digits ∧ SameOutside μ σ'.mem x.wd x.L := by
  light_facts C.std
  have hspace := base_add_le C
  refine Ends.whileBlock (Inv μ x) x.L ?start ?round ?done
    (by simp [levelInner, levelOuter]; omega)
  case start => exact ⟨μ, rfl, by simp [SegN, Seg], .refl⟩
  case round =>
    rintro l σ hl hI
    have hinner := inner C hI hl
    have houter := outer C hI hl
    obtain ⟨μ', rfl, -, same⟩ := hI
    have hread := read_mask C same hl
    refine ⟨by simp, by simpa using hl, ?_⟩
    -- if mask[level] = 1
    by_cases hb : x.mask.getD l false = true
    · rw [if_pos hb] at hread
      exact .ite_pos (hinner hb) (by simp [hread]) (by light_side)
    · rw [if_neg hb] at hread
      exact .ite_neg (houter (by simpa using hb)) (by simp [hread])
        (by light_side)
  case done =>
    rintro _ ⟨μ', rfl, seg, same⟩
    rw [List.take_of_length_le length_digits.le] at seg
    exact ⟨by simp, by simp, seg, same⟩

/-- The numbers on the way to the address of the mask fit in a word. -/
theorem index_le (C : OutDigitsPre lim μ x) : x.gI * x.k0 + x.gJ ≤ lim.space := by
  have hidx := C.index_lt
  have hbase := base_add_le C
  unfold OutDigitsArgs.base at hbase
  rcases Nat.eq_zero_or_pos x.L with h0 | hL
  · have hm : x.m = 0 := by have := C.m_le; omega
    rw [h0, hm, Nat.choose_self] at hidx
    omega
  · exact (Nat.le_mul_of_pos_right _ hL).trans (by omega)

end OutDigits

open OutDigits in
/-- **outDigits** meets its specification. -/
theorem outDigits_spec {lim : Limits} {P : Program}
    (hP : P[Proc.outDigits]? = some outDigitsBody) : OutDigitsSpec lim P := by
  intro x μ C
  refine fun d _ => ⟨outDigitsBody, hP, ?_⟩
  have hw := C.std.space_le
  have hidx := index_le C
  have hbase := base_add_le C
  have hprod : ((x.gI * x.k0 : ℕ) : ℤ) ≤ lim.space := by
    exact_mod_cast (by omega : x.gI * x.k0 ≤ lim.space)
  have haddr : ((x.base : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by omega : x.base ≤ lim.space)
  have hprod0 : (0 : ℤ) ≤ (x.gI : ℤ) * x.k0 := by positivity
  have hoff0 : (0 : ℤ) ≤ ((x.gI : ℤ) * x.k0 + x.gJ) * x.L := by positivity
  unfold OutDigitsArgs.base at haddr
  push_cast at hprod haddr
  unfold tOutDigits
  -- mask := aMASK + (gI K0 + gJ) L
  light_set x.base using OutDigitsArgs.base
  -- level := 0; outer := 0; the walk
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  exact (walk C).mono (by simp; omega) fun _ h => h

end Light.Sec4

end
end

section

/-!
# A query, once the digits of its output string are known

Proof of Theorem 30, "Query"; these are steps (2) and (3) of the query in Section 4.3. The routine
adds up the sum of Lemma 28: for each leaf of order below t contributing to the output string the
product of its two numbers in the encodings of the tile (queryLowRound), and for each box of the
output string its value (queryBoxRound): "we look up its value in the trie of the tile". The root of
this trie is an argument of the routine.

Leaves and boxes are enumerated through the strings of m digits with a bounded number of nines. For
the boxes the proof of Theorem 30 says "for every V ⊆ Q with |V| = m - t and every box of 𝓑_V". The
routine has one loop (queryBoxes), over the strings with exactly m - t nines: such a string gives V
(the places of its nines) and the box of 𝓑_V (its other digits) at once. This is the other way in
which Section 4.2 describes the boxes of w, "in terms of the leaves of order exactly t contributing
to w. For such a leaf, consider the lowest level of Q at which it chooses a term other than P₀, and
replace its P₀ by a star at every lower level of Q (or at every level of Q, if t = 0). The result is
a box of w, and each box of w arises exactly once in this way" (for cubes:
`existsUnique_starBelow_eq`). The members of the list of the routine are exactly the strings of the
cubes so obtained (`mem_boxesOf_iff`), and a sum over the list is the sum over the sets 𝓑_V
(`sum_boxesOf`). The sets V come interleaved, in the lexicographic order of the strings.

Both loops have one invariant, Query.Inv: the sum of the first terms stands in a local, and the
current string of the enumeration in the scratch area ss. Query.low_term and Query.box_term say
which term a round adds; Query.lowRound and Query.boxRound are the two rounds, Query.loop is either
loop, and queryCore_spec puts the two loops together.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec

/-! ## The program -/

namespace Query

/-- The local variables of queryCore: the arguments aA, aB, tr, root, wd, ss, box, L, m, t; the sum
so far, whether there is a further string, the code of the leaf (the result of scatter, which is not
used, goes there too), the value of the box, and m - t. -/
abbrev EncA : ℕ := 0
@[inherit_doc EncA] abbrev EncB : ℕ := 1
@[inherit_doc EncA] abbrev Tries : ℕ := 2
@[inherit_doc EncA] abbrev Root : ℕ := 3
@[inherit_doc EncA] abbrev Digits : ℕ := 4
@[inherit_doc EncA] abbrev Str : ℕ := 5
@[inherit_doc EncA] abbrev Box : ℕ := 6
@[inherit_doc EncA] abbrev Levels : ℕ := 7
@[inherit_doc EncA] abbrev Inner : ℕ := 8
@[inherit_doc EncA] abbrev Switch : ℕ := 9
@[inherit_doc EncA] abbrev Sum : ℕ := 10
@[inherit_doc EncA] abbrev More : ℕ := 11
@[inherit_doc EncA] abbrev Code : ℕ := 12
@[inherit_doc EncA] abbrev Value : ℕ := 13
@[inherit_doc EncA] abbrev Nines : ℕ := 14

end Query

open Query in
/-- One round of the first loop: a leaf of order below t. -/
def queryLowRound : Stmt :=
  .call Proc.scatter [v Digits, v Str, v Box, v Levels, k 0] Code ;;
  .call Proc.horner [v Box, v Levels] Code ;;
  .set Sum (v Sum +' M (v EncA +' v Code) *' M (v EncB +' v Code)) ;;
  .call Proc.nineNext [v Str, v Inner, v Nines +' k 1, v Inner] More

open Query in
/-- One round of the second loop: a box, looked up in the trie of the tile. -/
def queryBoxRound : Stmt :=
  .call Proc.scatter [v Digits, v Str, v Box, v Levels, k 1] Code ;;
  .call Proc.lookup [v Tries, v Root, v Box, v Levels] Value ;;
  .set Sum (v Sum +' v Value) ;;
  .call Proc.nineNext [v Str, v Inner, v Nines, v Nines] More

open Query in
/-- The leaves of order below t: the strings with more than m - t nines. -/
def queryLow : Stmt :=
  .call Proc.nineFirst [v Str, v Inner, v Nines +' k 1] More ;;
  .set More (k 1) ;;
  .while (v More =' k 1) queryLowRound

open Query in
/-- The boxes: the strings with exactly m - t nines. -/
def queryBoxes : Stmt :=
  .call Proc.nineFirst [v Str, v Inner, v Nines] More ;;
  .set More (k 1) ;;
  .while (v More =' k 1) queryBoxRound

open Query in
/-- queryCore(aA, aB, tr, root, wd, ss, box, L, m, t) returns the sum of Lemma 28. The sum starts
at 0, as all locals that are not arguments; the result of a procedure is its local 0, so the last
statement puts the sum there. -/
def queryCoreBody : Stmt :=
  .set Nines (v Inner -' v Switch) ;;
  .ite (v Switch =' k 0) .skip queryLow ;;
  queryBoxes ;;
  .set EncA (v Sum)

namespace Query

/-! ## The pure side: the terms of the sum -/

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {x : QueryCoreArgs} {i : ℕ}

/-- The number of leaves of order below t. -/
abbrev lowCount (x : QueryCoreArgs) : ℕ := (nineStrs x.m (x.m - x.t + 1) x.m).length

/-- The number of boxes. -/
abbrev boxCount (x : QueryCoreArgs) : ℕ := (nineStrs x.m (x.m - x.t) (x.m - x.t)).length

/-- The output string has one digit for each level. -/
theorem length_digits (x : QueryCoreArgs) : (digitsO x.η).length = x.L := length_digitsO x.η

/-- The digit 9, which stands at the levels of the subset, occurs m times. -/
theorem count_digits (C : QueryCorePre lim μ x) : (digitsO x.η).count 9 = x.m := by
  rw [← card_innerSetO, C.card]

/-- The string that round i of the first loop writes at box: a leaf of order below t. -/
def leafAt (x : QueryCoreArgs) (i : ℕ) : List ℕ :=
  scatter (digitsO x.η) (nineStr x.m (x.m - x.t + 1) x.m i)

/-- The string that round i of the second loop writes at box: a box of the output string. -/
def boxAt (x : QueryCoreArgs) (i : ℕ) : List ℕ :=
  scatter (digitsO x.η) (starRunIf true (nineStr x.m (x.m - x.t) (x.m - x.t) i))

/-- Round i of the first loop treats a leaf τ, which has at most m symbols P₀, and adds the product
of its two numbers. -/
theorem low_term (C : QueryCorePre lim μ x) (hi : i < lowCount x) :
    ∃ τ : Leaf x.L, leafAt x i = digitsT τ ∧ (digitsT τ).count 9 ≤ x.m ∧
      (x.terms.take (i + 1)).sum = (x.terms.take i).sum + x.encA τ * x.encB τ := by
  have hleaf : leafAt x i ∈ lowList x.m x.t (digitsO x.η) :=
    List.mem_map.mpr ⟨_, nineStr_mem hi, rfl⟩
  obtain ⟨τ, -, hτ⟩ := exists_of_mem_lowList C.card _ hleaf
  refine ⟨τ, hτ.symm, hτ ▸ (retained_of_mem_lowList C.card hleaf).2.2, ?_⟩
  have hlen : i < (lowList x.m x.t (digitsO x.η)).length := by simpa [lowList] using hi
  have hmember : (lowList x.m x.t (digitsO x.η))[i] = digitsT τ := by
    rw [hτ]
    refine Option.some.inj ((List.getElem?_eq_getElem hlen).symm.trans ?_)
    rw [lowList, List.getElem?_map, List.getElem?_eq_getElem hi, getElem_nineStrs hi]
    rfl
  rw [List.sum_take_succ_getD, QueryCoreArgs.terms, queryTerms,
    List.getD_append _ _ _ _ (by rwa [List.length_map]),
    List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, hmember,
    leafProduct_digitsT]

/-- Round i of the second loop treats a box and adds its value, looked up in the trie of the
tile. -/
theorem box_term (hi : i < boxCount x) :
    boxAt x i ∈ boxesOf x.m x.t (digitsO x.η) ∧
      (x.terms.take (lowCount x + (i + 1))).sum = (x.terms.take (lowCount x + i)).sum +
        trieLookup x.T x.root (boxAt x i) := by
  refine ⟨List.mem_map.mpr ⟨_, nineStr_mem hi, rfl⟩, ?_⟩
  have hlows : ((lowList x.m x.t (digitsO x.η)).map
      (leafProduct (arrT x.encA) (arrT x.encB))).length = lowCount x := by simp [lowList]
  have hlen : i < (boxesOf x.m x.t (digitsO x.η)).length := by simpa [boxesOf] using hi
  have hmember : (boxesOf x.m x.t (digitsO x.η))[i] = boxAt x i := by
    refine Option.some.inj ((List.getElem?_eq_getElem hlen).symm.trans ?_)
    rw [boxesOf, List.getElem?_map, List.getElem?_eq_getElem hi, getElem_nineStrs hi]
    rfl
  rw [← Nat.add_assoc, List.sum_take_succ_getD, QueryCoreArgs.terms, queryTerms, ← hlows,
    List.getD_append_add,
    List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map, hmember]

/-! ## The memory and the invariant -/

section Same

variable {μ₁ μ₂ : ℕ → ℤ} {ss m box L a : ℕ} {l : List ℤ}

/-- A write to the string at ss stays within the two scratch strings. -/
theorem same_of_ss (h : SameOutside2 μ μ₁ ss m box L) (h' : SameOutside μ₁ μ₂ ss m) :
    SameOutside2 μ μ₂ ss m box L := h.then h' fun _ hb => ⟨hb, hb.1⟩

/-- A write to the string at box stays within the two scratch strings. -/
theorem same_of_box (h : SameOutside2 μ μ₁ ss m box L) (h' : SameOutside μ₁ μ₂ box L) :
    SameOutside2 μ μ₂ ss m box L := h.then h' fun _ hb => ⟨hb, hb.2⟩

/-- A segment that meets neither scratch string is kept. -/
theorem seg_of_same (h : SameOutside2 μ μ₁ ss m box L) (hl : Seg μ a l)
    (h1 : Apart ss m a l.length) (h2 : Apart box L a l.length) : Seg μ₁ a l :=
  hl.of_sameOn h fun i hi => ⟨by omega, by omega⟩

end Same

/-- The specifications of the routines that queryCore calls. -/
structure Callees (lim : Limits) (P : Program) : Prop where
  nineFirst : NineFirstSpec lim P
  nineNext : NineNextSpec lim P
  scatter : ScatterSpec lim P
  horner : HornerSpec lim P
  lookup : LookupSpec lim P

/-- The state before round i of the loop over the strings with lo to hi nines, when base terms have
been added before the loop: the sum of the first base + i terms stands in the local Sum, the local
More says whether there is a string number i, and this string stands at ss. -/
def Inv (μ : ℕ → ℤ) (x : QueryCoreArgs) (lo hi base i : ℕ) (σ : State) : Prop :=
  ∃ (code value : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [x.aA, x.aB, x.tr, x.root, x.wd, x.ss, x.box, x.L, x.m, x.t,
      (x.terms.take (base + i)).sum, if i < (nineStrs x.m lo hi).length then 1 else 0, code, value,
      (x.m - x.t : ℕ)], μ'⟩ ∧
    SegN μ' x.ss (nineStr x.m lo hi i) ∧ SameOutside2 μ μ' x.ss x.m x.box x.L

variable {σ : State}

/-- The digits of the output string are kept. -/
theorem segDigits (C : QueryCorePre lim μ x) {μ' : ℕ → ℤ}
    (same : SameOutside2 μ μ' x.ss x.m x.box x.L) :
    SegN μ' x.wd (digitsO x.η) :=
  seg_of_same same C.segDigits (by simpa [length_digits] using C.ss_wd)
    (by simpa [length_digits] using C.box_wd)

/-! ## The two calls that both rounds make -/

section Calls

variable {lo hi : ℕ} {μ₀ : ℕ → ℤ}

/-- scatter(wd, ss, box, L, star) writes the leaf or the box of string number i at box; the string
at ss is kept. -/
theorem scatter_meets (K : Callees lim P) (C : QueryCorePre lim μ x) (star : Bool)
    (hstr : i < (nineStrs x.m lo hi).length) (hss : SegN μ₀ x.ss (nineStr x.m lo hi i))
    (same : SameOutside2 μ μ₀ x.ss x.m x.box x.L) (hd : d ≤ lim.depth) :
    Meets lim P Proc.scatter d [x.wd, x.ss, x.box, x.L, if star then 1 else 0] μ₀ (tScatter x.L)
      fun _ μ₁ => SegN μ₁ x.box (scatter (digitsO x.η) (starRunIf star (nineStr x.m lo hi i))) ∧
        SegN μ₁ x.ss (nineStr x.m lo hi i) ∧ SameOutside2 μ μ₁ x.ss x.m x.box x.L := by
  obtain ⟨hlen, -⟩ := (mem_nineStrs _).mp (nineStr_mem hstr)
  have hapart := C.ss_box
  refine (K.scatter x.wd x.ss x.box x.L star (digitsO x.η) _ μ₀ (segDigits C same) hss
    (length_digits x) (by rw [hlen, count_digits C]) C.box_wd
    (by omega) C.wd_lt (by rw [hlen]; exact C.ss_lt) C.box_lt _
      (by omega)).mono le_rfl fun _ μ₁ ⟨hbox, same₁⟩ => ⟨hbox, ?_, same_of_box same same₁⟩
  exact hss.of_sameOutside same₁ (by omega)

/-- nineNext(ss, m, lo, hi) goes on to string number i + 1 and says whether there is one. -/
theorem next_meets (K : Callees lim P) (C : QueryCorePre lim μ x)
    (hstr : i < (nineStrs x.m lo hi).length) (hss : SegN μ₀ x.ss (nineStr x.m lo hi i))
    (same : SameOutside2 μ μ₀ x.ss x.m x.box x.L) (hd : d ≤ lim.depth) :
    Meets lim P Proc.nineNext d [x.ss, x.m, lo, hi] μ₀ (tNineNext x.m) fun r μ₁ =>
      r = (if i + 1 < (nineStrs x.m lo hi).length then 1 else 0) ∧
        SegN μ₁ x.ss (nineStr x.m lo hi (i + 1)) ∧ SameOutside2 μ μ₁ x.ss x.m x.box x.L := by
  refine (K.nineNext x.ss x.m lo hi _ μ₀ hss (nineStr_mem hstr) C.ss_lt _ (by omega)).mono le_rfl
    fun r μ₁ ⟨hss₁, hr, same₁⟩ => ⟨?_, nineStr_succ .. ▸ hss₁, same_of_ss same same₁⟩
  rw [hr, isSome_nineNext_nineStr hstr]
  simp

end Calls

/-! ## The two rounds -/

/-- One round of the first loop adds the term of the leaf number i. -/
theorem lowRound (K : Callees lim P) (C : QueryCorePre lim μ x) (hd : d + 1 ≤ lim.depth)
    (hi : i < lowCount x) (h : Inv μ x (x.m - x.t + 1) x.m 0 i σ) :
    Ends lim P d queryLowRound σ (tScatter x.L + tHorner x.L + tNineNext x.m + 31)
      (Inv μ x (x.m - x.t + 1) x.m 0 (i + 1)) := by
  obtain ⟨code, value, μ₀, rfl, hss, same⟩ := h
  light_facts C C.std
  obtain ⟨τ, hτ, h9, hsum⟩ := low_term C hi
  -- code := scatter(wd, ss, box, L, 0): the leaf
  light_call (scatter_meets K C false hi hss same (by omega)) with _ μ₁ ⟨hbox, hss₁, same₁⟩
  replace hbox : SegN μ₁ x.box (digitsT τ) := hτ ▸ hbox
  -- code := horner(box, L)
  light_call (K.horner x.box x.L (digitsT τ) μ₁ hbox (length_digitsT τ) (digitsT_lt τ)
    C.box_lt C.pow _ (by omega)) with _ μ' ⟨rfl, hμ'⟩
  obtain rfl : μ₁ = μ' := hμ'.symm
  rw [ofDigitList_digitsT]
  -- sum := sum + aA[code] * aB[code]
  have hcode : codeT τ < 10 ^ x.L := codeT_lt τ
  light_facts C
  have hreadA : μ₁ (x.aA + codeT τ) = x.encA τ := by
    rw [(seg_of_same same₁ C.segA (by simpa [length_arrT] using C.ss_aA)
      (by simpa [length_arrT] using C.box_aA)).getD (by rw [length_arrT]; exact hcode) 0, getD_arrT]
  have hreadB : μ₁ (x.aB + codeT τ) = x.encB τ := by
    rw [(seg_of_same same₁ C.segB (by simpa [length_arrT] using C.ss_aB)
      (by simpa [length_arrT] using C.box_aB)).getD (by rw [length_arrT]; exact hcode) 0, getD_arrT]
  have hprod := abs_le.1 (C.prod τ h9)
  have hfits := abs_le.1 (C.sums (i + 1))
  rw [hsum] at hfits
  light_set ((x.terms.take i).sum + x.encA τ * x.encB τ) using hreadA, hreadB
  -- more := nineNext(ss, m, m - t + 1, m)
  light_call (next_meets K C hi hss₁ same₁ (by omega)) with _ μ₂ ⟨rfl, hss₂, same₂⟩
  exact ⟨codeT τ, value, μ₂, by simp [hsum], hss₂, same₂⟩

/-- One round of the second loop adds the value of the box number i. -/
theorem boxRound (K : Callees lim P) (C : QueryCorePre lim μ x) (hd : d + 1 ≤ lim.depth)
    (hi : i < boxCount x) (h : Inv μ x (x.m - x.t) (x.m - x.t) (lowCount x) i σ) :
    Ends lim P d queryBoxRound σ (tScatter x.L + tLookup x.L + tNineNext x.m + 31)
      (Inv μ x (x.m - x.t) (x.m - x.t) (lowCount x) (i + 1)) := by
  obtain ⟨code, value, μ₀, rfl, hss, same⟩ := h
  light_facts C.std
  -- what is known about the box
  obtain ⟨hbox, hsum⟩ := box_term hi
  obtain ⟨π, -, hπ⟩ := exists_of_mem_boxesOf C.t_le C.card _ hbox
  have hlen : (boxAt x i).length = x.L := by rw [boxAt, length_scatter, length_digits]
  -- code := scatter(wd, ss, box, L, 1): the box
  light_call (scatter_meets K C true hi hss same (by omega)) with void μ₁ ⟨hbox₁, hss₁, same₁⟩
  -- value := lookup(tr, root, box, L)
  light_call (K.lookup x.tr x.root x.box x.L x.T (boxAt x i) μ₁
    (seg_of_same same₁ C.segT C.ss_tr C.box_tr) hbox₁ hlen (hπ ▸ digitsC_lt π) (C.walk _ hbox)
    C.tr_lt C.box_lt _ (by omega)) with _ μ' ⟨rfl, hμ'⟩
  obtain rfl : μ₁ = μ' := hμ'.symm
  -- sum := sum + value
  have hfits := abs_le.1 (C.sums (lowCount x + (i + 1)))
  rw [hsum] at hfits
  generalize trieLookup x.T x.root (boxAt x i) = val at *
  light_set ((x.terms.take (lowCount x + i)).sum + val)
  -- more := nineNext(ss, m, m - t, m - t)
  light_call (next_meets K C hi hss₁ same₁ (by omega)) with _ μ₂ ⟨rfl, hss₂, same₂⟩
  exact ⟨void, val, μ₂, by simp [hsum], hss₂, same₂⟩

/-! ## The two loops -/

/-- Either loop: as long as there is a further string, one round. -/
theorem loop (C : QueryCorePre lim μ x) {round : Stmt} {lo hi base b : ℕ}
    (hround : ∀ i σ, i < (nineStrs x.m lo hi).length → Inv μ x lo hi base i σ →
      Ends lim P d round σ (b + 31) (Inv μ x lo hi base (i + 1)))
    (h : Inv μ x lo hi base 0 σ) :
    Ends lim P d (.while (v More =' k 1) round) σ ((nineStrs x.m lo hi).length * (b + 90) + 4)
      (Inv μ x lo hi base (nineStrs x.m lo hi).length) := by
  have hc := C.std.const_le
  have htime := Nat.mul_le_mul_left (nineStrs x.m lo hi).length
    (show 1 + 1 + 1 + 1 + (b + 31) ≤ b + 90 by omega)
  refine Ends.whileConst (Inv μ x lo hi base) (nineStrs x.m lo hi).length (b + 31) h ?round ?done
    (by simp only [Cond.cost, Expr.cost]; omega)
  case round =>
    rintro i σ hi hI
    have hends := hround i σ hi hI
    obtain ⟨code, value, μ', rfl, -⟩ := hI
    exact ⟨by simp; omega, by simp [hi], hends⟩
  case done =>
    rintro σ hI
    have hI' := hI
    obtain ⟨code, value, μ', rfl, -⟩ := hI'
    exact ⟨by simp; omega, by simp, hI⟩

/-- The state between the loops: the sum of the first n terms stands in the local Sum. -/
def Mid (μ : ℕ → ℤ) (x : QueryCoreArgs) (n : ℕ) (σ : State) : Prop :=
  ∃ (more code value : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [x.aA, x.aB, x.tr, x.root, x.wd, x.ss, x.box, x.L, x.m, x.t, (x.terms.take n).sum,
      more, code, value, (x.m - x.t : ℕ)], μ'⟩ ∧ SameOutside2 μ μ' x.ss x.m x.box x.L

/-- After a loop, only the sum and the memory matter. -/
theorem Inv.mid {lo hi base : ℕ} (h : Inv μ x lo hi base i σ) : Mid μ x (base + i) σ := by
  obtain ⟨code, value, μ', rfl, -, same⟩ := h
  exact ⟨_, code, value, μ', rfl, same⟩

/-- The leaves of order below t. -/
theorem low_spec (K : Callees lim P) (C : QueryCorePre lim μ x) (hd : d + 1 ≤ lim.depth)
    (ht : 1 ≤ x.t) (h : Mid μ x 0 σ) :
    Ends lim P d queryLow σ
      (tNineFirst x.m + lowCount x * (tScatter x.L + tHorner x.L + tNineNext x.m + 90) + 16)
      (Mid μ x (lowCount x)) := by
  obtain ⟨more, code, value, μ₀, rfl, same⟩ := h
  have htm := C.t_le
  light_facts C C.std
  have hpos : 0 < lowCount x := length_nineStrs_pos (by omega) (by omega)
  -- nineFirst(ss, m, m - t + 1); more := 1
  light_call (K.nineFirst x.ss x.m (x.m - x.t + 1) μ₀ (by omega) C.ss_lt _
    (by omega)) with _ μ₁ ⟨hss, same₁⟩
  light_set 1
  -- the loop
  refine (loop C (b := tScatter x.L + tHorner x.L + tNineNext x.m)
    (fun i σ hi hI => lowRound K C hd hi hI)
    ⟨code, value, μ₁, by simp [hpos], hss, same_of_ss same same₁⟩).mono (by simp [lowCount]; omega)
    fun σ' hI => ?_
  simpa using hI.mid

/-- The boxes. -/
theorem boxes_spec (K : Callees lim P) (C : QueryCorePre lim μ x) (hd : d + 1 ≤ lim.depth)
    (h : Mid μ x (lowCount x) σ) :
    Ends lim P d queryBoxes σ
      (tNineFirst x.m + boxCount x * (tScatter x.L + tLookup x.L + tNineNext x.m + 90) + 16)
      (Mid μ x (lowCount x + boxCount x)) := by
  obtain ⟨more, code, value, μ₀, rfl, same⟩ := h
  light_facts C.std
  have hpos : 0 < boxCount x := length_nineStrs_pos (by omega) le_rfl
  -- nineFirst(ss, m, m - t); more := 1
  light_call (K.nineFirst x.ss x.m (x.m - x.t) μ₀ (by omega) C.ss_lt _ (by omega))
    with _ μ₁ ⟨hss, same₁⟩
  light_set 1
  -- the loop
  exact (loop C (b := tScatter x.L + tLookup x.L + tNineNext x.m)
    (fun i σ hi hI => boxRound K C hd hi hI)
    ⟨code, value, μ₁, by simp [hpos], hss, same_of_ss same same₁⟩).mono (by simp [boxCount]; omega)
    fun σ' hI => hI.mid

/-- The boxes, and the result. -/
theorem tail_spec (K : Callees lim P) (C : QueryCorePre lim μ x) (hd : d + 1 ≤ lim.depth)
    (h : Mid μ x (lowCount x) σ) :
    Ends lim P d (queryBoxes ;; .set EncA (v Sum)) σ
      (tNineFirst x.m + boxCount x * (tScatter x.L + tLookup x.L + tNineNext x.m + 90) + 18)
      fun σ' =>
      σ'.loc 0 = trieQuery x.m x.t (arrT x.encA) (arrT x.encB) x.T x.root (digitsO x.η) ∧
        SameOutside2 μ σ'.mem x.ss x.m x.box x.L := by
  -- the boxes
  light_piece (boxes_spec K C hd h) with _ ⟨more, code, value, μ', rfl, same⟩
  have hlen : x.terms.length = lowCount x + boxCount x := by
    simp [QueryCoreArgs.terms, queryTerms, lowList, boxesOf]
  have hall : (x.terms.take (lowCount x + boxCount x)).sum
      = trieQuery x.m x.t (arrT x.encA) (arrT x.encB) x.T x.root (digitsO x.η) := by
    rw [← hlen, List.take_length, QueryCoreArgs.terms, trieQuery]
  rw [hall]
  generalize trieQuery x.m x.t (arrT x.encA) (arrT x.encB) x.T x.root (digitsO x.η) = result
  -- return sum
  light_set result
  exact ⟨rfl, same⟩

end Query

open Query in
/-- **queryCore** meets its specification. -/
theorem queryCore_spec {lim : Limits} {P : Program} (hP : P[Proc.queryCore]? = some queryCoreBody)
    (K : Callees lim P) : QueryCoreSpec lim P := by
  intro x μ C
  refine fun d hd => ⟨queryCoreBody, hP, ?_⟩
  have htm := C.t_le
  light_facts C C.std
  have hlows : (lowList x.m x.t ([] : List ℕ)).length = lowCount x := by simp [lowList]
  have hboxes : (boxesOf x.m x.t ([] : List ℕ)).length = boxCount x := by simp [boxesOf]
  unfold tQueryCore
  rw [hlows, hboxes]
  -- nines := m - t
  light_set (x.m - x.t : ℕ)
  have hstart : Mid μ x 0 ⟨frame (setLocal [(x.aA : ℤ), x.aB, x.tr, x.root, x.wd, x.ss, x.box, x.L,
      x.m, x.t] Nines (x.m - x.t : ℕ)), μ⟩ := ⟨0, 0, 0, μ, by simp, .refl⟩
  -- if t = 0 there are no leaves of order below t
  light_if ht0 ht1 : x.t = 0
  · have hnone : lowCount x = 0 := by
      rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
      intro l hl
      obtain ⟨-, -, hmin, hmax⟩ := (mem_nineStrs l).mp hl
      omega
    light_piece (tail_spec K C hd (hnone ▸ hstart))
  · -- the leaves of order below t, then the boxes
    light_piece (low_spec K C hd (by omega) hstart) with σ' hmid
    light_piece (tail_spec K C hd hmid)

end Light.Sec4

end
end

section

/-!
# A string put at the levels of the inner set

Proof of Theorem 30: a query forms each leaf or box "from the private leaf".  The output string is
the list of its L digits, and the levels of its inner set are the positions of the digit 9.  The
routine copies this list and replaces its digits 9, from the left, by the digits of a second string
(`Spec.scatter`).  If star = 1, the leading digits 9 of the second string (the levels of F_V,
Section 4.2) are written as stars (`Spec.starRunIf`).

One pass, with a pointer into the second string and a flag that says whether the leading run of
nines is still going on.  `Scatter.scatter_step` says what the first digit of
`scatter w (starRunIf flag s)` is and how the rest looks, in terms of the digit, the flag and the
pointer that the program computes (`outDigit`, `nextRun`, `nextPtr`); `Scatter.round_runs` says
that a round of the program computes them.  The invariant (`Scatter.Inv`) is that the digits written
so far, followed by what is still to be written, are the whole string.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

namespace Scatter

/-! ## One more digit -/

/-- The digit written at a position where the first string has x and the pointer is at a digit y of
the second string; run = 1 says that the leading run of nines is still going on. -/
def outDigit (x y run : ℕ) : ℕ :=
  if x = 9 then (if y = 9 then (if run = 1 then 10 else 9) else y) else x

/-- The flag after that position: a digit other than 9 of the second string ends the run. -/
def nextRun (x y run : ℕ) : ℕ := if x = 9 ∧ y ≠ 9 then 0 else run

/-- The pointer after that position. -/
def nextPtr (x o : ℕ) : ℕ := if x = 9 then o + 1 else o

/-- The first digit of what is still to be written, and the rest. -/
private theorem scatter_step {w s : List ℕ} {i o : ℕ} (run : ℕ) (hi : i < w.length)
    (ho : w.getD i 0 = 9 → o < s.length) :
    scatter (w.drop i) (starRunIf (decide (run = 1)) (s.drop o)) =
      outDigit (w.getD i 0) (s.getD o 0) run :: scatter (w.drop (i + 1))
        (starRunIf (decide (nextRun (w.getD i 0) (s.getD o 0) run = 1))
          (s.drop (nextPtr (w.getD i 0) o))) := by
  rw [List.drop_eq_getElem_cons hi, ← List.getD_eq_getElem w 0 hi]
  generalize w.getD i 0 = x at ho ⊢
  by_cases hx : x = 9
  · rw [List.drop_eq_getElem_cons (ho hx), ← List.getD_eq_getElem s 0 (ho hx), hx]
    generalize s.getD o 0 = y
    by_cases hy : y = 9
    · rw [hy, starRunIf_nine_cons, scatter_nine_cons]
      by_cases hrun : run = 1 <;> simp [outDigit, nextRun, nextPtr, hrun]
    · rw [starRunIf_cons_of_ne hy, scatter_nine_cons]
      simp [outDigit, nextRun, nextPtr, hy]
  · rw [scatter_cons_of_ne hx]
    simp [outDigit, nextRun, nextPtr, hx]

/-- After i positions: the digits written so far, the flag and the pointer. -/
structure Progress (star : Bool) (wl sl : List ℕ) (i run o : ℕ) (done : List ℕ) : Prop where
  length : done.length = i
  /-- The pointer has passed one digit for each nine of the first string. -/
  ptr : o = (wl.take i).count 9
  /-- The digits written, followed by what is still to be written, are the whole string. -/
  rest : done ++ scatter (wl.drop i) (starRunIf (decide (run = 1)) (sl.drop o))
    = scatter wl (starRunIf star sl)

theorem Progress.zero (star : Bool) (wl sl : List ℕ) :
    Progress star wl sl 0 (if star then 1 else 0) 0 [] :=
  ⟨rfl, rfl, by cases star <;> rfl⟩

section

variable {star : Bool} {wl sl done : List ℕ} {i run o : ℕ}

/-- At a nine of the first string the pointer is inside the second string. -/
theorem Progress.ptr_lt (h : Progress star wl sl i run o done) (hi : i < wl.length)
    (hsl : sl.length = wl.count 9) (h9 : wl.getD i 0 = 9) : o < sl.length := by
  have hle : (wl.take (i + 1)).count 9 ≤ wl.count 9 := (List.take_sublist _ _).count_le _
  rw [List.count_take_succ_getD wl 9 hi 0, if_pos h9, ← h.ptr] at hle
  omega

/-- One more position: the digit, the flag and the pointer are those that the three functions
give. -/
theorem Progress.succ (h : Progress star wl sl i run o done) (hi : i < wl.length)
    (hsl : sl.length = wl.count 9) :
    Progress star wl sl (i + 1) (nextRun (wl.getD i 0) (sl.getD o 0) run)
      (nextPtr (wl.getD i 0) o) (done ++ [outDigit (wl.getD i 0) (sl.getD o 0) run]) where
  length := by rw [List.length_append, h.length, List.length_singleton]
  ptr := by
    rw [List.count_take_succ_getD wl 9 hi 0, ← h.ptr, nextPtr]
    split_ifs <;> rfl
  rest := by
    rw [List.append_assoc, List.singleton_append, ← scatter_step run hi (h.ptr_lt hi hsl)]
    exact h.rest

end

/-! ## The program -/

/-- The local variables of scatter: the arguments (the addresses of the two strings and of the
copy, the length, and the flag, whose first value is the argument star), the position, the pointer
into the second string, and the digit to be written. -/
abbrev First : ℕ := 0
@[inherit_doc First] abbrev Second : ℕ := 1
@[inherit_doc First] abbrev Dst : ℕ := 2
@[inherit_doc First] abbrev Len : ℕ := 3
@[inherit_doc First] abbrev Run : ℕ := 4
@[inherit_doc First] abbrev Pos : ℕ := 5
@[inherit_doc First] abbrev Ptr : ℕ := 6
@[inherit_doc First] abbrev Digit : ℕ := 7

end Scatter

open Scatter

/-- One round: read a digit of the first string; if it is a nine, take the next digit of the second
string in its place, as a star if it is a nine of the leading run; write the digit, and go on. -/
def scatterRound : Stmt :=
  .set Digit (M (v First +' v Pos)) ;;
  .ite (v Digit =' k 9) (
    .set Digit (M (v Second +' v Ptr)) ;;
    .set Ptr (v Ptr +' k 1) ;;
    .ite (v Digit =' k 9)
      (.ite (v Run =' k 1) (.set Digit (k 10)) .skip)
      (.set Run (k 0)))
    .skip ;;
  .store (v Dst +' v Pos) (v Digit) ;;
  .set Pos (v Pos +' k 1)

/-- scatter(first, second, dst, len, star): copy the first string, with the digits of the second
string in place of its nines.  The locals that are not arguments start at 0. -/
def scatterBody : Stmt := .while (v Pos <' v Len) scatterRound

namespace Scatter

private theorem round_cost : scatterRound.blockCost = 37 := rfl

/-- What a round does, for the digit x of the first string and the digit y of the second string at
the pointer. -/
private theorem round_runs {lim : Limits} (hs : Std lim) {μ : ℕ → ℤ}
    {w s out L run i o dg x y : ℕ} (hw : w + L < lim.space) (hout : out + L < lim.space)
    (hi : i < L) (hx : μ (w + i) = x) (hy : x = 9 → μ (s + o) = y ∧ s + o + 1 < lim.space) :
    scatterRound.Runs lim ⟨frame [w, s, out, L, run, i, o, dg], μ⟩
      (· = ⟨frame [w, s, out, L, nextRun x y run, (i + 1 : ℕ), nextPtr x o, outDigit x y run],
        Function.update μ (out + i) (outDigit x y run)⟩) := by
  light_facts hs
  have hcastx : ((x : ℤ) = 9) = (x = 9) := by norm_cast
  have hcasty : ((y : ℤ) = 9) = (y = 9) := by norm_cast
  have hcastr : ((run : ℤ) = 1) = (run = 1) := by norm_cast
  have haddr : ((out : ℤ) + i).toNat = out + i := by omega
  simp only [scatterRound, outDigit, nextRun, nextPtr]
  -- The tests of the program: a nine of the first string, a nine of the second, the flag.  In each
  -- case the block is run: the first goal says that every address is in range and every value fits
  -- in a word, the second that the last state is the one stated.
  by_cases h9 : x = 9
  · obtain ⟨hcell, hptr⟩ := hy h9
    by_cases hy9 : y = 9 <;> by_cases hrun : run = 1 <;> constructor <;>
      simp [Limits.Addr, abs_le, update_frame_setLocal, *] <;>
      omega
  · constructor <;> simp [Limits.Addr, abs_le, update_frame_setLocal, *]
    omega

/-- Before round i the first i digits have been written at out. -/
def Inv (w s out : ℕ) (star : Bool) (wl sl : List ℕ) (μ : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ (μ' : ℕ → ℤ) (run o dg : ℕ) (done : List ℕ),
    σ = ⟨frame [w, s, out, wl.length, run, i, o, dg], μ'⟩ ∧ Progress star wl sl i run o done ∧
      SegN μ' out done ∧ SameOutside μ μ' out wl.length

end Scatter

/-- **scatter** writes `Spec.scatter wl (starRunIf star sl)`. -/
theorem scatter_spec {lim : Limits} {P : Program} (hP : P[Proc.scatter]? = some scatterBody)
    (hs : Std lim) : ScatterSpec lim P := by
  rintro w s out _ star wl sl μ hfirst hsecond rfl hsl hapartW hapartS hw_in hs_in hout_in
  refine fun d _ => ⟨scatterBody, hP, ?_⟩
  unfold tScatter
  -- while pos < len
  refine Ends.whileBlock (Inv w s out star wl sl μ) wl.length ?start ?round ?done
    (by simp [round_cost]; omega)
  case start =>
    refine ⟨μ, _, 0, 0, [], ?_, Progress.zero star wl sl, Seg.nil, .refl⟩
    refine congrArg (State.mk · μ) ((frame_append_zeros _ 3).symm.trans ?_)
    cases star <;> rfl
  case round =>
    rintro i _ hi ⟨μ', run, o, dg, done, rfl, hprog, hdone, hsame⟩
    have hx : μ' (w + i) = (wl.getD i 0 : ℕ) :=
      (hsame _ (by omega)).trans (hfirst.read hi)
    have hy : wl.getD i 0 = 9 → μ' (s + o) = (sl.getD o 0 : ℕ) ∧ s + o + 1 < lim.space :=
      fun h9 => by
        have hptr := hprog.ptr_lt hi hsl h9
        exact ⟨(hsame _ (by omega)).trans (hsecond.read hptr), by omega⟩
    refine ⟨by simp, by simp; omega, (round_runs hs hw_in hout_in hi hx hy).mono fun σ' hσ' =>
      ⟨_, _, _, _, _, hσ', hprog.succ hi hsl, ?_, hsame.update ⟨by omega, by omega⟩ _⟩⟩
    have hsnoc := hdone.snoc (outDigit (wl.getD i 0) (sl.getD o 0) run)
    rwa [hprog.length] at hsnoc
  case done =>
    rintro _ ⟨μ', run, o, dg, done, rfl, hprog, hdone, hsame⟩
    have hall : done = scatter wl (starRunIf star sl) := by
      have hrest := hprog.rest
      rwa [List.drop_length, scatter, List.append_nil] at hrest
    exact ⟨by simp, by simp, hall ▸ hdone, hsame⟩

end Light.Sec4

end
end

section

/-!
# The lowest symbols P₀ of a leaf turned into stars

Proof of Lemma 29: "A box in which f of the symbols are P₀ or stars is obtained from a leaf of order
m - f […] by turning the e lowest symbols P₀ of that leaf into stars, for some e ≤ f."  The routine
copies a string of L digits and writes 10 (the star) in place of its first e digits 9
(`Spec.starFirst`).  It returns the position of the last star of the copy, "the highest level at
which π has a star" (proof of Lemma 29), which the dynamic program of Lemma 29 expands
(`Spec.lastStar`).

One pass that keeps two numbers: how many nines have been turned into stars so far, and the
position of the last star so far.  The first section says how one more digit changes the copy and
the two numbers; `StarFirst.round_runs` says that a round of the program does just this;
`StarFirst.Inv` is the invariant of the loop.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## One more digit -/

/-- The last star of a list with one more digit. -/
private theorem lastStar_concat (l : List ℕ) (x : ℕ) :
    lastStar (l ++ [x]) = if x = 10 then some l.length else lastStar l := by
  induction l with
  | nil => simp [lastStar]
  | cons d l ih =>
    rw [List.cons_append, lastStar, ih, lastStar]
    by_cases hx : x = 10
    · simp [hx]
    · simp only [hx, if_false]

namespace StarFirst

variable {e i : ℕ} {l : List ℕ}

/-- The number of nines among the first i digits that are turned into stars. -/
def turned (e : ℕ) (l : List ℕ) (i : ℕ) : ℕ := min e ((l.take i).count 9)

/-- The position of the last star among the first i digits of the copy (0 if there is none). -/
def lastPos (e : ℕ) (l : List ℕ) (i : ℕ) : ℕ := (lastStar ((starFirst e l).take i)).getD 0

/-- The digit of the copy: a nine becomes a star as long as fewer than e nines have been turned. -/
private theorem getD_starFirst_eq (e : ℕ) (l : List ℕ) (i : ℕ) :
    (starFirst e l).getD i 0 = if l.getD i 0 = 9 ∧ turned e l i < e then 10 else l.getD i 0 := by
  rw [getD_starFirst, turned]
  simp

private theorem turned_zero : turned e l 0 = 0 := by simp [turned]

/-- One more digit: a nine is turned as long as fewer than e have been. -/
private theorem turned_succ (hi : i < l.length) :
    turned e l (i + 1) = if l.getD i 0 = 9 ∧ turned e l i < e then turned e l i + 1
      else turned e l i := by
  rw [turned, turned, List.count_take_succ_getD l 9 hi 0]
  split_ifs <;> omega

/-- One more digit: a star moves the position of the last star. -/
private theorem lastPos_succ (hi : i < l.length) :
    lastPos e l (i + 1) = if (starFirst e l).getD i 0 = 10 then i else lastPos e l i := by
  have hi' : i < (starFirst e l).length := by rwa [length_starFirst]
  rw [lastPos, lastPos, List.take_succ_getD _ hi' 0, lastStar_concat, List.length_take,
    Nat.min_eq_left hi'.le]
  split_ifs <;> rfl

/-! ## The program -/

/-- The local variables of starFirst: the arguments (the address of the string, the address of the
copy, the length, the number of stars), the position, the position of the last star so far, the
digit, and the number of nines turned into stars so far.  Local 0 also takes the result. -/
abbrev Src : ℕ := 0
@[inherit_doc Src] abbrev Result : ℕ := 0
@[inherit_doc Src] abbrev Dst : ℕ := 1
@[inherit_doc Src] abbrev Len : ℕ := 2
@[inherit_doc Src] abbrev Stars : ℕ := 3
@[inherit_doc Src] abbrev Pos : ℕ := 4
@[inherit_doc Src] abbrev Last : ℕ := 5
@[inherit_doc Src] abbrev Digit : ℕ := 6
@[inherit_doc Src] abbrev Turned : ℕ := 7

end StarFirst

open StarFirst

/-- One round: read a digit, turn it into a star if it is one of the first e nines, remember the
position if a star is written, write the digit, and go on. -/
def starFirstRound : Stmt :=
  .set Digit (M (v Src +' v Pos)) ;;
  .ite (v Digit =' k 9)
    (.ite (v Turned <' v Stars) (.set Digit (k 10) ;; .set Turned (v Turned +' k 1)) .skip) .skip ;;
  .ite (v Digit =' k 10) (.set Last (v Pos)) .skip ;;
  .store (v Dst +' v Pos) (v Digit) ;;
  .set Pos (v Pos +' k 1)

/-- starFirst(src, dst, len, stars): copy the string, with its first nines as stars, and return the
position of the last star.  The locals that are not arguments start at 0. -/
def starFirstBody : Stmt :=
  .while (v Pos <' v Len) starFirstRound ;;
  .set Result (v Last)

namespace StarFirst

private theorem round_cost : starFirstRound.blockCost = 34 := rfl

/-- What a round does, for the digit x that is read, with c nines turned and the last star at p. -/
private theorem round_runs {lim : Limits} (hs : Std lim) {μ : ℕ → ℤ} {cur box L e i p x dg c : ℕ}
    (hcur : cur + L < lim.space) (hbox : box + L < lim.space) (hi : i < L) (hc : c ≤ i)
    (hcell : μ (cur + i) = x) :
    starFirstRound.Runs lim ⟨frame [cur, box, L, e, i, p, dg, c], μ⟩
      (· = ⟨frame [cur, box, L, e, (i + 1 : ℕ),
          ((if (if x = 9 ∧ c < e then 10 else x) = 10 then i else p : ℕ) : ℤ),
          ((if x = 9 ∧ c < e then 10 else x : ℕ) : ℤ),
          ((if x = 9 ∧ c < e then c + 1 else c : ℕ) : ℤ)],
        Function.update μ (box + i) ((if x = 9 ∧ c < e then 10 else x : ℕ) : ℤ)⟩) := by
  light_facts hs
  have hcast9 : ((x : ℤ) = 9) = (x = 9) := by norm_cast
  have hcast10 : ((x : ℤ) = 10) = (x = 10) := by norm_cast
  have haddr : ((box : ℤ) + i).toNat = box + i := by omega
  simp only [starFirstRound]
  -- The tests of the program: a nine, fewer than e turned, a star.  In each case the block is run:
  -- the first goal says that every address is in range and every value fits in a word, the second
  -- that the last state is the one stated.
  by_cases h9 : x = 9 <;> by_cases hlt : c < e <;> by_cases h10 : x = 10 <;> constructor <;>
    simp [Limits.Addr, abs_le, update_frame_setLocal, *] <;>
    omega

/-- Before round i the first i digits of the copy have been written, and the two counters are up to
date. -/
def Inv (cur box e : ℕ) (l : List ℕ) (μ : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ (μ' : ℕ → ℤ) (dg : ℕ),
    σ = ⟨frame [cur, box, l.length, e, i, lastPos e l i, dg, turned e l i], μ'⟩ ∧
      SegN μ' box ((starFirst e l).take i) ∧ SameOutside μ μ' box l.length

end StarFirst

/-- **starFirst** writes the copy with the first e nines as stars, and returns the position of its
last star. -/
theorem starFirst_spec {lim : Limits} {P : Program} (hP : P[Proc.starFirst]? = some starFirstBody)
    (hs : Std lim) : StarFirstSpec lim P := by
  rintro cur box _ e l μ hseg rfl hapart hcur hbox
  refine fun d _ => ⟨starFirstBody, hP, ?_⟩
  have hlen : (starFirst e l).length = l.length := length_starFirst e l
  unfold tStarFirst
  -- while pos < len
  refine Ends.next _ (Ends.whileBlock (Inv cur box e l μ) l.length ?start ?round ?done
    (hT := le_rfl)) (by simp [round_cost]; omega)
  case start =>
    refine ⟨μ, 0, ?_, Seg.nil, .refl⟩
    rw [turned_zero]
    exact congrArg (State.mk · μ) (frame_append_zeros _ 4).symm
  case round =>
    rintro i _ hi ⟨μ', dg, rfl, hcopy, hsame⟩
    have hcell : μ' (cur + i) = (l.getD i 0 : ℕ) :=
      (hsame _ (by omega)).trans (hseg.read hi)
    have hturned : turned e l i ≤ i :=
      (min_le_right _ _).trans (List.count_le_length.trans (List.length_take_le _ _))
    refine ⟨by simp, by simp; omega,
      (round_runs hs hcur hbox hi hturned hcell).mono fun σ' hσ' => ?_⟩
    rw [← getD_starFirst_eq, ← turned_succ hi, ← lastPos_succ hi] at hσ'
    refine ⟨_, _, hσ', ?_, hsame.update ⟨by omega, by omega⟩ _⟩
    have hsnoc := hcopy.snoc ((starFirst e l).getD i 0)
    rwa [List.length_take, hlen, Nat.min_eq_left hi.le,
      ← List.take_succ_getD _ (hlen ▸ hi) 0] at hsnoc
  case done =>
    rintro _ ⟨μ', dg, rfl, hcopy, hsame⟩
    rw [← hlen, List.take_length] at hcopy
    refine ⟨by simp, by simp, ?_⟩
    simp only [round_cost]
    -- return last
    light_set (lastPos e l l.length)
    refine ⟨hcopy, ?_, hsame⟩
    rw [lastPos, ← hlen, List.take_length]
    rfl

end Light.Sec4

end
end

section

/-!
# The value of a box with stars (proof of Lemma 29, "The values")

"For a box π with e ≥ 1 stars, let ℓ be the highest level at which π has a star.  The leaves of π
are the leaves of the ten strings π[ℓ ← λ] obtained by replacing that star by a term λ, and each of
these strings is again a box, with e - 1 stars. […] Hence we compute val(π) = ∑_λ val(π[ℓ ← λ]) with
ten lookups in the trie, in O(L) operations."  The routine writes the ten digits one after the other
at the position of the star, looks each string up, adds, and puts the star back.  It looks in the
trie of the tile, which is being filled.

Before round j the sum of the first j values has been formed, and the memory differs from the
original one at the position of the star only (`SumTen.Inv`).  `SumTenPre` collects what the
routine assumes.  In a round the string with the digit j at the position of the star stands in the
memory (`segN_set`), so lookup returns its value (`SumTen.round_spec`); `sumTen_spec` is the
specification.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

namespace SumTen

/-- The local variables of sumTen: the arguments (the base of the trie area, the root of the trie,
the address of the box, its length, the position of the star), the digit that stood at that
position, the digit written, the sum, and a value looked up.  Local 0 also takes the result. -/
abbrev Area : ℕ := 0
@[inherit_doc Area] abbrev Result : ℕ := 0
@[inherit_doc Area] abbrev Root : ℕ := 1
@[inherit_doc Area] abbrev Box : ℕ := 2
@[inherit_doc Area] abbrev Len : ℕ := 3
@[inherit_doc Area] abbrev Star : ℕ := 4
@[inherit_doc Area] abbrev Saved : ℕ := 5
@[inherit_doc Area] abbrev Digit : ℕ := 6
@[inherit_doc Area] abbrev Sum : ℕ := 7
@[inherit_doc Area] abbrev Val : ℕ := 8

end SumTen

open SumTen in
/-- One round: write the digit at the position of the star, look the string up, and add. -/
def sumTenRound : Stmt :=
  .store (v Box +' v Star) (v Digit) ;;
  .call Proc.lookup [v Area, v Root, v Box, v Len] Val ;;
  .set Sum (v Sum +' v Val)

open SumTen in
/-- sumTen(area, root, box, len, star): the sum of the values of the ten strings; the digit at the
position of the star is put back at the end. -/
def sumTenBody : Stmt :=
  .set Saved (M (v Box +' v Star)) ;;
  .set Sum (k 0) ;;
  Stmt.for Digit (k 10) sumTenRound ;;
  .store (v Box +' v Star) (v Saved) ;;
  .set Result (v Sum)

/-- A string with one digit replaced, in the memory. -/
private theorem segN_set {μ μ' : ℕ → ℤ} {a p : ℕ} {l : List ℕ} (h : SegN μ a l)
    (hp : p < l.length) (x : ℕ) (hx : μ' (a + p) = x) (ho : ∀ b, b ≠ a + p → μ' b = μ b) :
    SegN μ' a (l.set p x) := by
  intro i hi
  have hi' : i < l.length := by simpa using hi
  by_cases hip : i = p
  · subst hip
    simp [hx]
  · rw [ho _ (by omega), SegN.getElem h hi']
    simp [List.getElem_set_of_ne (Ne.symm hip)]

namespace SumTen

/-- Before round j: the sum of the first j of the ten values has been formed, and the memory differs
from μ at the position of the star only. -/
def Inv (x : SumTenArgs) (saved : ℕ) (μ : ℕ → ℤ) (j : ℕ) (σ : State) : Prop :=
  ∃ (val : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [x.tr, x.root, x.box, x.l.length, x.p, saved, j, (x.values.take j).sum, val], μ'⟩ ∧
      SameOn (· ≠ x.box + x.p) μ μ'

/-- The time of a round. -/
def tRound (L : ℕ) : ℕ := tLookup L + 15

/-- One round adds the value of the string with the digit j.  The conclusion has the form that the
rule for counting loops asks for: the loop itself then raises the digit. -/
private theorem round_spec {lim : Limits} {P : Program} {d : ℕ} (hLookup : LookupSpec lim P)
    (hs : Std lim) {x : SumTenArgs} {saved j : ℕ} {val : ℤ} {μ μ' : ℕ → ℤ}
    (C : SumTenPre lim μ x) (hdep : d + 1 ≤ lim.depth) (hj : j < 10)
    (hsame : SameOn (· ≠ x.box + x.p) μ μ') :
    Ends lim P d sumTenRound
      ⟨frame [x.tr, x.root, x.box, x.l.length, x.p, saved, j, (x.values.take j).sum, val], μ'⟩
      (tRound x.l.length) fun σ' => σ'.loc Digit = j ∧
        Inv x saved μ (j + 1) { σ' with loc := Function.update σ'.loc Digit ((j : ℤ) + 1) } := by
  have hp := C.star
  have hboxB := C.box_in
  light_facts C hs
  have hsum := C.sums (j + 1) (by omega)
  unfold tRound
  -- mem[box + star] := digit
  light_store (x.box + x.p) j
  have hsame₁ : SameOn (· ≠ x.box + x.p) μ (Function.update μ' (x.box + x.p) j) :=
    hsame.write (by simp) _
  have hdigits : ∀ d ∈ x.l.set x.p j, d < 11 := fun d hd => by
    rcases List.mem_or_eq_of_mem_set hd with h | h
    · exact C.digits d h
    · omega
  -- val := lookup(area, root, box, len)
  light_call (hLookup x.tr x.root x.box x.l.length x.T (x.l.set x.p j) _
    C.area.keep
    (segN_set C.seg hp j (Function.update_self _ _ _) hsame₁) (by simp) hdigits (C.walk j hj)
    C.area_in hboxB _ (by omega)) with _ _ ⟨rfl, rfl⟩
  have hnext : (x.values.take (j + 1)).sum
      = (x.values.take j).sum + trieLookup x.T x.root (x.l.set x.p j) :=
    List.sum_take_map_range_succ (fun d => trieLookup x.T x.root (x.l.set x.p d)) hj
  rw [hnext] at hsum
  -- sum := sum + val
  exact Ends.setTo _ ⟨by simp, _, _, by rw [update_frame_setLocal, hnext]; rfl, hsame₁⟩
    ⟨by simpa using hsum, rfl⟩

end SumTen

open SumTen in
/-- **sumTen** returns the sum of the values of the ten strings, and leaves the memory as it
was. -/
theorem sumTen_spec {lim : Limits} {P : Program} (hP : P[Proc.sumTen]? = some sumTenBody)
    (hLookup : LookupSpec lim P) (hs : Std lim) : SumTenSpec lim P := by
  intro x μ pre d hdep
  refine .of_body hP ?_
  rw [SumTenArgs.vals, ← pre.len]
  have hp := pre.star
  light_facts hs pre
  have hsaved : μ (x.box + x.p) = (x.l[x.p] : ℕ) := pre.seg.getElem hp
  unfold tSumTen
  -- saved := mem[box + star]; sum := 0
  light_set (x.l[x.p] : ℕ) using hsaved
  light_set (0 : ℕ)
  -- for digit < 10
  refine Ends.next _ (Ends.for (Inv x x.l[x.p] μ) 10 (tRound x.l.length) ?start ?round ?done ?bound
    (hT := le_rfl)) (by simp [tRound]; omega)
  case start => exact ⟨0, μ, by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl, .refl⟩
  case bound =>
    rintro j _ - - ⟨val, μ', rfl, -⟩
    simp
    omega
  case round =>
    rintro j _ hj - ⟨val, μ', rfl, hsame⟩
    exact round_spec hLookup hs pre hdep hj hsame
  case done =>
    rintro _ - ⟨val, μ', rfl, hsame⟩
    simp only [tRound]
    -- mem[box + star] := saved
    light_store (x.box + x.p) (x.l[x.p] : ℕ)
    -- return sum
    refine Ends.setTo _ ⟨by rw [List.take_of_length_le (by simp [tenValues])]; rfl,
      funext fun b => ?_⟩ ⟨by simp, rfl⟩
    dsimp only
    by_cases hb : b = x.box + x.p
    · rw [hb, Function.update_self, hsaved]
    · rw [Function.update_of_ne hb, hsame b hb]

end Light.Sec4

end
end

section

/-!
# The trie of one tile

Lemma 29: "Given the two encodings of a tile, we can compute the values of all these boxes, and
store them in the trie for that tile". Its proof: "We compute the values of the boxes in increasing
order of their number of stars." The routine takes a root for the trie of the tile and writes it
into the table of roots (Tile.Mem.newRoot). Then, for e = 0, …, m - t, it puts the boxes with e
stars into the trie (tileRound); for e ≥ 1 their values are sums of values looked up in the trie.
The invariant Tile.Inv says what the memory holds before the boxes with e stars; Tile.round takes it
from e to e + 1, and tile_spec is the root and the loop.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The program -/

namespace Tile

/-- The local variables of tile: the arguments aA, aB, ra, tr, fp, cur, box, L, mt; the number e of
stars, the root of the trie of the tile, and a local for a result that is not used. -/
abbrev EncA : ℕ := 0
@[inherit_doc EncA] abbrev EncB : ℕ := 1
@[inherit_doc EncA] abbrev RootCell : ℕ := 2
@[inherit_doc EncA] abbrev Tries : ℕ := 3
@[inherit_doc EncA] abbrev Free : ℕ := 4
@[inherit_doc EncA] abbrev Cur : ℕ := 5
@[inherit_doc EncA] abbrev Box : ℕ := 6
@[inherit_doc EncA] abbrev Levels : ℕ := 7
@[inherit_doc EncA] abbrev Last : ℕ := 8
@[inherit_doc EncA] abbrev Stars : ℕ := 9
@[inherit_doc EncA] abbrev Root : ℕ := 10
@[inherit_doc EncA] abbrev Void : ℕ := 11

end Tile

open Tile in
/-- The boxes with e stars go into the trie; on to the next number of stars. -/
def tileRound : Stmt :=
  .call Proc.fillList [v Stars, v Root, v EncA, v EncB, v Tries, v Free, v Cur, v Box, v Levels,
    v Last] Void ;;
  .set Stars (v Stars +' k 1)

open Tile in
/-- tile(aA, aB, ra, tr, fp, cur, box, L, mt): a root for the trie of the tile, noted in the cell
ra; then the boxes with 0, 1, …, mt stars. The number of stars starts at 0, as all locals that are
not arguments. -/
def tileBody : Stmt :=
  .call Proc.newRoot [v Tries, v Free] Root ;;
  .store (v RootCell) (v Root) ;;
  .while (v Stars ≤' v Last) tileRound

namespace Tile

/-! ## The pure side -/

/-- Behind the root and the boxes with fewer than e stars there is room for the boxes with e
stars. -/
theorem room (a b : List ℤ) (L m t root : ℕ) (T : List ℤ) {e : ℕ} (he : e ≤ m - t) :
    (fillUpTo a b L m t root e (trieNew T)).length + 11 * L * (starBoxes L m t e).length
      ≤ T.length + 11 * (1 + L * (boxes L m t).card) := by
  have hused := length_fillUpTo_le_sum a b L m t root e (trieNew T)
  rw [length_trieNew] at hused
  have hlists := List.sum_map_range_mono (fun e => (starBoxes L m t e).length)
    (show e + 1 ≤ m - t + 1 by omega)
  rw [sum_length_starBoxes, List.range_succ, List.map_append, List.sum_append] at hlists
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hlists
  have hmul := Nat.mul_le_mul_left (11 * L) hlists
  rw [Nat.mul_add] at hmul
  have hsplit : 11 * (1 + L * (boxes L m t).card) = 11 + 11 * L * (boxes L m t).card := by ring
  omega

/-- The time: the sum over the rounds, each with the test of the loop (6 steps). -/
theorem time_le (L m t n : ℕ) :
    ∑ i ∈ Finset.range n, (6 + (tFillList L (starBoxes L m t i).length + 30))
      ≤ ((List.range n).map fun e => tFillList L (starBoxes L m t e).length + 60).sum := by
  rw [List.sum_map_range]
  exact Finset.sum_le_sum fun _ _ => by omega

/-! ## The memory during the loop -/

variable {lim : Limits} {P : Program} {d : ℕ} {μ μ₁ μ₂ : ℕ → ℤ} {x : TileArgs} {e : ℕ} {σ : State}
  {T T' : List ℤ}

/-- What the memory μ' holds during the loop: the trie array T, the roots, with that of the tile
behind the older ones, and the two encodings; the cells that the routine does not own are as in
μ. -/
structure Mem (μ μ' : ℕ → ℤ) (x : TileArgs) (T : List ℤ) : Prop where
  trie : TrieMem μ' x.tr x.cap x.fp T
  roots : SegN μ' x.aR (x.s.roots ++ [x.s.cells.length])
  segA : Seg μ' x.aA (arrT x.encA)
  segB : Seg μ' x.aB (arrT x.encB)
  same : SameOn x.Kept μ μ'

/-- After the root of the tile has been taken and written behind the older roots. -/
theorem Mem.newRoot (C : TilePre lim μ x) (hs : SameOutsideTrie μ μ₁ x.tr x.cap x.fp)
    (ht : TrieMem μ₁ x.tr x.cap x.fp T) :
    Mem μ (Function.update μ₁ (x.aR + x.s.roots.length) (x.s.cells.length : ℤ)) x T := by
  have hcells : x.cells = x.s.roots.length + 1 := rfl
  have hlenA := length_arrT x.encA
  have hlenB := length_arrT x.encB
  have hlayout := C.ctx.layout
  have hroots := C.rootsPlace
  exact
    { trie := ht.keep
      roots := SegN.snoc C.roots.keep _
      segA := C.segA.keep
      segB := C.segB.keep
      same := by light_keep }

/-- After the boxes with some number of stars have been put into the trie. -/
theorem Mem.fill (C : TilePre lim μ x) (h : Mem μ μ₁ x T)
    (hs : SameOutsideTile μ₁ μ₂ x.L x.tr x.cap x.fp x.cur x.box)
    (ht : TrieMem μ₂ x.tr x.cap x.fp T') : Mem μ μ₂ x T' := by
  have hcells : x.cells = x.s.roots.length + 1 := rfl
  have hlenA := length_arrT x.encA
  have hlenB := length_arrT x.encB
  have hlayout := C.ctx.layout
  have hroots := C.rootsPlace
  have hsame := h.same
  exact { trie := ht, roots := h.roots.keep, segA := h.segA.keep, segB := h.segB.keep
          same := by light_keep }

/-! ## The invariant and one round -/

/-- The trie array once the root of the tile has been taken and the boxes with fewer than e stars
are in the trie. -/
def trieAt (x : TileArgs) (e : ℕ) : List ℤ :=
  fillUpTo (arrT x.encA) (arrT x.encB) x.L x.m x.t x.s.cells.length e (trieNew x.s.cells)

/-- The arguments of the call of fillList for the boxes with e stars. -/
def fillArgs (x : TileArgs) (e : ℕ) : FillListArgs :=
  { x with e := e, tile := x.s.roots.length, roots := x.s.new.root, T := trieAt x e }

/-- The state before the boxes with e stars: the root is in its local and in its cell, and the trie
holds the boxes with fewer stars. -/
def Inv (μ : ℕ → ℤ) (x : TileArgs) (e : ℕ) (σ : State) : Prop :=
  ∃ (void : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [x.aA, x.aB, (x.aR + x.s.roots.length : ℕ), x.tr, x.fp, x.cur, x.box, x.L,
      (x.m - x.t : ℕ), e, x.s.cells.length, void], μ'⟩ ∧
    Mem μ μ' x (trieAt x e)

/-- One round puts the boxes with e stars into the trie. -/
theorem round (hFill : FillListSpec lim P) (C : TilePre lim μ x) (hd : d + 3 ≤ lim.depth)
    (he : e ≤ x.m - x.t) (h : Inv μ x e σ) :
    Ends lim P d tileRound σ (tFillList x.L (starBoxes x.L x.m x.t e).length + 30)
      (Inv μ x (e + 1)) := by
  obtain ⟨void, μ₁, rfl, hM⟩ := h
  have hlayout := C.ctx.layout
  light_facts C.ctx C.ctx.std
  -- the trie of the tile has the number s.roots.length, and its root is the last one
  have hroot := x.s.root_new
  have hfill := hFill (fillArgs x e) μ₁
    { ctx := C.ctx, stars_le := he, root_ne := hroot.trans_ne C.rep.length_pos.ne'
      rep := fillUpTo_rep (arrT x.encA) (arrT x.encB) x.m x.t x.s C.rep e
      trie := hM.trie, segA := hM.segA, segB := hM.segB
      room := (room (arrT x.encA) (arrT x.encB) x.L x.m x.t x.s.cells.length x.s.cells he).trans
        C.room }
  simp only [fillArgs, FillListArgs.vals, FillListArgs.root, FillListArgs.boxes, hroot] at hfill
  -- fillList(e, root, …)
  light_call (hfill _ (by omega)) with void' μ₂ ⟨htrie, same⟩
  -- e := e + 1
  light_set (e + 1 : ℕ)
  exact ⟨void', μ₂, rfl, hM.fill C same htrie⟩

end Tile

open Tile in
/-- **tile** meets its specification. -/
theorem tile_spec {lim : Limits} {P : Program} (hP : P[Proc.tile]? = some tileBody)
    (hNew : NewRootSpec lim P) (hFill : FillListSpec lim P) : TileSpec lim P := by
  intro x μ C
  refine fun d hd => ⟨tileBody, hP, ?_⟩
  have hlayout := C.ctx.layout
  light_facts C C.ctx C.ctx.std
  have hcells : x.cells = x.s.roots.length + 1 := rfl
  have hroom := C.room
  unfold tTile
  -- root := newRoot(tr, fp)
  light_call (hNew x.tr x.cap x.fp x.s.cells μ C.trie (by omega) (by omega) (by omega) _
    (by omega)) with _ μ₁ ⟨rfl, htrie, same⟩
  -- mem[ra] := root
  light_store (x.aR + x.s.roots.length) x.s.cells.length
  -- while e ≤ mt
  refine (Ends.while (Inv μ x) (x.m - x.t + 1)
    (fun e => tFillList x.L (starBoxes x.L x.m x.t e).length + 30)
    ?start ?round ?done).mono ?time fun _ h => h
  case start => exact ⟨0, _, congrArg (State.mk · _) (frame_append_zeros _ 1).symm,
    Mem.newRoot C same htrie⟩
  case round =>
    rintro e σ he hI
    have hround := round hFill C hd (by omega) hI
    obtain ⟨void, μ', rfl, -⟩ := hI
    exact ⟨by light_side, by simp; omega, hround⟩
  case done =>
    rintro _ ⟨void, μ', rfl, hM'⟩
    exact ⟨by light_side, by simp, hM'.trie, hM'.roots, hM'.same⟩
  case time =>
    have hsum := time_le x.L x.m x.t (x.m - x.t + 1)
    -- the test of the loop and the jump cost 6 steps
    have htest : ∀ y : ℕ, 1 + (1 + 1 + 1) + 1 + 1 + y = 6 + y := fun y => by omega
    simp only [Cond.cost, Expr.cost, htest]
    light_time

end Light.Sec4

end
end

section

/-!
# The pruned encodings of all bands of one matrix

encodeBandsP is encodeBands with the pruned encoder: for each band β it calls bandArray, and then
encodeP with the budget m of nines, which leaves the encoding of the band at the leaves with at most
m nines in the T = 10^L cells from enc + β T.  The arguments are those of encodeBands.

* `encodeBandsPBody`, `encodeBandsP_proc`: the loop, for callees described by what they do here.
* `EncodeBandsPLSpec`, `EncodeBandsPRSpec`: the two entries, met by `encodeBandsPL_entry` and
  `encodeBandsPR_entry`.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program}

/-! ## Pruned segments -/

/-- A pruned segment only depends on its own cells. -/
theorem RetSeg.congr {L r : ℕ} {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : RetSeg L r μ a l)
    (he : ∀ i < l.length, μ' (a + i) = μ (a + i)) : RetSeg L r μ' a l :=
  fun i hi h9 => by rw [he i hi, h i hi h9]

/-- A pruned segment stays where it is if its cells do not change. -/
theorem RetSeg.keep {L r : ℕ} {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : RetSeg L r μ a l)
    (hs : SameOn (Inside a l.length) μ μ' := by light_keep) : RetSeg L r μ' a l :=
  h.congr fun i hi => hs _ ⟨by omega, by omega⟩

open Bands in
/-- encodeBandsP(L, m, N, D, K0, N0, S7, T, nB, side, aA, sI, sK, mask, dig3, dig4, arr, zs, tab,
p7, p10, enc): for each band, the input array is formed at arr and its encoding is written into the
T cells from enc + β T, at the leaves with at most m nines. -/
def encodeBandsPBody : Stmt :=
  .for BandNo (v NumBands) (
    .call pBandArray [v Levels, v Size, v Rows, v Cols, v NumBlocks, v Width, v Cells, v BandNo,
      v Side, v Source, v StepRow, v StepCol, v MaskTable, v Digits3, v Digits4, v Arr] Res ;;
    .call pEncodeP [v Levels, v Arr, v Enc +' v BandNo *' v Leaves, v Scratch, v Table, v Pow7,
      v Pow10, v Size] Res)

/-- The time of the loop is at most the constant cB + cE + 50 times the shape of the entries. -/
theorem encodeBandsP_time (p : Par) (cB cE : ℕ) :
    p.nB * (cB * bandArrayShape p + cE * retW p.L p.m + 50) + 6
      ≤ (cB + cE + 50) * (p.nB * (retW p.L p.m + bandArrayShape p) + 1) := by
  have hT : 1 ≤ retW p.L p.m :=
    le_trans (Nat.one_le_pow _ _ (by norm_num)) (nine_pow_le_retW p.L p.m)
  generalize retW p.L p.m = w at hT ⊢
  have hfifty : p.nB * 50 ≤ p.nB * (50 * w) := Nat.mul_le_mul_left _ (by omega)
  calc p.nB * (cB * bandArrayShape p + cE * w + 50) + 6
      = p.nB * (cB * bandArrayShape p) + p.nB * (cE * w) + p.nB * 50 + 6 := by ring
    _ ≤ p.nB * (cB * bandArrayShape p) + p.nB * (cE * w) + p.nB * (50 * w) + 6
        + (p.nB * (cB * w) + p.nB * ((cE + 50) * bandArrayShape p) + (cB + cE + 44)) := by omega
    _ = (cB + cE + 50) * (p.nB * (w + bandArrayShape p) + 1) := by ring

variable {p : Par} {x : BandsArgs} {coefs : List ℤ} {V : ℤ} {μ μ' : ℕ → ℤ}

/-- **encodeBandsP**, at the sizes of `p`, for callees described by what they do here: `HB` says
that `bandArray` leaves the list `A β` at `arr`, `HE` that `encodeP` turns it into the list `E β`
at `enc + β T`, at the leaves with at most m nines. -/
theorem encodeBandsP_proc (std : Std lim) (hP : P[pEncodeBandsP]? = some encodeBandsPBody)
    {d side aA sI sK cB cE : ℕ} {A E : ℕ → List ℤ} (pre : BandsPre lim p μ x coefs V)
    (hd : d < lim.depth) (hE : ∀ β, (E β).length = p.T)
    (HB : ∀ β < p.nB, ∀ μ' : ℕ → ℤ, Kept μ μ' x.enc →
      Meets lim P pBandArray (d + 1)
        [p.L, p.m, p.N, p.D, p.K0, p.N0, p.S7, β, side, aA, sI, sK, x.mask, x.dig3, x.dig4, x.arr]
        μ' (cB * bandArrayShape p) fun _ μ'' =>
          Seg μ'' x.arr (A β) ∧ SameOutside μ' μ'' x.arr p.S7)
    (HE : ∀ β < p.nB, ∀ μ' : ℕ → ℤ, Kept μ μ' x.enc → Seg μ' x.arr (A β) →
      Meets lim P pEncodeP (d + 1)
        [p.L, x.arr, (x.enc + β * p.T : ℕ), x.zs, x.tab, x.p7, x.p10, p.m] μ'
        (cE * retW p.L p.m) fun _ μ'' => RetSeg p.L p.m μ'' (x.enc + β * p.T) (E β) ∧
          SameOutside2 μ' μ'' (x.enc + β * p.T) (10 ^ p.L) x.zs (7 ^ p.L)) :
    Meets lim P pEncodeBandsP d (x.vals p side aA sI sK) μ
      ((cB + cE + 50) * (p.nB * (retW p.L p.m + bandArrayShape p) + 1)) fun _ μ' =>
        (∀ β < p.nB, RetSeg p.L p.m μ' (x.enc + β * p.T) (E β)) ∧
          SameOutside μ μ' x.enc (x.zs + p.S7 - x.enc) := by
  refine .of_body hP (Ends.mono
    (T := p.nB * (cB * bandArrayShape p + cE * retW p.L p.m + 50) + 6) ?_
    (encodeBandsP_time p cB cE) fun _ h => h)
  light_facts pre std
  have hT : p.T = 10 ^ p.L := rfl
  have hS7 : p.S7 = 7 ^ p.L := rfl
  have hnB : p.nB ≤ p.nB * p.T := Nat.le_mul_of_pos_right _ p.one_le_T
  refine Ends.forShape
    (fun β r μ' => ⟨frame [p.L, p.m, p.N, p.D, p.K0, p.N0, p.S7, p.T, p.nB, side, aA, sI, sK,
      x.mask, x.dig3, x.dig4, x.arr, x.zs, x.tab, x.p7, x.p10, x.enc, β, r], μ'⟩)
    (fun β μ' => (∀ β' < β, RetSeg p.L p.m μ' (x.enc + β' * p.T) (E β')) ∧
      SameOutside μ μ' x.enc (x.zs + p.S7 - x.enc))
    p.nB (cB * bandArrayShape p + cE * retW p.L p.m + 42) 0
    ⟨fun β' h => absurd h (by omega), .refl⟩
    ?round (fun _ _ h => h) (by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl)
  rintro β r μ' hβ ⟨hdone, same⟩
  have hβT : β * p.T + p.T ≤ p.nB * p.T := Nat.mul_add_le_mul hβ le_rfl
  light_call (HB β hβ μ' (by light_keep)) with r₁ μ₁ ⟨hA, same₁⟩
  light_call (HE β hβ μ₁ (by light_keep) hA) with r₂ μ₂ ⟨hEβ, same₂⟩
  refine ⟨r₂, μ₂, rfl, fun β' hβ' => ?_, by light_keep⟩
  rcases Nat.lt_or_ge β' β with h | h
  · have hβ'T : β' * p.T + p.T ≤ β * p.T := Nat.mul_add_le_mul h le_rfl
    have hlen := hE β'
    exact (hdone β' h).keep
  · obtain rfl : β' = β := by omega
    exact hEβ

/-! ## The two entries -/

/-- encodeBandsP for the row bands of X: side = 0, the coefficients φ at tab. -/
def EncodeBandsPLSpec (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (p : Par) (hmL : p.m ≤ p.L) (x : BandsArgs) (aX : ℕ) (μ : ℕ → ℤ)
    (X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ) (V : ℤ),
    BandsPre lim p μ x Spec.phiFlat V → MatAt μ aX X → aX + p.N * p.D ≤ x.enc →
    (∀ i j, |X i j| ≤ V) →
    ∀ d, d + (p.L + 2) ≤ lim.depth → Meets lim P pEncodeBandsP d (x.vals p 0 aX p.D 1) μ
      (c * (p.nB * (retW p.L p.m + bandArrayShape p) + 1)) fun _ μ' =>
        (∀ β < p.nB, RetSeg p.L p.m μ' (x.enc + β * p.T)
          (Spec.arrT (encodingL (bandArrayL (Spec.stdLayout hmL) X β)))) ∧
          SameOutside μ μ' x.enc (x.zs + p.S7 - x.enc)

/-- **encodeBandsP** meets this entry, with every constant from cB + cE + 50 on. -/
theorem encodeBandsPL_entry (std : Std lim) (hP : P[pEncodeBandsP]? = some encodeBandsPBody)
    {cB cE c : ℕ} (hB : BandArrayLSpec lim P cB) (hE : EncodePLSpec lim P cE)
    (hc : cB + cE + 50 ≤ c) : EncodeBandsPLSpec lim P c := by
  intro p hmL x aX μ X V pre hM hMle hV d hd
  light_facts pre
  refine .mono_const ?_ hc
  refine encodeBandsP_proc std hP pre (by omega) (fun β => Spec.length_arrT _)
    (A := fun β => Spec.arrL (bandArrayL (Spec.stdLayout hmL) X β))
    (fun β hβ μ' hlow => ?_) fun β hβ μ' hlow hA => ?_
  · simpa using hB p hmL β aX x.mask x.dig3 x.dig4 x.arr μ' X (by omega)
      (hM.congr_below hlow hMle) (by omega) ((pre.tables.congr_below hlow).mono (by omega)) hβ
      _ (by omega)
  · exact hE p.L p.L x.arr (x.enc + β * p.T) x.zs x.tab x.p7 x.p10 p.m μ' _ V
      (pre.encodePlaces hβ hlow)
      (pre.coef.congr fun i hi => hlow _ (by
        have := Spec.length_phiFlat
        omega))
      hA (abs_bandArrayL_le (Spec.stdLayout hmL) pre.V_nonneg hV β) pre.word _ (by omega)

/-- encodeBandsP for the column bands of Y: side = 1, the coefficients ψ at tab. -/
def EncodeBandsPRSpec (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (p : Par) (hmL : p.m ≤ p.L) (x : BandsArgs) (aY : ℕ) (μ : ℕ → ℤ)
    (Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ) (V : ℤ),
    BandsPre lim p μ x Spec.psiFlat V → MatAt μ aY Y → aY + p.D * p.N ≤ x.enc →
    (∀ i j, |Y i j| ≤ V) →
    ∀ d, d + (p.L + 2) ≤ lim.depth → Meets lim P pEncodeBandsP d (x.vals p 1 aY 1 p.N) μ
      (c * (p.nB * (retW p.L p.m + bandArrayShape p) + 1)) fun _ μ' =>
        (∀ β < p.nB, RetSeg p.L p.m μ' (x.enc + β * p.T)
          (Spec.arrT (encodingR (bandArrayR (Spec.stdLayout hmL) Y β)))) ∧
          SameOutside μ μ' x.enc (x.zs + p.S7 - x.enc)

/-- **encodeBandsP** meets this entry, with every constant from cB + cE + 50 on. -/
theorem encodeBandsPR_entry (std : Std lim) (hP : P[pEncodeBandsP]? = some encodeBandsPBody)
    {cB cE c : ℕ} (hB : BandArrayRSpec lim P cB) (hE : EncodePRSpec lim P cE)
    (hc : cB + cE + 50 ≤ c) : EncodeBandsPRSpec lim P c := by
  intro p hmL x aY μ Y V pre hM hMle hV d hd
  light_facts pre
  refine .mono_const ?_ hc
  refine encodeBandsP_proc std hP pre (by omega) (fun β => Spec.length_arrT _)
    (A := fun β => Spec.arrR (bandArrayR (Spec.stdLayout hmL) Y β))
    (fun β hβ μ' hlow => ?_) fun β hβ μ' hlow hA => ?_
  · simpa using hB p hmL β aY x.mask x.dig3 x.dig4 x.arr μ' Y (by omega)
      (hM.congr_below hlow hMle) (by omega) ((pre.tables.congr_below hlow).mono (by omega)) hβ
      _ (by omega)
  · exact hE p.L p.L x.arr (x.enc + β * p.T) x.zs x.tab x.p7 x.p10 p.m μ' _ V
      (pre.encodePlaces hβ hlow)
      (pre.coef.congr fun i hi => hlow _ (by
        have := Spec.length_psiFlat
        omega))
      hA (abs_bandArrayR_le (Spec.stdLayout hmL) pre.V_nonneg hV β) pre.word _ (by omega)

end Light.Sec2

end
end

section

/-!
# The shared stage with pruned encodings

sharedP(L, m, N, D, aX, aY, b0) is shared, except that both calls of encodeBands go to encodeBandsP:
the encodings of the bands are computed only at the leaves with at most m nines.  The first two
parts (sharedA, sharedB) and the directory are those of shared; their lemmas are restated here for
the callees of sharedP (`SharedCalleesP`), and the third part (sharedCP) is proved as sharedC is.
sharedP_entry: if every callee meets its entry with the constant c, then sharedP meets `SharedSpecP`
with the constant 12 c + 600.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program}

open Shared

/-- The entries of the routines that the shared stage with pruned encodings calls. -/
structure SharedCalleesP (lim : Limits) (P : Program) (c : ℕ) : Prop where
  pow : PowSpec lim P c
  binom : BinomSpec lim P c
  sqrt : SqrtSpec lim P c
  coef : CoefSpec lim P c
  subsets : SubsetsSpec lim P c
  counters : CountersSpec lim P c
  digits : DigitsSpec lim P c
  bandsL : EncodeBandsPLSpec lim P c
  bandsR : EncodeBandsPRSpec lim P c

/-- The entry of pow, for a table of the powers b^0, …, b^L of a base b ≤ 10. -/
theorem SharedCalleesP.powTable {c : ℕ} (C : SharedCalleesP lim P c) {p : Par}
    (h10 : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word) (b dst : ℕ) (μ : ℕ → ℤ)
    (one_le : 1 ≤ b := by omega) (le_ten : b ≤ 10 := by omega) (dst_pos : 1 ≤ dst := by omega)
    (dst_le : dst + (p.L + 1) ≤ lim.space := by omega) :
    ∀ d, d ≤ lim.depth → Meets lim P pPow d [b, p.L, dst] μ (c * (p.L + 1)) fun _ μ' =>
      Seg μ' dst (powList b (p.L + 1)) ∧ SameOutside μ μ' dst (p.L + 1) :=
  C.pow b p.L dst μ dst_pos dst_le one_le
    (le_trans (by exact_mod_cast Nat.pow_le_pow_left le_ten _) h10)

/-- **The first part of shared.** -/
theorem sharedAP_spec (std : Std lim) {c : ℕ} (C : SharedCalleesP lim P c) {d : ℕ} {p : Par}
    (hmL : p.m ≤ p.L) {aX aY b0 : ℕ} (hd : d + (p.L + 3) ≤ lim.depth)
    (hsp : p.sharedEnd b0 ≤ lim.space) (h10 : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word)
    (μ : ℕ → ℤ) :
    Ends lim P d sharedA ⟨frame (sharedLoc0 p aX aY b0), μ⟩ (sharedTimeA c p) fun σ' =>
      (∃ r, σ'.loc = frame (sharedLocA p aX aY b0 r)) ∧ SharedA p b0 μ σ'.mem := by
  have hw := std.space_le
  have h100 := std.const_le
  have hplaces := p.places b0
  have hsizes := p.sizes hmL
  have hTw := Par.ten_T_le h10
  unfold sharedA sharedTimeA sharedLoc0
  -- the addresses of the first eight areas
  light_set (p.aP3 b0 : ℕ)
  light_set (p.aP4 b0 : ℕ)
  light_set (p.aP7 b0 : ℕ)
  light_set (p.aP10 b0 : ℕ)
  light_set (p.aPAS b0 : ℕ)
  light_set (p.aPHI b0 : ℕ)
  light_set (p.aPSI b0 : ℕ)
  light_set (p.aMASK b0 : ℕ)
  -- the powers of 3, 4, 7 and 10
  light_call (C.powTable h10 3 (p.aP3 b0) μ) with rP3 μP3 ⟨sP3, fP3⟩
  light_call (C.powTable h10 4 (p.aP4 b0) μP3) with rP4 μP4 ⟨sP4, fP4⟩
  light_call (C.powTable h10 7 (p.aP7 b0) μP4) with rP7 μP7 ⟨sP7, fP7⟩
  light_call (C.powTable h10 10 (p.aP10 b0) μP7) with rP10 μP10 ⟨sP10, fP10⟩
  have hA := SharedA.of_calls sP3 fP3 sP4 fP4 sP7 fP7 sP10 fP10
  -- L - m, and then N₀ = 3^{L-m}, 10^L and 7^L from the tables
  have read : ∀ {b a i : ℕ}, Seg μP10 a (powList b (p.L + 1)) → i ≤ p.L →
      μP10 (a + i) = (b ^ i : ℕ) :=
    fun h hi => by rw [h.get (by rw [length_powList]; omega), getElem_powList]
  have hN0 : μP10 (p.aP3 b0 + p.Lo) = (p.N0 : ℕ) := read hA.p3 (by omega)
  have hT : μP10 (p.aP10 b0 + p.L) = (p.T : ℕ) := read hA.p10 le_rfl
  have hS7 : μP10 (p.aP7 b0 + p.L) = (p.S7 : ℕ) := read hA.p7 le_rfl
  light_set (p.Lo : ℕ)
  light_set (p.N0 : ℕ) using hN0
  light_set (p.T : ℕ) using hT
  light_set (p.S7 : ℕ) using hS7
  exact ⟨⟨rP10, rfl⟩, hA⟩


/-- **The second part of shared.** -/
theorem sharedBP_spec (std : Std lim) {c : ℕ} (C : SharedCalleesP lim P c) {d : ℕ} {p : Par}
    (hmL : p.m ≤ p.L) {aX aY b0 : ℕ} (hd : d + (p.L + 3) ≤ lim.depth)
    (hsp : p.sharedEnd b0 ≤ lim.space) (h10 : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word)
    (μ : ℕ → ℤ) (r0 : ℤ) :
    Ends lim P d sharedB ⟨frame (sharedLocA p aX aY b0 r0), μ⟩ (sharedTimeB c p) fun σ' =>
      (∃ r, σ'.loc = frame (sharedLocB p aX aY b0 r)) ∧ SharedB p b0 μ σ'.mem := by
  have hw := std.space_le
  have h100 := std.const_le
  have hplaces := p.places b0
  have hsizes := p.sizes hmL
  have eKK : p.KK = p.K0 * p.K0 := rfl
  have hTw := Par.ten_T_le h10
  unfold sharedB sharedTimeB sharedLocA
  -- K := binom(L, m)
  light_call (C.binom p.L p.m (p.aPAS b0) μ (by omega) hmL
    (le_trans (by exact_mod_cast p.two_pow_le_T) (by omega : (p.T : ℤ) ≤ lim.word)))
    with r μPas ⟨hr, fPas⟩
  obtain rfl : r = (p.K : ℕ) := hr
  -- K₀ := ⌊√K⌋ and K₀²
  light_call (C.sqrt p.K μPas (by push_cast; omega)) with r μPas' ⟨hr, hμ⟩
  obtain rfl : r = (p.K0 : ℕ) := hr
  obtain rfl : μPas = μPas' := hμ.symm
  light_set (p.KK : ℕ)
  -- the coefficients and the table of subsets
  light_call (C.coef (p.aPHI b0) μPas (by omega)) with rPhi μPhi ⟨sphi, spsi, fPhi⟩
  light_call (C.subsets p.L p.m p.KK (p.aMASK b0) μPhi (by omega) hmL p.KK_le_K
    (by push_cast; omega)) with rMask μMask ⟨smask, fMask⟩
  -- band and block of every row
  light_set (p.aBAND b0 : ℕ)
  light_set (p.aBLOCK b0 : ℕ)
  light_set (p.aDIG3 b0 : ℕ)
  light_call (C.counters p.N p.K0 p.N0 (p.aBAND b0) μMask (by omega) (by omega)
    (by omega) (by push_cast; omega)) with rBand μBand ⟨sband, fBand⟩
  -- the digits of every row and of every column
  light_call (C.digits p.N 3 p.Lo (p.aDIG3 b0) μBand (by omega) (by norm_num)
    (by push_cast; omega) (by omega)) with rDig3 μDig3 ⟨sdig3, fDig3⟩
  light_set (p.aDIG4 b0 : ℕ)
  light_call (C.digits p.D 4 p.m (p.aDIG4 b0) μDig3 (by omega) (by norm_num)
    (by push_cast; omega) (by omega)) with rDig4 μDig4 ⟨sdig4, fDig4⟩
  light_set (p.aENCA b0 : ℕ)
  exact ⟨⟨rDig4, rfl⟩,
    .of_calls fPas sphi spsi fPhi smask fMask sband fBand sdig3 fDig3 sdig4 fDig4⟩


/-- The third part of sharedP: as sharedC, with the pruned encodings of all bands. -/
def sharedCP : Stmt :=
  sharedBands ;;
  .set AdrEncB (v AdrEncA +' v Bands *' v Leaves) ;;
  .set AdrArr (v AdrEncB +' v Bands *' v Leaves) ;;
  .set AdrZs (v AdrArr +' v Strings) ;;
  .set AdrEnd (v AdrZs +' v Strings) ;;
  .call pEncodeBandsP [v Levels, v Inner, v Rows, v Cols, v Root, v BlockRows, v Strings, v Leaves,
    v Bands, k 0, v AdrX, v Cols, k 1, v AdrMask, v AdrDig3, v AdrDig4, v AdrArr, v AdrZs, v AdrPhi,
    v AdrP7, v AdrP10, v AdrEncA] Void ;;
  .call pEncodeBandsP [v Levels, v Inner, v Rows, v Cols, v Root, v BlockRows, v Strings, v Leaves,
    v Bands, k 1, v AdrY, k 1, v Rows, v AdrMask, v AdrDig3, v AdrDig4, v AdrArr, v AdrZs, v AdrPsi,
    v AdrP7, v AdrP10, v AdrEncB] Void ;;
  storeLocals 0 [Levels, Inner, Rows, Cols, Outer, BlockRows, Subsets, Root, Table, Bands, Leaves,
    Strings, AdrX, AdrY, AdrP3, AdrP4, AdrP7, AdrP10, AdrPas, AdrPhi, AdrPsi, AdrMask, AdrBand,
    AdrBlock, AdrDig3, AdrDig4, AdrEncA, AdrEncB, AdrArr, AdrZs, AdrEnd]

/-- sharedP(L, m, N, D, aX, aY, b0). -/
def sharedPBody : Stmt := sharedA ;; sharedB ;; sharedCP

/-- The time of the third part of sharedP. -/
def sharedTimeCP (c : ℕ) (p : Par) : ℕ :=
  2 * (c * (p.nB * (retW p.L p.m + bandArrayShape p) + 1)) + 236

/-- What the two calls of encodeBandsP and the stores of the directory leave in the memory. -/
theorem SharedReadyP.of_calls {p : Par} (hmL : p.m ≤ p.L) {aX aY b0 : ℕ}
    {X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ}
    {Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ} {μ μEncA μEncB μDir : ℕ → ℤ}
    (tb : SharedTables p b0 μ)
    (sA : ∀ β < p.nB, RetSeg p.L p.m μEncA (p.aENCA b0 + β * p.T)
      (Spec.arrT (encodingL (bandArrayL (Spec.stdLayout hmL) X β))))
    (fEncA : SameOutside μ μEncA (p.aENCA b0) (p.sharedEnd b0 - p.aENCA b0))
    (sB : ∀ β < p.nB, RetSeg p.L p.m μEncB (p.aENCB b0 + β * p.T)
      (Spec.arrT (encodingR (bandArrayR (Spec.stdLayout hmL) Y β))))
    (fEncB : SameOutside μEncA μEncB (p.aENCB b0) (p.sharedEnd b0 - p.aENCB b0))
    (sdir : SegN μDir b0 (dirList p aX aY b0)) (fDir : SameOutside μEncB μDir b0 31) :
    SharedReadyP p hmL aX aY b0 X Y μDir ∧ SameOutside μ μDir b0 (p.sharedEnd b0 - b0) := by
  have hplaces := p.places b0
  have above : ∀ x, p.aP3 b0 ≤ x → μDir x = μEncB x := fun x hx => fDir x (Or.inr (by omega))
  have tbDir : SharedTables p b0 μDir := tb.congr fun x h1 h2 => by
    rw [above x h1, fEncB x (Or.inl (by omega)), fEncA x (Or.inl h2)]
  refine ⟨{ tbDir with
    dir := sdir
    encA := fun β hβ => (sA β hβ).congr fun i hi => ?_
    encB := fun β hβ => (sB β hβ).congr fun i hi => above _ (by omega) }, fun x hx => ?_⟩
  · rw [Spec.length_arrT] at hi
    have := Nat.mul_add_lt_mul hβ (show i < p.T from hi)
    rw [above _ (by omega), fEncB _ (Or.inl (by omega))]
  · show μDir x = μ x
    rw [fDir x (by omega), fEncB x (by omega), fEncA x (by omega)]

/-- **The third part of sharedP.** -/
theorem sharedCP_spec (std : Std lim) {c : ℕ} (C : SharedCalleesP lim P c) {d : ℕ} {p : Par}
    (hmL : p.m ≤ p.L) {aX aY b0 : ℕ} (hd : d + (p.L + 3) ≤ lim.depth)
    (hsp : p.sharedEnd b0 ≤ lim.space) (h10 : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word)
    (μ : ℕ → ℤ) (r0 : ℤ) {X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ}
    {Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ} {V : ℤ} (hX : MatAt μ aX X)
    (hY : MatAt μ aY Y) (hXle : aX + p.N * p.D ≤ b0) (hYle : aY + p.D * p.N ≤ b0) (hV0 : 0 ≤ V)
    (hVX : ∀ i j, |X i j| ≤ V) (hVY : ∀ i j, |Y i j| ≤ V) (hVB : 7 ^ (p.L + 1) * V ≤ lim.word)
    (tb : SharedTables p b0 μ) :
    Ends lim P d sharedCP ⟨frame (sharedLocB p aX aY b0 r0), μ⟩ (sharedTimeCP c p) fun σ' =>
      SharedReadyP p hmL aX aY b0 X Y σ'.mem ∧ SameOutside μ σ'.mem b0 (p.sharedEnd b0 - b0) := by
  have hw := std.space_le
  have h100 := std.const_le
  have hplaces := p.places b0
  have hsizes := p.sizes hmL
  have hTw := Par.ten_T_le h10
  unfold sharedCP sharedTimeCP
  -- the number of bands
  refine Ends.next 13 ((sharedBands_spec std hmL hsp μ r0 tb).mono le_rfl ?_)
  rintro _ rfl
  unfold sharedLocB
  -- the last four addresses
  light_set (p.aENCB b0 : ℕ)
  light_set (p.aARR b0 : ℕ)
  light_set (p.aZS b0 : ℕ)
  light_set (p.sharedEnd b0 : ℕ)
  -- the pruned encodings of the row bands of X
  have preA : BandsPre lim p μ (p.bandsArgs b0 (p.aPHI b0) (p.aENCA b0)) Spec.phiFlat V :=
    tb.bandsPre hsp hV0 hVB tb.phi (coef_le := by omega) (le_enc := le_rfl) (enc_le := by omega)
  light_call (C.bandsL p hmL _ aX μ X V preA hX
    (hXle.trans (show b0 ≤ p.aENCA b0 by omega)) hVX) with rEncA μEncA ⟨sA, fEncA⟩
  -- the pruned encodings of the column bands of Y
  have lowEncA : ∀ x < p.aENCA b0, μEncA x = μ x := fun x hx => fEncA x (Or.inl hx)
  have tbEncA : SharedTables p b0 μEncA := tb.congr fun x _ hx => lowEncA x hx
  have hYle' : aY + ThreeSumApsp.D p.m * p.N ≤ p.aENCA b0 := le_trans hYle (by omega)
  have preB : BandsPre lim p μEncA (p.bandsArgs b0 (p.aPSI b0) (p.aENCB b0)) Spec.psiFlat V :=
    tbEncA.bandsPre hsp hV0 hVB tbEncA.psi (coef_le := by omega) (le_enc := by omega)
      (enc_le := by omega)
  light_call (C.bandsR p hmL _ aY μEncA Y V preB (hY.congr_below lowEncA hYle')
    (hYle.trans (show b0 ≤ p.aENCB b0 by omega)) hVY) with rEncB μEncB ⟨sB, fEncB⟩
  -- the directory
  refine (storeLocals_spec hw (base := b0) _ (by simp) _ 0 μEncB (by simp; omega)).mono
    (by simp; omega) ?_
  rintro ⟨_, μDir⟩ ⟨sdir, fDir⟩
  exact SharedReadyP.of_calls hmL tb sA fEncA sB fEncB (by simpa [SegN, dirList] using sdir)
    (by simpa using fDir)

/-- The time of the shared stage with pruned encodings has the shape of its entry. -/
theorem sharedTimeP_le (c : ℕ) (p : Par) :
    sharedTimeA c p + (sharedTimeB c p + sharedTimeCP c p) ≤ (12 * c + 600) * sharedShapeP p := by
  unfold sharedTimeA sharedTimeB sharedTimeCP sharedShapeP
  have hL : p.L + 1 ≤ (p.L + 1) ^ 2 := Nat.le_self_pow (by omega) _
  have hN : p.N + 1 ≤ (p.N + 1) * (p.Lo + 1) := Nat.le_mul_of_pos_right _ (by omega)
  generalize (p.L + 1) ^ 2 = s, Nat.sqrt p.K + 1 = q, (p.KK + 1) * (p.L + 1) = u,
    (p.N + 1) * (p.Lo + 1) = w, (p.D + 1) * (p.m + 1) = x,
    p.nB * (retW p.L p.m + bandArrayShape p) = y at hL hN ⊢
  have hcL := Nat.mul_le_mul_left c hL
  have hcN := Nat.mul_le_mul_left c hN
  have hc1 := Nat.mul_le_mul_left c (show 1 ≤ s by omega)
  have hy : c * (y + 1) = c * y + c := Nat.mul_succ c y
  have hright : (12 * c + 600) * (s + q + u + w + x + y) = 12 * (c * s) + 12 * (c * q)
      + 12 * (c * u) + 12 * (c * w) + 12 * (c * x) + 12 * (c * y)
      + 600 * (s + q + u + w + x + y) := by ring
  omega

/-- **sharedP** meets its entry: if every callee meets its entry with the constant c, then sharedP
does with the constant 12 c + 600. -/
theorem sharedP_entry (std : Std lim) (hP : P[pSharedP]? = some sharedPBody) {c : ℕ}
    (C : SharedCalleesP lim P c) {c' : ℕ} (hc : 12 * c + 600 ≤ c') : SharedSpecP lim P c' := by
  intro p hmL aX aY b0 μ X Y V pre d hd
  have hplaces := p.places b0
  refine .mono_const (.of_body hP (Ends.mono ?_ (sharedTimeP_le c p) fun _ h => h)) hc
  rw [← frame_append_zeros [(p.L : ℤ), p.m, p.N, p.D, aX, aY, b0] 26]
  unfold sharedPBody
  -- the first part
  light_piece (sharedAP_spec std C hmL hd pre.space pre.ten μ) with ⟨locA, μA⟩ ⟨⟨rA, hlocA⟩, hA⟩
  obtain rfl : locA = _ := hlocA
  dsimp only at hA
  -- the second part
  light_piece (sharedBP_spec std C hmL hd pre.space pre.ten μA rA) with ⟨locB, μB⟩
    ⟨⟨rB, hlocB⟩, hB⟩
  obtain rfl : locB = _ := hlocB
  dsimp only at hB
  -- the third part
  have low : ∀ x < b0, μB x = μ x := fun x hx => by
    rw [hB.same x (Or.inl (by omega)), hA.same x (Or.inl (by omega))]
  have hVB' : 7 ^ (p.L + 1) * max V 0 ≤ lim.word := by
    rcases le_total V 0 with h | h
    · rw [max_eq_right h, mul_zero]
      exact le_trans (by norm_num) std.const_le
    · rw [max_eq_left h]
      exact pre.seven
  refine (sharedCP_spec std C hmL hd pre.space pre.ten μB rB (pre.matX.congr_below low pre.belowX)
    (pre.matY.congr_below low pre.belowY) pre.belowX pre.belowY (le_max_right V 0)
    (fun i j => (pre.absX i j).trans (le_max_left _ _))
    (fun i j => (pre.absY i j).trans (le_max_left _ _)) hVB' (.of_parts hA hB)).mono (by omega) ?_
  rintro σ' ⟨hR, hf⟩
  exact ⟨hR, fun x hx => by rw [hf x hx, hB.same x (by omega), hA.same x (by omega)]⟩

end Light.Sec2

end
end

section

/-!
# The pruned encoding, by the recursion of Section 2.4.1

The pruned encoder is `encode` with one more argument, the budget r of digits 9.  At level `L + 1`
the terms 0, …, 8 are treated as in `encode`, with the same budget for the recursive call; the term
number 9 (the term P₀ of Schönhage's identity) is treated only if `0 < r`, with the budget `r - 1`.
So the leaves whose code has more than r digits 9 are not written.  Before the term 9 the budget is
cut down to the level: a budget of more than `L` nines prunes nothing at level `L`, and so the
budget `r - 1` that is passed on is at most `L` and fits in a word.

* `encPTime L r` is the number of steps, and `encPTime_le` bounds it by `O(retW L r)`.
* `encodePTerm_spec` treats the two calls for one term, `encodeP_leaf` the level 0, `encodeP_node`
  the levels `L + 1`, and `encodeP_spec` is the induction.
-/

@[expose] public section

namespace Light.Sec2

open Finset ThreeSumApsp

namespace EncodeP

/-- The local variables of encodeP: the arguments L, src, out, scr, tab, p7, p10, r; the lengths
7^{L-1} and 10^{L-1}; the number of the term; the result of a call, which is not used. -/
abbrev Level : ℕ := 0
@[inherit_doc Level] abbrev Src : ℕ := 1
@[inherit_doc Level] abbrev Out : ℕ := 2
@[inherit_doc Level] abbrev Scr : ℕ := 3
@[inherit_doc Level] abbrev Table : ℕ := 4
@[inherit_doc Level] abbrev Pow7 : ℕ := 5
@[inherit_doc Level] abbrev Pow10 : ℕ := 6
@[inherit_doc Level] abbrev Budget : ℕ := 7
@[inherit_doc Level] abbrev Len7 : ℕ := 8
@[inherit_doc Level] abbrev Len10 : ℕ := 9
@[inherit_doc Level] abbrev TermNo : ℕ := 10
@[inherit_doc Level] abbrev Res : ℕ := 11

end EncodeP

open EncodeP

/-- The two calls for the term number TermNo, the recursive one with the budget b. -/
def encodePTerm (pS pE : ℕ) (b : Expr) : Stmt :=
  .call pS [v Src, v Scr, v Len7, v TermNo, v Table] Res ;;
  .call pE [v Level -' k 1, v Scr, v Out +' v TermNo *' v Len10, v Scr +' v Len7, v Table, v Pow7,
    v Pow10, b] Res

/-- encodeP(L, src, out, scr, tab, p7, p10, r).  The loop over the terms 0, …, 8 leaves 9 in
TermNo; the term 9 is treated only if `0 < r`, with the budget `min(r, L) - 1`.  pS and pE are the
numbers that the procedures encStep and encodeP have in the program. -/
def encodePBody (pS pE : ℕ) : Stmt :=
  .ite (v Level =' k 0)
    (.store (v Out) (M (v Src)))
    (.set Len7 (M (v Pow7 +' v Level -' k 1)) ;;
     .set Len10 (M (v Pow10 +' v Level -' k 1)) ;;
     .for TermNo (k 9) (encodePTerm pS pE (v Budget)) ;;
     .ite (k 0 <' v Budget)
       (.ite (v Level <' v Budget) (.set Budget (v Level)) .skip ;;
        encodePTerm pS pE (v Budget -' k 1))
       .skip)

/-! ## The number of steps -/

/-- The number of steps of `encodeP`: at level `L + 1`, nine times the two calls for a term with the
same budget, and if `0 < r` once more the two calls with the budget `min (r - 1) L`. -/
def encPTime : ℕ → ℕ → ℕ
  | 0, _ => 8
  | L + 1, 0 => 100 + 9 * (27 + tEncStep (7 ^ L) + encPTime L 0)
  | L + 1, r + 1 => 106 + 9 * (27 + tEncStep (7 ^ L) + encPTime L (r + 1)) +
      (27 + tEncStep (7 ^ L) + encPTime L (min r L))

/-- The time of the two calls for one term, with the budget `r` for the recursive call. -/
def tTermP (L r : ℕ) : ℕ := 27 + tEncStep (7 ^ L) + encPTime L r

/-- The number of steps at level `L + 1` with no nine allowed. -/
theorem encPTime_succ_zero (L : ℕ) : encPTime (L + 1) 0 = 100 + 9 * tTermP L 0 := rfl

/-- The number of steps at level `L + 1` with `r + 1` nines allowed. -/
theorem encPTime_succ_succ (L r : ℕ) :
    encPTime (L + 1) (r + 1) = 106 + 9 * tTermP L (r + 1) + tTermP L (min r L) := rfl

/-- The constant of the running time of `encodeP`. -/
def cEncodeP : ℕ := 1035

/-- `retW L r` grows with `r`. -/
theorem retW_le_succ (L r : ℕ) : retW L r ≤ retW L (r + 1) := by
  induction L generalizing r with
  | zero => simp [retW]
  | succ L ih =>
    cases r with
    | zero => simp only [retW]; have := ih 0; omega
    | succ r => simp only [retW]; have := ih (r + 1); have := ih r; omega

/-- `retW L r` grows with `r`. -/
theorem retW_mono (L : ℕ) {r s : ℕ} (h : r ≤ s) : retW L r ≤ retW L s :=
  monotone_nat_of_le_succ (retW_le_succ L) h

/-- The number of steps is `O(retW L r)`.  The two further terms on the left make the induction go
through: `7^L` is small against the `9^L ≤ retW L r` leaves. -/
theorem encPTime_le (L r : ℕ) : encPTime L r + 977 * 7 ^ L + 50 ≤ cEncodeP * retW L r := by
  unfold cEncodeP
  induction L generalizing r with
  | zero => simp [encPTime, retW]
  | succ L ih =>
    cases r with
    | zero =>
      have := ih 0
      simp only [encPTime, tEncStep, retW, pow_succ]
      omega
    | succ r =>
      have := ih (r + 1)
      have := ih (min r L)
      have := retW_mono L (min_le_left r L)
      simp only [encPTime, tEncStep, retW, pow_succ]
      omega

/-! ## Facts about the positions -/

/-- The part of the encoding below the term number lam is the encoding of A_lam. -/
private theorem encIdx_succ' (c a : ℕ → ℤ) (L lam : ℕ) {i : ℕ} (hi : i < 10 ^ L) :
    encIdx c (L + 1) a (lam * 10 ^ L + i) = encIdx c L (encSlice c a L lam) i := by
  rw [encIdx, Nat.mul_add_div_of_lt hi, Nat.mul_add_mod_of_lt hi]

/-- The nines of a position below the term number lam: one more if `lam = 9`. -/
theorem ninesIdx_part (L lam : ℕ) {i : ℕ} (hi : i < 10 ^ L) :
    ninesIdx (L + 1) (lam * 10 ^ L + i) = (if lam = 9 then 1 else 0) + ninesIdx L i := by
  rw [ninesIdx, Nat.mul_add_div_of_lt hi, Nat.mul_add_mod_of_lt hi]

variable {lim : Limits} {P : Program} {d : ℕ} {μ μ' μ₁ μ₂ : ℕ → ℤ}
  {src out scr tab p7 p10 L lam r : ℕ} {V : ℤ} {a c : ℕ → ℤ}

/-- What has not changed at level `L + 1`, with the sizes in terms of `10^L`, `7^L` and
`scrSize L`. -/
private theorem sameOutside2_succ'
    (h : SameOutside2 μ μ' out (10 ^ (L + 1)) scr (scrSize (L + 1))) :
    SameOutside2 μ μ' out (10 * 10 ^ L) scr (7 ^ L + scrSize L) := by
  simpa only [pow_succ', scrSize] using h

/-- The layout of the recursive call for the term number `lam`. -/
private theorem EncodeLayout.toRecP (lay : EncodeLayout lim src out scr tab p7 p10 (L + 1))
    (hlam : lam < 10) :
    EncodeLayout lim scr (out + lam * 10 ^ L) (scr + 7 ^ L) tab p7 p10 L := by
  have hplaces := lay.places_succ
  have hpart : lam * 10 ^ L + 10 ^ L ≤ 10 * 10 ^ L := Nat.mul_add_le_mul hlam le_rfl
  exact ⟨lay.std, by omega, by omega, by omega, by omega, by omega, by omega⟩

namespace EncodePre

/-- The bound `V` is not negative. -/
private theorem V_nonneg' (pre : EncodePre lim μ src out scr tab p7 p10 V L a c) : 0 ≤ V := by
  have := pre.src_bound 0 (by positivity)
  omega

/-- In the course of `encodeP` at level `L + 1`, the hypotheses of `encStep` hold for every
term. -/
private theorem toStepP (pre : EncodePre lim μ src out scr tab p7 p10 V (L + 1) a c)
    (hlam : lam < 10) (same : SameOutside2 μ μ' out (10 ^ (L + 1)) scr (scrSize (L + 1))) :
    EncStepPre lim μ' src scr (7 ^ L) lam tab V := by
  have hplaces := pre.lay.places_succ
  have hkept := sameOutside2_succ' same
  have hV := pre.V_nonneg'
  have hword := pre.word_bound
  have hone : (1 : ℤ) ≤ 7 ^ L := one_le_pow₀ (by norm_num)
  rw [pow_succ'] at hword
  push_cast at hword
  exact
    { std := pre.lay.std, tab_le := by omega, src_le := by omega, dst_le := by omega
      coef := fun i hi => by
        rw [Nat.add_assoc, hkept _ (by omega), pre.tabV _ (by omega)]
        exact pre.coef_bound _ (by omega)
      vals := fun i hi => by
        rw [hkept _ (by omega), pre.srcV i (by rw [pow_succ']; omega)]
        exact pre.src_bound i (by rw [pow_succ']; omega)
      word_bound := (mul_le_mul_of_nonneg_right (by omega) hV).trans hword }

/-- After `encStep` has written `A_lam` to the scratch area, the hypotheses of `encodeP` hold at
level `L` for the recursive call. -/
private theorem toRecP (pre : EncodePre lim μ src out scr tab p7 p10 V (L + 1) a c)
    (hlam : lam < 10) (same : SameOutside2 μ μ' out (10 ^ (L + 1)) scr (scrSize (L + 1)))
    (hstep : ∀ j < 7 ^ L, μ₁ (scr + j) = encStepVal μ' src lam tab (7 ^ L) j 7)
    (same₁ : SameOutside μ' μ₁ scr (7 ^ L)) :
    EncodePre lim μ₁ scr (out + lam * 10 ^ L) (scr + 7 ^ L) tab p7 p10 (7 * V) L
      (encSlice c a L lam) c := by
  have hplaces := pre.lay.places_succ
  have hkept := sameOutside2_succ' same
  have hword := pre.word_bound
  have hsrc : ∀ j < 7 * 7 ^ L, μ' (src + j) = a j := fun j hj => by
    rw [hkept _ (by omega)]
    exact pre.srcV j (by rw [pow_succ']; omega)
  have htab : ∀ i < 70, μ' (tab + i) = c i := fun i hi => by
    rw [hkept _ (by omega)]
    exact pre.tabV i hi
  exact
    { lay := pre.lay.toRecP hlam
      srcV := fun j hj => by
        rw [hstep j hj]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs7 : s < 7 := Finset.mem_range.mp hs
        rw [Nat.add_assoc tab, htab (7 * lam + s) (by omega), Nat.add_assoc src,
          hsrc _ (Nat.mul_add_lt_mul hs7 hj)]
      src_bound := fun j hj => by
        simpa [encSlice] using enc_sum_bound 7 fun s hs =>
          enc_coef_mul_bound (pre.coef_bound (7 * lam + s) (by omega))
            (pre.src_bound (s * 7 ^ L + j) (by rw [pow_succ']; exact Nat.mul_add_lt_mul hs hj))
      tabV := fun i hi => by rw [same₁ _ (by omega), htab i hi]
      coef_bound := pre.coef_bound
      p7V := fun i hi => by rw [same₁ _ (by omega), hkept _ (by omega), pre.p7V i (by omega)]
      p10V := fun i hi => by rw [same₁ _ (by omega), hkept _ (by omega), pre.p10V i (by omega)]
      word_bound := by
        rw [pow_succ'] at hword
        push_cast at hword ⊢
        rwa [show (7 : ℤ) ^ L * (7 * V) = 7 * 7 ^ L * V by ring] }

end EncodePre

/-! ## What encodeP guarantees -/

/-- What `encodeP` guarantees: the output holds the encoding at the positions with at most `r`
nines, and only the `10^L` cells of `out` and the `scrSize L` cells of the scratch area have
changed. -/
def EncodePPost (μ : ℕ → ℤ) (out scr L r : ℕ) (a c : ℕ → ℤ) (μ' : ℕ → ℤ) : Prop :=
  (∀ i < 10 ^ L, ninesIdx L i ≤ r → μ' (out + i) = encIdx c L a i) ∧
    SameOutside2 μ μ' out (10 ^ L) scr (scrSize L)

/-- The memory before the round of the term number `lam`: the parts of the output below the earlier
terms are filled at the positions with at most `r` nines, and only the output and the scratch area
have changed. -/
def TermsDoneP (μ : ℕ → ℤ) (out scr L r : ℕ) (a c : ℕ → ℤ) (lam : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ i < lam * 10 ^ L, ninesIdx (L + 1) i ≤ r → μ' (out + i) = encIdx c (L + 1) a i) ∧
    SameOutside2 μ μ' out (10 ^ (L + 1)) scr (scrSize (L + 1))

/-- The two calls for the term number `lam`, the recursive one with a budget `r₀` that is large
enough, fill the part of the output below it. -/
theorem TermsDoneP.step {r₀ : ℕ} (lay : EncodeLayout lim src out scr tab p7 p10 (L + 1))
    (hlam : lam < 10) (hr : ∀ x ≤ L, (if lam = 9 then 1 else 0) + x ≤ r → x ≤ r₀)
    (h : TermsDoneP μ out scr L r a c lam μ') (same₁ : SameOutside μ' μ₁ scr (7 ^ L))
    (hpost : EncodePPost μ₁ (out + lam * 10 ^ L) (scr + 7 ^ L) L r₀ (encSlice c a L lam) c μ₂) :
    TermsDoneP μ out scr L r a c (lam + 1) μ₂ := by
  have hplaces := lay.places_succ
  have hpart : lam * 10 ^ L + 10 ^ L ≤ 10 * 10 ^ L := Nat.mul_add_le_mul hlam le_rfl
  obtain ⟨hdone, same⟩ := h
  obtain ⟨hnew, same₂⟩ := hpost
  have hkept := sameOutside2_succ' same
  refine ⟨fun i hi hn => ?_, ?_⟩
  · rw [Nat.succ_mul] at hi
    by_cases hold : i < lam * 10 ^ L
    · -- The parts below the earlier terms are not touched.
      rw [same₂ _ (by omega), same₁ _ (by omega), hdone i hold hn]
    · -- The part below this term.
      obtain ⟨i, rfl⟩ : ∃ i', i = lam * 10 ^ L + i' := ⟨i - lam * 10 ^ L, by omega⟩
      rw [ninesIdx_part L lam (by omega)] at hn
      rw [← Nat.add_assoc, hnew i (by omega) (hr _ (ninesIdx_le L i) hn),
        encIdx_succ' c a L lam (by omega)]
  · simp only [pow_succ', scrSize]
    clear same
    light_keep

/-- The list of the local variables at level L + 1, with the value `rb` of the budget. -/
abbrev EncodeP.locals (L src out scr tab p7 p10 rb lam : ℕ) (res : ℤ) : List ℤ :=
  [(L + 1 : ℕ), src, out, scr, tab, p7, p10, rb, (7 ^ L : ℕ), (10 ^ L : ℕ), lam, res]

/-- The specification of encodeP at level L, for a caller at depth d, with every budget. -/
def EncodePMeets (lim : Limits) (P : Program) (pE d tab p7 p10 L : ℕ) (c : ℕ → ℤ) : Prop :=
  ∀ (μ : ℕ → ℤ) (src out scr : ℕ) (V : ℤ) (a : ℕ → ℤ) (r : ℕ),
    EncodePre lim μ src out scr tab p7 p10 V L a c →
    Meets lim P pE (d + 1) [L, src, out, scr, tab, p7, p10, r] μ (encPTime L r) fun _ μ' =>
      EncodePPost μ out scr L r a c μ'

variable {pS pE : ℕ}

/-- **One term**: step (2) and step (3) fill the part of the output below the term number `lam`,
at the positions with at most `r` nines, if the budget `r₀` that the expression `b` gives is large
enough. -/
theorem encodePTerm_spec (hS : P[pS]? = some encStepBody)
    (hrec : EncodePMeets lim P pE d tab p7 p10 L c)
    (pre : EncodePre lim μ src out scr tab p7 p10 V (L + 1) a c) (hd : d < lim.depth)
    (hlam : lam < 10) {b : Expr} {rb r₀ : ℕ}
    (hb : ∀ σ : State, σ.loc Budget = rb → b.Gives lim σ r₀) (hbc : b.cost ≤ 3)
    (hr : ∀ x ≤ L, (if lam = 9 then 1 else 0) + x ≤ r → x ≤ r₀)
    (h : TermsDoneP μ out scr L r a c lam μ') (res : ℤ) :
    Ends lim P d (encodePTerm pS pE b) ⟨frame (EncodeP.locals L src out scr tab p7 p10 rb lam res),
      μ'⟩ (tTermP L r₀)
      fun σ' => ∃ (res' : ℤ) (μ'' : ℕ → ℤ),
        σ' = ⟨frame (EncodeP.locals L src out scr tab p7 p10 rb lam res'), μ''⟩ ∧
          TermsDoneP μ out scr L r a c (lam + 1) μ'' := by
  have hplaces := pre.lay.places_succ
  -- The arguments of the two calls fit in a word, by the layout and the next three facts.
  have hpart : lam * 10 ^ L + 10 ^ L ≤ 10 * 10 ^ L := Nat.mul_add_le_mul hlam le_rfl
  have hprod : ((lam * 10 ^ L : ℕ) : ℤ) = lam * 10 ^ L := by push_cast; rfl
  have hpow : ((7 ^ L : ℕ) : ℤ) = 7 ^ L := by push_cast; rfl
  unfold encodePTerm tTermP
  -- Res := encStep(src, scr, 7^L, lam, tab)
  light_call (encStep_meets hS (pre.toStepP hlam h.2)) with r₁ μ₁ ⟨hstep, same₁⟩
  -- Res := encodeP(L, scr, out + lam 10^L, scr + 7^L, tab, p7, p10, b)
  obtain ⟨hbs, hbv⟩ := hb ⟨frame (EncodeP.locals L src out scr tab p7 p10 rb lam r₁), μ₁⟩ rfl
  refine Ends.callTo (hrec _ _ _ _ _ _ r₀ (pre.toRecP hlam h.2 hstep same₁)) ?_ ?_ hd ?_
  · exact fun r₂ μ₂ hpost => ⟨r₂, μ₂, rfl, h.step pre.lay hlam hr same₁ hpost⟩
  · change (∀ e ∈ _, Expr.Safe lim ⟨frame (EncodeP.locals L src out scr tab p7 p10 rb lam r₁), μ₁⟩
      e) ∧ List.map (Expr.val ⟨frame (EncodeP.locals L src out scr tab p7 p10 rb lam r₁), μ₁⟩) _ = _
    light_side [hbs, hbv]
  · light_time

/-! ## The recursion -/

/-- **A leaf**: the number is copied. -/
theorem encodeP_leaf (pre : EncodePre lim μ src out scr tab p7 p10 V 0 a c) :
    Ends lim P d (encodePBody pS pE) ⟨frame [(0 : ℕ), src, out, scr, tab, p7, p10, r], μ⟩
      (encPTime 0 r) fun σ' => EncodePPost μ out scr 0 r a c σ'.mem := by
  light_facts pre.lay pre.lay.std
  have hread : μ src = a 0 := pre.srcV 0 (by norm_num)
  -- if Level = 0 then mem[Out] := mem[Src]
  refine Ends.iteLast (fun _ => ?_) (fun h => absurd (by simp) h) (hT := by simp [encPTime])
  refine Ends.storeTo out (a 0) ⟨fun i hi _ => ?_, by light_keep⟩
    (by light_side [hread]) (by simp [encPTime])
  obtain rfl : i = 0 := by simpa using hi
  exact Function.update_self ..

/-- After the ten terms the output is filled at the positions with at most `r` nines. -/
private theorem TermsDoneP.post (h : TermsDoneP μ out scr L r a c 10 μ') :
    EncodePPost μ out scr (L + 1) r a c μ' :=
  ⟨fun i hi hn => h.1 i (by rwa [pow_succ'] at hi) hn, h.2⟩

/-- With no nine allowed, the output is filled after nine terms. -/
private theorem TermsDoneP.post_zero (h : TermsDoneP μ out scr L 0 a c 9 μ') :
    EncodePPost μ out scr (L + 1) 0 a c μ' := by
  refine ⟨fun i hi hn => ?_, h.2⟩
  by_cases hlow : i < 9 * 10 ^ L
  · exact h.1 i hlow hn
  · obtain ⟨i, rfl⟩ : ∃ i', i = 9 * 10 ^ L + i' := ⟨i - 9 * 10 ^ L, by omega⟩
    rw [pow_succ'] at hi
    rw [ninesIdx_part L 9 (by omega)] at hn
    simp at hn

/-- **An inner vertex**: the two lengths are read from the tables, the loop runs through the terms
0, …, 8, and the term 9 follows if a nine is allowed. -/
theorem encodeP_node (hS : P[pS]? = some encStepBody)
    (hrec : EncodePMeets lim P pE d tab p7 p10 L c)
    (pre : EncodePre lim μ src out scr tab p7 p10 V (L + 1) a c) (hd : d < lim.depth) :
    Ends lim P d (encodePBody pS pE) ⟨frame [(L + 1 : ℕ), src, out, scr, tab, p7, p10, r], μ⟩
      (encPTime (L + 1) r) fun σ' => EncodePPost μ out scr (L + 1) r a c σ'.mem := by
  have hplaces := pre.lay.places_succ
  have haddr7 : ((p7 : ℤ) + ((L : ℤ) + 1) - 1).toNat = p7 + L := by omega
  have haddr10 : ((p10 : ℤ) + ((L : ℤ) + 1) - 1).toNat = p10 + L := by omega
  have hread7 := pre.p7V L (by omega)
  have hread10 := pre.p10V L (by omega)
  have htime : 100 + 9 * tTermP L r ≤ encPTime (L + 1) r := by
    cases r <;> simp only [encPTime, tTermP] <;> omega
  -- if Level = 0
  refine Ends.iteLast (fun h => absurd h (by simp; omega)) (fun _ => ?_)
  -- Len7 := mem[Pow7 + Level - 1]; Len10 := mem[Pow10 + Level - 1]
  light_set (7 ^ L : ℕ) using haddr7, hread7
  light_set (10 ^ L : ℕ) using haddr10, hread10
  -- for TermNo < 9: the parts of the output below the earlier terms are filled
  refine Ends.next (9 * (1 + tTermP L r + 7) + 1 + 5)
    (Ends.forShape
      (fun lam res μ' => ⟨frame (EncodeP.locals L src out scr tab p7 p10 r lam res), μ'⟩)
      (TermsDoneP μ out scr L r a c) 9 (tTermP L r) 0 ⟨fun i hi => absurd hi (by omega), .refl⟩
      (fun lam res μ' hlam h => encodePTerm_spec (b := v Budget) hS hrec pre hd (by omega)
        (fun σ hσ => ⟨trivial, hσ⟩) (by simp)
        (fun x _ hx => by simp [show lam ≠ 9 by omega] at hx; omega) h res)
      ?_ (by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl) (hT := le_rfl)) ?_
  case refine_2 => light_time
  intro res μ' h
  -- if 0 < r: the term 9
  light_if hpos hzero : 0 < r
  · obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    -- if Level < r then r := Level
    light_if hbig hsmall : L + 1 < r + 1 using encPTime_succ_succ
    · have hmin : min r L = L := by omega
      light_set ((L + 1 : ℕ) : ℤ) using encPTime_succ_succ
      light_piece (encodePTerm_spec (b := v Budget -' k 1) (rb := L + 1) (r₀ := L) hS hrec pre hd
        (by omega) (fun σ hσ => by light_side [hσ]) (by simp) (fun x hx _ => hx) h res)
        using encPTime_succ_succ, hmin with σ' ⟨res', μ'', rfl, hdone⟩
      light_skip
      exact hdone.post
    · have hmin : min r L = r := by omega
      light_piece (encodePTerm_spec (b := v Budget -' k 1) (rb := r + 1) (r₀ := r) hS hrec pre hd
        (by omega) (fun σ hσ => by light_side [hσ]) (by simp)
        (fun x _ hx => by simp at hx; omega) h res)
        using encPTime_succ_succ, hmin with σ' ⟨res', μ'', rfl, hdone⟩
      light_skip
      exact hdone.post
  · obtain rfl : r = 0 := by omega
    light_skip
    exact h.post_zero

/-- **encodeP** is correct and takes at most `encPTime L r` steps, in every program whose procedures
number pS and pE are encStep and encodeP.  It nests calls at most L deep. -/
theorem encodeP_spec (hS : P[pS]? = some encStepBody) (hE : P[pE]? = some (encodePBody pS pE))
    (hd : d + L ≤ lim.depth) (pre : EncodePre lim μ src out scr tab p7 p10 V L a c) :
    Ends lim P d (encodePBody pS pE) ⟨frame [L, src, out, scr, tab, p7, p10, r], μ⟩
      (encPTime L r) fun σ' => EncodePPost μ out scr L r a c σ'.mem := by
  induction L generalizing d μ src out scr V a r with
  | zero => exact encodeP_leaf pre
  | succ L ih =>
    exact encodeP_node hS (fun _ _ _ _ _ _ _ pre' => Meets.of_body hE (ih (by omega) pre')) pre
      (by omega)

end Light.Sec2

end
end

section

/-!
# The numerical toolkit for Table 2

Table 2 and the proof of Corollary 26 evaluate the exponents `q(θ)` and `γ = θ ln(1/ρ_c)/ln 4` of
Corollary 31 and the bound `R_c(γ)` of (11) at rational points. All three are built from logarithms
of rational numbers. This file turns each such claim into inequalities between rational numbers,
which the tactic `numerics` checks by evaluating both sides.

* `log_mem` encloses `log θ`: write `θ = 2^k (1 + x)/(1 - x)` with `2^k` near `θ`, and sum `n` terms
  of `log ((1 + x)/(1 - x)) = 2 (x + x³/3 + x⁵/5 + ⋯)`.
* `qOf_le` and `le_qOf` bound `q(θ)` at a rational `θ`.
* `gammaOf_one_mem`, `lnΛ_zero_mem`, `lt_Rc_of_lnΛ_zero_mem` and `Rc_lt_of_lnΛ_zero_mem` treat the
  two numbers on which a row of the table depends: `ln(1/ρ_c)/ln 4` and the denominator of (11) at
  `γ = 0`.
* `Table2Query.intro`, `Table2Ninth.intro` and `Table2Density.intro` give an entry of the table from
  two rational numbers that enclose its `θ`; the `θ` itself comes from the intermediate value
  theorem.
-/

@[expose] public section

namespace ThreeSumApsp

/-! ## Logarithms of rational numbers -/

/-- Mathlib's lower bound on `ln 2 = 0.693147180559…`. -/
noncomputable def logTwoLo : ℝ := 0.6931471803

/-- Mathlib's upper bound on `ln 2 = 0.693147180559…`. -/
noncomputable def logTwoHi : ℝ := 0.6931471808

/-- A lower bound on `ln 3 = 1.098612288668…`. -/
noncomputable def logThreeLo : ℝ := 1.0986122881

/-- An upper bound on `ln 3 = 1.098612288668…`. -/
noncomputable def logThreeHi : ℝ := 1.0986122892

/-- A lower bound on `ln 10 = 2.302585092994…`. -/
noncomputable def logTenLo : ℝ := 2.3025850922

/-- An upper bound on `ln 10 = 2.302585092994…`. -/
noncomputable def logTenHi : ℝ := 2.3025850938

/-- The `x` with `θ = 2^k (1 + x)/(1 - x)`. It is small when `2^k` is near `θ`. -/
noncomputable def seriesArg (k : ℤ) (θ : ℝ) : ℝ := (θ - 2 ^ k) / (θ + 2 ^ k)

/-- The approximation `k ln 2 + 2 (x + x³/3 + ⋯)` of `log θ`, with `n` terms of the series at
`x = seriesArg k θ`, and with the midpoint of the two bounds in place of `ln 2`. -/
noncomputable def logApprox (k : ℤ) (n : ℕ) (θ : ℝ) : ℝ :=
  k * ((logTwoLo + logTwoHi) / 2)
    + 2 * ∑ i ∈ Finset.range n, seriesArg k θ ^ (2 * i + 1) / (2 * i + 1)

/-- A bound on the error of `logApprox`: `|k|` times half the distance of the two bounds on `ln 2`,
and the remainder of the series. -/
noncomputable def logErr (k : ℤ) (n : ℕ) (θ : ℝ) : ℝ :=
  |(k : ℝ)| * ((logTwoHi - logTwoLo) / 2) + 2 * (seriesArg k θ ^ (2 * n) / (1 - seriesArg k θ ^ 2))

/-- Proves an equation or inequality between explicit rational numbers by evaluating both sides,
after unfolding the approximations of logarithms. -/
macro "numerics" : tactic =>
  `(tactic| norm_num [logApprox, logErr, seriesArg, logTwoLo, logTwoHi, logThreeLo, logThreeHi,
    logTenLo, logTenHi, Finset.sum_range_succ, rhoC])

private lemma log_two_mem : Real.log 2 ∈ Set.Icc logTwoLo logTwoHi :=
  ⟨Real.log_two_gt_d9.le, Real.log_two_lt_d9.le⟩

/-- The enclosure of `log θ`, between two rational numbers if `θ` is rational. It holds for every
`k` and `n`; they decide only how tight it is. -/
theorem log_mem (k : ℤ) (n : ℕ) {θ : ℝ} (hθ : 0 < θ := by numerics) :
    Real.log θ ∈ Set.Icc (logApprox k n θ - logErr k n θ) (logApprox k n θ + logErr k n θ) := by
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  have hx : |seriesArg k θ| < 1 := by
    rw [seriesArg, abs_div, abs_of_pos (add_pos hθ hpow), div_lt_one (add_pos hθ hpow), abs_lt]
    constructor <;> linarith
  have hsq : 0 < 1 - seriesArg k θ ^ 2 := sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 hx)
  -- `log θ = k log 2 + log ((1 + x)/(1 - x))`
  have hlog : Real.log θ
      = k * Real.log 2 + Real.log ((1 + seriesArg k θ) / (1 - seriesArg k θ)) := by
    have hdiv : (1 + seriesArg k θ) / (1 - seriesArg k θ) = θ / 2 ^ k := by
      rw [seriesArg]
      field_simp
      ring
    rw [hdiv, Real.log_div hθ.ne' hpow.ne', Real.log_zpow]
    ring
  have htwo : |k * Real.log 2 - k * ((logTwoLo + logTwoHi) / 2)|
      ≤ |(k : ℝ)| * ((logTwoHi - logTwoLo) / 2) := by
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) <;>
      linarith [log_two_mem.1, log_two_mem.2]
  -- Mathlib: the sum of `n` terms differs from `½ log ((1 + x)/(1 - x))` by at most
  -- `|x|^(2n+1)/(1 - x²)`. We use `|x|^(2n+1) ≤ x^(2n)`, which is free of absolute values.
  have hseries := (Real.sum_range_sub_log_div_le hx n).trans
    (div_le_div_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg _) hx.le (Nat.le_succ _)) hsq.le)
  rw [(even_two_mul n).pow_abs] at hseries
  rw [abs_le] at htwo hseries
  rw [hlog, logApprox, logErr]
  constructor <;> linarith [htwo.1, htwo.2, hseries.1, hseries.2]

private lemma log_three_mem : Real.log 3 ∈ Set.Icc logThreeLo logThreeHi :=
  ⟨le_trans (by numerics) (log_mem 2 7).1, (log_mem 2 7).2.trans (by numerics)⟩

private lemma log_ten_mem : Real.log 10 ∈ Set.Icc logTenLo logTenHi :=
  ⟨le_trans (by numerics) (log_mem 3 6).1, (log_mem 3 6).2.trans (by numerics)⟩

/-! ## The exponent `q` of the query time (Corollary 31) -/

/-- `q(θ)` written out in terms of `log 2` and `log 3`. -/
private lemma qOf_eq_div (θ : ℝ) :
    qOf θ = (-θ * Real.log θ - (1 - θ) * Real.log (1 - θ) + θ * (2 * Real.log 3))
      / (2 * Real.log 2) := by
  unfold qOf entropy
  rw [Real.log_four, Real.log_nine]

/-- An upper bound on `q(θ)` at a rational `θ`. The hypothesis `h` is `H(θ) + θ ln 9 ≤ r ln 4` with
every logarithm replaced by the bound that makes the inequality harder. Here `2^k` is the power of
two nearest to `θ`; four terms of the series for `log θ` and for `log (1 - θ)` are enough for every
entry of Table 2. -/
theorem qOf_le (k : ℤ) {θ r : ℝ} (h0 : 0 < θ := by numerics) (h1 : θ < 1 := by numerics)
    (hr : 0 ≤ r := by numerics)
    (h : -θ * (logApprox k 4 θ - logErr k 4 θ)
        - (1 - θ) * (logApprox 0 4 (1 - θ) - logErr 0 4 (1 - θ)) + θ * (2 * logThreeHi)
      ≤ r * (2 * logTwoLo) := by numerics) : qOf θ ≤ r := by
  have hcompl : 0 < 1 - θ := sub_pos.2 h1
  rw [qOf_eq_div, div_le_iff₀ (mul_pos two_pos (Real.log_pos one_lt_two))]
  have hlog := mul_le_mul_of_nonneg_left (log_mem k 4 h0).1 h0.le
  have hlogc := mul_le_mul_of_nonneg_left (log_mem 0 4 hcompl).1 hcompl.le
  have hthree := mul_le_mul_of_nonneg_left log_three_mem.2 h0.le
  have htwo := mul_le_mul_of_nonneg_left log_two_mem.1 hr
  linarith [h, hlog, hlogc, hthree, htwo]

/-- A lower bound on `q(θ)` at a rational `θ`, computed as in `qOf_le`. -/
theorem le_qOf (k : ℤ) {θ r : ℝ} (h0 : 0 < θ := by numerics) (h1 : θ < 1 := by numerics)
    (hr : 0 ≤ r := by numerics)
    (h : r * (2 * logTwoHi)
      ≤ -θ * (logApprox k 4 θ + logErr k 4 θ)
        - (1 - θ) * (logApprox 0 4 (1 - θ) + logErr 0 4 (1 - θ)) + θ * (2 * logThreeLo) := by
      numerics) : r ≤ qOf θ := by
  have hcompl : 0 < 1 - θ := sub_pos.2 h1
  rw [qOf_eq_div, le_div_iff₀ (mul_pos two_pos (Real.log_pos one_lt_two))]
  have hlog := mul_le_mul_of_nonneg_left (log_mem k 4 h0).2 h0.le
  have hlogc := mul_le_mul_of_nonneg_left (log_mem 0 4 hcompl).2 hcompl.le
  have hthree := mul_le_mul_of_nonneg_left log_three_mem.1 h0.le
  have htwo := mul_le_mul_of_nonneg_left log_two_mem.2 hr
  linarith [h, hlog, hlogc, hthree, htwo]

/-! ## The exponent `γ` (Corollary 31) -/

/-- Bounds on `γ` at `θ = 1`, that is on `ln(1/ρ_c)/ln 4`, from bounds on `ln(1/ρ_c)`. -/
theorem gammaOf_one_mem {c a b glo ghi : ℝ} (h : Real.log (1 / rhoC c) ∈ Set.Icc a b)
    (hglo : 0 ≤ glo := by numerics) (hghi : 0 ≤ ghi := by numerics)
    (hlo : glo * (2 * logTwoHi) ≤ a := by numerics)
    (hhi : b ≤ ghi * (2 * logTwoLo) := by numerics) : gammaOf c 1 ∈ Set.Icc glo ghi := by
  have hpos : 0 < 2 * Real.log 2 := mul_pos two_pos (Real.log_pos one_lt_two)
  have htwolo := mul_le_mul_of_nonneg_left log_two_mem.2 hglo
  have htwohi := mul_le_mul_of_nonneg_left log_two_mem.1 hghi
  rw [Set.mem_Icc, gammaOf, Real.log_four, one_mul, le_div_iff₀ hpos, div_le_iff₀ hpos]
  exact ⟨by linarith [hlo, htwolo, h.1], by linarith [hhi, htwohi, h.2]⟩

/-- `γ` at a `θ` between `θlo` and `θhi`, from bounds on `γ` at `θ = 1`. -/
theorem gammaOf_mem {c θ θlo θhi glo ghi : ℝ} (hg : gammaOf c 1 ∈ Set.Icc glo ghi)
    (hglo : 0 ≤ glo) (h0 : 0 ≤ θlo) (hθ : θ ∈ Set.Icc θlo θhi) :
    gammaOf c θ ∈ Set.Icc (θlo * glo) (θhi * ghi) := by
  rw [gammaOf_eq_mul]
  exact ⟨mul_le_mul hθ.1 hg.1 hglo (h0.trans hθ.1),
    mul_le_mul hθ.2 hg.2 (hglo.trans hg.1) ((h0.trans hθ.1).trans hθ.2)⟩

/-! ## The bound `R_c(γ)` (equation (11)) -/

/-- Bounds on the denominator of (11) at `γ = 0` from bounds on `log (1/c)` and `log (1 - 1/c)`. -/
theorem lnΛ_zero_mem {c alo ahi blo bhi Blo Bhi : ℝ} (ha : Real.log (1 / c) ∈ Set.Icc alo ahi)
    (hb : Real.log (1 - 1 / c) ∈ Set.Icc blo bhi) (hc : 1 ≤ c := by numerics)
    (hlo : Blo ≤ c * logTenLo + 1 / 2 * alo + 1 / 2 * (c - 1) * blo - (c - 1) * logThreeHi := by
      numerics)
    (hhi : c * logTenHi + 1 / 2 * ahi + 1 / 2 * (c - 1) * bhi - (c - 1) * logThreeLo ≤ Bhi := by
      numerics) : lnΛ c 0 ∈ Set.Icc Blo Bhi := by
  have hc0 : 0 ≤ c := by linarith
  have hc1 : 0 ≤ c - 1 := by linarith
  have heq : lnΛ c 0 = c * Real.log 10 + 1 / 2 * Real.log (1 / c)
      + 1 / 2 * (c - 1) * Real.log (1 - 1 / c) - (c - 1) * Real.log 3 := by
    have : c ≠ 0 := by positivity
    unfold lnΛ entropy
    field_simp
    ring
  rw [heq]
  constructor
  · linarith [hlo, ha.1, mul_le_mul_of_nonneg_left log_ten_mem.1 hc0,
      mul_le_mul_of_nonneg_left hb.1 hc1, mul_le_mul_of_nonneg_left log_three_mem.2 hc1]
  · linarith [hhi, ha.2, mul_le_mul_of_nonneg_left log_ten_mem.2 hc0,
      mul_le_mul_of_nonneg_left hb.2 hc1, mul_le_mul_of_nonneg_left log_three_mem.1 hc1]

/-- `ε < R_c(γ)` for all `0 ≤ γ ≤ Γ`, from an upper bound on the denominator of (11) at `γ = 0`. -/
theorem lt_Rc_of_lnΛ_zero_mem {c ε Γ Blo Bhi : ℝ} (hB : lnΛ c 0 ∈ Set.Icc Blo Bhi)
    (hBlo : 0 < Blo := by numerics) (hε : 0 ≤ ε := by numerics)
    (h : ε * (Bhi + Γ * (2 * logTwoHi)) < 2 * logTwoLo := by numerics) :
    ∀ γ : ℝ, 0 ≤ γ → γ ≤ Γ → ε < Rc c γ := by
  intro γ hγ0 hγ
  have htwo := log_two_mem
  have hpos : 0 ≤ 2 * Real.log 2 := (mul_pos two_pos (Real.log_pos one_lt_two)).le
  have hγ' : γ * (2 * Real.log 2) ≤ Γ * (2 * logTwoHi) :=
    mul_le_mul hγ (by linarith [htwo.2]) hpos (hγ0.trans hγ)
  rw [Rc, lnΛ_eq_add, Real.log_four,
    lt_div_iff₀ (by linarith [hBlo, hB.1, mul_nonneg hγ0 hpos])]
  calc ε * (lnΛ c 0 + γ * (2 * Real.log 2)) ≤ ε * (Bhi + Γ * (2 * logTwoHi)) :=
        mul_le_mul_of_nonneg_left (by linarith [hB.2, hγ']) hε
    _ < 2 * logTwoLo := h
    _ ≤ 2 * Real.log 2 := by linarith [htwo.1]

/-- `R_c(γ) < r` for all `γ ≥ γlo ≥ 0`, from a lower bound on the denominator of (11) at `γ = 0`. -/
theorem Rc_lt_of_lnΛ_zero_mem {c r γlo Blo Bhi : ℝ} (hB : lnΛ c 0 ∈ Set.Icc Blo Bhi)
    (hBlo : 0 < Blo := by numerics) (hr : 0 ≤ r := by numerics) (hγlo : 0 ≤ γlo := by numerics)
    (h : 2 * logTwoHi < r * (Blo + γlo * (2 * logTwoLo)) := by numerics) :
    ∀ γ : ℝ, γlo ≤ γ → Rc c γ < r := by
  intro γ hγ
  have htwo := log_two_mem
  have hpos : (0 : ℝ) ≤ 2 * logTwoLo := by numerics
  have hγ' : γlo * (2 * logTwoLo) ≤ γ * (2 * Real.log 2) :=
    mul_le_mul hγ (by linarith [htwo.1]) hpos (hγlo.trans hγ)
  rw [Rc, lnΛ_eq_add, Real.log_four,
    div_lt_iff₀ (by linarith [hBlo, hB.1, hγ', mul_nonneg hγlo hpos])]
  calc 2 * Real.log 2 ≤ 2 * logTwoHi := by linarith [htwo.2]
    _ < r * (Blo + γlo * (2 * logTwoLo)) := h
    _ ≤ r * (lnΛ c 0 + γ * (2 * Real.log 2)) :=
        mul_le_mul_of_nonneg_left (by linarith [hB.1, hγ']) hr

/-! ## Entries of Table 2

An entry needs two facts on its row, `hg` (an enclosure of `ln(1/ρ_c)/ln 4`) and `hR` (the `ε` of
the row is below `R_c(γ)` up to the largest `γ` of the row), and two rational numbers `θlo ≤ θhi`
that enclose its `θ`. -/

/-- What all entries have in common: if `θ` lies between `θlo` and `θhi` then the printed `γ₀` is
`γ` rounded down to four decimals, and `ε < R_c(γ)`. -/
private lemma entry_of_mem {c ε γ₀ θ θlo θhi glo ghi Γ : ℝ} (hg : gammaOf c 1 ∈ Set.Icc glo ghi)
    (hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ Γ → ε < Rc c γ) (hθ : θ ∈ Set.Icc θlo θhi) (hglo : 0 ≤ glo)
    (h0 : 0 ≤ θlo) (hdown : γ₀ ≤ θlo * glo) (hup : θhi * ghi < γ₀ + 0.0001)
    (hΓ : γ₀ + 0.0001 ≤ Γ) :
    γ₀ ≤ gammaOf c θ ∧ gammaOf c θ < γ₀ + 0.0001 ∧ ε < Rc c (gammaOf c θ) := by
  obtain ⟨hlow, hupp⟩ := gammaOf_mem hg hglo h0 hθ
  exact ⟨hdown.trans hlow, hupp.trans_lt hup,
    hR _ ((mul_nonneg h0 hglo).trans hlow) ((hupp.trans hup.le).trans hΓ)⟩

/-- If `q(θlo) ≤ q ≤ q(θhi)` then `q(θ) = q` for some `θ` between `θlo` and `θhi`. -/
theorem exists_qOf_eq {q θlo θhi : ℝ} (hlo : qOf θlo ≤ q) (hhi : q ≤ qOf θhi)
    (hle : θlo ≤ θhi := by numerics) : ∃ θ ∈ Set.Icc θlo θhi, qOf θ = q :=
  intermediate_value_Icc hle continuous_qOf.continuousOn ⟨hlo, hhi⟩

/-- An entry of the left half of Table 2, from an enclosure of the `θ` of its column. -/
theorem Table2Query.intro {c ε q γ₀ θlo θhi glo ghi Γ : ℝ}
    (hθ : ∃ θ ∈ Set.Icc θlo θhi, qOf θ = q) (hg : gammaOf c 1 ∈ Set.Icc glo ghi)
    (hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ Γ → ε < Rc c γ)
    (hc : 10 < c := by numerics) (hglo : 0 ≤ glo := by numerics) (h0 : 0 < θlo := by numerics)
    (h9 : θhi < 0.9 := by numerics) (hdown : γ₀ ≤ θlo * glo := by numerics)
    (hup : θhi * ghi < γ₀ + 0.0001 := by numerics) (hΓ : γ₀ + 0.0001 ≤ Γ := by numerics) :
    Table2Query c ε q γ₀ := by
  obtain ⟨θ, hθ, hq⟩ := hθ
  exact ⟨hc, θ, h0.trans_le hθ.1, hθ.2.trans_lt h9, hq,
    entry_of_mem hg hR hθ hglo h0.le hdown hup hΓ⟩

/-- An entry of the column `q = 0.43` of Table 2, which uses `θ = 1/9`. -/
theorem Table2Ninth.intro {c ε γ₀ glo ghi Γ : ℝ} (hg : gammaOf c 1 ∈ Set.Icc glo ghi)
    (hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ Γ → ε < Rc c γ)
    (hc : 10 < c := by numerics) (hglo : 0 ≤ glo := by numerics)
    (hdown : γ₀ ≤ 1 / 9 * glo := by numerics) (hup : 1 / 9 * ghi < γ₀ + 0.0001 := by numerics)
    (hΓ : γ₀ + 0.0001 ≤ Γ := by numerics) : Table2Ninth c ε γ₀ :=
  ⟨hc, entry_of_mem hg hR ⟨le_rfl, le_rfl⟩ hglo (by norm_num) hdown hup hΓ⟩

/-- An entry of the right half of Table 2: `γ + q` is at most `κ` at `θlo` (`hqlo`) and at least `κ`
at `θhi` (`hqhi`), so it equals `κ` in between. -/
theorem Table2Density.intro {c ε κ γ₀ glo ghi Γ : ℝ} (hg : gammaOf c 1 ∈ Set.Icc glo ghi)
    (hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ Γ → ε < Rc c γ)
    (θlo θhi : ℝ) (hqlo : qOf θlo ≤ κ - θlo * ghi) (hqhi : κ - θhi * glo ≤ qOf θhi)
    (hc : 10 < c := by numerics) (hκ : 0 < κ := by numerics) (hglo : 0 ≤ glo := by numerics)
    (h0 : 0 < θlo := by numerics) (hle : θlo ≤ θhi := by numerics) (h9 : θhi < 0.9 := by numerics)
    (hdown : γ₀ ≤ θlo * glo := by numerics) (hup : θhi * ghi < γ₀ + 0.0001 := by numerics)
    (hΓ : γ₀ + 0.0001 ≤ Γ := by numerics) : Table2Density c ε κ γ₀ := by
  have hbelow := (gammaOf_mem hg hglo h0.le ⟨le_rfl, le_rfl⟩).2
  have habove := (gammaOf_mem hg hglo (h0.le.trans hle) ⟨le_rfl, le_rfl⟩).1
  obtain ⟨θ, hθ, hκθ⟩ := intermediate_value_Icc hle (continuous_gammaOf_add_qOf c).continuousOn
    (show κ ∈ Set.Icc (gammaOf c θlo + qOf θlo) (gammaOf c θhi + qOf θhi) from
      ⟨by linarith [hbelow, hqlo], by linarith [habove, hqhi]⟩)
  exact ⟨hc, hκ, θ, h0.trans_le hθ.1, hθ.2.trans_lt h9, eq_sub_of_add_eq hκθ,
    entry_of_mem hg hR hθ hglo h0.le hdown hup hΓ⟩

/-- At the `θ` of a column of the left half, `R_c(γ) < r`. With `r = ε + 0.001` this shows that the
`ε` of a row is the smallest `R_c(γ)` of the row rounded down to three decimals (Section 4.4). -/
theorem exists_Rc_lt {c r q θlo θhi glo ghi Blo Bhi : ℝ} (hθ : ∃ θ ∈ Set.Icc θlo θhi, qOf θ = q)
    (hg : gammaOf c 1 ∈ Set.Icc glo ghi) (hB : lnΛ c 0 ∈ Set.Icc Blo Bhi)
    (hglo : 0 ≤ glo := by numerics) (h0 : 0 < θlo := by numerics) (h9 : θhi < 0.9 := by numerics)
    (hBlo : 0 < Blo := by numerics) (hr : 0 ≤ r := by numerics)
    (h : 2 * logTwoHi < r * (Blo + θlo * glo * (2 * logTwoLo)) := by numerics) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 0.9 ∧ qOf θ = q ∧ Rc c (gammaOf c θ) < r := by
  obtain ⟨θ, hθ, hq⟩ := hθ
  exact ⟨θ, h0.trans_le hθ.1, hθ.2.trans_lt h9, hq,
    Rc_lt_of_lnΛ_zero_mem hB hBlo hr (mul_nonneg h0.le hglo) h _ (gammaOf_mem hg hglo h0.le hθ).1⟩

end ThreeSumApsp

end
end

section

/-!
# Table 2

Section 4.4 prescribes how an entry is computed. The left half has the `γ` of Corollary 31, "with
the c of the row and the θ that gives the q of the column (θ = 1/9 for q = 0.43)". The right half
has the `γ` of Corollary 32, "with the θ at which γ = κ - q". "The ε of a row of the table is the
smallest R_c(γ) over its entries." All values are rounded down (caption).

* The `θ` of a column of the left half does not depend on the row. It is enclosed between two
  decimal numbers (`exists_qOf_eq_010` to `exists_qOf_eq_090`): `q(θ)` is at most the `q` of the
  column at the lower number (`qOf_le`) and at least that `q` at the upper number (`le_qOf`), and it
  is continuous.
* A row (`table_2_c40` to `table_2_c10_5`) depends on `c` through two numbers: `ln(1/ρ_c)/ln 4`, by
  which `θ` is multiplied to give `γ` (`hg`), and the denominator of (11) at `γ = 0` (`hB`), which
  gives `ε < R_c(γ)` for every `γ` up to the largest one of the row (`hR`).
* An entry of the left half is `Table2Query.intro` at the enclosure of the `θ` of its column. An
  entry of the right half (`Table2Density.intro`) names two decimal numbers: at the lower one
  `γ + q ≤ κ` (`qOf_le`), at the upper one `γ + q ≥ κ` (`le_qOf`), so the root `θ` of `γ + q = κ`
  lies between them; and `γ = θ ln(1/ρ_c)/ln 4` has the printed four decimals at both.

How to read the numbers in the proofs. The two decimal numbers around a `θ` are `θ` cut after five
decimals and the next such number, or after six decimals where `γ` is too close to a multiple of
`0.0001`. The argument `k` of `qOf_le`, `le_qOf` and `log_mem` is the exponent of the power of two
nearest to the number whose logarithm is taken, and the second argument of `log_mem` is the number
of terms of the series.
-/

public section

open Finset

namespace ThreeSumApsp

/-! ## The `θ` of the columns of the left half -/

/-- The `θ` of the column `q = 0.10` is `0.01945042…`. -/
theorem exists_qOf_eq_010 : ∃ θ ∈ Set.Icc 0.01945 0.019451, qOf θ = 0.10 :=
  exists_qOf_eq (qOf_le (-6)) (le_qOf (-6))

/-- The `θ` of the column `q = 0.25` is `0.05754017…`. -/
theorem exists_qOf_eq_025 : ∃ θ ∈ Set.Icc 0.05754 0.05755, qOf θ = 0.25 :=
  exists_qOf_eq (qOf_le (-4)) (le_qOf (-4))

/-- The `θ` of the column `q = 0.50` is `0.13518246…`. -/
theorem exists_qOf_eq_050 : ∃ θ ∈ Set.Icc 0.13518 0.13519, qOf θ = 0.50 :=
  exists_qOf_eq (qOf_le (-3)) (le_qOf (-3))

/-- The `θ` of the column `q = 0.75` is `0.22855783…`. -/
theorem exists_qOf_eq_075 : ∃ θ ∈ Set.Icc 0.22855 0.22856, qOf θ = 0.75 :=
  exists_qOf_eq (qOf_le (-2)) (le_qOf (-2))

/-- The `θ` of the column `q = 0.90` is `0.29269537…`. -/
theorem exists_qOf_eq_090 : ∃ θ ∈ Set.Icc 0.29269 0.292696, qOf θ = 0.90 :=
  exists_qOf_eq (qOf_le (-2)) (le_qOf (-2))

/-- Caption of Table 2: at `θ = 1/9`, "more precisely, q = 0.4277…". -/
theorem qOf_ninth_mem : qOf (1 / 9) ∈ Set.Icc 0.42773 0.42774 :=
  ⟨le_qOf (-3), qOf_le (-3)⟩

/-! ## The six rows -/

/-- Table 2, the row `c = 40`. -/
theorem table_2_c40 :
    Table2Row 40 0.029 0.0205 0.0608 0.1175 0.1429 0.2417 0.3095
      0.0166 0.0473 0.1060 0.1720 0.2442 :=
  have hg : gammaOf 40 1 ∈ Set.Icc 1.057738 1.057739 := gammaOf_one_mem (log_mem 2 3)
  have hB : lnΛ 40 0 ∈ Set.Icc 46.919 46.920 := lnΛ_zero_mem (log_mem (-5) 2) (log_mem 0 2)
  have hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 0.3096 → 0.029 < Rc 40 γ := lt_Rc_of_lnΛ_zero_mem hB
  { q010 := .intro exists_qOf_eq_010 hg hR
    q025 := .intro exists_qOf_eq_025 hg hR
    q043 := .intro hg hR
    q050 := .intro exists_qOf_eq_050 hg hR
    q075 := .intro exists_qOf_eq_075 hg hR
    q090 := .intro exists_qOf_eq_090 hg hR
    k010 := .intro hg hR 0.01574 0.01575 (qOf_le (-6)) (le_qOf (-6))
    k025 := .intro hg hR 0.04473 0.04474 (qOf_le (-4)) (le_qOf (-4))
    k050 := .intro hg hR 0.10029 0.10030 (qOf_le (-3)) (le_qOf (-3))
    k075 := .intro hg hR 0.162613 0.16262 (qOf_le (-3)) (le_qOf (-3))
    k100 := .intro hg hR 0.23090 0.23091 (qOf_le (-2)) (le_qOf (-2))
    eps := exists_Rc_lt exists_qOf_eq_090 hg hB }

/-- `ln(1/ρ_c)/ln 4` for `c = 21` (the proof of Corollary 26 uses it too). -/
theorem gammaOf_21_one_mem : gammaOf 21 1 ∈ Set.Icc 0.576001 0.576002 :=
  gammaOf_one_mem (log_mem 1 3)

/-- The denominator of (11) at `γ = 0` for `c = 21` (`Corollary26.Rc_digits` uses it too). -/
theorem lnΛ_21_zero_mem : lnΛ 21 0 ∈ Set.Icc 24.371 24.372 :=
  lnΛ_zero_mem (log_mem (-4) 3) (log_mem 0 3)

/-- Table 2, the row `c = 21`. -/
theorem table_2_c21 :
    Table2Row 21 0.056 0.0112 0.0331 0.0640 0.0778 0.1316 0.1685
      0.0099 0.0286 0.0653 0.1074 0.1546 :=
  have hg := gammaOf_21_one_mem
  have hB := lnΛ_21_zero_mem
  have hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 0.1686 → 0.056 < Rc 21 γ := lt_Rc_of_lnΛ_zero_mem hB
  { q010 := .intro exists_qOf_eq_010 hg hR
    q025 := .intro exists_qOf_eq_025 hg hR
    q043 := .intro hg hR
    q050 := .intro exists_qOf_eq_050 hg hR
    q075 := .intro exists_qOf_eq_075 hg hR
    q090 := .intro exists_qOf_eq_090 hg hR
    k010 := .intro hg hR 0.01722 0.01723 (qOf_le (-6)) (le_qOf (-6))
    k025 := .intro hg hR 0.04970 0.04971 (qOf_le (-4)) (le_qOf (-4))
    k050 := .intro hg hR 0.11337 0.11338 (qOf_le (-3)) (le_qOf (-3))
    k075 := .intro hg hR 0.18647 0.18648 (qOf_le (-2)) (le_qOf (-2))
    k100 := .intro hg hR 0.26854 0.26855 (qOf_le (-2)) (le_qOf (-2))
    eps := exists_Rc_lt exists_qOf_eq_090 hg hB }

/-- For `c = 19` one has `ρ_c = 1/2`, so `γ` is exactly `θ/2`. -/
theorem gammaOf_19 (θ : ℝ) : gammaOf 19 θ = θ / 2 := by
  have htwo : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [gammaOf, rhoC, Real.log_four, show (1 / (9 / (19 - 1)) : ℝ) = 2 by norm_num]
  field_simp

/-- The denominator of (11) at `γ = 0` for `c = 19` (Table 1's column on Section 2 uses it too). -/
theorem lnΛ_19_zero_mem : lnΛ 19 0 ∈ Set.Icc 22.015 22.016 :=
  lnΛ_zero_mem (log_mem (-4) 2) (log_mem 0 2)

/-- Table 2, the row `c = 19`. -/
theorem table_2_c19 :
    Table2Row 19 0.062 0.0097 0.0287 0.0555 0.0675 0.1142 0.1463
      0.0087 0.0253 0.0578 0.0954 0.1379 :=
  -- `ln(1/ρ_c)/ln 4` is exactly `1/2`, in the form that the entries take
  have hg : gammaOf 19 1 ∈ Set.Icc 0.5 0.5 := by rw [gammaOf_19]; norm_num
  have hB := lnΛ_19_zero_mem
  have hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 0.1464 → 0.062 < Rc 19 γ := lt_Rc_of_lnΛ_zero_mem hB
  { q010 := .intro exists_qOf_eq_010 hg hR
    q025 := .intro exists_qOf_eq_025 hg hR
    q043 := .intro hg hR
    q050 := .intro exists_qOf_eq_050 hg hR
    q075 := .intro exists_qOf_eq_075 hg hR
    q090 := .intro exists_qOf_eq_090 hg hR
    k010 := .intro hg hR 0.01748 0.01749 (qOf_le (-6)) (le_qOf (-6))
    k025 := .intro hg hR 0.05060 0.05061 (qOf_le (-4)) (le_qOf (-4))
    k050 := .intro hg hR 0.11579 0.115794 (qOf_le (-3)) (le_qOf (-3))
    k075 := .intro hg hR 0.19099 0.190998 (qOf_le (-2)) (le_qOf (-2))
    k100 := .intro hg hR 0.27584 0.27585 (qOf_le (-2)) (le_qOf (-2))
    eps := exists_Rc_lt exists_qOf_eq_090 hg hB }

/-- Table 2, the row `c = 15`. -/
theorem table_2_c15 :
    Table2Row 15 0.079 0.0061 0.0183 0.0354 0.0430 0.0728 0.0932
      0.0057 0.0168 0.0389 0.0646 0.0941 :=
  have hg : gammaOf 15 1 ∈ Set.Icc 0.318714 0.318715 := gammaOf_one_mem (log_mem 1 5)
  have hB : lnΛ 15 0 ∈ Set.Icc 17.321 17.322 := lnΛ_zero_mem (log_mem (-4) 2) (log_mem 0 2)
  have hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 0.0942 → 0.079 < Rc 15 γ := lt_Rc_of_lnΛ_zero_mem hB
  { q010 := .intro exists_qOf_eq_010 hg hR
    q025 := .intro exists_qOf_eq_025 hg hR
    q043 := .intro hg hR
    q050 := .intro exists_qOf_eq_050 hg hR
    q075 := .intro exists_qOf_eq_075 hg hR
    q090 := .intro exists_qOf_eq_090 hg hR
    k010 := .intro hg hR 0.01814 0.01815 (qOf_le (-6)) (le_qOf (-6))
    k025 := .intro hg hR 0.05290 0.05291 (qOf_le (-4)) (le_qOf (-4))
    k050 := .intro hg hR 0.12206 0.12207 (qOf_le (-3)) (le_qOf (-3))
    k075 := .intro hg hR 0.20286 0.20287 (qOf_le (-2)) (le_qOf (-2))
    k100 := .intro hg hR 0.29534 0.29535 (qOf_le (-2)) (le_qOf (-2))
    eps := exists_Rc_lt exists_qOf_eq_090 hg hB }

/-- Table 2, the row `c = 12`. -/
theorem table_2_c12 :
    Table2Row 12 0.099 0.0028 0.0083 0.0160 0.0195 0.0330 0.0423
      0.0027 0.0080 0.0186 0.0312 0.0459 :=
  have hg : gammaOf 12 1 ∈ Set.Icc 0.144753 0.144754 := gammaOf_one_mem (log_mem 0 4)
  have hB : lnΛ 12 0 ∈ Set.Icc 13.825 13.826 := lnΛ_zero_mem (log_mem (-4) 3) (log_mem 0 3)
  have hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 0.0460 → 0.099 < Rc 12 γ := lt_Rc_of_lnΛ_zero_mem hB
  { q010 := .intro exists_qOf_eq_010 hg hR
    q025 := .intro exists_qOf_eq_025 hg hR
    q043 := .intro hg hR
    q050 := .intro exists_qOf_eq_050 hg hR
    q075 := .intro exists_qOf_eq_075 hg hR
    q090 := .intro exists_qOf_eq_090 hg hR
    k010 := .intro hg hR 0.01883 0.01884 (qOf_le (-6)) (le_qOf (-6))
    k025 := .intro hg hR 0.05532 0.05533 (qOf_le (-4)) (le_qOf (-4))
    k050 := .intro hg hR 0.12884 0.12885 (qOf_le (-3)) (le_qOf (-3))
    k075 := .intro hg hR 0.21599 0.21600 (qOf_le (-2)) (le_qOf (-2))
    k100 := .intro hg hR 0.31749 0.31750 (qOf_le (-2)) (le_qOf (-2))
    eps := exists_Rc_lt exists_qOf_eq_090 hg hB }

/-- Table 2, the row `c = 10.5`. -/
theorem table_2_c10_5 :
    Table2Row 10.5 0.114 0.0007 0.0022 0.0043 0.0052 0.0089 0.0114
      0.0007 0.0022 0.0052 0.0087 0.0129 :=
  have hg : gammaOf 10.5 1 ∈ Set.Icc 0.039001 0.039002 := gammaOf_one_mem (log_mem 0 3)
  have hB : lnΛ 10.5 0 ∈ Set.Icc 12.089 12.090 := lnΛ_zero_mem (log_mem (-3) 3) (log_mem 0 3)
  have hR : ∀ γ : ℝ, 0 ≤ γ → γ ≤ 0.0130 → 0.114 < Rc 10.5 γ := lt_Rc_of_lnΛ_zero_mem hB
  { q010 := .intro exists_qOf_eq_010 hg hR
    q025 := .intro exists_qOf_eq_025 hg hR
    q043 := .intro hg hR
    q050 := .intro exists_qOf_eq_050 hg hR
    q075 := .intro exists_qOf_eq_075 hg hR
    q090 := .intro exists_qOf_eq_090 hg hR
    k010 := .intro hg hR 0.01928 0.01929 (qOf_le (-6)) (le_qOf (-6))
    k025 := .intro hg hR 0.05692 0.05693 (qOf_le (-4)) (le_qOf (-4))
    k050 := .intro hg hR 0.13340 0.13341 (qOf_le (-3)) (le_qOf (-3))
    k075 := .intro hg hR 0.22500 0.22501 (qOf_le (-2)) (le_qOf (-2))
    k100 := .intro hg hR 0.33311 0.33312 (qOf_le (-2)) (le_qOf (-2))
    eps := exists_Rc_lt exists_qOf_eq_090 hg hB }

end ThreeSumApsp

end
end

section

/-!
# A running time that is realized on the word RAM

The deductions between running-time claims are made for an arbitrary reading `M : DetTimeModel` of
"is solved by a deterministic algorithm in time T".  `RealizedWithin` is the link to programs: the
problem is solved on the word RAM, in its input layout, within `c T + c` steps.
-/

@[expose] public section

open EndStatement (Instr)

namespace ThreeSumApsp.WordRam

/-- For every exponent `κ` some program solves the problem `prob` on all instances in `dom` of size
`n ≥ 1` whose numbers are bounded by `U = n^κ`, within `c T + c` steps for some constant `c ≥ 0`.

On the machine every number occupies one cell, and the slope of the word size is chosen after the
exponent `κ`.  The running-time claims allow for numbers that take several words; their bounds are
correspondingly larger, and hold all the more when a number fits into one word. -/
def RealizedWithin (prob : Problem) (size bound : prob.Inst → ℕ) (dom : prob.Inst → Prop)
    (T : prob.Inst → ℝ) : Prop :=
  ∀ κ : ℕ, ∃ (P : List Instr) (b : ℕ) (c : ℝ), 0 ≤ c ∧
    Solves prob P b (fun x => dom x ∧ 1 ≤ size x ∧ bound x = size x ^ κ) (fun x => c * T x + c)

/-- `RealizedWithin` for a problem of the form of `EndStatement.lean`, on the instances of all
sizes, 0 included: for every exponent `κ` some program solves all instances whose numbers are
bounded by `U = n^κ`, within `c max(T, 0) + c` steps. (A running time `T n U` says nothing at
`n = 0`.) -/
def Realized (Q : EndStatement.Problem) (T : ℕ → ℝ → ℝ) : Prop :=
  ∀ κ : ℕ, ∃ (P : List Instr) (b : ℕ) (c : ℝ), 0 ≤ c ∧
    Solves (ofEnd Q) P b (fun x => x.U = x.n ^ κ) (fun x => c * max (T x.n x.U) 0 + c)

end ThreeSumApsp.WordRam

end
end

section

/-!
# From a realized running time to a program with the paper's bound

A claim gives a running time `T` with `T ≤ C X`, where `X` is the bound that the paper prints, and
`RealizedWithin` gives a program that takes `c T + c` steps.  This file puts the two together.

* Bounds in several parameters, valid on a domain on which `X ≥ 1`: `exists_solves`, and
  `exists_solves_nonneg` with `exists_solves_pair` for two programs with one slope and one constant.
* Bounds `O(n^a (log n)^e)` in one size, valid for all large `n`: `solvedAt_of_realized`, and for
  every exponent `κ` of the magnitude `solvedInTime_of_claim` and `solvedInPolylogTime_of_claim`.
* An instance with numbers bounded by `n^κ` is also one with numbers bounded by `n^κ'`, `κ ≤ κ'`
  (`solvedInTimeAt_mono`), so that a bound for all `κ ≥ 1` is a bound for all `κ`
  (`solvedInTime_of_one_le`).
-/

public section

namespace ThreeSumApsp.FromClaims

open ThreeSumApsp.WordRam
open EndStatement (Instr)

/-! ## Bounds on a domain -/

/-- `c T + c ≤ (c |C| + c) X` if `T ≤ C X`, `X ≥ 1` and `c ≥ 0`. -/
private theorem mul_add_le_of_le_mul {c C T X : ℝ} (hc : 0 ≤ c) (hT : T ≤ C * X) (hX : 1 ≤ X) :
    c * T + c ≤ (c * |C| + c) * X := by
  have hCX : C * X ≤ |C| * X := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
  have hcT : c * T ≤ c * (|C| * X) := mul_le_mul_of_nonneg_left (hT.trans hCX) hc
  have hcX : c ≤ c * X := le_mul_of_one_le_right hc hX
  linarith

/-- The bound `U = N^c` on the numbers, as a real number. -/
theorem cast_pow_eq (N c : ℕ) : ((N ^ c : ℕ) : ℝ) = (N : ℝ) ^ ((c : ℕ) : ℝ) := by
  rw [Real.rpow_natCast]
  push_cast
  rfl

/-- If the running time `T` is realized, and `T ≤ C X` and `X ≥ 1` on the instances in `dom'`, whose
numbers are bounded by the `κ`-th power of the size, then a program solves them in `O(X)` steps. -/
theorem exists_solves_nonneg {prob : Problem} {size bound : prob.Inst → ℕ}
    {dom dom' : prob.Inst → Prop} {T X : prob.Inst → ℝ} (hR : RealizedWithin prob size bound dom T)
    (κ : ℕ) {C : ℝ} (hdom : ∀ x, dom' x → dom x ∧ 1 ≤ size x ∧ bound x = size x ^ κ)
    (hT : ∀ x, dom' x → T x ≤ C * X x) (hX : ∀ x, dom' x → 1 ≤ X x) :
    ∃ (P : List Instr) (b : ℕ) (K : ℝ), 0 ≤ K ∧ Solves prob P b dom' fun x => K * X x := by
  obtain ⟨P, b, c, hc, hS⟩ := hR κ
  exact ⟨P, b, c * |C| + c, by positivity,
    hS.mono le_rfl hdom fun x hx => mul_add_le_of_le_mul hc (hT x hx) (hX x hx)⟩

/-- `exists_solves_nonneg` without the sign of the constant: the form of the items with one program.
-/
theorem exists_solves {prob : Problem} {size bound : prob.Inst → ℕ} {dom dom' : prob.Inst → Prop}
    {T X : prob.Inst → ℝ} (hR : RealizedWithin prob size bound dom T) (κ : ℕ) {C : ℝ}
    (hdom : ∀ x, dom' x → dom x ∧ 1 ≤ size x ∧ bound x = size x ^ κ)
    (hT : ∀ x, dom' x → T x ≤ C * X x) (hX : ∀ x, dom' x → 1 ≤ X x) :
    ∃ (P : List Instr) (b : ℕ) (K : ℝ), Solves prob P b dom' fun x => K * X x := by
  obtain ⟨P, b, K, -, hS⟩ := exists_solves_nonneg hR κ hdom hT hX
  exact ⟨P, b, K, hS⟩

/-- Two programs, each with its slope and its constant, have one slope and one constant in common.
-/
theorem exists_solves_pair {prob₁ prob₂ : Problem} {dom₁ : prob₁.Inst → Prop}
    {dom₂ : prob₂.Inst → Prop} {X₁ : prob₁.Inst → ℝ} {X₂ : prob₂.Inst → ℝ}
    (h₁ : ∃ (P : List Instr) (b : ℕ) (K : ℝ), 0 ≤ K ∧ Solves prob₁ P b dom₁ fun x => K * X₁ x)
    (h₂ : ∃ (P : List Instr) (b : ℕ) (K : ℝ), 0 ≤ K ∧ Solves prob₂ P b dom₂ fun x => K * X₂ x)
    (hX₁ : ∀ x, dom₁ x → 1 ≤ X₁ x) (hX₂ : ∀ x, dom₂ x → 1 ≤ X₂ x) :
    ∃ (P₁ P₂ : List Instr) (b : ℕ) (K : ℝ),
      Solves prob₁ P₁ b dom₁ (fun x => K * X₁ x) ∧ Solves prob₂ P₂ b dom₂ (fun x => K * X₂ x) := by
  obtain ⟨P₁, b₁, K₁, hK₁, hS₁⟩ := h₁
  obtain ⟨P₂, b₂, K₂, hK₂, hS₂⟩ := h₂
  refine ⟨P₁, P₂, max b₁ b₂, K₁ + K₂, hS₁.mono (le_max_left _ _) (fun _ hx => hx) fun x hx => ?_,
    hS₂.mono (le_max_right _ _) (fun _ hx => hx) fun x hx => ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans (hX₁ x hx))
  · exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans (hX₂ x hx))

/-! ## Bounds in one size, for all large sizes -/

/-- From a realized running time with a bound for all large sizes to a program with that bound. -/
theorem solvedAt_of_realized {Q : EndStatement.Problem} (T : ℕ → ℝ → ℝ) (κ : ℕ)
    (hR : Realized Q T) {C a : ℝ} {e : ℕ}
    (hev : ∀ᶠ n : ℕ in Filter.atTop,
      T n ((n : ℝ) ^ ((κ : ℕ) : ℝ)) ≤ C * ((n : ℝ) ^ a * Real.log n ^ e)) :
    SolvedInTimeAt Q κ a e := by
  obtain ⟨P, b, c, hc, hS⟩ := hR κ
  have hg : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ a * Real.log n ^ e := fun n =>
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Real.log_natCast_nonneg _) _)
  -- a bound for all large `n` gives a bound for all `n`
  obtain ⟨C', hC', hb⟩ := Dominated.of_eventually_add_one hev hg
  refine solvedInTimeAt_iff.2 ⟨P, b, c * C' + c, hS.mono le_rfl (fun x hx => hx) fun x hx => ?_⟩
  have hU : ((x.U : ℕ) : ℝ) = (x.n : ℝ) ^ ((κ : ℕ) : ℝ) := by
    rw [hx]
    exact cast_pow_eq _ _
  change c * max (T x.n ((x.U : ℕ) : ℝ)) 0 + c ≤ _
  rw [hU]
  -- `c max(T, 0) + c ≤ c C' (X + 1) + c ≤ (c C' + c) (X + 1)`, where `X = n^a (log n)^e ≥ 0`
  have hcT : c * max (T x.n ((x.n : ℝ) ^ ((κ : ℕ) : ℝ))) 0 ≤
      c * (C' * ((x.n : ℝ) ^ a * Real.log x.n ^ e + 1)) :=
    mul_le_mul_of_nonneg_left (max_le (hb x.n trivial) (mul_nonneg hC' (by linarith [hg x.n]))) hc
  linarith [mul_nonneg hc (hg x.n)]

/-- A claim "solved in `O(n^a)` time on numbers of absolute value at most `n^κ`, for every `κ`", in
a reading `S` of "is solved in time T" that is realized, gives programs. -/
theorem solvedInTime_of_claim {S : (ℕ → ℝ → ℝ) → Prop} {Q : EndStatement.Problem}
    (hR : ∀ T, S T → Realized Q T) {a : ℝ} (h : Claim.SolvedAlongPow S UpperBigOPow a) :
    SolvedInTime Q a 0 := by
  intro κ
  obtain ⟨T, hT, C, hb⟩ := h κ (Nat.cast_nonneg κ)
  exact solvedAt_of_realized T κ (hR T hT) (C := C)
    (by simpa only [pow_zero, mul_one] using hb)

/-- A claim "solved in `O(n^a (log n)^{O(1)})` time on numbers of absolute value at most `n^κ`, for
every `κ`", in a reading `S` of "is solved in time T" that is realized, gives programs. -/
theorem solvedInPolylogTime_of_claim {S : (ℕ → ℝ → ℝ) → Prop} {Q : EndStatement.Problem}
    (hR : ∀ T, S T → Realized Q T) {a : ℝ} (h : Claim.SolvedAlongPow S UpperPowPolylog a) :
    SolvedInPolylogTime Q a := by
  intro κ
  obtain ⟨T, hT, C, e, hb⟩ := h κ (Nat.cast_nonneg κ)
  exact ⟨e, solvedAt_of_realized T κ (hR T hT) hb⟩

/-- The bound `U` is not in the memory: a program for numbers within `n^κ'` serves numbers within
`n^κ`, for `κ ≤ κ'`.  (At size 0, where `0^0 > 0^1`, the input is empty.) -/
theorem solvedInTimeAt_mono {Q : EndStatement.Problem} (hempty : ∀ x : Q.Instance 0, Q.input x = [])
    {κ κ' : ℕ} (hκ : κ ≤ κ') {a : ℝ} {e : ℕ} (h : SolvedInTimeAt Q κ' a e) :
    SolvedInTimeAt Q κ a e := by
  obtain ⟨P, b, C, hS⟩ := h
  refine ⟨P, b, C, fun n x hx W hW => hS n x (fun a ha => ?_) W hW⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hempty x] at ha
    cases ha
  · exact (hx a ha).trans (Nat.pow_le_pow_right hn hκ)

/-- Some claims of the paper are about `κ ≥ 1`; the items are about all `κ`. -/
theorem solvedInTime_of_one_le {Q : EndStatement.Problem}
    (hempty : ∀ x : Q.Instance 0, Q.input x = []) {a : ℝ} {e : ℕ}
    (h : ∀ κ : ℕ, 1 ≤ κ → SolvedInTimeAt Q κ a e) : SolvedInTime Q a e := by
  intro κ
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · exact solvedInTimeAt_mono hempty (Nat.zero_le 1) (h 1 le_rfl)
  · exact h κ hκ

end ThreeSumApsp.FromClaims

end
end

section

/-!
# Section 3.1: the lopsided problem in matrix language, and footnote 8

Section 3.1: "The counting version #Lop-AE-SparseTri(n,D) is also equivalent, up to polylogarithmic
factors, to [...] computing the wanted entries (XY)[I,J], (I,J) ∈ W, of a thin matrix product".
This file proves the two directions, without running times.  Of its lemmas, the programs for
Corollaries 15 and 16 use `LopInstance.numTriangles_ne_zero_iff` and `Footnote8.zero_one`; nothing
rests on the others.

* **From an instance to matrices.**  Number the at most `D` middle vertices of an instance by column
  indices (`LopInstance.MiddleAtMost.nonempty_embedding`), and let `X` and `Y` be its biadjacency
  matrices.  The Boolean product of `X` and `Y` has a 1 at `(a, b)` exactly if the pair lies in a
  triangle (`LopInstance.boolProduct_eq_one_iff_inTriangle`), and `(XY)[a,b]` is the number of
  common neighbors of `a` and `b` (`LopInstance.matX_mul_matY_apply`), which is nonzero exactly if
  the pair lies in a triangle (`LopInstance.matX_mul_matY_apply_ne_zero_iff`).  So an instance of
  #Lop-AE-SparseTri asks for the wanted entries of a thin matrix product
  (`LopInstance.isCountingAnswer_iff_isWantedEntries`), and its answer also answers Lop-AE-SparseTri
  (`LopInstance.isDetectionAnswer_of_isCountingAnswer`).
* **Footnote 8**, the converse.  The entries of a product of two 0/1 matrices are the triangle
  counts of an instance (`Footnote8.zero_one`).  The entries of a product of integer matrices with
  `β`-bit entries are combinations of the triangle counts of `4β²` instances
  (`Footnote8.entries_from_counts`): split into positive and negative parts (`Footnote8.parts`),
  write the entries in binary (`Footnote8.binary`), and multiply out (`Footnote8.product`).  Entries
  of absolute value `n^{O(1)}` have `O(log n)` bits (`Footnote8.bits`).
-/

@[expose] public section

namespace ThreeSumApsp

/-! ### The two tasks -/

/-- **Definition 14**, the task: "for every edge (a, b) ∈ W we ask for the number of triangles it
lies in".  `ans` is a correct answer to the instance `I` of #Lop-AE-SparseTri; its values outside
`W` are not constrained. -/
def LopInstance.IsCountingAnswer {n : ℕ} (I : LopInstance n) (ans : Fin n × Fin n → ℕ) : Prop :=
  ∀ q ∈ I.W, ans q = I.numTriangles q.1 q.2

/-- Section 3.1 and Theorem 5: "computing the wanted entries (XY)[I,J], (I,J) ∈ W, of a thin
matrix product".  `ans` gives the wanted entries of `XY`; its values outside `W` are not
constrained. -/
def IsWantedEntries {n D : ℕ} (X : Matrix (Fin n) (Fin D) ℤ) (Y : Matrix (Fin D) (Fin n) ℤ)
    (W : Finset (Fin n × Fin n)) (ans : Fin n × Fin n → ℤ) : Prop :=
  ∀ q ∈ W, ans q = (X * Y) q.1 q.2

/-! ### From an instance to matrices -/

open Classical in
/-- Section 3.1: "let X ∈ {0,1}^{n×D} [...] be the biadjacency [matrix] of the edges between A and M
[...], that is, X[a,v] = 1 if and only if a ∈ A and v ∈ M are adjacent [...] (padded with zeros if M
has fewer than D vertices)".  The paper leaves the numbering of the middle vertices by column
indices implicit; here it is an arbitrary injection `e` of `M` into the `D` column indices, and the
columns outside its range are the padding. -/
noncomputable def LopInstance.matX {n D : ℕ} (I : LopInstance n) (e : I.M ↪ Fin D) :
    Matrix (Fin n) (Fin D) ℤ :=
  Matrix.of fun a j => if ∃ v : I.M, e v = j ∧ I.adjA a v then 1 else 0

open Classical in
/-- Section 3.1: "Y ∈ {0,1}^{D×n} [...], Y[v,b] = 1 if and only if v ∈ M and b ∈ B are adjacent
(padded with zeros if M has fewer than D vertices)".  See `LopInstance.matX` for `e`. -/
noncomputable def LopInstance.matY {n D : ℕ} (I : LopInstance n) (e : I.M ↪ Fin D) :
    Matrix (Fin D) (Fin n) ℤ :=
  Matrix.of fun j b => if ∃ v : I.M, e v = j ∧ I.adjB v b then 1 else 0

/-- Section 3.1: "the Boolean product of X and Y", for matrices with entries 0 and 1: the entry at
`(a, b)` is 1 if `X[a,j] = Y[j,b] = 1` for some `j`, and 0 otherwise. -/
def boolProduct {n D m : ℕ} (X : Matrix (Fin n) (Fin D) ℤ) (Y : Matrix (Fin D) (Fin m) ℤ) :
    Matrix (Fin n) (Fin m) ℤ :=
  Matrix.of fun a b => if ∃ j : Fin D, X a j = 1 ∧ Y j b = 1 then 1 else 0

namespace LopInstance

variable {n D : ℕ} (I : LopInstance n) (e : I.M ↪ Fin D)

/-- Section 3.1, "(padded with zeros if M has fewer than D vertices)": a middle part of at most `D`
vertices can be numbered by column indices.  The lemmas below hold for every such numbering `e`. -/
theorem MiddleAtMost.nonempty_embedding {I : LopInstance n} (h : I.MiddleAtMost D) :
    Nonempty (I.M ↪ Fin D) :=
  Function.Embedding.nonempty_of_card_le (by simpa [MiddleAtMost] using h)

open Classical in
/-- Section 3.1: "X[a,v] = 1 if and only if a ∈ A and v ∈ M are adjacent".  The entry of `X` in the
column `e v` of the middle vertex `v`. -/
theorem matX_apply_emb (a : Fin n) (v : I.M) :
    I.matX e a (e v) = if I.adjA a v then 1 else 0 := by
  simp [matX]

open Classical in
/-- Section 3.1: "Y[v,b] = 1 if and only if v ∈ M and b ∈ B are adjacent".  The entry of `Y` in the
row `e v` of the middle vertex `v`. -/
theorem matY_apply_emb (v : I.M) (b : Fin n) :
    I.matY e (e v) b = if I.adjB v b then 1 else 0 := by
  simp [matY]

/-- Section 3.1, "(padded with zeros if M has fewer than D vertices)": a column of `X` that belongs
to no middle vertex is zero. -/
theorem matX_apply_of_notMem_range (a : Fin n) {j : Fin D} (hj : j ∉ Set.range e) :
    I.matX e a j = 0 :=
  if_neg fun ⟨v, hv, _⟩ => hj ⟨v, hv⟩

open Classical in
/-- The number of triangles through a pair, as the number of elements of a finite set. -/
theorem numTriangles_eq_card (a b : Fin n) :
    I.numTriangles a b = (Finset.univ.filter fun v : I.M => I.adjA a v ∧ I.adjB v b).card := by
  rw [numTriangles, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp [commonNeighbors]

/-- A pair lies in a triangle exactly if its number of triangles is not zero. -/
theorem numTriangles_ne_zero_iff (a b : Fin n) : I.numTriangles a b ≠ 0 ↔ I.InTriangle a b := by
  classical
  rw [numTriangles_eq_card, Finset.card_ne_zero, Finset.filter_nonempty_iff]
  simp [InTriangle]

/-- Section 3.1: "Lop-AE-SparseTri(n,D) asks for the entries of the Boolean product of X and Y at
the positions in W".  The entry at `(a, b)` is 1 exactly if the pair lies in a triangle. -/
theorem boolProduct_eq_one_iff_inTriangle (a b : Fin n) :
    boolProduct (I.matX e) (I.matY e) a b = 1 ↔ I.InTriangle a b := by
  classical
  simp only [boolProduct, Matrix.of_apply, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
  constructor
  · rintro ⟨j, hX, hY⟩
    -- A column in which `X` has an entry 1 belongs to a middle vertex.
    obtain ⟨v, rfl⟩ : j ∈ Set.range e := by
      by_contra hj
      simp [I.matX_apply_of_notMem_range e a hj] at hX
    exact ⟨v, by simpa [I.matX_apply_emb] using hX, by simpa [I.matY_apply_emb] using hY⟩
  · rintro ⟨v, hA, hB⟩
    exact ⟨e v, by simp [I.matX_apply_emb, hA], by simp [I.matY_apply_emb, hB]⟩

/-- Section 3.1: "#Lop-AE-SparseTri(n,D) asks for the corresponding entries of the product of X and
Y over the integers"; proof of Corollary 15: "the entries (XY)[a,b] [...] are the numbers of common
neighbors". -/
theorem matX_mul_matY_apply (a b : Fin n) :
    (I.matX e * I.matY e) a b = (I.numTriangles a b : ℤ) := by
  classical
  rw [Matrix.mul_apply, I.numTriangles_eq_card, Finset.card_filter, Nat.cast_sum]
  -- Only the columns of the middle vertices matter.
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) fun j _ hj => by
    rw [I.matX_apply_of_notMem_range e a (by simpa using hj), zero_mul], Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [I.matX_apply_emb, I.matY_apply_emb]
  by_cases hA : I.adjA a v <;> by_cases hB : I.adjB v b <;> simp [hA, hB]

/-- Proof of Corollary 15: "and they are nonzero exactly for the query pairs that lie in a
triangle". -/
theorem matX_mul_matY_apply_ne_zero_iff (a b : Fin n) :
    (I.matX e * I.matY e) a b ≠ 0 ↔ I.InTriangle a b := by
  rw [LopInstance.matX_mul_matY_apply, Ne, Nat.cast_eq_zero]
  exact I.numTriangles_ne_zero_iff a b

/-- Section 3.1, "In the language of Section 2, W is the set of wanted positions": the correct
answers to an instance of #Lop-AE-SparseTri are exactly the wanted entries of the thin product of
its two biadjacency matrices. -/
theorem isCountingAnswer_iff_isWantedEntries (ans : Fin n × Fin n → ℕ) :
    I.IsCountingAnswer ans ↔ IsWantedEntries (I.matX e) (I.matY e) I.W (fun q => (ans q : ℤ)) := by
  simp only [LopInstance.IsCountingAnswer, IsWantedEntries, LopInstance.matX_mul_matY_apply,
    Nat.cast_inj]

/-- Proof of Corollary 15: a correct answer to the counting problem gives a correct answer to the
detection problem (Corollaries 15 and 16 solve both at once). -/
theorem isDetectionAnswer_of_isCountingAnswer (ans : Fin n × Fin n → ℕ)
    (h : I.IsCountingAnswer ans) :
    I.IsDetectionAnswer (fun q => decide (ans q ≠ 0)) := by
  intro q hq
  rw [decide_eq_true_iff, h q hq]
  exact I.numTriangles_ne_zero_iff q.1 q.2

end LopInstance

/-! ### Footnote 8 -/

/-- Footnote 8: the positive part of an integer matrix, entry by entry `max(x, 0)`. -/
def matPos {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) : Matrix (Fin n) (Fin m) ℤ :=
  Matrix.of fun i j => max (X i j) 0

/-- Footnote 8: the negative part of an integer matrix, entry by entry `max(-x, 0)`, so that
`X = matPos X - matNeg X`. -/
def matNeg {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) : Matrix (Fin n) (Fin m) ℤ :=
  Matrix.of fun i j => max (-(X i j)) 0

/-- Footnote 8: "write their entries in binary, X = ∑_i 2^i X_i [...] with 0/1 matrices X_i".
`matBit X i` is `X_i`: its entries are the binary digits of weight `2^i` of the entries of `X` (used
for matrices with entries `≥ 0`). -/
def matBit {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) (i : ℕ) : Matrix (Fin n) (Fin m) ℤ :=
  Matrix.of fun a j => X a j / 2 ^ i % 2

/-- The instance that two matrices describe has the `D` column indices as its middle part. -/
theorem LopInstance.ofMatrices_middleAtMost {n D : ℕ} (X : Matrix (Fin n) (Fin D) ℤ)
    (Y : Matrix (Fin D) (Fin n) ℤ) (W : Finset (Fin n × Fin n)) :
    (LopInstance.ofMatrices X Y W).MiddleAtMost D :=
  (Fintype.card_fin D).le

/-- Footnote 8, first sentence: "An instance of #Lop-AE-SparseTri(n,D) asks for the wanted entries
of a thin matrix product of two 0/1 matrices."  Conversely to `LopInstance.matX_mul_matY_apply`: the
entries of a product of two 0/1 matrices are the triangle counts of the instance `ofMatrices X Y W`,
whatever `W` is. -/
theorem Footnote8.zero_one {n D : ℕ} (X : Matrix (Fin n) (Fin D) ℤ) (Y : Matrix (Fin D) (Fin n) ℤ)
    (W : Finset (Fin n × Fin n)) (hX : ∀ a j, X a j = 0 ∨ X a j = 1)
    (hY : ∀ j b, Y j b = 0 ∨ Y j b = 1) (a b : Fin n) :
    (X * Y) a b = ((LopInstance.ofMatrices X Y W).numTriangles a b : ℤ) := by
  classical
  rw [Matrix.mul_apply, LopInstance.numTriangles_eq_card, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases hX a j with hx | hx <;> rcases hY j b with hy | hy <;>
    simp [LopInstance.ofMatrices, hx, hy]

/-- Footnote 8: "split each matrix into its positive and negative parts". -/
theorem Footnote8.parts {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) :
    X = matPos X - matNeg X := by
  ext i j
  simp only [matPos, matNeg, Matrix.sub_apply, Matrix.of_apply]
  omega

/-- `x mod 2^β` is the sum of the last `β` binary digits of `x`, with their weights. -/
private theorem emod_two_pow_eq_sum_digits (x : ℤ) (β : ℕ) :
    x % 2 ^ β = ∑ i ∈ Finset.range β, 2 ^ i * (x / 2 ^ i % 2) := by
  induction β with
  | zero => simp
  | succ β ih =>
    have h : x / (2 ^ β * 2) = x / 2 ^ β / 2 := (Int.ediv_ediv_of_nonneg (by positivity)).symm
    rw [Finset.sum_range_succ, ← ih, pow_succ, Int.emod_def, Int.emod_def x (2 ^ β),
      Int.emod_def (x / 2 ^ β), h]
    ring

/-- Footnote 8: "write their entries in binary, X = ∑_i 2^i X_i", for a matrix with entries in
`[0, 2^β)`. -/
theorem Footnote8.binary {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) (β : ℕ)
    (hX : ∀ a j, 0 ≤ X a j ∧ X a j < 2 ^ β) :
    X = ∑ i ∈ Finset.range β, (2 : ℤ) ^ i • matBit X i := by
  ext a j
  rw [Matrix.sum_apply]
  simp only [Matrix.smul_apply, matBit, Matrix.of_apply, smul_eq_mul]
  rw [← emod_two_pow_eq_sum_digits, Int.emod_eq_of_lt (hX a j).1 (hX a j).2]

/-- Footnote 8: "with 0/1 matrices X_i". -/
theorem matBit_eq_zero_or_one {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) (i : ℕ) (a : Fin n)
    (j : Fin m) : matBit X i a j = 0 ∨ matBit X i a j = 1 := by
  simp only [matBit, Matrix.of_apply]
  omega

/-- Footnote 8: "Then XY = ∑_{i,j} 2^{i+j} X_i Y_j", for matrices with entries in `[0, 2^β)`. -/
theorem Footnote8.product {n D m : ℕ} (X : Matrix (Fin n) (Fin D) ℤ) (Y : Matrix (Fin D) (Fin m) ℤ)
    (β : ℕ) (hX : ∀ a j, 0 ≤ X a j ∧ X a j < 2 ^ β) (hY : ∀ j b, 0 ≤ Y j b ∧ Y j b < 2 ^ β) :
    X * Y = ∑ i ∈ Finset.range β, ∑ j ∈ Finset.range β,
      (2 : ℤ) ^ (i + j) • (matBit X i * matBit Y j) := by
  conv_lhs => rw [Footnote8.binary X β hX, Footnote8.binary Y β hY]
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_add]

/-- Footnote 8 for matrices with entries in `[0, 2^β)`: every entry of the product is a combination
of the triangle counts of the `β²` instances given by a binary digit of `X` and one of `Y`. -/
private theorem mul_apply_eq_sum_numTriangles {n D : ℕ} (X : Matrix (Fin n) (Fin D) ℤ)
    (Y : Matrix (Fin D) (Fin n) ℤ) (W : Finset (Fin n × Fin n)) (β : ℕ)
    (hX : ∀ a j, 0 ≤ X a j ∧ X a j < 2 ^ β) (hY : ∀ j b, 0 ≤ Y j b ∧ Y j b < 2 ^ β) (a b : Fin n) :
    (X * Y) a b = ∑ i ∈ Finset.range β, ∑ j ∈ Finset.range β, (2 : ℤ) ^ (i + j) *
      ((LopInstance.ofMatrices (matBit X i) (matBit Y j) W).numTriangles a b : ℤ) := by
  rw [Footnote8.product X Y β hX hY, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, Footnote8.zero_one _ _ W (matBit_eq_zero_or_one X i)
    (matBit_eq_zero_or_one Y j)]

/-- The two parts of a matrix with entries of absolute value less than `2^β` have entries in
`[0, 2^β)`. -/
private theorem matPos_matNeg_lt {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) {β : ℕ}
    (hX : ∀ a j, |X a j| < 2 ^ β) :
    (∀ a j, 0 ≤ matPos X a j ∧ matPos X a j < 2 ^ β) ∧
      ∀ a j, 0 ≤ matNeg X a j ∧ matNeg X a j < 2 ^ β := by
  have hpow : (0 : ℤ) < 2 ^ β := by positivity
  exact ⟨fun a j => ⟨le_max_right _ _, max_lt ((le_abs_self _).trans_lt (hX a j)) hpow⟩,
    fun a j => ⟨le_max_right _ _, max_lt ((neg_le_abs _).trans_lt (hX a j)) hpow⟩⟩

/-- Footnote 8, conclusion: "so a product with b-bit entries costs O(b²) instances
of #Lop-AE-SparseTri(n,D) with the same query pairs W".  (The paper's `b` is `β` here.)  For
matrices with entries of absolute value less than `2^β`, every entry of `XY` is the sum, with
weights `2^{i+j}` and signs +, −, −, +, of the triangle counts of the `4β²` instances given by a
binary digit of the positive or negative part of `X` and one of `Y`, all with the same `W`. -/
theorem Footnote8.entries_from_counts {n D : ℕ} (X : Matrix (Fin n) (Fin D) ℤ)
    (Y : Matrix (Fin D) (Fin n) ℤ) (W : Finset (Fin n × Fin n)) (β : ℕ)
    (hX : ∀ a j, |X a j| < 2 ^ β) (hY : ∀ j b, |Y j b| < 2 ^ β) (a b : Fin n) :
    (X * Y) a b = ∑ i ∈ Finset.range β, ∑ j ∈ Finset.range β, (2 : ℤ) ^ (i + j) *
      (((LopInstance.ofMatrices (matBit (matPos X) i) (matBit (matPos Y) j) W).numTriangles
          a b : ℤ)
        - ((LopInstance.ofMatrices (matBit (matPos X) i) (matBit (matNeg Y) j) W).numTriangles
            a b : ℤ)
        - ((LopInstance.ofMatrices (matBit (matNeg X) i) (matBit (matPos Y) j) W).numTriangles
            a b : ℤ)
        + ((LopInstance.ofMatrices (matBit (matNeg X) i) (matBit (matNeg Y) j) W).numTriangles
            a b : ℤ)) := by
  obtain ⟨hXpos, hXneg⟩ := matPos_matNeg_lt X hX
  obtain ⟨hYpos, hYneg⟩ := matPos_matNeg_lt Y hY
  -- `XY` is a signed sum of the four products of a part of `X` and a part of `Y`.
  conv_lhs => rw [Footnote8.parts X, Footnote8.parts Y]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.sub_apply]
  rw [mul_apply_eq_sum_numTriangles _ _ W β hXpos hYpos,
    mul_apply_eq_sum_numTriangles _ _ W β hXpos hYneg,
    mul_apply_eq_sum_numTriangles _ _ W β hXneg hYpos,
    mul_apply_eq_sum_numTriangles _ _ W β hXneg hYneg]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Footnote 8 with the sentence it belongs to, "matrices [...] whose entries have absolute value
n^{O(1)}": an integer of absolute value at most `n^c` has `β = ⌊c log₂ n⌋ + 1` bits, that is,
`O(log n)`, so that "O(b²) instances" is a polylogarithmic number. -/
theorem Footnote8.bits {n : ℕ} {c : ℝ} (hn : 1 ≤ n) (x : ℤ)
    (hx : ((|x| : ℤ) : ℝ) ≤ (n : ℝ) ^ c) :
    |x| < 2 ^ (⌊c * Real.logb 2 n⌋₊ + 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : ((|x| : ℤ) : ℝ) < (2 : ℝ) ^ (⌊c * Real.logb 2 n⌋₊ + 1) :=
    calc ((|x| : ℤ) : ℝ) ≤ (n : ℝ) ^ c := hx
      _ = (2 : ℝ) ^ (c * Real.logb 2 n) := by
          rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hn0]
      _ < (2 : ℝ) ^ ((⌊c * Real.logb 2 n⌋₊ + 1 : ℕ) : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by exact_mod_cast Nat.lt_floor_add_one _)
      _ = (2 : ℝ) ^ (⌊c * Real.logb 2 n⌋₊ + 1) := Real.rpow_natCast _ _
  exact_mod_cast hlt

end ThreeSumApsp

end
end

section

/-!
# Powers of the logarithm as powers of n with an exponent that tends to 0

`(log n)^e = n^{e log log n / log n}` for `n ≥ 3`, and `log log n / log n` tends to 0.  So
`n^a (log n)^e ≤ n^{a + η(n)}` for all `n ≥ 1` (`rpow_mul_log_pow_le`), with one function
`η = logExponent e` that tends to 0 (`tendsto_logExponent`).
-/

@[expose] public section

namespace ThreeSumApsp

open Filter

/-- The exponent `e log log n / log n`, and 0 for `n < 3`. -/
noncomputable def logExponent (e n : ℕ) : ℝ :=
  if 3 ≤ n then (e : ℝ) * (Real.log (Real.log n) / Real.log n) else 0

/-- The exponent tends to 0. -/
theorem tendsto_logExponent (e : ℕ) : Tendsto (logExponent e) atTop (nhds 0) := by
  have hdiv : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa using this
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => (e : ℝ) * (Real.log (Real.log n) / Real.log n)) atTop
      (nhds 0) := by
    have := (hdiv.comp hlog).const_mul (e : ℝ)
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  simp [logExponent, hn]

/-- `n^a (log n)^e ≤ n^{a + η(n)}` for all `n ≥ 1`, where `η(n) = logExponent e n` is the exponent
above, which tends to 0. -/
theorem rpow_mul_log_pow_le (a : ℝ) (e : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ a * Real.log n ^ e ≤ (n : ℝ) ^ (a + logExponent e n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  by_cases h3 : 3 ≤ n
  · have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast h3
    have hlog : 1 < Real.log n := by
      rw [Real.lt_log_iff_exp_lt hn0]
      have := Real.exp_one_lt_d9
      linarith
    have hlog0 : 0 < Real.log n := by linarith
    rw [Real.rpow_add hn0]
    refine mul_le_mul_of_nonneg_left (le_of_eq ?_) (Real.rpow_nonneg hn0.le _)
    simp only [logExponent, h3, if_true]
    rw [Real.rpow_def_of_pos hn0, ← Real.rpow_natCast, Real.rpow_def_of_pos hlog0]
    congr 1
    field_simp
  · have hle : Real.log n ≤ 1 := by
      have hn2 : (n : ℝ) ≤ 2 := by exact_mod_cast (by omega : n ≤ 2)
      have hlog2 : Real.log n ≤ Real.log 2 := Real.log_le_log hn0 hn2
      have := Real.log_two_lt_d9
      linarith
    have hge : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    simp only [logExponent, h3, if_false, add_zero]
    calc (n : ℝ) ^ a * Real.log n ^ e ≤ (n : ℝ) ^ a * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ hge hle) (Real.rpow_nonneg hn0.le _)
      _ = (n : ℝ) ^ a := mul_one _

end ThreeSumApsp

end
end
