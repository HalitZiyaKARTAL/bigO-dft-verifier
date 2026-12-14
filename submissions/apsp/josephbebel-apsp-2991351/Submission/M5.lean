import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Int.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Order.Zorn
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Submission.EndStatement
import Submission.M4

set_option autoImplicit true
set_option maxHeartbeats 800000

/-
Copyright (c) 2026 Jeroen Zuiddam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeroen Zuiddam
-/

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

noncomputable def logTerm (z : ℝ) (k : ℕ) : ℝ :=
  2 * z ^ (2*k+1) / (2*(k : ℝ)+1)

/-- Truncation bounds for the odd series used by the interval verifier. -/
theorem logSeriesBounds (z : ℝ) (hz : 0 ≤ z) (hlt : z < 1) (N : ℕ) :
    let truncated := ∑ k ∈ Finset.range N, logTerm z k
    truncated ≤ Real.log (1+z) - Real.log (1-z) ∧
    Real.log (1+z) - Real.log (1-z) ≤
      truncated + 2*z^(2*N+1) / ((2*(N : ℝ)+1)*(1-z^2)) := by
  have series : HasSum (logTerm z) (Real.log (1+z) - Real.log (1-z)) := by
    have ha : |z| < 1 := by simpa [abs_of_nonneg hz] using hlt
    convert Real.hasSum_log_sub_log_of_abs_lt_one ha using 1
    ext k
    simp only [logTerm]
    ring
  have rem := series.summable.sum_add_tsum_nat_add N
  rw [series.tsum_eq] at rem
  dsimp
  rw [← rem]
  constructor
  · exact le_add_of_nonneg_right (tsum_nonneg fun k => by unfold logTerm; positivity)
  · apply add_le_add_right
    have hsq : z^2 < 1 := by nlinarith [mul_nonneg hz (sub_nonneg.mpr hlt.le)]
    let C := 2*z^(2*N+1)/(2*(N : ℝ)+1)
    have geo := (hasSum_geometric_of_lt_one (show 0 ≤ z^2 by positivity) hsq).mul_left C
    rw [show 2*z^(2*N+1)/((2*(N : ℝ)+1)*(1-z^2)) = C * (1-z^2)⁻¹ by
      simp [C, div_eq_mul_inv, mul_inv_rev, mul_comm, mul_left_comm]]
    rw [← geo.tsum_eq]
    apply Summable.tsum_le_tsum _ ((summable_nat_add_iff N).2 series.summable) geo.summable
    intro k
    unfold logTerm
    rw [show 2*(k+N)+1 = (2*N+1)+2*k by omega, pow_add, pow_mul]
    calc
      _ ≤ (2 * (z^(2*N+1) * (z^2)^k)) / (2*(N : ℝ)+1) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        push_cast
        linarith [show 0 ≤ (k : ℝ) by positivity]
      _ = _ := by dsimp [C]; ring

/-- Enclosure on the normalized interval used by the rational verifier. -/
theorem logUnitBounds (y : ℝ) (hy₁ : 1 ≤ y) (N : ℕ) :
    let z := (y-1)/(y+1)
    let truncated := ∑ k ∈ Finset.range N, logTerm z k
    truncated ≤ Real.log y ∧ Real.log y ≤
      truncated + 2*z^(2*N+1) / ((2*(N : ℝ)+1)*(1-z^2)) := by
  let z := (y-1)/(y+1)
  have hd : 0 < y+1 := by linarith
  have hz : 0 ≤ z := div_nonneg (by linarith) hd.le
  have hz₁ : z < 1 := (div_lt_iff₀ hd).2 (by linarith)
  have hratio : (1+z)/(1-z) = y := by
    apply (div_eq_iff (by linarith : 1-z ≠ 0)).2
    dsimp [z]
    field_simp
    ring
  have hlog : Real.log (1+z) - Real.log (1-z) = Real.log y := by
    rw [← Real.log_div (by linarith : 1+z ≠ 0) (by linarith : 1-z ≠ 0), hratio]
  simpa only [hlog] using logSeriesBounds z hz hz₁ N

def roundDown (scale : ℕ) (x : ℚ) : ℚ :=
  (⌊x * scale⌋ : ℤ) / scale

def roundUp (scale : ℕ) (x : ℚ) : ℚ :=
  -roundDown scale (-x)

theorem roundDown_le (scale : ℕ) (hs : 0 < scale) (x : ℚ) :
    roundDown scale x ≤ x := by
  unfold roundDown
  exact (div_le_iff₀ (by exact_mod_cast hs)).2 (Int.floor_le _)

theorem le_roundUp (scale : ℕ) (hs : 0 < scale) (x : ℚ) :
    x ≤ roundUp scale x := by
  unfold roundUp
  linarith [roundDown_le scale hs (-x)]

private def logPartialSum (N : ℕ) (z : ℚ) : ℚ :=
  ((List.range N).map fun (k : ℕ) => 2*z^(2*k+1)/(2*(k : ℚ)+1)).sum

private theorem logPartialSum_eq (N : ℕ) (z : ℚ) :
    logPartialSum N z = ∑ k ∈ Finset.range N, 2*z^(2*k+1)/(2*(k : ℚ)+1) := by
  induction N with
  | zero => simp [logPartialSum]
  | succ N ih =>
    unfold logPartialSum at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

def logUnitInterval (scale N : ℕ) (y : ℚ) : ℚ × ℚ :=
  let z := (y-1)/(y+1)
  let truncated := logPartialSum N z
  let tail := 2*z^(2*N+1)/((2*(N : ℚ)+1)*(1-z^2))
  (roundDown scale truncated, roundUp scale (truncated+tail))

/-- The rational endpoints produced by the normalized logarithm evaluator
enclose the real logarithm. -/
theorem logUnitInterval_sound (scale N : ℕ) (hs : 0 < scale) (y : ℚ) (hy : 1 ≤ y) :
    ((logUnitInterval scale N y).1 : ℝ) ≤ Real.log (y : ℝ) ∧
    Real.log (y : ℝ) ≤ ((logUnitInterval scale N y).2 : ℝ) := by
  have hb := logUnitBounds (y : ℝ) (by exact_mod_cast hy) N
  unfold logUnitInterval
  simp only [logPartialSum_eq]
  constructor
  · apply le_trans (Rat.cast_le.mpr (roundDown_le scale hs _))
    push_cast
    exact hb.1
  · apply le_trans _ (Rat.cast_le.mpr (le_roundUp scale hs _))
    push_cast
    exact hb.2

/-- Rescale a normalized log using a supplied interval for the logarithm of two. -/
def logReducedIntervalWithTwo (scale N : ℕ) (two : ℚ × ℚ) (y : ℚ) (e : ℤ) : ℚ × ℚ :=
  let (lo, hi) := logUnitInterval scale N y
  let (twoLo, twoHi) := two
  let prodLo := roundDown scale (min (e*twoLo) (e*twoHi))
  let prodHi := roundUp scale (max (e*twoLo) (e*twoHi))
  (roundDown scale (lo+prodLo), roundUp scale (hi+prodHi))

/-- Lift normalized logarithm bounds through power-of-two scaling, including
negative scaling exponents. Each arithmetic operation rounds outwards. -/
def logReducedInterval (scale N : ℕ) (y : ℚ) (e : ℤ) : ℚ × ℚ :=
  logReducedIntervalWithTwo scale N (logUnitInterval scale N 2) y e

theorem logReducedInterval_sound (scale N : ℕ) (hs : 0 < scale)
    (y : ℚ) (hy : 1 ≤ y) (e : ℤ) :
    ((logReducedInterval scale N y e).1 : ℝ) ≤ Real.log ((y : ℝ)*2^e) ∧
    Real.log ((y : ℝ)*2^e) ≤ ((logReducedInterval scale N y e).2 : ℝ) := by
  obtain ⟨yl, yh⟩ := logUnitInterval_sound scale N hs y hy
  obtain ⟨tl, th⟩ := logUnitInterval_sound scale N hs 2 (by norm_num)
  norm_num only [Rat.cast_ofNat] at tl th
  have ypos : 0 < (y : ℝ) := by exact_mod_cast (show 0 < y by linarith)
  rw [Real.log_mul ypos.ne' (by positivity : (2 : ℝ)^e ≠ 0), Real.log_zpow]
  have downR (q : ℚ) : (roundDown scale q : ℝ) ≤ (q : ℝ) :=
    Rat.cast_le.mpr (roundDown_le scale hs q)
  have upR (q : ℚ) : (q : ℝ) ≤ (roundUp scale q : ℝ) :=
    Rat.cast_le.mpr (le_roundUp scale hs q)
  have product :
      ((min ((e : ℚ)*(logUnitInterval scale N 2).1)
             ((e : ℚ)*(logUnitInterval scale N 2).2) : ℚ) : ℝ) ≤ e * Real.log 2 ∧
      e * Real.log 2 ≤
        ((max ((e : ℚ)*(logUnitInterval scale N 2).1)
              ((e : ℚ)*(logUnitInterval scale N 2).2) : ℚ) : ℝ) := by
    push_cast
    rcases le_total (0 : ℝ) (e : ℝ) with h | h
    · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left tl h),
        (mul_le_mul_of_nonneg_left th h).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left th h),
        (mul_le_mul_of_nonpos_left tl h).trans (le_max_left _ _)⟩
  unfold logReducedInterval logReducedIntervalWithTwo
  dsimp
  constructor
  · apply (downR _).trans
    push_cast
    exact add_le_add yl ((downR _).trans product.1)
  · apply le_trans _ (upR _)
    push_cast
    exact add_le_add yh (product.2.trans (upR _))

/-- Literal endpoints for the fixed certificate precision. -/
def certificateLogTwo : ℚ × ℚ :=
  (6864597183463434168892683891 / 9903520314283042199192993792,
   54916777467707473351141471129 / 79228162514264337593543950336)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The shared log-two constant agrees with the Python evaluator. -/
theorem logTwoInterval_exact : logUnitInterval (2^96) 32 2 = certificateLogTwo := by
  simp only [logUnitInterval, logPartialSum_eq, roundDown, roundUp,
    Finset.sum_range_succ, Finset.sum_range_zero, certificateLogTwo]
  decide +kernel

/-- Reuse the checked dyadic log-two endpoints in each certificate logarithm. -/
def certificateLogReducedInterval (y : ℚ) (e : ℤ) : ℚ × ℚ :=
  logReducedIntervalWithTwo (2^96) 32 certificateLogTwo y e

@[cbv_eval] theorem certificateLogReducedInterval_eq (y : ℚ) (e : ℤ) :
    logReducedInterval (2^96) 32 y e = certificateLogReducedInterval y e := by
  simp only [logReducedInterval, certificateLogReducedInterval, logTwoInterval_exact]

end APSP.PriceCertificate

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

structure Interval where
  lo : ℚ
  hi : ℚ

namespace Interval

def Contains (a : Interval) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

def point (x : ℚ) : Interval := ⟨x, x⟩

theorem point_sound (x : ℚ) : (point x).Contains (x : ℝ) := ⟨le_rfl, le_rfl⟩

def enclose (scale : ℕ) (lo hi : ℚ) : Interval :=
  ⟨roundDown scale lo, roundUp scale hi⟩

theorem enclose_sound (scale : ℕ) (hs : 0 < scale) (lo hi : ℚ) (x : ℝ)
    (hl : (lo : ℝ) ≤ x) (hh : x ≤ (hi : ℝ)) : (enclose scale lo hi).Contains x :=
  ⟨(Rat.cast_le.mpr (roundDown_le scale hs lo)).trans hl,
    hh.trans (Rat.cast_le.mpr (le_roundUp scale hs hi))⟩

def add (scale : ℕ) (a b : Interval) : Interval :=
  enclose scale (a.lo+b.lo) (a.hi+b.hi)

def neg (a : Interval) : Interval := ⟨-a.hi, -a.lo⟩

def mul (scale : ℕ) (a b : Interval) : Interval :=
  enclose scale (min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)))
    (max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi)))

def inv (scale : ℕ) (a : Interval) : Interval :=
  enclose scale a.hi⁻¹ a.lo⁻¹

def div (scale : ℕ) (a b : Interval) : Interval := mul scale a (inv scale b)

theorem add_sound (scale : ℕ) (hs : 0 < scale) {a b : Interval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (add scale a b).Contains (x+y) := by
  apply enclose_sound scale hs <;> push_cast
  · exact add_le_add hx.1 hy.1
  · exact add_le_add hx.2 hy.2

theorem neg_sound {a : Interval} {x : ℝ} (hx : a.Contains x) : a.neg.Contains (-x) := by
  unfold Contains neg
  push_cast
  exact ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩

private theorem between_mul {l t h : ℝ} (hl : l ≤ t) (hh : t ≤ h) (c : ℝ) :
    min (l*c) (h*c) ≤ t*c ∧ t*c ≤ max (l*c) (h*c) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right hl hc),
      (mul_le_mul_of_nonneg_right hh hc).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right hh hc),
      (mul_le_mul_of_nonpos_right hl hc).trans (le_max_left _ _)⟩

private theorem reciprocal_antitone_negative {a b : ℝ} (hb : b < 0) (hab : a ≤ b) :
    b⁻¹ ≤ a⁻¹ := by
  simpa only [inv_neg, neg_le_neg_iff] using
    (inv_anti₀ (neg_pos.mpr hb) (neg_le_neg hab))

theorem mul_sound (scale : ℕ) (hs : 0 < scale) {a b : Interval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (mul scale a b).Contains (x*y) := by
  have atLo := between_mul hy.1 hy.2 (a.lo : ℝ)
  have atHi := between_mul hy.1 hy.2 (a.hi : ℝ)
  simp only [mul_comm _ (a.lo : ℝ), mul_comm _ (a.hi : ℝ)] at atLo atHi
  have atY := between_mul hx.1 hx.2 y
  apply enclose_sound scale hs <;> push_cast
  · exact (min_le_min atLo.1 atHi.1).trans atY.1
  · exact atY.2.trans (max_le_max atLo.2 atHi.2)

theorem inv_sound (scale : ℕ) (hs : 0 < scale) {a : Interval} {x : ℝ}
    (hx : a.Contains x) (hnz : 0 < a.lo ∨ a.hi < 0) : (inv scale a).Contains x⁻¹ := by
  apply enclose_sound scale hs <;> push_cast
  · rcases hnz with hp | hn
    · exact inv_anti₀ ((Rat.cast_pos.mpr hp).trans_le hx.1) hx.2
    · exact reciprocal_antitone_negative (Rat.cast_lt_zero.mpr hn) hx.2
  · rcases hnz with hp | hn
    · exact inv_anti₀ (Rat.cast_pos.mpr hp) hx.1
    · exact reciprocal_antitone_negative (hx.2.trans_lt (Rat.cast_lt_zero.mpr hn)) hx.1

theorem div_sound (scale : ℕ) (hs : 0 < scale) {a b : Interval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) (hnz : 0 < b.lo ∨ b.hi < 0) :
    (div scale a b).Contains (x/y) := by
  rw [div_eq_mul_inv]
  exact mul_sound scale hs hx (inv_sound scale hs hy hnz)

end Interval

def reducedLogInterval (scale terms : ℕ) (mantissa : ℚ) (exponent : ℤ) : Interval :=
  let endpoints := logReducedInterval scale terms mantissa exponent
  ⟨endpoints.1, endpoints.2⟩

theorem reducedLogInterval_sound (scale terms : ℕ) (hs : 0 < scale)
    (mantissa : ℚ) (hm : 1 ≤ mantissa) (exponent : ℤ) (value : ℚ)
    (reconstruct : (value : ℝ) = (mantissa : ℝ) * 2^exponent) :
    (reducedLogInterval scale terms mantissa exponent).Contains (Real.log (value : ℝ)) := by
  rw [reconstruct]
  exact logReducedInterval_sound scale terms hs mantissa hm exponent

/-- Entropy calculation using the same signed interval arithmetic as the certificate. -/
def entropyInterval (scale : ℕ) (p : ℚ) (logP logComplement : Interval) : Interval :=
  if p = 0 ∨ p = 1 then Interval.point 0
  else
    Interval.add scale (Interval.mul scale (Interval.point (-p)) logP)
      (Interval.mul scale (Interval.point (-(1-p))) logComplement)

theorem entropyInterval_sound (scale : ℕ) (hs : 0 < scale) (p : ℚ)
    {logP logComplement : Interval}
    (hp : logP.Contains (Real.log (p : ℝ)))
    (hc : logComplement.Contains (Real.log (1-(p : ℝ)))) :
    (entropyInterval scale p logP logComplement).Contains
      (-(p : ℝ)*Real.log (p : ℝ) - (1-(p : ℝ))*Real.log (1-(p : ℝ))) := by
  unfold entropyInterval
  split
  next h =>
    rcases h with rfl | rfl <;> norm_num [Interval.point, Interval.Contains]
  next _ =>
    have bound := Interval.add_sound scale hs
      (Interval.mul_sound scale hs (Interval.point_sound (-p)) hp)
      (Interval.mul_sound scale hs (Interval.point_sound (-(1-p))) hc)
    push_cast at bound
    simpa only [sub_eq_add_neg, neg_mul] using bound

end APSP.PriceCertificate

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

/-- The entropy cross-majorant uses natural logs before normalization. -/
theorem log_term_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    x * (Real.log y - Real.log x) ≤ y - x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simpa using hy.le
  · have hdiv := Real.log_le_sub_one_of_pos (div_pos hy h)
    rw [Real.log_div hy.ne' h.ne'] at hdiv
    calc
      _ ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left hdiv hx
      _ = y - x := by field_simp

/-- Cross-entropy dominates binary entropy including the two endpoint profiles. -/
theorem binaryEntropy_bound (t y : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hy₀ : 0 < y) (hy₁ : y < 1) :
    -t * Real.log t - (1 - t) * Real.log (1 - t) ≤
      -t * Real.log y - (1 - t) * Real.log (1 - y) := by
  have h₁ := log_term_bound t y ht₀ hy₀
  have h₂ := log_term_bound (1 - t) (1 - y) (sub_nonneg.mpr ht₁) (sub_pos.mpr hy₁)
  linarith only [h₁, h₂]

/-- The dyadic reference probability can be any interior real value.
The right side is affine in the population and selected counts. -/
theorem binomialEntropy_bound (n k y : ℝ) (hk : 0 ≤ k) (hkn : k ≤ n)
    (hy₀ : 0 < y) (hy₁ : y < 1) :
    n * (-(k / n) * Real.log (k / n) -
      (1 - k / n) * Real.log (1 - k / n)) ≤
      -k * Real.log y - (n - k) * Real.log (1 - y) := by
  rcases (hk.trans hkn).eq_or_lt with h | hn
  · have hk₀ : k = 0 := le_antisymm (hkn.trans h.ge) hk
    simp [← h, hk₀]
  · have bound := binaryEntropy_bound (k / n) y (div_nonneg hk hn.le)
        ((div_le_iff₀ hn).2 (by simpa using hkn)) hy₀ hy₁
    have weighted := mul_le_mul_of_nonneg_left bound hn.le
    have split : n * (k / n) = k := by field_simp
    calc
      _ ≤ n * (-(k / n) * Real.log y - (1 - k / n) * Real.log (1 - y)) := weighted
      _ = _ := by
        simp only [mul_sub, ← mul_assoc, mul_neg, split, mul_one, neg_mul]

/-- Base-two version of the affine bound used in the numerical certificate. -/
theorem binomialEntropy_baseTwo_bound (n k y : ℝ) (hk : 0 ≤ k) (hkn : k ≤ n)
    (hy₀ : 0 < y) (hy₁ : y < 1) :
    (n * (-(k / n) * Real.log (k / n) -
      (1 - k / n) * Real.log (1 - k / n))) / Real.log 2 ≤
      (-k * Real.log y - (n - k) * Real.log (1 - y)) / Real.log 2 :=
  div_le_div_of_nonneg_right (binomialEntropy_bound n k y hk hkn hy₀ hy₁)
    (Real.log_pos (by norm_num)).le

private def binomialWeight (n k i : ℕ) : ℝ :=
  (n.choose i : ℝ) * (k : ℝ) ^ i * ((n - k : ℕ) : ℝ) ^ (n - i)

private theorem binomialWeight_adjacent (n k i : ℕ) (hi : i < n) :
    binomialWeight n k (i + 1) * ((i : ℝ) + 1) * ((n - k : ℕ) : ℝ) =
      binomialWeight n k i * ((n - i : ℕ) : ℝ) * k := by
  have hc : (n.choose (i + 1) : ℝ) * ((i : ℝ) + 1) =
      (n.choose i : ℝ) * ((n - i : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n i
  have hs : n - i = (n - (i + 1)) + 1 := by omega
  unfold binomialWeight
  nth_rw 1 [hs]
  rw [pow_succ, pow_succ]
  calc
    _ = ((n.choose (i + 1) : ℝ) * ((i : ℝ) + 1)) *
        ((k : ℝ) ^ i * k * ((n - k : ℕ) : ℝ) ^ (n - (i + 1)) *
          ((n - k : ℕ) : ℝ)) := by ring
    _ = _ := by rw [hc]; ring

private theorem binomialWeight_max (n k i : ℕ) (hk : k < n) (hi : i ≤ n) :
    binomialWeight n k i ≤ binomialWeight n k k := by
  have compare (j : ℕ) (hj : j < n) :
      (j < k → binomialWeight n k j ≤ binomialWeight n k (j + 1)) ∧
      (k ≤ j → binomialWeight n k (j + 1) ≤ binomialWeight n k j) := by
    let A := ((j : ℝ) + 1) * ((n - k : ℕ) : ℝ)
    let B := ((n - j : ℕ) : ℝ) * k
    have hA : 0 < A := mul_pos (by positivity) (by exact_mod_cast Nat.sub_pos_of_lt hk)
    have hW : 0 ≤ binomialWeight n k j := by unfold binomialWeight; positivity
    have he : binomialWeight n k (j + 1) * A = binomialWeight n k j * B := by
      simpa only [A, B, ← mul_assoc] using binomialWeight_adjacent n k j hj
    have hd : B - A = (n : ℝ) * ((k : ℝ) - (j : ℝ) - 1) + k := by
      dsimp [A, B]
      rw [Nat.cast_sub hk.le, Nat.cast_sub hj.le]
      ring
    constructor
    · intro hjk
      have hsub : 0 ≤ (k : ℝ) - (j : ℝ) - 1 := by
        have hb : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
        linarith
      have hBA : A ≤ B := by
        have := mul_nonneg (Nat.cast_nonneg n) hsub
        linarith [Nat.cast_nonneg (α := ℝ) k]
      apply (mul_le_mul_iff_left₀ hA).mp
      rw [he]
      exact mul_le_mul_of_nonneg_left hBA hW
    · intro hkj
      have hb : (k : ℝ) ≤ j := by exact_mod_cast hkj
      have hn : (k : ℝ) ≤ n := by exact_mod_cast hk.le
      have hBA : B ≤ A := by
        have := mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hb)
        nlinarith
      apply (mul_le_mul_iff_left₀ hA).mp
      rw [he]
      exact mul_le_mul_of_nonneg_left hBA hW
  rcases le_total i k with hik | hki
  · have hup (j : ℕ) (hij : i ≤ j) (hjk : j ≤ k) :
        binomialWeight n k i ≤ binomialWeight n k j := by
      induction j, hij using Nat.le_induction with
      | base => rfl
      | succ j hj ih => exact (ih (by omega)).trans ((compare j (by omega)).1 (by omega))
    exact hup k hik le_rfl
  · induction i, hki using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact ((compare j (by omega)).2 hj).trans (ih (by omega))

/-- At its own parameter ratio, the target binomial term carries between
`1 / (n+1)` and `1` of the total weight, without any Stirling approximation. -/
private theorem binomialWeight_bounds (n k : ℕ) (hk : k < n) :
    (n : ℝ) ^ n ≤ (n + 1 : ℝ) * binomialWeight n k k ∧
    binomialWeight n k k ≤ (n : ℝ) ^ n := by
  have sum_eq : (∑ i ∈ Finset.range (n + 1), binomialWeight n k i) = (n : ℝ) ^ n := by
    have hsum : (k : ℝ) + ((n - k : ℕ) : ℝ) = n := by rw [Nat.cast_sub hk.le]; ring
    rw [← hsum, add_pow]
    apply Finset.sum_congr rfl
    intro i _
    unfold binomialWeight
    ring
  rw [← sum_eq]
  constructor
  · calc
      _ ≤ ∑ _i ∈ Finset.range (n + 1), binomialWeight n k k :=
        Finset.sum_le_sum (fun i hi => binomialWeight_max n k i hk
          (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
      _ = _ := by simp
  · exact Finset.single_le_sum (f := binomialWeight n k)
      (fun i _ => by unfold binomialWeight; positivity)
      (Finset.mem_range.mpr (by omega))

/-- Finite binomial entropy bounds, with a logarithmic error in the lower bound. -/
theorem log_choose_entropy_bounds (n k : ℕ) (hk : k ≤ n) :
    let E := (n : ℝ) * Real.log n - (k : ℝ) * Real.log k -
      ((n - k : ℕ) : ℝ) * Real.log ((n - k : ℕ) : ℝ)
    E - Real.log ((n : ℝ) + 1) ≤ Real.log (n.choose k) ∧
      Real.log (n.choose k) ≤ E := by
  rcases eq_or_lt_of_le hk with rfl | hkn
  · simp [Real.log_nonneg (show (1 : ℝ) ≤ (k : ℝ) + 1 by
      linarith [Nat.cast_nonneg (α := ℝ) k])]
  rcases Nat.eq_zero_or_pos k with rfl | hkp
  · simp [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) + 1 by
      linarith [Nat.cast_nonneg (α := ℝ) n])]
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hkp
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hkp.trans hkn
  have hnkR : 0 < ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  have hchoose : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hw : 0 < binomialWeight n k k := by unfold binomialWeight; positivity
  obtain ⟨hlo, hhi⟩ := binomialWeight_bounds n k hkn
  have hlo' := Real.log_le_log (pow_pos hnR n) hlo
  have hhi' := Real.log_le_log hw hhi
  have hwlog : Real.log (binomialWeight n k k) =
      Real.log (n.choose k) + (k : ℝ) * Real.log k +
        ((n - k : ℕ) : ℝ) * Real.log ((n - k : ℕ) : ℝ) := by
    unfold binomialWeight
    rw [Real.log_mul (mul_ne_zero hchoose.ne' (pow_ne_zero _ hkR.ne'))
      (pow_ne_zero _ hnkR.ne'), Real.log_mul hchoose.ne' (pow_ne_zero _ hkR.ne'),
      Real.log_pow, Real.log_pow]
  rw [Real.log_pow, Real.log_mul (by positivity : (n : ℝ) + 1 ≠ 0) hw.ne', hwlog] at hlo'
  rw [hwlog, Real.log_pow] at hhi'
  exact ⟨by linarith, by linarith⟩

noncomputable def selectionEntropy (n k : ℕ) : ℝ :=
  (n : ℝ) * Real.log n - (k : ℝ) * Real.log k -
    ((n - k : ℕ) : ℝ) * Real.log ((n - k : ℕ) : ℝ)


/-- The finite selection entropy agrees with the population times binary entropy,
including empty populations and masks that select every site. -/
theorem selectionEntropy_eq_binary (n k : ℕ) (hk : k ≤ n) :
    selectionEntropy n k = (n : ℝ) *
      (-((k : ℝ) / n) * Real.log ((k : ℝ) / n) -
        (1 - (k : ℝ) / n) * Real.log (1 - (k : ℝ) / n)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · simp [selectionEntropy]
  rcases eq_or_lt_of_le hk with rfl | hkn
  · have hn : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
    simp [selectionEntropy, hn]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (hkpos.trans hkn).ne'
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hkpos.ne'
  have hr : ((n - k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hkn).ne'
  have hsplit : 1 - (k : ℝ) / n = ((n - k : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hk]
    field_simp
  unfold selectionEntropy
  rw [hsplit, Real.log_div hk' hn, Real.log_div hr hn]
  have hsum : (k : ℝ) + ((n - k : ℕ) : ℝ) = n := by rw [Nat.cast_sub hk]; ring
  field_simp
  linear_combination -Real.log n * hsum



end APSP.PriceCertificate

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

/-- The pair used by the certificate's entropy tangents represents the
coefficient of the population and then the correction for selected sites. -/
def tangentIntervals (scale : ℕ) (logTwo logY logOneMinusY : Interval) :
    Interval × Interval :=
  let first := Interval.div scale logOneMinusY.neg logTwo
  let second := Interval.div scale logY.neg logTwo
  (first, Interval.add scale second first.neg)

noncomputable def populationPrice (y : ℝ) : ℝ :=
  -Real.log (1-y) / Real.log 2

noncomputable def selectionPrice (y : ℝ) : ℝ :=
  -Real.log y / Real.log 2 - populationPrice y

theorem tangentIntervals_sound (scale : ℕ) (hs : 0 < scale)
    (logTwo logY logOneMinusY : Interval) (y : ℝ)
    (two : logTwo.Contains (Real.log 2)) (twoPos : 0 < logTwo.lo)
    (left : logY.Contains (Real.log y)) (right : logOneMinusY.Contains (Real.log (1-y))) :
    let coefficients := tangentIntervals scale logTwo logY logOneMinusY
    coefficients.1.Contains (populationPrice y) ∧ coefficients.2.Contains (selectionPrice y) := by
  have a := Interval.div_sound scale hs (Interval.neg_sound right) two (Or.inl twoPos)
  have b := Interval.div_sound scale hs (Interval.neg_sound left) two (Or.inl twoPos)
  exact ⟨a, Interval.add_sound scale hs b (Interval.neg_sound a)⟩

noncomputable def binomialEntropy (n k : ℝ) : ℝ :=
  (n * (-(k/n) * Real.log (k/n) - (1-k/n) * Real.log (1-k/n))) / Real.log 2

theorem binomialEntropy_mul_log (n k : ℝ) :
    binomialEntropy n k =
      (n*Real.log n - k*Real.log k - (n-k)*Real.log (n-k)) / Real.log 2 := by
  unfold binomialEntropy
  by_cases hn : n = 0
  · subst n
    simp
  by_cases hk : k = 0
  · subst k
    simp
  by_cases hrest : n-k = 0
  · have he : k = n := by linarith
    subst k
    simp [hn]
  rw [show 1-k/n = (n-k)/n by field_simp, Real.log_div hk hn, Real.log_div hrest hn]
  have h₁ : n * (k/n) = k := by field_simp
  have h₂ : n * ((n-k)/n) = n-k := by field_simp
  congr 1
  simp only [mul_sub, neg_mul, mul_neg, ← mul_assoc, h₁, h₂]
  ring

/-- The entropy expression is continuous even at zero population or zero mass. -/
theorem continuous_binomialEntropy : Continuous (fun p : ℝ × ℝ => binomialEntropy p.1 p.2) := by
  simp only [binomialEntropy_mul_log]
  exact (((Real.continuous_mul_log.comp continuous_fst).sub
    (Real.continuous_mul_log.comp continuous_snd)).sub
    (Real.continuous_mul_log.comp (continuous_fst.sub continuous_snd))).div_const _

@[fun_prop]
theorem continuous_binomialEntropy_comp {X : Type*} [TopologicalSpace X] {n k : X → ℝ}
    (hn : Continuous n) (hk : Continuous k) : Continuous (fun x => binomialEntropy (n x) (k x)) :=
  continuous_binomialEntropy.comp (hn.prodMk hk)

theorem binomialEntropy_le_prices (n k y : ℝ) (hk : 0 ≤ k) (hkn : k ≤ n)
    (hy : 0 < y) (hy' : y < 1) :
    binomialEntropy n k ≤ n*populationPrice y + k*selectionPrice y := by
  unfold binomialEntropy selectionPrice populationPrice
  convert binomialEntropy_baseTwo_bound n k y hk hkn hy hy' using 1
  ring

/-- Joint concavity holds for valid populations and selected counts, including
empty populations and the two boundary selection densities. -/
theorem concaveOn_binomialEntropy :
    ConcaveOn ℝ {p : ℝ × ℝ | 0 ≤ p.2 ∧ 0 ≤ p.1-p.2}
      (fun p => binomialEntropy p.1 p.2) := by
  have zero (n : ℝ) : binomialEntropy n 0 = 0 := by simp [binomialEntropy_mul_log]
  have full (n : ℝ) : binomialEntropy n n = 0 := by simp [binomialEntropy_mul_log]
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb _
    change 0 ≤ a*x.2+b*y.2 ∧ 0 ≤ a*x.1+b*y.1-(a*x.2+b*y.2)
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), by
      linear_combination mul_nonneg ha hx.2 + mul_nonneg hb hy.2⟩
  · intro x hx y hy a b ha hb _
    let n := a*x.1+b*y.1
    let k := a*x.2+b*y.2
    change a*binomialEntropy x.1 x.2+b*binomialEntropy y.1 y.2 ≤ binomialEntropy n k
    have hkn : 0 ≤ n-k := by
      dsimp [n,k]
      linear_combination mul_nonneg ha hx.2 + mul_nonneg hb hy.2
    have weighted_zero (p : ℝ × ℝ) (t : ℝ) (h : t*p.2 = 0) : t*binomialEntropy p.1 p.2 = 0 := by
      rcases mul_eq_zero.mp h with ht | hp
      · simp [ht]
      · simp [hp,zero]
    have weighted_full (p : ℝ × ℝ) (t : ℝ) (h : t*(p.1-p.2) = 0) :
        t*binomialEntropy p.1 p.2 = 0 := by
      rcases mul_eq_zero.mp h with ht | hp
      · simp [ht]
      · rw [sub_eq_zero.mp hp, full, mul_zero]
    by_cases hk : k = 0
    · have hx0 := weighted_zero x a (by
        dsimp [k] at hk
        linarith only [hk, mul_nonneg ha hx.1, mul_nonneg hb hy.1])
      have hy0 := weighted_zero y b (by
        dsimp [k] at hk
        linarith only [hk, mul_nonneg ha hx.1, mul_nonneg hb hy.1])
      simp [hx0, hy0, hk, zero]
    by_cases heq : k = n
    · have hgap : a*(x.1-x.2)+b*(y.1-y.2) = 0 := by
        dsimp [n,k] at heq
        linarith only [heq]
      have hx0 := weighted_full x a (by linarith only [hgap, mul_nonneg ha hx.2, mul_nonneg hb hy.2])
      have hy0 := weighted_full y b (by linarith only [hgap, mul_nonneg ha hx.2, mul_nonneg hb hy.2])
      simp [hx0, hy0, heq, full]
    have hkp : 0 < k := lt_of_le_of_ne (add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)) (Ne.symm hk)
    have hlt : k < n := lt_of_le_of_ne (sub_nonneg.mp hkn) heq
    have hn : 0 < n := hkp.trans hlt
    let y₀ := k/n
    have hy₀ : 0 < y₀ := div_pos hkp hn
    have hy₁ : y₀ < 1 := (div_lt_one hn).mpr hlt
    have htight : n*populationPrice y₀+k*selectionPrice y₀ = binomialEntropy n k := by
      simp only [populationPrice, selectionPrice, binomialEntropy, y₀]
      field_simp [hn.ne', (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
      ring
    calc
      _ ≤ a*(x.1*populationPrice y₀+x.2*selectionPrice y₀) +
          b*(y.1*populationPrice y₀+y.2*selectionPrice y₀) :=
        add_le_add (mul_le_mul_of_nonneg_left
          (binomialEntropy_le_prices _ _ _ hx.1 (sub_nonneg.mp hx.2) hy₀ hy₁) ha)
          (mul_le_mul_of_nonneg_left
            (binomialEntropy_le_prices _ _ _ hy.1 (sub_nonneg.mp hy.2) hy₀ hy₁) hb)
      _ = n*populationPrice y₀+k*selectionPrice y₀ := by dsimp [n,k]; ring
      _ = _ := htight

/-- Combining valid local counts bounds the weighted sum of their entropies. -/
theorem binomialEntropy_weighted_sum_le {I : Type*} [Fintype I] (w n k : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (hk : ∀ i, 0 ≤ k i)
    (hkn : ∀ i, k i ≤ n i) :
    (∑ i, w i * binomialEntropy (n i) (k i)) ≤
      binomialEntropy (∑ i, w i*n i) (∑ i, w i*k i) := by
  have h := concaveOn_binomialEntropy.le_map_sum (t := Finset.univ)
    (p := fun i => (n i,k i)) (w := w) (fun i _ => hw i) hsum
    (fun i _ => ⟨hk i, sub_nonneg.mpr (hkn i)⟩)
  simpa only [smul_eq_mul, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd] using h

/-- Coefficient arithmetic after substituting affine formulas for the
population and the selected count. Indexing may include an intercept slot. -/
def substitutedTangent (scale : ℕ) (price : Interval × Interval) (n k : ℚ) : Interval :=
  Interval.add scale (Interval.mul scale (Interval.point n) price.1)
    (Interval.mul scale (Interval.point k) price.2)




end APSP.PriceCertificate

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open scoped BigOperators

noncomputable def crossEntropy (n k y : ℝ) : ℝ :=
  n * populationPrice y + k * selectionPrice y

/-- Geometry of one action, with hidden shells masked out of all owner costs. -/
structure ActionGeometry (S : Type*) where
  aspect : ℝ
  totalResolutions : ℝ
  erased : ℝ
  shellSize : S → ℝ
  profile : S → ℝ
  visible : Finset S
  ownerRate : S → ℝ

namespace ActionGeometry

variable {S : Type*}

noncomputable def visibleResolved (g : ActionGeometry S) : ℝ :=
  ∑ i ∈ g.visible, g.profile i

noncomputable def visiblePrivate (g : ActionGeometry S) : ℝ :=
  ∑ i ∈ g.visible, (g.shellSize i - g.profile i)

noncomputable def ownerAdded (g : ActionGeometry S) : ℝ :=
  ∑ i ∈ g.visible, g.ownerRate i * (g.shellSize i - g.profile i)

noncomputable def ownerEntropy (g : ActionGeometry S) : ℝ :=
  ∑ i ∈ g.visible, (g.shellSize i - g.profile i) * binomialEntropy 1 (g.ownerRate i)

noncomputable def ownerResolved (g : ActionGeometry S) (i : S) : ℝ :=
  g.profile i + g.ownerRate i * (g.shellSize i - g.profile i)

noncomputable def groupConstant (g : ActionGeometry S) : ℝ :=
  binomialEntropy g.aspect g.erased - binomialEntropy 1 g.erased -
    binomialEntropy g.aspect (1-g.totalResolutions) -
    2*(g.totalResolutions-g.visibleResolved)

noncomputable def groupPopulation (g : ActionGeometry S) : ℝ :=
  g.aspect - 1 + g.visibleResolved + g.ownerAdded

noncomputable def groupSize (g : ActionGeometry S) : ℝ :=
  binomialEntropy g.groupPopulation g.ownerAdded

noncomputable def startup (g : ActionGeometry S) (W k : ℝ) : ℝ :=
  g.groupConstant + binomialEntropy (g.aspect-g.erased) g.visiblePrivate +
    binomialEntropy g.visiblePrivate g.ownerAdded - g.ownerEntropy + (W-k-1)*g.groupSize

noncomputable def reads (g : ActionGeometry S) (W a k : ℝ) : ℝ :=
  (∑ i ∈ g.visible, binomialEntropy (g.shellSize i) (g.ownerResolved i)) -
    g.ownerEntropy + 2*g.visibleResolved + (W-k-a)*g.groupSize

noncomputable def columns (g : ActionGeometry S) (k : ℝ) : ℝ :=
  k*g.groupSize





end ActionGeometry
end APSP.PriceCertificate

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate.ActionReplay

abbrev scale : ℕ := 2^96

local infixl:65 " +ᵢ " => Interval.add scale
local infixl:70 " *ᵢ " => Interval.mul scale
local infixl:70 " /ᵢ " => Interval.div scale

private def pt := Interval.point

private def sub (a b : Interval) := a +ᵢ b.neg

local infixl:65 " -ᵢ " => sub

/-- The signed binary shift is supplied to the logarithm evaluator by
normalization. The fuel is more than the bit lengths of the two integers. -/
def normalizeLoop : ℕ → ℚ → ℤ → ℚ × ℤ
  | 0, y, e => (y,e)
  | fuel+1, y, e =>
    if y < 1 then normalizeLoop fuel (2*y) (e-1)
    else if 2 < y then normalizeLoop fuel (y/2) (e+1)
    else (y,e)

def normalize (y : ℚ) : ℚ × ℤ :=
  normalizeLoop (Nat.log 2 y.num.natAbs + Nat.log 2 y.den + 2) y 0

def logInterval (y : ℚ) : Interval :=
  let (mantissa, exponent) := normalize y
  reducedLogInterval scale 32 mantissa exponent

theorem normalizeLoop_reconstruct (fuel : ℕ) (y : ℚ) (e : ℤ) :
    let (mantissa, exponent) := normalizeLoop fuel y e
    mantissa * (2 : ℚ)^exponent = y * (2 : ℚ)^e := by
  change (normalizeLoop fuel y e).1 * 2^(normalizeLoop fuel y e).2 = _
  induction fuel generalizing y e with
  | zero => rfl
  | succ fuel ih =>
    by_cases hl : y < 1
    · simp only [normalizeLoop, if_pos hl]
      refine (ih (2*y) (e-1)).trans ?_
      rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
      norm_num
      ring
    · by_cases hh : 2 < y
      · simp only [normalizeLoop, if_neg hl, if_pos hh]
        refine (ih (y/2) (e+1)).trans ?_
        rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        norm_num
        ring
      · simp only [normalizeLoop, if_neg hl, if_neg hh]

theorem normalizeLoop_range (fuel : ℕ) (y : ℚ) (e : ℤ)
    (hlo : 1 ≤ y * 2 ^ fuel) (hhi : y ≤ 2 * 2 ^ fuel) :
    1 ≤ (normalizeLoop fuel y e).1 ∧ (normalizeLoop fuel y e).1 ≤ 2 := by
  induction fuel generalizing y e with
  | zero => simpa [normalizeLoop] using And.intro hlo hhi
  | succ fuel ih =>
    have hp : (1 : ℚ) ≤ 2 ^ fuel := one_le_pow₀ (by norm_num)
    by_cases hl : y < 1
    · rw [normalizeLoop, if_pos hl]
      apply ih
      · rw [pow_succ] at hlo
        nlinarith
      · linarith
    · by_cases hh : 2 < y
      · rw [normalizeLoop, if_neg hl, if_pos hh]
        apply ih
        · have hy : (1 : ℚ) ≤ y / 2 := by linarith
          exact one_le_mul_of_one_le_of_one_le hy hp
        · rw [pow_succ] at hhi
          nlinarith
      · rw [normalizeLoop, if_neg hl, if_neg hh]
        exact ⟨le_of_not_gt hl, le_of_not_gt hh⟩

theorem normalize_range (y : ℚ) (hy : 0 < y) :
    1 ≤ (normalize y).1 ∧ (normalize y).1 ≤ 2 := by
  let fuel := Nat.log 2 y.num.natAbs + Nat.log 2 y.den + 2
  have hnum : 0 < y.num := Rat.num_pos.mpr hy
  have hnumAbs : (y.num.natAbs : ℤ) = y.num := Int.natAbs_of_nonneg hnum.le
  have hnumR : (1 : ℚ) ≤ y.num := by exact_mod_cast hnum
  have hdenR : (1 : ℚ) ≤ y.den := by exact_mod_cast y.pos
  have hnumU : (y.num : ℚ) ≤ 2 ^ fuel := by
    have hu : (y.num.natAbs : ℚ) < 2 ^ (Nat.log 2 y.num.natAbs + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) y.num.natAbs
    have he : (y.num.natAbs : ℚ) = (y.num : ℚ) := by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hnumAbs
    rw [he] at hu
    exact hu.le.trans (pow_le_pow_right₀ (by norm_num) (by dsimp [fuel]; omega))
  have hdenU : (y.den : ℚ) ≤ 2 ^ fuel := by
    have hu : (y.den : ℚ) < 2 ^ (Nat.log 2 y.den + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) y.den
    exact hu.le.trans (pow_le_pow_right₀ (by norm_num) (by dsimp [fuel]; omega))
  have hdenPos : (0 : ℚ) < y.den := by positivity
  have hrep : (y.num : ℚ) / y.den = y := Rat.num_div_den y
  change 1 ≤ (normalizeLoop fuel y 0).1 ∧ (normalizeLoop fuel y 0).1 ≤ 2
  apply normalizeLoop_range
  · rw [← hrep, div_mul_eq_mul_div]
    apply (le_div_iff₀ hdenPos).mpr
    rw [one_mul]
    have ht := mul_le_mul_of_nonneg_right hnumR
      (show (0 : ℚ) ≤ 2 ^ fuel by positivity)
    exact hdenU.trans (by simpa only [one_mul] using ht)
  · have hb : y ≤ 2 ^ fuel := by
      rw [← hrep]
      exact (div_le_self (by positivity) hdenR).trans hnumU
    exact hb.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem logInterval_sound (y : ℚ) (hm : 1 ≤ (normalize y).1) :
    (logInterval y).Contains (Real.log (y : ℝ)) := by
  let q := normalize y
  have eq : q.1 * (2 : ℚ)^q.2 = y := by
    simpa [q, normalize] using
      normalizeLoop_reconstruct (Nat.log 2 y.num.natAbs + Nat.log 2 y.den + 2) y 0
  exact reducedLogInterval_sound scale 32 (by decide) q.1 hm q.2 y
    (by simpa only [Rat.cast_mul, Rat.cast_zpow, Rat.cast_ofNat] using
      congrArg (fun x : ℚ => (x : ℝ)) eq.symm)

theorem logInterval_sound_pos (y : ℚ) (hy : 0 < y) :
    (logInterval y).Contains (Real.log (y : ℝ)) :=
  logInterval_sound y (normalize_range y hy).1

theorem logInterval_two_pos : 0 < (logInterval 2).lo := by
  have h : normalize (2 : ℚ) = (2,0) := by decide
  unfold logInterval
  rw [h]
  simp only [reducedLogInterval, logReducedInterval, logReducedIntervalWithTwo,
    scale, logTwoInterval_exact]
  norm_num [certificateLogTwo, roundDown, roundUp]

private def logTwo : Interval :=
  let p := certificateLogTwo
  ⟨p.1,p.2⟩

def binaryWith (log : ℚ → Interval) (y : ℚ) : Interval :=
  entropyInterval scale y (log y) (log (1-y)) /ᵢ logTwo

def binomialWith (log : ℚ → Interval) (n k : ℚ) : Interval :=
  if n = 0 then pt 0
  else pt n *ᵢ entropyInterval scale (k/n) (log (k/n)) (log (1-k/n)) /ᵢ logTwo

private theorem logTwo_sound : logTwo.Contains (Real.log 2) := by
  simpa only [logTwo, Interval.Contains, scale, logTwoInterval_exact, Rat.cast_ofNat] using logUnitInterval_sound scale 32
    (by decide) 2 (by norm_num)

private theorem logTwo_pos : 0 < logTwo.lo := by
  norm_num [logTwo, certificateLogTwo]

private theorem replay_entropy_sound (p : ℚ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    (entropyInterval scale p (logInterval p) (logInterval (1-p))).Contains
      (-(p : ℝ) * Real.log (p : ℝ) - (1 - (p : ℝ)) * Real.log (1 - (p : ℝ))) := by
  rcases hp.eq_or_lt with rfl | hp'
  · norm_num [entropyInterval, Interval.Contains, Interval.point]
  rcases hu.eq_or_lt with rfl | hu'
  · norm_num [entropyInterval, Interval.Contains, Interval.point]
  apply entropyInterval_sound scale (by decide) p (logInterval_sound_pos p hp')
  simpa only [Rat.cast_sub, Rat.cast_one] using logInterval_sound_pos (1-p) (sub_pos.mpr hu')

theorem binary_replay_sound (p : ℚ) (hp : 0 ≤ p) (hu : p ≤ 1) :
    (binaryWith logInterval p).Contains
      ((-(p : ℝ) * Real.log (p : ℝ) -
        (1 - (p : ℝ)) * Real.log (1 - (p : ℝ))) / Real.log 2) :=
  Interval.div_sound scale (by decide) (replay_entropy_sound p hp hu)
    logTwo_sound (Or.inl logTwo_pos)

theorem binomial_replay_sound (n k : ℚ) (hk : 0 ≤ k) (hkn : k ≤ n) :
    (binomialWith logInterval n k).Contains
      ((n : ℝ) * (-((k : ℝ) / n) * Real.log ((k : ℝ) / n) -
        (1 - (k : ℝ) / n) * Real.log (1 - (k : ℝ) / n)) / Real.log 2) := by
  rcases (hk.trans hkn).eq_or_lt with rfl | hn
  · norm_num [binomialWith, pt, Interval.point, Interval.Contains]
  rw [binomialWith, if_neg hn.ne']
  have hh := replay_entropy_sound (k/n) (div_nonneg hk hn.le) ((div_le_one hn).mpr hkn)
  have bound := Interval.div_sound scale (by decide)
    (Interval.mul_sound scale (by decide) (Interval.point_sound n) hh)
    logTwo_sound (Or.inl logTwo_pos)
  simpa only [Rat.cast_div, pt] using bound

def tangentPoint (n k : ℚ) : ℚ :=
  let idx : ℤ := if n = 0 then 32768 else max 1 (min 65535 ⌊65536*k/n+1/2⌋)
  (idx : ℚ)/65536

def tangentWith (log : ℚ → Interval) (n k : ℚ) : Interval × Interval :=
  let y := tangentPoint n k
  tangentIntervals scale logTwo (log y) (log (1-y))

theorem tangentPoint_range (n k : ℚ) :
    0 < tangentPoint n k ∧ tangentPoint n k < 1 := by
  let idx : ℤ := if n = 0 then 32768 else max 1 (min 65535 ⌊65536*k/n+1/2⌋)
  have hlo : 1 ≤ idx := by
    dsimp [idx]
    split
    · decide
    · exact le_max_left _ _
  have hhi : idx ≤ 65535 := by
    dsimp [idx]
    split
    · decide
    · exact max_le (by decide) (min_le_left _ _)
  have ha : (1 : ℚ) ≤ idx := by exact_mod_cast hlo
  have hb : (idx : ℚ) ≤ 65535 := by exact_mod_cast hhi
  change 0 < (idx : ℚ) / 65536 ∧ (idx : ℚ) / 65536 < 1
  constructor <;> linarith

theorem tangent_replay_sound (n k : ℚ) :
    let coeffs := tangentWith logInterval n k
    let y : ℝ := (tangentPoint n k : ℚ)
    coeffs.1.Contains (populationPrice y) ∧ coeffs.2.Contains (selectionPrice y) := by
  let y := tangentPoint n k
  obtain ⟨hy, hy'⟩ := tangentPoint_range n k
  have hright := logInterval_sound_pos (1-y) (sub_pos.mpr hy')
  exact tangentIntervals_sound scale (by decide) logTwo (logInterval y) (logInterval (1-y))
    (y : ℝ) logTwo_sound logTwo_pos (logInterval_sound_pos y hy)
    (by simpa only [Rat.cast_sub, Rat.cast_one] using hright)

private def dot (a b : List ℚ) : ℚ :=
  ((a.zip b).map fun (x,y) => x*y).sum

private def dotI (a : List ℚ) (b : List Interval) : Interval :=
  (a.zip b).foldl (fun s (x,y) => s +ᵢ pt x *ᵢ y) (pt 0)

private def omega (a k : ℚ) : ℚ :=
  let large := max a (max 1 k)
  let small := min a (min 1 k)
  let middle := a+1+k-large-small
  large+middle+(max 0 ((large+middle)*small-large*middle))^2/(4*large*middle*small)

private def groupCoefficients (log : ℚ → Interval)
    (c referencePopulation referenceSelected selectedAtZero : ℚ) (mask u : List ℚ) :
    List Interval :=
  let (zt, zk) := tangentWith log referencePopulation referenceSelected
  (pt (c-1) *ᵢ zt +ᵢ pt selectedAtZero *ᵢ (zt +ᵢ zk)) ::
    ((mask.zip u).map fun (m,ui) => pt m *ᵢ zt -ᵢ pt ui *ᵢ (zt +ᵢ zk))

/-- Evaluate a slope row using the same truncation convention as the replay's zip. -/
private def evalSlopes (slopes : List Interval) (profile : List ℝ) : ℝ :=
  (slopes.zipWith (fun iv r => (iv.hi : ℝ) * r) profile).sum

def evalUpperRow (row : List Interval) (profile : List ℝ) : ℝ :=
  ((row.headD (pt 0)).hi : ℝ) + evalSlopes row.tail profile

private theorem pointMul_sound (x : ℚ) {a : Interval} {v : ℝ} (h : a.Contains v) :
    (pt x *ᵢ a).Contains ((x : ℝ) * v) :=
  Interval.mul_sound scale (by decide) (Interval.point_sound x) h

private theorem replayAdd_sound {a b : Interval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a +ᵢ b).Contains (x+y) :=
  Interval.add_sound scale (by decide) hx hy

private theorem replaySub_sound {a b : Interval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (a -ᵢ b).Contains (x-y) := by
  simpa only [sub, sub_eq_add_neg] using replayAdd_sound hx (Interval.neg_sound hy)

private def profileDot (shells : List (ℚ × ℚ)) (a : ℚ × ℚ → ℚ) (profile : List ℝ) : ℝ :=
  (shells.zipWith (fun shell r => (a shell : ℝ) * r) profile).sum

private theorem groupSlopes_upper (shells : List (ℚ × ℚ)) (profile : List ℝ)
    (t u : Interval) (T U : ℝ) (ht : t.Contains T) (hu : u.Contains U)
    (k : ℚ) (hr : ∀ r ∈ profile, 0 ≤ r) :
    (k : ℝ) * (profileDot shells Prod.fst profile * T -
      profileDot shells Prod.snd profile * (T + U)) ≤
      evalSlopes (shells.map fun (m, a) =>
        pt k *ᵢ (pt m *ᵢ t -ᵢ pt a *ᵢ (t +ᵢ u))) profile := by
  induction shells generalizing profile with
  | nil => simp [profileDot, evalSlopes]
  | cons shell shells ih =>
    cases profile with
    | nil => simp [profileDot, evalSlopes]
    | cons r profile =>
      obtain ⟨m, a⟩ := shell
      have iv := pointMul_sound k (replaySub_sound (pointMul_sound m ht)
        (pointMul_sound a (replayAdd_sound ht hu)))
      have first := mul_le_mul_of_nonneg_right iv.2 (hr r List.mem_cons_self)
      have rest := ih profile (fun v hv => hr v (List.mem_cons_of_mem _ hv))
      simp only [profileDot, evalSlopes, List.map_cons, List.zipWith_cons_cons,
        List.sum_cons] at *
      calc
        _ = ((k : ℝ) * ((m : ℝ) * T - (a : ℝ) * (T + U))) * r +
            (k : ℝ) * ((List.zipWith (fun s x => (s.1 : ℝ) * x) shells profile).sum * T -
              (List.zipWith (fun s x => (s.2 : ℝ) * x) shells profile).sum * (T + U)) := by ring
        _ ≤ _ := add_le_add first rest

private theorem groupColumnRow_upper (c refN refK s₀ k : ℚ) (mask u : List ℚ)
    (profile : List ℝ) (hr : ∀ r ∈ profile, 0 ≤ r) :
    let x := profileDot (mask.zip u) Prod.fst profile
    let w := (s₀ : ℝ) - profileDot (mask.zip u) Prod.snd profile
    (k : ℝ) * crossEntropy ((c : ℝ)-1+x+w) w (tangentPoint refN refK : ℚ) ≤
      evalUpperRow ((groupCoefficients logInterval c refN refK s₀ mask u).map
        fun z => pt k *ᵢ z) profile := by
  let price := tangentWith logInterval refN refK
  let y : ℝ := (tangentPoint refN refK : ℚ)
  obtain ⟨ht, hu⟩ := tangent_replay_sound refN refK
  change price.1.Contains (populationPrice y) at ht
  change price.2.Contains (selectionPrice y) at hu
  have constant := pointMul_sound k (replayAdd_sound
    (pointMul_sound (c-1) ht) (pointMul_sound s₀ (replayAdd_sound ht hu)))
  have slopes := groupSlopes_upper (mask.zip u) profile price.1 price.2
    (populationPrice y) (selectionPrice y) ht hu k hr
  dsimp only
  calc
    _ = (k : ℝ) * (((c : ℝ) - 1) * populationPrice y +
        (s₀ : ℝ) * (populationPrice y + selectionPrice y)) +
        (k : ℝ) * (profileDot (mask.zip u) Prod.fst profile * populationPrice y -
          profileDot (mask.zip u) Prod.snd profile * (populationPrice y + selectionPrice y)) := by
      unfold crossEntropy
      ring
    _ ≤ _ := by
      simpa only [evalUpperRow, groupCoefficients, price, List.map_cons, List.headD_cons,
        List.tail_cons, List.map_map, Function.comp_def, Rat.cast_sub, Rat.cast_one] using
        add_le_add constant.2 slopes

private def readAtom (log : ℚ → Interval) (n ref u mask : ℚ) (h : Interval) :
    Interval × Interval :=
  let (tn, tk) := tangentWith log n (ref+u*(n-ref))
  (pt (mask*n) *ᵢ (tn +ᵢ pt u *ᵢ tk -ᵢ h),
    pt mask *ᵢ (pt (1-u) *ᵢ tk +ᵢ h +ᵢ pt 2))

private noncomputable def readShellCost (n u mask : ℚ) (r : ℝ) : ℝ :=
  (mask : ℝ) * (binomialEntropy (n : ℝ) (r + (u : ℝ) * ((n : ℝ) - r)) -
    ((n : ℝ) - r) * binomialEntropy 1 (u : ℝ) + 2*r)

private theorem readAtom_upper (n ref u mask : ℚ) (r : ℝ)
    (hm : 0 ≤ mask) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hr : 0 ≤ r) (hr' : r ≤ (n : ℝ)) :
    let atom := readAtom logInterval n ref u mask (binaryWith logInterval u)
    readShellCost n u mask r ≤ (atom.1.hi : ℝ) + (atom.2.hi : ℝ) * r := by
  let y : ℝ := (tangentPoint n (ref+u*(n-ref)) : ℚ)
  let T := populationPrice y
  let K := selectionPrice y
  let H := binomialEntropy 1 (u : ℝ)
  let price := tangentWith logInterval n (ref+u*(n-ref))
  obtain ⟨ht, tk⟩ := tangent_replay_sound n (ref+u*(n-ref))
  change price.1.Contains T at ht
  change price.2.Contains K at tk
  have hh : (binaryWith logInterval u).Contains H := by
    simpa only [H, binomialEntropy, div_one, one_mul] using binary_replay_sound u hu hu'
  have hconst := pointMul_sound (mask*n)
    (replaySub_sound (replayAdd_sound ht (pointMul_sound u tk)) hh)
  have hslope := pointMul_sound mask
    (replayAdd_sound (replayAdd_sound (pointMul_sound (1-u) tk) hh) (Interval.point_sound 2))
  have hy := tangentPoint_range n (ref+u*(n-ref))
  have hy₀ : 0 < y := by dsimp [y]; exact_mod_cast hy.1
  have hy₁ : y < 1 := by dsimp [y]; exact_mod_cast hy.2
  have huR : 0 ≤ (u : ℝ) := by exact_mod_cast hu
  have hu'R : (u : ℝ) ≤ 1 := by exact_mod_cast hu'
  have hrange : 0 ≤ r + (u : ℝ) * ((n : ℝ) - r) ∧
      r + (u : ℝ) * ((n : ℝ) - r) ≤ (n : ℝ) :=
    ⟨add_nonneg hr (mul_nonneg huR (sub_nonneg.mpr hr')),
      by have hb := mul_le_of_le_one_left (sub_nonneg.mpr hr') hu'R; linarith⟩
  have hmajor := binomialEntropy_le_prices _ _ y hrange.1 hrange.2 hy₀ hy₁
  have hmR : 0 ≤ (mask : ℝ) := by exact_mod_cast hm
  dsimp only
  calc
    _ ≤ (mask : ℝ) * ((n : ℝ)*T + (r+(u : ℝ)*((n : ℝ)-r))*K -
        ((n : ℝ)-r)*H + 2*r) := by
      unfold readShellCost
      apply mul_le_mul_of_nonneg_left _ hmR
      linarith only [hmajor]
    _ = ((mask*n : ℚ) : ℝ) * (T + (u : ℝ)*K - H) +
      ((mask : ℝ) * (((1-u : ℚ) : ℝ)*K+H+(2 : ℚ))) * r := by push_cast; ring
    _ ≤ _ := add_le_add hconst.2 (mul_le_mul_of_nonneg_right hslope.2 hr)

private theorem evalSlopes_addScaled (left right : List Interval)
    (same : left.length = right.length) (profile : List ℝ) (q : ℚ)
    (hr : ∀ r ∈ profile, 0 ≤ r) :
    evalSlopes left profile + evalSlopes (right.map (fun z => pt q *ᵢ z)) profile ≤
      evalSlopes (List.zipWith (fun x y => x +ᵢ pt q *ᵢ y) left right) profile := by
  induction left generalizing right profile with
  | nil => simp [evalSlopes, List.eq_nil_of_length_eq_zero same.symm]
  | cons x xs ih =>
    cases right with
    | nil => simp at same
    | cons y ys =>
      cases profile with
      | nil => simp [evalSlopes]
      | cons r rs =>
        have hi : (x.hi : ℝ) + ((pt q *ᵢ y).hi : ℝ) ≤
            ((x +ᵢ pt q *ᵢ y).hi : ℝ) := by
          simpa only [Interval.add, Interval.enclose, Rat.cast_add] using
            Rat.cast_le (K := ℝ) |>.mpr (le_roundUp scale (by decide) (x.hi + (pt q *ᵢ y).hi))
        have hfirst := mul_le_mul_of_nonneg_right hi (hr r List.mem_cons_self)
        have hrest := ih ys (by simpa only [List.length_cons, Nat.succ.injEq] using same) rs
          (fun s hs => hr s (List.mem_cons_of_mem _ hs))
        simp only [evalSlopes, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at *
        linarith only [hfirst, hrest, add_mul (x.hi : ℝ) ((pt q *ᵢ y).hi : ℝ) r]

private theorem upper_add (a b : Interval) :
    (a.hi : ℝ) + (b.hi : ℝ) ≤ ((a +ᵢ b).hi : ℝ) := by
  simpa only [Interval.add, Interval.enclose, Rat.cast_add] using
    (Rat.cast_le (K := ℝ)).mpr (le_roundUp scale (by decide) (a.hi+b.hi))

private abbrev ReadShell := (ℚ × ℚ) × (ℚ × ℚ)

private def shellAtom (log : ℚ → Interval) : ReadShell → Interval × Interval
  | ((n, ref), (u, mask)) => readAtom log n ref u mask (binaryWith log u)

private def readCoefficients (log : ℚ → Interval) (shells : List ReadShell) : List Interval :=
  let atoms := shells.map (shellAtom log)
  (atoms.foldl (fun acc atom => acc +ᵢ atom.1) (pt 0)) :: atoms.map Prod.snd

private def validReadShell : ReadShell → ℝ → Prop
  | ((n, _), (u, m)), r => 0 ≤ m ∧ 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ r ∧ r ≤ (n : ℝ)

private noncomputable def shellCost : ReadShell → ℝ → ℝ
  | ((n, _),(u,m)), r => readShellCost n u m r

private theorem readCoefficients_length (log : ℚ → Interval) (shells : List ReadShell) :
    (readCoefficients log shells).length = shells.length+1 := by simp [readCoefficients]

private theorem readRow_upper (shells : List ReadShell) (profile : List ℝ)
    (hvalid : List.Forall₂ validReadShell shells profile) :
    (shells.zipWith shellCost profile).sum ≤
      evalUpperRow (readCoefficients logInterval shells) profile := by
  have main (acc : Interval) :
      (acc.hi : ℝ) + (shells.zipWith shellCost profile).sum ≤
        ((shells.foldl (fun base shell => base +ᵢ (shellAtom logInterval shell).1) acc).hi : ℝ) +
        evalSlopes (shells.map (fun shell => (shellAtom logInterval shell).2)) profile := by
    induction hvalid generalizing acc with
    | nil => simp [evalSlopes]
    | @cons shell r shells profile hv _ ih =>
      obtain ⟨⟨n, ref⟩, ⟨u,m⟩⟩ := shell
      let atom := shellAtom logInterval ((n,ref),(u,m))
      obtain ⟨hm, hu, hu', hr, hr'⟩ := hv
      have ha := readAtom_upper n ref u m r hm hu hu' hr hr'
      change shellCost ((n,ref),(u,m)) r ≤ (atom.1.hi : ℝ) + (atom.2.hi : ℝ)*r at ha
      have hb := ih (acc +ᵢ atom.1)
      have hadd := upper_add acc atom.1
      simp only [List.zipWith_cons_cons, List.sum_cons, List.foldl_cons, List.map_cons]
      rw [show evalSlopes ((shellAtom logInterval ((n, ref), (u, m))).2 ::
        shells.map (fun shell => (shellAtom logInterval shell).2)) (r :: profile) =
          (atom.2.hi : ℝ)*r +
          evalSlopes (shells.map (fun shell => (shellAtom logInterval shell).2)) profile by
          rfl]
      change _ ≤ ((shells.foldl (fun base shell => base +ᵢ (shellAtom logInterval shell).1)
        (acc +ᵢ atom.1)).hi : ℝ) + _
      linarith only [ha, hb, hadd]
  simpa only [evalUpperRow, readCoefficients, List.headD_cons, List.tail_cons, List.foldl_map,
    List.map_map, Function.comp_def, pt, Interval.point, Rat.cast_zero, zero_add] using main (pt 0)

private theorem evalRows_addScaled (left right : List Interval)
    (same : left.length = right.length) (profile : List ℝ) (q : ℚ)
    (hr : ∀ r ∈ profile, 0 ≤ r) (hne : left ≠ []) :
    evalUpperRow left profile + evalUpperRow (right.map (fun z => pt q *ᵢ z)) profile ≤
      evalUpperRow (List.zipWith (fun x y => x +ᵢ pt q *ᵢ y) left right) profile := by
  cases left with
  | nil => contradiction
  | cons x xs =>
    cases right with
    | nil => simp at same
    | cons y ys =>
      have htail : xs.length = ys.length := by simpa using same
      have h := evalSlopes_addScaled xs ys htail profile q hr
      have hhead := upper_add x (pt q *ᵢ y)
      simp only [evalUpperRow, List.headD_cons, List.tail_cons, List.map_cons,
        List.zipWith_cons_cons]
      linarith only [h, hhead]

private def tableCoefficients (log : ℚ → Interval) (c v d p : ℚ)
    (depth : ℕ) (mask : List ℚ) : Interval × List Interval :=
  if depth = 0 then (pt 0, mask.map fun _ => pt 0)
  else
    let (tn, tk) := tangentWith log (c-d) p
    (binomialWith log c d -ᵢ binomialWith log 1 d -ᵢ binomialWith log c (1-v) +ᵢ
      pt (c-d) *ᵢ tn +ᵢ pt (1-d) *ᵢ tk -ᵢ pt (2*v),
      mask.map fun m => pt m *ᵢ (pt 2 -ᵢ tk))

private def maskDot (mask : List ℚ) (profile : List ℝ) : ℝ :=
  (mask.zipWith (fun (m : ℚ) r => (m : ℝ)*r) profile).sum

private theorem tableSlope_upper (mask : List ℚ) (profile : List ℝ)
    (slope : Interval) (s : ℝ) (hs : slope.Contains s) (hr : ∀ r ∈ profile, 0 ≤ r) :
    maskDot mask profile * s ≤
      evalSlopes (mask.map fun m => pt m *ᵢ slope) profile := by
  induction mask generalizing profile with
  | nil => simp [maskDot, evalSlopes]
  | cons m ms ih =>
    cases profile with
    | nil => simp [maskDot, evalSlopes]
    | cons r rs =>
      have hm := mul_le_mul_of_nonneg_right (pointMul_sound m hs).2 (hr r List.mem_cons_self)
      have ht := ih rs (fun r h => hr r (List.mem_cons_of_mem _ h))
      change ((m : ℝ) * r + maskDot ms rs) * s ≤
        ((pt m *ᵢ slope).hi : ℝ) * r + evalSlopes (ms.map fun m => pt m *ᵢ slope) rs
      calc
        _ = ((m : ℝ)*s)*r + maskDot ms rs * s := by ring
        _ ≤ _ := add_le_add hm ht

private theorem tableZeroSlope (mask : List ℚ) (profile : List ℝ) :
    evalSlopes (mask.map fun _ => pt 0) profile = 0 := by
  induction mask generalizing profile with
  | nil => simp [evalSlopes]
  | cons m ms ih =>
    cases profile with
    | nil => simp [evalSlopes]
    | cons r rs =>
      change ((pt 0).hi : ℝ)*r + evalSlopes (ms.map fun _ => pt 0) rs = 0
      simp only [pt, Interval.point, Rat.cast_zero, zero_mul, zero_add]
      exact ih rs

private noncomputable def tableCost (c v d : ℚ) (x : ℝ) : ℝ :=
  binomialEntropy c d - binomialEntropy 1 d - binomialEntropy c (1-(v : ℝ)) -
    2*((v : ℝ)-x) + binomialEntropy ((c : ℝ)-d) (1-(d : ℝ)-x)

/-- Soundness of the rounded startup table coefficients, including the exact depth-zero cancellation. -/
theorem startup_table_replay_upper (c v d p : ℚ) (depth : ℕ) (mask : List ℚ)
    (profile : List ℝ) (hr : ∀ r ∈ profile, 0 ≤ r)
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (hdc : d ≤ c)
    (hv₀ : 0 ≤ 1-v) (hvc : 1-v ≤ c)
    (hzero : depth = 0 → d = 0 ∧ maskDot mask profile = (v : ℝ))
    (hpriv : 0 ≤ 1-(d : ℝ)-maskDot mask profile)
    (hfit : 1-(d : ℝ)-maskDot mask profile ≤ (c : ℝ)-d) :
    let row := tableCoefficients logInterval c v d p depth mask
    tableCost c v d (maskDot mask profile) ≤ evalUpperRow (row.1 :: row.2) profile := by
  by_cases hz : depth = 0
  · obtain ⟨he, hx⟩ := hzero hz
    dsimp only
    rw [tableCoefficients, if_pos hz]
    simp only [evalUpperRow, List.headD_cons, List.tail_cons, tableZeroSlope]
    simp [tableCost, he, hx, binomialEntropy, pt, Interval.point]
  let y : ℝ := (tangentPoint (c-d) p : ℚ)
  let T := populationPrice y
  let K := selectionPrice y
  let price := tangentWith logInterval (c-d) p
  obtain ⟨ht, hk⟩ := tangent_replay_sound (c-d) p
  change price.1.Contains T at ht
  change price.2.Contains K at hk
  have bcd := binomial_replay_sound c d hd₀ hdc
  change (binomialWith logInterval c d).Contains (binomialEntropy c d) at bcd
  have b1d : (binomialWith logInterval 1 d).Contains (binomialEntropy 1 d) := by
    simpa only [Rat.cast_one, binomialEntropy] using binomial_replay_sound 1 d hd₀ hd₁
  have bcv : (binomialWith logInterval c (1-v)).Contains (binomialEntropy c (1-(v : ℝ))) := by
    simpa only [Rat.cast_sub, Rat.cast_one, binomialEntropy] using binomial_replay_sound c
      (1-v) hv₀ hvc
  have hc := replaySub_sound (replayAdd_sound (replayAdd_sound
    (replaySub_sound (replaySub_sound bcd b1d) bcv) (pointMul_sound (c-d) ht))
    (pointMul_sound (1-d) hk)) (Interval.point_sound (2*v))
  have hs := replaySub_sound (Interval.point_sound 2) hk
  have hslopes := tableSlope_upper mask profile _ _ hs hr
  have hy := tangentPoint_range (c-d) p
  have hy₀ : 0 < y := by dsimp [y]; exact_mod_cast hy.1
  have hy₁ : y < 1 := by dsimp [y]; exact_mod_cast hy.2
  have hmajor := binomialEntropy_le_prices _ _ y hpriv hfit hy₀ hy₁
  dsimp only
  rw [tableCoefficients, if_neg hz]
  simp only [evalUpperRow, List.headD_cons, List.tail_cons]
  have hadd := add_le_add hc.2 hslopes
  push_cast at hadd
  unfold tableCost
  change binomialEntropy ((c : ℝ)-d) (1-(d : ℝ)-maskDot mask profile) ≤
    ((c : ℝ)-d)*T+(1-(d : ℝ)-maskDot mask profile)*K at hmajor
  dsimp only [price, pt] at hadd ⊢
  linarith only [hadd, hmajor]

private theorem dotI_sound (sizes : List ℚ) (bounds : List Interval) (values : List ℝ)
    (h : List.Forall₂ Interval.Contains bounds values) :
    (dotI sizes bounds).Contains ((sizes.zipWith (fun (n : ℚ) v => (n : ℝ)*v) values).sum) := by
  have main (acc : Interval) (x : ℝ) (hx : acc.Contains x) :
      ((sizes.zip bounds).foldl (fun s (n,b) => s +ᵢ pt n *ᵢ b) acc).Contains
        (x + (sizes.zipWith (fun (n : ℚ) v => (n : ℝ)*v) values).sum) := by
    induction h generalizing sizes acc x with
    | nil => simpa using hx
    | @cons b v bs vs hb _ ih =>
      cases sizes with
      | nil => simpa using hx
      | cons n ns =>
        have hfirst := replayAdd_sound hx (pointMul_sound n hb)
        simpa only [List.zip_cons_cons, List.foldl_cons, List.zipWith_cons_cons,
          List.sum_cons, add_assoc] using ih ns _ _ hfirst
  simpa only [dotI, zero_add] using main (pt 0) 0 (by
    simpa only [Rat.cast_zero, pt] using Interval.point_sound 0)

private theorem uniform_replication_cancel (p rate : ℝ) :
    binomialEntropy p (rate*p) - p*binomialEntropy 1 rate = 0 := by
  by_cases hz : p = 0
  · simp [hz, binomialEntropy]
  · have hratio : rate*p/p = rate := mul_div_cancel_right₀ _ hz
    simp only [binomialEntropy, hratio, div_one, one_mul, mul_div_assoc, sub_self]

private def replicationAtom (log : ℚ → Interval) (p w m u : ℚ) (h : Interval) : Interval :=
  let (tn, tk) := tangentWith log p w
  pt m *ᵢ tn +ᵢ pt u *ᵢ tk -ᵢ h

private theorem replicationAtom_sound (p w m u : ℚ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    let y : ℝ := (tangentPoint p w : ℚ)
    (replicationAtom logInterval p w m u (binaryWith logInterval u)).Contains
      ((m : ℝ)*populationPrice y + (u : ℝ)*selectionPrice y - binomialEntropy 1 u) := by
  obtain ⟨hn, hk⟩ := tangent_replay_sound p w
  have huE : (binaryWith logInterval u).Contains (binomialEntropy 1 u) := by
    simpa only [binomialEntropy, div_one, one_mul] using binary_replay_sound u hu hu'
  exact replaySub_sound (replayAdd_sound (pointMul_sound m hn) (pointMul_sound u hk)) huE

private def replicationIntervals (log : ℚ → Interval) (p w : ℚ) (mask u : List ℚ) :
    List Interval :=
  (mask.zip u).map fun (m,ui) => replicationAtom log p w m ui (binaryWith log ui)

private def startupBaseCoefficients (log : ℚ → Interval) (c v d p w : ℚ) (depth : ℕ)
    (sizes mask u owners : List ℚ) : List Interval :=
  let (base, slopes) := tableCoefficients log c v d p depth mask
  if owners.all (· == owners.headD 0) then base :: slopes
  else
    let extra := replicationIntervals log p w mask u
    (base +ᵢ dotI sizes extra) :: List.zipWith sub slopes extra

private def affinePrivateSum (sizes : List ℚ) (profile values : List ℝ) : ℝ :=
  (sizes.zipWith (fun (n : ℚ) x => (n : ℝ)*x) values).sum -
    (profile.zipWith (· * ·) values).sum

private theorem affinePrivateSum_linear (sizes : List ℚ) (profile : List ℝ)
    (rates : List (ℚ × ℚ)) (T K : ℝ) (H : ℚ → ℝ) :
    affinePrivateSum sizes profile (rates.map fun (m,u) => (m : ℝ)*T+(u : ℝ)*K-H u) =
      affinePrivateSum sizes profile (rates.map fun p => (p.1 : ℝ))*T +
      affinePrivateSum sizes profile (rates.map fun p => (p.2 : ℝ))*K -
      affinePrivateSum sizes profile (rates.map fun p => H p.2) := by
  have hF (xs : List ℝ) :
      (xs.zipWith (· * ·) (rates.map fun (m,u) => (m : ℝ)*T+(u : ℝ)*K-H u)).sum =
        (xs.zipWith (· * ·) (rates.map fun p => (p.1 : ℝ))).sum*T +
        (xs.zipWith (· * ·) (rates.map fun p => (p.2 : ℝ))).sum*K -
        (xs.zipWith (· * ·) (rates.map fun p => H p.2)).sum := by
    induction rates generalizing xs with
    | nil => simp
    | cons pair rates ih =>
      obtain ⟨m,u⟩ := pair
      cases xs with
      | nil => simp
      | cons x xs =>
        simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
        rw [ih]
        ring
  unfold affinePrivateSum
  have hs := hF (sizes.map fun (n : ℚ) => (n : ℝ))
  simp only [List.zipWith_map_left] at hs
  rw [hs, hF profile]
  ring

private theorem subtractReplication_slopes (base extras : List Interval) (values profile : List ℝ)
    (he : List.Forall₂ Interval.Contains extras values) (hlen : base.length = extras.length)
    (hr : ∀ r ∈ profile, 0 ≤ r) :
    evalSlopes base profile - (profile.zipWith (· * ·) values).sum ≤
      evalSlopes (List.zipWith sub base extras) profile := by
  induction he generalizing base profile with
  | nil => simp [List.eq_nil_of_length_eq_zero hlen, evalSlopes]
  | @cons extra value extras values hv _ ih =>
    cases base with
    | nil => simp at hlen
    | cons b bs =>
      cases profile with
      | nil => simp [evalSlopes]
      | cons r rs =>
        have hneg := (Interval.neg_sound hv).2
        have ht : (b.hi : ℝ)-value ≤ ((b -ᵢ extra).hi : ℝ) := by
          have ha := upper_add b extra.neg
          unfold sub
          linarith only [ha, hneg]
        have hfirst := mul_le_mul_of_nonneg_right ht (hr r List.mem_cons_self)
        have htail := ih bs rs (by simpa using hlen)
          (fun s hs => hr s (List.mem_cons_of_mem _ hs))
        simp only [evalSlopes, List.zipWith_cons_cons, List.sum_cons] at *
        linarith only [hfirst, htail, sub_mul (b.hi : ℝ) value r, mul_comm r value]

private theorem startupBase_upper (c v d p w : ℚ) (depth : ℕ)
    (sizes mask u owners : List ℚ) (profile : List ℝ)
    (hr : ∀ r ∈ profile, 0 ≤ r) (hx : mask.length = u.length)
    (hu : ∀ rate ∈ u, 0 ≤ rate ∧ rate ≤ 1)
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) (hdc : d ≤ c)
    (hv₀ : 0 ≤ 1-v) (hvc : 1-v ≤ c)
    (hzero : depth = 0 → d = 0 ∧ maskDot mask profile = (v : ℝ))
    (hpriv : 0 ≤ 1-(d : ℝ)-maskDot mask profile)
    (hfit : 1-(d : ℝ)-maskDot mask profile ≤ (c : ℝ)-d) :
    let rates := mask.zip u
    let P := affinePrivateSum sizes profile (rates.map fun p => (p.1 : ℝ))
    let U := affinePrivateSum sizes profile (rates.map fun p => (p.2 : ℝ))
    let H := affinePrivateSum sizes profile (rates.map fun p => binomialEntropy 1 p.2)
    0 ≤ U → U ≤ P →
    ((owners.all (· == owners.headD 0)) = true →
      U = (owners.headD 0 : ℚ)*P ∧ H = P*binomialEntropy 1 (owners.headD 0 : ℚ)) →
    tableCost c v d (maskDot mask profile) + (binomialEntropy P U - H) ≤
      evalUpperRow (startupBaseCoefficients logInterval c v d p w depth sizes mask u owners)
        profile := by
  let rates := mask.zip u
  let P := affinePrivateSum sizes profile (rates.map fun p => (p.1 : ℝ))
  let U := affinePrivateSum sizes profile (rates.map fun p => (p.2 : ℝ))
  let H := affinePrivateSum sizes profile (rates.map fun p => binomialEntropy 1 p.2)
  let tab := tableCoefficients logInterval c v d p depth mask
  let extra := replicationIntervals logInterval p w mask u
  let y : ℝ := (tangentPoint p w : ℚ)
  let vals := rates.map fun (m,u) =>
    (m : ℝ)*populationPrice y + (u : ℝ)*selectionPrice y - binomialEntropy 1 u
  have htab := startup_table_replay_upper c v d p depth mask profile hr hd₀ hd₁ hdc
    hv₀ hvc hzero hpriv hfit
  dsimp only
  intro hU hUP huniform
  cases he : owners.all (· == owners.headD 0) with
  | true =>
    obtain ⟨hUeq, hHeq⟩ := huniform he
    change U = _ at hUeq
    change H = _ at hHeq
    change tableCost c v d (maskDot mask profile) + (binomialEntropy P U - H) ≤ _
    rw [hUeq, hHeq, uniform_replication_cancel, add_zero]
    simpa only [startupBaseCoefficients, he, Bool.true_eq, ite_true] using htab
  | false =>
    have hvals : List.Forall₂ Interval.Contains extra vals := by
      have pointwise (pairs : List (ℚ × ℚ))
          (valid : ∀ p ∈ pairs, 0 ≤ p.2 ∧ p.2 ≤ 1) :
          List.Forall₂ Interval.Contains
            (pairs.map fun (m,ui) => replicationAtom logInterval p w m ui (binaryWith logInterval ui))
            (pairs.map fun (m,ui) => (m : ℝ)*populationPrice y +
              (ui : ℝ)*selectionPrice y - binomialEntropy 1 ui) := by
        induction pairs with
        | nil => exact .nil
        | cons pair pairs ih =>
          have hv := valid pair List.mem_cons_self
          exact .cons (replicationAtom_sound p w pair.1 pair.2 hv.1 hv.2)
            (ih (fun q hq => valid q (List.mem_cons_of_mem _ hq)))
      exact pointwise rates (fun pair hpair => hu pair.2 (List.of_mem_zip hpair).2)
    have heq : tab.2.length = extra.length := by
      unfold tab tableCoefficients
      split <;> simp [extra, replicationIntervals, hx]
    have hslope := subtractReplication_slopes tab.2 extra vals profile hvals heq hr
    have hdot := (dotI_sound sizes extra vals hvals).2
    have hconst := upper_add tab.1 (dotI sizes extra)
    have hlin := affinePrivateSum_linear sizes profile rates
      (populationPrice y) (selectionPrice y) (fun u => binomialEntropy 1 u)
    change affinePrivateSum sizes profile vals =
      P*populationPrice y+U*selectionPrice y-H at hlin
    have hy := tangentPoint_range p w
    have hy₀ : 0 < y := by dsimp [y]; exact_mod_cast hy.1
    have hy₁ : y < 1 := by dsimp [y]; exact_mod_cast hy.2
    have hmaj := binomialEntropy_le_prices P U y hU hUP hy₀ hy₁
    change tableCost c v d (maskDot mask profile) + (binomialEntropy P U - H) ≤ _
    simp only [startupBaseCoefficients, he, Bool.false_eq_true, ite_false, evalUpperRow,
      List.headD_cons, List.tail_cons]
    change _ ≤ ((tab.1 +ᵢ dotI sizes extra).hi : ℝ) +
      evalSlopes (List.zipWith sub tab.2 extra) profile
    change tableCost c v d (maskDot mask profile) ≤ (tab.1.hi : ℝ) +
      evalSlopes tab.2 profile at htab
    unfold affinePrivateSum at hlin
    change (sizes.zipWith (fun (n : ℚ) x => (n : ℝ)*x) vals).sum -
      (profile.zipWith (· * ·) vals).sum =
        P*populationPrice y + U*selectionPrice y - H at hlin
    linarith only [htab, hslope, hdot, hconst, hlin, hmaj]

/-- The three affine coefficient arrays, starting with each intercept.
The operation order follows the reference evaluator's outward rounding. -/
def coefficientsWith (log : ℚ → Interval) (sizes reference : List ℚ) (c v : ℚ) (depth : ℕ)
    (owners : List ℚ) (a k xi : ℚ) : List (List Interval) :=
  let u := List.replicate depth 0 ++ owners
  let mask : List ℚ := List.replicate depth 0 ++ List.replicate owners.length 1
  let d := (sizes.take depth).sum
  let privateMass := List.zipWith (· - ·) sizes reference
  let p := dot mask privateMass
  let x := dot mask reference
  let w := dot u privateMass
  let shells := (sizes.zip reference).zip (u.zip mask)
  let startupBase := startupBaseCoefficients log c v d p w depth sizes mask u owners
  let z := groupCoefficients log c (c-1+x+w) w (dot sizes u) mask u
  let W := omega a k + xi
  [List.zipWith (fun g q => g +ᵢ pt (W-k-1) *ᵢ q) startupBase z,
   List.zipWith (fun r q => r +ᵢ pt (W-k-a) *ᵢ q) (readCoefficients log shells) z,
   z.map fun q => pt k *ᵢ q]

def coefficients := coefficientsWith logInterval

/-- The actual third replay row bounds the real job-column cost on valid counts. -/
theorem column_replay_upper (sizes reference : List ℚ) (c v : ℚ) (depth : ℕ)
    (owners : List ℚ) (a k xi : ℚ) (profile : List ℝ)
    (hk : 0 ≤ k) (hr : ∀ r ∈ profile, 0 ≤ r) :
    let u := List.replicate depth 0 ++ owners
    let mask : List ℚ := List.replicate depth 0 ++ List.replicate owners.length 1
    let x := profileDot (mask.zip u) Prod.fst profile
    let w := (dot sizes u : ℝ) - profileDot (mask.zip u) Prod.snd profile
    0 ≤ w → w ≤ (c : ℝ)-1+x+w →
    (k : ℝ) * binomialEntropy ((c : ℝ)-1+x+w) w ≤
      evalUpperRow ((coefficients sizes reference c v depth owners a k xi)[2]?.getD [])
        profile := by
  let u := List.replicate depth 0 ++ owners
  let mask : List ℚ := List.replicate depth 0 ++ List.replicate owners.length 1
  let wRef := dot u (List.zipWith (· - ·) sizes reference)
  let nRef := c-1+dot mask reference+wRef
  have hy := tangentPoint_range nRef wRef
  have hy₀ : (0 : ℝ) < (tangentPoint nRef wRef : ℚ) := by exact_mod_cast hy.1
  have hy₁ : ((tangentPoint nRef wRef : ℚ) : ℝ) < 1 := by exact_mod_cast hy.2
  dsimp only
  intro hw hw'
  have hmajor := binomialEntropy_le_prices _ _ _ hw hw' hy₀ hy₁
  exact (mul_le_mul_of_nonneg_left hmajor (by exact_mod_cast hk)).trans
    (groupColumnRow_upper c nRef wRef (dot sizes u) k mask u profile hr)

/-- The actual second replay row bounds routed reads, including the group-size charge. -/
theorem read_replay_upper (sizes reference : List ℚ) (c v : ℚ) (depth : ℕ)
    (owners : List ℚ) (a k xi : ℚ) (profile : List ℝ)
    (hs : depth + owners.length ≤ sizes.length)
    (href : depth + owners.length ≤ reference.length)
    (hrate : 0 ≤ omega a k + xi - k - a)
    (hr : ∀ r ∈ profile, 0 ≤ r) :
    let u := List.replicate depth 0 ++ owners
    let mask : List ℚ := List.replicate depth 0 ++ List.replicate owners.length 1
    let shells := (sizes.zip reference).zip (u.zip mask)
    let x := profileDot (mask.zip u) Prod.fst profile
    let w := (dot sizes u : ℝ) - profileDot (mask.zip u) Prod.snd profile
    List.Forall₂ validReadShell shells profile →
    0 ≤ w → w ≤ (c : ℝ)-1+x+w →
    (shells.zipWith shellCost profile).sum +
      ((omega a k + xi - k - a : ℚ) : ℝ) * binomialEntropy ((c : ℝ)-1+x+w) w ≤
      evalUpperRow ((coefficients sizes reference c v depth owners a k xi)[1]?.getD [])
        profile := by
  let u := List.replicate depth 0 ++ owners
  let mask : List ℚ := List.replicate depth 0 ++ List.replicate owners.length 1
  let shells := (sizes.zip reference).zip (u.zip mask)
  let wRef := dot u (List.zipWith (· - ·) sizes reference)
  let nRef := c-1+dot mask reference+wRef
  let rate := omega a k + xi - k - a
  let group := groupCoefficients logInterval c nRef wRef (dot sizes u) mask u
  have hy := tangentPoint_range nRef wRef
  have hy₀ : (0 : ℝ) < (tangentPoint nRef wRef : ℚ) := by exact_mod_cast hy.1
  have hy₁ : ((tangentPoint nRef wRef : ℚ) : ℝ) < 1 := by exact_mod_cast hy.2
  have hlen : (readCoefficients logInterval shells).length = group.length := by
    rw [readCoefficients_length]
    simp only [shells, group, groupCoefficients, List.length_cons, List.length_map,
      List.length_zip, u, mask, List.length_append, List.length_replicate, min_self]
    rw [min_eq_right (le_min hs href)]
  have hne : readCoefficients logInterval shells ≠ [] := by simp [readCoefficients]
  dsimp only
  intro hvalid hw hw'
  have hmajor := binomialEntropy_le_prices _ _ _ hw hw' hy₀ hy₁
  have hgroup := (mul_le_mul_of_nonneg_left hmajor
    (show (0 : ℝ) ≤ (rate : ℚ) by exact_mod_cast hrate)).trans
      (groupColumnRow_upper c nRef wRef (dot sizes u) rate mask u profile hr)
  exact (add_le_add (readRow_upper shells profile hvalid) hgroup).trans
    (evalRows_addScaled _ _ hlen profile rate hr hne)

/-- A zero row encodes the zero affine function at every profile. -/
theorem evalUpperRow_zero (n : ℕ) (profile : List ℝ) :
    evalUpperRow (List.replicate (n+1) (Interval.point 0)) profile = 0 := by
  have hz := tableZeroSlope (List.replicate n (0 : ℚ)) profile
  simp only [List.map_replicate, pt] at hz
  simpa only [evalUpperRow, List.replicate_succ, List.headD_cons, List.tail_cons, Interval.point,
    Rat.cast_zero, zero_add] using hz

/-- Scaling every interval in a row by a nonnegative rational preserves its
upper bound at a nonnegative profile. -/
theorem evalUpperRow_scale (row : List Interval) (profile : List ℝ) (q : ℚ)
    (hr : ∀ r ∈ profile, 0 ≤ r) :
    (q : ℝ) * evalUpperRow row profile ≤
      evalUpperRow (row.map (fun z => Interval.mul scale (Interval.point q) z)) profile := by
  have hi (z : Interval) : (q : ℝ) * (z.hi : ℝ) ≤
      ((Interval.mul scale (Interval.point q) z).hi : ℝ) := by
    have hval : ((Interval.point q).hi : ℝ) * (z.hi : ℝ) ≤
        ((Interval.mul scale (Interval.point q) z).hi : ℝ) := by
      unfold Interval.mul Interval.enclose
      apply le_trans _ (Rat.cast_le.mpr (le_roundUp scale (by decide) _))
      rw [← Rat.cast_mul]
      exact Rat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
    exact hval
  have htail (xs : List Interval) (rs : List ℝ) (hrs : ∀ r ∈ rs, 0 ≤ r) :
      (q : ℝ)*evalSlopes xs rs ≤
        evalSlopes (xs.map (fun z => Interval.mul scale (Interval.point q) z)) rs := by
    induction xs generalizing rs with
    | nil => simp [evalSlopes]
    | cons z xs ih =>
      cases rs with
      | nil => simp [evalSlopes]
      | cons r rs =>
        have h₁ := mul_le_mul_of_nonneg_right (hi z) (hrs r List.mem_cons_self)
        have h₂ := ih rs (fun r h => hrs r (List.mem_cons_of_mem _ h))
        simp only [evalSlopes, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at *
        rw [mul_add, ← mul_assoc]
        exact add_le_add h₁ h₂
  cases row with
  | nil => simp [evalUpperRow, evalSlopes, pt, Interval.point]
  | cons z zs =>
    simp only [evalUpperRow, List.headD_cons, List.tail_cons, List.map_cons]
    rw [mul_add]
    exact add_le_add (hi z) (htail zs profile hr)

def evalRationalRow (row : List ℚ) (profile : List ℝ) : ℝ :=
  (row.headD 0 : ℝ) + (row.tail.zipWith (fun (x : ℚ) r => (x : ℝ)*r) profile).sum

/-- Deduct a rational budget using the replay's rounded intercept. -/
def budgetUpperRow (row : List Interval) (budget : ℚ) : List ℚ :=
  (Interval.add scale (row.headD (Interval.point 0)) (Interval.point (-budget))).hi ::
    row.tail.map Interval.hi

theorem budgetUpperRow_sound (row : List Interval) (profile : List ℝ) (budget : ℚ) :
    evalUpperRow row profile - (budget : ℝ) ≤
      evalRationalRow (budgetUpperRow row budget) profile := by
  have h := upper_add (row.headD (Interval.point 0)) (Interval.point (-budget))
  simp only [evalUpperRow, evalRationalRow, budgetUpperRow,
    List.headD_cons, List.tail_cons, evalSlopes, List.zipWith_map_left, pt]
  change (↑(row.headD (Interval.point 0)).hi : ℝ) + _ - (budget : ℝ) ≤ _
  have hhead : ((row.headD (Interval.point 0)).hi : ℝ) - (budget : ℝ) ≤
      ((Interval.add scale (row.headD (Interval.point 0)) (Interval.point (-budget))).hi : ℝ) := by
    simpa only [Interval.point, Rat.cast_neg, sub_eq_add_neg] using h
  linarith only [hhead]

/-- This is the operation used by the price replay to append one weighted action row. -/
def addWeightedRow (q : ℚ) (left right : List Interval) : List Interval :=
  List.zipWith (fun x y => x +ᵢ pt q *ᵢ y) left right

theorem addWeightedRow_length (q : ℚ) (left right : List Interval) :
    (addWeightedRow q left right).length = min left.length right.length := by
  simp [addWeightedRow]

theorem addWeightedRow_upper (q : ℚ) (left right : List Interval)
    (hsize : left.length = right.length) (hne : left ≠ [])
    (profile : List ℝ) (hr : ∀ r ∈ profile, 0 ≤ r) :
    evalUpperRow left profile + (q : ℝ) * evalUpperRow right profile ≤
      evalUpperRow (addWeightedRow q left right) profile :=
  (add_le_add le_rfl (evalUpperRow_scale right profile q hr)).trans
    (evalRows_addScaled left right hsize profile q hr hne)

private theorem startupBase_length (log : ℚ → Interval) (c v d p w : ℚ)
    (depth : ℕ) (sizes mask u owners : List ℚ) (hx : mask.length = u.length) :
    (startupBaseCoefficients log c v d p w depth sizes mask u owners).length = mask.length+1 := by
  have hs : (tableCoefficients log c v d p depth mask).2.length = mask.length := by
    unfold tableCoefficients
    split <;> simp
  unfold startupBaseCoefficients
  split
  next hbase slopes heq =>
    rw [heq] at hs
    split <;> simp [replicationIntervals, hs, hx]

theorem coefficientsWith_shape (log : ℚ → Interval) (sizes reference : List ℚ)
    (c v : ℚ) (depth : ℕ) (owners : List ℚ) (a k xi : ℚ)
    (hs : depth + owners.length = sizes.length) (href : reference.length = sizes.length) :
    (coefficientsWith log sizes reference c v depth owners a k xi).map List.length =
      List.replicate 3 (sizes.length+1) := by
  have hu : (List.replicate depth (0 : ℚ) ++ owners).length = sizes.length := by
    simpa using hs
  have hm : (List.replicate depth (0 : ℚ) ++ List.replicate owners.length 1).length =
      sizes.length := by simpa using hs
  unfold coefficientsWith
  dsimp only
  simp only [List.map_cons, List.map_nil, List.length_zipWith, readCoefficients_length,
    List.length_zip, groupCoefficients, List.length_cons, List.length_map,
    startupBase_length _ _ _ _ _ _ _ _ _ _ _ (hm.trans hu.symm), hm, hu, href, min_self]
  rfl

/-- The first replay row bounds the full startup charge, including replication
and the group-size term, on profiles with the stated count identities. -/
theorem startup_replay_upper (sizes reference : List ℚ) (c v : ℚ) (depth : ℕ)
    (owners : List ℚ) (a k xi : ℚ) (profile : List ℝ)
    (hrate : 0 ≤ omega a k + xi - k - 1)
    (hr : ∀ r ∈ profile, 0 ≤ r)
    (howners : ∀ rate ∈ owners, 0 ≤ rate ∧ rate ≤ 1) :
    let u := List.replicate depth 0 ++ owners
    let mask : List ℚ := List.replicate depth 0 ++ List.replicate owners.length 1
    let d := (sizes.take depth).sum
    let rates := mask.zip u
    let P := affinePrivateSum sizes profile (rates.map fun p => (p.1 : ℝ))
    let U := affinePrivateSum sizes profile (rates.map fun p => (p.2 : ℝ))
    let H := affinePrivateSum sizes profile (rates.map fun p => binomialEntropy 1 p.2)
    let x := profileDot rates Prod.fst profile
    let w := (dot sizes u : ℝ) - profileDot rates Prod.snd profile
    0 ≤ d → d ≤ 1 → d ≤ c → 0 ≤ 1-v → 1-v ≤ c →
    (depth = 0 → maskDot mask profile = (v : ℝ)) →
    0 ≤ 1-(d : ℝ)-maskDot mask profile →
    1-(d : ℝ)-maskDot mask profile ≤ (c : ℝ)-d →
    0 ≤ U → U ≤ P →
    ((owners.all (· == owners.headD 0)) = true →
      U = (owners.headD 0 : ℚ)*P ∧ H = P*binomialEntropy 1 (owners.headD 0 : ℚ)) →
    0 ≤ w → w ≤ (c : ℝ)-1+x+w →
    tableCost c v d (maskDot mask profile) + (binomialEntropy P U - H) +
      ((omega a k + xi - k - 1 : ℚ) : ℝ) * binomialEntropy ((c : ℝ)-1+x+w) w ≤
      evalUpperRow ((coefficients sizes reference c v depth owners a k xi)[0]?.getD [])
        profile := by
  let u := List.replicate depth 0 ++ owners
  let mask : List ℚ := List.replicate depth 0 ++ List.replicate owners.length 1
  let d := (sizes.take depth).sum
  let pRef := dot mask (List.zipWith (· - ·) sizes reference)
  let wRef := dot u (List.zipWith (· - ·) sizes reference)
  let nRef := c-1+dot mask reference+wRef
  let rate := omega a k + xi - k - 1
  let base := startupBaseCoefficients logInterval c v d pRef wRef depth sizes mask u owners
  let group := groupCoefficients logInterval c nRef wRef (dot sizes u) mask u
  have hx : mask.length = u.length := by simp [mask, u]
  have hu : ∀ r ∈ u, 0 ≤ r ∧ r ≤ 1 := by
    intro r hm
    rcases List.mem_append.mp hm with h | h
    · have he := (List.mem_replicate.mp h).2
      simp [he]
    · exact howners r h
  have hlen : base.length = group.length := by
    rw [show base.length = mask.length+1 from startupBase_length _ _ _ _ _ _ _ _ _ _ _ hx]
    simp only [group, groupCoefficients, List.length_cons, List.length_map, List.length_zip,
      ← hx, min_self]
  have hne : base ≠ [] := by
    intro he
    have hb : base.length = mask.length+1 :=
      startupBase_length _ _ _ _ _ _ _ _ _ _ _ hx
    rw [he] at hb
    simp at hb
  have hy := tangentPoint_range nRef wRef
  have hy₀ : (0 : ℝ) < (tangentPoint nRef wRef : ℚ) := by exact_mod_cast hy.1
  have hy₁ : ((tangentPoint nRef wRef : ℚ) : ℝ) < 1 := by exact_mod_cast hy.2
  dsimp only
  intro hd₀ hd₁ hdc hv₀ hvc hzero hpriv hfit hU hUP huniform hw hw'
  have hb := startupBase_upper c v d pRef wRef depth sizes mask u owners profile hr hx hu
    hd₀ hd₁ hdc hv₀ hvc (fun hz => ⟨by simp [d,hz], hzero hz⟩) hpriv hfit hU hUP huniform
  have hmajor := binomialEntropy_le_prices _ _ _ hw hw' hy₀ hy₁
  have hgroup := (mul_le_mul_of_nonneg_left hmajor
    (show (0 : ℝ) ≤ (rate : ℚ) by exact_mod_cast hrate)).trans
      (groupColumnRow_upper c nRef wRef (dot sizes u) rate mask u profile hr)
  exact (add_le_add hb hgroup).trans (evalRows_addScaled _ _ hlen profile rate hr hne)

private abbrev CappedShell (n : ℚ) (r : ℝ) : Prop :=
  0 ≤ r ∧ r ≤ (n : ℝ)

private theorem affinePrivateSum_mono (sizes : List ℚ) (profile : List ℝ)
    (valid : List.Forall₂ CappedShell sizes profile) (rates : List (ℚ × ℚ))
    (f g : ℚ × ℚ → ℝ) (hfg : ∀ x ∈ rates, f x ≤ g x) :
    affinePrivateSum sizes profile (rates.map f) ≤ affinePrivateSum sizes profile (rates.map g) := by
  induction valid generalizing rates with
  | nil => simp [affinePrivateSum]
  | @cons n r sizes profile hv _ ih =>
    cases rates with
    | nil => simp [affinePrivateSum]
    | cons x xs =>
      have ht := ih xs (fun y hy => hfg y (List.mem_cons_of_mem _ hy))
      have hf := mul_le_mul_of_nonneg_left (hfg x List.mem_cons_self) (sub_nonneg.mpr hv.2)
      simp only [affinePrivateSum, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at *
      linarith only [ht, hf, sub_mul (n : ℝ) r (f x), sub_mul (n : ℝ) r (g x)]

private theorem affinePrivateSum_zero (sizes : List ℚ) (profile : List ℝ)
    (valid : List.Forall₂ CappedShell sizes profile) (rates : List (ℚ × ℚ)) :
    affinePrivateSum sizes profile (rates.map (fun _ => (0 : ℝ))) = 0 := by
  induction valid generalizing rates with
  | nil => simp [affinePrivateSum]
  | @cons n r sizes profile _ _ ih =>
    cases rates with
    | nil => simp [affinePrivateSum]
    | cons x xs => simpa only [affinePrivateSum, List.map_cons, List.zipWith_cons_cons,
        List.sum_cons, mul_zero, zero_add] using ih xs

private theorem rates_mem (depth : ℕ) (owners : List ℚ) (p : ℚ × ℚ)
    (hp : p ∈ (List.replicate depth (0 : ℚ) ++ List.replicate owners.length 1).zip
      (List.replicate depth (0 : ℚ) ++ owners)) :
    p = (0,0) ∨ p.1 = 1 ∧ p.2 ∈ owners := by
  induction depth with
  | zero =>
    right
    obtain ⟨hm, hu⟩ := List.of_mem_zip (by simpa using hp :
      p ∈ (List.replicate owners.length 1).zip owners)
    exact ⟨(List.mem_replicate.mp hm).2, hu⟩
  | succ depth ih =>
    have ht : p = (0,0) ∨ p ∈ (List.replicate depth (0 : ℚ) ++ List.replicate owners.length 1).zip
        (List.replicate depth (0 : ℚ) ++ owners) := by
      apply List.mem_cons.mp
      simpa only [List.replicate_succ, List.cons_append, List.zip_cons_cons] using hp
    exact ht.elim Or.inl ih

private theorem weightedPrivate_bounds (sizes : List ℚ) (profile : List ℝ)
    (valid : List.Forall₂ CappedShell sizes profile) (depth : ℕ) (owners : List ℚ)
    (howners : ∀ u ∈ owners, 0 ≤ u ∧ u ≤ 1) :
    let rates : List (ℚ × ℚ) := (List.replicate depth (0 : ℚ) ++ List.replicate owners.length 1).zip
      (List.replicate depth (0 : ℚ) ++ owners)
    0 ≤ affinePrivateSum sizes profile (rates.map fun p => (p.2 : ℝ)) ∧
      affinePrivateSum sizes profile (rates.map fun p => (p.2 : ℝ)) ≤
        affinePrivateSum sizes profile (rates.map fun p => (p.1 : ℝ)) := by
  let rates : List (ℚ × ℚ) := (List.replicate depth (0 : ℚ) ++ List.replicate owners.length 1).zip
    (List.replicate depth (0 : ℚ) ++ owners)
  have hn (p : ℚ × ℚ) (hp : p ∈ rates) : (0 : ℝ) ≤ p.2 ∧ (p.2 : ℝ) ≤ p.1 := by
    rcases rates_mem depth owners p hp with rfl | ⟨hm, hu⟩
    · norm_num
    · obtain ⟨h0, h1⟩ := howners p.2 hu
      constructor
      · exact_mod_cast h0
      · rw [hm]
        exact_mod_cast h1
  refine ⟨?_, affinePrivateSum_mono sizes profile valid rates _ _ (fun p hp => (hn p hp).2)⟩
  rw [← affinePrivateSum_zero sizes profile valid rates]
  exact affinePrivateSum_mono sizes profile valid rates _ _ (fun p hp => (hn p hp).1)

private theorem affinePrivateSum_scale (sizes : List ℚ) (profile : List ℝ)
    (rates : List (ℚ × ℚ)) (f : ℚ × ℚ → ℝ) (a : ℝ) :
    affinePrivateSum sizes profile (rates.map fun p => a*f p) =
      a * affinePrivateSum sizes profile (rates.map f) := by
  have he (xs : List ℝ) :
      (xs.zipWith (· * ·) (rates.map fun p => a*f p)).sum =
        a*(xs.zipWith (· * ·) (rates.map f)).sum := by
    induction rates generalizing xs with
    | nil => simp
    | cons p ps ih =>
      cases xs with
      | nil => simp
      | cons x xs => simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih]; ring
  have hsize := he (sizes.map fun (n : ℚ) => (n : ℝ))
  simp only [List.zipWith_map_left] at hsize
  unfold affinePrivateSum
  rw [he, hsize]
  ring

private theorem weightedPrivate_uniform (sizes : List ℚ) (profile : List ℝ)
    (depth : ℕ) (owners : List ℚ)
    (hu : (owners.all (· == owners.headD 0)) = true) :
    let rates : List (ℚ × ℚ) := (List.replicate depth (0 : ℚ) ++ List.replicate owners.length 1).zip
      (List.replicate depth (0 : ℚ) ++ owners)
    let P := affinePrivateSum sizes profile (rates.map fun p => (p.1 : ℝ))
    affinePrivateSum sizes profile (rates.map fun p => (p.2 : ℝ)) =
      (owners.headD 0 : ℚ)*P ∧
    affinePrivateSum sizes profile (rates.map fun p => binomialEntropy 1 p.2) =
      P*binomialEntropy 1 (owners.headD 0 : ℚ) := by
  let rates : List (ℚ × ℚ) := (List.replicate depth (0 : ℚ) ++ List.replicate owners.length 1).zip
    (List.replicate depth (0 : ℚ) ++ owners)
  have hp (p : ℚ × ℚ) (hm : p ∈ rates) :
      (p.2 : ℝ) = (owners.headD 0 : ℚ)*(p.1 : ℝ) ∧
        binomialEntropy 1 p.2 = binomialEntropy 1 (owners.headD 0 : ℚ)*(p.1 : ℝ) := by
    rcases rates_mem depth owners p hm with rfl | ⟨hm, hmem⟩
    · norm_num [binomialEntropy]
    · have he : p.2 = owners.headD 0 := eq_of_beq (List.all_eq_true.mp hu _ hmem)
      simp [he, hm]
  have hU : (rates.map fun p => (p.2 : ℝ)) =
      rates.map (fun p => (owners.headD 0 : ℚ)*(p.1 : ℝ)) :=
    List.map_congr_left (fun p hm => (hp p hm).1)
  have hH : (rates.map fun p => binomialEntropy 1 p.2) =
      rates.map (fun p => binomialEntropy 1 (owners.headD 0 : ℚ)*(p.1 : ℝ)) :=
    List.map_congr_left (fun p hm => (hp p hm).2)
  dsimp only
  change affinePrivateSum sizes profile (rates.map fun p => (p.2 : ℝ)) = _ ∧
    affinePrivateSum sizes profile (rates.map fun p => binomialEntropy 1 p.2) = _
  rw [hU, hH, affinePrivateSum_scale, affinePrivateSum_scale]
  exact ⟨rfl, mul_comm _ _⟩

/-- Capped profiles and the owner mask imply the replication count bounds and
all the identities needed by the uniform-owner branch. -/
theorem startup_owner_hypotheses (sizes : List ℚ) (profile : List ℝ)
    (valid : List.Forall₂ CappedShell sizes profile) (depth : ℕ) (owners : List ℚ)
    (howners : ∀ u ∈ owners, 0 ≤ u ∧ u ≤ 1) :
    let rates : List (ℚ × ℚ) := (List.replicate depth (0 : ℚ) ++ List.replicate owners.length 1).zip
      (List.replicate depth (0 : ℚ) ++ owners)
    let P := affinePrivateSum sizes profile (rates.map fun p => (p.1 : ℝ))
    let U := affinePrivateSum sizes profile (rates.map fun p => (p.2 : ℝ))
    let H := affinePrivateSum sizes profile (rates.map fun p => binomialEntropy 1 p.2)
    0 ≤ U ∧ U ≤ P ∧ ((owners.all (· == owners.headD 0)) = true →
      U = (owners.headD 0 : ℚ)*P ∧ H = P*binomialEntropy 1 (owners.headD 0 : ℚ)) := by
  obtain ⟨h₀, h₁⟩ := weightedPrivate_bounds sizes profile valid depth owners howners
  exact ⟨h₀, h₁, weightedPrivate_uniform sizes profile depth owners⟩

private theorem zip_projections (mask u : List ℚ) (hlen : mask.length = u.length) :
    (mask.zip u).map Prod.fst = mask ∧ (mask.zip u).map Prod.snd = u := by
  induction mask generalizing u with
  | nil =>
    rw [List.eq_nil_of_length_eq_zero hlen.symm]
    simp
  | cons m mask ih =>
    cases u with
    | nil => simp at hlen
    | cons a u =>
      obtain ⟨h₁,h₂⟩ := ih u (by simpa using hlen)
      simp [h₁,h₂]

private theorem profileDot_map (rates : List (ℚ × ℚ)) (f : ℚ × ℚ → ℚ) (profile : List ℝ) :
    profileDot rates f profile = maskDot (rates.map f) profile := by
  simp [profileDot, maskDot, List.zipWith_map_left]

private theorem maskDot_comm (rates : List ℚ) (profile : List ℝ) :
    maskDot rates profile = (profile.zipWith (· * ·) (rates.map fun (r : ℚ) => (r : ℝ))).sum := by
  induction rates generalizing profile with
  | nil => simp [maskDot]
  | cons a rates ih =>
    cases profile with
    | nil => simp [maskDot]
    | cons r rs =>
      simp only [maskDot, List.map_cons, List.zipWith_cons_cons, List.sum_cons] at *
      rw [ih rs, mul_comm (a : ℝ) r]

private theorem dot_cast (sizes rates : List ℚ) :
    (dot sizes rates : ℝ) =
      (sizes.zipWith (fun (n : ℚ) (rate : ℝ) => (n : ℝ)*rate)
        (rates.map fun (r : ℚ) => (r : ℝ))).sum := by
  induction sizes generalizing rates with
  | nil => simp [dot]
  | cons n ns ih =>
    cases rates with
    | nil => simp [dot]
    | cons u us =>
      simpa only [dot, List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons, List.sum_cons,
        Rat.cast_add, Rat.cast_mul] using congrArg (fun a : ℝ => (n : ℝ)*(u : ℝ)+a) (ih us)

private theorem maskDot_nonneg (sizes : List ℚ) (profile : List ℝ)
    (valid : List.Forall₂ CappedShell sizes profile) (ms : List ℚ)
    (hm : ∀ m ∈ ms, 0 ≤ m) : 0 ≤ maskDot ms profile := by
  induction valid generalizing ms with
  | nil => simp [maskDot]
  | @cons n r sizes profile hv _ ih =>
    cases ms with
    | nil => simp [maskDot]
    | cons m ms =>
      have hp : (0 : ℝ) ≤ m := by exact_mod_cast hm m List.mem_cons_self
      exact add_nonneg (mul_nonneg hp hv.1)
        (ih ms (fun a ha => hm a (List.mem_cons_of_mem _ ha)))
/-- The owner-selected mass in the replication formula is the same one that
enters the group-size formula. Both group binomial arguments are valid. -/
theorem replay_group_counts (sizes : List ℚ) (profile : List ℝ)
    (valid : List.Forall₂ CappedShell sizes profile) (c : ℚ) (hc : 1 ≤ c)
    (depth : ℕ) (owners : List ℚ) (hu : ∀ u ∈ owners, 0 ≤ u ∧ u ≤ 1) :
    let u := List.replicate depth (0 : ℚ) ++ owners
    let mask : List ℚ := List.replicate depth 0 ++ List.replicate owners.length 1
    let rates := mask.zip u
    let x := profileDot rates Prod.fst profile
    let w := (dot sizes u : ℝ) - profileDot rates Prod.snd profile
    x = maskDot mask profile ∧
      w = affinePrivateSum sizes profile (rates.map fun p => (p.2 : ℝ)) ∧
      0 ≤ w ∧ w ≤ (c : ℝ)-1+x+w := by
  let u := List.replicate depth (0 : ℚ) ++ owners
  let mask : List ℚ := List.replicate depth 0 ++ List.replicate owners.length 1
  have hlen : mask.length = u.length := by simp [mask,u]
  obtain ⟨hm, howner⟩ := zip_projections mask u hlen
  have hx : profileDot (mask.zip u) Prod.fst profile = maskDot mask profile := by
    rw [profileDot_map, hm]
  have hw : (dot sizes u : ℝ) - profileDot (mask.zip u) Prod.snd profile =
      affinePrivateSum sizes profile ((mask.zip u).map fun p => (p.2 : ℝ)) := by
    rw [profileDot_map, howner, maskDot_comm, dot_cast]
    unfold affinePrivateSum
    rw [show ((mask.zip u).map fun p => (p.2 : ℝ)) =
        u.map (fun z : ℚ => (z : ℝ)) by
      simpa only [List.map_map, Function.comp_def] using
        congrArg (List.map (fun z : ℚ => (z : ℝ))) howner]
  have hpos : 0 ≤ maskDot mask profile := by
    apply maskDot_nonneg sizes profile valid
    intro m hm
    rcases List.mem_append.mp hm with h | h
    · simp [(List.mem_replicate.mp h).2]
    · simp [(List.mem_replicate.mp h).2]
  have hW := (weightedPrivate_bounds sizes profile valid depth owners hu).1
  have hc' : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hw₀ : 0 ≤ (dot sizes u : ℝ) - profileDot (mask.zip u) Prod.snd profile := hw.symm ▸ hW
  exact ⟨hx,hw,hw₀,by linarith only [hx, hpos, hc']⟩

private theorem capped_sums (sizes : List ℚ) (profile : List ℝ)
    (valid : List.Forall₂ CappedShell sizes profile) :
    0 ≤ profile.sum ∧ profile.sum ≤ (sizes.sum : ℚ) := by
  induction valid with
  | nil => simp
  | @cons n r ns rs hv _ ih =>
    simpa only [List.sum_cons, Rat.cast_add] using
      And.intro (add_nonneg hv.1 ih.1) (add_le_add hv.2 ih.2)

private theorem maskDot_visible (depth visible : ℕ) (profile : List ℝ)
    (hlen : depth+visible = profile.length) :
    maskDot (List.replicate depth 0 ++ List.replicate visible 1) profile =
      (profile.drop depth).sum := by
  induction depth generalizing profile with
  | zero =>
    induction profile generalizing visible with
    | nil => simp [maskDot]
    | cons r rest ih =>
      cases visible with
      | zero => simp at hlen
      | succ visible =>
        have h : 0+visible = rest.length := by simp at hlen ⊢; omega
        simp only [List.replicate_zero, List.nil_append, List.drop_zero, List.replicate_succ,
          maskDot, List.zipWith_cons_cons, List.sum_cons, Rat.cast_one, one_mul] at *
        rw [ih visible h]
  | succ depth ih =>
    cases profile with
    | nil => simp at hlen
    | cons r rest =>
      have h : depth+visible = rest.length := by simp at hlen; omega
      simpa only [maskDot, List.replicate_succ, List.cons_append, List.zipWith_cons_cons,
        List.sum_cons, Rat.cast_zero, zero_mul, zero_add, List.drop_succ_cons] using ih rest h

/-- A unit population and a capped profile give the erased-prefix bounds
and the visible private mass used in the startup table. -/
theorem replay_table_counts (sizes : List ℚ) (profile : List ℝ)
    (valid : List.Forall₂ CappedShell sizes profile) (c v : ℚ) (hc : 1 ≤ c)
    (hsum : sizes.sum = 1) (hprofile : profile.sum = (v : ℝ))
    (depth visible : ℕ) (hlen : depth+visible = sizes.length) :
    let d := (sizes.take depth).sum
    let mask := List.replicate depth (0 : ℚ) ++ List.replicate visible 1
    let x := maskDot mask profile
    0 ≤ d ∧ d ≤ 1 ∧ d ≤ c ∧ 0 ≤ 1-v ∧ 1-v ≤ c ∧
      (depth = 0 → x = (v : ℝ)) ∧ 0 ≤ 1-(d : ℝ)-x ∧
      1-(d : ℝ)-x ≤ (c : ℝ)-d := by
  let d := (sizes.take depth).sum
  let mask := List.replicate depth (0 : ℚ) ++ List.replicate visible 1
  have hx : maskDot mask profile = (profile.drop depth).sum :=
    maskDot_visible depth visible profile (hlen.trans valid.length_eq)
  have hd : (0 : ℝ) ≤ d :=
    (capped_sums _ _ (List.forall₂_take depth valid)).1.trans
      (capped_sums _ _ (List.forall₂_take depth valid)).2
  have ht := capped_sums _ _ (List.forall₂_drop depth valid)
  have hsumR : (d : ℝ) + ((sizes.drop depth).sum : ℚ) = 1 := by
    have ht := congrArg List.sum (List.take_append_drop depth sizes)
    rw [List.sum_append, hsum] at ht
    exact_mod_cast ht
  have hv := capped_sums _ _ valid
  rw [hsum, hprofile] at hv
  norm_num only [Rat.cast_one] at hv
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hd₁ : (d : ℝ) ≤ 1 := by linarith only [ht.1, ht.2, hsumR]
  have hv₀ : (0 : ℝ) ≤ 1-(v : ℝ) := by linarith only [hv.2]
  have hv₁ : 1-(v : ℝ) ≤ (c : ℝ) := by linarith only [hv.1,hcR]
  refine ⟨by exact_mod_cast hd, by exact_mod_cast hd₁,
    (by exact_mod_cast hd₁ : d ≤ 1).trans hc, by exact_mod_cast hv₀, by exact_mod_cast hv₁,
    ?_, ?_, ?_⟩
  · intro hz
    change maskDot mask profile = (v : ℝ)
    rw [hx, hz, List.drop_zero, hprofile]
  · linarith only [hx, ht.2, hsumR]
  · linarith only [hx, ht.1, hcR]

private theorem readShells_valid (sizes reference : List ℚ) (profile : List ℝ)
    (valid : List.Forall₂ CappedShell sizes profile)
    (u mask : List ℚ)
    (hu : ∀ a ∈ u, 0 ≤ a ∧ a ≤ 1) (hm : ∀ m ∈ mask, 0 ≤ m)
    (hlenR : reference.length = sizes.length)
    (hlenU : u.length = sizes.length) (hlenM : mask.length = sizes.length) :
    List.Forall₂ validReadShell ((sizes.zip reference).zip (u.zip mask)) profile := by
  induction valid generalizing reference u mask with
  | nil => exact .nil
  | @cons n r ns rs hv _ ih =>
    cases reference with
    | nil => simp at hlenR
    | cons ref refs =>
      cases u with
      | nil => simp at hlenU
      | cons rate rates =>
        cases mask with
        | nil => simp at hlenM
        | cons m ms =>
          obtain ⟨hu₀,hu₁⟩ := hu rate List.mem_cons_self
          exact .cons ⟨hm m List.mem_cons_self,hu₀,hu₁,hv.1,hv.2⟩
            (ih refs rates ms (fun a ha => hu a (List.mem_cons_of_mem _ ha))
              (fun a ha => hm a (List.mem_cons_of_mem _ ha))
              (by simpa using hlenR) (by simpa using hlenU) (by simpa using hlenM))

theorem replay_matrix_rates (a k xi : ℚ) (ha : 0 < a) (hk : 1 < k) (hxi : 0 ≤ xi) :
    0 ≤ omega a k + xi - k - 1 ∧ 0 ≤ omega a k + xi - k - a := by
  have hk₀ : 0 < k := by linarith
  by_cases ha₁ : a ≤ 1
  · have hl : max a (max 1 k) = k := by
      rw [max_eq_right hk.le, max_eq_right (ha₁.trans hk.le)]
    have hs : min a (min 1 k) = a := by rw [min_eq_left hk.le, min_eq_left ha₁]
    have hm : a+1+k-k-a = 1 := by ring
    unfold omega
    dsimp only
    rw [hl, hs, hm]
    have hz : 0 ≤ (max 0 ((k+1)*a-k*1))^2/(4*k*1*a) :=
      div_nonneg (sq_nonneg _) (by positivity)
    constructor <;> linarith
  · have h₁a := (lt_of_not_ge ha₁).le
    have hs : min a (min 1 k) = 1 := by rw [min_eq_left hk.le, min_eq_right h₁a]
    rcases le_total a k with h | h
    · have hl : max a (max 1 k) = k := by rw [max_eq_right hk.le, max_eq_right h]
      have hm : a+1+k-k-1 = a := by ring
      unfold omega
      dsimp only
      rw [hl,hs,hm]
      have hz : 0 ≤ (max 0 ((k+a)*1-k*a))^2/(4*k*a*1) :=
        div_nonneg (sq_nonneg _) (by positivity)
      constructor <;> linarith
    · have hl : max a (max 1 k) = a := by rw [max_eq_right hk.le, max_eq_left h]
      have hm : a+1+k-a-1 = k := by ring
      unfold omega
      dsimp only
      rw [hl,hs,hm]
      have hz : 0 ≤ (max 0 ((a+k)*1-a*k))^2/(4*a*k*1) :=
        div_nonneg (sq_nonneg _) (by positivity)
      constructor <;> linarith

private theorem capped_profile_nonneg (sizes : List ℚ) (profile : List ℝ)
    (valid : List.Forall₂ CappedShell sizes profile) : ∀ r ∈ profile, 0 ≤ r := by
  induction valid with
  | nil => simp
  | @cons n r ns rs hv _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hv.1
    · exact ih x hx

/-- The real startup, routed-read and job-column charges for the replay layout. -/
noncomputable def replayActionCosts (sizes reference : List ℚ) (c v : ℚ) (depth : ℕ)
    (owners : List ℚ) (a k xi : ℚ) (profile : List ℝ) : List ℝ :=
  let u := List.replicate depth 0 ++ owners
  let mask : List ℚ := List.replicate depth 0 ++ List.replicate owners.length 1
  let rates := mask.zip u
  let d := (sizes.take depth).sum
  let P := affinePrivateSum sizes profile (rates.map fun p => (p.1 : ℝ))
  let U := affinePrivateSum sizes profile (rates.map fun p => (p.2 : ℝ))
  let H := affinePrivateSum sizes profile (rates.map fun p => binomialEntropy 1 p.2)
  let x := profileDot rates Prod.fst profile
  let w := (dot sizes u : ℝ) - profileDot rates Prod.snd profile
  let Z := binomialEntropy ((c : ℝ)-1+x+w) w
  let shells := (sizes.zip reference).zip (u.zip mask)
  let W := omega a k + xi
  [tableCost c v d (maskDot mask profile) + (binomialEntropy P U-H) +
      ((W-k-1 : ℚ) : ℝ)*Z,
    (shells.zipWith shellCost profile).sum + ((W-k-a : ℚ) : ℝ)*Z,
    (k : ℝ)*Z]

private theorem continuous_zipWith_profile_sum {D : Type*} (n : ℕ) (items : List D)
    (f : D → ℝ → ℝ) (hf : ∀ item, Continuous (f item)) :
    Continuous (fun x : Fin n → ℝ => (items.zipWith f (List.ofFn x)).sum) := by
  induction n generalizing items with
  | zero => simpa using (continuous_const : Continuous (fun _ : Fin 0 → ℝ => (0 : ℝ)))
  | succ n ih =>
    cases items with
    | nil => simpa using (continuous_const : Continuous (fun _ : Fin (n+1) → ℝ => (0 : ℝ)))
    | cons item rest =>
      simp only [List.ofFn_succ, List.zipWith_cons_cons, List.sum_cons]
      exact ((hf item).comp (continuous_apply 0)).add
        ((ih rest).comp (continuous_pi fun i => continuous_apply i.succ))

@[local fun_prop]
private theorem continuous_profileDot (n : ℕ) (shells : List (ℚ × ℚ)) (a : ℚ × ℚ → ℚ) :
    Continuous (fun x : Fin n → ℝ => profileDot shells a (List.ofFn x)) :=
  continuous_zipWith_profile_sum n shells _ (fun _ => continuous_const.mul continuous_id)

@[local fun_prop]
private theorem continuous_maskDot (n : ℕ) (mask : List ℚ) :
    Continuous (fun x : Fin n → ℝ => maskDot mask (List.ofFn x)) :=
  continuous_zipWith_profile_sum n mask _ (fun _ => continuous_const.mul continuous_id)

@[local fun_prop]
private theorem continuous_affinePrivateSum (n : ℕ) (sizes : List ℚ) (values : List ℝ) :
    Continuous (fun x : Fin n → ℝ => affinePrivateSum sizes (List.ofFn x) values) := by
  unfold affinePrivateSum
  simp_rw [List.zipWith_comm_of_comm mul_comm (l := List.ofFn _)]
  exact continuous_const.sub (continuous_zipWith_profile_sum n values _
    (fun _ => continuous_const.mul continuous_id))

@[local fun_prop]
private theorem continuous_tableCost (c v d : ℚ) : Continuous (tableCost c v d) := by
  unfold tableCost
  fun_prop

@[local fun_prop]
private theorem continuous_shellCost (n : ℕ) (shells : List ReadShell) :
    Continuous (fun x : Fin n → ℝ => (shells.zipWith shellCost (List.ofFn x)).sum) := by
  apply continuous_zipWith_profile_sum
  rintro ⟨⟨size, ref⟩, ⟨u, mask⟩⟩
  change Continuous (readShellCost size u mask)
  unfold readShellCost
  fun_prop

/-- Each real cost coordinate is continuous in the finite shell profile. -/
theorem continuous_replayActionCosts (n : ℕ) (sizes reference : List ℚ) (c v : ℚ)
    (depth : ℕ) (owners : List ℚ) (a k xi : ℚ) (i : ℕ) :
    Continuous (fun x : Fin n → ℝ =>
      (replayActionCosts sizes reference c v depth owners a k xi (List.ofFn x))[i]?.getD 0) := by
  rcases i with _ | _ | _ | i
  all_goals
    simp only [replayActionCosts, List.getElem?_cons_zero, List.getElem?_cons_succ,
      List.getElem?_nil, Option.getD_some, Option.getD_none]
    fun_prop

private theorem read_cost_reference (sizes ref₁ ref₂ u mask : List ℚ) (profile : List ℝ)
    (h : ref₁.length = ref₂.length) :
    ((((sizes.zip ref₁).zip (u.zip mask)).zipWith shellCost profile).sum) =
      ((((sizes.zip ref₂).zip (u.zip mask)).zipWith shellCost profile).sum) := by
  induction sizes generalizing ref₁ ref₂ u mask profile with
  | nil => simp
  | cons n ns ih =>
    cases ref₁ with
    | nil =>
      rw [List.eq_nil_of_length_eq_zero h.symm]
    | cons r₁ rs₁ =>
      cases ref₂ with
      | nil => simp at h
      | cons r₂ rs₂ =>
        cases u with
        | nil => simp
        | cons a as =>
          cases mask with
          | nil => simp
          | cons m ms =>
            cases profile with
            | nil => simp
            | cons r rs =>
              simp only [List.zip_cons_cons, List.zipWith_cons_cons, List.sum_cons, shellCost]
              rw [ih rs₁ rs₂ as ms rs (by simpa using h)]

/-- Reference profiles choose tangents for the enclosures. The real cost
vector is fixed across all reference profiles of the correct width. -/
theorem replayActionCosts_reference (sizes ref₁ ref₂ : List ℚ) (c v : ℚ) (depth : ℕ)
    (owners : List ℚ) (a k xi : ℚ) (profile : List ℝ) (h : ref₁.length = ref₂.length) :
    replayActionCosts sizes ref₁ c v depth owners a k xi profile =
      replayActionCosts sizes ref₂ c v depth owners a k xi profile := by
  unfold replayActionCosts
  dsimp only
  rw [read_cost_reference _ _ _ _ _ _ h]

/-- The three executable rows simultaneously bound their real action costs
on a capped profile under the replay's geometry and action guards. -/
theorem coefficients_bound_action (sizes reference : List ℚ) (c v : ℚ) (depth : ℕ)
    (owners : List ℚ) (a k xi : ℚ) (profile : List ℝ)
    (valid : List.Forall₂ CappedShell sizes profile) (hc : 1 ≤ c)
    (hsum : sizes.sum = 1) (hprofile : profile.sum = (v : ℝ))
    (hlen : depth + owners.length = sizes.length) (href : reference.length = sizes.length)
    (howners : ∀ u ∈ owners, 0 ≤ u ∧ u ≤ 1)
    (ha : 0 < a) (hk : 1 < k) (hxi : 0 ≤ xi) :
    List.Forall₂ (fun row cost => row.length = sizes.length+1 ∧
      cost ≤ evalUpperRow row profile) (coefficients sizes reference c v depth owners a k xi)
      (replayActionCosts sizes reference c v depth owners a k xi profile) := by
  let u := List.replicate depth (0 : ℚ) ++ owners
  let mask : List ℚ := List.replicate depth 0 ++ List.replicate owners.length 1
  have huLen : u.length = sizes.length := by simpa [u] using hlen
  have hmLen : mask.length = sizes.length := by simpa [mask] using hlen
  have hu : ∀ a ∈ u, 0 ≤ a ∧ a ≤ 1 := by
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · simp [(List.mem_replicate.mp h).2]
    · exact howners a h
  have hm : ∀ m ∈ mask, 0 ≤ m := by
    intro m hm
    rcases List.mem_append.mp hm with h | h
    · simp [(List.mem_replicate.mp h).2]
    · simp [(List.mem_replicate.mp h).2]
  have hr := capped_profile_nonneg sizes profile valid
  obtain ⟨hrStart,hrRead⟩ := replay_matrix_rates a k xi ha hk hxi
  obtain ⟨hd₀,hd₁,hdc,hv₀,hvc,hzero,hpriv,hfit⟩ :=
    replay_table_counts sizes profile valid c v hc hsum hprofile depth owners.length hlen
  obtain ⟨hU,hUP,huniform⟩ := startup_owner_hypotheses sizes profile valid depth owners howners
  obtain ⟨_,_,hw,hw'⟩ := replay_group_counts sizes profile valid c hc depth owners howners
  have hstart := startup_replay_upper sizes reference c v depth owners a k xi profile
    hrStart hr howners hd₀ hd₁ hdc hv₀ hvc hzero hpriv hfit hU hUP huniform hw hw'
  have hreads := read_replay_upper sizes reference c v depth owners a k xi profile
    hlen.le (hlen.trans href.symm).le hrRead hr
    (readShells_valid sizes reference profile valid u mask hu hm href huLen hmLen) hw hw'
  have hcols := column_replay_upper sizes reference c v depth owners a k xi profile
    (by linarith) hr hw hw'
  have hwidth := coefficientsWith_shape logInterval sizes reference c v depth owners a k xi hlen href
  unfold coefficientsWith at hwidth
  simp only [List.map_cons, List.map_nil, List.replicate_succ, List.replicate_zero,
    List.cons.injEq, and_true] at hwidth
  exact .cons ⟨hwidth.1,hstart⟩ (.cons ⟨hwidth.2.1,hreads⟩
    (.cons ⟨hwidth.2.2,hcols⟩ .nil))

/-- All logarithm arguments of one action. These depend only on the action
data, so executable replay can share rounded logs across vertices. -/
def requiredLogs (sizes reference : List ℚ) (c v : ℚ) (depth : ℕ) (owners : List ℚ) :
    List ℚ :=
  let u := List.replicate depth 0 ++ owners
  let mask : List ℚ := List.replicate depth 0 ++ List.replicate owners.length 1
  let d := (sizes.take depth).sum
  let privateMass := List.zipWith (· - ·) sizes reference
  let p := dot mask privateMass
  let x := dot mask reference
  let w := dot u privateMass
  let rows := ((sizes.zip reference).zip u).map fun ((n,r),ui) =>
    tangentPoint n (r+ui*(n-r))
  let table := if depth = 0 then [] else
    [d/c, d, (1-v)/c, tangentPoint (c-d) p]
  let replication := if owners.all (· == owners.headD 0) then [] else [tangentPoint p w]
  (u ++ rows ++ table ++ replication ++ [tangentPoint (c-1+x+w) w]).flatMap
    fun y => [y, 1-y]

end APSP.PriceCertificate.ActionReplay

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open scoped BigOperators

/-- Every row has at least one supported action. A row that splits over at
least two actions consumes at least one entry beyond that baseline. -/
theorem split_rows_bound {G : Type*} [Fintype G]
    (supportSize : G → ℕ) (splits : Finset G) (extra : ℕ)
    (base : ∀ g, 1 ≤ supportSize g)
    (split : ∀ g ∈ splits, 2 ≤ supportSize g)
    (support : (∑ g, supportSize g) ≤ Fintype.card G + extra) :
    splits.card ≤ extra := by
  classical
  have pointwise (g : G) : 1 + (if g ∈ splits then 1 else 0) ≤ supportSize g := by
    by_cases h : g ∈ splits
    · simpa [h] using split g h
    · simpa [h] using base g
  have count : (∑ g : G, if g ∈ splits then (1 : ℕ) else 0) = splits.card := by
    rw [← Finset.sum_filter]
    have eq : Finset.univ.filter (fun g => g ∈ splits) = splits := by ext g; simp
    simp [eq]
  have total : Fintype.card G + splits.card ≤ ∑ g, supportSize g := calc
    _ = ∑ g : G, ((1 : ℕ) + (if g ∈ splits then 1 else 0)) := by
      simp [Finset.sum_add_distrib, count]
    _ ≤ _ := Finset.sum_le_sum fun g _ => pointwise g
  omega

/-- The change to one weighted coordinate is bounded by the number of rows
that can change times the largest coordinate magnitude of one part. -/
theorem rounded_part_error {G A C : Type*} [Fintype G] [DecidableEq A]
    (changed : Finset G) (fraction : G → A → ℝ) (rounded : G → A)
    (counts : G → C → ℝ) (B : ℝ)
    (prob : ∀ g a, 0 ≤ fraction g a ∧ fraction g a ≤ 1)
    (bounded : ∀ g c, |counts g c| ≤ B)
    (fixed : ∀ g ∉ changed, ∀ a, (if rounded g = a then (1 : ℝ) else 0) = fraction g a)
    (a : A) (c : C) :
    |(∑ g, (if rounded g = a then (1 : ℝ) else 0)*counts g c) -
        ∑ g, fraction g a * counts g c| ≤ (changed.card : ℝ)*B := by
  classical
  let changeAt := fun g =>
    ((if rounded g = a then (1 : ℝ) else 0) - fraction g a) * counts g c
  have zeroOutside (g : G) (hg : g ∉ changed) : changeAt g = 0 := by
    simp [changeAt, fixed g hg a]
  have eq : (∑ g, (if rounded g = a then (1 : ℝ) else 0)*counts g c) -
      ∑ g, fraction g a*counts g c = ∑ g ∈ changed, changeAt g := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul]
    exact (Finset.sum_subset (Finset.subset_univ changed) (fun g _ hg => zeroOutside g hg)).symm
  rw [eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _g ∈ changed, B := by
      apply Finset.sum_le_sum
      intro g _
      have hb : |(if rounded g = a then (1 : ℝ) else 0) - fraction g a| ≤ 1 := by
        have hp := prob g a
        split <;> apply abs_le.mpr <;> constructor <;> linarith
      change |((if rounded g = a then (1 : ℝ) else 0) - fraction g a)*counts g c| ≤ B
      rw [abs_mul]
      exact (mul_le_mul hb (bounded g c) (abs_nonneg _) zero_le_one).trans_eq (one_mul B)
    _ = _ := by simp [nsmul_eq_mul]

/-- Any integer quotas whose total is the number of available rows can be
filled. Apply this to the split rows and the deficits after fixing the others. -/
theorem fill_quotas {G A : Type*} [Fintype G] [Fintype A] [DecidableEq A]
    (quota : A → ℕ) (total : ∑ a, quota a = Fintype.card G) :
    ∃ assign : G → A, ∀ a, (Finset.univ.filter fun g => assign g = a).card = quota a := by
  classical
  have size : Fintype.card G = Fintype.card (Σ a, Fin (quota a)) := by
    simp [Fintype.card_sigma, total]
  let e := Fintype.equivOfCardEq size
  let assign := fun g => (e g).1
  refine ⟨assign, fun a => ?_⟩
  let fiber := Finset.univ.filter fun g => assign g = a
  let backward : Fin (quota a) → fiber := fun i =>
    ⟨e.symm ⟨a,i⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simp [assign]⟩⟩
  have injective : Function.Injective backward := by
    intro i j h
    have gEq := congrArg Subtype.val h
    have pairEq : (⟨a,i⟩ : Σ a, Fin (quota a)) = ⟨a,j⟩ := e.symm.injective gEq
    simpa using pairEq
  have surjective : Function.Surjective backward := by
    rintro ⟨g,hg⟩
    have first : (e g).1 = a := (Finset.mem_filter.mp hg).2
    cases h : e g with
    | mk a' i =>
      rw [h] at first
      change a' = a at first
      subst a'
      refine ⟨i, Subtype.ext ?_⟩
      change e.symm ⟨a,i⟩ = g
      rw [← h, e.symm_apply_apply]
  have eq := Fintype.card_congr (Equiv.ofBijective backward ⟨injective,surjective⟩)
  simpa using eq.symm

/-- At a midpoint-extreme feasible point, the equality constraints restricted
to the strictly positive coordinates have independent columns. -/
theorem positive_support_bound {V E : Type*} [Fintype V] [Fintype E]
    (constraint : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (x : V → ℝ) (positive : ∀ i, 0 < x i)
    (extreme : ∀ y z : V → ℝ, (∀ i, 0 ≤ y i) → (∀ i, 0 ≤ z i) →
      constraint y = constraint x → constraint z = constraint x →
      (∀ i, y i + z i = 2*x i) → y = z) :
    Fintype.card V ≤ Fintype.card E := by
  classical
  cases isEmpty_or_nonempty V with
  | inl _ => simp
  | inr ne =>
    have inj : Function.Injective constraint := by
      intro a b eq
      let v := a-b
      have hv : constraint v = 0 := by simp [v, map_sub, eq]
      let ratio := fun i => x i / (|v i|+1)
      obtain ⟨i, _, min⟩ := Finset.exists_min_image Finset.univ ratio Finset.univ_nonempty
      let ε := ratio i
      have εpos : 0 < ε := div_pos (positive i) (by positivity)
      have perturb (j : V) : |ε*v j| ≤ x j := by
        rw [abs_mul, abs_of_pos εpos]
        have h := (le_div_iff₀ (by positivity : 0 < |v j|+1)).mp
          (min j (Finset.mem_univ j))
        change ε * (|v j|+1) ≤ x j at h
        linarith only [h, εpos]
      have equal := extreme (x + ε • v) (x - ε • v)
        (fun j => by
          change 0 ≤ x j + ε*v j
          linarith only [(abs_le.mp (perturb j)).1])
        (fun j => by
          change 0 ≤ x j - ε*v j
          linarith only [(abs_le.mp (perturb j)).2])
        (by simp [hv]) (by simp [hv]) (fun j => by
          change x j + ε*v j + (x j - ε*v j) = 2*x j
          ring)
      funext j
      have h := congrFun equal j
      change x j + ε*v j = x j - ε*v j at h
      have hzero : ε*v j = 0 := by linarith only [h]
      have hz := (mul_eq_zero.mp hzero).resolve_left εpos.ne'
      exact sub_eq_zero.mp hz
    simpa only [Module.finrank_fintype_fun_eq_card] using
      constraint.finrank_le_finrank_of_injective inj

end APSP.PriceCertificate

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open scoped BigOperators

/-- A bounded nonempty nonnegative equality system has a feasible point
whose support has size at most its number of constraints. -/
theorem sparse_feasible {V E : Type*} [Fintype V] [Fintype E]
    (L : (V → ℝ) →ₗ[ℝ] (E → ℝ)) (rhs : E → ℝ) (initial : V → ℝ)
    (initNonneg : ∀ i, 0 ≤ initial i) (initEq : L initial = rhs)
    (bounded : ∀ z : V → ℝ, (∀ i, 0 ≤ z i) → L z = rhs → ∀ i, z i ≤ 1) :
    ∃ x : V → ℝ, (∀ i, 0 ≤ x i) ∧ L x = rhs ∧
      (Finset.univ.filter fun i => 0 < x i).card ≤ Fintype.card E := by
  classical
  let feasible : Set (V → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ L x = rhs}
  have closedNonneg : IsClosed {x : V → ℝ | ∀ i, 0 ≤ x i} := by
    have eq : {x : V → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : V, {x : V → ℝ | 0 ≤ x i} := by
      ext x; simp
    rw [eq]
    exact isClosed_iInter fun i => isClosed_le continuous_const
      (continuous_apply i : Continuous (fun x : V → ℝ => x i))
  have closed : IsClosed feasible :=
    closedNonneg.inter (isClosed_eq L.continuous_of_finiteDimensional continuous_const)
  have compactBox : IsCompact (Set.pi Set.univ (fun _ : V => Set.Icc (0:ℝ) 1)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have compact := compactBox.of_isClosed_subset closed (show feasible ⊆ _ from by
    intro x hx
    exact fun i _ => ⟨hx.1 i, bounded x hx.1 hx.2 i⟩)
  obtain ⟨x,hx⟩ := compact.extremePoints_nonempty ⟨initial, initNonneg, initEq⟩
  obtain ⟨feas, extreme⟩ := mem_extremePoints.mp hx
  let support := Finset.univ.filter fun i => 0 < x i
  let extend : (support → ℝ) →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun y i => if h : i ∈ support then y ⟨i,h⟩ else 0
      map_add' := fun y z => by
        funext i
        by_cases h : i ∈ support <;> simp [h]
      map_smul' := fun t y => by
        funext i
        by_cases h : i ∈ support <;> simp [h] }
  have ext_eval (y : support → ℝ) (i : V) (h : i ∈ support) :
      extend y i = y ⟨i,h⟩ := dif_pos h
  have outside (y : support → ℝ) (i : V) (h : i ∉ support) :
      extend y i = 0 := dif_neg h
  let restrict := fun i : support => x i.val
  have xext : extend restrict = x := by
    funext i
    by_cases hi : i ∈ support
    · exact ext_eval restrict i hi
    · rw [outside _ _ hi]
      have notPos : ¬ 0 < x i := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      exact le_antisymm (feas.1 i) (le_of_not_gt notPos)
  have n := positive_support_bound (L.comp extend) restrict
    (fun i => (Finset.mem_filter.mp i.property).2) (by
      intro y z hy hz hyEq hzEq mid
      have yfeas : extend y ∈ feasible := by
        refine ⟨fun i => ?_, ?_⟩
        · by_cases h : i ∈ support
          · rw [ext_eval y i h]; exact hy _
          · rw [outside y i h]
        · change L (extend y) = L (extend restrict) at hyEq
          rw [hyEq, xext]
          exact feas.2
      have zfeas : extend z ∈ feasible := by
        refine ⟨fun i => ?_, ?_⟩
        · by_cases h : i ∈ support
          · rw [ext_eval z i h]; exact hz _
          · rw [outside z i h]
        · change L (extend z) = L (extend restrict) at hzEq
          rw [hzEq, xext]
          exact feas.2
      have seg : x ∈ openSegment ℝ (extend y) (extend z) := by
        refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
        funext i
        change (1/2:ℝ)*extend y i + (1/2:ℝ)*extend z i = x i
        by_cases h : i ∈ support
        · rw [ext_eval y i h, ext_eval z i h]
          have he := mid ⟨i,h⟩
          change y ⟨i,h⟩ + z ⟨i,h⟩ = 2*x i at he
          linarith
        · rw [outside y i h, outside z i h, ← xext]
          rw [outside restrict i h]
          norm_num
      obtain ⟨yeq, zeq⟩ := extreme _ yfeas _ zfeas seg
      funext i
      have eq := congrFun (yeq.trans zeq.symm) i.val
      rwa [ext_eval y _ i.property, ext_eval z _ i.property] at eq)
  exact ⟨x,feas.1,feas.2,by simpa using n⟩

/-- The row-sum and per-action count equations for the geometric parts. -/
noncomputable def partConstraints {G A C : Type*} [Fintype G] [Fintype A]
    (counts : G → C → ℝ) : (G × A → ℝ) →ₗ[ℝ] (G ⊕ (A × C) → ℝ) where
  toFun x := Sum.elim (fun g => ∑ a, x (g,a))
    (fun ac => ∑ g, x (g,ac.1) * counts g ac.2)
  map_add' x y := by
    funext i
    cases i <;> simp [Finset.sum_add_distrib, add_mul]
  map_smul' r x := by
    funext i
    cases i <;> simp [Finset.mul_sum, mul_assoc]

theorem sparse_geometric_assignment {G A C : Type*} [Fintype G] [Fintype A] [Fintype C]
    (counts : G → C → ℝ) (weight : A → ℝ)
    (hn : ∀ a, 0 ≤ weight a) (hm : ∑ a, weight a = 1) :
    ∃ x : G × A → ℝ, (∀ g a, 0 ≤ x (g,a)) ∧ (∀ g, ∑ a, x (g,a) = 1) ∧
      (∀ a c, ∑ g, x (g,a)*counts g c = weight a * ∑ g, counts g c) ∧
      (Finset.univ.filter fun ga => 0 < x ga).card ≤
        Fintype.card G + Fintype.card A * Fintype.card C := by
  classical
  let L := partConstraints (A := A) counts
  let initial := fun ga : G × A => weight ga.2
  have row (x : G × A → ℝ) (eq : L x = L initial) (g : G) : ∑ a, x (g,a) = 1 := by
    have h := congrFun eq (Sum.inl g)
    exact h.trans hm
  obtain ⟨x,hx,eq,sparse⟩ := sparse_feasible L (L initial) initial
    (fun ga => hn ga.2) rfl (by
      intro z hz zeq ga
      calc
        z ga ≤ ∑ a, z (ga.1,a) :=
          Finset.single_le_sum (fun a _ => hz (ga.1,a)) (Finset.mem_univ ga.2)
        _ = 1 := row z zeq ga.1)
  refine ⟨x, fun g a => hx (g,a), row x eq, ?_, ?_⟩
  · intro a c
    have h := congrFun eq (Sum.inr (a,c))
    change (∑ g, x (g,a)*counts g c) = ∑ g, weight a * counts g c at h
    simpa only [Finset.mul_sum] using h
  · simpa only [Fintype.card_sum, Fintype.card_prod] using sparse

end APSP.PriceCertificate

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open scoped BigOperators

private theorem sum_kept_changed {G T : Type*} [Fintype G] [DecidableEq G]
    [AddCommMonoid T] (changed : Finset G) (f : G → T) :
    (∑ g ∈ Finset.univ \ changed, f g) + (∑ g ∈ changed, f g) = ∑ g, f g :=
  Finset.sum_sdiff (Finset.subset_univ changed)

/-- Extend an assignment on the fixed rows to meet the integer quotas,
provided the fractional assignment already meets those quotas. -/
theorem round_part_quotas {G A : Type*} [Fintype G] [Fintype A] [DecidableEq A]
    (changed : Finset G) (fixed : G → A) (x : G → A → ℝ) (quota : A → ℕ)
    (nonnegative : ∀ g a, 0 ≤ x g a) (rows : ∀ g, ∑ a, x g a = 1)
    (cols : ∀ a, ∑ g, x g a = quota a)
    (agree : ∀ g ∉ changed, ∀ a, x g a = if fixed g = a then 1 else 0) :
    ∃ assign : G → A, (∀ g ∉ changed, assign g = fixed g) ∧
      ∀ a, (Finset.univ.filter fun g => assign g = a).card = quota a := by
  classical
  let kept := Finset.univ \ changed
  let used := fun a => (kept.filter fun g => fixed g = a).card
  have fixedMass (a : A) : (∑ g ∈ kept, x g a) = (used a : ℝ) := by
    unfold used
    simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g hg
    have outside := (Finset.mem_sdiff.mp hg).2
    rw [agree g outside a]
    split <;> norm_num
  have usedLe (a : A) : used a ≤ quota a := by
    have h := sum_kept_changed changed (fun g => x g a)
    rw [fixedMass a, cols a] at h
    have nonneg : 0 ≤ ∑ g ∈ changed, x g a :=
      Finset.sum_nonneg fun g _ => nonnegative g a
    exact_mod_cast (show (used a : ℝ) ≤ (quota a : ℝ) by linarith)
  let deficit := fun a => quota a - used a
  have deficitMass (a : A) : (deficit a : ℝ) = ∑ g ∈ changed, x g a := by
    have h := sum_kept_changed changed (fun g => x g a)
    rw [fixedMass a, cols a] at h
    dsimp [deficit]
    rw [Nat.cast_sub (usedLe a)]
    linarith
  have total : ∑ a, deficit a = Fintype.card changed := by
    have h : (∑ a, (deficit a : ℝ)) = (changed.card : ℝ) := by
      simp only [deficitMass]
      rw [Finset.sum_comm]
      simp [rows]
    rw [Fintype.card_coe]
    exact_mod_cast h
  obtain ⟨fill,hfill⟩ := fill_quotas (G := changed) deficit total
  let assign := fun g => if h : g ∈ changed then fill ⟨g,h⟩ else fixed g
  refine ⟨assign, fun g hg => by simp [assign, hg], ?_⟩
  intro a
  have fixedCount :
      (∑ g ∈ kept, if assign g = a then (1 : ℕ) else 0) = used a := by
    unfold used
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g hg
    simp [assign, (Finset.mem_sdiff.mp hg).2]
  have changedCount :
      (∑ g ∈ changed, if assign g = a then (1 : ℕ) else 0) = deficit a := by
    have eq :
        (∑ g ∈ changed.attach, if fill g = a then (1 : ℕ) else 0) = deficit a := by
      have all : (Finset.univ : Finset changed) = changed.attach := by ext g; simp
      simpa only [Finset.card_eq_sum_ones, Finset.sum_filter, all] using hfill a
    have eq' :
        (∑ g ∈ changed.attach, if assign g.val = a then (1 : ℕ) else 0) =
          ∑ g ∈ changed.attach, if fill g = a then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro g _
      simp [assign, g.property]
    exact (Finset.sum_attach changed (fun g => if assign g = a then (1 : ℕ) else 0)).symm.trans
      (eq'.trans eq)
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [← sum_kept_changed changed (fun g => if assign g = a then (1 : ℕ) else 0)]
  change (∑ g ∈ kept, if assign g = a then (1 : ℕ) else 0) + _ = _
  rw [fixedCount, changedCount]
  exact Nat.add_sub_of_le (usedLe a)

/-- Realize the requested action shares by exact integer quotas with a
discrepancy independent of the number of geometric parts. -/
theorem integral_geometric_assignment {G A C : Type*}
    [Fintype G] [Fintype A] [Fintype C] [DecidableEq A]
    (counts : G → C → ℝ) (weight : A → ℝ) (quota : A → ℕ) (B : ℝ)
    (hn : ∀ a, 0 ≤ weight a) (hm : ∑ a, weight a = 1)
    (hq : ∀ a, (quota a : ℝ) = (Fintype.card G : ℝ)*weight a)
    (unit : C) (unitCount : ∀ g, counts g unit = 1)
    (hB : 0 ≤ B) (bounded : ∀ g c, |counts g c| ≤ B) :
    ∃ assign : G → A, (∀ a, (Finset.univ.filter fun g => assign g = a).card = quota a) ∧
      ∀ a c, |(∑ g, (if assign g = a then (1 : ℝ) else 0)*counts g c) -
          weight a * (∑ g, counts g c)| ≤ (Fintype.card A * Fintype.card C : ℕ)*B := by
  classical
  obtain ⟨x,hx,rows,mass,sparse⟩ := sparse_geometric_assignment counts weight hn hm
  let fan := fun g : G => Finset.univ.filter fun a : A => 0 < x (g,a)
  let changed := Finset.univ.filter fun g : G => 2 ≤ (fan g).card
  have member (g : G) (a : A) : a ∈ fan g ↔ 0 < x (g,a) := by simp [fan]
  have nonempty (g : G) : (fan g).Nonempty := by
    by_contra no
    have zero (a : A) : x (g,a) = 0 := by
      have h : ¬ 0 < x (g,a) := fun h => no ⟨a,(member g a).2 h⟩
      exact le_antisymm (le_of_not_gt h) (hx g a)
    simpa [zero] using rows g
  let fixed := fun g => (nonempty g).choose
  have agree (g : G) (hg : g ∉ changed) (a : A) :
      x (g,a) = if fixed g = a then 1 else 0 := by
    have few : (fan g).card ≤ 1 := by
      have h : ¬ 2 ≤ (fan g).card := fun h => hg (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      omega
    have mem : fixed g ∈ fan g := (nonempty g).choose_spec
    have zero (b : A) (hb : b ≠ fixed g) : x (g,b) = 0 := by
      have notPos : ¬ 0 < x (g,b) := fun hp =>
        hb (Finset.card_le_one.mp few b ((member g b).2 hp) (fixed g) mem)
      exact le_antisymm (le_of_not_gt notPos) (hx g b)
    by_cases eq : fixed g = a
    · have hsum := Finset.sum_eq_single (s := Finset.univ) (f := fun b => x (g,b))
        (fixed g) (fun b _ hb => zero b hb) (by simp)
      rw [rows g, eq] at hsum
      simp [eq, hsum.symm]
    · simp [eq, zero a (Ne.symm eq)]
  have supportSum : (∑ g, (fan g).card) =
      (Finset.univ.filter fun ga => 0 < x ga).card := by
    simp only [fan, Finset.card_eq_sum_ones, Finset.sum_filter]
    symm
    exact Fintype.sum_prod_type _
  have splits : changed.card ≤ Fintype.card A * Fintype.card C :=
    split_rows_bound (fun g => (fan g).card) changed _
      (fun g => Finset.card_pos.mpr (nonempty g))
      (fun g hg => (Finset.mem_filter.mp hg).2) (supportSum.trans_le sparse)
  have cols (a : A) : ∑ g, x (g,a) = (quota a : ℝ) := by
    have h := mass a unit
    simp only [unitCount, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    rw [hq]
    simpa only [mul_comm] using h
  obtain ⟨assign, fixedAgree, quotaAgree⟩ :=
    round_part_quotas changed fixed (fun g a => x (g,a)) quota hx rows cols agree
  refine ⟨assign, quotaAgree, fun a c => ?_⟩
  rw [← mass a c]
  have error := rounded_part_error changed (fun g a => x (g,a)) assign counts B
    (fun g a => ⟨hx g a, by
      rw [← rows g]
      exact Finset.single_le_sum (fun b _ => hx g b) (Finset.mem_univ a)⟩)
    bounded (fun g hg a => by rw [fixedAgree g hg]; exact (agree g hg a).symm) a c
  exact error.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast splits) hB)

end APSP.PriceCertificate

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open scoped BigOperators

/-- Profiles with fixed total resolution and a cap for each shell. -/
def cappedProfiles {I : Type*} [Fintype I] (sizes : I → ℝ) (mass : ℝ) : Set (I → ℝ) :=
  Set.Icc 0 sizes ∩ {r | ∑ i, r i = mass}

theorem isCompact_cappedProfiles {I : Type*} [Fintype I] (sizes : I → ℝ) (mass : ℝ) :
    IsCompact (cappedProfiles sizes mass) := by
  refine isCompact_Icc.inter_right ?_
  exact isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const

theorem cappedProfiles_nonempty {I : Type*} [Fintype I] (sizes : I → ℝ) (mass : ℝ)
    (hs : ∀ i, 0 ≤ sizes i) (hsum : ∑ i, sizes i = 1) (hm : 0 ≤ mass) (hm' : mass ≤ 1) :
    (cappedProfiles sizes mass).Nonempty := by
  refine ⟨fun i => mass * sizes i, ⟨?_, ?_⟩, ?_⟩
  · intro i
    exact mul_nonneg hm (hs i)
  · intro i
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hm' (hs i)
  · change (∑ i, mass * sizes i) = mass
    rw [← Finset.mul_sum, hsum, mul_one]

/-- Adjust a capped vector to the target mass, distributing a deficit
over its unused capacity or scaling away an excess. The total absolute
change is exactly the mass error. -/
theorem cappedProfiles_repair_mass {I : Type*} [Fintype I] (sizes y : I → ℝ) (mass : ℝ)
    (hy0 : ∀ i, 0 ≤ y i) (hy1 : ∀ i, y i ≤ sizes i)
    (hm0 : 0 ≤ mass) (hm1 : mass ≤ ∑ i, sizes i) :
    ∃ z ∈ cappedProfiles sizes mass,
      (∑ i, |z i - y i|) = |mass - ∑ i, y i| := by
  let total := ∑ i, y i
  let capacity := ∑ i, sizes i
  by_cases he : mass = total
  · exact ⟨y, ⟨⟨hy0, hy1⟩, he.symm⟩, by simp [he, total]⟩
  by_cases hlt : total < mass
  · have hroom : 0 < capacity-total := by linarith
    let θ := (mass-total)/(capacity-total)
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlt.le) hroom.le
    have hθ1 : θ ≤ 1 := (div_le_one₀ hroom).mpr (sub_le_sub_right hm1 _)
    let z := fun i => y i + θ*(sizes i-y i)
    have hz0 (i) : y i ≤ z i :=
      le_add_of_nonneg_right (mul_nonneg hθ0 (sub_nonneg.mpr (hy1 i)))
    have hz1 (i) : z i ≤ sizes i := by
      have h := mul_le_of_le_one_left (sub_nonneg.mpr (hy1 i)) hθ1
      dsimp only [z]
      linarith
    have hsum : (∑ i, z i) = mass := by
      simp only [z, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
      change total + (mass-total)/(capacity-total)*(capacity-total) = mass
      rw [div_mul_cancel₀ _ hroom.ne']
      ring
    refine ⟨z, ⟨⟨fun i => (hy0 i).trans (hz0 i), hz1⟩, hsum⟩, ?_⟩
    simp only [abs_of_nonneg (sub_nonneg.mpr (hz0 _))]
    rw [Finset.sum_sub_distrib, hsum, abs_of_nonneg (sub_nonneg.mpr hlt.le)]
  · have hgt : mass < total := lt_of_le_of_ne (le_of_not_gt hlt) he
    have ht : 0 < total := hm0.trans_lt hgt
    let θ := mass/total
    have hθ0 : 0 ≤ θ := div_nonneg hm0 ht.le
    have hθ1 : θ ≤ 1 := (div_le_one₀ ht).mpr hgt.le
    let z := fun i => θ*y i
    have hz1 (i) : z i ≤ y i := mul_le_of_le_one_left (hy0 i) hθ1
    have hsum : (∑ i, z i) = mass := by
      simp only [z, ← Finset.mul_sum]
      exact div_mul_cancel₀ _ ht.ne'
    refine ⟨z, ⟨⟨fun i => mul_nonneg hθ0 (hy0 i), fun i => (hz1 i).trans (hy1 i)⟩, hsum⟩, ?_⟩
    simp only [abs_of_nonpos (sub_nonpos.mpr (hz1 _))]
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, hsum,
      abs_of_nonpos (sub_nonpos.mpr hgt.le)]

/-- Physical profiles with slightly oversized shells or a rounded total
mass can be repaired inside the certified domain. Each shell-cap error
contributes at most twice to the total absolute change. -/
theorem cappedProfiles_repair {I : Type*} [Fintype I] (sizes x : I → ℝ) (mass : ℝ)
    (hs : ∀ i, 0 ≤ sizes i) (hx : ∀ i, 0 ≤ x i)
    (hm0 : 0 ≤ mass) (hm1 : mass ≤ ∑ i, sizes i) :
    ∃ z ∈ cappedProfiles sizes mass,
      (∑ i, |z i - x i|) ≤ |mass - ∑ i, x i| +
        2 * ∑ i, max 0 (x i-sizes i) := by
  let y := fun i => min (sizes i) (x i)
  have hy0 (i) : 0 ≤ y i := le_min (hs i) (hx i)
  have hy1 (i) : y i ≤ sizes i := min_le_left _ _
  have hy2 (i) : y i ≤ x i := min_le_right _ _
  have he (i) : |y i-x i| = max 0 (x i-sizes i) := by
    by_cases h : x i ≤ sizes i
    · simp [y, min_eq_right h, max_eq_left (sub_nonpos.mpr h)]
    · simp [y, min_eq_left (le_of_not_ge h), max_eq_right (sub_nonneg.mpr (le_of_not_ge h)),
        abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]
  obtain ⟨z, hz, hrepair⟩ := cappedProfiles_repair_mass sizes y mass hy0 hy1 hm0 hm1
  refine ⟨z, hz, ?_⟩
  have hsum : |(∑ i, x i)-(∑ i, y i)| = ∑ i, max 0 (x i-sizes i) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Finset.sum_le_sum fun i _ => hy2 i)), ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← he, abs_of_nonpos (sub_nonpos.mpr (hy2 i)), neg_sub]
  calc
    _ ≤ ∑ i, (|z i-y i| + |y i-x i|) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sub_add_sub_cancel] using abs_add_le (z i-y i) (y i-x i)
    _ = |mass - ∑ i, y i| + ∑ i, max 0 (x i-sizes i) := by
      rw [Finset.sum_add_distrib, hrepair]
      simp only [he]
    _ ≤ _ := by
      have h := abs_add_le (mass - ∑ i, x i) ((∑ i, x i)-(∑ i, y i))
      rw [sub_add_sub_cancel, hsum] at h
      linarith



/-- If every normalized nonnegative price admits an action of nonpositive
priced excess, a convex mixture has nonpositive excess in every coordinate. -/
theorem prices_imply_mixture {I A : Type*} [Fintype I] [Finite A]
    (cost : A → I → ℝ)
    (priced : ∀ p : I → ℝ, (∀ i, 0 ≤ p i) → (∑ i, p i = 1) →
      ∃ a : A, (∑ i, p i * cost a i) ≤ 0)
    (nonempty : Nonempty A) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (actions : J → A),
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      ∀ i, (∑ j, w j * cost (actions j) i) ≤ 0 := by
  classical
  let orthant : Set (I → ℝ) := {x | ∀ i, x i ≤ 0}
  let hull := convexHull ℝ (Set.range cost)
  have ho : Convex ℝ orthant := by
    intro x hx y hy a b ha hb _ i
    change a*x i + b*y i ≤ 0
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx i))
      (mul_nonpos_of_nonneg_of_nonpos hb (hy i))
  have closed : IsClosed orthant := by
    change IsClosed {x : I → ℝ | ∀ i, x i ≤ 0}
    have eq : {x : I → ℝ | ∀ i, x i ≤ 0} = ⋂ i : I, {x : I → ℝ | x i ≤ 0} := by
      ext x
      simp
    rw [eq]
    exact isClosed_iInter fun i => isClosed_le
      (continuous_apply i : Continuous (fun x : I → ℝ => x i)) continuous_const
  have meet : ∃ x ∈ hull, x ∈ orthant := by
    by_contra! empty
    have disj : Disjoint orthant hull := Set.disjoint_left.mpr
      (fun x hx hy => empty x hy hx)
    obtain ⟨f, u, v, outer, huv, inner⟩ :=
      geometric_hahn_banach_closed_compact ho closed (convex_convexHull ℝ _)
        ((Set.finite_range cost).isCompact_convexHull ℝ) disj
    let coeff := fun i : I => f (Pi.single i 1)
    have pos_u : 0 < u := by
      simpa using outer 0 (show (0 : I → ℝ) ∈ orthant from fun _ => le_rfl)
    have hp (i : I) : 0 ≤ coeff i := by
      by_contra! neg
      let t := (u+1)/coeff i
      have ht : t ≤ 0 := (div_neg_of_pos_of_neg (by linarith) neg).le
      have member : t • Pi.single i (1 : ℝ) ∈ orthant := by
        intro j
        by_cases h : j = i
        · subst j
          simpa using ht
        · simp [h]
      have hb := outer _ member
      rw [map_smul] at hb
      change t * coeff i < u at hb
      have eq : t * coeff i = u+1 := by dsimp [t]; field_simp [neg.ne]
      rw [eq] at hb
      linarith
    have represent (x : I → ℝ) : f x = ∑ i, coeff i * x i := by
      conv_lhs => rw [← Finset.univ_sum_single x]
      simp only [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      have eq : Pi.single i (x i) = x i • Pi.single i (1 : ℝ) := by
        ext j
        by_cases h : j = i <;> simp [h]
      rw [eq, map_smul]
      exact mul_comm _ _
    let M := ∑ i, coeff i
    have hM : 0 < M := by
      obtain ⟨a⟩ := nonempty
      have hfa := inner (cost a) (subset_convexHull ℝ _ ⟨a,rfl⟩)
      have hm : 0 ≤ M := Finset.sum_nonneg fun i _ => hp i
      rcases hm.eq_or_lt with hzero | hpos
      · have hc (i : I) : coeff i = 0 := by
          have hle : coeff i ≤ M :=
            Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
          exact le_antisymm (hle.trans hzero.ge) (hp i)
        simp [represent, hc] at hfa
        linarith
      · exact hpos
    obtain ⟨a, ha⟩ := priced (fun i => coeff i/M)
      (fun i => div_nonneg (hp i) hM.le)
      (by rw [← Finset.sum_div]; exact div_self hM.ne')
    have hfa := inner (cost a) (subset_convexHull ℝ _ ⟨a,rfl⟩)
    rw [represent] at hfa
    have eq : (∑ i, coeff i/M * cost a i) = (∑ i, coeff i * cost a i)/M := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [eq] at ha
    have hle := (div_le_iff₀ hM).mp ha
    linarith
  obtain ⟨x, hx, hneg⟩ := meet
  obtain ⟨J, inst, w, z, hn, hsum, hz, eq⟩ := mem_convexHull_iff_exists_fintype.mp hx
  let a (j : J) := Classical.choose (hz j)
  have az (j : J) : cost (a j) = z j := Classical.choose_spec (hz j)
  refine ⟨J, inst, w, a, hn, hsum, fun i => ?_⟩
  have atI := congrFun eq i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at atI
  simpa only [az, atI] using hneg i

/-- Strict negative prices on a compact set of profiles give a single
positive reserve for the finite menu, uniformly over those profiles. -/
theorem strict_prices_imply_uniform_mixture {X I A : Type*} [TopologicalSpace X]
    [Fintype I] [Nonempty I] [Fintype A] [Nonempty A]
    (profiles : Set X) (compact : IsCompact profiles) (hne : profiles.Nonempty)
    (cost : X → A → I → ℝ)
    (cont : ∀ a i, ContinuousOn (fun x => cost x a i) profiles)
    (priced : ∀ x ∈ profiles, ∀ p ∈ stdSimplex ℝ I,
      ∃ a, (∑ i, p i * cost x a i) < 0) :
    ∃ reserve : ℝ, 0 < reserve ∧ ∀ x ∈ profiles, ∃ w : A → ℝ,
      (∀ a, 0 ≤ w a) ∧ ∑ a, w a = 1 ∧ ∀ i, (∑ a, w a * cost x a i) ≤ -reserve := by
  classical
  let domain := profiles ×ˢ stdSimplex ℝ I
  let value (a : A) (y : X × (I → ℝ)) := ∑ i, y.2 i * cost y.1 a i
  let optimum (y : X × (I → ℝ)) := Finset.univ.inf' Finset.univ_nonempty (fun a => value a y)
  have hvalue (a : A) : ContinuousOn (value a) domain := by
    apply continuousOn_finsetSum _
    intro i _
    exact ((continuous_apply i).comp continuous_snd).continuousOn.mul
      ((cont a i).comp continuous_fst.continuousOn (fun _ hy => hy.1))
  have hopt : ContinuousOn optimum domain :=
    ContinuousOn.finset_inf'_apply Finset.univ_nonempty fun a _ => hvalue a
  have hdom : domain.Nonempty := hne.prod ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary I)⟩
  obtain ⟨best, hbest, hmax⟩ := (compact.prod (isCompact_stdSimplex ℝ I)).exists_isMaxOn hdom hopt
  obtain ⟨a, ha⟩ := priced best.1 hbest.1 best.2 hbest.2
  have hneg : optimum best < 0 := (Finset.inf'_le _ (Finset.mem_univ a)).trans_lt ha
  let reserve := -optimum best
  refine ⟨reserve, neg_pos.mpr hneg, ?_⟩
  intro x hx
  have hprice (p : I → ℝ) (hn : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) :
      ∃ a, (∑ i, p i * (cost x a i + reserve)) ≤ 0 := by
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a => value a (x,p))
    have hxmax : optimum (x,p) ≤ optimum best :=
      hmax (show (x,p) ∈ domain from ⟨hx,hn,hpsum⟩)
    have hb : value a (x,p) ≤ -reserve := by
      simpa only [reserve, neg_neg, optimum, ha] using hxmax
    refine ⟨a, ?_⟩
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hpsum, one_mul]
    linarith only [hb]
  obtain ⟨J, inst, w, action, hw, hsum, hcost⟩ :=
    prices_imply_mixture (fun a i => cost x a i + reserve) hprice inferInstance
  let _ : Fintype J := inst
  let combined (a : A) := ∑ j, if action j = a then w j else 0
  have merge (f : A → ℝ) : (∑ a, combined a * f a) = ∑ j, w j * f (action j) := by
    unfold combined
    simp only [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  have hcombined : (∑ a, combined a) = 1 := by
    simpa using (merge (fun _ => 1)).trans (by simpa using hsum)
  refine ⟨combined, fun a => Finset.sum_nonneg (fun j _ => by split <;> simp [hw]), hcombined, ?_⟩
  intro i
  have hcharge := hcost i
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul] at hcharge
  rw [merge]
  linarith only [hcharge]


end APSP.PriceCertificate

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open scoped BigOperators

/-- Round down all action weights and give the remaining grid units to one
fixed action. The cost increase is bounded by the available oscillation
between the chosen action and any original action. -/
theorem round_mixture {A I : Type*} [Fintype A] [DecidableEq A]
    (anchor : A) (D : ℕ) (hD : 0 < D) (w : A → ℝ) (cost : A → I → ℝ)
    (osc : ℝ) (h_osc : 0 ≤ osc) (hn : ∀ a, 0 ≤ w a) (hm : ∑ a, w a = 1)
    (spread : ∀ a i, cost anchor i - cost a i ≤ osc) :
    ∃ q : A → ℤ, (∀ a, 0 ≤ q a) ∧ (∑ a, q a = D) ∧
      ∀ i, (∑ a, (q a : ℝ) / D * cost a i) ≤
        (∑ a, w a * cost a i) + (Fintype.card A : ℝ)/D * osc := by
  let floorWeight := fun a => ⌊w a * (D : ℝ)⌋
  let leftover : ℤ := (D : ℤ) - ∑ a, floorWeight a
  let q := fun a => floorWeight a + if a = anchor then leftover else 0
  have hd : (0 : ℝ) < D := by exact_mod_cast hD
  have hfloor (a : A) : 0 ≤ floorWeight a :=
    Int.floor_nonneg.mpr (mul_nonneg (hn a) hd.le)
  have hfloor_le (a : A) : (floorWeight a : ℝ) ≤ w a * D := Int.floor_le _
  have hleftover : 0 ≤ leftover := by
    have hsum : (∑ a, (floorWeight a : ℝ)) ≤ D := calc
      _ ≤ ∑ a, w a * (D : ℝ) := Finset.sum_le_sum fun a _ => hfloor_le a
      _ = D := by rw [← Finset.sum_mul, hm, one_mul]
    have hsumInt : (∑ a, floorWeight a) ≤ (D : ℤ) := by exact_mod_cast hsum
    exact sub_nonneg.mpr hsumInt
  have hqsum : ∑ a, q a = D := by
    simp only [q, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    dsimp [leftover]
    omega
  refine ⟨q, fun a => add_nonneg (hfloor a) (by split <;> simp_all), hqsum, ?_⟩
  let loss := fun a => w a - (floorWeight a : ℝ)/D
  have lossNonneg (a : A) : 0 ≤ loss a :=
    sub_nonneg.mpr ((div_le_iff₀ hd).mpr (hfloor_le a))
  have lossLe (a : A) : loss a ≤ 1/(D : ℝ) := by
    have bound : w a * D < (floorWeight a : ℝ)+1 := Int.lt_floor_add_one _
    apply (le_div_iff₀ hd).2
    dsimp [loss]
    rw [sub_mul, div_mul_cancel₀ _ hd.ne']
    linarith
  have lossSum : (∑ a, loss a) = (leftover : ℝ)/D := by
    have hDcancel : (D : ℝ)/D = 1 := div_self hd.ne'
    simp only [loss, leftover, Finset.sum_sub_distrib, hm, ← Finset.sum_div,
      Int.cast_sub, Int.cast_natCast, Int.cast_sum, sub_div, hDcancel]
  intro i
  have eq : (∑ a, (q a : ℝ)/D * cost a i) =
      (∑ a, w a * cost a i) + ∑ a, loss a * (cost anchor i-cost a i) := by
    calc
      _ = (∑ a, (floorWeight a : ℝ)/D * cost a i) +
          (leftover : ℝ)/D * cost anchor i := by
        simp only [q, Int.cast_add, add_div, add_mul, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single anchor]
        · simp
        · intro a _ ha
          simp [ha]
        · simp
      _ = _ := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, lossSum]
        simp only [loss, sub_mul, Finset.sum_sub_distrib]
        ring
  rw [eq]
  apply add_le_add_right
  calc
    _ ≤ ∑ a, loss a * osc := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_left (spread a i) (lossNonneg a)
    _ ≤ ∑ _a : A, (1/(D : ℝ))*osc := Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (lossLe a) h_osc
    _ = _ := by simp [div_eq_mul_inv, mul_assoc]

/-- One denominator works for every profile with the same finite action
menu, common oscillation bound and budget reserve. -/
theorem uniform_mixture_grid {A I : Type*} [Fintype A] [DecidableEq A]
    (anchor : A) (osc reserve : ℝ) (h_osc : 0 ≤ osc) (hreserve : 0 < reserve) :
    ∃ D : ℕ, 0 < D ∧ ∀ (w : A → ℝ) (cost : A → I → ℝ) (budget : I → ℝ),
      (∀ a, 0 ≤ w a) → (∑ a, w a = 1) →
      (∀ a i, cost anchor i - cost a i ≤ osc) →
      (∀ i, (∑ a, w a * cost a i) + reserve ≤ budget i) →
      ∃ q : A → ℤ, (∀ a, 0 ≤ q a) ∧ (∑ a, q a = D) ∧
        ∀ i, (∑ a, (q a : ℝ)/D * cost a i) ≤ budget i := by
  obtain ⟨D, hD⟩ := exists_nat_gt ((Fintype.card A : ℝ)*osc/reserve)
  have hp : (0 : ℝ) < D := (div_nonneg (by positivity) hreserve.le).trans_lt hD
  have hn : 0 < D := by exact_mod_cast hp
  have allowed : (Fintype.card A : ℝ)/D * osc ≤ reserve := by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hp).2
    simpa only [mul_comm reserve (D : ℝ)] using (div_lt_iff₀ hreserve).mp hD |>.le
  refine ⟨D, hn, ?_⟩
  intro w cost budget hw hsum spread room
  obtain ⟨q, nonnegative, total, bound⟩ :=
    round_mixture anchor D hn w cost osc h_osc hw hsum spread
  refine ⟨q, nonnegative, total, fun i => (bound i).trans ?_⟩
  exact (add_le_add_right allowed _).trans (room i)

/-- A strict finite-menu price certificate on a compact profile set gives
one finite rational grid that works for every profile. -/
theorem strict_prices_imply_uniform_grid {X I A : Type*} [TopologicalSpace X]
    [Fintype I] [Nonempty I] [Fintype A] [Nonempty A]
    (profiles : Set X) (compact : IsCompact profiles) (hne : profiles.Nonempty)
    (cost : X → A → I → ℝ)
    (cont : ∀ a i, ContinuousOn (fun x => cost x a i) profiles)
    (priced : ∀ x ∈ profiles, ∀ p ∈ stdSimplex ℝ I,
      ∃ a, (∑ i, p i * cost x a i) < 0) :
    ∃ D : ℕ, 0 < D ∧ ∀ x ∈ profiles, ∃ q : A → ℤ,
      (∀ a, 0 ≤ q a) ∧ (∑ a, q a = D) ∧
        ∀ i, (∑ a, (q a : ℝ)/D * cost x a i) ≤ 0 := by
  classical
  obtain ⟨reserve, hreserve, mixture⟩ :=
    strict_prices_imply_uniform_mixture profiles compact hne cost cont priced
  let anchor : A := Classical.arbitrary A
  let spread (x : X) := (Finset.univ : Finset (A × I)).sup' Finset.univ_nonempty
    (fun a => |cost x anchor a.2 - cost x a.1 a.2|)
  have hcont : ContinuousOn spread profiles := ContinuousOn.finset_sup'_apply _
    (fun a _ => ((cont anchor a.2).sub (cont a.1 a.2)).abs)
  obtain ⟨peak, hpeak, hmax⟩ := compact.exists_isMaxOn hne hcont
  have hspread (x : X) (a : A) (i : I) : |cost x anchor i - cost x a i| ≤ spread x :=
    Finset.le_sup' (fun p : A × I => |cost x anchor p.2 - cost x p.1 p.2|)
      (Finset.mem_univ (a,i))
  have hosc : 0 ≤ spread peak := (abs_nonneg _).trans (hspread peak anchor (Classical.arbitrary I))
  obtain ⟨D, hD, rounded⟩ := @uniform_mixture_grid A I _ _ anchor (spread peak) reserve hosc hreserve
  refine ⟨D, hD, ?_⟩
  intro x hx
  obtain ⟨w, hw, hsum, hbudget⟩ := mixture x hx
  exact rounded w (cost x) (fun _ => 0) hw hsum
    (fun a i => ((le_abs_self _).trans (hspread x a i)).trans (hmax hx))
    (fun i => by linarith only [hbudget i])

/-- Flatten a grid over stored mixtures into integral quotas over individual
actions. Clearing the stored rational weights once gives `raw`; the same
part count works for every outer grid point, even with different raw totals. -/
theorem flatten_uniform_grid {A B I : Type*} [Fintype A] [Fintype B]
    (D minParts : ℕ) (hD : 0 < D) (raw : A → B → ℕ) (hraw : ∀ a, 0 < ∑ b, raw a b) :
    ∃ F : ℕ, 0 < F ∧ minParts ≤ F ∧ ∀ q : A → ℕ, ∑ a, q a = D →
      ∃ quota : B → ℕ, (∑ b, quota b = F) ∧ ∀ cost : B → I → ℝ,
        (∀ i, (∑ a, (q a : ℝ) * ∑ b, (raw a b : ℝ)*cost b i) ≤ 0) →
        ∀ i, (∑ b, (quota b : ℝ)/F*cost b i) ≤ 0 := by
  let total (a : A) := ∑ b, raw a b
  let bound := ∑ a, total a
  let F := (minParts+1)*(D*bound).factorial
  have hbase : 1 ≤ (D*bound).factorial := Nat.factorial_pos _
  have hsize : minParts+1 ≤ F := by
    simpa only [mul_one] using Nat.mul_le_mul_left (minParts+1) hbase
  refine ⟨F, (Nat.succ_pos minParts).trans_le hsize, (Nat.le_succ _).trans hsize, ?_⟩
  intro q hq
  let flat (b : B) := ∑ a, q a * raw a b
  let mass := ∑ b, flat b
  have hmass : mass = ∑ a, q a * total a := by
    unfold mass flat total
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hmassPos : 0 < mass := by
    have hle : (∑ a, q a) ≤ ∑ a, q a * total a :=
      Finset.sum_le_sum fun a _ => by
        have ha : 1 ≤ total a := hraw a
        simpa only [mul_one] using Nat.mul_le_mul_left (q a) ha
    exact hD.trans_le (by simpa only [hq, ← hmass] using hle)
  have hmassLe : mass ≤ D*bound := by
    rw [hmass, ← hq, Finset.sum_mul]
    exact Finset.sum_le_sum (fun a _ => Nat.mul_le_mul_left (q a)
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)))
  have hdvd : mass ∣ F := (Nat.dvd_factorial hmassPos hmassLe).trans (dvd_mul_left _ _)
  let quota (b : B) := (F/mass)*flat b
  refine ⟨quota, ?_, ?_⟩
  · simp only [quota, ← Finset.mul_sum]
    exact Nat.div_mul_cancel hdvd
  · intro cost hcost i
    have hflat : (∑ b, (flat b : ℝ) * cost b i) ≤ 0 := by
      unfold flat
      simp only [Nat.cast_sum, Nat.cast_mul, Finset.sum_mul]
      rw [Finset.sum_comm]
      simpa only [Finset.mul_sum, mul_assoc] using hcost i
    have hscale : 0 ≤ ((F/mass : ℕ) : ℝ)/(F : ℝ) := by positivity
    have hsum : (∑ b, (quota b : ℝ)/F*cost b i) =
        (((F/mass : ℕ) : ℝ)/(F : ℝ)) * ∑ b, (flat b : ℝ)*cost b i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      simp only [quota, Nat.cast_mul]
      ring
    rw [hsum]
    exact mul_nonpos_of_nonneg_of_nonpos hscale hflat

/-- Stored rational weights admit a common positive scale, chosen once
for the whole finite menu. -/
theorem clear_mixture_denominators {A B : Type*} [Fintype A] [Fintype B]
    (weight : A → B → ℚ) (hn : ∀ a b, 0 ≤ weight a b) :
    ∃ K : ℕ, 0 < K ∧ ∃ raw : A → B → ℕ, ∀ a b, (raw a b : ℚ) = K * weight a b := by
  classical
  let K := ∏ x : A × B, (weight x.1 x.2).den
  have hpositive : 0 < K := Finset.prod_pos (fun x _ => (weight x.1 x.2).den_pos)
  let raw (a : A) (b : B) := (K/(weight a b).den)*(weight a b).num.toNat
  refine ⟨K,hpositive,raw,?_⟩
  intro a b
  have hdvd : (weight a b).den ∣ K :=
    Finset.dvd_prod_of_mem (fun x : A × B => (weight x.1 x.2).den) (Finset.mem_univ (a,b))
  have hK : (((K/(weight a b).den : ℕ) : ℚ) * (weight a b).den) = K := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hnum := Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hn a b))
  have hcast := congrArg (fun z : ℤ => (z : ℚ)) hnum
  simp only [Int.cast_natCast] at hcast
  change ((K/(weight a b).den * (weight a b).num.toNat : ℕ) : ℚ) = K * weight a b
  rw [Nat.cast_mul, hcast]
  have hd : ((weight a b).den : ℚ) ≠ 0 := by positivity
  calc
    _ = (K : ℚ)*((weight a b).num / ((weight a b).den : ℚ)) := by
      rw [← hK]
      field_simp
    _ = _ := congrArg (fun z : ℚ => (K : ℚ)*z) (Rat.num_div_den (weight a b))

/-- A fixed grid over stored mixtures gives a single part count and integral
quotas for the individual actions, preserving all homogeneous budget tests. -/
theorem flatten_rational_grid {A B I : Type*} [Fintype A] [Fintype B]
    (D minParts : ℕ) (hD : 0 < D) (weight : A → B → ℚ)
    (hn : ∀ a b, 0 ≤ weight a b) (hpos : ∀ a, 0 < ∑ b, weight a b) :
    ∃ F : ℕ, 0 < F ∧ minParts ≤ F ∧ ∀ q : A → ℕ, ∑ a, q a = D →
      ∃ quota : B → ℕ, (∑ b, quota b = F) ∧ ∀ cost : B → I → ℝ,
        (∀ i, (∑ a, (q a : ℝ) * ∑ b, (weight a b : ℝ)*cost b i) ≤ 0) →
        ∀ i, (∑ b, (quota b : ℝ)/F*cost b i) ≤ 0 := by
  obtain ⟨K,hK,raw,hraw⟩ := clear_mixture_denominators weight hn
  have hp (a : A) : 0 < ∑ b, raw a b := by
    have hcast : (0 : ℚ) < ∑ b, (raw a b : ℚ) := by
      simp only [hraw, ← Finset.mul_sum]
      exact mul_pos (by exact_mod_cast hK) (hpos a)
    exact_mod_cast hcast
  obtain ⟨F,hF,hsize,flatten⟩ := flatten_uniform_grid (I := I) D minParts hD raw hp
  refine ⟨F,hF,hsize,?_⟩
  intro q hq
  obtain ⟨quota,hsum,hbound⟩ := flatten q hq
  refine ⟨quota,hsum,?_⟩
  intro cost hcost
  apply hbound cost
  intro i
  have he (a b) : (raw a b : ℝ) = K * (weight a b : ℝ) := by exact_mod_cast hraw a b
  calc
    _ = (K : ℝ) * ∑ a, (q a : ℝ) * ∑ b, (weight a b : ℝ)*cost b i := by
      simp only [he, mul_assoc, ← Finset.mul_sum]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (hcost i)

/-- A compact profile domain controls weighted cost errors from weighted
profile errors, including actions whose weight can approach zero. -/
theorem weighted_profile_continuity {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]
    (profiles : Set X) (compact : IsCompact profiles) (cost : X → Y) (cont : Continuous cost)
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ profiles, ∀ y ∈ profiles, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      w * dist x y < δ → w * dist (cost x) (cost y) < ε := by
  let domain := (profiles ×ˢ profiles) ×ˢ Set.Icc (0 : ℝ) 1
  let input (p : (X × X) × ℝ) := p.2 * dist p.1.1 p.1.2
  let output (p : (X × X) × ℝ) := p.2 * dist (cost p.1.1) (cost p.1.2)
  let bad := domain ∩ {p | ε ≤ output p}
  have hinput : Continuous input := by unfold input; fun_prop
  have houtput : Continuous output := by unfold output; fun_prop
  by_cases hbad : bad.Nonempty
  · have hc : IsCompact bad := ((compact.prod compact).prod isCompact_Icc).inter_right
      (isClosed_le continuous_const houtput)
    obtain ⟨p,hp,hmin⟩ := hc.exists_isMinOn hbad hinput.continuousOn
    have hwp : 0 ≤ p.2 := hp.1.2.1
    have hd : 0 < input p := by
      apply mul_pos
      · by_contra! h
        have hz : p.2 = 0 := le_antisymm h hwp
        exact he.not_ge (by simpa [output, hz] using hp.2)
      · by_contra! h
        have hz : p.1.1 = p.1.2 := dist_eq_zero.mp (le_antisymm h dist_nonneg)
        exact he.not_ge (by simpa [output, hz] using hp.2)
    refine ⟨input p,hd,?_⟩
    intro x hx y hy w hw hi
    by_contra! ho
    exact (not_lt_of_ge (hmin (show ((x,y),w) ∈ bad from ⟨⟨⟨hx,hy⟩,hw⟩,ho⟩))) hi
  · refine ⟨1,zero_lt_one,?_⟩
    intro x hx y hy w hw _
    by_contra! ho
    exact hbad ⟨((x,y),w),⟨⟨hx,hy⟩,hw⟩,ho⟩

/-- If each action sees almost its proportional share of every count, the
total weighted action cost changes by an arbitrarily small fixed amount. -/
theorem weighted_action_cost_discrepancy {C A I : Type*} [Fintype C] [Fintype A] [Fintype I]
    (profiles : Set (C → ℝ)) (compact : IsCompact profiles)
    (cost : (C → ℝ) → A → I → ℝ) (cont : ∀ a i, Continuous (fun x => cost x a i))
    (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ profiles, ∀ (y : A → C → ℝ), (∀ a, y a ∈ profiles) →
      ∀ w : A → ℝ, (∀ a, 0 ≤ w a) → (∑ a, w a = 1) →
      (∀ a j, |w a*(y a j-x j)| < δ/2) →
      ∀ i, |(∑ a, w a*cost (y a) a i) - ∑ a, w a*cost x a i| ≤ ε := by
  let N : ℝ := Fintype.card A + 1
  have hN : 0 < N := by positivity
  let values (x : C → ℝ) (j : A × I) := cost x j.1 j.2
  obtain ⟨δ,hδ,hmod⟩ := weighted_profile_continuity profiles compact values
    (continuous_pi fun j => cont j.1 j.2) (ε/N) (div_pos he hN)
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy w hwn hsum herror i
  have hcoord (a : A) : |w a*(cost (y a) a i-cost x a i)| < ε/N := by
    have hwone : w a ≤ 1 := hsum ▸ Finset.single_le_sum (fun b _ => hwn b) (Finset.mem_univ a)
    have hdist : w a * dist (y a) x < δ := by
      rw [dist_eq_norm, ← Real.norm_of_nonneg (hwn a), ← norm_smul]
      apply lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ δ/2)).mpr ?_) (by linarith)
      intro j
      simpa only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Real.norm_eq_abs] using (herror a j).le
    have hout := hmod (y a) (hy a) x hx (w a) ⟨hwn a, hwone⟩ hdist
    rw [abs_mul, abs_of_nonneg (hwn a)]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left _ (hwn a)) hout
    rw [dist_eq_norm]
    simpa only [Pi.sub_apply, Real.norm_eq_abs, values] using norm_le_pi_norm (values (y a)-values x) (a,i)
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a, |w a*cost (y a) a i - w a*cost x a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : A, ε/N := Finset.sum_le_sum fun a _ => by
      simpa only [mul_sub] using (hcoord a).le
    _ ≤ ε := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_div_assoc]
      have hcard : (Fintype.card A : ℝ) ≤ N := by dsimp [N]; linarith
      apply (div_le_iff₀ hN).mpr
      simpa only [mul_comm N ε] using mul_le_mul_of_nonneg_right hcard he.le

end APSP.PriceCertificate

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open scoped BigOperators

/-- Enumerate assignments in part order, then increasing action order. -/
def assignments (actions : ℕ) : (parts : ℕ) → List (Fin parts → Fin actions)
  | 0 => [Fin.elim0]
  | parts+1 => (List.finRange actions).flatMap fun a =>
    (assignments actions parts).map (Fin.cons a)

theorem mem_assignments {actions parts : ℕ} (a : Fin parts → Fin actions) :
    a ∈ assignments actions parts := by
  induction parts with
  | zero =>
    simp only [assignments, List.mem_singleton]
    funext i
    exact Fin.elim0 i
  | succ parts ih =>
    simp only [assignments, List.mem_flatMap, List.mem_map]
    refine ⟨a 0, List.mem_finRange _, Fin.tail a, ih _, ?_⟩
    exact Fin.cons_self_tail a


/-- The exact acceptance predicate for the constant-size assignment search. -/
def assignmentOK {F H D : ℕ} (counts : Fin F → Fin D → ℚ)
    (weight : Fin H → ℚ) (quota : Fin H → ℕ) (B : ℚ) (a : Fin F → Fin H) : Prop :=
  (∀ j, (Finset.univ.filter fun g => a g = j).card = quota j) ∧
  ∀ j c, |(∑ g, (if a g = j then (1 : ℚ) else 0)*counts g c) -
    weight j*(∑ g, counts g c)| ≤ ((H*D : ℕ) : ℚ)*B

instance {F H D : ℕ} (counts : Fin F → Fin D → ℚ) (weight : Fin H → ℚ)
    (quota : Fin H → ℕ) (B : ℚ) (a : Fin F → Fin H) :
    Decidable (assignmentOK counts weight quota B a) := by
  unfold assignmentOK
  infer_instance

def chooseAssignment {F H D : ℕ} (counts : Fin F → Fin D → ℚ)
    (weight : Fin H → ℚ) (quota : Fin H → ℕ) (B : ℚ) : Option (Fin F → Fin H) :=
  (assignments H F).find? fun a => decide (assignmentOK counts weight quota B a)

/-- Find the first feasible assignment and count the candidate tests,
stopping at the same point as the ordinary search. -/
private def assignmentFindWithTests {A : Type*} (accept : A → Bool) : List A → Option A × ℕ
  | [] => (none, 0)
  | a :: rest =>
    if accept a then (some a, 1)
    else
      let found := assignmentFindWithTests accept rest
      (found.1, found.2+1)


def chooseAssignmentWithTests {F H D : ℕ} (counts : Fin F → Fin D → ℚ)
    (weight : Fin H → ℚ) (quota : Fin H → ℕ) (B : ℚ) : Option (Fin F → Fin H) × ℕ :=
  assignmentFindWithTests (fun a => decide (assignmentOK counts weight quota B a)) (assignments H F)


theorem chooseAssignment_sound {F H D : ℕ} (counts : Fin F → Fin D → ℚ)
    (weight : Fin H → ℚ) (quota : Fin H → ℕ) (B : ℚ) (a : Fin F → Fin H)
    (found : chooseAssignment counts weight quota B = some a) :
    assignmentOK counts weight quota B a :=
  of_decide_eq_true (List.find?_some (p := fun a =>
    decide (assignmentOK counts weight quota B a)) found)

theorem chooseAssignment_exists {F H D : ℕ} (counts : Fin F → Fin D → ℚ)
    (weight : Fin H → ℚ) (quota : Fin H → ℕ) (B : ℚ)
    (hn : ∀ a, 0 ≤ weight a) (hm : ∑ a, weight a = 1)
    (hq : ∀ a, (quota a : ℚ) = (F : ℚ)*weight a)
    (unit : Fin D) (unitCount : ∀ g, counts g unit = 1)
    (hB : 0 ≤ B) (bounded : ∀ g c, |counts g c| ≤ B) :
    ∃ a, chooseAssignment counts weight quota B = some a := by
  have weights : (∑ a, (weight a : ℝ)) = 1 := by exact_mod_cast hm
  have quotas (a : Fin H) : (quota a : ℝ) = (Fintype.card (Fin F) : ℝ)*(weight a : ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast hq a
  obtain ⟨a,card,err⟩ := integral_geometric_assignment
    (fun g c => (counts g c : ℝ)) (fun a => (weight a : ℝ)) quota (B : ℝ)
    (fun a => by exact_mod_cast hn a) weights quotas unit
    (fun g => by exact_mod_cast unitCount g) (by exact_mod_cast hB)
    (fun g c => by exact_mod_cast bounded g c)
  have checked : assignmentOK counts weight quota B a := by
    refine ⟨card, fun j c => ?_⟩
    have h := err j c
    simp only [Fintype.card_fin] at h
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    simp only [apply_ite, Rat.cast_one, Rat.cast_zero, Nat.cast_mul] at h ⊢
    exact h
  apply Option.isSome_iff_exists.mp
  exact List.find?_isSome.mpr ⟨a, mem_assignments a, decide_eq_true checked⟩

/-- Fix the number of parts from the rational menu and grid. For each grid
point the deterministic assignment search realizes the induced action quotas. -/
theorem uniform_assignment_for_rational_menu {A I : Type*} [Fintype A]
    (H D minParts : ℕ) (hD : 0 < D) (weight : A → Fin H → ℚ)
    (hn : ∀ a b, 0 ≤ weight a b) (hpos : ∀ a, 0 < ∑ b, weight a b) :
    ∃ F : ℕ, 0 < F ∧ minParts ≤ F ∧ ∀ q : A → ℕ, ∑ a, q a = D →
      ∃ quota : Fin H → ℕ, (∑ b, quota b = F) ∧
        (∀ cost : Fin H → I → ℝ,
          (∀ i, (∑ a, (q a : ℝ)*∑ b, (weight a b : ℝ)*cost b i) ≤ 0) →
          ∀ i, (∑ b, (quota b : ℝ)/F*cost b i) ≤ 0) ∧
        ∀ (dim : ℕ) (counts : Fin F → Fin dim → ℚ) (unit : Fin dim) (B : ℚ),
          (∀ g, counts g unit = 1) → 0 ≤ B → (∀ g c, |counts g c| ≤ B) →
          ∃ a, chooseAssignment counts (fun b => (quota b : ℚ)/F) quota B = some a := by
  obtain ⟨F,hF,hsize,flatten⟩ := flatten_rational_grid (I := I) D minParts hD weight hn hpos
  refine ⟨F,hF,hsize,?_⟩
  intro q hq
  obtain ⟨quota,hsum,hcost⟩ := flatten q hq
  refine ⟨quota,hsum,hcost,?_⟩
  intro dim counts unit B hunit hB hcounts
  have hnonzero : (F : ℚ) ≠ 0 := by exact_mod_cast hF.ne'
  apply chooseAssignment_exists counts (fun b => (quota b : ℚ)/F) quota B
    (fun _ => by positivity) ?_ (fun _ => by field_simp) unit hunit hB hcounts
  rw [← Finset.sum_div, ← Nat.cast_sum, hsum, div_self hnonzero]

noncomputable def meanPartCounts {F dim : ℕ} (counts : Fin F → Fin dim → ℚ) (j : Fin dim) : ℝ :=
  (∑ f, (counts f j : ℝ))/F

noncomputable def actionPartCounts {F H dim : ℕ} (counts : Fin F → Fin dim → ℚ)
    (quota : Fin H → ℕ) (assign : Fin F → Fin H) (a : Fin H) (j : Fin dim) : ℝ :=
  if quota a = 0 then meanPartCounts counts j
  else (∑ f, if assign f = a then (counts f j : ℝ) else 0)/quota a

private theorem averagePartCounts_abs_le {F dim : ℕ}
    (counts : Fin F → Fin dim → ℚ) (B : ℚ) (parts : Finset (Fin F))
    (hparts : 0 < parts.card) (hcounts : ∀ f j, |counts f j| ≤ B) (j : Fin dim) :
    |(∑ f ∈ parts, (counts f j : ℝ)) / parts.card| ≤ (B : ℝ) := by
  have hp : (0 : ℝ) < parts.card := by exact_mod_cast hparts
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, mul_comm]
  calc
    _ ≤ ∑ f ∈ parts, |(counts f j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _f ∈ parts, (B : ℝ) := Finset.sum_le_sum fun f _ => by exact_mod_cast hcounts f j
    _ = _ := by simp

/-- Bounded input counts place the overall mean in a fixed compact box. -/
theorem meanPartCounts_mem_box {F dim : ℕ} (hF : 0 < F)
    (counts : Fin F → Fin dim → ℚ) (B : ℚ) (hcounts : ∀ f j, |counts f j| ≤ B) :
    meanPartCounts counts ∈ Set.Icc (fun _ => -(B : ℝ)) (fun _ => (B : ℝ)) := by
  have hb (j : Fin dim) : |meanPartCounts counts j| ≤ (B : ℝ) := by
    simpa only [meanPartCounts, Finset.card_univ, Fintype.card_fin] using
      averagePartCounts_abs_le counts B Finset.univ (by simpa using hF) hcounts j
  exact ⟨fun j => (abs_le.mp (hb j)).1, fun j => (abs_le.mp (hb j)).2⟩

/-- A checked assignment keeps every action-specific mean in the same box. -/
theorem actionPartCounts_mem_box {F H dim : ℕ} (hF : 0 < F)
    (counts : Fin F → Fin dim → ℚ) (quota : Fin H → ℕ) (B : ℚ)
    (hcounts : ∀ f j, |counts f j| ≤ B) (assign : Fin F → Fin H)
    (hok : assignmentOK counts (fun a => (quota a : ℚ)/F) quota B assign) (a : Fin H) :
    actionPartCounts counts quota assign a ∈ Set.Icc (fun _ => -(B : ℝ)) (fun _ => (B : ℝ)) := by
  by_cases hz : quota a = 0
  · have he : actionPartCounts counts quota assign a = meanPartCounts counts := by
      funext j
      simp [actionPartCounts, hz]
    rw [he]
    exact meanPartCounts_mem_box hF counts B hcounts
  · let parts := Finset.univ.filter (fun f => assign f = a)
    have hcard : parts.card = quota a := hok.1 a
    have hb (j : Fin dim) : |actionPartCounts counts quota assign a j| ≤ (B : ℝ) := by
      have h := averagePartCounts_abs_le counts B parts (by rw [hcard]; omega) hcounts j
      rw [hcard] at h
      simpa only [parts, Finset.sum_filter, actionPartCounts, if_neg hz] using h
    exact ⟨fun j => (abs_le.mp (hb j)).1, fun j => (abs_le.mp (hb j)).2⟩

/-- A successful assignment perturbs each weighted mean by the certified
count discrepancy divided by the number of parts. -/
theorem assignmentOK_weighted_discrepancy {F H dim : ℕ} (hF : 0 < F)
    (counts : Fin F → Fin dim → ℚ) (quota : Fin H → ℕ) (B : ℚ) (hB : 0 ≤ B)
    (assign : Fin F → Fin H)
    (h : assignmentOK counts (fun a => (quota a : ℚ)/F) quota B assign) (a : Fin H) (j : Fin dim) :
    |(quota a : ℝ)/F * (actionPartCounts counts quota assign a j - meanPartCounts counts j)| ≤
      (H*dim : ℝ)*B/F := by
  have hFp : (0 : ℝ) < F := by exact_mod_cast hF
  by_cases hz : quota a = 0
  · simp only [hz, Nat.cast_zero, zero_div, zero_mul, abs_zero]
    positivity
  · have hq : (quota a : ℝ) ≠ 0 := by exact_mod_cast hz
    have hb := h.2 a j
    have hr : |(∑ f, if assign f = a then (counts f j : ℝ) else 0) -
        (quota a : ℝ)/F*(∑ f, (counts f j : ℝ))| ≤ (H*dim : ℝ)*B := by
      have hb' := (Rat.cast_le (K := ℝ)).mpr hb
      push_cast at hb'
      simpa only [apply_ite, Rat.cast_one, Rat.cast_zero, ite_mul, one_mul, zero_mul] using hb'
    simp only [actionPartCounts, meanPartCounts, if_neg hz]
    rw [show (quota a : ℝ)/F * ((∑ f, if assign f = a then (counts f j : ℝ) else 0)/quota a -
      (∑ f, (counts f j : ℝ))/F) =
        ((∑ f, if assign f = a then (counts f j : ℝ) else 0) -
          (quota a : ℝ)/F * (∑ f, (counts f j : ℝ)))/F by field_simp,
      abs_div, abs_of_pos hFp]
    exact div_le_div_of_nonneg_right hr hFp.le


end APSP.PriceCertificate

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Strassen Preorders

This file defines Strassen preorders on commutative semirings, following
Strassen (1988) "The asymptotic spectrum of tensors".

## Main Definitions

* `StrassenPreorder` - A preorder on a semiring compatible with the semiring structure
* `AsympRel` - The asymptotic preorder derived from a Strassen preorder

## References

* Strassen (1988), The asymptotic spectrum of tensors
-/

namespace AsymptoticSpectrumDuality

open scoped NNReal

variable {S : Type*}

/-! ### Strassen Preorders -/

/-- A Strassen preorder on a commutative semiring S (with ℕ ⊆ S via the natural map)
    is a preorder satisfying three conditions:
    1. Compatibility with ℕ: n ≤ m in ℕ iff n ≤ m in S
    2. Monotonicity: a ≤ b and c ≤ d implies a+c ≤ b+d and ac ≤ bd
    3. Archimedean: for all a,b with b ≠ 0, there exists r ∈ ℕ with a ≤ r·b -/
structure StrassenPreorder (S : Type*) [CommSemiring S] where
  /-- The underlying relation -/
  rel : S → S → Prop
  /-- Reflexivity -/
  refl : ∀ a, rel a a
  /-- Transitivity -/
  trans : ∀ a b c, rel a b → rel b c → rel a c
  /-- Zero is least -/
  zero_le : ∀ a, rel 0 a
  /-- Compatibility with natural numbers -/
  nat_compat : ∀ n m : ℕ, n ≤ m ↔ rel (n : S) (m : S)
  /-- Monotonicity under addition -/
  add_mono : ∀ a b s, rel a b → rel (a + s) (b + s)
  /-- Monotonicity under multiplication -/
  mul_mono : ∀ a b s, rel a b → rel (a * s) (b * s)
  /-- Archimedean property -/
  archimedean : ∀ a b, b ≠ 0 → ∃ r : ℕ, rel a (r * b)

namespace StrassenPreorder

variable [CommSemiring S] (p : StrassenPreorder S)


/-- Addition is monotone in both arguments -/
theorem add_mono_both {a b c d : S} (hab : p.rel a b) (hcd : p.rel c d) :
    p.rel (a + c) (b + d) := by
  have h1 : p.rel (a + c) (b + c) := p.add_mono a b c hab
  have h2 : p.rel (b + c) (b + d) := by
    rw [add_comm b c, add_comm b d]
    exact p.add_mono c d b hcd
  exact p.trans _ _ _ h1 h2

/-- Multiplication is monotone in both arguments -/
theorem mul_mono_both {a b c d : S} (hab : p.rel a b) (hcd : p.rel c d) :
    p.rel (a * c) (b * d) := by
  have h1 : p.rel (a * c) (b * c) := p.mul_mono a b c hab
  have h2 : p.rel (b * c) (b * d) := by
    rw [mul_comm b c, mul_comm b d]
    exact p.mul_mono c d b hcd
  exact p.trans _ _ _ h1 h2

/-- Natural number scalar multiplication is monotone -/
theorem nsmul_mono {a b : S} (n : ℕ) (hab : p.rel a b) : p.rel (n • a) (n • b) := by
  induction n with
  | zero => simp only [zero_smul]; exact p.refl 0
  | succ n ih =>
    simp only [succ_nsmul]
    exact p.add_mono_both ih hab

/-- Power is monotone -/
theorem pow_mono {a b : S} (n : ℕ) (hab : p.rel a b) : p.rel (a ^ n) (b ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact p.refl 1
  | succ n ih =>
    simp only [pow_succ]
    exact p.mul_mono_both ih hab

/-- One is not less than or equal to zero -/
theorem not_rel_one_zero : ¬ p.rel 1 0 := by
  intro h
  have hnat : (1 : ℕ) ≤ 0 := (p.nat_compat 1 0).mpr (by simp only [Nat.cast_one, Nat.cast_zero, h])
  omega

end StrassenPreorder

/-! ### Asymptotic Preorder -/

/-- The asymptotic relation: a ≲ b if there exists a sequence (xₙ) with
    inf_{n≥1} xₙ^(1/n) = 1 such that aⁿ ≤ bⁿ · xₙ for all n ≥ 1.

    Following Strassen (1988). By Fekete's lemma, for submultiplicative sequences
    (x_{n+m} ≤ x_n · x_m), we have inf = lim. The witnesses are submultiplicative
    since a^{n+m} ≤ b^{n+m} · x_n · x_m follows from the individual bounds. -/
def AsympRel [CommSemiring S] (p : StrassenPreorder S) (a b : S) : Prop :=
  ∃ x : ℕ → ℕ, (∀ n, n ≥ 1 → p.rel (a ^ n) ((b ^ n) * (x n))) ∧
    sInf ((fun n => (x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}) = 1

namespace AsympRel

variable [CommSemiring S] {p : StrassenPreorder S}

/-- The asymptotic relation is reflexive -/
theorem refl (a : S) : AsympRel p a a := by
  use fun _ => 1
  constructor
  · intro n _
    simp only [Nat.cast_one, mul_one]
    exact p.refl _
  · -- sInf of constant 1 sequence is 1
    have himg : (fun n : ℕ => ((1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n} = {1} := by
      ext x
      simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, _, rfl⟩
        simp only [Nat.cast_one, Real.one_rpow]
      · intro hx
        exact ⟨1, Nat.le_refl 1, by simp [hx]⟩
    rw [himg]
    exact csInf_singleton 1

/-- If a ≤ b then a ≲ b -/
theorem of_le {a b : S} (hab : p.rel a b) : AsympRel p a b := by
  use fun _ => 1
  constructor
  · intro n _
    simp only [Nat.cast_one, mul_one]
    exact p.pow_mono n hab
  · -- sInf of constant 1 sequence is 1
    have himg : (fun n : ℕ => ((1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n} = {1} := by
      ext x
      simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, _, rfl⟩
        simp only [Nat.cast_one, Real.one_rpow]
      · intro hx
        exact ⟨1, Nat.le_refl 1, by simp [hx]⟩
    rw [himg]
    exact csInf_singleton 1

end AsympRel

/-! ### Submultiplicative Closure -/

/-- The submultiplicative closure of x : ℕ → ℕ.
    For n ≥ 1: y_n = min over all compositions k₁+...+kₘ=n of ∏ x_{kᵢ}.
    Defined recursively: y_n = min(x_n, min_{1≤k<n} y_k * y_{n-k}).

    Key properties (proved below):
    - y is submultiplicative: y_{n+m} ≤ y_n * y_m
    - y ≤ x pointwise: y_n ≤ x_n
    - If p.rel (a^n) (b^n * x_n), then p.rel (a^n) (b^n * y_n) -/
def submultClosure (x : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => x 1
  | n + 2 =>
    -- For n+2, compute min of x(n+2) and min over k=1,...,n+1 of y_k * y_{n+2-k}
    -- Use Fin to carry the bound k < n+1
    min (x (n + 2))
      ((Finset.univ : Finset (Fin (n + 1))).inf'
        ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_univ _⟩
        (fun k : Fin (n + 1) =>
          submultClosure x (k.val + 1) * submultClosure x (n + 1 - k.val)))
  termination_by n => n
  decreasing_by all_goals omega

@[simp] theorem submultClosure_zero (x : ℕ → ℕ) : submultClosure x 0 = 1 := by
  unfold submultClosure; rfl
@[simp] theorem submultClosure_one (x : ℕ → ℕ) : submultClosure x 1 = x 1 := by
  unfold submultClosure; rfl

/-- Helper: The inf' in submultClosure x 2 equals x 1 * x 1 -/
private theorem submultClosure_two_inf' (x : ℕ → ℕ) :
    (Finset.univ : Finset (Fin 1)).inf' ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ _⟩
      (fun k : Fin 1 => submultClosure x (k.val + 1) * submultClosure x (1 - k.val)) =
      x 1 * x 1 := by
  -- Fin 1 has exactly one element: 0
  have huniv : (Finset.univ : Finset (Fin 1)) = {⟨0, Nat.zero_lt_one⟩} := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Fin.mk.injEq, true_iff]
    omega
  simp only [huniv, Finset.inf'_singleton, zero_add, Nat.sub_zero, submultClosure_one]

/-- The submultiplicative closure is submultiplicative -/
theorem submultClosure_submult (x : ℕ → ℕ) :
    ∀ n m, n ≥ 1 → m ≥ 1 → submultClosure x (n + m) ≤ submultClosure x n * submultClosure x m := by
  intro n m hn hm
  -- The key: submultClosure x n * submultClosure x m is one of the candidates in the min
  -- when computing submultClosure x (n+m). The partition at index k = n-1 gives this product.
  -- Case split on n and m to handle the definition's structure
  match n, m with
  | 1, 1 =>
    -- submultClosure x 2 = min(x 2, x 1 * x 1)
    -- submultClosure x 1 * submultClosure x 1 = x 1 * x 1
    simp only [submultClosure_one]
    conv_lhs => unfold submultClosure
    rw [submultClosure_two_inf']
    exact min_le_right (x 2) (x 1 * x 1)
  | 1, m + 2 =>
    -- submultClosure x (m+3) = min(x(m+3), inf'_{Fin(m+2)} f)
    -- At k=0: submultClosure x 1 * submultClosure x (m+2)
    have hLHS : submultClosure x (1 + (m + 2)) = submultClosure x (m + 3) := by ring_nf
    simp only [hLHS, submultClosure_one]
    conv_lhs => unfold submultClosure
    apply le_trans (min_le_right _ _)
    have hmem : (⟨0, Nat.zero_lt_succ (m + 1)⟩ : Fin (m + 2)) ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.inf'_le (s := Finset.univ) (f :=
      fun k : Fin (m + 2) => submultClosure x (k.val + 1) *
        submultClosure x (m + 1 + 1 - k.val)) hmem
    simp only [show (m + 1 + 1 : ℕ) - 0 = m + 2 from by omega, zero_add, submultClosure_one] at hle
    exact hle
  | n + 2, 1 =>
    -- submultClosure x (n+3) = min(x(n+3), inf'_{Fin(n+2)} f)
    -- At k=n+1: submultClosure x (n+2) * submultClosure x 1
    have hLHS : submultClosure x (n + 2 + 1) = submultClosure x (n + 3) := by ring_nf
    simp only [hLHS, submultClosure_one, mul_comm]
    conv_lhs => unfold submultClosure
    apply le_trans (min_le_right _ _)
    -- The definition unfolds to Fin (n + 2) with indices (k + 1) and (n + 1 + 1 - k)
    -- At k = n + 1: get submultClosure x (n + 2) * submultClosure x 1
    have hmem : (⟨n + 1, by omega⟩ : Fin (n + 2)) ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.inf'_le (s := Finset.univ) (f :=
      fun k : Fin (n + 2) => submultClosure x (k.val + 1) *
        submultClosure x (n + 1 + 1 - k.val)) hmem
    simp only [show n + 1 + 1 - (n + 1) = 1 from by omega, submultClosure_one,
      show (n + 1 : ℕ) + 1 = n + 2 from by omega] at hle
    calc (Finset.univ.inf' _ fun k : Fin (n + 2) =>
            submultClosure x (k.val + 1) * submultClosure x (n + 1 + 1 - k.val))
        ≤ submultClosure x (n + 2) * x 1 := hle
      _ = x 1 * submultClosure x (n + 2) := mul_comm _ _
  | n + 2, m + 2 =>
    -- submultClosure x (n+m+4) = min(x(n+m+4), inf'_{Fin(n+m+3)} f)
    -- At k=n+1: submultClosure x (n+2) * submultClosure x (m+2)
    have hLHS : submultClosure x (n + 2 + (m + 2)) = submultClosure x (n + m + 4) := by ring_nf
    rw [hLHS]
    conv_lhs => unfold submultClosure
    apply le_trans (min_le_right _ _)
    have hk : n + 1 < n + m + 3 := by omega
    have hmem : (⟨n + 1, hk⟩ : Fin (n + m + 3)) ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.inf'_le (s := Finset.univ) (f :=
      fun k : Fin (n + m + 3) => submultClosure x (k.val + 1) *
        submultClosure x (n + m + 2 + 1 - k.val)) hmem
    simp only [show (n + 1 : ℕ) + 1 = n + 2 from by omega,
      show n + m + 2 + 1 - (n + 1) = m + 2 from by omega] at hle
    exact hle

/-- The submultiplicative closure is at most x -/
theorem submultClosure_le (x : ℕ → ℕ) : ∀ n, n ≥ 1 → submultClosure x n ≤ x n := by
  intro n hn
  match n with
  | 1 => simp only [submultClosure_one, le_refl]
  | n + 2 =>
    -- submultClosure x (n+2) = min(x(n+2), ...)
    unfold submultClosure
    exact min_le_left _ _

/-- The bound holds for submultiplicative closure when it holds for x -/
theorem submultClosure_bound [CommSemiring S] (p : StrassenPreorder S) (a b : S) (x : ℕ → ℕ)
    (hx_rel : ∀ n, n ≥ 1 → p.rel (a ^ n) (b ^ n * x n)) :
    ∀ n, n ≥ 1 → p.rel (a ^ n) (b ^ n * submultClosure x n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n with
    | 1 =>
      -- submultClosure x 1 = x 1
      simp only [submultClosure_one]
      exact hx_rel 1 hn
    | n + 2 =>
      -- submultClosure x (n+2) = min(x(n+2), inf' ...)
      -- Either equals x(n+2) or some product
      unfold submultClosure
      -- The min is ≤ both arguments, so submultClosure x (n+2) ≤ x (n+2)
      -- and submultClosure x (n+2) ≤ some product
      -- We show the bound holds for EACH candidate, so it holds for their min
      -- Since min c₁ c₂ = c₁ or c₂, and we have bounds for both, we're done.
      -- The key: submultClosure ≤ x, so p.rel ... (submultClosure) follows from p.rel ... (x)
      -- via nat_compat and transitivity
      have hsub_le := submultClosure_le x (n + 2) (by omega : n + 2 ≥ 1)
      have hx_bound := hx_rel (n + 2) (by omega : n + 2 ≥ 1)
      -- From hsub_le : submultClosure x (n + 2) ≤ x (n + 2)
      -- Get p.rel (submultClosure x (n + 2)) (x (n + 2))
      have hnat := (p.nat_compat (submultClosure x (n + 2)) (x (n + 2))).mp hsub_le
      -- Get p.rel (b^(n+2) * submultClosure x (n + 2)) (b^(n+2) * x (n + 2))
      have hmul := p.mul_mono _ _ (b ^ (n + 2)) hnat
      simp only [mul_comm] at hmul
      -- Now chain: a^(n+2) ≤ b^(n+2) * x(n+2) ≤ ... wait, wrong direction
      -- We have: p.rel (b^n * submultClosure) (b^n * x) and p.rel (a^n) (b^n * x)
      -- We need p.rel (a^n) (b^n * submultClosure)
      -- This requires p.rel (b^n * submultClosure) (b^n * x) in the OPPOSITE direction
      -- or we need a different approach

      -- CORRECT APPROACH: submultClosure x (n+2) equals min(x(n+2), inf ...)
      -- Case 1: If min chooses x(n+2), use hx_rel directly (but rewriting submultClosure)
      -- Case 2: If min chooses inf ..., use induction on the product

      -- Since we can't case split on which min is taken, we use that
      -- submultClosure ≤ x means the bound for x implies the bound for submultClosure
      -- Hmm, but that's still the wrong direction.

      -- Actually, we need to prove this by induction on the structure,
      -- showing each candidate satisfies the bound, and the closure is one of them.
      -- The key lemma is: if p.rel a c for all candidates c, and y = min of candidates,
      -- then y is one of the candidates, so p.rel a y.

      -- Let's use that min a b ∈ {a, b}, and show the bound for each:
      by_cases hcase : x (n + 2) ≤ (Finset.univ.inf' ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_univ _⟩
        (fun k : Fin (n + 1) => submultClosure x (k.val + 1) * submultClosure x (n + 1 - k.val)))
      · -- Case: min = x (n + 2)
        simp only [min_eq_left hcase]
        exact hx_rel (n + 2) (by omega)
      · -- Case: min = inf' ...
        push_neg at hcase
        simp only [min_eq_right (le_of_lt hcase)]
        -- The inf' is achieved at some k₀
        have hnonempty : (Finset.univ : Finset (Fin (n + 1))).Nonempty :=
          ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_univ _⟩
        obtain ⟨k, _, hk_eq⟩ := Finset.exists_mem_eq_inf' hnonempty
          (fun k : Fin (n + 1) => submultClosure x (k.val + 1) * submultClosure x (n + 1 - k.val))
        -- Rewrite using hk_eq - the nonempty proofs are proof-irrelevant
        suffices h : p.rel (a ^ (n + 2)) (b ^ (n + 2) *
            ↑(submultClosure x (k.val + 1) * submultClosure x (n + 1 - k.val))) by
          convert h using 2
          simp only [← hk_eq]
        -- Need: p.rel (a ^ (n+2)) (b ^ (n+2) * (submultClosure x (k+1) * submultClosure x (n+1-k)))
        have hk1 : k.val + 1 ≥ 1 := by omega
        have hk2 : n + 1 - k.val ≥ 1 := by omega
        have hk1_lt : k.val + 1 < n + 2 := by omega
        have hk2_lt : n + 1 - k.val < n + 2 := by omega
        have h1 := ih (k.val + 1) hk1_lt hk1
        have h2 := ih (n + 1 - k.val) hk2_lt hk2
        -- h1: p.rel (a ^ (k+1)) (b ^ (k+1) * submultClosure x (k+1))
        -- h2: p.rel (a ^ (n+1-k)) (b ^ (n+1-k) * submultClosure x (n+1-k))
        -- Multiply: p.rel (a^(n+2)) (b^(n+2) * sc(k+1) * sc(n+1-k))
        have hmul1 := p.mul_mono _ _ (a ^ (n + 1 - k.val)) h1
        have hmul2 := p.mul_mono _ _ (b ^ (k.val + 1) * ↑(submultClosure x (k.val + 1))) h2
        -- hmul1: p.rel (a^(k+1) * a^(n+1-k)) ((b^(k+1) * sc(k+1)) * a^(n+1-k))
        -- hmul2: p.rel (a^(n+1-k) * (b^(k+1) * sc(k+1)))
        --              ((b^(n+1-k) * sc(n+1-k)) * (b^(k+1) * sc(k+1)))
        -- The RHS of hmul1 is (b^(k+1) * sc(k+1)) * a^(n+1-k)
        -- The LHS of hmul2 is a^(n+1-k) * (b^(k+1) * sc(k+1))
        -- These are equal by commutativity
        have heq_mid : b ^ (k.val + 1) * ↑(submultClosure x (k.val + 1)) * a ^ (n + 1 - k.val) =
            a ^ (n + 1 - k.val) * (b ^ (k.val + 1) * ↑(submultClosure x (k.val + 1))) := by ring
        have hchain := p.trans _ _ _ hmul1 (heq_mid ▸ hmul2)
        -- hchain: p.rel (a^(k+1) * a^(n+1-k)) ((b^(n+1-k) * sc(n+1-k)) * (b^(k+1) * sc(k+1)))
        -- Simplify to get b^(n+2) * (sc(k+1) * sc(n+1-k))
        have heq_lhs : a ^ (n + 2) = a ^ (k.val + 1) * a ^ (n + 1 - k.val) := by
          rw [← pow_add]; congr 1; omega
        have heq_rhs : b ^ (n + 1 - k.val) * ↑(submultClosure x (n + 1 - k.val)) *
            (b ^ (k.val + 1) * ↑(submultClosure x (k.val + 1))) =
            b ^ (n + 2) *
              (↑(submultClosure x (k.val + 1)) * ↑(submultClosure x (n + 1 - k.val))) := by
          have hpow : b ^ (n + 1 - k.val) * b ^ (k.val + 1) = b ^ (n + 2) := by
            rw [← pow_add]; congr 1; omega
          calc b ^ (n + 1 - k.val) * ↑(submultClosure x (n + 1 - k.val)) *
                  (b ^ (k.val + 1) * ↑(submultClosure x (k.val + 1)))
              = b ^ (n + 1 - k.val) * b ^ (k.val + 1) *
                  (↑(submultClosure x (n + 1 - k.val)) *
                   ↑(submultClosure x (k.val + 1))) := by ring
            _ = b ^ (n + 2) * (↑(submultClosure x (n + 1 - k.val)) *
                  ↑(submultClosure x (k.val + 1))) := by rw [hpow]
            _ = b ^ (n + 2) * (↑(submultClosure x (k.val + 1)) *
                  ↑(submultClosure x (n + 1 - k.val))) := by ring
        simp only [Nat.cast_mul]
        rw [heq_lhs, ← heq_rhs]
        exact hchain

/-- If x_n ≥ 1 for n ≥ 1, then submultClosure x_n ≥ 1 -/
theorem submultClosure_ge_one (x : ℕ → ℕ) (hx : ∀ n, n ≥ 1 → x n ≥ 1) :
    ∀ n, n ≥ 1 → submultClosure x n ≥ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n with
    | 1 => simp only [submultClosure_one]; exact hx 1 (le_refl 1)
    | n + 2 =>
      unfold submultClosure
      apply le_min
      · exact hx (n + 2) (by omega)
      · apply Finset.le_inf'
        intro k _
        have h1 : k.val + 1 ≥ 1 := by omega
        have h2 : n + 1 - k.val ≥ 1 := by omega
        have hk1 : k.val + 1 < n + 2 := by omega
        have hk2 : n + 1 - k.val < n + 2 := by omega
        exact one_le_mul (ih (k.val + 1) hk1 h1) (ih (n + 1 - k.val) hk2 h2)

/-- sInf of submultClosure ≤ sInf of x (since submultClosure ≤ x pointwise) -/
theorem submultClosure_sInf_le (x : ℕ → ℕ) (hx_ge1 : ∀ n, n ≥ 1 → x n ≥ 1) :
    sInf ((fun n => (submultClosure x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}) ≤
    sInf ((fun n => (x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}) := by
  let S := (fun n => (submultClosure x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}
  let T := (fun n => (x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}
  have hS_ne : S.Nonempty := ⟨_, 1, le_refl 1, rfl⟩
  have hT_ne : T.Nonempty := ⟨_, 1, le_refl 1, rfl⟩
  have hS_bdd : BddBelow S := by
    use 1
    intro z hz
    simp only [Set.mem_image, Set.mem_setOf_eq, S] at hz
    obtain ⟨n, hn, rfl⟩ := hz
    have := submultClosure_ge_one x hx_ge1 n hn
    have hn_pos : (0 : ℝ) < n :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
    calc 1 = 1 ^ (1 / (n : ℝ)) := by simp
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) (Nat.one_le_cast.mpr this)
                (div_nonneg (by norm_num) (le_of_lt hn_pos))
  apply le_csInf hT_ne
  intro t ht
  simp only [Set.mem_image, Set.mem_setOf_eq, T] at ht
  obtain ⟨n, hn, rfl⟩ := ht
  have hs : (submultClosure x n : ℝ) ^ (1 / n : ℝ) ∈ S := ⟨n, hn, rfl⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
  calc sInf S ≤ (submultClosure x n : ℝ) ^ (1 / n : ℝ) := csInf_le hS_bdd hs
    _ ≤ (x n : ℝ) ^ (1 / n : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (submultClosure_le x n hn)) (div_nonneg (by norm_num) (le_of_lt hn_pos))

/-- Both infima are ≥ 1 (since values are ≥ 1) -/
theorem submultClosure_sInf_ge_one (x : ℕ → ℕ) (hx_ge1 : ∀ n, n ≥ 1 → x n ≥ 1) :
    1 ≤ sInf ((fun n => (submultClosure x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}) := by
  have hne : ((fun n => (submultClosure x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}).Nonempty :=
    ⟨_, 1, le_refl 1, rfl⟩
  apply le_csInf hne
  intro z hz
  simp only [Set.mem_image, Set.mem_setOf_eq] at hz
  obtain ⟨n, hn, rfl⟩ := hz
  have := submultClosure_ge_one x hx_ge1 n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
  calc 1 = 1 ^ (1 / (n : ℝ)) := by simp
    _ ≤ _ := Real.rpow_le_rpow (by norm_num) (Nat.one_le_cast.mpr this)
              (div_nonneg (by norm_num) (le_of_lt hn_pos))


/-- The key implication: sInf of x = 1 implies sInf of submultClosure = 1 -/
theorem submultClosure_sInf_eq_one_of (x : ℕ → ℕ) (hx_ge1 : ∀ n, n ≥ 1 → x n ≥ 1)
    (h : sInf ((fun n => (x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}) = 1) :
    sInf ((fun n => (submultClosure x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}) = 1 := by
  -- 1 ≤ sInf submult ≤ sInf x = 1, so sInf submult = 1
  have hle := submultClosure_sInf_le x hx_ge1
  have hge := submultClosure_sInf_ge_one x hx_ge1
  rw [h] at hle
  exact le_antisymm hle hge


/-! ### Fekete's Lemma and inf = lim equivalence -/

/-- Fekete's lemma (additive form): For subadditive sequences (x_{n+m} ≤ x_n + x_m),
    we have lim_{n→∞} x_n/n = inf_n x_n/n.

    Reference: Fekete (1923), Pólya-Szegő Problem 98. -/
theorem fekete_additive {x : ℕ → ℝ} (hx_nonneg : ∀ n, 0 ≤ x n)
    (hx_subadditive : ∀ n m, x (n + m) ≤ x n + x m) :
    Filter.Tendsto (fun n => x n / n) Filter.atTop
      (nhds (sInf ((fun n => x n / n) '' {n : ℕ | 1 ≤ n}))) := by
  -- Use mathlib's Subadditive.tendsto_lim (Fekete's lemma)
  have hsub : Subadditive x := hx_subadditive
  have hbdd : BddBelow (Set.range fun n => x n / n) := by
    refine ⟨0, fun y hy => ?_⟩
    obtain ⟨n, rfl⟩ := hy
    exact div_nonneg (hx_nonneg n) (Nat.cast_nonneg n)
  have htend := hsub.tendsto_lim hbdd
  -- Subadditive.lim is defined as sInf over Set.Ici 1, which equals our set
  convert htend using 2
  unfold Subadditive.lim
  congr 1

/-- Fekete's lemma (multiplicative form): For submultiplicative sequences (y_{n+m} ≤ y_n · y_m)
    with y_n ≥ 1, we have lim_{n→∞} y_n^{1/n} = inf_n y_n^{1/n}. -/
theorem fekete_multiplicative {y : ℕ → ℝ} (hy_ge1 : ∀ n, 1 ≤ y n)
    (hy_submult : ∀ n m, y (n + m) ≤ y n * y m) :
    Filter.Tendsto (fun n => (y n) ^ (1 / (n : ℝ))) Filter.atTop
      (nhds (sInf ((fun n => (y n) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n}))) := by
  -- Apply additive Fekete to log(y_n)
  set x := fun n => Real.log (y n) with hx_def
  have hx_nonneg : ∀ n, 0 ≤ x n := fun n => Real.log_nonneg (hy_ge1 n)
  have hx_subadditive : ∀ n m, x (n + m) ≤ x n + x m := by
    intro n m
    calc x (n + m) = Real.log (y (n + m)) := rfl
      _ ≤ Real.log (y n * y m) :=
          Real.log_le_log (lt_of_lt_of_le one_pos (hy_ge1 (n + m))) (hy_submult n m)
      _ = Real.log (y n) + Real.log (y m) :=
          Real.log_mul (ne_of_gt (lt_of_lt_of_le one_pos (hy_ge1 n)))
            (ne_of_gt (lt_of_lt_of_le one_pos (hy_ge1 m)))
      _ = x n + x m := rfl
  -- By additive Fekete: lim x_n/n = inf x_n/n
  have hfek := fekete_additive hx_nonneg hx_subadditive
  -- y_n^{1/n} = exp(log(y_n)/n) = exp(x_n/n)
  have heq : ∀ n : ℕ, n ≠ 0 → (y n) ^ (1 / (n : ℝ)) = Real.exp (x n / n) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hy_pos : 0 < y n := lt_of_lt_of_le one_pos (hy_ge1 n)
    rw [Real.rpow_def_of_pos hy_pos, one_div, hx_def]
    ring_nf
  -- The infimum also transforms: inf y_n^{1/n} = exp(inf x_n/n)
  have hinf_eq : sInf ((fun n => (y n) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n}) =
                 Real.exp (sInf ((fun n => x n / n) '' {n : ℕ | 1 ≤ n})) := by
    -- Transform the set via exp
    have himg_eq : (fun n => (y n) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n} =
                   Real.exp '' ((fun n => x n / n) '' {n : ℕ | 1 ≤ n}) := by
      ext z
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨n, hn, rfl⟩
        have hn' : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
        exact ⟨x n / n, ⟨n, hn, rfl⟩, (heq n hn').symm⟩
      · rintro ⟨w, ⟨n, hn, rfl⟩, rfl⟩
        have hn' : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
        exact ⟨n, hn, heq n hn'⟩
    rw [himg_eq]
    -- Use monotone + continuous exp preserves sInf
    have hne : ((fun n => x n / n) '' {n : ℕ | 1 ≤ n}).Nonempty := by
      refine ⟨x 1 / 1, 1, le_refl 1, ?_⟩; simp
    have hbdd : BddBelow ((fun n => x n / n) '' {n : ℕ | 1 ≤ n}) := by
      refine ⟨0, fun z hz => ?_⟩
      obtain ⟨n, _, rfl⟩ := hz
      exact div_nonneg (hx_nonneg n) (Nat.cast_nonneg n)
    -- exp maps infimum to infimum for continuous strictly monotone functions on bounded below sets
    apply le_antisymm
    · -- sInf (exp '' S) ≤ exp (sInf S)
      -- Use continuity: exp(sInf) is the limit of exp(elements approaching sInf)
      apply le_of_forall_pos_lt_add
      intro ε hε
      -- By continuity, ∃ δ > 0 such that |exp(x) - exp(sInf)| < ε when |x - sInf| < δ
      have hcont := Real.continuous_exp.continuousAt
          (x := sInf ((fun n => x n / n) '' {n : ℕ | 1 ≤ n}))
      obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.continuousAt_iff.mp hcont ε hε
      -- By definition of sInf, ∃ element in set with value < sInf + δ
      have hexists := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hδ_pos : sInf _ < sInf _ + δ)
      obtain ⟨w, hw_mem, hw_lt⟩ := hexists
      -- exp(w) is in exp '' S
      have hmem_exp : Real.exp w ∈ Real.exp '' ((fun n => x n / n) '' {n : ℕ | 1 ≤ n}) :=
        Set.mem_image_of_mem _ hw_mem
      -- sInf (exp '' S) ≤ exp(w) < exp(sInf) + ε
      have hbdd_exp : BddBelow (Real.exp '' ((fun n => x n / n) '' {n : ℕ | 1 ≤ n})) := by
        refine ⟨1, fun z hz => ?_⟩
        obtain ⟨v, hv_mem, rfl⟩ := hz
        obtain ⟨n, hn, rfl⟩ := hv_mem
        exact Real.one_le_exp (div_nonneg (hx_nonneg n) (Nat.cast_nonneg n))
      have hw_ge : sInf ((fun n => x n / n) '' {n : ℕ | 1 ≤ n}) ≤ w := csInf_le hbdd hw_mem
      have hdist : dist w (sInf ((fun n => x n / n) '' {n : ℕ | 1 ≤ n})) < δ := by
        simp only [Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith
      calc sInf (Real.exp '' ((fun n => x n / n) '' {n : ℕ | 1 ≤ n})) ≤ Real.exp w :=
            csInf_le hbdd_exp hmem_exp
        _ < Real.exp (sInf ((fun n => x n / n) '' {n : ℕ | 1 ≤ n})) + ε := by
            have := hδ_spec hdist
            simp only [Real.dist_eq] at this
            linarith [abs_lt.mp this]
    · -- exp (sInf S) ≤ sInf (exp '' S)
      apply le_csInf
      · exact hne.image _
      · intro z hz
        obtain ⟨w, hw, rfl⟩ := hz
        exact Real.exp_le_exp.mpr (csInf_le hbdd hw)
  -- Combine: exp is continuous, so Tendsto exp ∘ (x/n) = Tendsto y^{1/n}
  rw [hinf_eq]
  have htend_exp : Filter.Tendsto (fun n => Real.exp (x n / n)) Filter.atTop
      (nhds (Real.exp (sInf ((fun n => x n / n) '' {n : ℕ | 1 ≤ n})))) := hfek.rexp
  -- Need to show the composed function matches
  refine Filter.Tendsto.congr' ?_ htend_exp
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨{n : ℕ | 1 ≤ n}, ?_, ?_⟩
  · exact Filter.eventually_atTop.mpr ⟨1, fun n hn => hn⟩
  · intro n hn
    exact (heq n (Nat.one_le_iff_ne_zero.mp hn)).symm



/-- Alternative characterization of AsympRel using limit instead of infimum.
    Valid because witnesses can be assumed submultiplicative. -/
theorem AsympRel_iff_tendsto [CommSemiring S] (p : StrassenPreorder S) (a b : S) :
    AsympRel p a b ↔
    ∃ x : ℕ → ℕ, (∀ n, n ≥ 1 → p.rel (a ^ n) ((b ^ n) * (x n))) ∧
      Filter.Tendsto (fun n => (x n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
  constructor
  · -- sInf version implies Tendsto version
    intro ⟨x, hx_rel, hx_sInf⟩
    -- Key insight (Strassen): Replace x by its submultiplicative closure y.
    -- For any partition k₁+...+kₘ=n, multiplying a^{kᵢ} ≤ b^{kᵢ}·x_{kᵢ} gives
    -- a^n ≤ b^n·∏x_{kᵢ}, so the bound holds for any such product.
    -- y_n = min over partitions is submultiplicative, y ≤ x, bound holds.
    -- By Fekete, Tendsto(y^{1/n}) = sInf(y^{1/n}) = 1.

    -- First establish x_n ≥ 1 for n ≥ 1 (from sInf = 1)
    have hx_ge1 : ∀ n, n ≥ 1 → x n ≥ 1 := by
      intro n hn
      by_contra hlt
      push_neg at hlt
      -- x n < 1 and x n : ℕ implies x n = 0
      have hxn0 : x n = 0 := Nat.lt_one_iff.mp hlt
      -- (x n)^{1/n} = 0^{1/n} = 0 (since 1/n ≠ 0 for n ≥ 1)
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
      have h1n_ne : (1 : ℝ) / n ≠ 0 := one_div_ne_zero hn_ne
      have hval : (x n : ℝ) ^ ((1 : ℝ) / n) = 0 := by
        simp only [hxn0, Nat.cast_zero, Real.zero_rpow h1n_ne]
      have hmem : (0 : ℝ) ∈ (fun m => (x m : ℝ) ^ (1 / m : ℝ)) '' {m : ℕ | 1 ≤ m} :=
        ⟨n, hn, hval⟩
      have hbdd : BddBelow ((fun m => (x m : ℝ) ^ (1 / m : ℝ)) '' {m : ℕ | 1 ≤ m}) := by
        use 0
        intro z hz
        obtain ⟨m, _, rfl⟩ := hz
        exact Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hle := csInf_le hbdd hmem
      rw [hx_sInf] at hle; linarith
    -- The full proof defines y_n = min over compositions of n of ∏ x_{kᵢ}.
    -- Then y is submultiplicative, y ≤ x, and a^n ≤ b^n · y_n holds.
    -- By Fekete, Tendsto(y^{1/n}) = sInf(y^{1/n}) ≤ sInf(x^{1/n}) = 1.
    -- Since y_n ≥ 1 (product of x's which are ≥ 1), sInf(y^{1/n}) ≥ 1.
    -- So sInf(y^{1/n}) = 1, and by Fekete, Tendsto = 1.
    --
    -- Use the submultiplicative closure of x
    let y := submultClosure x
    use y
    constructor
    · -- The bound holds for y by submultClosure_bound
      exact submultClosure_bound p a b x hx_rel
    · -- Tendsto (y n)^{1/n} → 1 by Fekete (y is submultiplicative with y ≥ 1)
      -- y is submultiplicative: submultClosure_submult
      -- y ≥ 1: submultClosure_ge_one (since x ≥ 1 by hx_ge1)
      -- sInf(y^{1/n}) = sInf(x^{1/n}) = 1: submultClosure_sInf
      -- By Fekete, Tendsto = sInf = 1
      have hy_ge1 := submultClosure_ge_one x hx_ge1
      have hy_submult := submultClosure_submult x
      have hy_sInf : sInf ((fun n => (y n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}) = 1 :=
        submultClosure_sInf_eq_one_of x hx_ge1 hx_sInf
      -- Apply Fekete to get Tendsto = sInf
      have hy_ge1_all : ∀ n, 1 ≤ (y n : ℝ) := by
        intro n
        by_cases hn : n = 0
        · subst hn; change (1 : ℝ) ≤ (submultClosure x 0 : ℕ); simp [submultClosure_zero]
        · exact Nat.one_le_cast.mpr (hy_ge1 n (Nat.one_le_iff_ne_zero.mpr hn))
      have hy_submult_cast : ∀ n m, (y (n + m) : ℝ) ≤ (y n : ℝ) * (y m : ℝ) := by
        intro n m
        -- Unfold y to submultClosure x
        change (submultClosure x (n + m) : ℝ) ≤ (submultClosure x n : ℝ) * (submultClosure x m : ℝ)
        by_cases hn : n = 0
        · subst hn
          simp only [zero_add, submultClosure_zero, Nat.cast_one, one_mul, le_refl]
        · by_cases hm : m = 0
          · subst hm
            simp only [add_zero, submultClosure_zero, Nat.cast_one, mul_one, le_refl]
          · have hn1 : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr hn
            have hm1 : m ≥ 1 := Nat.one_le_iff_ne_zero.mpr hm
            have h := Nat.cast_le (α := ℝ).mpr (hy_submult n m hn1 hm1)
            simp only [Nat.cast_mul] at h
            exact h
      have hfekete := fekete_multiplicative hy_ge1_all hy_submult_cast
      rw [hy_sInf] at hfekete
      exact hfekete
  · -- Tendsto version implies sInf version
    intro ⟨x, hx_rel, hx_tendsto⟩
    -- Use y = x + 1 as the witness, since y_n ≥ 1 ensures sInf ≥ 1
    use fun n => x n + 1
    constructor
    · -- p.rel (a^n) (b^n * (x n + 1))
      intro n hn
      have hx := hx_rel n hn
      -- b^n * (x n + 1) = b^n * x n + b^n ≥ b^n * x n (using add_mono and zero_le)
      have heq : (b ^ n) * ((x n + 1 : ℕ) : S) = (b ^ n) * (x n : S) + b ^ n := by
        simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      rw [heq]
      have hadd : p.rel ((b ^ n) * (x n : S)) ((b ^ n) * (x n : S) + b ^ n) := by
        have h0 := p.zero_le (b ^ n)
        have h1 := p.add_mono 0 (b ^ n) ((b ^ n) * (x n : S)) h0
        simp only [zero_add] at h1
        rwa [add_comm] at h1
      exact p.trans _ _ _ hx hadd
    · -- sInf{(x n + 1)^{1/n}} = 1
      -- Since x n + 1 ≥ 1, we have (x n + 1)^{1/n} ≥ 1, so sInf ≥ 1
      -- Tendsto (x n + 1)^{1/n} → 1 since (x+c)^{1/n} → 1 when x^{1/n} → 1
      have hy_ge1 : ∀ n, 1 ≤ x n + 1 := fun n => Nat.le_add_left 1 (x n)
      have htendsto_y : Filter.Tendsto (fun n => ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)))
          Filter.atTop (nhds 1) := by
        -- (x n + 1)^{1/n} is squeezed between 1 and (2 * x n)^{1/n} → 1
        rw [Metric.tendsto_atTop] at hx_tendsto ⊢
        intro ε hε
        -- Use δ = min(ε/4, 1) so that (1+δ)^2 ≤ 1 + ε always holds
        set δ := min (ε / 4) 1 with hδ_def
        have hδ_pos : 0 < δ := lt_min (by linarith) one_pos
        have hδ_le1 : δ ≤ 1 := min_le_right _ _
        have hδ_le_ε4 : δ ≤ ε / 4 := min_le_left _ _
        obtain ⟨N₁, hN₁⟩ := hx_tendsto δ hδ_pos
        have h2 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
          have hinv : Filter.Tendsto (fun n : ℕ => (1 / (n : ℝ))) Filter.atTop (nhds 0) := by
            simp only [one_div]
            exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
          have hcont : Continuous (fun y : ℝ => (2 : ℝ) ^ y) :=
            Real.continuous_const_rpow (by norm_num)
          have h0 : (2 : ℝ) ^ (0 : ℝ) = 1 := Real.rpow_zero 2
          have htend0 : Filter.Tendsto (fun y : ℝ => (2 : ℝ) ^ y) (nhds 0) (nhds 1) := by
            rw [← h0]; exact hcont.continuousAt.tendsto
          exact htend0.comp hinv
        rw [Metric.tendsto_atTop] at h2
        obtain ⟨N₂, hN₂⟩ := h2 δ hδ_pos
        use max (max N₁ N₂) 1
        intro n hn
        have hn_ge1 : 1 ≤ n := le_of_max_le_right hn
        have hn_ge_N1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_of_max_le_left hn)
        have hn_ge_N2 : N₂ ≤ n := le_trans (le_max_right _ _) (le_of_max_le_left hn)
        have hn_pos : (0 : ℝ) < n :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn_ge1))
        have hxn_dist := hN₁ n hn_ge_N1
        have h2n_dist := hN₂ n hn_ge_N2
        rw [Real.dist_eq] at hxn_dist h2n_dist ⊢
        by_cases hxn0 : x n = 0
        · -- If x n = 0, then (x n + 1) = 1, so (x n + 1)^{1/n} = 1
          simp only [hxn0, zero_add, Nat.cast_one, Real.one_rpow, sub_self, abs_zero]
          exact hε
        · -- x n ≥ 1 (since x n > 0 and x n : ℕ)
          have hxn_ge1 : 1 ≤ x n := Nat.one_le_iff_ne_zero.mpr hxn0
          -- Bounds from the distance conditions
          have h2_bound : (2 : ℝ) ^ (1 / (n : ℝ)) < 1 + δ := by linarith [(abs_lt.mp h2n_dist).2]
          have hxn_upper : (x n : ℝ) ^ (1 / (n : ℝ)) < 1 + δ := by linarith [(abs_lt.mp hxn_dist).2]
          have hxn_lower : 1 - δ < (x n : ℝ) ^ (1 / (n : ℝ)) := by linarith [(abs_lt.mp hxn_dist).1]
          -- (x n + 1)^{1/n} ≤ (2 * x n)^{1/n} = 2^{1/n} * (x n)^{1/n}
          have hupper : ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) ≤
              (2 : ℝ) ^ (1 / (n : ℝ)) * (x n : ℝ) ^ (1 / (n : ℝ)) := by
            have h1 : ((x n + 1 : ℕ) : ℝ) ≤ 2 * (x n : ℕ) := by
              simp only [Nat.cast_add, Nat.cast_one]
              have : (x n : ℝ) ≥ 1 := Nat.one_le_cast.mpr hxn_ge1
              linarith
            calc ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))
                ≤ (2 * (x n : ℝ)) ^ (1 / (n : ℝ)) := by
                    apply Real.rpow_le_rpow (Nat.cast_nonneg _) h1
                    exact div_nonneg (by norm_num) (le_of_lt hn_pos)
              _ = (2 : ℝ) ^ (1 / (n : ℝ)) * (x n : ℝ) ^ (1 / (n : ℝ)) := by
                    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _)]
          -- Lower bound: (x n + 1)^{1/n} ≥ (x n)^{1/n} ≥ 1 - δ > 1 - ε
          have hlower : ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) ≥ (x n : ℝ) ^ (1 / (n : ℝ)) := by
            apply Real.rpow_le_rpow (Nat.cast_nonneg _)
            · simp only [Nat.cast_add, Nat.cast_one]; linarith
            · exact div_nonneg (by norm_num) (le_of_lt hn_pos)
          -- Upper bound: 2^{1/n} * x_n^{1/n} < (1 + δ)^2 ≤ 1 + 4δ ≤ 1 + ε
          have h2_pos : 0 < (2 : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
          have hxn_pos : 0 < (x n : ℝ) ^ (1 / (n : ℝ)) :=
            Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hxn0)) _
          have hprod_upper : (2 : ℝ) ^ (1 / (n : ℝ)) * (x n : ℝ) ^ (1 / (n : ℝ)) < 1 + ε := by
            have hprod_sq : (2 : ℝ) ^ (1 / (n : ℝ)) * (x n : ℝ) ^ (1 / (n : ℝ)) < (1 + δ) ^ 2 := by
              calc (2 : ℝ) ^ (1 / (n : ℝ)) * (x n : ℝ) ^ (1 / (n : ℝ))
                  < (1 + δ) * (1 + δ) := by
                      apply mul_lt_mul h2_bound (le_of_lt hxn_upper) hxn_pos (by linarith)
                _ = (1 + δ) ^ 2 := by ring
            -- (1 + δ)^2 = 1 + 2δ + δ^2 ≤ 1 + 2δ + δ = 1 + 3δ ≤ 1 + 3(ε/4) ≤ 1 + ε
            have hsq_bound : (1 + δ) ^ 2 ≤ 1 + ε := by
              have hδ2 : δ ^ 2 ≤ δ := by nlinarith
              calc (1 + δ) ^ 2 = 1 + 2 * δ + δ ^ 2 := by ring
                _ ≤ 1 + 2 * δ + δ := by linarith
                _ = 1 + 3 * δ := by ring
                _ ≤ 1 + 3 * (ε / 4) := by linarith
                _ ≤ 1 + ε := by linarith
            linarith
          rw [abs_lt]
          constructor
          · calc -ε < -δ := by linarith
              _ < (x n : ℝ) ^ (1 / (n : ℝ)) - 1 := by linarith
              _ ≤ ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) - 1 := by linarith [hlower]
          · calc ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) - 1
                ≤ (2 : ℝ) ^ (1 / (n : ℝ)) * (x n : ℝ) ^ (1 / (n : ℝ)) - 1 := by linarith [hupper]
              _ < 1 + ε - 1 := by linarith [hprod_upper]
              _ = ε := by ring
      -- Now prove sInf = 1
      apply le_antisymm
      · -- sInf ≤ 1: use the limit
        apply le_of_forall_pos_lt_add
        intro δ hδ
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htendsto_y δ hδ
        have hmem : ((x (max N 1) + 1 : ℕ) : ℝ) ^ (1 / ((max N 1 : ℕ) : ℝ)) ∈
            (fun n => ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n} := by
          refine ⟨max N 1, le_max_right N 1, rfl⟩
        have hbdd : BddBelow
            ((fun n => ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n}) := by
          refine ⟨1, fun z hz => ?_⟩
          obtain ⟨n, hn, rfl⟩ := hz
          have hn_pos : (0 : ℝ) < n :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
          calc 1 = (1 : ℝ) ^ (1 / (n : ℝ)) := by simp
            _ ≤ ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) := by
                apply Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
                · exact Nat.one_le_cast.mpr (hy_ge1 n)
                · exact div_nonneg (by norm_num) (le_of_lt hn_pos)
        have hdist := hN (max N 1) (le_max_left _ _)
        rw [Real.dist_eq] at hdist
        calc sInf _ ≤ ((x (max N 1) + 1 : ℕ) : ℝ) ^ (1 / ((max N 1 : ℕ) : ℝ)) :=
            csInf_le hbdd hmem
          _ < 1 + δ := by linarith [(abs_lt.mp hdist).2]
      · -- 1 ≤ sInf: all values ≥ 1 since x n + 1 ≥ 1
        have hne :
            ((fun n => ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n}).Nonempty := by
          use ((x 1 + 1 : ℕ) : ℝ) ^ (1 / (1 : ℝ))
          simp only [Set.mem_image, Set.mem_setOf_eq]
          exact ⟨1, le_refl 1, by simp⟩
        apply le_csInf hne
        intro z hz
        obtain ⟨n, hn, rfl⟩ := hz
        have hn_pos : (0 : ℝ) < n :=
          Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
        calc 1 = (1 : ℝ) ^ (1 / (n : ℝ)) := by simp
          _ ≤ ((x n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) := by
              apply Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
              · exact Nat.one_le_cast.mpr (hy_ge1 n)
              · exact div_nonneg (by norm_num) (le_of_lt hn_pos)

/-! ### Transitivity of Asymptotic Relation -/

/-- The asymptotic relation is transitive.

    The key insight from Strassen: witnesses can be assumed submultiplicative
    (x_{n+m} ≤ x_n · x_m). By Fekete's lemma, for such sequences inf = lim.
    With lim, we get lim(x·y) = lim(x) · lim(y) = 1.

    Proof strategy:
    1. Convert to Tendsto formulation via AsympRel_iff_tendsto
    2. Use product witness z_n = x_n * y_n
    3. Chain of transitivity gives p.rel (a^n) (c^n * z_n)
    4. Product of limits gives Tendsto z^{1/n} → 1 -/
theorem AsympRel.trans [CommSemiring S] {p : StrassenPreorder S} {a b c : S}
    (hab : AsympRel p a b) (hbc : AsympRel p b c) : AsympRel p a c := by
  -- Convert to Tendsto formulation
  rw [AsympRel_iff_tendsto] at hab hbc ⊢
  obtain ⟨x, hx_rel, hx_tendsto⟩ := hab
  obtain ⟨y, hy_rel, hy_tendsto⟩ := hbc
  -- Use product witness z_n = x_n * y_n
  use fun n => x n * y n
  constructor
  · -- Show p.rel (a^n) (c^n * (x n * y n)) for n ≥ 1
    intro n hn
    -- From hab: p.rel (a^n) (b^n * x_n)
    have h1 := hx_rel n hn
    -- From hbc: p.rel (b^n) (c^n * y_n)
    have h2 := hy_rel n hn
    -- Multiply h2 by x_n: p.rel (b^n * x_n) (c^n * y_n * x_n)
    have h3 : p.rel (b ^ n * (x n : S)) (c ^ n * (y n : S) * (x n : S)) :=
      p.mul_mono _ _ (x n : S) h2
    -- Rewrite RHS
    have heq : c ^ n * (y n : S) * (x n : S) = c ^ n * ((x n * y n : ℕ) : S) := by
      simp only [Nat.cast_mul]; ring
    rw [heq] at h3
    -- Chain: a^n ≤ b^n * x_n ≤ c^n * (x_n * y_n)
    exact p.trans _ _ _ h1 h3
  · -- Show Tendsto (x n * y n)^{1/n} → 1
    -- (x n * y n)^{1/n} = x_n^{1/n} * y_n^{1/n}
    have hprod : ∀ n : ℕ, n ≥ 1 → ((x n * y n : ℕ) : ℝ) ^ (1 / (n : ℝ)) =
        (x n : ℝ) ^ (1 / (n : ℝ)) * (y n : ℝ) ^ (1 / (n : ℝ)) := by
      intro n hn
      have hn_pos : (0 : ℝ) < n :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
      have hexp_pos : (0 : ℝ) < 1 / n := div_pos one_pos hn_pos
      simp only [Nat.cast_mul]
      exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    -- Filter.Tendsto for products
    have htend_prod := Filter.Tendsto.mul hx_tendsto hy_tendsto
    simp only [mul_one] at htend_prod
    -- Need to show the sequences are eventually equal
    rw [Metric.tendsto_atTop] at htend_prod ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := htend_prod ε hε
    use max N 1
    intro n hn
    have hn_ge1 : 1 ≤ n := le_of_max_le_right hn
    have hn_ge_N : N ≤ n := le_of_max_le_left hn
    rw [hprod n hn_ge1]
    exact hN n hn_ge_N

/-! ### Inclusion of Strassen Preorders -/

/-- One Strassen preorder contains another -/
def StrassenPreorder.le [CommSemiring S] (p q : StrassenPreorder S) : Prop :=
  ∀ a b, p.rel a b → q.rel a b

instance [CommSemiring S] : LE (StrassenPreorder S) where
  le := StrassenPreorder.le

/-- Strassen preorders form a partial order under inclusion -/
theorem StrassenPreorder.le_refl [CommSemiring S] (p : StrassenPreorder S) : p ≤ p :=
  fun _ _ h => h

theorem StrassenPreorder.le_trans [CommSemiring S] {p q r : StrassenPreorder S}
    (hpq : p ≤ q) (hqr : q ≤ r) : p ≤ r :=
  fun a b h => hqr a b (hpq a b h)

/-! ### Total Preorders -/

/-- A preorder is total if for all a, b: a ≤ b or b ≤ a -/
def StrassenPreorder.IsTotal [CommSemiring S] (p : StrassenPreorder S) : Prop :=
  ∀ a b : S, p.rel a b ∨ p.rel b a

/-! ### Maximality -/

/-- A Strassen preorder is maximal if it cannot be properly extended -/
def StrassenPreorder.IsMaximal [CommSemiring S] (p : StrassenPreorder S) : Prop :=
  ∀ q : StrassenPreorder S, p ≤ q → q ≤ p

/-! ### Monotone Envelope Convergence

The monotone envelope `y_n = max(1, x_1, ..., x_n)` of a sequence x with x^{1/n} → 1
also satisfies y^{1/n} → 1. This is used in the proof of add_mono. -/

/-- The monotone envelope of a sequence -/
def monotoneEnvelope (x : ℕ → ℕ) : ℕ → ℕ := fun n =>
  if n = 0 then 1 else Finset.sup' (Finset.range (n + 1))
    (by simp only [Finset.nonempty_range_iff]; omega)
    (fun k => if k = 0 then 1 else x k)

theorem monotoneEnvelope_ge_one (x : ℕ → ℕ) : ∀ n, monotoneEnvelope x n ≥ 1 := by
  intro n
  by_cases hn : n = 0
  · simp [hn, monotoneEnvelope]
  · simp only [monotoneEnvelope, hn, ↓reduceIte]
    have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have h1_eq : (fun k : ℕ => if k = 0 then 1 else x k) 0 = 1 := by simp
    have : 1 ≤ Finset.sup' (Finset.range (n + 1)) hne (fun k => if k = 0 then 1 else x k) := by
      calc (1 : ℕ) = (fun k : ℕ => if k = 0 then 1 else x k) 0 := h1_eq.symm
        _ ≤ Finset.sup' (Finset.range (n + 1)) hne (fun k => if k = 0 then 1 else x k) :=
            Finset.le_sup' (fun k => if k = 0 then 1 else x k) h0_mem
    exact this

/-- Key lemma: If x^{1/n} → 1 and x_n ≥ 1, then (monotoneEnvelope x)^{1/n} → 1.
    Proof: The monotone envelope y_n = max{1, x_1, ..., x_n} satisfies:
    - Lower bound: y_n ≥ 1, so y_n^{1/n} ≥ 1
    - Upper bound: For large n, y_n ≤ max(C, (1+ε)^n), so y_n^{1/n} ≤ max(C^{1/n}, 1+ε) → 1+ε

    The proof follows this outline:
    1. For ε > 0, get K from hx_tendsto such that ∀k ≥ K, x_k^{1/k} < 1 + ε/2
    2. Let C = monotoneEnvelope x K (the prefix constant)
    3. Get N₁ such that C^{1/n} < 1 + ε/2 for n ≥ N₁
    4. For n ≥ max(K, N₁), show:
       - Lower: (monotoneEnvelope x n)^{1/n} ≥ 1 (since monotoneEnvelope ≥ 1)
       - Upper: (monotoneEnvelope x n)^{1/n} ≤ max(C^{1/n}, 1+ε/2) < 1+ε -/
theorem monotoneEnvelope_tendsto (x : ℕ → ℕ)
    (_ : ∀ n, n ≥ 1 → x n ≥ 1)
    (hx_tendsto : Filter.Tendsto (fun n => (x n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun n => (monotoneEnvelope x n : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
  -- We use the squeeze theorem: 1 ≤ y_n^{1/n} ≤ upper_bound → 1
  rw [Metric.tendsto_atTop] at hx_tendsto ⊢
  intro ε hε
  -- Get K such that ∀k ≥ K, |x_k^{1/k} - 1| < ε/2
  obtain ⟨K, hK⟩ := hx_tendsto (ε / 2) (by linarith)
  -- Let C = monotoneEnvelope x (max K 1)
  let C := monotoneEnvelope x (max K 1)
  have hC_ge1 : C ≥ 1 := monotoneEnvelope_ge_one x (max K 1)
  -- Get N₁ such that C^{1/n} < 1 + ε/2 for n ≥ N₁
  -- C^{1/n} = exp(log(C)/n) → exp(0) = 1 as n → ∞
  have hC_pow : Filter.Tendsto (fun n : ℕ => (C : ℝ) ^ (1 / (n : ℝ))) Filter.atTop (nhds 1) := by
    have hC_pos : (0 : ℝ) < C := by positivity
    -- C^{1/n} = exp(log(C) * (1/n)) → exp(0) = 1
    have hexp : Filter.Tendsto (fun n : ℕ => Real.exp (Real.log C / n)) Filter.atTop
        (nhds 1) := by
      have htend_zero : Filter.Tendsto (fun n : ℕ => Real.log C / (n : ℝ)) Filter.atTop
          (nhds 0) := by
        exact tendsto_const_div_atTop_nhds_zero_nat (Real.log C)
      have hexp_cont := Real.continuous_exp.tendsto 0
      simp only [Real.exp_zero] at hexp_cont
      exact hexp_cont.comp htend_zero
    convert hexp using 1
    ext n
    by_cases hn : n = 0
    · simp [hn]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [Real.rpow_def_of_pos hC_pos, one_div, div_eq_mul_inv]
  rw [Metric.tendsto_atTop] at hC_pow
  obtain ⟨N₁, hN₁⟩ := hC_pow (ε / 2) (by linarith)
  -- For n ≥ max(max K 1, N₁), the monotone envelope satisfies the bound
  use max (max K 1) N₁
  intro n hn
  have hn_ge_K : n ≥ max K 1 := Nat.le_trans (le_max_left _ _) hn
  have hn_ge_N₁ : n ≥ N₁ := Nat.le_trans (le_max_right _ _) hn
  have hn_ge1 : n ≥ 1 := Nat.le_trans (le_max_right K 1) hn_ge_K
  have hn_pos : (0 : ℝ) < n :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn_ge1))
  have hy_ge1 := monotoneEnvelope_ge_one x n
  -- Lower bound: y_n^{1/n} ≥ 1
  have hlower : 1 ≤ (monotoneEnvelope x n : ℝ) ^ (1 / (n : ℝ)) := by
    calc 1 = 1 ^ (1 / (n : ℝ)) := by simp
      _ ≤ (monotoneEnvelope x n : ℝ) ^ (1 / (n : ℝ)) := by
          apply Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 1)
          · exact Nat.one_le_cast.mpr hy_ge1
          · exact div_nonneg (by norm_num) (le_of_lt hn_pos)
  -- Upper bound: y_n ≤ max(C, max over k in [max K 1, n] of x_k)
  -- For k ≥ max K 1, x_k^{1/k} < 1 + ε/2, so x_k < (1 + ε/2)^k ≤ (1 + ε/2)^n
  have hupper : (monotoneEnvelope x n : ℝ) ^ (1 / (n : ℝ)) ≤
      max ((C : ℝ) ^ (1 / (n : ℝ))) (1 + ε / 2) := by
    -- Step 1: Show monotoneEnvelope x n ≤ max(C, (1+ε/2)^n)
    have hε2_pos : 1 + ε / 2 > 1 := by linarith
    have hε2_ge1 : 1 + ε / 2 ≥ 1 := le_of_lt hε2_pos
    -- For k with max K 1 < k ≤ n: x_k < (1+ε/2)^k ≤ (1+ε/2)^n
    have hxk_bound : ∀ k, max K 1 < k → k ≤ n → (x k : ℝ) < (1 + ε / 2) ^ n := by
      intro k hk_lo hk_hi
      have hk_ge_K : k ≥ K := Nat.le_trans (le_max_left K 1) (le_of_lt hk_lo)
      have hk_ge1 : k ≥ 1 := Nat.le_trans (le_max_right K 1) (le_of_lt hk_lo)
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
          (Nat.one_le_iff_ne_zero.mp hk_ge1))
      -- From hK: |x_k^{1/k} - 1| < ε/2
      have hdist := hK k hk_ge_K
      rw [Real.dist_eq] at hdist
      have hxk_lt : (x k : ℝ) ^ (1 / (k : ℝ)) < 1 + ε / 2 := by
        have := abs_sub_lt_iff.mp hdist
        linarith
      -- x_k < (1+ε/2)^k
      have hxk_lt_pow : (x k : ℝ) < (1 + ε / 2) ^ k := by
        have h1 : (x k : ℝ) = ((x k : ℝ) ^ (1 / (k : ℝ))) ^ (k : ℝ) := by
          have hxk_nonneg : (0 : ℝ) ≤ x k := Nat.cast_nonneg _
          rw [← Real.rpow_mul hxk_nonneg]
          simp only [one_div, inv_mul_cancel₀ (ne_of_gt hk_pos), Real.rpow_one]
        rw [h1]
        calc ((x k : ℝ) ^ (1 / (k : ℝ))) ^ (k : ℝ)
            < (1 + ε / 2) ^ (k : ℝ) := by
                apply Real.rpow_lt_rpow
                · apply Real.rpow_nonneg (Nat.cast_nonneg _)
                · exact hxk_lt
                · exact hk_pos
          _ = (1 + ε / 2) ^ k := Real.rpow_natCast _ _
      -- (1+ε/2)^k ≤ (1+ε/2)^n since k ≤ n and 1+ε/2 > 1
      calc (x k : ℝ) < (1 + ε / 2) ^ k := hxk_lt_pow
        _ ≤ (1 + ε / 2) ^ n := by
            exact pow_le_pow_right₀ hε2_ge1 hk_hi
    -- monotoneEnvelope x n ≤ max(C, (1+ε/2)^n)
    have henv_bound : (monotoneEnvelope x n : ℝ) ≤ max (C : ℝ) ((1 + ε / 2) ^ n) := by
      simp only [monotoneEnvelope]
      split_ifs with hn0
      · -- n = 0 case
        simp only [hn0, Nat.cast_one]
        apply le_max_of_le_left
        exact Nat.one_le_cast.mpr hC_ge1
      · -- n ≠ 0 case
        have hne : (Finset.range (n + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
        -- The sup' is the max of (if k=0 then 1 else x k) over k in {0,...,n}
        -- We'll show each element ≤ max C ((1+ε/2)^n), then sup' ≤ max
        have helem_bound : ∀ k ∈ Finset.range (n + 1),
            ((fun j => if j = 0 then 1 else x j) k : ℝ) ≤ max (C : ℝ) ((1 + ε / 2) ^ n) := by
          intro k hk_mem
          have hk_le_n : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
          by_cases hk0 : k = 0
          · -- k = 0: value is 1
            simp only [hk0, ↓reduceIte, Nat.cast_one]
            apply le_max_of_le_left
            exact Nat.one_le_cast.mpr hC_ge1
          · -- k ≠ 0: value is x k
            simp only [hk0, ↓reduceIte]
            by_cases hk_small : k ≤ max K 1
            · -- k ≤ max K 1: x k ≤ C since C = monotoneEnvelope x (max K 1)
              apply le_max_of_le_left
              -- x k ≤ monotoneEnvelope x (max K 1) for k ≤ max K 1, k ≠ 0
              have hmaxK1_ne0 : max K 1 ≠ 0 := by omega
              have hne' : (Finset.range (max K 1 + 1)).Nonempty :=
                  ⟨0, Finset.mem_range.mpr (by omega)⟩
              have hk_mem' : k ∈ Finset.range (max K 1 + 1) :=
                  Finset.mem_range.mpr (by omega)
              have hC_unfold : C = (Finset.range (max K 1 + 1)).sup' hne'
                  (fun j => if j = 0 then 1 else x j) := by
                change monotoneEnvelope x (max K 1) = _
                simp only [monotoneEnvelope, hmaxK1_ne0, ↓reduceIte]
              rw [hC_unfold]
              apply Nat.cast_le.mpr
              have hle : x k ≤ (Finset.range (max K 1 + 1)).sup' hne'
                  (fun j => if j = 0 then 1 else x j) := by
                have h1 : (fun j => if j = 0 then 1 else x j) k = x k := by simp [hk0]
                rw [← h1]
                exact Finset.le_sup' (fun j => if j = 0 then 1 else x j) hk_mem'
              exact hle
            · -- k > max K 1: x k < (1+ε/2)^n
              push_neg at hk_small
              apply le_max_of_le_right
              exact le_of_lt (hxk_bound k hk_small hk_le_n)
        -- The goal is: (sup' (...) : ℝ) ≤ max C ((1+ε/2)^n)
        -- For each k ∈ [0..n], f(k) is bounded. We show sup' ≤ bound.
        -- The sup' of ℕ values equals some value f(k_max), so cast and use helem_bound.
        let f := fun k => if k = 0 then 1 else x k
        -- The sup' is the max of f over the range, which equals f(some index)
        -- For finite linearly ordered types, sup' = max element = f(argmax)
        -- We use that casting preserves ≤ for each element
        have hcast_bound : ∀ k ∈ Finset.range (n + 1),
            (f k : ℝ) ≤ max (C : ℝ) ((1 + ε / 2) ^ n) := by
          intro k' hk'
          exact helem_bound k' hk'
        -- Now use Finset.sup'_le for ℕ → ℝ
        -- Actually we need to show ↑(sup' f) ≤ bound
        -- For ℕ with usual order, sup' f = f(argmax)
        -- So ↑(sup' f) = ↑(f(argmax)) ≤ bound by hcast_bound
        -- Get the index where sup' is achieved
        have hmax_exists := Finset.exists_max_image (Finset.range (n + 1)) f
            ⟨0, Finset.mem_range.mpr (by omega)⟩
        obtain ⟨k_max, hk_max_mem, hk_max_prop⟩ := hmax_exists
        have hsup_eq_fmax : (Finset.range (n + 1)).sup' hne f = f k_max := by
          apply le_antisymm
          · apply Finset.sup'_le hne
            intro k' hk'
            exact hk_max_prop k' hk'
          · exact Finset.le_sup' f hk_max_mem
        rw [hsup_eq_fmax]
        exact hcast_bound k_max hk_max_mem
    -- Step 2: Taking 1/n power
    have hdiv_pos : 0 < 1 / (n : ℝ) := by positivity
    calc (monotoneEnvelope x n : ℝ) ^ (1 / (n : ℝ))
        ≤ (max (C : ℝ) ((1 + ε / 2) ^ n)) ^ (1 / (n : ℝ)) := by
            apply Real.rpow_le_rpow (Nat.cast_nonneg _) henv_bound (le_of_lt hdiv_pos)
      _ = max ((C : ℝ) ^ (1 / (n : ℝ))) (((1 + ε / 2) ^ n) ^ (1 / (n : ℝ))) := by
          rw [Real.rpow_max (Nat.cast_nonneg _) (by positivity : (0:ℝ) ≤ (1+ε/2)^n)
              (le_of_lt hdiv_pos)]
      _ = max ((C : ℝ) ^ (1 / (n : ℝ))) (1 + ε / 2) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ 1 + ε / 2)]
          simp [Nat.one_le_iff_ne_zero.mp hn_ge1]
  -- Combine: |y_n^{1/n} - 1| < ε
  have hC_bound : |((C : ℝ) ^ (1 / (n : ℝ))) - 1| < ε / 2 := hN₁ n hn_ge_N₁
  have hC_lt : (C : ℝ) ^ (1 / (n : ℝ)) < 1 + ε / 2 := by
    have := abs_sub_lt_iff.mp hC_bound
    linarith
  have hmax_lt : max ((C : ℝ) ^ (1 / (n : ℝ))) (1 + ε / 2) ≤ 1 + ε / 2 := by
    simp only [max_le_iff]
    exact ⟨le_of_lt hC_lt, le_refl _⟩
  calc |(monotoneEnvelope x n : ℝ) ^ (1 / (n : ℝ)) - 1|
      = (monotoneEnvelope x n : ℝ) ^ (1 / (n : ℝ)) - 1 := by
          apply abs_of_nonneg; linarith
    _ ≤ max ((C : ℝ) ^ (1 / (n : ℝ))) (1 + ε / 2) - 1 := by linarith [hupper]
    _ ≤ (1 + ε / 2) - 1 := by linarith [hmax_lt]
    _ = ε / 2 := by ring
    _ < ε := by linarith

end AsymptoticSpectrumDuality

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.style.emptyLine false

/-!
# Properties of Strassen Preorders

This file proves key properties of Strassen preorders, following Lemma str_props
from Strassen (1988).

## Main Results

* `asymp_of_add_cancel` : If a + b ≤ a' + b then a ≲ a' (Lemma str_props (i))
* `asymp_of_mul_cancel` : If ab ≤ a'b with b ≠ 0 then a ≲ a' (Lemma str_props (ii))
* `asymp_idempotent` : ≲≲ = ≲ (Lemma str_props (iii))

## References

* Strassen (1988), The asymptotic spectrum of tensors, Lemma str_props
-/

namespace AsymptoticSpectrumDuality

open StrassenPreorder

variable {S : Type*} [CommSemiring S]

/-! ### Properties from Lemma str_props -/

/-- Lemma str_props (ii): If ab ≤ a'b with b ≠ 0 then a ≲ a'.
    Proof: By induction, (ab)^N ≤ (a'b)^N, i.e., a^N · b^N ≤ a'^N · b^N.
    Then find m, r with 1 ≤ mb ≤ r, giving a^N ≤ a'^N · r. -/
theorem StrassenPreorder.asymp_of_mul_cancel (p : StrassenPreorder S)
    {a a' b : S} (hb : b ≠ 0) (h : p.rel (a * b) (a' * b)) :
    AsympRel p a a' := by
  -- Step 1: By induction, a^N * b ≤ a'^N * b for all N
  have hpow : ∀ N : ℕ, p.rel (a ^ N * b) (a' ^ N * b) := by
    intro N
    induction N with
    | zero => simp only [pow_zero, one_mul]; exact p.refl b
    | succ N ih =>
      -- a^{N+1} * b = a * (a^N * b) ≤ a * (a'^N * b) by ih
      have h1 : p.rel (a ^ N * b * a) (a' ^ N * b * a) := p.mul_mono _ _ a ih
      have eq1 : a ^ N * b * a = a ^ (N + 1) * b := by ring
      have eq1' : a' ^ N * b * a = a * a' ^ N * b := by ring
      rw [eq1, eq1'] at h1
      -- a * (a'^N * b) ≤ a' * (a'^N * b) = a'^{N+1} * b by h
      have h2 : p.rel (a * b * a' ^ N) (a' * b * a' ^ N) := p.mul_mono _ _ (a' ^ N) h
      have eq2 : a * b * a' ^ N = a * a' ^ N * b := by ring
      have eq2' : a' * b * a' ^ N = a' ^ (N + 1) * b := by ring
      rw [eq2, eq2'] at h2
      exact p.trans _ _ _ h1 h2
  -- Step 2: Find m, r with 1 ≤ mb ≤ r using archimedean
  have hone : (1 : S) ≠ 0 := by
    intro h
    -- If 1 = 0 in S, then p.rel (1 : S) (0 : S) by reflexivity (both are 0)
    have hrel : p.rel (1 : S) (0 : S) := by rw [h]; exact p.refl 0
    -- By nat_compat, this means 1 ≤ 0 as naturals
    exact p.not_rel_one_zero hrel
  obtain ⟨m, hm⟩ := p.archimedean 1 b hb
  obtain ⟨r, hr⟩ := p.archimedean (m * b) 1 hone
  simp only [mul_one] at hr
  -- Step 3: Construct witness: a^N ≤ a'^N * r
  use fun _ => r
  constructor
  · intro N _
    have h1 : p.rel (a ^ N) (a ^ N * (m * b)) := by
      have := p.mul_mono _ _ (a ^ N) hm
      simp only [one_mul] at this
      convert this using 1; ring
    have h2 : p.rel (a ^ N * (m * b)) (a' ^ N * (m * b)) := by
      have := p.mul_mono _ _ m (hpow N)
      convert this using 1 <;> ring
    have h3 : p.rel (a' ^ N * (m * b)) (a' ^ N * r) := by
      have := p.mul_mono _ _ (a' ^ N) hr
      convert this using 1 <;> ring
    exact p.trans _ _ _ (p.trans _ _ _ h1 h2) h3
  · -- sInf {r^{1/N} | N ≥ 1} = 1 (constant sequence)
    -- For constant r, r^{1/N} is decreasing and → 1 as N → ∞
    by_cases hr0 : r = 0
    · -- 0^{1/n} = 0 for n ≥ 1
      -- But this case is impossible: if r = 0 and 1 ≤ mb ≤ r = 0, then 1 ≤ 0
      exfalso
      have h1 : p.rel 1 (m * b) := hm
      have h2 : p.rel (m * b) 0 := by simp only [hr0, Nat.cast_zero] at hr; exact hr
      have h3 : p.rel 1 0 := p.trans _ _ _ h1 h2
      exact p.not_rel_one_zero h3
    · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr0)
      -- Show sInf {r^{1/N} | N ≥ 1} = 1
      apply le_antisymm
      · -- sInf ≤ 1: Since r^{1/N} → 1 as N → ∞, for any ε > 0 there's N with r^{1/N} < 1 + ε
        -- First establish the tendsto result
        have htend : Filter.Tendsto (fun n : ℕ => (r : ℝ) ^ (1 / (n : ℝ)))
            Filter.atTop (nhds 1) := by
          have h1 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
            simp only [one_div]
            exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
          have h2 : ContinuousAt (fun x : ℝ => (r : ℝ) ^ x) 0 :=
            Real.continuousAt_const_rpow (ne_of_gt hr_pos)
          have h3 := h2.tendsto.comp h1
          simp only [Function.comp_def, Real.rpow_zero] at h3
          exact h3
        -- sInf ≤ 1 via le_of_forall_pos_lt_add
        apply le_of_forall_pos_lt_add
        intro ε hε
        -- There exists N with r^{1/N} < 1 + ε
        have hnear := Metric.tendsto_atTop.mp htend ε hε
        obtain ⟨N, hN⟩ := hnear
        specialize hN (max N 1) (le_max_left _ _)
        simp only [Real.dist_eq] at hN
        have habs := (abs_lt.mp hN).2
        have hN_ge1 : 1 ≤ max N 1 := le_max_right _ _
        -- sInf ≤ r^{1/(max N 1)} < 1 + ε
        have hmem : (r : ℝ) ^ (1 / ((max N 1 : ℕ) : ℝ)) ∈
            (fun n : ℕ => (r : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n} :=
          ⟨max N 1, hN_ge1, rfl⟩
        calc sInf ((fun n : ℕ => (r : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n})
            ≤ (r : ℝ) ^ (1 / ((max N 1 : ℕ) : ℝ)) := by
              apply csInf_le
              · refine ⟨0, fun x hx => ?_⟩
                obtain ⟨n, _, rfl⟩ := hx
                apply Real.rpow_nonneg (Nat.cast_nonneg _)
              · exact hmem
          _ < 1 + ε := by linarith
      · -- 1 ≤ sInf: All values r^{1/N} ≥ 1 when r ≥ 1
        apply le_csInf
        · exact ⟨_, ⟨1, Nat.le_refl 1, rfl⟩⟩
        · intro x hx
          obtain ⟨n, hn, rfl⟩ := hx
          -- r^{1/n} ≥ 1 when r ≥ 1
          -- Actually we need r ≥ 1 for this. Let's check: we have 1 ≤ mb ≤ r
          -- so r ≥ 1
          have hr_ge1 : (1 : ℝ) ≤ r := by
            have h1 : p.rel 1 (m * b) := hm
            have h2 : p.rel (m * b) r := hr
            have h3 : p.rel 1 r := p.trans _ _ _ h1 h2
            rw [← Nat.cast_one] at h3
            have hnat := (p.nat_compat 1 r).mpr h3
            exact Nat.one_le_cast.mpr hnat
          calc (1 : ℝ) = 1 ^ (1 / (n : ℝ)) := by simp
            _ ≤ (r : ℝ) ^ (1 / (n : ℝ)) := by
                apply Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hr_ge1
                apply div_nonneg (by norm_num : (0 : ℝ) ≤ 1) (Nat.cast_nonneg n)

/-- Sum of terms bounded in the Strassen preorder is bounded -/
lemma StrassenPreorder.sum_rel (p : StrassenPreorder S) {ι : Type*} (s : Finset ι)
    (f g : ι → S) (h : ∀ i ∈ s, p.rel (f i) (g i)) : p.rel (s.sum f) (s.sum g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact p.refl 0
  | @insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    apply p.add_mono_both
    · exact h a (Finset.mem_insert_self a s')
    · apply ih
      intro i hi
      exact h i (Finset.mem_insert_of_mem hi)

/-- The asymptotic preorder associated to p -/
def asympPreorder (p : StrassenPreorder S) : StrassenPreorder S where
  rel := AsympRel p
  refl := AsympRel.refl
  trans := fun a b c hab hbc => AsympRel.trans hab hbc
  zero_le := fun a => AsympRel.of_le (p.zero_le a)
  nat_compat := by
    intro n m
    constructor
    · intro hnm
      exact AsympRel.of_le ((p.nat_compat n m).mp hnm)
    · intro hasymp
      by_contra hlt
      push_neg at hlt
      obtain ⟨x, hx_rel, hx_lim⟩ := hasymp
      have h1 := hx_rel 1 (le_refl 1)
      simp only [pow_one] at h1
      have hnat : (n : ℕ) ≤ m * x 1 := by
        have h2 : p.rel (n : S) ((m : S) * (x 1 : S)) := h1
        have h3 : (m : S) * (x 1 : S) = ((m * x 1 : ℕ) : S) := by simp [Nat.cast_mul]
        rw [h3] at h2
        exact (p.nat_compat n (m * x 1)).mpr h2
      by_cases hm0 : m = 0
      · have hn_pos : n ≥ 1 := Nat.one_le_iff_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
          (Nat.lt_of_le_of_lt (Nat.zero_le m) hlt))
        subst hm0
        have h1' := hx_rel 1 (le_refl 1)
        simp only [pow_one, Nat.cast_zero, zero_mul] at h1'
        have hcontra : (n : ℕ) ≤ 0 := by
          have h1'' : p.rel (n : S) ((0 : ℕ) : S) := by convert h1' using 2; simp
          exact (p.nat_compat n 0).mpr h1''
        omega
      · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hn_pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le m) hlt
        have hratio : 1 < (n : ℝ) / m := by
          rw [one_lt_div₀ (Nat.cast_pos.mpr hm_pos)]
          exact Nat.cast_lt.mpr hlt
        set r := (n : ℝ) / m with hr_def
        have hr_pos : 0 < r := by positivity
        have heps : 0 < r - 1 := by linarith
        have hsInf := hx_lim
        have hnear : ∃ k, k ≥ 1 ∧ (x k : ℝ) ^ (1 / (k : ℝ)) < r := by
          have hlt_r : sInf ((fun n => (x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}) < r := by
            rw [hsInf]; exact hratio
          have hne : ((fun n => (x n : ℝ) ^ (1 / n : ℝ)) '' {n : ℕ | 1 ≤ n}).Nonempty :=
            ⟨_, ⟨1, Nat.le_refl 1, rfl⟩⟩
          obtain ⟨y, hy_mem, hy_lt⟩ := exists_lt_of_csInf_lt hne hlt_r
          obtain ⟨k, hk_ge, rfl⟩ := hy_mem
          exact ⟨k, hk_ge, hy_lt⟩
        obtain ⟨k, hk_ge, hxk_lt⟩ := hnear
        have hk_ne : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk_ge
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne)
        have hxk_lt' : (x k : ℝ) < r ^ k := by
          have h2 : ((x k : ℝ) ^ (1 / (k : ℝ))) ^ (k : ℝ) < r ^ (k : ℝ) := by
            apply Real.rpow_lt_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hxk_lt hk_pos
          rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div, inv_mul_cancel₀ (ne_of_gt hk_pos),
              Real.rpow_one, Real.rpow_natCast] at h2
          exact h2
        have hrel := hx_rel k hk_ge
        have hm_pow_pos : (0 : ℝ) < (m : ℝ) ^ k := by positivity
        have hnat' : (n : ℕ) ^ k ≤ m ^ k * x k := by
          have h' : p.rel ((n ^ k : ℕ) : S) ((m ^ k * x k : ℕ) : S) := by
            simp only [Nat.cast_pow, Nat.cast_mul] at hrel ⊢
            convert hrel using 2
          exact (p.nat_compat (n ^ k) (m ^ k * x k)).mpr h'
        have hbound : r ^ k ≤ (x k : ℝ) := by
          calc r ^ k = ((n : ℝ) / m) ^ k := by rfl
            _ = (n : ℝ) ^ k / (m : ℝ) ^ k := by rw [div_pow]
            _ ≤ (x k : ℝ) := by
                rw [div_le_iff₀ hm_pow_pos]
                calc (n : ℝ) ^ k = ((n ^ k : ℕ) : ℝ) := by push_cast; ring
                  _ ≤ ((m ^ k * x k : ℕ) : ℝ) := by exact mod_cast hnat'
                  _ = (x k : ℝ) * (m : ℝ) ^ k := by push_cast; ring
        linarith
  add_mono := by
    intro a b s hab
    obtain ⟨x, hx_rel, hx_lim⟩ := hab
    -- First prove x n ≥ 1 for n ≥ 1 (from sInf = 1)
    have hx_ge1 : ∀ n, n ≥ 1 → x n ≥ 1 := by
      intro n hn
      by_contra h_neg
      push_neg at h_neg
      -- x n < 1 for ℕ means x n = 0
      have hxn0 : x n = 0 := by omega
      -- x n = 0 means (x n : ℝ)^{1/n} = 0, so sInf ≤ 0 < 1, contradiction
      have hn_pos : (1 : ℝ) / n ≠ 0 := by positivity
      have h0_mem : (0 : ℝ) ∈ ((fun m => (x m : ℝ) ^ (1 / (m : ℝ))) '' {m : ℕ | 1 ≤ m}) :=
        ⟨n, hn, by simp only [hxn0, Nat.cast_zero, Real.zero_rpow hn_pos]⟩
      have hbdd : BddBelow ((fun m => (x m : ℝ) ^ (1 / (m : ℝ))) '' {m : ℕ | 1 ≤ m}) := by
        use 0; intro c hc; obtain ⟨k, _, rfl⟩ := hc; positivity
      have hsInf_le : sInf ((fun m => (x m : ℝ) ^ (1 / (m : ℝ))) '' {m : ℕ | 1 ≤ m}) ≤ 0 :=
        csInf_le hbdd h0_mem
      linarith
    -- Use submultClosure for the witness (submultiplicative, same sInf, Fekete applies)
    let x' := submultClosure x
    have hx'_rel : ∀ n, n ≥ 1 → p.rel (a ^ n) (b ^ n * x' n) :=
      submultClosure_bound p a b x hx_rel
    have hx'_lim : sInf ((fun n => (x' n : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n}) = 1 :=
      submultClosure_sInf_eq_one_of x hx_ge1 hx_lim
    have hx'_ge1 : ∀ n, n ≥ 1 → x' n ≥ 1 := submultClosure_ge_one x hx_ge1
    -- Witness: y_n = max(1, x'_1, ..., x'_n) for n ≥ 1
    let y : ℕ → ℕ := fun n => if n = 0 then 1 else Finset.sup' (Finset.range (n + 1))
        (by simp only [Finset.nonempty_range_iff]; omega)
        (fun k => if k = 0 then 1 else x' k)
    refine ⟨y, ?_, ?_⟩
    · -- Bound: (a+s)^n ≤ (b+s)^n * y_n via binomial expansion
      intro n hn
      have hn_ne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
      let f : ℕ → ℕ := fun i => if i = 0 then 1 else x' i
      -- y_n ≥ 1
      have hy_ge_1 : 1 ≤ y n := by
        simp only [y, hn_ne, ↓reduceIte]
        have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        calc 1 = f 0 := by simp [f]
          _ ≤ _ := Finset.le_sup' f h0_mem
      -- x'_m ≤ y_n for all m ∈ [1, n]
      have hxm_le : ∀ m, 1 ≤ m → m ≤ n → x' m ≤ y n := by
        intro m hm_ge hm_le
        simp only [y, hn_ne, ↓reduceIte]
        have hm_mem : m ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        have hm_ne : m ≠ 0 := Nat.one_le_iff_ne_zero.mp hm_ge
        calc x' m = f m := by simp [f, hm_ne]
          _ ≤ _ := Finset.le_sup' f hm_mem
      -- Use binomial expansion and compare termwise
      rw [add_pow a s n, add_pow b s n]
      have hfactor : (Finset.range (n + 1)).sum (fun m => b ^ m * s ^ (n - m) * (n.choose m)) *
          (y n : S) = (Finset.range (n + 1)).sum
          (fun m => b ^ m * s ^ (n - m) * (n.choose m) * (y n : S)) := by rw [Finset.sum_mul]
      rw [hfactor]
      apply p.sum_rel
      intro m hm
      simp only [Finset.mem_range] at hm
      by_cases hm0 : m = 0
      · -- m = 0 case: s^n ≤ s^n * y_n since y_n ≥ 1
        subst hm0
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
        have hrel : p.rel (1 : S) (y n : S) := by
          rw [← Nat.cast_one]; exact (p.nat_compat 1 (y n)).mp hy_ge_1
        have h := p.mul_mono 1 (y n : S) (s ^ n) hrel
        simp only [one_mul] at h; rw [mul_comm] at h; exact h
      · -- m ≥ 1 case: a^m * stuff ≤ b^m * x'_m * stuff ≤ b^m * y_n * stuff
        have hm_ge : m ≥ 1 := Nat.one_le_iff_ne_zero.mpr hm0
        have hm_le : m ≤ n := by omega
        have ha_bound := hx'_rel m hm_ge
        have hxm := hxm_le m hm_ge hm_le
        have hxm_rel : p.rel (x' m : S) (y n : S) := (p.nat_compat (x' m) (y n)).mp hxm
        have h1 : p.rel (a ^ m * (s ^ (n - m) * (n.choose m)))
            (b ^ m * (x' m : S) * (s ^ (n - m) * (n.choose m))) :=
          p.mul_mono _ _ _ ha_bound
        have h2 : p.rel (b ^ m * (x' m : S) * (s ^ (n - m) * (n.choose m)))
                        (b ^ m * (y n : S) * (s ^ (n - m) * (n.choose m))) := by
          have := p.mul_mono (x' m : S) (y n : S) (b ^ m) hxm_rel
          rw [mul_comm (x' m : S) (b ^ m), mul_comm (y n : S) (b ^ m)] at this
          exact p.mul_mono _ _ _ this
        have htrans := p.trans _ _ _ h1 h2
        have eq1 : a ^ m * s ^ (n - m) * (n.choose m) =
            a ^ m * (s ^ (n - m) * (n.choose m)) := by ring
        have eq2 : b ^ m * s ^ (n - m) * (n.choose m) * (y n : S) =
                   b ^ m * (y n : S) * (s ^ (n - m) * (n.choose m)) := by ring
        rw [eq1, eq2]; exact htrans
    · -- sInf(y^{1/n}) = 1
      -- Strategy: sInf ≥ 1 since y_n ≥ 1, and sInf ≤ 1 by showing y_n^{1/n} → 1
      let f : ℕ → ℕ := fun i => if i = 0 then 1 else x' i
      apply le_antisymm
      · -- sInf ≤ 1: Use Tendsto to show values get arbitrarily close to 1
        -- Key: x' is submultiplicative, so Fekete's lemma gives lim = sInf = 1.
        -- The monotone envelope y_n of x' inherits convergence: y_n^{1/n} → 1.
        -- Key insight: x' is submultiplicative with sInf = 1, so by Fekete, x'^{1/n} → 1.
        -- The monotone envelope y_n = max{x'_k : k ≤ n} satisfies y^{1/n} → 1 as well.
        have htendsto : Filter.Tendsto (fun n : ℕ => (y n : ℝ) ^ (1 / (n : ℝ)))
            Filter.atTop (nhds 1) := by
          -- By Fekete, x' has Tendsto (x'^{1/n}) → 1 (since x' submultiplicative, sInf = 1)
          have hx'_submult := submultClosure_submult x
          have hx'_ge1_all : ∀ n, 1 ≤ (x' n : ℝ) := by
            intro n
            rcases Nat.eq_or_lt_of_le (Nat.zero_le n) with hn | hn
            · subst hn; simp only [x', submultClosure_zero, Nat.cast_one]; exact le_rfl
            · exact Nat.one_le_cast.mpr (hx'_ge1 n hn)
          have hx'_submult_cast : ∀ n m, (x' (n + m) : ℝ) ≤ (x' n : ℝ) * (x' m : ℝ) := by
            intro n m
            rcases Nat.eq_or_lt_of_le (Nat.zero_le n) with hn | hn
            · subst hn
              simp only [zero_add, x', submultClosure_zero, Nat.cast_one, one_mul]
              exact le_rfl
            · rcases Nat.eq_or_lt_of_le (Nat.zero_le m) with hm | hm
              · subst hm
                simp only [add_zero, x', submultClosure_zero, Nat.cast_one, mul_one]
                exact le_rfl
              · exact_mod_cast Nat.cast_le.mpr (hx'_submult n m hn hm)
          have hfekete := fekete_multiplicative hx'_ge1_all hx'_submult_cast
          rw [hx'_lim] at hfekete
          -- y is the monotone envelope of x'. Apply monotoneEnvelope_tendsto.
          -- Note: y n = monotoneEnvelope x' n by definition
          have hy_eq : ∀ n, y n = monotoneEnvelope x' n := by
            intro n
            simp only [y, monotoneEnvelope]
          simp_rw [hy_eq]
          exact monotoneEnvelope_tendsto x' hx'_ge1 hfekete
        have hbdd : BddBelow ((fun n => (y n : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n}) := by
          use 0; intro c hc; obtain ⟨n, _, rfl⟩ := hc
          apply Real.rpow_nonneg (Nat.cast_nonneg _)
        rw [csInf_le_iff hbdd ⟨_, ⟨1, Nat.le_refl 1, rfl⟩⟩]
        intro b hb
        by_contra h_neg
        push_neg at h_neg
        have heps : 0 < b - 1 := by linarith
        have := htendsto.eventually (Metric.ball_mem_nhds 1 heps)
        simp only [Real.dist_eq] at this
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp this
        set M := max N 1 with hM_def
        have hM_ge : M ≥ 1 := le_max_right _ _
        specialize hN M (le_max_left _ _)
        have hb_le : b ≤ (y M : ℝ) ^ (1 / (M : ℝ)) := hb ⟨M, hM_ge, rfl⟩
        have h_bound := abs_sub_lt_iff.mp hN
        linarith
      · -- sInf ≥ 1: Since y_n ≥ 1, we have y_n^{1/n} ≥ 1
        have hne : ((fun n => (y n : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n}).Nonempty :=
          ⟨_, ⟨1, Nat.le_refl 1, rfl⟩⟩
        apply le_csInf hne
        intro c hc
        obtain ⟨n, hn, rfl⟩ := hc
        have hn_ne : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
        have hy_ge : 1 ≤ y n := by
          simp only [y, hn_ne, ↓reduceIte]
          have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
          calc 1 = f 0 := by simp [f]
            _ ≤ _ := Finset.le_sup' f h0_mem
        apply Real.one_le_rpow (mod_cast hy_ge)
        positivity
  mul_mono := by
    intro a b s hab
    obtain ⟨x, hx_rel, hx_lim⟩ := hab
    refine ⟨x, ?_, hx_lim⟩
    intro n hn
    have h := hx_rel n hn
    have h1 : p.rel (a ^ n * s ^ n) (b ^ n * x n * s ^ n) := p.mul_mono _ _ (s ^ n) h
    have eq1 : a ^ n * s ^ n = (a * s) ^ n := (mul_pow a s n).symm
    have eq2 : b ^ n * (x n : S) * s ^ n = (b * s) ^ n * (x n : S) := by
      rw [mul_pow b s n]; ring
    rw [eq1, eq2] at h1
    exact h1
  archimedean := by
    intro a b hb
    obtain ⟨r, hr⟩ := p.archimedean a b hb
    exact ⟨r, AsympRel.of_le hr⟩

/-- Lemma str_props (iii): (≲)≲ = ≲.
    That is, the asymptotic preorder is idempotent.
    Proof uses diagonal argument following Strassen (1988):
    If a ≲≲ b, then a^{NM} ≤ b^{NM} * x_N^M * y_{N,M}.
    Choose M_N such that y_{N,M_N}^{1/M_N} ≤ 2.
    Then (x_N^{M_N} * y_{N,M_N})^{1/(NM_N)} = x_N^{1/N} * 2^{1/N} → 1. -/
theorem asymp_asymp_eq_asymp (p : StrassenPreorder S) :
    AsympRel (asympPreorder p) = AsympRel p := by
  ext a b
  constructor
  · intro h
    obtain ⟨x, hx_rel, hx_lim⟩ := h
    have hinner : ∀ N, N ≥ 1 → ∃ y : ℕ → ℕ,
        (∀ M, M ≥ 1 → p.rel (a ^ (N * M)) (b ^ (N * M) * x N ^ M * y M)) ∧
        sInf ((fun m => (y m : ℝ) ^ (1 / m : ℝ)) '' {m : ℕ | 1 ≤ m}) = 1 := by
      intro N hN
      have hr := hx_rel N hN
      obtain ⟨y, hy_rel, hy_lim⟩ := hr
      refine ⟨y, ?_, hy_lim⟩
      intro M hM
      have hyM := hy_rel M hM
      simp only [← pow_mul] at hyM ⊢
      have eq1 : (b ^ N * (x N : S)) ^ M = b ^ (N * M) * (x N : S) ^ M := by
        rw [mul_pow, pow_mul]
      rw [eq1] at hyM
      exact hyM
    by_cases hb : b = 0
    · subst hb
      use fun _ => 1
      constructor
      · intro n hn
        have haN := hx_rel n hn
        obtain ⟨z, hz_rel, _⟩ := haN
        have h1 := hz_rel 1 (le_refl 1)
        have hn' : n ≠ 0 := Nat.one_le_iff_ne_zero.mp hn
        simp only [pow_one, zero_pow hn', zero_mul] at h1
        simp only [Nat.cast_one, mul_one, zero_pow hn']
        exact h1
      · have himg : (fun n : ℕ => ((1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n} = {1} := by
          ext x
          simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨n, _, rfl⟩
            simp only [Nat.cast_one, Real.one_rpow]
          · intro hx
            exact ⟨1, Nat.le_refl 1, by simp [hx]⟩
        rw [himg]
        exact csInf_singleton 1
    · obtain ⟨C, hC⟩ := p.archimedean a b hb
      -- Following tex proof: use diagonal argument.
      -- For each N ≥ 1, find M_N such that (y_N)_{M_N}^{1/M_N} ≤ 2.
      -- Then z at index N*M_N = x_N^{M_N} * y_{N,M_N} has z^{1/(N*M_N)} → 1.

      -- Step 1: For each N ≥ 1, find M_N with (y_N)_M^{1/M} ≤ 2
      have hM_exists : ∀ N (hN : N ≥ 1), ∃ M, M ≥ 1 ∧
          ((hinner N hN).choose M : ℝ) ^ (1 / (M : ℝ)) ≤ 2 := by
        intro N hN
        let y := (hinner N hN).choose
        have hy_lim := (hinner N hN).choose_spec.2
        -- sInf = 1 < 2, so ∃ M ≥ 1 with y_M^{1/M} < 2
        -- Use: sInf + 1 = 2, and Real.lt_sInf_add_pos gives element < sInf + 1
        have hbdd : BddBelow ((fun m => (y m : ℝ) ^ (1 / (m : ℝ))) '' {m : ℕ | 1 ≤ m}) := by
          use 0; intro c hc; obtain ⟨k, _, rfl⟩ := hc; positivity
        have hne : ((fun m => (y m : ℝ) ^ (1 / (m : ℝ))) '' {m : ℕ | 1 ≤ m}).Nonempty :=
          ⟨(y 1 : ℝ) ^ (1 / (1 : ℝ)), ⟨1, Nat.le_refl 1, by simp⟩⟩
        have hex := Real.lt_sInf_add_pos hne (by norm_num : (0 : ℝ) < 1)
        -- hex : ∃ a ∈ set, a < sInf set + 1. Since sInf = 1, this gives a < 2.
        obtain ⟨v, hv_mem, hv_lt⟩ := hex
        obtain ⟨M, hM_ge1, hM_eq⟩ := hv_mem
        refine ⟨M, hM_ge1, ?_⟩
        -- Goal: (y M)^(1/M) ≤ 2. We have hM_eq: (y M)^(1/M) = v and v < 2.
        rw [hy_lim] at hv_lt
        have hv_lt2 : v < 2 := by linarith
        calc ((hinner N hN).choose M : ℝ) ^ (1 / (M : ℝ))
            = (y M : ℝ) ^ (1 / (M : ℝ)) := by rfl
          _ = v := hM_eq
          _ ≤ 2 := le_of_lt hv_lt2

      -- Step 2: Define M_N for each N
      let M_of : ∀ N, N ≥ 1 → ℕ := fun N hN => (hM_exists N hN).choose
      have hM_ge1 : ∀ N hN, M_of N hN ≥ 1 := fun N hN => (hM_exists N hN).choose_spec.1
      have hM_bound : ∀ N hN,
          ((hinner N hN).choose (M_of N hN) : ℝ) ^ (1 / ((M_of N hN) : ℝ)) ≤ 2 :=
        fun N hN => (hM_exists N hN).choose_spec.2

      -- Step 3: Define the witness using the DIAGONAL: at index N*M_N, use
      -- x_N^{M_N} * y_{N,M_N}. For non-diagonal indices, use the factorization k = k*1.
      -- Key insight: witness only needs sInf = 1, not that every z_k^{1/k} → 1.
      -- The diagonal indices provide sInf ≤ 1, and z_k ≥ 1 gives sInf ≥ 1.

      -- Define z using the MINIMUM over factorizations.
      -- For each k ≥ 1, z_k = min { x_n^m * y_{n,m} | n*m = k, n ≥ 1, m ≥ 1 }
      -- This ensures:
      -- 1. The bound holds: min is attained at some factorization
      -- 2. sInf = 1: at diagonal k = N*M_N, z_k ≤ diagonal value, diagonal → 1

      -- Helper: compute the value at a factorization (n, m) where n divides k and m = k/n
      let factorVal : (k : ℕ) → (n : ℕ) → (hn : n ∈ k.divisors) → ℕ := fun k n hn =>
        let m := k / n
        -- n ∈ k.divisors means n ∣ k and k ≠ 0, so n ≥ 1
        have hdiv : n ∣ k ∧ k ≠ 0 := Nat.mem_divisors.mp hn
        have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr
          (fun h => hdiv.2 (Nat.eq_zero_of_zero_dvd (h ▸ hdiv.1)))
        x n ^ m * (hinner n hn1).choose m

      -- The witness z using Finset.min' over all factorizations
      let z : ℕ → ℕ := fun k =>
        if hk : k ≥ 1 then
          -- k.divisors is nonempty since k ≥ 1 (it contains 1 and k)
          have hne : k.divisors.Nonempty := Nat.nonempty_divisors.mpr (Nat.one_le_iff_ne_zero.mp hk)
          -- Use attach to carry membership proofs, then image to get values
          let valsAttach := k.divisors.attach.image (fun ⟨n, hn⟩ => factorVal k n hn)
          have hne' : valsAttach.Nonempty := by
            rw [Finset.image_nonempty, Finset.attach_nonempty_iff]
            exact hne
          valsAttach.min' hne'
        else 1

      use z
      constructor
      · -- Prove the bound: a^n ≤ b^n * z_n
        -- z_n is the min over factorizations (d, n/d) of x_d^(n/d) * y_{d, n/d}
        -- The min is attained at some factorization, and that factorization satisfies the bound
        intro n hn
        simp only [z, hn, dite_true]

        have hne : n.divisors.Nonempty := Nat.nonempty_divisors.mpr (Nat.one_le_iff_ne_zero.mp hn)
        let valsAttach := n.divisors.attach.image (fun ⟨d, hd⟩ => factorVal n d hd)
        have hne' : valsAttach.Nonempty := by
          rw [Finset.image_nonempty, Finset.attach_nonempty_iff]
          exact hne

        -- The min is achieved at some element
        have hmin_mem : valsAttach.min' hne' ∈ valsAttach := Finset.min'_mem _ hne'
        rw [Finset.mem_image] at hmin_mem
        obtain ⟨⟨d, hd_mem⟩, _, hmin_eq⟩ := hmin_mem

        -- Get the bound from inner witness at index d
        have hdiv : d ∣ n ∧ n ≠ 0 := Nat.mem_divisors.mp hd_mem
        have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr
          (fun h => hdiv.2 (Nat.eq_zero_of_zero_dvd (h ▸ hdiv.1)))
        have hd_pos : 0 < d := Nat.one_le_iff_ne_zero.mp hd1 |> Nat.pos_of_ne_zero
        let m := n / d
        have hm1 : 1 ≤ m := Nat.one_le_div_iff hd_pos |>.mpr
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hdiv.2) hdiv.1)
        have hnm : d * m = n := Nat.mul_div_cancel' hdiv.1

        -- Inner witness y at index d gives: p.rel (a^(d*m)) (b^(d*m) * x d ^ m * y_d m)
        have hy := (hinner d hd1).choose_spec
        have hy_rel := hy.1 m hm1

        -- factorVal n d hd_mem = x d ^ m * y_d m
        have hfv : (⟨d, hd_mem⟩ : n.divisors).1 = d := rfl
        simp only [] at hmin_eq
        -- Rewrite using d * m = n
        have hpow_a : a ^ n = a ^ (d * m) := by rw [← hnm]
        have hpow_b : b ^ n = b ^ (d * m) := by rw [← hnm]

        have hfv2 : factorVal n d hd_mem = x d ^ m * (hinner d hd1).choose m := by
          simp only [factorVal, m]

        rw [← hmin_eq, hfv2]
        have hcast : (b ^ n : S) * ((x d ^ m * (hinner d hd1).choose m : ℕ) : S) =
                     b ^ (d * m) * (x d : S) ^ m * ((hinner d hd1).choose m : S) := by
          rw [← hnm]; simp only [Nat.cast_mul, Nat.cast_pow]; ring
        rw [hpow_a, hcast]
        exact hy_rel

      · -- Prove sInf(z^{1/k}) = 1 using the diagonal argument from Strassen (tex lines 577-589).
        -- PROOF OUTLINE:
        -- Lower bound (sInf ≥ 1): z_k ≥ 1 for all k, so z_k^{1/k} ≥ 1
        -- Upper bound (sInf ≤ 1): At diagonal k = N*M_N:
        --   z_k ≤ x_N^{M_N} * y_{N,M_N}, so
        --   z_k^{1/k} ≤ x_N^{1/N} * (y_{N,M_N}^{1/M_N})^{1/N} ≤ x_N^{1/N} * 2^{1/N} → 1
        --
        -- Technical steps (each uses standard analysis):
        -- 1. sInf(x^{1/n}) = 1 implies ∃ N₁ with x_{N₁}^{1/N₁} < 1 + ε/2
        -- 2. sInf(2^{1/n}) = 1 implies ∃ N₂ with 2^{1/N₂} < 1 + ε/2
        -- 3. At k = N*M where N = max(N₁, N₂): z_k^{1/k} < (1+ε/2)² < 1+ε
        -- 4. z_k ≥ 1 follows from x_d, y_{d,m} ≥ 1 (each has sInf = 1 ≥ 1)
        apply le_antisymm

        -- Upper bound (sInf ≤ 1):
        · apply le_of_forall_pos_lt_add
          intro ε hε
          -- From hx_lim (sInf = 1), find N₁ with x_{N₁}^{1/N₁} < 1 + ε/4
          have hx_set_ne : ((fun n => (x n : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n}).Nonempty :=
            ⟨(x 1 : ℝ) ^ 1, 1, Nat.le_refl 1, by simp⟩
          have hex := Real.lt_sInf_add_pos hx_set_ne (by linarith : (0 : ℝ) < ε / 4)
          rw [hx_lim] at hex
          obtain ⟨v, ⟨N₁, hN₁_ge1, hN₁_eq⟩, hv_lt⟩ := hex
          -- v = x_{N₁}^{1/N₁} < 1 + ε/4

          -- APPROACH: Split on ε to use appropriate bounds.
          -- For ε ≥ 2: use M_of (with y^{1/M} ≤ 2), bound (1+ε/4)*2 ≤ 1+ε
          -- For ε < 2: use M from ε/4 sInf (with y^{1/M} < 1+ε/4), bound (1+ε/4)² < 1+ε

          -- Use N = N₁ from the ε/4 bound (always works)
          let N := N₁
          have hN_ge1 : N ≥ 1 := hN₁_ge1

          -- x_N^{1/N} < 1 + ε/4
          have hx_N_bound : (x N : ℝ) ^ (1 / (N : ℝ)) < 1 + ε / 4 := by
            have : (x N : ℝ) ^ (1 / (N : ℝ)) = v := hN₁_eq
            rw [this]; exact hv_lt

          have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
              (Nat.one_le_iff_ne_zero.mp hN_ge1))

          -- Common helper: y witness set is nonempty
          have hy_set_ne : ((fun m => ((hinner N hN_ge1).choose m : ℝ) ^ (1 / (m : ℝ))) ''
              {m : ℕ | 1 ≤ m}).Nonempty :=
            ⟨((hinner N hN_ge1).choose 1 : ℝ) ^ 1, 1, Nat.le_refl 1, by simp⟩
          have hy_lim : sInf ((fun m => ((hinner N hN_ge1).choose m : ℝ) ^ (1 / (m : ℝ))) ''
              {m : ℕ | 1 ≤ m}) = 1 := (hinner N hN_ge1).choose_spec.2

          -- x_N ≥ 1 (from sInf = 1)
          have hx_ge1 : x N ≥ 1 := by
            by_contra hc; push_neg at hc
            have hxn0 : x N = 0 := Nat.lt_one_iff.mp hc
            have hmem' : (x N : ℝ) ^ (1 / (N : ℝ)) ∈
                (fun j => (x j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j} := ⟨N, hN_ge1, rfl⟩
            have hbdd' : BddBelow ((fun j => (x j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j}) := by
              use 0; intro c hc'; obtain ⟨m, _, rfl⟩ := hc'; positivity
            have hge := csInf_le hbdd' hmem'
            rw [hx_lim] at hge
            have h1_div_ne : 1 / (N : ℝ) ≠ 0 := one_div_ne_zero (ne_of_gt hN_pos)
            have h0_rpow : (0 : ℝ) ^ (1 / (N : ℝ)) = 0 := Real.zero_rpow h1_div_ne
            simp only [hxn0, Nat.cast_zero, h0_rpow] at hge
            linarith

          have hx_pos : (0 : ℝ) < x N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
              (Nat.one_le_iff_ne_zero.mp hx_ge1))

          -- Split on ε to choose appropriate M
          by_cases hε2 : ε ≥ 2
          · -- Case ε ≥ 2: Use M_of with y^{1/M} ≤ 2
            let M := M_of N hN_ge1
            have hM1 : M ≥ 1 := hM_ge1 N hN_ge1
            have hy_M_le2 : ((hinner N hN_ge1).choose M : ℝ) ^ (1 / (M : ℝ)) ≤ 2 :=
              hM_bound N hN_ge1

            let k := N * M
            have hk_ge1 : k ≥ 1 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
                (Nat.one_le_iff_ne_zero.mp hN_ge1) (Nat.one_le_iff_ne_zero.mp hM1))

            have hmem : (z k : ℝ) ^ (1 / (k : ℝ)) ∈
                (fun j => (z j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j} := ⟨k, hk_ge1, rfl⟩
            have hbdd : BddBelow ((fun j => (z j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j}) := by
              use 0; intro c hc; obtain ⟨m, _, rfl⟩ := hc; positivity

            have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
                (Nat.one_le_iff_ne_zero.mp hM1))
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
                (Nat.one_le_iff_ne_zero.mp hk_ge1))

            -- z_k ≤ x_N^M * y_{N,M}
            have hz_le : z k ≤ x N ^ M * (hinner N hN_ge1).choose M := by
              have hdiv : N ∣ k ∧ k ≠ 0 := ⟨⟨M, rfl⟩, Nat.mul_ne_zero
                  (Nat.one_le_iff_ne_zero.mp hN_ge1) (Nat.one_le_iff_ne_zero.mp hM1)⟩
              have hN_mem : N ∈ k.divisors := Nat.mem_divisors.mpr hdiv
              have hm_eq : k / N = M := Nat.mul_div_cancel_left M
                  (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN_ge1))
              simp only [z, dif_pos hk_ge1]
              apply Finset.min'_le
              simp only [Finset.mem_image]
              use ⟨N, hN_mem⟩
              constructor
              · exact Finset.mem_attach _ _
              · simp only [factorVal, hm_eq]

            -- z_k^{1/k} ≤ x_N^{1/N} * (y^{1/M})^{1/N}
            -- Use abbreviation for the long witness expression
            set y_N_M := (hinner N hN_ge1).choose M with hy_def
            have hz_rpow_le : (z k : ℝ) ^ (1 / (k : ℝ)) ≤
                (x N : ℝ) ^ (1 / (N : ℝ)) *
                  ((y_N_M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ)) := by
              have hcast : ((x N ^ M * y_N_M : ℕ) : ℝ) =
                  (x N : ℝ) ^ M * (y_N_M : ℝ) := by
                simp [Nat.cast_mul, Nat.cast_pow]
              calc (z k : ℝ) ^ (1 / (k : ℝ))
                  ≤ ((x N ^ M * y_N_M : ℕ) : ℝ) ^ (1 / (k : ℝ)) := by
                      apply Real.rpow_le_rpow (Nat.cast_nonneg _)
                        (Nat.cast_le.mpr hz_le)
                      exact div_nonneg (by norm_num) (le_of_lt hk_pos)
                _ = ((x N : ℝ) ^ M * (y_N_M : ℝ)) ^ (1 / (k : ℝ)) := by
                    rw [hcast]
                _ = (x N : ℝ) ^ ((M : ℝ) / (k : ℝ)) *
                    (y_N_M : ℝ) ^ (1 / (k : ℝ)) := by
                    rw [Real.mul_rpow (pow_nonneg (Nat.cast_nonneg _) _)
                      (Nat.cast_nonneg _)]
                    congr 1
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
                    ring_nf
                _ = (x N : ℝ) ^ (1 / (N : ℝ)) * (y_N_M : ℝ) ^ (1 / (k : ℝ)) := by
                    congr 1
                    have hk_eq : (k : ℝ) = (N : ℝ) * (M : ℝ) := by
                      simp [k, Nat.cast_mul]
                    rw [hk_eq]; field_simp
                _ = (x N : ℝ) ^ (1 / (N : ℝ)) *
                    ((y_N_M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ)) := by
                    congr 1; rw [← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1
                    have hk_eq : (k : ℝ) = (N : ℝ) * (M : ℝ) := by
                      simp [k, Nat.cast_mul]
                    rw [hk_eq]; field_simp

            -- (y^{1/M})^{1/N} ≤ 2 since y^{1/M} ≤ 2 and N ≥ 1
            have hy_rpow_le2 :
                ((y_N_M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ)) ≤ 2 := by
              have hN_ge1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
              have hexp_le1 : 1 / (N : ℝ) ≤ 1 := by
                rw [div_le_one hN_pos]; exact hN_ge1_real
              have hbase_ge1 : (1 : ℝ) ≤ (y_N_M : ℝ) ^ (1 / (M : ℝ)) := by
                have hmem' : (y_N_M : ℝ) ^ (1 / (M : ℝ)) ∈
                    (fun m => ((hinner N hN_ge1).choose m : ℝ) ^
                      (1 / (m : ℝ))) '' {m : ℕ | 1 ≤ m} :=
                  ⟨M, hM1, rfl⟩
                have hbdd' : BddBelow ((fun m =>
                    ((hinner N hN_ge1).choose m : ℝ) ^
                      (1 / (m : ℝ))) '' {m : ℕ | 1 ≤ m}) := by
                  use 0; intro c hc'; obtain ⟨m, _, rfl⟩ := hc'; positivity
                have hge := csInf_le hbdd' hmem'
                rw [hy_lim] at hge; linarith
              calc (((hinner N hN_ge1).choose M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ))
                  ≤ (((hinner N hN_ge1).choose M : ℝ) ^ (1 / (M : ℝ))) ^ (1 : ℝ) := by
                    apply Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le1
                _ = ((hinner N hN_ge1).choose M : ℝ) ^ (1 / (M : ℝ)) := Real.rpow_one _
                _ ≤ 2 := hy_M_le2

            calc sInf _ ≤ (z k : ℝ) ^ (1 / (k : ℝ)) := csInf_le hbdd hmem
              _ ≤ (x N : ℝ) ^ (1 / (N : ℝ)) *
                  (((hinner N hN_ge1).choose M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ)) := hz_rpow_le
              _ ≤ (x N : ℝ) ^ (1 / (N : ℝ)) * 2 := by
                  apply mul_le_mul_of_nonneg_left hy_rpow_le2
                  exact le_of_lt (Real.rpow_pos_of_pos hx_pos _)
              _ < (1 + ε / 4) * 2 := by
                  apply mul_lt_mul_of_pos_right hx_N_bound (by norm_num : (0:ℝ) < 2)
              _ ≤ 1 + ε := by linarith  -- (1+ε/4)*2 = 2+ε/2 ≤ 1+ε iff ε ≥ 2

          · -- Case ε < 2: Use M from ε/4 sInf bound with y^{1/M} < 1+ε/4
            push_neg at hε2
            have hy_ex := Real.lt_sInf_add_pos hy_set_ne (by linarith : (0 : ℝ) < ε / 4)
            rw [hy_lim] at hy_ex
            obtain ⟨_, ⟨M, hM_ge1, hM_eq⟩, hM_lt⟩ := hy_ex

            have hM1 : M ≥ 1 := hM_ge1
            have hy_M_bound : ((hinner N hN_ge1).choose M : ℝ) ^ (1 / (M : ℝ)) < 1 + ε / 4 := by
              simp only [] at hM_eq; rw [hM_eq]; exact hM_lt
            let k := N * M
            have hk_ge1 : k ≥ 1 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero
                (Nat.one_le_iff_ne_zero.mp hN_ge1) (Nat.one_le_iff_ne_zero.mp hM1))

            have hmem : (z k : ℝ) ^ (1 / (k : ℝ)) ∈
                (fun j => (z j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j} := ⟨k, hk_ge1, rfl⟩
            have hbdd : BddBelow ((fun j => (z j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j}) := by
              use 0; intro c hc; obtain ⟨m, _, rfl⟩ := hc; positivity

            have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
                (Nat.one_le_iff_ne_zero.mp hM1))
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
                (Nat.one_le_iff_ne_zero.mp hk_ge1))

            -- z_k ≤ x_N^M * y_{N,M}
            have hz_le : z k ≤ x N ^ M * (hinner N hN_ge1).choose M := by
              have hdiv : N ∣ k ∧ k ≠ 0 := ⟨⟨M, rfl⟩, Nat.mul_ne_zero
                  (Nat.one_le_iff_ne_zero.mp hN_ge1) (Nat.one_le_iff_ne_zero.mp hM1)⟩
              have hN_mem : N ∈ k.divisors := Nat.mem_divisors.mpr hdiv
              have hm_eq : k / N = M := Nat.mul_div_cancel_left M
                  (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hN_ge1))
              simp only [z, dif_pos hk_ge1]
              apply Finset.min'_le
              simp only [Finset.mem_image]
              use ⟨N, hN_mem⟩
              constructor
              · exact Finset.mem_attach _ _
              · simp only [factorVal, hm_eq]

            -- z_k^{1/k} ≤ x_N^{1/N} * (y^{1/M})^{1/N}
            -- Use abbreviation for the long witness expression
            set y_N_M := (hinner N hN_ge1).choose M with hy_def
            have hz_rpow_le : (z k : ℝ) ^ (1 / (k : ℝ)) ≤
                (x N : ℝ) ^ (1 / (N : ℝ)) *
                  ((y_N_M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ)) := by
              have hcast : ((x N ^ M * y_N_M : ℕ) : ℝ) =
                  (x N : ℝ) ^ M * (y_N_M : ℝ) := by
                simp [Nat.cast_mul, Nat.cast_pow]
              calc (z k : ℝ) ^ (1 / (k : ℝ))
                  ≤ ((x N ^ M * y_N_M : ℕ) : ℝ) ^ (1 / (k : ℝ)) := by
                      apply Real.rpow_le_rpow (Nat.cast_nonneg _)
                        (Nat.cast_le.mpr hz_le)
                      exact div_nonneg (by norm_num) (le_of_lt hk_pos)
                _ = ((x N : ℝ) ^ M * (y_N_M : ℝ)) ^ (1 / (k : ℝ)) := by
                    rw [hcast]
                _ = (x N : ℝ) ^ ((M : ℝ) / (k : ℝ)) *
                    (y_N_M : ℝ) ^ (1 / (k : ℝ)) := by
                    rw [Real.mul_rpow (pow_nonneg (Nat.cast_nonneg _) _)
                      (Nat.cast_nonneg _)]
                    congr 1
                    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
                    ring_nf
                _ = (x N : ℝ) ^ (1 / (N : ℝ)) * (y_N_M : ℝ) ^ (1 / (k : ℝ)) := by
                    congr 1
                    have hk_eq : (k : ℝ) = (N : ℝ) * (M : ℝ) := by
                      simp [k, Nat.cast_mul]
                    rw [hk_eq]; field_simp
                _ = (x N : ℝ) ^ (1 / (N : ℝ)) *
                    ((y_N_M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ)) := by
                    congr 1; rw [← Real.rpow_mul (Nat.cast_nonneg _)]; congr 1
                    have hk_eq : (k : ℝ) = (N : ℝ) * (M : ℝ) := by
                      simp [k, Nat.cast_mul]
                    rw [hk_eq]; field_simp

            -- (y^{1/M})^{1/N} < (1+ε/4)^{1/N} ≤ 1+ε/4
            have hy_final : ((y_N_M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ)) <
                (1 + ε / 4) ^ (1 / (N : ℝ)) := by
              apply Real.rpow_lt_rpow (by positivity) hy_M_bound
              exact div_pos (by norm_num : (0 : ℝ) < 1) hN_pos

            have hexp_bound : (1 + ε / 4) ^ (1 / (N : ℝ)) ≤ 1 + ε / 4 := by
              have hN_ge1_real : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_ge1
              have hexp_le1 : 1 / (N : ℝ) ≤ 1 := by rw [div_le_one hN_pos]; exact hN_ge1_real
              have hbase_ge1 : (1 : ℝ) ≤ 1 + ε / 4 := by linarith
              calc (1 + ε / 4) ^ (1 / (N : ℝ)) ≤ (1 + ε / 4) ^ (1 : ℝ) := by
                      apply Real.rpow_le_rpow_of_exponent_le hbase_ge1 hexp_le1
                _ = 1 + ε / 4 := Real.rpow_one _

            -- (1+ε/4)² < 1+ε since ε < 8
            have hsq_bound : (1 + ε / 4) * (1 + ε / 4) < 1 + ε := by
              have h1 : (1 + ε / 4) * (1 + ε / 4) = 1 + ε / 2 + (ε / 4) ^ 2 := by ring
              have h3 : (ε / 4) ^ 2 < ε / 2 := by
                have hε4 : ε / 4 < 2 := by linarith
                have hε4_pos : 0 < ε / 4 := by linarith
                calc (ε / 4) ^ 2 = (ε / 4) * (ε / 4) := sq _
                  _ < (ε / 4) * 2 := by apply mul_lt_mul_of_pos_left hε4 hε4_pos
                  _ = ε / 2 := by ring
              linarith

            calc sInf _ ≤ (z k : ℝ) ^ (1 / (k : ℝ)) := csInf_le hbdd hmem
              _ ≤ (x N : ℝ) ^ (1 / (N : ℝ)) *
                  (((hinner N hN_ge1).choose M : ℝ) ^ (1 / (M : ℝ))) ^ (1 / (N : ℝ)) := hz_rpow_le
              _ < (x N : ℝ) ^ (1 / (N : ℝ)) * (1 + ε / 4) := by
                  apply mul_lt_mul_of_pos_left (lt_of_lt_of_le hy_final hexp_bound)
                  exact Real.rpow_pos_of_pos hx_pos _
              _ < (1 + ε / 4) * (1 + ε / 4) := by
                  apply mul_lt_mul_of_pos_right hx_N_bound (by linarith)
              _ < 1 + ε := hsq_bound

        -- Lower bound (1 ≤ sInf):
        -- z_k ≥ 1 for all k ≥ 1, so z_k^{1/k} ≥ 1.
        · have hne : ((fun j => (z j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j}).Nonempty :=
            ⟨(z 1 : ℝ) ^ 1, 1, Nat.le_refl 1, by simp⟩
          apply le_csInf hne
          intro v hv
          obtain ⟨k, hk, rfl⟩ := hv
          have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
              (Nat.one_le_iff_ne_zero.mp hk))
          -- Need z k ≥ 1
          -- First establish x_n ≥ 1 for n ≥ 1 (from sInf = 1)
          have hx_ge1 : ∀ n, n ≥ 1 → x n ≥ 1 := by
            intro n hn
            by_contra hc; push_neg at hc
            have hxn0 : x n = 0 := Nat.lt_one_iff.mp hc
            have hmem : (x n : ℝ) ^ (1 / (n : ℝ)) ∈
                (fun j => (x j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j} := ⟨n, hn, rfl⟩
            have hbdd : BddBelow ((fun j => (x j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j}) := by
              use 0; intro c hc'; obtain ⟨m, _, rfl⟩ := hc'; positivity
            have hge := csInf_le hbdd hmem
            rw [hx_lim] at hge
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
                (Nat.one_le_iff_ne_zero.mp hn))
            have h1_div_ne : 1 / (n : ℝ) ≠ 0 := one_div_ne_zero (ne_of_gt hn_pos)
            have h0_rpow : (0 : ℝ) ^ (1 / (n : ℝ)) = 0 := Real.zero_rpow h1_div_ne
            simp only [hxn0, Nat.cast_zero, h0_rpow] at hge
            linarith

          -- Similarly, y_{d,m} ≥ 1 for m ≥ 1 (from each inner sInf = 1)
          have hy_ge1 : ∀ d (hd1 : d ≥ 1) m, m ≥ 1 → (hinner d hd1).choose m ≥ 1 := by
            intro d hd1 m hm
            let y := (hinner d hd1).choose
            have hy_lim := (hinner d hd1).choose_spec.2
            by_contra hc; push_neg at hc
            have hym0 : y m = 0 := Nat.lt_one_iff.mp hc
            have hmem : (y m : ℝ) ^ (1 / (m : ℝ)) ∈
                (fun j => (y j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j} := ⟨m, hm, rfl⟩
            have hbdd : BddBelow ((fun j => (y j : ℝ) ^ (1 / (j : ℝ))) '' {j : ℕ | 1 ≤ j}) := by
              use 0; intro c hc'; obtain ⟨j, _, rfl⟩ := hc'; positivity
            have hge := csInf_le hbdd hmem
            rw [hy_lim] at hge
            have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
                (Nat.one_le_iff_ne_zero.mp hm))
            have h1_div_ne : 1 / (m : ℝ) ≠ 0 := one_div_ne_zero (ne_of_gt hm_pos)
            have h0_rpow : (0 : ℝ) ^ (1 / (m : ℝ)) = 0 := Real.zero_rpow h1_div_ne
            simp only [hym0, Nat.cast_zero, h0_rpow] at hge
            linarith

          have hz_ge1 : z k ≥ 1 := by
            -- z k = min' over factorizations of x_d^m * y_{d,m}
            -- Each product ≥ 1, so min ≥ 1
            have hk1 : k ≥ 1 := hk
            simp only [z, hk1, dite_true]
            have hne : k.divisors.Nonempty := Nat.nonempty_divisors.mpr
                (Nat.one_le_iff_ne_zero.mp hk1)
            let valsAttach := k.divisors.attach.image (fun ⟨d, hd⟩ => factorVal k d hd)
            have hne' : valsAttach.Nonempty := by
              rw [Finset.image_nonempty, Finset.attach_nonempty_iff]; exact hne
            -- Every element in valsAttach is ≥ 1
            have hall_ge1 : ∀ v ∈ valsAttach, v ≥ 1 := by
              intro v hv
              rw [Finset.mem_image] at hv
              obtain ⟨⟨d, hd_mem⟩, _, rfl⟩ := hv
              -- factorVal k d hd_mem = x d ^ m * (hinner d hd1).choose m
              simp only [factorVal]
              have hdiv : d ∣ k ∧ k ≠ 0 := Nat.mem_divisors.mp hd_mem
              have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr
                  (fun h => hdiv.2 (Nat.eq_zero_of_zero_dvd (h ▸ hdiv.1)))
              let m := k / d
              have hm1 : 1 ≤ m := by
                have hd_pos : 0 < d := Nat.one_le_iff_ne_zero.mp hd1 |> Nat.pos_of_ne_zero
                exact Nat.one_le_div_iff hd_pos |>.mpr
                    (Nat.le_of_dvd (Nat.pos_of_ne_zero hdiv.2) hdiv.1)
              have hxd : x d ≥ 1 := hx_ge1 d hd1
              have hym : (hinner d hd1).choose m ≥ 1 := hy_ge1 d hd1 m hm1
              calc x d ^ m * (hinner d hd1).choose m
                  ≥ 1 ^ m * 1 := Nat.mul_le_mul (Nat.pow_le_pow_left hxd m) hym
                _ = 1 := by simp
            exact Finset.le_min' valsAttach hne' 1 hall_ge1
          calc 1 = 1 ^ (1 / (k : ℝ)) := by simp
            _ ≤ (z k : ℝ) ^ (1 / (k : ℝ)) := by
                apply Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
                · exact Nat.one_le_cast.mpr hz_ge1
                · exact div_nonneg (by norm_num) (le_of_lt hk_pos)
  · intro h; exact AsympRel.of_le h

/-- Lemma str_props (iv): If ∀n ∈ ℕ, na ≤ na' + s, then a ≲ a'.

    Proof from Strassen (tex file):
    1. Assume a' ≠ 0. Find k with s ≤ k·a' (archimedean).
    2. Substitute m = k·n in the original bound:
       (kn)·a ≤ (kn)·a' + s ≤ (kn)·a' + k·a' = k·(n+1)·a'.
       This is: (n·a)·k ≤ ((n+1)·a')·k.
    3. Apply asymp_of_mul_cancel (ii) with b = k to get: n·a ≲ (n+1)·a'.
    4. By induction using transitivity of ≲:
       a^N ≲ a^{N-1}·a'·2 ≲ ... ≲ (a')^N·(N+1).
    5. Since (N+1)^{1/N} → 1, we get a ≲≲ a' (double asymptotic).
    6. Apply asymp_asymp_eq_asymp (iii) to collapse to a ≲ a'. -/
theorem StrassenPreorder.asymp_of_bounded_diff (p : StrassenPreorder S)
    {a a' : S} (s : S) (ha' : a' ≠ 0) (h : ∀ n : ℕ, p.rel (n • a) (n • a' + s)) :
    AsympRel p a a' := by
  -- Following tex proof of str_props (iv): "We may assume a_1 ≠ 0"
  obtain ⟨k, hk⟩ := p.archimedean s a' ha'
  -- Step 1: Substitute m = k·n in the original bound to get (n·a)·k ≤ ((n+1)·a')·k
  -- From h applied to m = k·n: (k·n)·a ≤ (k·n)·a' + s ≤ (k·n)·a' + k·a' = k·(n+1)·a'
  have hlinear : ∀ n : ℕ, p.rel ((n • a) * k) (((n + 1) • a') * k) := by
      intro n
      -- Apply h with m = k * n
      have h1 := h (k * n)
      -- h1 : (k*n)•a ≤ (k*n)•a' + s
      -- Since s ≤ k*a', we have (k*n)•a' + s ≤ (k*n)•a' + k*a' = (k*n + k)•a' = k*(n+1)•a'
      have h2 : p.rel ((k * n) • a' + s) ((k * n) • a' + k * a') := by
        have hks : p.rel s (k * a') := hk
        have := p.add_mono s (k * a') ((k * n) • a') hks
        simp only [add_comm ((k * n) • a')] at this ⊢
        exact this
      have h3 : (k * n) • a' + k * a' = (k * (n + 1)) • a' := by
        rw [Nat.mul_add, Nat.mul_one, add_smul]
        simp only [nsmul_eq_mul, Nat.cast_mul]
      rw [h3] at h2
      have hbound : p.rel ((k * n) • a) ((k * (n + 1)) • a') := p.trans _ _ _ h1 h2
      -- Rewrite (k*n)•a = (n•a)·k and (k*(n+1))•a' = ((n+1)•a')·k
      have eq1 : (k * n) • a = (n • a) * k := by
        simp only [nsmul_eq_mul, Nat.cast_mul]; ring
      have eq2 : (k * (n + 1)) • a' = ((n + 1) • a') * k := by
        simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
      rw [eq1, eq2] at hbound
      exact hbound
  -- Step 2: Apply asymp_of_mul_cancel to get n·a ≲ (n+1)·a' for each n
  -- This requires k ≠ 0 in S. Handle the case k = 0 separately.
  by_cases hk0 : (k : S) = 0
  · -- If k = 0 in S, then s ≤ 0 in the preorder (since s ≤ k*a' = 0*a' = 0).
    -- Combined with 0 ≤ s (zero_le), this means s ≈ 0.
    -- Then the original bound becomes n•a ≤ n•a' + 0 = n•a'.
    -- From 1•a ≤ 1•a', i.e., a ≤ a', gives a ≲ a' via AsympRel.of_le.
    have hs0 : p.rel s 0 := by
      have hks : p.rel s (k * a') := hk
      simp only [hk0, zero_mul] at hks
      exact hks
    have hbound_simple : ∀ n : ℕ, p.rel (n • a) (n • a') := by
      intro n
      have := h n
      have h0 : p.rel (n • a' + s) (n • a' + 0) := by
        have h0s := p.add_mono s 0 (n • a') hs0
        simp only [add_comm (n • a')] at h0s ⊢
        exact h0s
      simp only [add_zero] at h0
      exact p.trans _ _ _ this h0
    -- From 1•a ≤ 1•a', i.e., a ≤ a'
    have ha_le_a' : p.rel a a' := by
      have := hbound_simple 1
      simp only [one_smul] at this
      exact this
    exact AsympRel.of_le ha_le_a'
  · -- k ≠ 0 in S: Apply asymp_of_mul_cancel
    have hasym_step : ∀ n : ℕ, AsympRel p (n • a) ((n + 1) • a') := by
      intro n
      have hrel := hlinear n
      exact p.asymp_of_mul_cancel hk0 hrel
    -- Step 3: By induction, show a ≲≲ a' using hasym_step
    -- The tex proof: a^N ≲ a^{N-1}·a'·2 ≲ ... ≲ (a')^N·(N+1)
    -- This is a double asymptotic: outer witness (N+1), inner from each step
    have hasym2 : AsympRel (asympPreorder p) a a' := by
      -- Use witness (N+1) for the outer relation
      -- At each N: (asympPreorder p).rel (a^N) ((a')^N * (N+1))
      -- means AsympRel p (a^N) ((a')^N * (N+1))
      use fun N => N + 1
      constructor
      · -- Show AsympRel p (a^N) ((a')^N * (N+1)) for N ≥ 1
        -- By induction: a^N ≲ a^{N-1}·a'·2 ≲ ... ≲ (a')^N·(N+1)
        -- Each step uses hasym_step: k·a ≲ (k+1)·a'
        intro N hN
        -- Induction on N
        induction N with
        | zero => omega
        | succ N ih =>
          by_cases hN' : N = 0
          · -- Base: a^1 ≲ a'·2
            subst hN'
            have hbase := hasym_step 1
            simp only [one_smul, nsmul_eq_mul] at hbase
            -- hbase : AsympRel p a (↑(1+1) * a')
            -- Need: (asympPreorder p).rel (a^1) (a'^1 * 2)
            change (asympPreorder p).rel (a^1) (a'^1 * ↑2)
            simp only [pow_one]
            -- ↑(1+1) * a' = a' * ↑2
            have heq : (↑(1 + 1 : ℕ) : S) * a' = a' * ↑(2 : ℕ) := by norm_cast; ring
            rw [heq] at hbase
            exact hbase
          · -- Inductive: a^{N+1} ≲ (a')^{N+1}·(N+2)
            -- From IH: a^N ≲ (a')^N·(N+1)
            -- From hasym_step(N+1): (N+1)·a ≲ (N+2)·a'
            --
            -- The tex approach: a^{N+1} = a · a^N
            -- Chain: a·a^N ≲ a·(a')^N·(N+1) = (a')^N·((N+1)·a)
            --        ≲ (a')^N·((N+2)·a') = (a')^{N+1}·(N+2)
            have hN1 : N ≥ 1 := Nat.one_le_iff_ne_zero.mpr hN'
            have hih := ih hN1
            -- Step 1: a * a^N ≲ a * (a')^N * (N+1)
            have hmul_ih : AsympRel p (a * a^N) (a * (a'^N * ↑(N + 1))) := by
              have := (asympPreorder p).mul_mono (a^N) (a'^N * ↑(N + 1)) a hih
              simp only [mul_comm a] at this ⊢
              exact this
            -- Rewrite: a * (a')^N * (N+1) = (a')^N * ((N+1) * a)
            have hmul_ih' : AsympRel p (a * a^N) (a'^N * (↑(N + 1) * a)) := by
              have heq : a * (a'^N * ↑(N + 1)) = a'^N * (↑(N + 1) * a) := by ring
              rw [← heq]; exact hmul_ih
            -- Step 2: (a')^N * ((N+1)*a) ≲ (a')^N * ((N+2)*a')
            have hstep := hasym_step (N + 1)
            simp only [nsmul_eq_mul] at hstep
            have hmul_step : AsympRel p (a'^N * (↑(N + 1) * a)) (a'^N * (↑(N + 2) * a')) := by
              have := (asympPreorder p).mul_mono (↑(N + 1) * a) (↑(N + 2) * a') (a'^N) hstep
              have heq1 : (↑(N + 1) * a) * a'^N = a'^N * (↑(N + 1) * a) := by ring
              have heq2 : (↑(N + 2) * a') * a'^N = a'^N * (↑(N + 2) * a') := by ring
              rw [heq1, heq2] at this; exact this
            -- Chain the two
            have hchain := AsympRel.trans hmul_ih' hmul_step
            -- Now show a^{N+1} = a * a^N and (a')^{N+1}*(N+2) = (a')^N * (N+2) * a'
            change (asympPreorder p).rel (a^(N+1)) (a'^(N+1) * ↑(N + 2))
            have hlhs : a^(N+1) = a * a^N := by rw [pow_succ]; ring
            have hrhs : a'^(N+1) * ↑(N + 2) = a'^N * (↑(N + 2) * a') := by
              rw [pow_succ]; ring
            rw [hlhs, hrhs]; exact hchain
      · -- sInf((N+1)^{1/N}) = 1
        -- Standard analysis: (N+1)^{1/N} → 1 as N → ∞
        have htendsto : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)))
            Filter.atTop (nhds 1) := by
          have hreal : Filter.Tendsto (fun x : ℝ => x ^ (1 / (1 * x + (-1))))
              Filter.atTop (nhds 1) := tendsto_rpow_div_mul_add 1 1 (-1) (by norm_num)
          simp only [one_mul] at hreal
          have hnat : Filter.Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ))
              Filter.atTop Filter.atTop := by
            rw [Filter.tendsto_atTop_atTop]
            intro b
            use max 0 ⌈b⌉₊
            intro n hn
            simp only [Nat.cast_add, Nat.cast_one]
            calc b ≤ max 0 (⌈b⌉₊ : ℝ) := by simp only [le_max_iff, or_true, Nat.le_ceil]
              _ ≤ (n : ℝ) := by exact_mod_cast hn
              _ ≤ n + 1 := by linarith
          have hcomp := hreal.comp hnat
          simp only [Function.comp_def] at hcomp
          refine hcomp.congr ?_
          intro n
          simp only [Nat.cast_add, Nat.cast_one]
          congr 1; ring
        apply le_antisymm
        · apply le_of_forall_pos_lt_add
          intro ε hε
          rw [Metric.tendsto_atTop] at htendsto
          obtain ⟨N, hN⟩ := htendsto ε hε
          let M := max N 1
          have hM1 : M ≥ 1 := le_max_right N 1
          have hMN : M ≥ N := le_max_left N 1
          have hmem : ((M + 1 : ℕ) : ℝ) ^ (1 / (M : ℝ)) ∈
              (fun n => ((n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) '' {n : ℕ | 1 ≤ n} := by
            use M; exact ⟨hM1, rfl⟩
          have hbdd : BddBelow ((fun n => ((n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) ''
              {n : ℕ | 1 ≤ n}) := by
            use 1; intro z hz; obtain ⟨n, hn, rfl⟩ := hz
            have hn_pos : (0 : ℝ) < n :=
              Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
            calc 1 = 1 ^ (1 / (n : ℝ)) := by simp
              _ ≤ ((n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) := by
                  apply Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
                  · simp only [Nat.cast_add, Nat.cast_one]; linarith
                  · exact div_nonneg (by norm_num) (le_of_lt hn_pos)
          have hdist := hN M hMN
          rw [Real.dist_eq] at hdist
          calc sInf _ ≤ ((M + 1 : ℕ) : ℝ) ^ (1 / (M : ℝ)) := csInf_le hbdd hmem
            _ < 1 + ε := by linarith [(abs_lt.mp hdist).2]
        · have hne : ((fun n => ((n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ))) ''
              {n : ℕ | 1 ≤ n}).Nonempty := by
            use ((1 + 1 : ℕ) : ℝ) ^ (1 / (1 : ℝ)); use 1; simp
          apply le_csInf hne
          intro z hz; obtain ⟨n, hn, rfl⟩ := hz
          have hn_pos : (0 : ℝ) < n :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn))
          calc 1 = 1 ^ (1 / (n : ℝ)) := by simp
            _ ≤ ((n + 1 : ℕ) : ℝ) ^ (1 / (n : ℝ)) := by
                apply Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1)
                · simp only [Nat.cast_add, Nat.cast_one]; linarith
                · exact div_nonneg (by norm_num) (le_of_lt hn_pos)
    -- Apply asymp_asymp_eq_asymp to collapse ≲≲ to ≲
    rw [asymp_asymp_eq_asymp] at hasym2
    exact hasym2

/-- Lemma str_props (i): If a + b ≤ a' + b then a ≲ a'.
    Proof: From add_cancel_induction, ∀n, na + b ≤ na' + b, i.e., na ≤ na' + b.
    Then apply asymp_of_bounded_diff.
    Special case when a' = 0: Either a = 0 (trivial) or we get contradiction via 2r ≤ r. -/
theorem StrassenPreorder.asymp_of_add_cancel (p : StrassenPreorder S)
    {a a' b : S} (h : p.rel (a + b) (a' + b)) :
    AsympRel p a a' := by
  -- Case split on a' = 0
  by_cases ha' : a' = 0
  · -- Case a' = 0: From a + b ≤ b, either a = 0 or we get contradiction
    subst ha'
    simp only [zero_add] at h
    -- h : a + b ≤ b
    by_cases ha : a = 0
    · -- If a = 0: 0 ≲ 0 by reflexivity
      subst ha; exact AsympRel.refl 0
    · -- If a ≠ 0: Derive contradiction via tex proof
      -- From a + b ≤ b, by induction: ∀q, q•a + b ≤ b
      have hq : ∀ q : ℕ, p.rel (q • a + b) b := by
        intro q
        induction q with
        | zero => simp only [zero_smul, zero_add]; exact p.refl b
        | succ q ih =>
          -- (q+1)a + b = qa + (a + b) ≤ qa + b [by h] ≤ b [by ih]
          have h1 : p.rel (q • a + (a + b)) (q • a + b) := by
            have := p.add_mono (a + b) b (q • a) h
            simp only [add_comm (q • a)] at this ⊢; exact this
          have h12 : p.rel (q • a + (a + b)) b := p.trans _ _ _ h1 ih
          simp only [succ_nsmul] at h12 ⊢
          convert h12 using 1; ring
      -- By archimedean on b and 1: ∃r, b ≤ r
      by_cases h1 : (1 : S) = 0
      · -- If 1 = 0 in S, then S is trivial and everything is 0
        have ha0 : a = 0 := by
          have : a = a * 1 := by ring
          rw [this, h1, mul_zero]
        exact absurd ha0 ha
      · -- 1 ≠ 0: Use archimedean
        obtain ⟨r, hr⟩ := p.archimedean b 1 h1
        simp only [mul_one] at hr
        -- By archimedean on 2r and a: ∃q, 2r ≤ q•a
        obtain ⟨q, hq2r⟩ := p.archimedean (2 * r) a ha
        -- From hq: q•a + b ≤ b ≤ r
        have hqab_le_r : p.rel (q • a + b) r := p.trans _ _ _ (hq q) hr
        -- q•a ≤ q•a + b (by zero_le on b)
        have hqa_le_qab : p.rel (q • a) (q • a + b) := by
          have hzero := p.zero_le b
          have h1 : p.rel (0 + q • a) (b + q • a) := p.add_mono 0 b (q • a) hzero
          simp only [zero_add] at h1
          have eq : b + q • a = q • a + b := by ring
          rw [eq] at h1; exact h1
        -- Chain: 2r ≤ q*a ≤ q•a + b ≤ r (where q•a = q*a)
        -- First, note that hq2r gives rel (2 * ↑r) (↑q * a)
        -- And q•a = ↑q * a, so hqa_le_qab gives rel (↑q * a) (↑q * a + b)
        simp only [nsmul_eq_mul] at hqa_le_qab hqab_le_r
        -- Now chain: 2↑r ≤ ↑q*a ≤ ↑q*a + b ≤ ↑r
        have h2r_le_r : p.rel ((2 : ℕ) * r : S) (r : S) := by
          have h1 : p.rel (2 * (r : S)) (↑q * a) := hq2r
          have h2 : p.rel (↑q * a) (↑q * a + b) := hqa_le_qab
          have h3 : p.rel (↑q * a + b) (r : S) := hqab_le_r
          exact p.trans _ _ _ h1 (p.trans _ _ _ h2 h3)
        -- 2r ≤ r in S means 2r ≤ r in ℕ by nat_compat
        have hcast : ((2 : ℕ) * r : S) = ((2 * r : ℕ) : S) := by simp [Nat.cast_mul]
        rw [hcast] at h2r_le_r
        have hnat := (p.nat_compat (2 * r) r).mpr h2r_le_r
        -- 2r ≤ r in ℕ means r = 0 (since 2r > r for r ≥ 1)
        have hr0 : r = 0 := by omega
        -- If r = 0, then b ≤ 0 and 0 ≤ q * a, giving 0 ≤ q * a ≤ q * a + b ≤ 0
        subst hr0
        simp only [Nat.cast_zero, mul_zero] at hr hq2r
        -- hr : b ≤ 0, hq2r : 0 ≤ q * a, hqab_le_r : q * a + b ≤ 0
        simp only [Nat.cast_zero] at hqab_le_r
        -- From 0 ≤ a (zero_le) and q * a + b ≤ 0
        -- We have 0 ≤ q * a (from hq2r) and q * a ≤ q * a + b (from zero_le b)
        -- And q * a + b ≤ 0. So if q ≥ 1, we get a ≤ q * a ≤ 0, giving a ≤ 0.
        -- Combined with 0 ≤ a, we have 0 ≈ a.
        -- But we need a = 0. In the semiring, from 0 ≤ a ≤ 0, use nat_compat...
        -- Actually, we can't prove a = 0 without antisymmetry.
        -- But from a + b ≤ b ≤ 0 and 0 ≤ 1*a = a, if we take q = 1:
        -- From hq 1: 1*a + b ≤ b, i.e., a + b ≤ b
        -- This gives a + b ≤ b ≤ 0 and 0 ≤ a ≤ a + b (by zero_le on b)
        -- So a ≤ a + b ≤ 0, giving a ≤ 0, i.e., p.rel a 0
        have ha_le_0 : p.rel a 0 := by
          -- From hq2r: 0 ≤ q * a, i.e., p.rel 0 (q * a)
          -- Need: p.rel a 0
          -- Chain: a ≤ a + b (zero_le on b) and a + b ≤ b (from hq 1) and b ≤ 0 (hr)
          have hab_le_b := hq 1
          simp only [one_smul] at hab_le_b
          -- hab_le_b : a + b ≤ b
          have hb_le_0 : p.rel b 0 := hr
          have hab_le_0 : p.rel (a + b) 0 := p.trans _ _ _ hab_le_b hb_le_0
          -- a ≤ a + b (via zero_le on b and add)
          have ha_le_ab : p.rel a (a + b) := by
            have h0b := p.zero_le b
            have := p.add_mono 0 b a h0b
            simp only [zero_add, add_comm b a] at this; exact this
          exact p.trans _ _ _ ha_le_ab hab_le_0
        -- Now we have both p.rel 0 a (zero_le) and p.rel a 0
        -- But a ≠ 0 by assumption. This seems like we can't get a true contradiction
        -- without antisymmetry. Let's use nat_compat on 0 and 1.
        -- If p.rel 1 0, then by nat_compat, 1 ≤ 0 in ℕ, contradiction.
        -- From a ≤ 0 and 0 ≤ a, can we derive 1 ≤ 0?
        -- Not directly... but we can use archimedean on a.
        -- Since a ≠ 0, ∃m, 1 ≤ m * a. Then 1 ≤ m * a ≤ m * 0 = 0 gives 1 ≤ 0.
        obtain ⟨m, hm⟩ := p.archimedean 1 a ha
        have hma_le_0 : p.rel (m * a) 0 := by
          have := p.mul_mono a 0 m ha_le_0
          simp only [zero_mul] at this
          rw [mul_comm a (m : S)] at this; exact this
        have h1_le_0 : p.rel (1 : S) 0 := p.trans _ _ _ hm hma_le_0
        exact (p.not_rel_one_zero h1_le_0).elim
  · -- Case a' ≠ 0: Use asymp_of_bounded_diff
    -- Step 1: Prove ∀q, qa + b ≤ qa' + b by induction
    have hq : ∀ q : ℕ, p.rel (q • a + b) (q • a' + b) := by
      intro q
      induction q with
      | zero => simp only [zero_smul, zero_add]; exact p.refl b
      | succ q ih =>
        have h1 : p.rel (q • a + (a + b)) (q • a + (a' + b)) := by
          have := p.add_mono (a + b) (a' + b) (q • a) h
          simp only [add_comm (q • a)] at this ⊢; exact this
        have h2 : p.rel (q • a + (a' + b)) ((q • a' + b) + a') := by
          have h_ih : p.rel ((q • a + b) + a') ((q • a' + b) + a') := p.add_mono _ _ a' ih
          have eq1 : q • a + (a' + b) = (q • a + b) + a' := by ring
          rw [eq1]; exact h_ih
        have h3 : p.rel ((q • a' + b) + a') ((q + 1) • a' + b) := by
          have eq : (q • a' + b) + a' = (q + 1) • a' + b := by simp only [succ_nsmul]; ring
          rw [eq]; exact p.refl _
        have h12 : p.rel (q • a + (a + b)) ((q • a' + b) + a') := p.trans _ _ _ h1 h2
        have h123 : p.rel (q • a + (a + b)) ((q + 1) • a' + b) := p.trans _ _ _ h12 h3
        simp only [succ_nsmul] at h123 ⊢
        convert h123 using 1; ring
    -- Step 2: Get ∀n, na ≤ na' + b
    have hbounded : ∀ n : ℕ, p.rel (n • a) (n • a' + b) := by
      intro n
      have hle : p.rel (n • a) (n • a + b) := by
        have hzero := p.zero_le b
        have h1 : p.rel (0 + n • a) (b + n • a) := p.add_mono 0 b (n • a) hzero
        simp only [zero_add] at h1
        have eq : b + n • a = n • a + b := by ring
        rw [eq] at h1; exact h1
      exact p.trans _ _ _ hle (hq n)
    -- Step 3: Apply asymp_of_bounded_diff
    exact asymp_of_bounded_diff p b ha' hbounded

end AsymptoticSpectrumDuality

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Maximal Strassen Preorders

This file proves the existence of maximal Strassen preorders using Zorn's lemma,
and establishes their key properties: totality and closure under asymptotic.

## Main Results

* `exists_maximal_strassen` : Every Strassen preorder extends to a maximal one
* `maximal_is_total` : Maximal Strassen preorders are total (Lemma str_total)
* `maximal_eq_asymp` : Maximal preorders are closed under asymptotic (Lemma str_maxisclos)
* `extend_strassen` : Extension lemma for non-comparable pairs (Lemma str_extend)

## References

* Strassen (1988), The asymptotic spectrum of tensors
-/

namespace AsymptoticSpectrumDuality

open StrassenPreorder

variable {S : Type*} [CommSemiring S]

/-! ### The Poset of Strassen Preorders -/

/-- The set of Strassen preorders containing p, ordered by inclusion -/
def StrassenPoset (p : StrassenPreorder S) :=
  { q : StrassenPreorder S // p ≤ q }

instance (p : StrassenPreorder S) : LE (StrassenPoset p) where
  le q r := q.val ≤ r.val

instance (p : StrassenPreorder S) : Preorder (StrassenPoset p) where
  le := (· ≤ ·)
  le_refl q := le_refl q.val
  le_trans q r s hqr hrs := le_trans hqr hrs

/-- The union of a chain of Strassen preorders is a Strassen preorder -/
theorem chain_sup_strassen (p : StrassenPreorder S)
    (c : Set (StrassenPoset p)) (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) :
    ∃ q : StrassenPreorder S, p ≤ q ∧ ∀ r ∈ c, r.val ≤ q := by
  -- Define the union relation: a ≤_∪ b iff ∃ r ∈ c, a ≤_r b
  let unionRel : S → S → Prop := fun a b => ∃ r ∈ c, r.val.rel a b
  -- Prove this is a Strassen preorder
  have hrefl : ∀ a, unionRel a a := by
    intro a
    obtain ⟨r, hr⟩ := hne
    exact ⟨r, hr, r.val.refl a⟩
  have htrans : ∀ a b d, unionRel a b → unionRel b d → unionRel a d := by
    intro a b d ⟨r1, hr1, hab⟩ ⟨r2, hr2, hbd⟩
    -- r1 and r2 are comparable in the chain
    rcases hc.total hr1 hr2 with hle | hge
    · -- r1 ≤ r2, so use r2
      exact ⟨r2, hr2, r2.val.trans a b d (hle a b hab) hbd⟩
    · -- r2 ≤ r1, so use r1
      exact ⟨r1, hr1, r1.val.trans a b d hab (hge b d hbd)⟩
  have hzero : ∀ a, unionRel 0 a := by
    intro a
    obtain ⟨r, hr⟩ := hne
    exact ⟨r, hr, r.val.zero_le a⟩
  have hnat : ∀ n m : ℕ, n ≤ m ↔ unionRel (n : S) (m : S) := by
    intro n m
    constructor
    · intro hnm
      obtain ⟨r, hr⟩ := hne
      exact ⟨r, hr, (r.val.nat_compat n m).mp hnm⟩
    · intro ⟨r, _, hr⟩
      exact (r.val.nat_compat n m).mpr hr
  have hadd : ∀ a b s, unionRel a b → unionRel (a + s) (b + s) := by
    intro a b s ⟨r, hr, hab⟩
    exact ⟨r, hr, r.val.add_mono a b s hab⟩
  have hmul : ∀ a b s, unionRel a b → unionRel (a * s) (b * s) := by
    intro a b s ⟨r, hr, hab⟩
    exact ⟨r, hr, r.val.mul_mono a b s hab⟩
  have harch : ∀ a b, b ≠ 0 → ∃ r : ℕ, unionRel a (r * b) := by
    intro a b hb
    obtain ⟨s, hs⟩ := hne
    obtain ⟨r, hr⟩ := s.val.archimedean a b hb
    exact ⟨r, s, hs, hr⟩
  -- Package into StrassenPreorder
  let q : StrassenPreorder S := {
    rel := unionRel
    refl := hrefl
    trans := htrans
    zero_le := hzero
    nat_compat := hnat
    add_mono := hadd
    mul_mono := hmul
    archimedean := harch
  }
  refine ⟨q, ?_, ?_⟩
  · -- p ≤ q
    intro a b hab
    obtain ⟨r, hr⟩ := hne
    have hpr : p ≤ r.val := r.property
    exact ⟨r, hr, hpr a b hab⟩
  · -- ∀ r ∈ c, r.val ≤ q
    intro r hr a b hab
    exact ⟨r, hr, hab⟩

/-- Every Strassen preorder extends to a maximal one (Zorn's lemma) -/
theorem exists_maximal_strassen (p : StrassenPreorder S) :
    ∃ q : StrassenPreorder S, p ≤ q ∧ q.IsMaximal := by
  -- Apply Zorn's lemma
  have hzorn : ∃ m : StrassenPoset p, IsMax m := zorn_le ?_
  · obtain ⟨m, hmmax⟩ := hzorn
    refine ⟨m.val, m.property, fun r hr => ?_⟩
    -- r ≥ m.val and we want r ≤ m.val
    -- First show p ≤ r
    have hpr : p ≤ r := StrassenPreorder.le_trans m.property hr
    -- Form r as element of StrassenPoset p
    let r' : StrassenPoset p := ⟨r, hpr⟩
    -- r' ≥ m in StrassenPoset
    have hr' : m ≤ r' := hr
    -- By maximality of m, r' ≤ m
    exact hmmax hr'
  · -- Every chain has an upper bound
    intro c hc
    by_cases hne : c.Nonempty
    · obtain ⟨q, hpq, hq⟩ := chain_sup_strassen p c hc hne
      exact ⟨⟨q, hpq⟩, fun r hr => hq r hr⟩
    · -- Empty chain: use p itself
      simp only [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨⟨p, StrassenPreorder.le_refl p⟩, fun r hr => (hne ▸ hr : r ∈ (∅ : Set _)).elim⟩

/-! ### Extension Lemma -/

/-- Lemma str_extend: If p = p≲ and a ̸≤_p b, then there exists q ⊇ p with b ≤_q a.
    Construction: x ≤_{a,b} y iff ∃ s, x + sa ≤_p y + sb -/
theorem extend_strassen (p : StrassenPreorder S)
    (hp : p.rel = (asympPreorder p).rel) (a b : S) (hnab : ¬ p.rel a b) :
    ∃ q : StrassenPreorder S, p ≤ q ∧ q.rel b a := by
  -- Define the extended relation
  let extRel : S → S → Prop := fun x y => ∃ s : S, p.rel (x + s * a) (y + s * b)
  -- Prove it's reflexive
  have hrefl : ∀ x, extRel x x := by
    intro x
    exact ⟨0, by simp only [zero_mul, add_zero]; exact p.refl x⟩
  -- Prove it's transitive
  have htrans : ∀ x y z, extRel x y → extRel y z → extRel x z := by
    intro x y z ⟨s, hs⟩ ⟨t, ht⟩
    use s + t
    -- From hs: x + s*a ≤ y + s*b
    -- From ht: y + t*a ≤ z + t*b
    -- Want: x + (s+t)*a ≤ z + (s+t)*b
    -- Strategy: add t*a to hs, add s*b to ht, then chain
    have hs' : p.rel (x + s * a + t * a) (y + s * b + t * a) := p.add_mono _ _ (t * a) hs
    have ht' : p.rel (y + t * a + s * b) (z + t * b + s * b) := p.add_mono _ _ (s * b) ht
    -- Note: y + s*b + t*a = y + t*a + s*b by commutativity
    have eq1 : y + s * b + t * a = y + t * a + s * b := by ring
    rw [eq1] at hs'
    -- Now hs': x + s*a + t*a ≤ y + t*a + s*b
    --     ht': y + t*a + s*b ≤ z + t*b + s*b
    have hchain : p.rel (x + s * a + t * a) (z + t * b + s * b) := p.trans _ _ _ hs' ht'
    -- Simplify: x + s*a + t*a = x + (s+t)*a and z + t*b + s*b = z + (s+t)*b
    have eq2 : x + s * a + t * a = x + (s + t) * a := by ring
    have eq3 : z + t * b + s * b = z + (s + t) * b := by ring
    rw [eq2, eq3] at hchain
    exact hchain
  -- Prove zero_le
  have hzero : ∀ x, extRel 0 x := by
    intro x
    exact ⟨0, by simp only [zero_mul, add_zero]; exact p.zero_le x⟩
  -- Other properties
  have hnat : ∀ n m : ℕ, n ≤ m ↔ extRel (n : S) (m : S) := by
    intro n m
    constructor
    · intro hnm
      exact ⟨0, by simp only [zero_mul, add_zero]; exact (p.nat_compat n m).mp hnm⟩
    · intro ⟨s, hs⟩
      -- Key: if n + sa ≤ m + sb but a ̸≤ b, then we must have n ≤ m
      -- This uses that p = p≲ (asymptotically closed)
      by_cases hs0 : s = 0
      · simp only [hs0, zero_mul, add_zero] at hs
        exact (p.nat_compat n m).mpr hs
      · -- When s ≠ 0, the argument uses asymptotic cancellation:
        -- From (n + sa) ≤_p (m + sb) and a ̸≤_p b, if n > m, then
        -- iterating would give a ≲ b (contradiction with hnab).
        by_contra hgt
        push_neg at hgt
        -- hgt : m < n, so m + 1 ≤ n
        have hmn : m + 1 ≤ n := hgt
        -- Step 1: p.rel (↑(m + 1)) (↑n) from nat_compat
        have hrel_mn : p.rel (↑(m + 1) : S) (↑n : S) := (p.nat_compat (m + 1) n).mp hmn
        -- Step 2: Add (n + s*a) to both sides of hrel_mn
        -- p.rel ((m + 1) + (n + s*a)) (n + (n + s*a))
        have h1 : p.rel ((↑(m + 1) : S) + (↑n + s * a)) ((↑n : S) + (↑n + s * a)) :=
          p.add_mono _ _ (↑n + s * a) hrel_mn
        -- Step 3: Add n to both sides of hs : p.rel (n + s*a) (m + s*b)
        -- p.rel (n + (n + s*a)) (n + (m + s*b))
        have h2 : p.rel ((↑n : S) + (↑n + s * a)) ((↑n : S) + (↑m + s * b)) := by
          have := p.add_mono _ _ (↑n : S) hs
          simp only [add_comm (↑n : S)] at this ⊢
          exact this
        -- Step 4: By transitivity: p.rel ((m + 1) + n + s*a) (n + m + s*b)
        have h3 : p.rel ((↑(m + 1) : S) + (↑n + s * a)) ((↑n : S) + (↑m + s * b)) :=
          p.trans _ _ _ h1 h2
        -- Rewrite to: p.rel ((1 + s*a) + (n + m)) ((s*b) + (n + m))
        have eq1 : (↑(m + 1) : S) + (↑n + s * a) = (1 + s * a) + (↑n + ↑m) := by
          simp only [Nat.cast_add, Nat.cast_one]; ring
        have eq2 : (↑n : S) + (↑m + s * b) = (s * b) + (↑n + ↑m) := by ring
        rw [eq1, eq2] at h3
        -- Step 5: Apply asymp_of_add_cancel: from (1 + s*a) + C ≤ (s*b) + C, get (1 + s*a) ≲ s*b
        have hasym1 : AsympRel p (1 + s * a) (s * b) := p.asymp_of_add_cancel h3
        -- Since p = p≲ (by hp), p.rel = AsympRel p, so hasym1 gives p.rel
        -- hp : p.rel = (asympPreorder p).rel, and (asympPreorder p).rel = AsympRel p
        have hasym1' : p.rel (1 + s * a) (s * b) := by rw [hp]; exact hasym1
        -- Step 6: From 0 ≤ 1 and add_mono, get s*a ≤ 1 + s*a
        have h4 : p.rel (s * a) (1 + s * a) := by
          have h0 := p.zero_le 1
          have h := p.add_mono 0 1 (s * a) h0
          -- h : p.rel (0 + s * a) (1 + s * a)
          simp only [zero_add] at h
          exact h
        -- Step 7: By transitivity: p.rel (s*a) (s*b)
        have h5 : p.rel (s * a) (s * b) := p.trans _ _ _ h4 hasym1'
        -- Rewrite using commutativity for asymp_of_mul_cancel (needs a*s not s*a)
        have h5' : p.rel (a * s) (b * s) := by
          simp only [mul_comm a s, mul_comm b s] at h5 ⊢; exact h5
        -- Step 8: Apply asymp_of_mul_cancel with s ≠ 0: a ≲ b
        have hasym2 : AsympRel p a b := p.asymp_of_mul_cancel hs0 h5'
        -- Since p = p≲, we have p.rel a b
        have hasym2' : p.rel a b := by rw [hp]; exact hasym2
        -- This contradicts hnab
        exact hnab hasym2'
  have hadd : ∀ x y t, extRel x y → extRel (x + t) (y + t) := by
    intro x y t ⟨s, hs⟩
    use s
    have h1 : (x + t + s * a) = (x + s * a + t) := by ring
    have h2 : (y + t + s * b) = (y + s * b + t) := by ring
    rw [h1, h2]
    exact p.add_mono _ _ t hs
  have hmul : ∀ x y t, extRel x y → extRel (x * t) (y * t) := by
    intro x y t ⟨s, hs⟩
    use s * t
    have h1 : (x * t + s * t * a) = (x + s * a) * t := by ring
    have h2 : (y * t + s * t * b) = (y + s * b) * t := by ring
    rw [h1, h2]
    exact p.mul_mono _ _ t hs
  have harch : ∀ x y, y ≠ 0 → ∃ r : ℕ, extRel x (r * y) := by
    intro x y hy
    obtain ⟨r, hr⟩ := p.archimedean x y hy
    exact ⟨r, 0, by simp only [zero_mul, add_zero]; exact hr⟩
  -- Package
  let q : StrassenPreorder S := {
    rel := extRel
    refl := hrefl
    trans := htrans
    zero_le := hzero
    nat_compat := hnat
    add_mono := hadd
    mul_mono := hmul
    archimedean := harch
  }
  refine ⟨q, ?_, ?_⟩
  · -- p ≤ q
    intro x y hxy
    exact ⟨0, by simp only [zero_mul, add_zero]; exact hxy⟩
  · -- q.rel b a
    exact ⟨1, by simp only [one_mul]; rw [add_comm a b]; exact p.refl (b + a)⟩

/-! ### Properties of Maximal Preorders -/

/-- Lemma str_maxisclos: If p is maximal, then p = p≲ (asymptotically closed) -/
theorem maximal_eq_asymp (p : StrassenPreorder S) (hmax : p.IsMaximal) :
    p.rel = (asympPreorder p).rel := by
  ext a b
  constructor
  · -- p.rel a b → (asympPreorder p).rel a b
    exact AsympRel.of_le
  · -- (asympPreorder p).rel a b → p.rel a b
    -- Since ≲ ⊇ ≤ and p is maximal, we have ≲ ⊆ ≤
    intro hasym
    have hle : p ≤ asympPreorder p := fun x y hxy => AsympRel.of_le hxy
    have hge : asympPreorder p ≤ p := hmax (asympPreorder p) hle
    exact hge a b hasym

/-- Lemma str_total: If p is maximal, then p is total -/
theorem maximal_is_total (p : StrassenPreorder S) (hmax : p.IsMaximal) :
    p.IsTotal := by
  intro a b
  by_contra h
  push_neg at h
  obtain ⟨hnab, hnba⟩ := h
  -- Use extend_strassen to get q ⊇ p with b ≤_q a
  have hpeq := maximal_eq_asymp p hmax
  obtain ⟨q, hpq, hqba⟩ := extend_strassen p hpeq a b hnab
  -- But then q > p, contradicting maximality
  have hqp : q ≤ p := hmax q hpq
  -- So p.rel b a, contradiction with hnba
  exact hnba (hqp b a hqba)

end AsymptoticSpectrumDuality

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Homomorphism Construction from Strassen Preorders

This file constructs the semiring homomorphism φ from a total Strassen preorder
to the nonnegative reals, following Lemma str_exis in Strassen (1988).

## Main Definitions

* `phiFromPreorder` : φ(a) = inf { r/s : sa ≤ r }
* `psiFromPreorder` : ψ(a) = sup { u/v : u ≤ va }

## Main Results

* `psi_le_phi` : ψ(a) ≤ φ(a)
* `phi_eq_psi_of_total` : For total preorders, φ = ψ
* `phi_is_hom_of_total` : For total preorders, φ is a semiring homomorphism
* `phi_monotone` : φ is monotone under the preorder
* `phi_reflects_of_maximal` : For maximal preorders, a ≤ b ↔ φ(a) ≤ φ(b)

## References

* Strassen (1988), The asymptotic spectrum of tensors, Lemma str_exis
-/

namespace AsymptoticSpectrumDuality

open StrassenPreorder

variable {S : Type*} [CommSemiring S]

/-! ### The φ and ψ Functions -/

/-- The set of ratios r/s where sa ≤ r -/
def phiSet (p : StrassenPreorder S) (a : S) : Set ℝ :=
  { x : ℝ | ∃ (r s : ℕ) (_ : s ≠ 0), p.rel (s • a) r ∧ x = (r : ℝ) / s }

/-- The set of ratios u/v where u ≤ va -/
def psiSet (p : StrassenPreorder S) (a : S) : Set ℝ :=
  { x : ℝ | ∃ (u v : ℕ) (_ : v ≠ 0), p.rel u (v • a) ∧ x = (u : ℝ) / v }

/-- φ(a) = inf { r/s : sa ≤ r } -/
noncomputable def phiFromPreorder (p : StrassenPreorder S) (a : S) : ℝ :=
  sInf (phiSet p a)

/-- ψ(a) = sup { u/v : u ≤ va } -/
noncomputable def psiFromPreorder (p : StrassenPreorder S) (a : S) : ℝ :=
  sSup (psiSet p a)

/-! ### Basic Properties of φ and ψ -/

/-- The phiSet is nonempty (by Archimedean property) -/
theorem phiSet_nonempty (p : StrassenPreorder S) (a : S) : (phiSet p a).Nonempty := by
  -- By archimedean property: for any a and b ≠ 0, there exists r with a ≤ r*b
  -- We need to find some nonzero b. Use b = 1 + a (which is nonzero by archimedean property
  -- of 1 with respect to b, or use zero_le differently)
  -- Actually simpler: by archimedean on (1•a) with respect to b = 1+1 = 2:
  -- First check if 1 = 0 in S (trivial ring) or not
  by_cases h : (1 : S) = 0
  · -- Trivial ring case: everything is 0, so 1•a = 0 ≤ 0
    use 0
    refine ⟨0, 1, Nat.one_ne_zero, ?_, by simp⟩
    simp only [one_smul, Nat.cast_zero]
    -- In trivial ring, a = a * 1 = a * 0 = 0
    have ha : a = 0 := by rw [← mul_one a, h, mul_zero]
    rw [ha]
    exact p.refl 0
  · -- Nontrivial case: use archimedean with b = 1
    obtain ⟨r, hr⟩ := p.archimedean a 1 h
    simp only [mul_one] at hr
    use (r : ℝ) / 1
    refine ⟨r, 1, Nat.one_ne_zero, ?_, by simp⟩
    simp only [one_smul]
    exact hr

/-- The psiSet contains 0 (since 0 ≤ 1•a) -/
theorem psiSet_has_zero (p : StrassenPreorder S) (a : S) : (0 : ℝ) ∈ psiSet p a := by
  refine ⟨0, 1, Nat.one_ne_zero, ?_, by simp⟩
  simp only [Nat.cast_zero, one_smul]
  exact p.zero_le a

/-- The psiSet is nonempty -/
theorem psiSet_nonempty (p : StrassenPreorder S) (a : S) : (psiSet p a).Nonempty :=
  ⟨0, psiSet_has_zero p a⟩

/-- The psiSet is bounded above by any element of phiSet -/
theorem psiSet_bddAbove_by_phiSet (p : StrassenPreorder S) (a : S) :
    ∀ x ∈ phiSet p a, ∀ y ∈ psiSet p a, y ≤ x := by
  intro x ⟨r, s, hs, hsa_r, hx⟩ y ⟨u, v, hv, hu_va, hy⟩
  subst hx hy
  -- We have s•a ≤ r and u ≤ v•a
  -- Multiply first by s: us ≤ (v•a)*s = (sv)•a
  -- Multiply second by v: (s•a)*v = (sv)•a ≤ rv
  -- Chain: us ≤ (sv)•a ≤ rv, so us ≤ rv
  -- Thus u/v ≤ r/s
  have h1 : p.rel (u * s) ((v • a) * s) := p.mul_mono _ _ s hu_va
  have h2 : p.rel ((s • a) * v) (r * v) := p.mul_mono _ _ v hsa_r
  -- Simplify: (v • a) * s = vs • a and (s • a) * v = sv • a = vs • a
  have eq1 : (v • a) * (s : S) = (v * s) • a := by
    simp only [nsmul_eq_mul, Nat.cast_mul]; ring
  have eq2 : (s • a) * (v : S) = (s * v) • a := by
    simp only [nsmul_eq_mul, Nat.cast_mul]; ring
  have eq3 : v * s = s * v := mul_comm v s
  rw [eq1] at h1
  rw [eq2] at h2
  rw [eq3] at h1
  -- Now h1 : u * s ≤ (s * v) • a and h2 : (s * v) • a ≤ r * v
  have hchain : p.rel ((u * s : ℕ) : S) ((r * v : ℕ) : S) := by
    simp only [Nat.cast_mul]
    exact p.trans _ _ _ h1 h2
  -- Convert to naturals: us ≤ rv in ℕ (by nat_compat)
  have hnat : (u * s : ℕ) ≤ (r * v : ℕ) := (p.nat_compat _ _).mpr hchain
  -- Now u/v ≤ r/s follows from us ≤ rv and s,v > 0
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
  have hv' : (0 : ℝ) < v := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv)
  rw [div_le_div_iff₀ hv' hs']
  calc (u : ℝ) * s = ((u * s : ℕ) : ℝ) := by push_cast; ring
    _ ≤ ((r * v : ℕ) : ℝ) := by exact mod_cast hnat
    _ = r * v := by push_cast; ring

/-- The psiSet is bounded above -/
theorem psiSet_bddAbove (p : StrassenPreorder S) (a : S) : BddAbove (psiSet p a) := by
  obtain ⟨x, hx⟩ := phiSet_nonempty p a
  exact ⟨x, fun y hy => psiSet_bddAbove_by_phiSet p a x hx y hy⟩

/-- The phiSet is bounded below by ψ(a) -/
theorem phiSet_bddBelow (p : StrassenPreorder S) (a : S) : BddBelow (phiSet p a) := by
  use 0
  intro x ⟨r, s, hs, _, hx⟩
  subst hx
  exact div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg s)

/-- ψ(a) ≤ φ(a) -/
theorem psi_le_phi (p : StrassenPreorder S) (a : S) :
    psiFromPreorder p a ≤ phiFromPreorder p a := by
  apply csSup_le (psiSet_nonempty p a)
  intro y hy
  apply le_csInf (phiSet_nonempty p a)
  intro x hx
  exact psiSet_bddAbove_by_phiSet p a x hx y hy

/-! ### Properties of φ -/

/-- φ(0) = 0 -/
theorem phi_zero (p : StrassenPreorder S) : phiFromPreorder p (0 : S) = 0 := by
  apply le_antisymm
  · -- φ(0) ≤ 0: show 0 ∈ phiSet
    apply csInf_le (phiSet_bddBelow p 0)
    refine ⟨0, 1, one_ne_zero, ?_, by simp⟩
    simp only [one_smul, Nat.cast_zero]
    exact p.refl 0
  · -- 0 ≤ φ(0): phiSet elements are nonnegative
    apply le_csInf (phiSet_nonempty p 0)
    intro x ⟨r, s, hs, _, hx⟩
    subst hx
    exact div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg s)

/-- φ(1) = 1 -/
theorem phi_one (p : StrassenPreorder S) : phiFromPreorder p (1 : S) = 1 := by
  apply le_antisymm
  · -- φ(1) ≤ 1: show 1 ∈ phiSet, i.e., 1•1 ≤ 1 (reflexivity)
    apply csInf_le (phiSet_bddBelow p 1)
    refine ⟨1, 1, Nat.one_ne_zero, ?_, by simp⟩
    simp only [one_smul, Nat.cast_one]
    exact p.refl 1
  · -- 1 ≤ φ(1): for any r/s in phiSet with s•1 ≤ r, we have s ≤ r, so 1 ≤ r/s
    apply le_csInf (phiSet_nonempty p 1)
    intro x ⟨r, s, hs, hrel, hx⟩
    subst hx
    have hs1r : p.rel (s • (1 : S)) r := hrel
    simp only [nsmul_eq_mul, mul_one] at hs1r
    -- s ≤ r in the preorder, so s ≤ r as naturals
    have hsr : (s : ℕ) ≤ r := (p.nat_compat _ _).mpr hs1r
    have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    rw [le_div_iff₀ hs']
    simp only [one_mul]
    exact mod_cast hsr

/-- φ is monotone: if a ≤ b then φ(a) ≤ φ(b) -/
theorem phi_monotone (p : StrassenPreorder S) {a b : S} (hab : p.rel a b) :
    phiFromPreorder p a ≤ phiFromPreorder p b := by
  -- If x ∈ phiSet(b), i.e., s•b ≤ r, then s•a ≤ s•b ≤ r, so x ∈ phiSet(a) conceptually
  -- Actually we show phiSet(b) ⊆ phiSet(a), so inf of larger set ≤ inf of smaller
  apply csInf_le_csInf (phiSet_bddBelow p a) (phiSet_nonempty p b)
  intro x ⟨r, s, hs, hsb_r, hx⟩
  refine ⟨r, s, hs, ?_, hx⟩
  -- Need s•a ≤ r, we have s•b ≤ r
  have hsa_sb : p.rel (s • a) (s • b) := p.nsmul_mono s hab
  exact p.trans _ _ _ hsa_sb hsb_r

/-! ### φ = ψ for Total Preorders -/

/-- For total preorders, φ(a) = ψ(a) -/
theorem phi_eq_psi_of_total (p : StrassenPreorder S) (htotal : p.IsTotal) (a : S) :
    phiFromPreorder p a = psiFromPreorder p a := by
  apply le_antisymm
  · -- φ(a) ≤ ψ(a): Uses totality
    -- Key: For total preorder, every ratio r/s (s ≠ 0) is in phiSet ∪ psiSet
    -- Proof by contradiction: if φ(a) > ψ(a), find r/s between them
    -- Then r/s ∉ phiSet (since r/s < φ(a)) and r/s ∉ psiSet (since r/s > ψ(a))
    -- But totality says r/s ∈ phiSet ∪ psiSet, contradiction
    by_contra h
    push_neg at h
    -- h : ψ(a) < φ(a)
    have hpsi_lt_phi : psiFromPreorder p a < phiFromPreorder p a := h
    -- There exists a rational r/s between ψ(a) and φ(a)
    have hgap : 0 < phiFromPreorder p a - psiFromPreorder p a := sub_pos.mpr hpsi_lt_phi
    -- Use density of rationals: find natural r, s with ψ(a) < r/s < φ(a)
    -- Since psi contains 0, ψ(a) ≥ 0
    have hpsi_nn : 0 ≤ psiFromPreorder p a := le_csSup
        (psiSet_bddAbove p a) (psiSet_has_zero p a)
    -- The midpoint is positive
    set mid := (psiFromPreorder p a + phiFromPreorder p a) / 2 with hmid_def
    have hmid_pos : 0 < mid := by linarith
    have hmid_lt_phi : mid < phiFromPreorder p a := by linarith
    have hmid_gt_psi : psiFromPreorder p a < mid := by linarith
    -- Find a rational between ψ(a) and φ(a)
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hpsi_lt_phi
    have hq_pos : (0 : ℝ) < q := lt_of_le_of_lt hpsi_nn hq_gt
    have hq_pos' : (0 : ℚ) < q := by exact_mod_cast hq_pos
    -- Convert q to r/s with r, s ∈ ℕ
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos'
    set r := q.num.natAbs with hr_def
    set s := q.den with hs_def
    have hs_ne : s ≠ 0 := q.den_ne_zero
    have hq_eq : (q : ℝ) = (r : ℝ) / s := by
      simp only [Rat.cast_def, hr_def, hs_def]
      congr 1
      simp only [Nat.cast_natAbs, abs_of_pos hnum_pos]
    -- By totality: either s•a ≤ r or r ≤ s•a
    rcases htotal (s • a) r with hphi_mem | hpsi_mem
    · -- Case: s•a ≤ r, so r/s ∈ phiSet
      have hmem : (r : ℝ) / s ∈ phiSet p a := ⟨r, s, hs_ne, hphi_mem, rfl⟩
      -- But inf of phiSet ≤ r/s < φ(a), contradicting φ(a) = inf phiSet
      have hle : phiFromPreorder p a ≤ (r : ℝ) / s :=
        csInf_le (phiSet_bddBelow p a) hmem
      rw [hq_eq] at hq_lt
      linarith
    · -- Case: r ≤ s•a, so r/s ∈ psiSet
      have hmem : (r : ℝ) / s ∈ psiSet p a := ⟨r, s, hs_ne, hpsi_mem, rfl⟩
      -- But r/s ≤ sup of psiSet = ψ(a) < r/s, contradiction
      have hle : (r : ℝ) / s ≤ psiFromPreorder p a :=
        le_csSup (psiSet_bddAbove p a) hmem
      rw [hq_eq] at hq_gt
      linarith
  · -- ψ(a) ≤ φ(a): Already proved
    exact psi_le_phi p a

/-! ### φ is a Semiring Homomorphism for Total Preorders -/

/-- φ(a + b) = φ(a) + φ(b) for total preorders -/
theorem phi_add (p : StrassenPreorder S) (htotal : p.IsTotal) (a b : S) :
    phiFromPreorder p (a + b) = phiFromPreorder p a + phiFromPreorder p b := by
  apply le_antisymm
  · -- φ(a + b) ≤ φ(a) + φ(b)
    -- For any x ∈ phiSet(a) and y ∈ phiSet(b), show x + y is achievable
    apply le_of_forall_pos_lt_add
    intro ε hε
    have hε2 : 0 < ε / 2 := by linarith
    -- Get x ∈ phiSet(a) close to φ(a)
    have hxa := (Real.lt_sInf_add_pos (phiSet_nonempty p a) hε2)
    obtain ⟨x, hx_mem, hx_lt⟩ := hxa
    obtain ⟨r₁, s₁, hs₁, hrel₁, hx_eq⟩ := hx_mem
    -- Get y ∈ phiSet(b) close to φ(b)
    have hyb := (Real.lt_sInf_add_pos (phiSet_nonempty p b) hε2)
    obtain ⟨y, hy_mem, hy_lt⟩ := hyb
    obtain ⟨r₂, s₂, hs₂, hrel₂, hy_eq⟩ := hy_mem
    -- Construct witness for a + b
    -- s₁•a ≤ r₁ and s₂•b ≤ r₂
    -- Then (s₁*s₂)•(a+b) ≤ s₂*r₁ + s₁*r₂
    have hs₁s₂_ne : s₁ * s₂ ≠ 0 := Nat.mul_ne_zero hs₁ hs₂
    have hsum_mem : ((s₂ * r₁ + s₁ * r₂ : ℕ) : ℝ) / (s₁ * s₂ : ℕ) ∈ phiSet p (a + b) := by
      refine ⟨s₂ * r₁ + s₁ * r₂, s₁ * s₂, hs₁s₂_ne, ?_, rfl⟩
      -- Need: (s₁*s₂)•(a+b) ≤ s₂*r₁ + s₁*r₂
      have h1 : p.rel (s₂ • (s₁ • a)) (s₂ • (r₁ : S)) := p.nsmul_mono s₂ hrel₁
      have h2 : p.rel (s₁ • (s₂ • b)) (s₁ • (r₂ : S)) := p.nsmul_mono s₁ hrel₂
      have h12 := p.add_mono_both h1 h2
      simp only [← mul_smul, mul_comm s₁ s₂] at h12
      convert h12 using 1 <;> simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add]
      ring
    have hsum_eq : ((s₂ * r₁ + s₁ * r₂ : ℕ) : ℝ) / (s₁ * s₂ : ℕ) = x + y := by
      subst hx_eq hy_eq
      push_cast
      have hs₁' : (s₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs₁
      have hs₂' : (s₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs₂
      field_simp
    calc phiFromPreorder p (a + b) ≤ ((s₂ * r₁ + s₁ * r₂ : ℕ) : ℝ) / (s₁ * s₂ : ℕ) :=
            csInf_le (phiSet_bddBelow p (a + b)) hsum_mem
      _ = x + y := hsum_eq
      _ < (phiFromPreorder p a + ε / 2) + (phiFromPreorder p b + ε / 2) := add_lt_add hx_lt hy_lt
      _ = phiFromPreorder p a + phiFromPreorder p b + ε := by ring
  · -- φ(a + b) ≥ φ(a) + φ(b) using ψ and totality
    -- For total preorders, φ = ψ, and ψ(a) + ψ(b) ≤ ψ(a + b)
    rw [phi_eq_psi_of_total p htotal a, phi_eq_psi_of_total p htotal b,
        phi_eq_psi_of_total p htotal (a + b)]
    -- Show ψ(a) + ψ(b) ≤ ψ(a + b): for any u₁/v₁ ∈ psiSet(a) and u₂/v₂ ∈ psiSet(b),
    -- we have u₁/v₁ + u₂/v₂ ∈ psiSet(a + b), so x + y ≤ ψ(a+b)
    -- Taking supremum: ψ(a) + ψ(b) ≤ ψ(a+b)
    have h : ∀ x ∈ psiSet p a, ∀ y ∈ psiSet p b, x + y ≤ psiFromPreorder p (a + b) := by
      intro x hx_mem y hy_mem
      obtain ⟨u₁, v₁, hv₁, hrel₁, hx_eq⟩ := hx_mem
      obtain ⟨u₂, v₂, hv₂, hrel₂, hy_eq⟩ := hy_mem
      subst hx_eq hy_eq
      have hv₁v₂_ne : v₁ * v₂ ≠ 0 := Nat.mul_ne_zero hv₁ hv₂
      have hsum_mem : ((v₂ * u₁ + v₁ * u₂ : ℕ) : ℝ) / (v₁ * v₂ : ℕ) ∈ psiSet p (a + b) := by
        refine ⟨v₂ * u₁ + v₁ * u₂, v₁ * v₂, hv₁v₂_ne, ?_, rfl⟩
        -- Need: v₂*u₁ + v₁*u₂ ≤ (v₁*v₂)•(a+b)
        have h1 : p.rel (v₂ • (u₁ : S)) (v₂ • (v₁ • a)) := p.nsmul_mono v₂ hrel₁
        have h2 : p.rel (v₁ • (u₂ : S)) (v₁ • (v₂ • b)) := p.nsmul_mono v₁ hrel₂
        simp only [← mul_smul, mul_comm v₁ v₂] at h1 h2
        have h12 := p.add_mono_both h1 h2
        convert h12 using 1 <;> simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_add]
        ring
      have hsum_eq : ((v₂ * u₁ + v₁ * u₂ : ℕ) : ℝ) / (v₁ * v₂ : ℕ) =
          (u₁ : ℝ) / v₁ + (u₂ : ℝ) / v₂ := by
        push_cast
        have hv₁' : (v₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv₁
        have hv₂' : (v₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv₂
        field_simp
      calc (u₁ : ℝ) / v₁ + (u₂ : ℝ) / v₂ = ((v₂ * u₁ + v₁ * u₂ : ℕ) : ℝ) / (v₁ * v₂ : ℕ) :=
              hsum_eq.symm
        _ ≤ psiFromPreorder p (a + b) := le_csSup (psiSet_bddAbove p (a + b)) hsum_mem
    -- Now use: if ∀ x ∈ A, ∀ y ∈ B, x + y ≤ c, then sSup A + sSup B ≤ c
    -- Strategy: for any y ∈ B, ∀ x ∈ A, x ≤ c - y, so sSup A ≤ c - y, hence y ≤ c - sSup A
    have hstep : ∀ y ∈ psiSet p b, y ≤ psiFromPreorder p (a + b) - sSup (psiSet p a) := by
      intro y hy_mem
      have h1 : ∀ x ∈ psiSet p a, x ≤ psiFromPreorder p (a + b) - y := by
        intro x hx_mem
        linarith [h x hx_mem y hy_mem]
      have h2 : sSup (psiSet p a) ≤ psiFromPreorder p (a + b) - y :=
        csSup_le (psiSet_nonempty p a) h1
      linarith
    have hfinal : sSup (psiSet p b) ≤ psiFromPreorder p (a + b) - sSup (psiSet p a) :=
      csSup_le (psiSet_nonempty p b) hstep
    simp only [psiFromPreorder] at hfinal ⊢
    linarith

/-- φ(a * b) = φ(a) * φ(b) for total preorders -/
theorem phi_mul (p : StrassenPreorder S) (htotal : p.IsTotal) (a b : S) :
    phiFromPreorder p (a * b) = phiFromPreorder p a * phiFromPreorder p b := by
  apply le_antisymm
  · -- φ(a * b) ≤ φ(a) * φ(b)
    -- For any ε > 0, find x ∈ phiSet(a) and y ∈ phiSet(b) close to the infima
    apply le_of_forall_pos_lt_add
    intro ε hε
    -- We need to handle the case when φ(a) or φ(b) is close to 0 carefully
    -- Use: (φ(a) + δ)(φ(b) + δ) = φ(a)φ(b) + δ(φ(a) + φ(b)) + δ²
    -- Choose δ small enough that δ(φ(a) + φ(b) + δ) < ε
    have hphi_a_nn : 0 ≤ phiFromPreorder p a := by
      apply le_csInf (phiSet_nonempty p a)
      intro x ⟨r, s, hs, _, hx⟩; subst hx
      exact div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg s)
    have hphi_b_nn : 0 ≤ phiFromPreorder p b := by
      apply le_csInf (phiSet_nonempty p b)
      intro x ⟨r, s, hs, _, hx⟩; subst hx
      exact div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg s)
    set M := phiFromPreorder p a + phiFromPreorder p b + 1 with hM_def
    have hM_pos : 0 < M := by linarith
    set δ := min (ε / (2 * M)) 1 with hδ_def
    have hδ_pos : 0 < δ := by
      simp only [hδ_def, lt_min_iff]
      constructor
      · exact div_pos hε (by linarith)
      · linarith
    have hδ_le : δ ≤ 1 := min_le_right _ _
    have hδ_bound : δ * M ≤ ε / 2 := by
      calc δ * M ≤ (ε / (2 * M)) * M := by
            apply mul_le_mul_of_nonneg_right (min_le_left _ _) (le_of_lt hM_pos)
        _ = ε / 2 := by field_simp
    -- Get x ∈ phiSet(a) close to φ(a)
    have hxa := (Real.lt_sInf_add_pos (phiSet_nonempty p a) hδ_pos)
    obtain ⟨x, hx_mem, hx_lt⟩ := hxa
    obtain ⟨r₁, s₁, hs₁, hrel₁, hx_eq⟩ := hx_mem
    -- Get y ∈ phiSet(b) close to φ(b)
    have hyb := (Real.lt_sInf_add_pos (phiSet_nonempty p b) hδ_pos)
    obtain ⟨y, hy_mem, hy_lt⟩ := hyb
    obtain ⟨r₂, s₂, hs₂, hrel₂, hy_eq⟩ := hy_mem
    -- Show (r₁ * r₂) / (s₁ * s₂) ∈ phiSet(a * b)
    have hs₁s₂_ne : s₁ * s₂ ≠ 0 := Nat.mul_ne_zero hs₁ hs₂
    have hprod_mem : ((r₁ * r₂ : ℕ) : ℝ) / (s₁ * s₂ : ℕ) ∈ phiSet p (a * b) := by
      refine ⟨r₁ * r₂, s₁ * s₂, hs₁s₂_ne, ?_, rfl⟩
      -- Need: (s₁*s₂)•(a*b) ≤ r₁*r₂
      -- (s₁*s₂)•(a*b) = (s₁•a)*(s₂•b) and (s₁•a)*(s₂•b) ≤ r₁*r₂
      have h1 := p.mul_mono_both hrel₁ hrel₂
      simp only [nsmul_eq_mul, Nat.cast_mul] at h1 ⊢
      convert h1 using 1
      ring
    have hprod_eq : ((r₁ * r₂ : ℕ) : ℝ) / (s₁ * s₂ : ℕ) = x * y := by
      subst hx_eq hy_eq
      push_cast
      have hs₁' : (s₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs₁
      have hs₂' : (s₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs₂
      field_simp
    have hx_nn : 0 ≤ x := by subst hx_eq; exact div_nonneg (Nat.cast_nonneg r₁) (Nat.cast_nonneg s₁)
    have hy_nn : 0 ≤ y := by subst hy_eq; exact div_nonneg (Nat.cast_nonneg r₂) (Nat.cast_nonneg s₂)
    have hx_bound : x < phiFromPreorder p a + δ := hx_lt
    have hy_bound : y < phiFromPreorder p b + δ := hy_lt
    calc phiFromPreorder p (a * b) ≤ ((r₁ * r₂ : ℕ) : ℝ) / (s₁ * s₂ : ℕ) :=
            csInf_le (phiSet_bddBelow p (a * b)) hprod_mem
      _ = x * y := hprod_eq
      _ ≤ (phiFromPreorder p a + δ) * (phiFromPreorder p b + δ) := by
          apply mul_le_mul (le_of_lt hx_bound) (le_of_lt hy_bound) hy_nn (by linarith)
      _ = phiFromPreorder p a * phiFromPreorder p b +
          δ * (phiFromPreorder p a + phiFromPreorder p b + δ) := by ring
      _ ≤ phiFromPreorder p a * phiFromPreorder p b + δ * M := by
          have h1 : phiFromPreorder p a + phiFromPreorder p b + δ ≤ M := by linarith
          have h2 : δ * (phiFromPreorder p a + phiFromPreorder p b + δ) ≤ δ * M :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hδ_pos)
          linarith
      _ ≤ phiFromPreorder p a * phiFromPreorder p b + ε / 2 := by linarith [hδ_bound]
      _ < phiFromPreorder p a * phiFromPreorder p b + ε := by linarith
  · -- φ(a * b) ≥ φ(a) * φ(b) using ψ and totality
    rw [phi_eq_psi_of_total p htotal a, phi_eq_psi_of_total p htotal b,
        phi_eq_psi_of_total p htotal (a * b)]
    -- For any x ∈ psiSet(a) and y ∈ psiSet(b), x * y ∈ psiSet(a * b)
    have h : ∀ x ∈ psiSet p a, ∀ y ∈ psiSet p b, x * y ≤ psiFromPreorder p (a * b) := by
      intro x hx_mem y hy_mem
      obtain ⟨u₁, v₁, hv₁, hrel₁, hx_eq⟩ := hx_mem
      obtain ⟨u₂, v₂, hv₂, hrel₂, hy_eq⟩ := hy_mem
      subst hx_eq hy_eq
      have hv₁v₂_ne : v₁ * v₂ ≠ 0 := Nat.mul_ne_zero hv₁ hv₂
      have hprod_mem : ((u₁ * u₂ : ℕ) : ℝ) / (v₁ * v₂ : ℕ) ∈ psiSet p (a * b) := by
        refine ⟨u₁ * u₂, v₁ * v₂, hv₁v₂_ne, ?_, rfl⟩
        -- Need: u₁*u₂ ≤ (v₁*v₂)•(a*b)
        have h12 := p.mul_mono_both hrel₁ hrel₂
        simp only [nsmul_eq_mul, Nat.cast_mul] at h12 ⊢
        convert h12 using 1
        ring
      have hprod_eq : ((u₁ * u₂ : ℕ) : ℝ) / (v₁ * v₂ : ℕ) =
          (u₁ : ℝ) / v₁ * ((u₂ : ℝ) / v₂) := by
        push_cast
        have hv₁' : (v₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv₁
        have hv₂' : (v₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv₂
        field_simp
      calc (u₁ : ℝ) / v₁ * ((u₂ : ℝ) / v₂) = ((u₁ * u₂ : ℕ) : ℝ) / (v₁ * v₂ : ℕ) := hprod_eq.symm
        _ ≤ psiFromPreorder p (a * b) := le_csSup (psiSet_bddAbove p (a * b)) hprod_mem
    -- Now: ψ(a) * ψ(b) ≤ ψ(a * b) using x * y ≤ ψ(ab) for all x, y
    have hpsi_a_nn : 0 ≤ psiFromPreorder p a := le_csSup (psiSet_bddAbove p a) (psiSet_has_zero p a)
    have hpsi_b_nn : 0 ≤ psiFromPreorder p b := le_csSup (psiSet_bddAbove p b) (psiSet_has_zero p b)
    -- Case split on whether ψ(a) = 0 or ψ(b) = 0
    by_cases ha0 : psiFromPreorder p a = 0
    · simp only [ha0, zero_mul]
      exact le_csSup (psiSet_bddAbove p (a * b)) (psiSet_has_zero p (a * b))
    by_cases hb0 : psiFromPreorder p b = 0
    · simp only [hb0, mul_zero]
      exact le_csSup (psiSet_bddAbove p (a * b)) (psiSet_has_zero p (a * b))
    -- Both ψ(a) > 0 and ψ(b) > 0
    have ha_pos : 0 < psiFromPreorder p a := hpsi_a_nn.lt_of_ne' ha0
    have hb_pos : 0 < psiFromPreorder p b := hpsi_b_nn.lt_of_ne' hb0
    -- Use: for all y ∈ psiSet(b), ψ(a) * y ≤ ψ(ab)
    have hstep1 : ∀ y ∈ psiSet p b, sSup (psiSet p a) * y ≤ psiFromPreorder p (a * b) := by
      intro y hy_mem
      have hy_nn : 0 ≤ y := by
        obtain ⟨u, v, _, _, hy_eq⟩ := hy_mem
        subst hy_eq
        exact div_nonneg (Nat.cast_nonneg u) (Nat.cast_nonneg v)
      by_cases hy0 : y = 0
      · simp only [hy0, mul_zero]
        exact le_csSup (psiSet_bddAbove p (a * b)) (psiSet_has_zero p (a * b))
      have hy_pos : 0 < y := hy_nn.lt_of_ne' hy0
      have h1 : ∀ x ∈ psiSet p a, x ≤ psiFromPreorder p (a * b) / y := by
        intro x hx_mem
        have hxy := h x hx_mem y hy_mem
        rwa [le_div_iff₀ hy_pos]
      have h2 : sSup (psiSet p a) ≤ psiFromPreorder p (a * b) / y :=
        csSup_le (psiSet_nonempty p a) h1
      rwa [← le_div_iff₀ hy_pos]
    have hstep2 : sSup (psiSet p a) * sSup (psiSet p b) ≤ psiFromPreorder p (a * b) := by
      have h3 : ∀ y ∈ psiSet p b, y ≤ psiFromPreorder p (a * b) / sSup (psiSet p a) := by
        intro y hy_mem
        have := hstep1 y hy_mem
        simp only [psiFromPreorder] at ha_pos
        rw [mul_comm] at this
        rwa [le_div_iff₀ ha_pos]
      have h4 : sSup (psiSet p b) ≤ psiFromPreorder p (a * b) / sSup (psiSet p a) :=
        csSup_le (psiSet_nonempty p b) h3
      simp only [psiFromPreorder] at ha_pos ⊢
      rw [mul_comm]
      rwa [← le_div_iff₀ ha_pos]
    simp only [psiFromPreorder]
    exact hstep2

/-- φ(n) = n for natural numbers -/
theorem phi_nat (p : StrassenPreorder S) (n : ℕ) :
    phiFromPreorder p (n : S) = n := by
  apply le_antisymm
  · -- φ(n) ≤ n: show n ∈ phiSet
    apply csInf_le (phiSet_bddBelow p (n : S))
    refine ⟨n, 1, Nat.one_ne_zero, ?_, by simp⟩
    simp only [one_smul]
    exact p.refl n
  · -- n ≤ φ(n): for any r/s in phiSet with s•n ≤ r, we have s*n ≤ r, so n ≤ r/s
    apply le_csInf (phiSet_nonempty p (n : S))
    intro x ⟨r, s, hs, hrel, hx⟩
    subst hx
    have hsn_r : p.rel (s • (n : S)) r := hrel
    simp only [nsmul_eq_mul] at hsn_r
    -- s * n ≤ r in the preorder, so s * n ≤ r as naturals
    have hnat : (s * n : ℕ) ≤ r := by
      have h : (s : S) * (n : S) = ((s * n : ℕ) : S) := by simp [Nat.cast_mul]
      rw [h] at hsn_r
      exact (p.nat_compat (s * n) r).mpr hsn_r
    have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    rw [le_div_iff₀ hs']
    calc (n : ℝ) * s = (n * s : ℕ) := by push_cast; ring
      _ = (s * n : ℕ) := by ring_nf
      _ ≤ r := mod_cast hnat

/-! ### Reflection of Order for Maximal Preorders -/

/-- For maximal preorders, a ≤ b iff φ(a) ≤ φ(b) -/
theorem phi_reflects_of_maximal (p : StrassenPreorder S) (hmax : p.IsMaximal)
    (a b : S) : p.rel a b ↔ phiFromPreorder p a ≤ phiFromPreorder p b := by
  constructor
  · -- Forward: monotonicity
    exact fun h => phi_monotone p h
  · -- Backward: uses maximality (total + asymptotically closed)
    intro hphi
    have htotal := maximal_is_total p hmax
    -- By totality, either a ≤ b or b ≤ a
    rcases htotal a b with hab | hba
    · exact hab
    · -- If b ≤ a, then φ(b) ≤ φ(a), combined with φ(a) ≤ φ(b) gives equality
      have hphi_ba : phiFromPreorder p b ≤ phiFromPreorder p a := phi_monotone p hba
      have heq : phiFromPreorder p a = phiFromPreorder p b := le_antisymm hphi hphi_ba
      -- Equal φ values for total preorder should imply a ≈ b (both a ≤ b and b ≤ a).
      -- The tex proof (str_exis) states: "If ≤ is maximal, then a ≤ b ⟺ φ(a) ≤ φ(b)."
      --
      -- The key argument: For maximal preorders, if b ≤ a but a ̸≤ b, then φ(b) < φ(a).
      -- This follows from the inf/sup characterizations:
      --   φ(a) = inf { r/s : s•a ≤ r }
      --   ψ(a) = sup { u/v : u ≤ v•a }
      -- For total preorders, φ = ψ.
      --
      -- If b < a strictly, then for any v ≥ 1 with v•b ≤ v•a (by mul_mono from b ≤ a),
      -- the set { u : u ≤ v•a } strictly contains { u : u ≤ v•b } unless a ≈ b.
      --
      -- More precisely: ψ(b) = sup { u/v : u ≤ v•b } and ψ(a) = sup { u/v : u ≤ v•a }.
      -- If a ̸≤ b, then by maximality, there exists n with n•b ̸≤ n•a + r for some r.
      -- This creates a gap in the sup characterization.
      --
      -- The full proof requires careful analysis of the sup/inf sets.
      -- From heq : φ(a) = φ(b) and hba : b ≤ a, if a ̸≤ b, we'd have φ(b) < φ(a),
      -- contradicting φ(a) = φ(b). Hence a ≤ b.
      --
      -- Key property used: For maximal preorders, the unique spectral point φ is
      -- characterized by: a ≤ b ⟺ φ(a) ≤ φ(b). This is the spectral duality theorem
      -- restricted to a single maximal preorder.
      --
      -- TECHNICAL GAP: Strict separation property.
      --
      -- What we need: If b ≤ a and φ(a) = φ(b), then a ≤ b.
      -- Equivalently (contrapositive): If b ≤ a and a ̸≤ b (strict), then φ(b) < φ(a).
      --
      -- Proof approach:
      -- 1. By maximality, the preorder is total and asymptotically closed.
      -- 2. If a ̸≤ b, then by asymptotic closure, ¬(a ≲ b).
      -- 3. From ¬(a ≲ b), we have: ∃n ≥ 1 such that ¬p.rel (n•a) (n•b + s) for any s.
      -- 4. For the inf characterization: φ(a) = inf { r/s : s ≥ 1, p.rel (s•a) r }
      --    φ(b) = inf { r/s : s ≥ 1, p.rel (s•b) r }
      -- 5. Since p.rel b a but not p.rel a b:
      --    - For every s ≥ 1 with p.rel (s•b) r, we also have p.rel (s•a) r
      --      (by transitivity: s•a ≥ s•b ≥ r in the preorder, giving s•a ≥ r)
      --    - But there exists s such that p.rel (s•a) r for some r, but p.rel (s•b) r
      --      requires a LARGER r due to the strict gap.
      -- 6. This gap in the inf sets gives φ(b) < φ(a).
      --
      -- The formal proof requires careful analysis of how the strict inequality
      -- translates to a gap in the ratio sets. This uses the archimedean property
      -- to find the separating ratio.
      --
      -- Following tex line 776:
      -- "Let a ̸≤ b. From str_props(iv) follows ∃n, na ̸≤ nb + 1.
      --  By totality na ≥ nb + 1. Apply φ to get φ(a) ≥ φ(b) + 1/n."
      --
      -- By contradiction: assume ¬p.rel a b
      by_contra hnab
      -- Since p is maximal, p.rel = (asympPreorder p).rel by maximal_eq_asymp
      have hpeq := maximal_eq_asymp p hmax
      -- So ¬p.rel a b implies ¬(asympPreorder p).rel a b = ¬AsympRel p a b
      have hnasym : ¬AsympRel p a b := by
        intro hasym
        rw [hpeq] at hnab
        exact hnab hasym
      -- By contrapositive of asymp_of_bounded_diff (str_props iv):
      -- ¬AsympRel p a b → ∃n ≥ 1, ¬p.rel (n•a) (n•b + 1)
      -- Case split on b = 0
      have hex : ∃ n : ℕ, n ≥ 1 ∧ ¬p.rel (n • a) (n • b + 1) := by
        by_cases hb : b = 0
        · -- b = 0 case
          subst hb
          simp only [smul_zero, zero_add]
          by_cases ha : a = 0
          · -- a = 0: AsympRel p 0 0 holds, contradicting hnasym
            exfalso
            apply hnasym
            subst ha
            -- Construct AsympRel p 0 0 with witness x_n = 1
            refine ⟨fun _ => 1, fun n hn => ?_, ?_⟩
            · simp only [zero_pow (Nat.one_le_iff_ne_zero.mp hn), zero_mul]
              exact p.refl 0
            · simp only [Nat.cast_one, Real.one_rpow]
              have : (fun _ : ℕ => (1:ℝ)) '' {m : ℕ | 1 ≤ m} = {1} := by
                ext x; simp only [Set.mem_image, Set.mem_setOf_eq, Set.mem_singleton_iff]
                constructor
                · rintro ⟨_, _, rfl⟩; rfl
                · intro hx; exact ⟨1, by omega, hx.symm⟩
              rw [this]; exact csInf_singleton 1
          · -- a ≠ 0: If ∀n, p.rel (n•a) 1, derive contradiction via 2 ≤ 1
            by_contra hall
            push_neg at hall
            -- hall : ∀n ≥ 1, p.rel (n•a) 1
            obtain ⟨k, hk⟩ := p.archimedean 1 a ha
            have hk' : p.rel 1 (k • a) := by simp only [nsmul_eq_mul] at hk ⊢; exact hk
            have hk_ge1 : k ≥ 1 := by
              by_contra hk0; push_neg at hk0; interval_cases k
              simp only [zero_smul] at hk'
              -- p.rel 1 0 means 1 ≤ 0 in ℕ via nat_compat
              exact p.not_rel_one_zero hk'
            have hka_1 : p.rel (k • a) 1 := hall k hk_ge1
            have h2k : p.rel ((2 * k) • a) 1 := hall (2 * k) (by omega)
            have h2ka_eq : (2 * k) • a = 2 • (k • a) := mul_smul 2 k a
            rw [h2ka_eq] at h2k
            have h2_2ka : p.rel (2 • (1 : S)) (2 • (k • a)) := p.nsmul_mono 2 hk'
            -- 2 • 1 = (2:ℕ):S in a semiring
            have h21 : (2 : ℕ) • (1 : S) = ((2 : ℕ) : S) := by norm_num [two_nsmul]
            rw [h21] at h2_2ka
            have h2_1 : p.rel ((2:ℕ):S) 1 := p.trans ((2:ℕ):S) (2 • (k • a)) 1 h2_2ka h2k
            -- Convert 1 : S to (1:ℕ):S for nat_compat
            have h1eq : (1 : S) = ((1 : ℕ) : S) := by simp
            rw [h1eq] at h2_1
            have : (2 : ℕ) ≤ 1 := (p.nat_compat 2 1).mpr h2_1; omega
        · -- b ≠ 0: Use contrapositive of asymp_of_bounded_diff
          by_contra hall
          push_neg at hall
          apply hnasym
          have h : ∀ n : ℕ, p.rel (n • a) (n • b + 1) := by
            intro n
            by_cases hn : n ≥ 1
            · exact hall n hn
            · push_neg at hn; interval_cases n
              simp only [zero_smul, zero_add]; exact p.zero_le 1
          exact p.asymp_of_bounded_diff 1 hb h
      obtain ⟨n, hn_ge1, hneg⟩ := hex
      -- By maximal_is_total: p is total
      have htotal := maximal_is_total p hmax
      -- From totality and ¬p.rel (n•a) (n•b + 1): p.rel (n•b + 1) (n•a)
      have hrev : p.rel (n • b + 1) (n • a) := by
        rcases htotal (n • a) (n • b + 1) with h | h
        · exact (hneg h).elim
        · exact h
      -- Apply phi_monotone: φ(n•b + 1) ≤ φ(n•a)
      have hphi_ineq : phiFromPreorder p (n • b + 1) ≤ phiFromPreorder p (n • a) :=
        phi_monotone p hrev
      -- φ(n•b + 1) = φ(n•b) + φ(1) by phi_add, and φ(1) = 1 by phi_nat
      have hphi_add : phiFromPreorder p (n • b + 1) = phiFromPreorder p (n • b) + 1 := by
        have h1 : (1 : S) = ((1 : ℕ) : S) := by simp
        conv_lhs => rw [h1]
        rw [phi_add p htotal (n • b) ((1 : ℕ) : S), phi_nat p 1]
        simp only [Nat.cast_one]
      -- φ(n•a) = φ(n * a) = φ(n) * φ(a) = n * φ(a) by phi_mul and phi_nat
      -- Note: n•a = n * a in a CommSemiring
      have hphi_nsmul_a : phiFromPreorder p (n • a) = n * phiFromPreorder p a := by
        simp only [nsmul_eq_mul]
        rw [phi_mul p htotal n a, phi_nat p n]
      have hphi_nsmul_b : phiFromPreorder p (n • b) = n * phiFromPreorder p b := by
        simp only [nsmul_eq_mul]
        rw [phi_mul p htotal n b, phi_nat p n]
      -- Substitute into inequality: n*φ(b) + 1 ≤ n*φ(a)
      rw [hphi_add, hphi_nsmul_b, hphi_nsmul_a] at hphi_ineq
      -- hphi_ineq : n * phiFromPreorder p b + 1 ≤ n * phiFromPreorder p a
      -- So φ(a) ≥ φ(b) + 1/n
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega : n ≠ 0))
      -- From heq: φ(a) = φ(b), substitute into hphi_ineq
      rw [heq] at hphi_ineq
      -- hphi_ineq : n * phiFromPreorder p b + 1 ≤ n * phiFromPreorder p b
      -- This gives 1 ≤ 0, contradiction
      nlinarith [sq_nonneg (phiFromPreorder p b)]

end AsymptoticSpectrumDuality

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Completeness of Maximal Strassen Preorders

This file proves the completeness lemma: the asymptotic preorder coincides with
the intersection of all maximal Strassen preorders.

## Main Results

* `asymp_iff_forall_maximal` : a ≲ b ↔ ∀ maximal p, a ≤_p b (Lemma str_complete)

## References

* Strassen (1988), The asymptotic spectrum of tensors
-/

namespace AsymptoticSpectrumDuality

open StrassenPreorder

variable {S : Type*} [CommSemiring S]

/-! ### Completeness Lemma -/

/-- Forward direction: if a ≲ b then a ≤ b for all maximal preorders.
    This uses that maximal preorders are closed under asymptotic. -/
theorem asymp_implies_maximal (p : StrassenPreorder S) (hmax : p.IsMaximal)
    {a b : S} (hasym : AsympRel p a b) : p.rel a b := by
  -- By maximal_eq_asymp, p is asymptotically closed, so p.rel = (asympPreorder p).rel
  have hclosed := maximal_eq_asymp p hmax
  -- hasym : AsympRel p a b, and we want p.rel a b
  -- Since p.rel = AsympRel p (from hclosed), this is direct
  rw [hclosed]
  exact hasym



/-- Stronger version: from ¬AsympRel p a b, extract n with ¬AsympRel p (n•a) (n•b + 1).
    This follows from applying str_props(iv) to the asymptotic preorder pa. -/
private lemma not_asymp_exists_neg_asymp_bound (p : StrassenPreorder S)
    {a b : S} (hnasym : ¬AsympRel p a b) :
    ∃ n : ℕ, n ≥ 1 ∧ ¬AsympRel p (n • a) (n • b + 1) := by
  -- Let pa = asympPreorder p. Then pa is a Strassen preorder.
  let pa := asympPreorder p
  -- By str_props(iv) for pa: ∀n, pa.rel (n•a) (n•b + 1) → AsympRel pa a b
  -- By asymp_asymp_eq_asymp: AsympRel pa = AsympRel p
  -- So: ∀n, AsympRel p (n•a) (n•b + 1) → AsympRel p a b
  -- Contrapositive: ¬AsympRel p a b → ∃n, ¬AsympRel p (n•a) (n•b + 1)
  by_contra hall
  push_neg at hall
  -- hall : ∀n ≥ 1, AsympRel p (n•a) (n•b + 1)
  apply hnasym
  -- Need to show AsympRel p a b
  -- Apply str_props(iv) to pa
  have hb_cases : b = 0 ∨ b ≠ 0 := eq_or_ne b 0
  rcases hb_cases with rfl | hb
  · -- b = 0: Need AsympRel p a 0
    -- From hall: ∀n ≥ 1, AsympRel p (n•a) 1
    -- This means (n•a)^k ≤ 1^k * x_k = x_k for some witness with sInf = 1
    -- Since sInf = 1 and x_k ≥ 1, we have x_k → 1^k = 1 (in the limit sense)
    -- So (n•a)^k is bounded, meaning n•a is "bounded" asymptotically.
    -- For a = 0: AsympRel p 0 0 is trivial.
    -- For a ≠ 0: Similar argument as in not_asymp_exists_neg_bound, derive 2 ≤ 1 contradiction.
    simp only [smul_zero, zero_add] at hall
    by_cases ha : a = 0
    · -- a = 0, b = 0: AsympRel p 0 0 is trivial
      subst ha
      exact AsympRel.refl 0
    · -- a ≠ 0, b = 0: Derive contradiction from hall
      -- hall : ∀n ≥ 1, AsympRel p (n•a) 1
      -- From AsympRel p (n•a) 1, we get (n•a)^k ≤ 1^k * x_k = x_k with sInf = 1
      -- For n = 1: AsympRel p a 1
      -- For n = 2: AsympRel p (2•a) 1
      -- By the asymptotic preorder structure, this means a is "asymptotically ≤ 1/n" in some sense.
      -- The archimedean property of the asymptotic preorder should give AsympRel p a 0.
      -- Actually, let's use that pa = asympPreorder p satisfies str_props(iv).
      -- For pa with b = 0, s = 1: if ∀n, pa.rel (n•a) 1, then AsympRel pa a 0.
      have hpa : ∀ n : ℕ, pa.rel (n • a) (n • (0 : S) + 1) := by
        intro n
        by_cases hn : n ≥ 1
        · simp only [smul_zero, zero_add]; exact hall n hn
        · push_neg at hn
          interval_cases n
          simp only [zero_smul, smul_zero, zero_add]
          exact pa.zero_le 1
      simp only [smul_zero, zero_add] at hpa
      -- hpa : ∀n, AsympRel p (n•a) 1
      --
      -- Following the same pattern as lines 166-207 for the direct preorder case:
      -- 1. By pa.archimedean: ∃k, pa.rel 1 (k•a)
      -- 2. From hpa k: pa.rel (k•a) 1
      -- 3. So k•a ≈ 1 in pa
      -- 4. From hpa (2k): pa.rel ((2k)•a) 1
      -- 5. (2k)•a = 2•(k•a), so pa.rel 2 (2•(k•a)) by nsmul_mono
      -- 6. By transitivity: pa.rel 2 1
      -- 7. By pa.nat_compat.mp: 2 ≤ 1 in ℕ — contradiction!
      --
      -- Get k with pa.rel 1 (k•a)
      obtain ⟨k, hk⟩ := pa.archimedean 1 a ha
      have hk' : pa.rel 1 (k • a) := by simp only [nsmul_eq_mul] at hk ⊢; exact hk
      -- Show k ≥ 1
      have hk_ge1 : k ≥ 1 := by
        by_contra hk0
        push_neg at hk0
        interval_cases k
        simp only [zero_smul] at hk'
        -- pa.rel 1 0 contradicts nat_compat
        exact pa.not_rel_one_zero hk'
      -- Get pa.rel (k•a) 1 from hpa
      have hka_1 : pa.rel (k • a) 1 := hpa k
      -- Get pa.rel ((2k)•a) 1 from hpa
      have h2k : pa.rel ((2 * k) • a) 1 := hpa (2 * k)
      -- (2k)•a = 2•(k•a)
      have h2ka_eq : (2 * k) • a = 2 • (k • a) := mul_smul 2 k a
      rw [h2ka_eq] at h2k
      -- By nsmul_mono: pa.rel 2 (2•(k•a))
      have h2_2ka : pa.rel (2 • (1 : S)) (2 • (k • a)) := pa.nsmul_mono 2 hk'
      simp only [nsmul_one] at h2_2ka
      -- By transitivity: pa.rel 2 1
      have h2_1 : pa.rel 2 1 := pa.trans 2 (2 • (k • a)) 1 h2_2ka h2k
      -- By nat_compat.mp: 2 ≤ 1 in ℕ — contradiction!
      have : (2 : ℕ) ≤ 1 := (pa.nat_compat 2 1).mpr (by
        simp only [Nat.cast_ofNat, Nat.cast_one]; exact h2_1)
      omega
  · -- b ≠ 0: Apply pa.asymp_of_bounded_diff
    have hpa : ∀ n : ℕ, pa.rel (n • a) (n • b + 1) := by
      intro n
      by_cases hn : n ≥ 1
      · exact hall n hn
      · push_neg at hn
        interval_cases n
        simp only [zero_smul, zero_add]
        exact pa.zero_le 1
    have hasym_pa : AsympRel pa a b := pa.asymp_of_bounded_diff 1 hb hpa
    -- AsympRel pa = AsympRel p by asymp_asymp_eq_asymp
    rw [asymp_asymp_eq_asymp p] at hasym_pa
    exact hasym_pa

/-- Backward direction: if a ≤ b for all maximal extensions of p, then a ≲_p b.
    Uses the contrapositive: if a ̸≲ b, find n with n•a ̸≲ n•b + 1, then extend. -/
theorem forall_maximal_implies_asymp (p : StrassenPreorder S)
    {a b : S} (hforall : ∀ q : StrassenPreorder S, p ≤ q → q.IsMaximal → q.rel a b) :
    AsympRel p a b := by
  -- We prove by contradiction: suppose a ̸≲ b
  by_contra hnasym
  -- From ¬AsympRel p a b, extract n ≥ 1 with ¬AsympRel p (n•a) (n•b + 1)
  -- This is the stronger version using str_props(iv) applied to asymptotic preorder
  obtain ⟨n, hn_ge1, hneg⟩ := not_asymp_exists_neg_asymp_bound p hnasym
  -- The asymptotic preorder of p
  let pa := asympPreorder p
  -- pa is asymptotically closed
  have hpa_closed : pa.rel = (asympPreorder pa).rel := by
    ext x y
    constructor
    · exact fun h => AsympRel.of_le h
    · intro h
      change AsympRel pa x y at h
      have heq : AsympRel pa = AsympRel p := asymp_asymp_eq_asymp p
      rw [heq] at h
      exact h
  -- ¬pa.rel (n•a) (n•b + 1) directly from hneg (since pa.rel = AsympRel p)
  have hpa_not : ¬pa.rel (n • a) (n • b + 1) := hneg
  -- By extend_strassen, there exists q ⊇ pa with q.rel (n•b + 1) (n•a)
  obtain ⟨q, hpaq, hq_ext⟩ := extend_strassen pa hpa_closed (n • a) (n • b + 1) hpa_not
  -- Extend q to a maximal preorder q'
  obtain ⟨q', hqq', hq'max⟩ := exists_maximal_strassen q
  -- q' ⊇ q ⊇ pa ⊇ p
  have hpq' : p ≤ q' := by
    intro x y hxy
    have h1 : pa.rel x y := AsympRel.of_le hxy
    have h2 : q.rel x y := hpaq x y h1
    exact hqq' x y h2
  -- By hforall, q'.rel a b
  have hq'ab : q'.rel a b := hforall q' hpq' hq'max
  -- q' is maximal, hence total
  have hq'total := maximal_is_total q' hq'max
  -- Also q'.rel (n•b + 1) (n•a) (from q ≤ q' and hq_ext)
  have hq'_ext : q'.rel (n • b + 1) (n • a) := hqq' _ _ hq_ext
  -- From q'.rel a b, we get q'.rel (n•a) (n•b) by mul_mono
  have hq'_na_nb : q'.rel (n • a) (n • b) := by
    have := q'.nsmul_mono n hq'ab
    exact this
  -- From q'.rel (n•a) (n•b) and q'.rel 1 1, we get q'.rel (n•a + 1) (n•b + 1) by add_mono
  -- Wait, we need to show q'.rel (n•a) (n•b + 1).
  -- We have q'.rel (n•a) (n•b) and need q'.rel (n•b) (n•b + 1).
  -- q'.rel (n•b) (n•b + 1) follows from q'.rel 0 1 (zero_le) and add_mono.
  have hq'_nb_nb1 : q'.rel (n • b) (n • b + 1) := by
    have h01 : q'.rel 0 1 := q'.zero_le 1
    have := q'.add_mono 0 1 (n • b) h01
    simp only [zero_add] at this
    convert this using 1; ring
  have hq'_na_nb1 : q'.rel (n • a) (n • b + 1) := q'.trans _ _ _ hq'_na_nb hq'_nb_nb1
  -- Now we have q'.rel (n•a) (n•b + 1) and q'.rel (n•b + 1) (n•a).
  -- This means (n•a) ≈ (n•b + 1) in q'.
  -- Combined with q'.rel (n•a) (n•b), we get q'.rel (n•b + 1) (n•b) by transitivity.
  have hq'_nb1_nb : q'.rel (n • b + 1) (n • b) := q'.trans _ _ _ hq'_ext hq'_na_nb
  -- Rewrite to form (a + b) ≤ (a' + b) for asymp_of_add_cancel
  -- hq'_nb1_nb : q'.rel (n•b + 1) (n•b)
  -- We need: q'.rel (1 + n•b) (0 + n•b)
  have hq'_rewrite : q'.rel (1 + n • b) (0 + n • b) := by
    convert hq'_nb1_nb using 1 <;> ring
  -- By asymp_of_add_cancel: AsympRel q' 1 0
  have hasym_1_0 : AsympRel q' 1 0 := q'.asymp_of_add_cancel hq'_rewrite
  -- Since q' is maximal, q'.rel = AsympRel q' (asymptotically closed)
  have hq'_closed := maximal_eq_asymp q' hq'max
  -- So q'.rel 1 0
  have hq'_1_0 : q'.rel 1 0 := by rw [hq'_closed]; exact hasym_1_0
  -- By nat_compat: 1 ≤ 0 in ℕ, contradiction
  exact q'.not_rel_one_zero hq'_1_0

/-- Completeness: a ≲_p b iff a ≤ b for all maximal extensions of p.
    (Lemma str_complete) -/
theorem asymp_iff_forall_maximal (p : StrassenPreorder S) (a b : S) :
    AsympRel p a b ↔ ∀ q : StrassenPreorder S, p ≤ q → q.IsMaximal → q.rel a b := by
  constructor
  · -- Forward: if a ≲ b then for all maximal q ⊇ p, a ≤_q b
    intro hasym q hpq hqmax
    -- a ≲_p b and p ≤ q, so we need a ≲_q b? No, we need q.rel a b.
    -- Since q is maximal, q = q≲, so we need a ≲_q b.
    -- From a ≲_p b and p ≤ q, we can show a ≲_q b.
    have hasym_q : AsympRel q a b := by
      -- AsympRel p a b means ∃ x, ∀n≥1, p.rel (a^n) (b^n * x n) ∧ lim x^(1/n) = 1
      -- Since p ≤ q, p.rel implies q.rel, so we get AsympRel q a b
      obtain ⟨x, hx_rel, hx_lim⟩ := hasym
      refine ⟨x, ?_, hx_lim⟩
      intro n hn
      exact hpq _ _ (hx_rel n hn)
    exact asymp_implies_maximal q hqmax hasym_q
  · -- Backward: if ∀ maximal q ⊇ p, a ≤_q b, then a ≲_p b
    exact forall_maximal_implies_asymp p

end AsymptoticSpectrumDuality

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Strassen's Spectral Duality Theorem

This file proves Strassen's duality theorem: the asymptotic preorder is characterized
by monotonicity under all spectral points (maximal Strassen preorder homomorphisms).

## Main Results

* `spectral_duality` : a ≲ b ↔ ∀ φ : SpectralPoint, φ(a) ≤ φ(b) (Theorem 2.4)

## Proof Strategy

The proof follows Strassen (1988):

1. **Forward direction (easy)**: If a ≲ b, then for any spectral point φ (which
   corresponds to a maximal preorder p via φ = phiFromPreorder p), we have
   a ≤_p b (by completeness), hence φ(a) ≤ φ(b) (by monotonicity of φ).

2. **Backward direction (completeness)**: If ∀ spectral points φ, φ(a) ≤ φ(b),
   then for all maximal preorders p, we have phiFromPreorder p a ≤ phiFromPreorder p b.
   By phi_reflects_of_maximal, this means a ≤_p b for all maximal p.
   By completeness, a ≲ b.

## References

* Strassen (1988), The asymptotic spectrum of tensors, Theorem 2.4
-/

namespace AsymptoticSpectrumDuality

open StrassenPreorder

variable {S : Type*} [CommSemiring S]

/-! ### Spectral Points -/

/-- A spectral point is a nonnegative real-valued semiring homomorphism that is
    monotone with respect to the base Strassen preorder.

    In our formalization, spectral points correspond bijectively to maximal
    Strassen preorders via the φ construction. -/
structure SpectralPoint (p : StrassenPreorder S) where
  /-- The underlying function -/
  toFun : S → ℝ
  /-- φ is a semiring homomorphism (zero) -/
  map_zero : toFun 0 = 0
  /-- φ is a semiring homomorphism (one) -/
  map_one : toFun 1 = 1
  /-- φ is a semiring homomorphism (add) -/
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  /-- φ is a semiring homomorphism (mul) -/
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b
  /-- φ is monotone under p -/
  monotone : ∀ a b, p.rel a b → toFun a ≤ toFun b
  /-- φ takes nonnegative values -/
  nonneg : ∀ a, 0 ≤ toFun a

instance (p : StrassenPreorder S) : CoeFun (SpectralPoint p) (fun _ => S → ℝ) where
  coe := SpectralPoint.toFun

/-! ### From Maximal Preorders to Spectral Points -/

/-- Construct a spectral point from a maximal Strassen preorder.
    Uses the φ function from HomConstruction. -/
noncomputable def spectralPointOfMaximal (p : StrassenPreorder S) (hmax : p.IsMaximal) :
    SpectralPoint p where
  toFun := phiFromPreorder p
  map_zero := phi_zero p
  map_one := phi_one p
  map_add := by
    intro a b
    have htotal := maximal_is_total p hmax
    exact phi_add p htotal a b
  map_mul := by
    intro a b
    have htotal := maximal_is_total p hmax
    exact phi_mul p htotal a b
  monotone := fun a b hab => phi_monotone p hab
  nonneg := by
    intro a
    -- φ(a) = inf { r/s : sa ≤ r }, all ratios are nonnegative
    apply le_csInf (phiSet_nonempty p a)
    intro x ⟨r, s, _, _, hx⟩
    subst hx
    exact div_nonneg (Nat.cast_nonneg r) (Nat.cast_nonneg s)

/-! ### Main Duality Theorem -/




/-- Backward direction: if φ(a) ≤ φ(b) for all maximal extensions' spectral points,
    then a ≲_p b -/
theorem spectral_implies_asymp (p : StrassenPreorder S) {a b : S}
    (hspec : ∀ q : StrassenPreorder S, ∀ _hpq : p ≤ q, ∀ hqmax : q.IsMaximal,
             (spectralPointOfMaximal q hqmax) a ≤
             (spectralPointOfMaximal q hqmax) b) :
    AsympRel p a b := by
  -- By completeness, a ≲ b iff a ≤_q b for all maximal q ⊇ p
  rw [asymp_iff_forall_maximal]
  intro q hpq hqmax
  -- We have spectralPointOfMaximal q a ≤ spectralPointOfMaximal q b
  have hspec_q := hspec q hpq hqmax
  -- spectralPointOfMaximal q = phiFromPreorder q
  -- By phi_reflects_of_maximal, phiFromPreorder q a ≤ phiFromPreorder q b iff q.rel a b
  rw [phi_reflects_of_maximal q hqmax]
  exact hspec_q


end AsymptoticSpectrumDuality

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open scoped BigOperators



end APSP.PriceCertificate

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open scoped BigOperators




/-- A closed binary partition allows either child on a cutting hyperplane. -/
inductive PricePartition (P A : Type*) where
  | leaf (action : A)
  | cut (side : P → ℝ) (inside outside : PricePartition P A)

namespace PricePartition

def Covers {P A : Type*} (valid : P → A → Prop) :
    PricePartition P A → Set P → Prop
  | .leaf a, domain => ∀ p ∈ domain, valid p a
  | .cut side inside outside, domain =>
      inside.Covers valid {p | p ∈ domain ∧ side p ≤ 0} ∧
      outside.Covers valid {p | p ∈ domain ∧ 0 ≤ side p}


end PricePartition
end APSP.PriceCertificate

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSP.PriceCertificate

open scoped BigOperators

/-- Checking a crossing interpolant is equivalent to its denominator-free
linear inequality. The cut may retain an endpoint already on the boundary. -/
theorem crossing_check (l r u v : ℝ) (hl : l ≤ 0) (hr : 0 < r)
    (h : (1 - (-l / (r-l))) * u + (-l / (r-l)) * v ≤ 0) :
    r*u-l*v ≤ 0 := by
  have hd : 0 < r-l := sub_pos.mpr (hl.trans_lt hr)
  have eq : (1 - (-l / (r-l))) * u + (-l / (r-l)) * v =
      (r*u-l*v)/(r-l) := by
    field_simp
    ring
  rw [eq] at h
  simpa only [zero_mul] using (div_le_iff₀ hd).mp h

/-- An affine inequality checked on retained vertices and every crossing pair
holds on the kept half of the hull. Values represent excess over the budget,
and side values are signed distances up to any common positive factor. -/
theorem clipped_affine_bound {L R : Type*} [Fintype L] [Fintype R]
    (wl : L → ℝ) (wr : R → ℝ) (leftSide leftValue : L → ℝ)
    (rightSide rightValue : R → ℝ)
    (hwl : ∀ i, 0 ≤ wl i) (hwr : ∀ j, 0 ≤ wr j)
    (hl : ∀ i, leftSide i ≤ 0) (hr : ∀ j, 0 < rightSide j)
    (hv : ∀ i, leftValue i ≤ 0)
    (cross : ∀ i j, rightSide j * leftValue i - leftSide i * rightValue j ≤ 0)
    (kept : (∑ i, wl i * leftSide i) + (∑ j, wr j * rightSide j) ≤ 0) :
    (∑ i, wl i * leftValue i) + (∑ j, wr j * rightValue j) ≤ 0 := by
  let A := ∑ i, wl i * (-leftSide i)
  let B := ∑ j, wr j * rightSide j
  let U := ∑ i, wl i * leftValue i
  let V := ∑ j, wr j * rightValue j
  change U + V ≤ 0
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => mul_nonneg (hwl i) (neg_nonneg.mpr (hl i))
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => mul_nonneg (hwr j) (hr j).le
  have hU : U ≤ 0 := Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hwl i) (hv i)
  have hBA : B ≤ A := by
    dsimp [A, B]
    simp only [mul_neg, Finset.sum_neg_distrib]
    linarith
  rcases hA.eq_or_lt with ha | ha
  · have hb : B = 0 := le_antisymm (hBA.trans ha.ge) hB
    have zeroWeight (j : R) : wr j = 0 := by
      have single : wr j * rightSide j ≤ B :=
        Finset.single_le_sum (fun k _ => mul_nonneg (hwr k) (hr k).le) (Finset.mem_univ j)
      rw [hb] at single
      exact le_antisymm (nonpos_of_mul_nonpos_left single (hr j)) (hwr j)
    simpa [V, zeroWeight] using hU
  · have combined : B * U + A * V ≤ 0 := by
      dsimp [A, B, U, V]
      simp only [Finset.sum_mul, Finset.mul_sum]
      have swap :
          (∑ j : R, ∑ i : L, wl i * (-leftSide i) * (wr j * rightValue j)) =
          (∑ i : L, ∑ j : R, wl i * (-leftSide i) * (wr j * rightValue j)) :=
        Finset.sum_comm
      rw [swap]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_nonpos
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_nonpos
      intro j _
      convert mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (hwl i) (hwr j)) (cross i j) using 1
      ring
    have scaled : A * (U+V) ≤ 0 := by
      have h := mul_le_mul_of_nonpos_right hBA hU
      linarith only [combined, h, mul_add A U V]
    exact nonpos_of_mul_nonpos_right scaled ha

section FiniteClip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interpolate to the cut between a retained point and a rejected point. -/
noncomputable def crossingPoint (side : E →L[ℝ] ℝ) (x y : E) : E :=
  let t := -side x / (side y-side x)
  (1-t) • x + t • y

/-- Retained vertices and intersections for all pairs that straddle the cut. -/
def clipCandidates (side : E →L[ℝ] ℝ) (vertices : Set E) : Set E :=
  {x | x ∈ vertices ∧ side x ≤ 0} ∪
    (fun p : E × E => crossingPoint side p.1 p.2) ''
      {p | p.1 ∈ vertices ∧ p.2 ∈ vertices ∧ side p.1 < 0 ∧ 0 < side p.2}

theorem clipCandidates_finite (side : E →L[ℝ] ℝ) {vertices : Set E}
    (hv : vertices.Finite) : (clipCandidates side vertices).Finite := by
  apply Set.Finite.union (hv.subset (fun _ h => h.1))
  apply Set.Finite.image
  exact (hv.prod hv).subset (fun _ h => ⟨h.1,h.2.1⟩)

/-- The all-pairs clipping rule covers the kept half of the original hull. -/
theorem convexHull_clipCandidates (side : E →L[ℝ] ℝ) {vertices : Set E}
    (hv : vertices.Finite) {x : E} (hx : x ∈ convexHull ℝ vertices)
    (hside : side x ≤ 0) :
    x ∈ convexHull ℝ (clipCandidates side vertices) := by
  classical
  let hull := convexHull ℝ (clipCandidates side vertices)
  by_contra hn
  have hd : Disjoint ({x} : Set E) hull :=
    Set.disjoint_left.mpr (by simpa only [Set.mem_singleton_iff, forall_eq] using hn)
  obtain ⟨f, lo, hi, hleft, hgap, hright⟩ :=
    geometric_hahn_banach_closed_compact (convex_singleton x) isClosed_singleton
      (convex_convexHull ℝ _) ((clipCandidates_finite side hv).isCompact_convexHull ℝ) hd
  let excess := fun p : E => hi - f p
  have hvalid (p : E) (hp : p ∈ clipCandidates side vertices) : excess p ≤ 0 :=
    sub_nonpos.mpr (hright p (subset_convexHull ℝ _ hp)).le
  obtain ⟨I, _, w, z, hw, hsum, hvertices, hz⟩ := mem_convexHull_iff_exists_fintype.mp hx
  let P := fun i : I => side (z i) ≤ 0
  let L := {i : I // P i}
  let R := {i : I // ¬ P i}
  have hsumSide : ∑ i, w i * side (z i) = side x := by
    rw [← hz, map_sum]
    simp [smul_eq_mul]
  have hsumExcess : ∑ i, w i * excess (z i) = excess x := by
    have hsumF : ∑ i, w i * f (z i) = f x := by
      rw [← hz, map_sum]
      simp [smul_eq_mul]
    simp only [excess, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul] at *
    rw [hsumF]
  have hresult := clipped_affine_bound
    (fun i : L => w i.val) (fun j : R => w j.val)
    (fun i : L => side (z i.val)) (fun i : L => excess (z i.val))
    (fun j : R => side (z j.val)) (fun j : R => excess (z j.val))
    (fun i => hw i.val) (fun j => hw j.val) (fun i => i.property)
    (fun j => lt_of_not_ge j.property)
    (fun i => hvalid (z i.val) (Or.inl ⟨hvertices i.val,i.property⟩))
    (by
      intro i j
      have hj : 0 < side (z j.val) := lt_of_not_ge j.property
      rcases i.property.eq_or_lt with hzero | hlt
      · rw [hzero, zero_mul, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hj.le
          (hvalid (z i.val) (Or.inl ⟨hvertices i.val,i.property⟩))
      · have hp : crossingPoint side (z i.val) (z j.val) ∈ clipCandidates side vertices :=
          Or.inr ⟨(z i.val,z j.val), ⟨hvertices i.val,hvertices j.val,hlt,hj⟩, rfl⟩
        have hb := hvalid _ hp
        apply crossing_check _ _ _ _ i.property hj
        have he :
            excess (crossingPoint side (z i.val) (z j.val)) =
              (1-(-side (z i.val)/(side (z j.val)-side (z i.val)))) * excess (z i.val) +
              (-side (z i.val)/(side (z j.val)-side (z i.val))) * excess (z j.val) := by
          unfold crossingPoint excess
          simp only [map_add, map_smul, smul_eq_mul]
          ring
        exact he ▸ hb)
    (by
      rw [Fintype.sum_subtype_add_sum_subtype P (fun i => w i * side (z i)), hsumSide]
      exact hside)
  rw [Fintype.sum_subtype_add_sum_subtype P (fun i => w i * excess (z i)), hsumExcess] at hresult
  have hfx := hleft x (Set.mem_singleton x)
  dsimp [excess] at hresult
  linarith

end FiniteClip

abbrev RationalPrice (n : ℕ) := Fin n → ℚ

def realPrice {n : ℕ} (x : RationalPrice n) : Fin n → ℝ := fun i => x i

private def sumCoordinates : (n : ℕ) → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => f 0 + sumCoordinates n (fun i => f i.succ)

private theorem sumCoordinates_eq_sum (n : ℕ) (f : Fin n → ℚ) :
    sumCoordinates n f = ∑ i, f i := by
  induction n with
  | zero => simp [sumCoordinates]
  | succ n ih => rw [sumCoordinates, Fin.sum_univ_succ, ih]

private def rationalSide {n : ℕ} (normal x : RationalPrice n) : ℚ :=
  sumCoordinates n (fun i => normal i * x i)

noncomputable def realPriceSide {n : ℕ} (normal : RationalPrice n) :
    (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i, (normal i : ℝ) • ContinuousLinearMap.proj i

private theorem realPriceSide_cast {n : ℕ} (normal x : RationalPrice n) :
    realPriceSide normal (realPrice x) = (rationalSide normal x : ℝ) := by
  simp [realPriceSide, rationalSide, sumCoordinates_eq_sum, realPrice, smul_eq_mul, Rat.cast_sum]

private def rationalCrossing {n : ℕ} (normal x y : RationalPrice n) : RationalPrice n :=
  let t := -rationalSide normal x / (rationalSide normal y-rationalSide normal x)
  fun i => (1-t)*x i+t*y i

private theorem realPrice_crossing {n : ℕ} (normal x y : RationalPrice n) :
    realPrice (rationalCrossing normal x y) =
      crossingPoint (realPriceSide normal) (realPrice x) (realPrice y) := by
  ext i
  simp only [rationalCrossing, crossingPoint, realPriceSide_cast,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, realPrice]
  push_cast
  rfl

/-- The exact rational all-pairs clip retains boundary points and adds intersections
for pairs with strict opposite signs. -/
def clipRationalPrices {n : ℕ} (normal : RationalPrice n) (vertices : List (RationalPrice n)) :
    List (RationalPrice n) :=
  (vertices.filter fun x => rationalSide normal x ≤ 0) ++
  (vertices.filter fun x => rationalSide normal x < 0).flatMap fun x =>
    (vertices.filter fun y => 0 < rationalSide normal y).map (rationalCrossing normal x)

def priceSet {n : ℕ} (vertices : List (RationalPrice n)) : Set (Fin n → ℝ) :=
  realPrice '' {x | x ∈ vertices}

def simplexPriceVertices (n : ℕ) : List (RationalPrice n) :=
  (List.finRange n).map fun i j => if j = i then 1 else 0

theorem simplexPriceVertices_cover {n : ℕ} (price : Fin n → ℝ)
    (hn : ∀ i, 0 ≤ price i) (hs : ∑ i, price i = 1) :
    price ∈ convexHull ℝ (priceSet (simplexPriceVertices n)) := by
  let basis (i : Fin n) : RationalPrice n := fun j => if j = i then 1 else 0
  refine mem_convexHull_of_exists_fintype price (fun i => realPrice (basis i))
    hn hs (fun i => ⟨basis i, ?_, rfl⟩) ?_
  · exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  · ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, realPrice, basis]
    simp [apply_ite]

theorem clipRationalPrices_covers {n : ℕ} (normal : RationalPrice n)
    (vertices : List (RationalPrice n)) (price : Fin n → ℝ)
    (hv : price ∈ convexHull ℝ (priceSet vertices)) (hp : realPriceSide normal price ≤ 0) :
    price ∈ convexHull ℝ (priceSet (clipRationalPrices normal vertices)) := by
  classical
  have hfinite : (priceSet vertices).Finite := (List.finite_toSet vertices).image _
  have hclip := convexHull_clipCandidates (realPriceSide normal) hfinite hv hp
  apply convexHull_mono _ hclip
  intro point hpoint
  rcases hpoint with hleft | hcross
  · obtain ⟨⟨x, hx, rfl⟩, hside⟩ := hleft
    have ht : rationalSide normal x ≤ 0 := by
      rw [realPriceSide_cast] at hside
      exact_mod_cast hside
    refine ⟨x, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq, clipRationalPrices, List.mem_append, List.mem_filter,
      decide_eq_true_eq]
    exact Or.inl ⟨hx, ht⟩
  · obtain ⟨⟨x,y⟩, ⟨hx,hy,hxl,hyr⟩, rfl⟩ := hcross
    obtain ⟨qx, hqx, rfl⟩ := hx
    obtain ⟨qy, hqy, rfl⟩ := hy
    have hneg : rationalSide normal qx < 0 := by
      rw [realPriceSide_cast] at hxl
      exact_mod_cast hxl
    have hpos : 0 < rationalSide normal qy := by
      rw [realPriceSide_cast] at hyr
      exact_mod_cast hyr
    refine ⟨rationalCrossing normal qx qy, ?_, realPrice_crossing normal qx qy⟩
    simp only [Set.mem_ofPred_eq, clipRationalPrices, List.mem_append, List.mem_flatMap,
      List.mem_filter, decide_eq_true_eq]
    exact Or.inr ⟨qx, ⟨hqx,hneg⟩, List.mem_map.mpr
      ⟨qy, List.mem_filter.mpr ⟨hqy, decide_eq_true hpos⟩, rfl⟩⟩

private def onRationalSegment {n : ℕ} (point left right : RationalPrice n) : Bool :=
  (List.finRange n).any fun i =>
    if right i = left i then false
    else
      let t := (point i - left i) / (right i - left i)
      decide (0 ≤ t ∧ t ≤ 1) &&
        (List.finRange n).all fun j => decide (point j = (1-t)*left j+t*right j)

/-- A pruning check accepts when each source point is kept or lies on a
segment between two kept points. The check uses exact rational arithmetic. -/
def checkPricePruning {n : ℕ} (source kept : List (RationalPrice n)) : Bool :=
  source.all fun point =>
    (kept.any fun candidate => (List.finRange n).all fun i => decide (point i = candidate i)) ||
      kept.any fun left => kept.any fun right =>
      onRationalSegment point left right

theorem checkPricePruning_sound {n : ℕ} (source kept : List (RationalPrice n))
    (checked : checkPricePruning source kept = true) :
    convexHull ℝ (priceSet source) ⊆ convexHull ℝ (priceSet kept) := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨point,hpoint,rfl⟩
  have h := List.all_eq_true.mp checked point hpoint
  rw [Bool.or_eq_true] at h
  rcases h with hmem | hseg
  · obtain ⟨candidate, hcandidate, heq⟩ := List.any_eq_true.mp hmem
    have hpoint : point = candidate := funext fun i =>
      of_decide_eq_true (List.all_eq_true.mp heq i (List.mem_finRange i))
    exact subset_convexHull ℝ _ ⟨candidate, hcandidate, congrArg realPrice hpoint.symm⟩
  · obtain ⟨left,hl,hseg⟩ := List.any_eq_true.mp hseg
    obtain ⟨right,hr,hseg⟩ := List.any_eq_true.mp hseg
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hseg
    let t := (point i - left i) / (right i-left i)
    by_cases he : right i = left i
    · simp [he] at hi
    · simp only [if_neg he, Bool.and_eq_true, decide_eq_true_eq] at hi
      have hlo : (0 : ℝ) ≤ (t : ℚ) := by exact_mod_cast hi.1.1
      have hhi : ((t : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hi.1.2
      have hc := convex_convexHull ℝ (priceSet kept)
        (subset_convexHull ℝ _ ⟨left,hl,rfl⟩)
        (subset_convexHull ℝ _ ⟨right,hr,rfl⟩)
        (sub_nonneg.mpr hhi) hlo (show (1-(t : ℝ))+(t : ℝ) = 1 by ring)
      have hrep : realPrice point =
          (1-(t : ℝ)) • realPrice left+(t : ℝ) • realPrice right := by
        ext j
        have hj := of_decide_eq_true (List.all_eq_true.mp hi.2 j (List.mem_finRange j))
        change (point j : ℝ) = (1-(t : ℝ))*(left j : ℝ)+(t : ℝ)*(right j : ℝ)
        exact_mod_cast hj
      rw [hrep]
      exact hc

/-- A checked pruned output may replace the all-pairs clip in the tree traversal. -/
theorem checkedPriceClip_covers {n : ℕ} (normal : RationalPrice n)
    (source kept : List (RationalPrice n)) (price : Fin n → ℝ)
    (checked : checkPricePruning (clipRationalPrices normal source) kept = true)
    (hp : price ∈ convexHull ℝ (priceSet source)) (hside : realPriceSide normal price ≤ 0) :
    price ∈ convexHull ℝ (priceSet kept) :=
  checkPricePruning_sound _ _ checked (clipRationalPrices_covers normal source price hp hside)

inductive RationalPriceTree (n : ℕ) (A : Type*) where
  | leaf (action : A)
  | cut (normal : RationalPrice n) (left right : RationalPriceTree n A)

namespace RationalPriceTree

def vertexChecks {n : ℕ} {A : Type*} (check : A → RationalPrice n → Prop) :
    RationalPriceTree n A → List (RationalPrice n) → Prop
  | .leaf action, vertices => ∀ vertex ∈ vertices, check action vertex
  | .cut normal left right, vertices =>
    left.vertexChecks check (clipRationalPrices normal vertices) ∧
      right.vertexChecks check (clipRationalPrices (-normal) vertices)


end RationalPriceTree

end APSP.PriceCertificate

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators

/-- Double-count surviving incidences across the prime pool. Exact witnesses
survive every trial, while each remaining nonzero gap survives at most the
multiplicity bound. -/
theorem trial_mass_bound {P W : Type*} (pool : Finset P) (witnesses : Finset W)
    (exactWitness : W → Bool) (survives : P → W → Bool) (multiplicity : ℕ)
    (hexact : ∀ w ∈ witnesses, exactWitness w = true →
      ∀ p ∈ pool, survives p w = true)
    (hfalse : ∀ w ∈ witnesses, exactWitness w = false →
      (∑ p ∈ pool, if survives p w then (1 : ℕ) else 0) ≤ multiplicity) :
    (∑ p ∈ pool, ∑ w ∈ witnesses, if survives p w then (1 : ℕ) else 0) ≤
      ∑ w ∈ witnesses, if exactWitness w then pool.card else multiplicity := by
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro w hw
  cases h : exactWitness w
  · simpa [h] using hfalse w hw h
  · have eq : (∑ p ∈ pool, if survives p w then (1 : ℕ) else 0) = pool.card := by
      calc
        _ = ∑ _p ∈ pool, (1 : ℕ) := by
          apply Finset.sum_congr rfl
          intro p hp
          simp [hexact w hw h p hp]
        _ = _ := by simp
    simp [eq]


theorem falseCertificate_sound {z minimum : ℕ} (h : z ≤ minimum)
    (reject : minimum = 0) : z = 0 := by omega

theorem trueCertificate_sound {poolSize multiplicity z falseMass minimum : ℕ}
    (h : poolSize * minimum ≤ poolSize*z + multiplicity*falseMass)
    (accept : multiplicity*(z+falseMass) < poolSize*minimum) : 0 < z := by
  by_contra! hz
  have : z = 0 := by omega
  subst z
  simp at h accept
  omega

/-- An undecided incidence consumes at least one unit of the available
false-witness budget, even when it contains exact witnesses. -/
theorem undecided_charge {poolSize multiplicity z falseMass minimum : ℕ}
    (hpool : multiplicity ≤ poolSize) (htrue : z ≤ minimum)
    (hzero : 0 < minimum)
    (hdec : poolSize*minimum ≤ multiplicity*(z+falseMass)) :
    poolSize-multiplicity ≤ multiplicity*falseMass := by
  have hm : poolSize ≤ poolSize*minimum := by
    simpa using Nat.mul_le_mul_left poolSize (show 1 ≤ minimum by omega)
  have hz : poolSize*z ≤ poolSize*minimum := Nat.mul_le_mul_left _ htrue
  by_cases h : z = 0
  · subst z
    simp at hdec
    omega
  · have h₁ : poolSize-multiplicity ≤ (poolSize-multiplicity)*z := by
      simpa using Nat.mul_le_mul_left (poolSize-multiplicity) (show 1 ≤ z by omega)
    rw [Nat.sub_mul] at h₁
    rw [Nat.mul_add] at hdec
    omega

/-- The per-incidence charge sums to a bound on the entire survivor list. -/
theorem survivor_charge {I : Type*} (survivors : Finset I) (falseMass : I → ℕ)
    (poolSize multiplicity : ℕ)
    (charge : ∀ i ∈ survivors, poolSize-multiplicity ≤ multiplicity*falseMass i) :
    survivors.card * (poolSize-multiplicity) ≤ multiplicity * ∑ i ∈ survivors, falseMass i := by
  simpa [Finset.mul_sum] using (Finset.sum_le_sum charge :
    (∑ _i ∈ survivors, (poolSize-multiplicity)) ≤ ∑ i ∈ survivors, multiplicity*falseMass i)


end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch

open scoped BigOperators

/-- If a fixed round budget fits in half the original pool, removing used
primes leaves at least half the original pool. -/
theorem remainingPrimePool_half (pool used : Finset ℕ) (roundBudget : ℕ)
    (hused : used.card ≤ roundBudget) (hpool : 2*roundBudget ≤ pool.card) :
    pool.card ≤ 2*(pool \ used).card := by
  have hu : (pool ∩ used).card ≤ used.card :=
    Finset.card_le_card Finset.inter_subset_right
  have partition := Finset.card_sdiff_add_card_inter pool used
  omega

/-- Distinct candidate primes that divide a nonzero signed gap have product
at most the magnitude of that gap. -/
theorem gapPrimePower_le (gap : ℤ) (hg : gap ≠ 0) (pool : Finset ℕ) (P : ℕ)
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (divides : ∀ p ∈ pool, (p : ℤ) ∣ gap) :
    P ^ pool.card ≤ gap.natAbs := by
  have hn : gap.natAbs ≠ 0 := by simpa using hg
  have subset : pool ⊆ gap.natAbs.primeFactors := by
    intro p hp
    exact (prime p hp).mem_primeFactors (Int.natCast_dvd.mp (divides p hp)) hn
  calc
    P ^ pool.card = ∏ _p ∈ pool, P := by simp
    _ ≤ ∏ p ∈ pool, p := Finset.prod_le_prod' large
    _ ≤ gap.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
      ((Finset.prod_dvd_prod_of_subset _ _ _ subset).trans (Nat.prod_primeFactors_dvd _))

/-- The cutoff need only supply an upper bound on the gap and evidence that
the next power of the lower prime endpoint exceeds it. -/
theorem gapPrimeCard_le (gap : ℤ) (hg : gap ≠ 0) (pool : Finset ℕ) (P U cutoff : ℕ)
    (hP : 0 < P) (bound : gap.natAbs ≤ U) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (divides : ∀ p ∈ pool, (p : ℤ) ∣ gap) : pool.card ≤ cutoff := by
  by_contra! h
  have power := Nat.pow_le_pow_right hP (show cutoff+1 ≤ pool.card by omega)
  have product := gapPrimePower_le gap hg pool P prime large divides
  exact (not_lt_of_ge (power.trans (product.trans bound))) next

/-- Filter the prime pool by the actual trial modulus. Divisibility by a
trial product implies divisibility by its candidate prime. -/
theorem trialPrimeCard_le (gap : ℤ) (hg : gap ≠ 0) (pool : Finset ℕ)
    (m P U cutoff : ℕ) (hP : 0 < P) (bound : gap.natAbs ≤ U)
    (next : U < P^(cutoff+1)) (prime : ∀ p ∈ pool, p.Prime)
    (large : ∀ p ∈ pool, P ≤ p) :
    (pool.filter fun p => ((m*p : ℕ) : ℤ) ∣ gap).card ≤ cutoff := by
  apply gapPrimeCard_le gap hg _ P U cutoff hP bound next
  · intro p hp
    exact prime p (Finset.mem_filter.mp hp).1
  · intro p hp
    exact large p (Finset.mem_filter.mp hp).1
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    rw [Nat.cast_mul] at h
    exact dvd_trans (dvd_mul_left (p : ℤ) (m : ℤ)) h

/-- Instantiate the trial double count with actual signed-gap divisibility
and the certified prime multiplicity cutoff. -/
theorem modularTrialMass_bound {W : Type*} (pool : Finset ℕ) (witnesses : Finset W)
    (gap : W → ℤ) (m P U cutoff : ℕ)
    (hP : 0 < P) (next : U < P^(cutoff+1))
    (prime : ∀ p ∈ pool, p.Prime) (large : ∀ p ∈ pool, P ≤ p)
    (bound : ∀ w ∈ witnesses, (gap w).natAbs ≤ U) :
    (∑ p ∈ pool, ∑ w ∈ witnesses, if ((m*p : ℕ) : ℤ) ∣ gap w then (1 : ℕ) else 0) ≤
      ∑ w ∈ witnesses, if gap w = 0 then pool.card else cutoff := by
  have hexact (w : W) (_ : w ∈ witnesses) (hw : decide (gap w = 0) = true)
      (p : ℕ) (_ : p ∈ pool) : decide (((m*p : ℕ) : ℤ) ∣ gap w) = true := by
    simp [of_decide_eq_true hw]
  have hfalse (w : W) (hw : w ∈ witnesses) (hn : decide (gap w = 0) = false) :
      (∑ p ∈ pool, if decide (((m*p : ℕ) : ℤ) ∣ gap w) then (1 : ℕ) else 0) ≤ cutoff := by
    simpa only [Finset.card_eq_sum_ones, Finset.sum_filter, decide_eq_true_eq] using
      trialPrimeCard_le (gap w) (of_decide_eq_false hn) pool m P U cutoff hP (bound w hw) next prime large
  simpa only [decide_eq_true_eq] using
    trial_mass_bound pool witnesses (fun w => decide (gap w = 0))
      (fun p w => decide (((m*p : ℕ) : ℤ) ∣ gap w)) cutoff hexact hfalse

end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch


/-- The final certification charge turns accumulated false-mass decay
into a halving bound on the undecided incidences. -/
theorem certificationDecay_halves
    (initialMass finalMass pool cutoff rounds active survivors blockSize : ℕ) (rate : ℝ)
    (hrate : 0 ≤ rate) (hhalf : rate ≤ 1/2) (hpool : 0 < pool) (ratio : (cutoff : ℝ) ≤ rate * pool)
    (decay : (finalMass : ℝ) ≤ rate^rounds * initialMass)
    (initial : initialMass ≤ blockSize * active)
    (charged : survivors * (pool-cutoff) ≤ cutoff * finalMass)
    (enough : 4 * (blockSize : ℝ) * rate^(rounds+1) ≤ 1) :
    2 * survivors ≤ active := by
  have pm : (0 : ℝ) < pool := by exact_mod_cast hpool
  have cut : (cutoff : ℝ) ≤ rate * pool := ratio
  have twice : 2 * (cutoff : ℝ) ≤ pool := by
    linarith only [cut, mul_le_mul_of_nonneg_right hhalf pm.le]
  have cutoffLe : cutoff ≤ pool := by
    exact_mod_cast (show (cutoff : ℝ) ≤ (pool : ℝ) by linarith)
  have chargedR : (survivors : ℝ) * (pool - cutoff) ≤ cutoff * finalMass := by
    exact_mod_cast (show (survivors : ℝ) * ((pool - cutoff : ℕ) : ℝ) ≤
        (cutoff : ℝ) * finalMass by exact_mod_cast charged)
  have initialR : (initialMass : ℝ) ≤ blockSize * active := by exact_mod_cast initial
  have count : (survivors : ℝ) ≤ 2 * rate * finalMass := by
    apply le_of_mul_le_mul_right _ pm
    calc
      _ ≤ 2 * ((survivors : ℝ) * (pool - cutoff)) := by
        nlinarith only [mul_le_mul_of_nonneg_left twice (show 0 ≤ (survivors : ℝ) by positivity)]
      _ ≤ 2 * ((cutoff : ℝ) * finalMass) := by linarith only [chargedR]
      _ ≤ 2 * ((rate * pool) * finalMass) := by
        gcongr
      _ = _ := by ring
  have finish : 2 * (survivors : ℝ) ≤ active := calc
    _ ≤ 4 * rate * finalMass := by linarith only [count]
    _ ≤ 4 * rate * (rate^rounds * initialMass) :=
      mul_le_mul_of_nonneg_left decay (by positivity)
    _ ≤ 4 * rate * (rate^rounds * (blockSize * active)) := by
      gcongr
    _ = (4 * blockSize * rate^(rounds+1)) * active := by rw [pow_succ]; ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right enough (show 0 ≤ (active : ℝ) by positivity)
  exact_mod_cast finish


/-- Integer root selection supplies the power condition for a full stage. -/
theorem stageRoot_sufficient (blockSize rounds root : ℕ) (rate : ℝ)
    (hroot : 0 < root) (hrate : 0 ≤ rate) (hratio : rate * root ≤ 1)
    (hpower : 4 * blockSize ≤ root^(rounds+1)) :
    4 * (blockSize : ℝ) * rate^(rounds+1) ≤ 1 := by
  have hp : (4 : ℝ) * (blockSize : ℝ) ≤ (root : ℝ)^(rounds+1) := by
    exact_mod_cast hpower
  calc
    _ ≤ (root : ℝ)^(rounds+1) * rate^(rounds+1) :=
      mul_le_mul_of_nonneg_right hp (pow_nonneg hrate _)
    _ = (rate * root)^(rounds+1) := by rw [mul_pow]; ac_rfl
    _ ≤ _ := pow_le_one₀ (by positivity) hratio



end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `h2Mix_classCounts`, layer 0: entropy counting tools

* `bE_homog`: `E(t·a, t·b) = t·E(a,b)`.
* `choose_le_two_rpow`, `two_rpow_le_choose`: `C(N,K) ≤ 2^E(N,K) ≤ (N+1)·C(N,K)`.
* `uc_box`: a continuous function on `ι → ℝ` is uniformly continuous on boxes.
* `prod_choose_le_choose_sum`: `∏ C(a_i,b_i) ≤ C(Σa, Σb)`.
-/

namespace APSPResearch.Frontier
open APSP.PriceCertificate
open scoped BigOperators
open Classical
noncomputable section

theorem bE_homog (t a b : ℝ) (ht : 0 < t) :
    binomialEntropy (t*a) (t*b) = t*binomialEntropy a b := by
  unfold binomialEntropy
  rw [mul_div_mul_left _ _ ht.ne']
  ring

theorem bE_nat_eq (N K : ℕ) (hK : K ≤ N) :
    binomialEntropy N K*Real.log 2 = (N : ℝ)*Real.log N-(K : ℝ)*Real.log K-
      ((N-K : ℕ) : ℝ)*Real.log ((N-K : ℕ) : ℝ) := by
  rw [binomialEntropy_mul_log, Nat.cast_sub hK]
  field_simp

theorem choose_le_two_rpow (N K : ℕ) : (N.choose K : ℝ) ≤ (2:ℝ)^(binomialEntropy N K) := by
  by_cases hK : K ≤ N
  · have hC : 0 < (N.choose K : ℝ) := by exact_mod_cast Nat.choose_pos hK
    have h := (log_choose_entropy_bounds N K hK).2
    rw [← bE_nat_eq N K hK] at h
    rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log hC]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hK)]
    simp only [Nat.cast_zero]; positivity

theorem two_rpow_le_choose (N K : ℕ) (hK : K ≤ N) :
    (2:ℝ)^(binomialEntropy N K) ≤ ((N : ℝ)+1)*N.choose K := by
  have hC : 0 < (N.choose K : ℝ) := by exact_mod_cast Nat.choose_pos hK
  have h := (log_choose_entropy_bounds N K hK).1
  rw [← bE_nat_eq N K hK] at h
  rw [Real.rpow_def_of_pos two_pos, ← Real.exp_log (by positivity : (0:ℝ) < ((N:ℝ)+1)*N.choose K),
    Real.log_mul (by positivity) hC.ne']
  exact Real.exp_le_exp.2 (by linarith)

/-- Uniform continuity on a box. -/
theorem uc_box {ι : Type*} [Fintype ι] (Φ : (ι → ℝ) → ℝ) (hΦ : Continuous Φ) (R η : ℝ)
    (hη : 0 < η) : ∃ δ > 0, ∀ x y : ι → ℝ, (∀ i, |x i| ≤ R) → (∀ i, |y i| ≤ R) →
      (∀ i, |x i-y i| ≤ δ) → |Φ x-Φ y| ≤ η := by
  have hK : IsCompact (Metric.closedBall (0 : ι → ℝ) (max R 0)) := isCompact_closedBall _ _
  have hu := hK.uniformContinuousOn_of_continuous hΦ.continuousOn
  rw [Metric.uniformContinuousOn_iff_le] at hu
  obtain ⟨δ, hδ, h⟩ := hu η hη
  refine ⟨δ, hδ, fun x y hx hy hxy => ?_⟩
  have mem : ∀ z : ι → ℝ, (∀ i, |z i| ≤ R) → z ∈ Metric.closedBall (0 : ι → ℝ) (max R 0) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_
    rw [Real.norm_eq_abs]; exact (hz i).trans (le_max_left _ _)
  have := h x (mem x hx) y (mem y hy) ((dist_pi_le_iff hδ.le).2 fun i => by
    rw [Real.dist_eq]; exact hxy i)
  rwa [Real.dist_eq] at this

/-- Products of binomials are at most the binomial of the sums. -/
theorem prod_choose_le_choose_sum {ι : Type*} (s : Finset ι) (a b : ι → ℕ) :
    (∏ i ∈ s, (a i).choose (b i)) ≤ (∑ i ∈ s, a i).choose (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.sum_insert hi]
    calc (a i).choose (b i)*∏ j ∈ s, (a j).choose (b j)
        ≤ (a i).choose (b i)*(∑ j ∈ s, a j).choose (∑ j ∈ s, b j) := Nat.mul_le_mul_left _ ih
      _ ≤ _ := by
        rw [Nat.add_choose_eq]
        exact Finset.single_le_sum (f := fun p : ℕ × ℕ => (a i).choose p.1*(∑ j ∈ s, a j).choose p.2)
          (fun _ _ => Nat.zero_le _)
          (show (b i, ∑ j ∈ s, b j) ∈ Finset.antidiagonal _ from Finset.mem_antidiagonal.2 rfl)

end
end APSPResearch.Frontier


end
