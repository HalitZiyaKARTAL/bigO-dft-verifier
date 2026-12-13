module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Submission.M32
public import Submission.M33
public import Submission.M34
public import Submission.M35
public import Submission.M7

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# The prefixes of a binary representation, one bit at a time

The prefixes `⌊z/2^ℓ⌋` of a number `0 ≤ z < 2^L` are computed without division, from the level
`ℓ = L` down to `ℓ = 0`.  Next to the prefix `q = ⌊z/2^ℓ⌋` (`prefQ`) one keeps the rest of the
number, moved to the top: `r = (z mod 2^ℓ) 2^(L-ℓ) < 2^L` (`prefR`).  One step doubles `r`; if the
result reaches `2^L`, then the next bit of `z` is 1 (`pref_step`).  The bit is the binary digit
number `ℓ` of `z` (`testBit_iff_shift`).  One step on lists of numbers is `zipWith_shiftQ` and
`map_shiftR`.
-/

@[expose] public section

namespace ThreeSumApsp

/-! ## Prefixes, one bit at a time -/

/-- The prefix `⌊z/2^ℓ⌋`. -/
def prefQ (ℓ : ℕ) (z : ℤ) : ℤ := z / 2 ^ ℓ

/-- The rest `z mod 2^ℓ`, moved to the top of `L` bits. -/
def prefR (L ℓ : ℕ) (z : ℤ) : ℤ := z % 2 ^ ℓ * 2 ^ (L - ℓ)

/-- The new prefix after one step: the old one with the next bit appended. -/
def shiftQ (P q r : ℤ) : ℤ := if 2 * r < P then 2 * q else 2 * q + 1

/-- The new rest after one step. -/
def shiftR (P r : ℤ) : ℤ := if 2 * r < P then 2 * r else 2 * r - P

/-- At the top level the prefix is 0. -/
theorem prefQ_start {L : ℕ} {z : ℤ} (h0 : 0 ≤ z) (h : z < 2 ^ L) : prefQ L z = 0 :=
  Int.ediv_eq_zero_of_lt h0 h

/-- At the top level the rest is the number itself. -/
theorem prefR_start {L : ℕ} {z : ℤ} (h0 : 0 ≤ z) (h : z < 2 ^ L) : prefR L L z = z := by
  simp [prefR, Int.emod_eq_of_lt h0 h]

/-- **One step**: the prefix and the rest at the level `ℓ` are `shiftQ` and `shiftR` of those at the
level `ℓ + 1`. -/
theorem pref_step {L ℓ : ℕ} (h : ℓ + 1 ≤ L) (z : ℤ) :
    prefQ ℓ z = shiftQ (2 ^ L) (prefQ (ℓ + 1) z) (prefR L (ℓ + 1) z) ∧
      prefR L ℓ z = shiftR (2 ^ L) (prefR L (ℓ + 1) z) := by
  -- In terms of `m = 2^ℓ` and `s = 2^(L - ℓ - 1)`.
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [prefQ, prefR, shiftQ, shiftR, Nat.add_sub_cancel_left,
    show ℓ + 1 + j - ℓ = j + 1 by omega]
  rw [show (2 : ℤ) ^ (ℓ + 1 + j) = 2 * 2 ^ ℓ * 2 ^ j by ring,
    show (2 : ℤ) ^ (ℓ + 1) = 2 * 2 ^ ℓ by ring, show (2 : ℤ) ^ (j + 1) = 2 * 2 ^ j by ring]
  have hm : (0 : ℤ) < 2 ^ ℓ := by positivity
  have hs : (0 : ℤ) < 2 ^ j := by positivity
  generalize (2 : ℤ) ^ ℓ = m at hm
  generalize (2 : ℤ) ^ j = s at hs
  -- Write `z = 2 m a + b` with `0 ≤ b < 2 m`; the next bit of `z` is 0 exactly if `b < m`.
  have hz := Int.mul_ediv_add_emod z (2 * m)
  have hb0 := Int.emod_nonneg z (show 2 * m ≠ 0 by omega)
  have hb2 := Int.emod_lt_of_pos z (show 0 < 2 * m by omega)
  generalize z / (2 * m) = a at hz
  generalize z % (2 * m) = b at hz hb0 hb2
  by_cases hb : b < m
  · have hcond : 2 * (b * s) < 2 * m * s := by linarith [mul_pos (sub_pos.2 hb) hs]
    obtain ⟨hq, hr⟩ := (Int.ediv_emod_unique hm (a := z) (q := 2 * a) (r := b)).2
      ⟨by linarith, hb0, hb⟩
    rw [if_pos hcond, if_pos hcond, hq, hr]
    exact ⟨rfl, by ring⟩
  · have hcond : ¬ 2 * (b * s) < 2 * m * s := by
      linarith [mul_nonneg (sub_nonneg.2 (not_lt.1 hb)) hs.le]
    obtain ⟨hq, hr⟩ := (Int.ediv_emod_unique hm (a := z) (q := 2 * a + 1) (r := b - m)).2
      ⟨by linarith, by omega, by omega⟩
    rw [if_neg hcond, if_neg hcond, hq, hr]
    exact ⟨rfl, by ring⟩

/-- The prefixes of a nonnegative number are nonnegative. -/
theorem prefQ_nonneg {z : ℤ} (h0 : 0 ≤ z) (ℓ : ℕ) : 0 ≤ prefQ ℓ z :=
  Int.ediv_nonneg h0 (by positivity)

/-- The prefixes of a nonnegative number are at most the number. -/
theorem prefQ_le {z : ℤ} (h0 : 0 ≤ z) (ℓ : ℕ) : prefQ ℓ z ≤ z := Int.ediv_le_self _ h0

/-- The rests are nonnegative. -/
theorem prefR_nonneg (L ℓ : ℕ) (z : ℤ) : 0 ≤ prefR L ℓ z :=
  mul_nonneg (Int.emod_nonneg _ (by positivity)) (by positivity)

/-- The rests have `L` bits. -/
theorem prefR_lt {L ℓ : ℕ} (h : ℓ ≤ L) (z : ℤ) : prefR L ℓ z < 2 ^ L := by
  have hmod : z % 2 ^ ℓ < 2 ^ ℓ := Int.emod_lt_of_pos _ (by positivity)
  rw [prefR, ← Nat.add_sub_cancel' h, pow_add, Nat.add_sub_cancel' h]
  exact mul_lt_mul_of_pos_right hmod (by positivity)

/-- The prefix of a natural number is the quotient of natural numbers. -/
theorem prefQ_natCast (ℓ z : ℕ) : prefQ ℓ (z : ℤ) = ((z / 2 ^ ℓ : ℕ) : ℤ) := by
  simp [prefQ]

/-- The bit that a step moves from the rest to the prefix is the binary digit number `ℓ`. -/
theorem testBit_iff_shift {L ℓ : ℕ} (h : ℓ + 1 ≤ L) (z : ℕ) :
    z.testBit ℓ = true ↔ ¬ 2 * prefR L (ℓ + 1) (z : ℤ) < 2 ^ L := by
  have hstep := (pref_step h (z : ℤ)).1
  rw [prefQ_natCast, prefQ_natCast, shiftQ] at hstep
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  split_ifs at hstep with hc
  · exact iff_of_false (by omega) (not_not.2 hc)
  · exact iff_of_true (by omega) hc

/-! ## The lists of the prefixes and of the rests -/

/-- One step on the list of the prefixes. -/
theorem zipWith_shiftQ {L ℓ : ℕ} (h : ℓ + 1 ≤ L) (Z : List ℤ) :
    List.zipWith (shiftQ (2 ^ L)) (Z.map (prefQ (ℓ + 1))) (Z.map (prefR L (ℓ + 1))) =
      Z.map (prefQ ℓ) := by
  rw [List.zipWith_map, List.zipWith_self]
  exact List.map_congr_left fun z _ => (pref_step h z).1.symm

/-- One step on the list of the rests. -/
theorem map_shiftR {L ℓ : ℕ} (h : ℓ + 1 ≤ L) (Z : List ℤ) :
    (Z.map (prefR L (ℓ + 1))).map (shiftR (2 ^ L)) = Z.map (prefR L ℓ) := by
  rw [List.map_map]
  exact List.map_congr_left fun z _ => (pref_step h z).2.symm

/-- At the top level the rests are the numbers themselves. -/
theorem map_prefR_start {L : ℕ} {Z : List ℤ} (h : ∀ z ∈ Z, 0 ≤ z ∧ z < 2 ^ L) :
    Z.map (prefR L L) = Z := by
  conv_rhs => rw [← List.map_id Z]
  exact List.map_congr_left fun z hz => prefR_start (h z hz).1 (h z hz).2

end ThreeSumApsp

end
end

section

/-!
# Negative Triangle from Exact Triangle, on lists of integers

For Theorem 21(b), after [VW13, Proposition 3.4]: whether a triangle has negative weight is
expressed by O(log U) equations between binary prefixes of the shifted weights.

* The weights in `[-U, U]` are shifted to the natural numbers `x = w(a,b) + U`, `y = w(b,c) + U`,
  `v = 2U - w(a,c)`, so that a triangle is negative exactly if `x + y < v`.  The routine computes
  the prefixes `⌊z/2^ℓ⌋` (`prefQ`) of all the numbers `2x`, `2y`, `2v`, which are at most `6U`, at
  once (`negStart`, `bounds_of_mem_negStart`, `zipWith_shiftQ`, `map_shiftR`).
* For each level `ℓ` and for `e = 2` and `e = 3` the reduction makes the instance of Exact Triangle
  with the weights `⌊2x/2^ℓ⌋`, `⌊2y/2^ℓ⌋` and `e - ⌊2v/2^ℓ⌋` (`negThird`, `triOf_level`).  There is
  a negative triangle if and only if one of these instances, at a level `ℓ < L` where `3U < 2^L`,
  has a zero triangle (`hasNegativeTriangle_iff_exists_level`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## The instances of the levels -/

/-- At the top level the prefixes are zero. -/
theorem map_prefQ_start {L : ℕ} {Z : List ℤ} (h : ∀ z ∈ Z, 0 ≤ z ∧ z < 2 ^ L) :
    Z.map (prefQ L) = affL 0 0 Z :=
  List.map_congr_left fun z hz => by simp [prefQ_start (h z hz).1 (h z hz).2]

/-- The shifted and doubled weights: `2x = 2 (w(a,b) + U)`, `2y = 2 (w(b,c) + U)`,
`2v = 2 (2U - w(a,c))`, one list after the other. -/
def negStart (U : ℕ) (AB BC AC : List ℤ) : List ℤ :=
  affL 2 (2 * U) AB ++ (affL 2 (2 * U) BC ++ affL (-2) (4 * U) AC)

/-- The third list of the instance for the level `ℓ` and the number `e`: the weights
`e - ⌊2v/2^ℓ⌋`.  A zero triangle is a triple with `⌊2v/2^ℓ⌋ = ⌊2x/2^ℓ⌋ + ⌊2y/2^ℓ⌋ + e`. -/
def negThird (U ℓ : ℕ) (e : ℤ) (AC : List ℤ) : List ℤ :=
  affL (-1) e ((affL (-2) (4 * U) AC).map (prefQ ℓ))

section Bounded

variable {n U : ℕ} {AB BC AC : List ℤ}

/-- The numbers of the start are between 0 and `6U`. -/
theorem bounds_of_mem_negStart (hAB : AbsLe AB U) (hBC : AbsLe BC U) (hAC : AbsLe AC U) :
    ∀ z ∈ negStart U AB BC AC, 0 ≤ z ∧ z ≤ 6 * (U : ℤ) := by
  intro z hz
  simp only [negStart, affL, List.mem_append, List.mem_map] at hz
  rcases hz with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  · have := abs_le.1 (hAB x hx); omega
  · have := abs_le.1 (hBC x hx); omega
  · have := abs_le.1 (hAC x hx); omega

/-- The numbers of the third list are at most `6U` in absolute value. -/
theorem abs_le_of_mem_negThird (hU : 1 ≤ U) (hAC : AbsLe AC U) (ℓ : ℕ) {e : ℤ}
    (he : e = 2 ∨ e = 3) : AbsLe (negThird U ℓ e AC) (6 * U) := by
  intro x hx
  simp only [negThird, affL, List.map_map, List.mem_map, Function.comp] at hx
  obtain ⟨w, hw, rfl⟩ := hx
  have hwU := abs_le.1 (hAC w hw)
  have hv : 0 ≤ -2 * w + 4 * (U : ℤ) := by omega
  have hlow := prefQ_nonneg hv ℓ
  have hhigh := prefQ_le hv ℓ
  rcases he with rfl | rfl <;> exact abs_le.2 ⟨by omega, by omega⟩

/-- The prefix of twice a natural number that is written as an integer. -/
private theorem prefQ_two_mul {x : ℤ} (hx : 0 ≤ x) (ℓ : ℕ) :
    prefQ ℓ (2 * x) = ((2 * x.toNat / 2 ^ ℓ : ℕ) : ℤ) := by
  rw [← prefQ_natCast, Nat.cast_mul, Int.toNat_of_nonneg hx, Nat.cast_ofNat]

/-- An entry of a matrix to whose entries a function has been applied. -/
private theorem getD_map_entry {l : List ℤ} (hl : l.length = n * n) (f : ℤ → ℤ) (a b : Fin n) :
    (l.map f).getD (a * n + b) 0 = f (l.getD (a * n + b) 0) :=
  List.getD_map_of_lt f (hl ▸ Nat.mul_add_lt_mul a.isLt b.isLt) 0 0

/-- The instance made of the lists of the level `ℓ` is the instance of the reduction. -/
theorem triOf_level (lAB : AB.length = n * n) (lBC : BC.length = n * n) (lAC : AC.length = n * n)
    (hAB : AbsLe AB U) (hBC : AbsLe BC U) (hAC : AbsLe AC U) (ℓ : ℕ) (e : ℤ) :
    triOf n ((affL 2 (2 * U) AB).map (prefQ ℓ)) ((affL 2 (2 * U) BC).map (prefQ ℓ))
        (negThird U ℓ e AC) =
      (triOf n AB BC AC).mapWeights (Theorem21.negToExact U ℓ e) := by
  have hU : (0 : ℤ) ≤ U := Int.natCast_nonneg U
  simp only [triOf, TriangleInstance.mapWeights, Theorem21.negToExact, negThird, affL, List.map_map]
  congr 1 <;> funext a b
  · have hw := abs_le.1 (AbsLe.abs_getD_le hU hAB (a * n + b))
    rw [getD_map_entry lAB, Function.comp_apply, ← prefQ_two_mul (by omega)]
    exact congrArg _ (by ring)
  · have hw := abs_le.1 (AbsLe.abs_getD_le hU hBC (a * n + b))
    rw [getD_map_entry lBC, Function.comp_apply, ← prefQ_two_mul (by omega)]
    exact congrArg _ (by ring)
  · have hw := abs_le.1 (AbsLe.abs_getD_le hU hAC (a * n + b))
    rw [getD_map_entry lAC, ← prefQ_two_mul (by omega)]
    simp only [Function.comp_apply]
    rw [show -2 * AC.getD (a * n + b) 0 + 4 * (U : ℤ) = 2 * (2 * U - AC.getD (a * n + b) 0) by ring]
    ring

/-- **Negative Triangle by prefixes.**  If `3U < 2^L`, then there is a negative triangle if and only
if, at one of the levels `ℓ < L` and for `e = 2` or `e = 3`, the instance made of the prefixes has a
zero triangle. -/
theorem hasNegativeTriangle_iff_exists_level {L : ℕ} (lAB : AB.length = n * n)
    (lBC : BC.length = n * n) (lAC : AC.length = n * n) (hAB : AbsLe AB U) (hBC : AbsLe BC U)
    (hAC : AbsLe AC U) (hL : 3 * U < 2 ^ L) :
    (triOf n AB BC AC).HasNegativeTriangle ↔ ∃ ℓ < L, ∃ e : ℤ, (e = 2 ∨ e = 3) ∧
      (triOf n ((affL 2 (2 * U) AB).map (prefQ ℓ)) ((affL 2 (2 * U) BC).map (prefQ ℓ))
        (negThird U ℓ e AC)).HasZeroTriangle := by
  simp only [triOf_level lAB lBC lAC hAB hBC hAC]
  exact Theorem21.hasNegativeTriangle_iff _ (triOf_bounded hAB hBC hAC) hL

end Bounded

end ThreeSumApsp.Spec

end
end

section

/-!
# Two loops over arrays for the reduction from Negative Triangle to Exact Triangle

[VW13, Theorem 3.3] in the form needed for Theorem 21(b).  The reduction compares
the binary prefixes of shifted weights; the two loops of this file shift the weights and compute the
prefixes, one more bit at a time.

affine(len, src, m, c, dst) writes m · src[i] + c to dst[i] for i < len, in at most 20 len + 6
steps (`affine_meets`).  prefDown(len, q, r, P) makes one step of the computation of the prefixes on
the arrays q and r: it appends the next bit to q[i] and removes it from r[i], for i < len, in at
most 38 len + 6 steps (`prefDown_meets`).  For prefDown the memory after j rounds is written down
(`prefMem`), `prefDownRound_spec` says what one round does, and the loop rule does the rest.  For
m = ±1 and a list that is bounded by U, `affine_meets_of_absLe` has the side conditions in terms
of U.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ### The locals of affine -/

namespace Aff

/-- The number of cells. -/
abbrev Len : ℕ := 0
/-- The address of the source. -/
abbrev Src : ℕ := 1
/-- The factor m. -/
abbrev Factor : ℕ := 2
/-- The summand c. -/
abbrev Shift : ℕ := 3
/-- The address of the destination. -/
abbrev Dst : ℕ := 4
/-- The counter i. -/
abbrev Idx : ℕ := 5

end Aff

open Aff in
/-- affine(len, src, m, c, dst): for i < len, dst[i] := m · src[i] + c. -/
def affineBody : Stmt := pass Idx (v Len) (v Dst) (v Factor *' M (v Src +' v Idx) +' v Shift)

/-! ### The locals of prefDown -/

namespace PrefDown

/-- The number of pairs. -/
abbrev Len : ℕ := 0
/-- The address of the array q. -/
abbrev ArrQ : ℕ := 1
/-- The address of the array r. -/
abbrev ArrR : ℕ := 2
/-- The number P with which 2 r[i] is compared (a power of two in the reduction). -/
abbrev Power : ℕ := 3
/-- The counter i. -/
abbrev Idx : ℕ := 4
/-- 2 r[i]. -/
abbrev Twice : ℕ := 5

end PrefDown

open PrefDown in
/-- One step on the pair (q[i], r[i]). -/
def prefDownRound : Stmt :=
  .set Twice (k 2 *' M (v ArrR +' v Idx)) ;;
  .ite (v Twice <' v Power)
    (.store (v ArrQ +' v Idx) (k 2 *' M (v ArrQ +' v Idx)) ;; .store (v ArrR +' v Idx) (v Twice))
    (.store (v ArrQ +' v Idx) (k 2 *' M (v ArrQ +' v Idx) +' k 1) ;;
      .store (v ArrR +' v Idx) (v Twice -' v Power))

open PrefDown in
/-- prefDown(len, q, r, P): for i < len, one step on (q[i], r[i]). -/
def prefDownBody : Stmt := .for Idx (v Len) prefDownRound

/-- **affine** writes the list of the numbers m x + c, for x in the list at src, to dst, and changes
nothing else. -/
theorem affine_meets {p : ℕ} (hp : P[p]? = some affineBody) {μ : ℕ → ℤ} {src dst : ℕ} {m c : ℤ}
    {l : List ℤ} (hl : Seg μ src l) (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src + l.length ≤ lim.space) (hdst : dst + l.length ≤ lim.space)
    (hsep : src + l.length ≤ dst ∨ dst + l.length ≤ src)
    (hb : ∀ x ∈ l, |m * x| ≤ lim.word ∧ |m * x + c| ≤ lim.word) :
    Meets lim P p d [l.length, src, m, c, dst] μ (20 * l.length + 6) fun _ μ' =>
      Seg μ' dst (affL m c l) ∧ SameOutside μ μ' dst l.length := by
  refine .of_body hp ?_
  simp only [affineBody, Aff.Len, Aff.Src, Aff.Factor, Aff.Shift, Aff.Dst, Aff.Idx]
  refine Ends.pass (fun i => m * l.getD i 0 + c) (fun j hj => ?_) ?_ hw hdst rfl rfl
  · -- round j reads src[j], which lies outside the cells that are written
    have hread : wrote μ dst (fun i => m * l.getD i 0 + c) j (src + j) = l[j] :=
      (wrote_rest (by omega)).trans (hl j hj)
    obtain ⟨hfits, haddr⟩ := Limits.addr_of_lt hw (x := src + j) (by omega)
    push_cast at hfits haddr
    obtain ⟨hprod, hsum⟩ := hb _ (List.getElem_mem hj)
    have hsrcLoc : frame [(l.length : ℤ), src, m, c, dst] 1 = src := rfl
    have hfactor : frame [(l.length : ℤ), src, m, c, dst] 2 = m := rfl
    have hshift : frame [(l.length : ℤ), src, m, c, dst] 3 = c := rfl
    light_norm
        [hsrcLoc, hfactor, hshift, toNat_natCast_add_natCast, hread, List.getD_eq_getElem _ _ hj]
    exact ⟨⟨⟨haddr, hfits⟩, hprod⟩, hsum⟩
  · dsimp only
    exact ⟨seg_wrote_map (fun x => m * x + c) l, sameOutside_wrote le_rfl⟩

/-! ### prefDown -/

/-- The memory after j rounds of prefDown: the first j pairs have made their step. -/
def prefMem (μ : ℕ → ℤ) (q r : ℕ) (Pw : ℤ) (Q R : List ℤ) (j : ℕ) : ℕ → ℤ :=
  wrote (wrote μ q (fun i => shiftQ Pw (Q.getD i 0) (R.getD i 0)) j) r
    (fun i => shiftR Pw (R.getD i 0)) j

section prefMem

variable {μ : ℕ → ℤ} {q r : ℕ} {Pw : ℤ} {Q R : List ℤ} {j : ℕ}

/-- A cell of q that has made its step. -/
private theorem prefMem_q_done (hsep : q + Q.length ≤ r ∨ r + Q.length ≤ q) (hj : j ≤ Q.length)
    {i : ℕ} (hi : i < j) :
    prefMem μ q r Pw Q R j (q + i) = shiftQ Pw (Q.getD i 0) (R.getD i 0) :=
  (wrote_rest (by omega)).trans (wrote_done hi)

/-- A cell of r that has made its step. -/
private theorem prefMem_r_done {i : ℕ} (hi : i < j) :
    prefMem μ q r Pw Q R j (r + i) = shiftR Pw (R.getD i 0) :=
  wrote_done hi

/-- A cell that has not been written (yet). -/
private theorem prefMem_rest {a : ℕ} (hq : a < q ∨ q + j ≤ a) (hr : a < r ∨ r + j ≤ a) :
    prefMem μ q r Pw Q R j a = μ a :=
  (wrote_rest hr).trans (wrote_rest hq)

/-- What round j writes. -/
private theorem prefMem_succ (hsep : q + Q.length ≤ r ∨ r + Q.length ≤ q) (hj : j < Q.length) :
    Function.update (Function.update (prefMem μ q r Pw Q R j) (q + j)
      (shiftQ Pw (Q.getD j 0) (R.getD j 0))) (r + j) (shiftR Pw (R.getD j 0)) =
        prefMem μ q r Pw Q R (j + 1) := by
  unfold prefMem
  rw [update_wrote (by omega), wrote_succ, wrote_succ]

end prefMem

/-- What prefDown needs: the two arrays lie in the memory, apart from each other, and the numbers
that are formed fit in a word. -/
structure PrefPre (lim : Limits) (μ : ℕ → ℤ) (q r : ℕ) (Pw : ℤ) (Q R : List ℤ) : Prop where
  segQ : Seg μ q Q
  segR : Seg μ r R
  len : R.length = Q.length
  space : (lim.space : ℤ) ≤ lim.word
  inQ : q + Q.length ≤ lim.space
  inR : r + Q.length ≤ lim.space
  apart : q + Q.length ≤ r ∨ r + Q.length ≤ q
  two_le : 2 ≤ lim.word
  fitsQ : ∀ x ∈ Q, |2 * x| ≤ lim.word ∧ |2 * x + 1| ≤ lim.word
  fitsR : ∀ x ∈ R, |2 * x| ≤ lim.word ∧ |2 * x - Pw| ≤ lim.word

/-- **One round of prefDown** makes the step on the pair (q[j], r[j]) and leaves 2 r[j] in Twice. -/
private theorem prefDownRound_spec {μ : ℕ → ℤ} {q r : ℕ} {Pw : ℤ} {Q R : List ℤ}
    (C : PrefPre lim μ q r Pw Q R) {j : ℕ} (hj : j < Q.length) (s : ℤ) :
    Ends lim P d prefDownRound ⟨frame [Q.length, q, r, Pw, j, s], prefMem μ q r Pw Q R j⟩
      prefDownRound.blockCost fun σ' =>
        σ' = ⟨frame [Q.length, q, r, Pw, j, 2 * R.getD j 0], prefMem μ q r Pw Q R (j + 1)⟩ := by
  have hlen := C.len
  have hw := C.space
  have hq := C.inQ
  have hr := C.inR
  have hsep := C.apart
  have h2 := C.two_le
  have hreadQ : prefMem μ q r Pw Q R j (q + j) = Q.getD j 0 :=
    (prefMem_rest (by omega) (by omega)).trans (C.segQ.getD hj 0)
  have hreadR : prefMem μ q r Pw Q R j (r + j) = R.getD j 0 :=
    (prefMem_rest (by omega) (by omega)).trans (C.segR.getD (hlen ▸ hj) 0)
  obtain ⟨hQ2, hQ3⟩ := C.fitsQ _ (List.getD_eq_getElem Q 0 hj ▸ List.getElem_mem hj)
  obtain ⟨hR2, hR3⟩ :=
    C.fitsR _ (List.getD_eq_getElem R 0 (hlen ▸ hj) ▸ List.getElem_mem (hlen ▸ hj))
  have hnext := prefMem_succ (μ := μ) (Pw := Pw) (R := R) hsep hj
  -- from here on x = q[j] and y = r[j]
  generalize Q.getD j 0 = x at hreadQ hQ2 hQ3 hnext
  generalize R.getD j 0 = y at hreadR hR2 hR3 hnext ⊢
  rw [abs_mul, abs_two] at hQ2 hR2
  rw [abs_le] at hQ3 hR3
  unfold prefDownRound
  -- Twice := 2 * mem[ArrR + Idx]
  refine Ends.setToThen (2 * y) ?_ (by simp [Limits.Addr, abs_le, hreadR]; omega)
  -- if Twice < Power
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_)
  · have hc' : 2 * y < Pw := by simpa using hc
    rw [shiftQ, shiftR, if_pos hc', if_pos hc'] at hnext
    -- mem[ArrQ + Idx] := 2 * mem[ArrQ + Idx]
    refine Ends.storeToThen (q + j) (2 * x) ?_
      (by simp [Limits.Addr, abs_le, hreadQ]; omega)
    -- mem[ArrR + Idx] := Twice
    light_store (r + j) (2 * y)
    exact by rw [hnext]; rfl
  · have hc' : ¬ 2 * y < Pw := by simpa using hc
    rw [shiftQ, shiftR, if_neg hc', if_neg hc'] at hnext
    -- mem[ArrQ + Idx] := 2 * mem[ArrQ + Idx] + 1
    refine Ends.storeToThen (q + j) (2 * x + 1) ?_
      (by simp [Limits.Addr, abs_le, hreadQ]; omega)
    -- mem[ArrR + Idx] := Twice - Power
    light_store (r + j) (2 * y - Pw)
    exact by rw [hnext]; rfl

/-- **prefDown** makes one step on every pair (q[i], r[i]), and changes nothing else. -/
theorem prefDown_meets {p : ℕ} (hp : P[p]? = some prefDownBody) {μ : ℕ → ℤ} {q r : ℕ} {Pw : ℤ}
    {Q R : List ℤ} (C : PrefPre lim μ q r Pw Q R) :
    Meets lim P p d [Q.length, q, r, Pw] μ (38 * Q.length + 6) fun _ μ' =>
      Seg μ' q (List.zipWith (shiftQ Pw) Q R) ∧ Seg μ' r (R.map (shiftR Pw)) ∧
        ∀ a, (a < q ∨ q + Q.length ≤ a) → (a < r ∨ r + Q.length ≤ a) → μ' a = μ a := by
  refine .of_body hp ?_
  have hlen := C.len
  have hsep := C.apart
  have hfits : (Q.length : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (Nat.le_add_left _ q).trans C.inQ) C.space
  refine Ends.forShape (fun j s μ' => ⟨frame [Q.length, q, r, Pw, j, s], μ'⟩)
    (fun j μ' => μ' = prefMem μ q r Pw Q R j) Q.length prefDownRound.blockCost 0
    (by rw [prefMem, wrote_zero, wrote_zero]) ?round ?done
    (first := by
      rw [update_frame_setLocal]
      exact congrArg (State.mk · μ) (frame_append_zeros _ 1).symm)
    (hT := by simp [prefDownRound]; omega)
  case round =>
    rintro j s _ hj rfl
    exact (prefDownRound_spec C hj s).mono le_rfl fun _ h => ⟨_, _, h, rfl⟩
  case done =>
    rintro s _ rfl
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun a ha hb => prefMem_rest ha hb⟩
    · have hi' : i < Q.length := by simp at hi; omega
      change prefMem μ q r Pw Q R Q.length (q + i) = _
      rw [prefMem_q_done hsep le_rfl hi', List.getElem_zipWith, List.getD_eq_getElem _ _ hi',
        List.getD_eq_getElem _ _ (hlen ▸ hi')]
    · have hi' : i < Q.length := by simp at hi; omega
      change prefMem μ q r Pw Q R Q.length (r + i) = _
      rw [prefMem_r_done hi', List.getElem_map, List.getD_eq_getElem _ _ (hlen ▸ hi')]

/-! ## affine with the factor ± 1 on a list with bounded entries -/

/-- The numbers ± y + c for |y| ≤ U lie between c - U and c + U. -/
theorem affine_fits {l : List ℤ} {U m c B : ℤ} (hle : AbsLe l U) (hm : m = 1 ∨ m = -1)
    (hU : U ≤ B) (hlo : -B ≤ c - U) (hhi : c + U ≤ B) :
    ∀ y ∈ l, |m * y| ≤ B ∧ |m * y + c| ≤ B := by
  intro y hy
  have hy₁ := abs_le.1 (hle y hy)
  have hy₂ := abs_le.1 ((hle y hy).trans hU)
  rcases hm with rfl | rfl <;> exact ⟨abs_le.2 ⟨by omega, by omega⟩, abs_le.2 ⟨by omega, by omega⟩⟩

/-- A bound on the entries of the list of the numbers ± y + c. -/
theorem absLe_affL {l : List ℤ} {U m c B : ℤ} (hle : AbsLe l U) (hm : m = 1 ∨ m = -1) (hU : U ≤ B)
    (hlo : -B ≤ c - U) (hhi : c + U ≤ B) : AbsLe (affL m c l) B := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
  exact (affine_fits hle hm hU hlo hhi y hy).2

/-- **affine(N, src, ± 1, c, dst)** writes the list of the numbers ± y + c to N cells above the
list, and changes nothing else. -/
theorem affine_meets_of_absLe {pAff : ℕ} (hp : P[pAff]? = some affineBody) {μ : ℕ → ℤ}
    {l : List ℤ} {N src : ℕ} {U : ℤ} (m c : ℤ) (dst : ℕ) (hl : Seg μ src l) (hlen : l.length = N)
    (hle : AbsLe l U) (hm : m = 1 ∨ m = -1) (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src + N ≤ dst := by omega) (hdst : dst + N < lim.space := by omega)
    (hU : U ≤ lim.word := by omega) (hlo : -lim.word ≤ c - U := by omega)
    (hhi : c + U ≤ lim.word := by omega) :
    Meets lim P pAff d [(N : ℤ), src, m, c, dst] μ (20 * N + 6) fun _ μ' =>
      Seg μ' dst (affL m c l) ∧ SameOutside μ μ' dst N := by
  subst hlen
  exact affine_meets hp hl hw (by omega) (by omega) (.inl hsrc)
    (affine_fits hle hm hU hlo hhi)

end Light.Sec3

end
end

section

/-!
# Negative Triangle from Exact Triangle, as a host

[VW13, Theorem 3.3] in the form needed for Theorem 21(b): whether an instance with weights in
[−U, U] has a negative triangle is decided by asking O(log U) times whether there is a zero
triangle, each time after changing the weights, edge by edge, to numbers of absolute value O(U).

nt(n, U, ab, bc, ac, fr) computes L, the least number with 2^L > 6U, writes the shifted and doubled
weights 2(w(a,b) + U), 2(w(b,c) + U), 2(2U − w(a,c)) into an array r of 3n² cells, and zeros into an
array q of 3n² cells.  Then it makes L rounds.  A round moves one more bit of every number from r to
q (prefDown), so that q holds the prefixes of the level ℓ = L − 1, L − 2, …, 0; then, for e = 2 and
for e = 3, it writes e minus the prefixes of the third matrix to an array of n² cells and asks the
solver of Exact Triangle.  The answer is 1 if one of the 2L answers is 1.

The text is cut into parts, and each part has its lemma: `NegHost.init_spec`, `pow_spec`,
`fill_spec`, `probe_spec` (one question), `round_spec`, `rounds_spec`; `NegHost.nt_spec` puts them
together, and `isHost_nt` is the result.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

/-! ## The text -/

namespace NegHost

/-- The number n of vertices. -/
abbrev Verts : ℕ := 0
/-- The bound U on the weights. -/
abbrev Bound : ℕ := 1
/-- The address of the first matrix. -/
abbrev MatAB : ℕ := 2
/-- The address of the second matrix. -/
abbrev MatBC : ℕ := 3
/-- The address of the third matrix. -/
abbrev MatAC : ℕ := 4
/-- The free pointer, where the array q begins: its first part. -/
abbrev PreAB : ℕ := 5
/-- n². -/
abbrev Cells : ℕ := 6
/-- 2^L. -/
abbrev Power : ℕ := 7
/-- The number L of levels. -/
abbrev Levels : ℕ := 8
/-- The number of the round. -/
abbrev Round : ℕ := 9
/-- The answer so far. -/
abbrev Ans : ℕ := 10
/-- The result of a call. -/
abbrev Res : ℕ := 11
/-- 6U. -/
abbrev Bound6 : ℕ := 12
/-- The first part of the array r. -/
abbrev RestAB : ℕ := 14
/-- The array for the third matrix of a question. -/
abbrev Third : ℕ := 15
/-- The free pointer for the solver. -/
abbrev SolverFree : ℕ := 16
/-- The third part of the array q. -/
abbrev PreAC : ℕ := 17
/-- The second part of the array q. -/
abbrev PreBC : ℕ := 18
/-- 3n². -/
abbrev Cells3 : ℕ := 19
/-- The second part of the array r. -/
abbrev RestBC : ℕ := 20
/-- The third part of the array r. -/
abbrev RestAC : ℕ := 21

end NegHost

open NegHost

/-- The beginning of nt: sizes and addresses. -/
def ntInit : Stmt :=
  .set Cells (v Verts *' v Verts) ;;
  .set Bound6 (k 6 *' v Bound) ;;
  .set PreBC (v PreAB +' v Cells) ;;
  .set PreAC (v PreBC +' v Cells) ;;
  .set RestAB (v PreAC +' v Cells) ;;
  .set RestBC (v RestAB +' v Cells) ;;
  .set RestAC (v RestBC +' v Cells) ;;
  .set Third (v RestAC +' v Cells) ;;
  .set SolverFree (v Third +' v Cells) ;;
  .set Cells3 (k 3 *' v Cells) ;;
  .set Power (k 1) ;;
  .set Levels (k 0)

/-- The number of levels L and the power 2^L, by doubling. -/
def ntPow : Stmt :=
  .while (v Power ≤' v Bound6) (
    .set Power (k 2 *' v Power) ;;
    .set Levels (v Levels +' k 1))

/-- The arrays r and q at the top level. -/
def ntFill (pAff : ℕ) : Stmt :=
  .call pAff [v Cells, v MatAB, k 2, k 2 *' v Bound, v RestAB] Res ;;
  .call pAff [v Cells, v MatBC, k 2, k 2 *' v Bound, v RestBC] Res ;;
  .call pAff [v Cells, v MatAC, k 0 -' k 2, k 4 *' v Bound, v RestAC] Res ;;
  .call pAff [v Cells3, v RestAB, k 0, k 0, v PreAB] Res

/-- One question to the solver of Exact Triangle: the third matrix for the exact value e, the call,
and the note of a positive answer. -/
def ntProbe (pET pAff e : ℕ) : Stmt :=
  .call pAff [v Cells, v PreAC, k 0 -' k 1, k e, v Third] Res ;;
  .call pET [v Verts, v Bound6, v PreAB, v PreBC, v Third, v SolverFree] Res ;;
  .ite (v Res =' k 1) (.set Ans (k 1)) .skip

/-- One round: the next level, and its two questions. -/
def ntRound (pET pAff pDown : ℕ) : Stmt :=
  .call pDown [v Cells3, v PreAB, v RestAB, v Power] Res ;;
  ntProbe pET pAff 2 ;;
  ntProbe pET pAff 3

/-- The L rounds. -/
def ntRounds (pET pAff pDown : ℕ) : Stmt :=
  .set Ans (k 0) ;;
  .for Round (v Levels) (ntRound pET pAff pDown)

/-- nt(n, U, ab, bc, ac, fr). -/
def ntBody (pET pAff pDown : ℕ) : Stmt :=
  ntInit ;; ntPow ;; ntFill pAff ;; ntRounds pET pAff pDown ;; .set 0 (v Ans)

/-- The number of levels: for U ≥ 1, the least L with 2^L > 6U. -/
def ntLevels (U : ℕ) : ℕ := Nat.log 2 (6 * U) + 1

/-- The time of nt, if the solver of Exact Triangle takes T n U steps. -/
def ntTime (T : ℕ → ℕ → ℕ) (n U : ℕ) : ℕ :=
  120 * (n * n) + 120 + ntLevels U * (154 * (n * n) + 92 + 2 * T n (6 * U))

/-- The need of nt, if the solver of Exact Triangle needs r n U. -/
def ntNeed (r : ℕ → ℕ → Need) (n U : ℕ) : Need where
  word := 24 * U + 8 + (r n (6 * U)).word
  cells := 7 * (n * n) + (r n (6 * U)).cells
  depth := (r n (6 * U)).depth + 1

private theorem lt_two_pow_ntLevels (U : ℕ) : 6 * U < 2 ^ ntLevels U :=
  Nat.lt_pow_succ_log_self (by norm_num) _

private theorem two_pow_ntLevels_le {U : ℕ} (hU : 1 ≤ U) : 2 ^ ntLevels U ≤ 12 * U := by
  have := Nat.pow_log_le_self 2 (show 6 * U ≠ 0 by omega)
  rw [ntLevels, pow_succ]
  omega

/-! ## The local variables and the hypotheses -/

namespace NegHost

/-- The locals of nt after its beginning.  The last five arguments are those that change later: the
power of two, the number of levels, the number of the round, the answer so far and the result of the
last call.  Local 13 is not used and stays 0. -/
abbrev locals (x : TriInst) (fr : ℕ) (pw lv rd ans res : ℤ) : List ℤ :=
  [x.n, x.U, x.ab, x.bc, x.ac, fr, (x.n * x.n : ℕ), pw, lv, rd, ans, res, (6 * x.U : ℕ), 0,
    (fr + 3 * (x.n * x.n) : ℕ), (fr + 6 * (x.n * x.n) : ℕ), (fr + 7 * (x.n * x.n) : ℕ),
    (fr + 2 * (x.n * x.n) : ℕ), (fr + x.n * x.n : ℕ), (3 * (x.n * x.n) : ℕ),
    (fr + 4 * (x.n * x.n) : ℕ), (fr + 5 * (x.n * x.n) : ℕ)]

/-- The program has the solver and the two loops over arrays, the instance is as the task
prescribes, and the limits allow for the need of nt. -/
structure Ctx (P₀ R' : Program) (p pAff pDown : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need)
    (lim : Limits) (d : ℕ) (x : TriInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  solver : Solves etTask P₀ p T r
  aff : (P₀ ++ R')[pAff]? = some affineBody
  down : (P₀ ++ R')[pDown]? = some prefDownBody
  pre : x.Pre μ fr
  ok : (ntNeed r x.n x.U).Ok lim fr d

variable {P₀ R' : Program} {p pAff pDown : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need} {lim : Limits}
  {d : ℕ} {x : TriInst} {μ : ℕ → ℤ} {fr : ℕ}

/-- The arithmetic facts of the hypotheses as one conjunction: what the limits allow, and that the
three matrices have n² ≥ 1 entries each and lie below the free pointer. -/
private theorem Ctx.places (C : Ctx P₀ R' p pAff pDown T r lim d x μ fr) :
    ((lim.space : ℤ) ≤ lim.word ∧ 24 * (x.U : ℤ) + 8 + (r x.n (6 * x.U)).word ≤ lim.word ∧
      fr + (7 * (x.n * x.n) + (r x.n (6 * x.U)).cells) ≤ lim.space ∧
      d + ((r x.n (6 * x.U)).depth + 1) ≤ lim.depth) ∧ 1 ≤ x.n * x.n ∧
      (x.AB.length = x.n * x.n ∧ x.BC.length = x.n * x.n ∧ x.AC.length = x.n * x.n) ∧
      x.ab + x.n * x.n ≤ fr ∧ x.bc + x.n * x.n ≤ fr ∧ x.ac + x.n * x.n ≤ fr :=
  ⟨⟨C.ok.space, by exact_mod_cast C.ok.word, C.ok.cells, C.ok.depth⟩,
    Nat.mul_pos C.pre.n_pos C.pre.n_pos, ⟨C.pre.lenAB, C.pre.lenBC, C.pre.lenAC⟩, C.pre.belowAB,
    C.pre.belowBC, C.pre.belowAC⟩

/-- **affine** as a procedure, for a source and a destination that lie apart, below the free pointer
of the solver. -/
private theorem Ctx.affine_meets (C : Ctx P₀ R' p pAff pDown T r lim d x μ fr) {μ' : ℕ → ℤ}
    {l : List ℤ} {src dst : ℕ} {m c : ℤ} (hl : Seg μ' src l)
    (hplace : src + l.length ≤ fr + 7 * (x.n * x.n) ∧ dst + l.length ≤ fr + 7 * (x.n * x.n) ∧
      (src + l.length ≤ dst ∨ dst + l.length ≤ src))
    (hfits : ∀ w ∈ l, |m * w| ≤ lim.word ∧ |m * w + c| ≤ lim.word) :
    Meets lim (P₀ ++ R') pAff (d + 1) [l.length, src, m, c, dst] μ' (20 * l.length + 6)
      fun _ μ'' => Seg μ'' dst (affL m c l) ∧ SameOutside μ' μ'' dst l.length := by
  have hplaces := C.places
  exact Sec3.affine_meets C.aff hl C.ok.space (by omega) (by omega) hplace.2.2 hfits

/-! ## The beginning -/

/-- **The beginning of nt** sets the sizes and the addresses. -/
private theorem init_spec (C : Ctx P₀ R' p pAff pDown T r lim d x μ fr) :
    Ends lim (P₀ ++ R') d ntInit ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, fr], μ⟩ ntInit.blockCost
      fun σ' => σ' = ⟨frame (locals x fr 1 0 0 0 0), μ⟩ := by
  have hplaces := C.places
  have hsquare : (0 : ℤ) ≤ (x.n : ℤ) * x.n := by positivity
  unfold ntInit
  -- Cells := Verts * Verts ; Bound6 := 6 * Bound
  light_set (x.n * x.n : ℕ)
  light_set (6 * x.U : ℕ)
  -- PreBC := PreAB + Cells ; PreAC := PreBC + Cells
  light_set (fr + x.n * x.n : ℕ)
  light_set (fr + 2 * (x.n * x.n) : ℕ)
  -- RestAB := PreAC + Cells ; RestBC := RestAB + Cells ; RestAC := RestBC + Cells
  light_set (fr + 3 * (x.n * x.n) : ℕ)
  light_set (fr + 4 * (x.n * x.n) : ℕ)
  light_set (fr + 5 * (x.n * x.n) : ℕ)
  -- Third := RestAC + Cells ; SolverFree := Third + Cells ; Cells3 := 3 * Cells
  light_set (fr + 6 * (x.n * x.n) : ℕ)
  light_set (fr + 7 * (x.n * x.n) : ℕ)
  light_set (3 * (x.n * x.n) : ℕ)
  -- Power := 1 ; Levels := 0
  light_set 1
  light_set 0
  rfl

/-- The state of the loop that doubles after i rounds: Power = 2^i and Levels = i. -/
def PowInv (x : TriInst) (μ : ℕ → ℤ) (fr i : ℕ) (σ : State) : Prop :=
  σ = ⟨frame (locals x fr (2 ^ i : ℕ) i 0 0 0), μ⟩

/-- **The loop that doubles** computes the number L of levels and 2^L. -/
private theorem pow_spec (C : Ctx P₀ R' p pAff pDown T r lim d x μ fr) :
    Ends lim (P₀ ++ R') d ntPow ⟨frame (locals x fr 1 0 0 0 0), μ⟩ (14 * ntLevels x.U + 6)
      fun σ' => σ' = ⟨frame (locals x fr (2 ^ ntLevels x.U : ℕ) (ntLevels x.U) 0 0 0), μ⟩ := by
  have hplaces := C.places
  have hL := two_pow_ntLevels_le C.pre.U_pos
  -- while Power ≤ Bound6: Power := 2 * Power ; Levels := Levels + 1
  refine Ends.whileBlock (PowInv x μ fr) (ntLevels x.U) (by simp [PowInv]) ?round ?done
    (by simp; omega)
  case round =>
    rintro i _ hi rfl
    have hpow : 2 ^ (i + 1) ≤ 2 ^ ntLevels x.U := Nat.pow_le_pow_right (by norm_num) hi
    have hlt : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
    rw [pow_succ'] at hpow hlt
    generalize hpw : 2 ^ i = pw at hpow hlt ⊢
    exact ⟨by light_side, by simp; omega, by light_side,
      by simp [PowInv, pow_succ', hpw, update_frame_setLocal, locals]⟩
  case done =>
    rintro _ rfl
    have hlt := lt_two_pow_ntLevels x.U
    generalize 2 ^ ntLevels x.U = pw at hL hlt ⊢
    exact ⟨by light_side, by simp; omega, rfl⟩

/-! ## The memory -/

/-- The memory of nt at the level ℓ: the array q holds the prefixes, the array r the rests, and
nothing below the free pointer has changed. -/
def NtMem (x : TriInst) (μ : ℕ → ℤ) (fr ℓ : ℕ) (μ' : ℕ → ℤ) : Prop :=
  Seg μ' fr ((negStart x.U x.AB x.BC x.AC).map (prefQ ℓ)) ∧
    Seg μ' (fr + 3 * (x.n * x.n))
      ((negStart x.U x.AB x.BC x.AC).map (prefR (ntLevels x.U) ℓ)) ∧
    Kept μ μ' fr

private theorem length_negStart {x : TriInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr) :
    (negStart x.U x.AB x.BC x.AC).length = 3 * (x.n * x.n) := by
  simp only [negStart, List.length_append, length_affL, hpre.lenAB, hpre.lenBC, hpre.lenAC]
  omega

/-- The numbers at the start are between 0 and 6U, and below 2^L. -/
private theorem negStart_range {x : TriInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr) :
    ∀ z ∈ negStart x.U x.AB x.BC x.AC, 0 ≤ z ∧ z ≤ 6 * (x.U : ℤ) ∧ z < 2 ^ ntLevels x.U := by
  intro z hz
  obtain ⟨h0, h1⟩ := bounds_of_mem_negStart hpre.leAB hpre.leBC hpre.leAC z hz
  have h2 : ((6 * x.U : ℕ) : ℤ) < ((2 ^ ntLevels x.U : ℕ) : ℤ) := by
    exact_mod_cast lt_two_pow_ntLevels x.U
  push_cast at h2
  exact ⟨h0, h1, by omega⟩

/-- The three shifted and doubled matrices, one after the other, are the array r at the start. -/
private theorem seg_negStart (hpre : x.Pre μ fr) {μ' : ℕ → ℤ} {a : ℕ}
    (h1 : Seg μ' (a + 3 * (x.n * x.n)) (affL 2 (2 * x.U) x.AB))
    (h2 : Seg μ' (a + 4 * (x.n * x.n)) (affL 2 (2 * x.U) x.BC))
    (h3 : Seg μ' (a + 5 * (x.n * x.n)) (affL (-2) (4 * x.U) x.AC)) :
    Seg μ' (a + 3 * (x.n * x.n)) (negStart x.U x.AB x.BC x.AC) := by
  rw [negStart, seg_append, seg_append]
  simp only [length_affL, hpre.lenAB, hpre.lenBC]
  rw [show a + 3 * (x.n * x.n) + x.n * x.n = a + 4 * (x.n * x.n) by omega,
    show a + 4 * (x.n * x.n) + x.n * x.n = a + 5 * (x.n * x.n) by omega]
  exact ⟨h1, h2, h3⟩

/-- The products and the sums that are formed in the first three calls of affine fit in a word. -/
private theorem fits_of_absLe {l : List ℤ} {U W : ℤ} (hl : AbsLe l U) (hW : 24 * U + 8 ≤ W) :
    (∀ w ∈ l, |2 * w| ≤ W ∧ |2 * w + 2 * U| ≤ W) ∧
      ∀ w ∈ l, |-2 * w| ≤ W ∧ |-2 * w + 4 * U| ≤ W := by
  constructor <;> intro w hw <;> have := abs_le.1 (hl w hw) <;> simp only [abs_le] <;> omega

/-- **The four calls of affine** fill the arrays r and q for the top level. -/
private theorem fill_spec (C : Ctx P₀ R' p pAff pDown T r lim d x μ fr) (pw lv rd ans res : ℤ) :
    Ends lim (P₀ ++ R') d (ntFill pAff) ⟨frame (locals x fr pw lv rd ans res), μ⟩
      (120 * (x.n * x.n) + 60) fun σ' => ∃ res' μ',
        σ' = ⟨frame (locals x fr pw lv rd ans res'), μ'⟩ ∧ NtMem x μ fr (ntLevels x.U) μ' := by
  have hpre := C.pre
  have hplaces := C.places
  have hlenZ := length_negStart hpre
  have hZ := negStart_range hpre
  have hW : 24 * (x.U : ℤ) + 8 ≤ lim.word := by omega
  unfold ntFill
  -- Res := pAff(Cells, MatAB, 2, 2 * Bound, RestAB)
  refine Ends.callToThen (C.affine_meets (m := 2) (c := 2 * x.U) (dst := fr + 3 * (x.n * x.n))
    hpre.segAB (by omega) (fits_of_absLe hpre.leAB hW).1) ?_
    (ha := by light_side [hpre.lenAB]) (hT := by simp [hpre.lenAB]; omega)
  rintro r₁ μ₁ ⟨s₁, o₁⟩
  -- Res := pAff(Cells, MatBC, 2, 2 * Bound, RestBC)
  refine Ends.callToThen (C.affine_meets (m := 2) (c := 2 * x.U) (dst := fr + 4 * (x.n * x.n))
    hpre.segBC.keep (by omega) (fits_of_absLe hpre.leBC hW).1) ?_
    (ha := by light_side [hpre.lenBC]) (hT := by simp [hpre.lenAB, hpre.lenBC]; omega)
  rintro r₂ μ₂ ⟨s₂, o₂⟩
  -- Res := pAff(Cells, MatAC, 0 - 2, 4 * Bound, RestAC)
  refine Ends.callToThen (C.affine_meets (m := -2) (c := 4 * x.U) (dst := fr + 5 * (x.n * x.n))
    hpre.segAC.keep (by omega) (fits_of_absLe hpre.leAC hW).2) ?_ (ha := by light_side [hpre.lenAC])
    (hT := by simp [hpre.lenAB, hpre.lenBC, hpre.lenAC]; omega)
  rintro r₃ μ₃ ⟨s₃, o₃⟩
  have sZ : Seg μ₃ (fr + 3 * (x.n * x.n)) (negStart x.U x.AB x.BC x.AC) :=
    seg_negStart hpre s₁.keep s₂.keep s₃
  -- Res := pAff(Cells3, RestAB, 0, 0, PreAB)
  refine Ends.callTo (C.affine_meets (m := 0) (c := 0) (dst := fr) sZ (by omega)
    fun w _ => by simp; omega) ?_ (ha := by light_side [hlenZ])
    (hT := by simp [hpre.lenAB, hpre.lenBC, hpre.lenAC, hlenZ]; omega)
  rintro r₄ μ₄ ⟨s₄, o₄⟩
  refine ⟨r₄, μ₄, rfl, ?_, ?_, fun c hc => ?_⟩
  · rw [map_prefQ_start fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.2⟩]
    exact s₄
  · rw [map_prefR_start fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.2⟩]
    exact sZ.keep
  · light_keep

/-! ## One question -/

/-- The instance of Exact Triangle for the level ℓ and the exact value e, as it lies in the arrays
of nt. -/
def question (x : TriInst) (fr ℓ : ℕ) (e : ℤ) : TriInst :=
  ⟨x.n, 6 * x.U, fr, fr + x.n * x.n, fr + 6 * (x.n * x.n), (affL 2 (2 * x.U) x.AB).map (prefQ ℓ),
    (affL 2 (2 * x.U) x.BC).map (prefQ ℓ), negThird x.U ℓ e x.AC⟩

/-- The instance of Exact Triangle for the level ℓ and the exact value e has a zero triangle. -/
def NtYes (x : TriInst) (ℓ : ℕ) (e : ℤ) : Prop :=
  (triOf x.n ((affL 2 (2 * x.U) x.AB).map (prefQ ℓ)) ((affL 2 (2 * x.U) x.BC).map (prefQ ℓ))
    (negThird x.U ℓ e x.AC)).HasZeroTriangle

/-- The prefixes are between 0 and 6U. -/
private theorem prefQ_range (hpre : x.Pre μ fr) (ℓ : ℕ) {z : ℤ}
    (hz : z ∈ negStart x.U x.AB x.BC x.AC) :
    0 ≤ prefQ ℓ z ∧ prefQ ℓ z ≤ 6 * (x.U : ℤ) := by
  obtain ⟨h0, h1⟩ := bounds_of_mem_negStart hpre.leAB hpre.leBC hpre.leAC z hz
  exact ⟨prefQ_nonneg h0 ℓ, (prefQ_le h0 ℓ).trans h1⟩

/-- The three parts of the array q. -/
private theorem seg_parts (hpre : x.Pre μ fr) {μ' : ℕ → ℤ} {ℓ : ℕ}
    (hq : Seg μ' fr ((negStart x.U x.AB x.BC x.AC).map (prefQ ℓ))) :
    Seg μ' fr ((affL 2 (2 * x.U) x.AB).map (prefQ ℓ)) ∧
      Seg μ' (fr + x.n * x.n) ((affL 2 (2 * x.U) x.BC).map (prefQ ℓ)) ∧
      Seg μ' (fr + 2 * (x.n * x.n)) ((affL (-2) (4 * x.U) x.AC).map (prefQ ℓ)) := by
  simp only [negStart, List.map_append] at hq
  rw [seg_append, seg_append] at hq
  simp only [List.length_map, length_affL, hpre.lenAB, hpre.lenBC] at hq
  rwa [show fr + x.n * x.n + x.n * x.n = fr + 2 * (x.n * x.n) by omega] at hq

/-- The question is an instance of Exact Triangle as the task prescribes. -/
private theorem question_pre (hpre : x.Pre μ fr) {μ' : ℕ → ℤ} {ℓ : ℕ} {e : ℤ} (he : e = 2 ∨ e = 3)
    (hq : Seg μ' fr ((negStart x.U x.AB x.BC x.AC).map (prefQ ℓ)))
    (hthird : Seg μ' (fr + 6 * (x.n * x.n)) (negThird x.U ℓ e x.AC)) :
    (question x fr ℓ e).Pre μ' (fr + 7 * (x.n * x.n)) := by
  obtain ⟨hqX, hqY, -⟩ := seg_parts hpre hq
  have hle : ∀ l : List ℤ, (∀ z ∈ l, z ∈ negStart x.U x.AB x.BC x.AC) →
      AbsLe (l.map (prefQ ℓ)) ((6 * x.U : ℕ) : ℤ) := by
    intro l hl y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have := prefQ_range hpre ℓ (hl z hz)
    push_cast
    exact abs_le.2 ⟨by omega, by omega⟩
  have hU := hpre.U_pos
  exact {
    n_pos := hpre.n_pos
    U_pos := by simp only [question]; omega
    lenAB := by simp [question, hpre.lenAB]
    lenBC := by simp [question, hpre.lenBC]
    lenAC := by simp [question, negThird, hpre.lenAC]
    segAB := hqX
    segBC := hqY
    segAC := hthird
    leAB := hle _ fun z hz => by simp [negStart, hz]
    leBC := hle _ fun z hz => by simp [negStart, hz]
    leAC := fun y hy => by
      simp only [question]
      push_cast
      exact abs_le_of_mem_negThird hpre.U_pos hpre.leAC ℓ he y hy
    belowAB := by simp only [question]; omega
    belowBC := by simp only [question]; omega
    belowAC := by simp only [question]; omega }

/-- The state of nt between two steps of a round: the locals, with some result of the last call,
and the memory at the level ℓ. -/
def St (x : TriInst) (μ : ℕ → ℤ) (fr : ℕ) (rd ans : ℤ) (ℓ : ℕ) (σ : State) : Prop :=
  ∃ (res : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (locals x fr (2 ^ ntLevels x.U : ℕ) (ntLevels x.U) rd ans res), μ'⟩ ∧
      NtMem x μ fr ℓ μ'

/-- The arrays q and r and the cells below the free pointer survive a question. -/
private theorem ntMem_of_question (hpre : x.Pre μ fr) {μ₀ μ₁ μ₂ : ℕ → ℤ} {ℓ : ℕ}
    (hm : NtMem x μ fr ℓ μ₀) (h₁ : SameOutside μ₀ μ₁ (fr + 6 * (x.n * x.n)) (x.n * x.n))
    (h₂ : Kept μ₁ μ₂ (fr + 7 * (x.n * x.n))) : NtMem x μ fr ℓ μ₂ := by
  obtain ⟨hq, hr, hk⟩ := hm
  have hlenZ := length_negStart hpre
  exact ⟨hq.keep (by light_keep [hlenZ]), hr.keep (by light_keep [hlenZ]),
    fun c hc => by light_keep⟩

/-- **One question** leaves the arrays as they are, and sets Ans to 1 if the instance for the level
ℓ and the exact value e has a zero triangle. -/
private theorem probe_spec (C : Ctx P₀ R' p pAff pDown T r lim d x μ fr) {ℓ e : ℕ}
    (he : e = 2 ∨ e = 3) {rd : ℤ} {A : Prop} {σ : State} (hσ : St x μ fr rd (flag A) ℓ σ) :
    Ends lim (P₀ ++ R') d (ntProbe p pAff e) σ (20 * (x.n * x.n) + 29 + T x.n (6 * x.U))
      (St x μ fr rd (flag (A ∨ NtYes x ℓ e)) ℓ) := by
  obtain ⟨res, μ₀, rfl, hm⟩ := hσ
  have hpre := C.pre
  have hplaces := C.places
  have he' : (e : ℤ) = 2 ∨ (e : ℤ) = 3 := by rcases he with rfl | rfl <;> simp
  have hlenV : ((affL (-2) (4 * x.U) x.AC).map (prefQ ℓ)).length = x.n * x.n := by
    simp [hpre.lenAC]
  unfold ntProbe
  -- Res := pAff(Cells, PreAC, 0 - 1, e, Third)
  refine Ends.callToThen (C.affine_meets (m := -1) (c := e) (dst := fr + 6 * (x.n * x.n))
    (seg_parts hpre hm.1).2.2 (by omega) fun w hx => ?_) ?_
    (ha := by light_side [hlenV]) (hT := by simp [hlenV]; omega)
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    have := prefQ_range hpre ℓ (z := z) (by simp [negStart, hz])
    simp only [abs_le]
    omega
  rintro r₁ μ₁ ⟨hthird, h₁⟩
  rw [hlenV] at h₁
  -- Res := pET(Verts, Bound6, PreAB, PreBC, Third, SolverFree)
  refine Ends.callToThen (C.solver.meets R' (question x fr ℓ e) (fr + 7 * (x.n * x.n))
    (question_pre hpre he' (hm.1.keep (by light_keep [length_negStart hpre])) hthird)
    { word := by simp only [etTask, question]; omega
      cells := by simp only [etTask, question]; omega
      space := C.ok.space
      depth := by simp only [etTask, question]; omega }) ?_ (by simp [etTask, question])
    (hT := by simp [etTask, question, hlenV]; omega)
  rintro r₂ μ₂ ⟨hres, h₂⟩
  replace hres : r₂ = flag (NtYes x ℓ e) := hres
  have hm₂ := ntMem_of_question hpre hm h₁ h₂
  -- if Res = 1 then Ans := 1
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by simp; omega)
    (by simp [etTask, question, hlenV]; omega)
  · have hc' : r₂ = 1 := by simpa using hc
    refine Ends.setTo 1 ⟨r₂, μ₂, ?_, hm₂⟩ (by simp; omega)
      (by simp [etTask, question, hlenV]; omega)
    rw [flag_of (Or.inr (flag_eq_one_iff.1 (hres ▸ hc')))]
    rfl
  · have hc' : ¬ r₂ = 1 := by simpa using hc
    refine Ends.skip ⟨r₂, μ₂, ?_, hm₂⟩
    rw [flag_congr (show (A ∨ NtYes x ℓ e) ↔ A from
      ⟨fun h => h.resolve_right fun hy => hc' (hres.trans (flag_of hy)), Or.inl⟩)]
    rfl

/-! ## The rounds -/

/-- One of the questions at the levels from ℓ₀ on has the answer yes. -/
def NtFound (x : TriInst) (L ℓ₀ : ℕ) : Prop :=
  ∃ ℓ, ℓ₀ ≤ ℓ ∧ ℓ < L ∧ ∃ e : ℤ, (e = 2 ∨ e = 3) ∧ NtYes x ℓ e

private theorem ntFound_step (x : TriInst) {L ℓ : ℕ} (h : ℓ < L) :
    ((NtFound x L (ℓ + 1) ∨ NtYes x ℓ 2) ∨ NtYes x ℓ 3) ↔ NtFound x L ℓ := by
  constructor
  · rintro ((⟨ℓ', h1, h2, h3⟩ | h2) | h3)
    · exact ⟨ℓ', by omega, h2, h3⟩
    · exact ⟨ℓ, le_rfl, h, 2, Or.inl rfl, h2⟩
    · exact ⟨ℓ, le_rfl, h, 3, Or.inr rfl, h3⟩
  · rintro ⟨ℓ', h1, h2, e, he, h3⟩
    by_cases hℓ : ℓ' = ℓ
    · subst hℓ
      rcases he with rfl | rfl
      · exact Or.inl (Or.inr h3)
      · exact Or.inr h3
    · exact Or.inl (Or.inl ⟨ℓ', by omega, h2, e, he, h3⟩)

/-- The number of the round can be read and changed. -/
private theorem St.round {rd ans : ℤ} {ℓ : ℕ} {σ : State} (h : St x μ fr rd ans ℓ σ) (rd' : ℤ) :
    σ.loc Round = rd ∧ St x μ fr rd' ans ℓ { σ with loc := Function.update σ.loc Round rd' } := by
  obtain ⟨res, μ', rfl, hm⟩ := h
  exact ⟨rfl, res, μ', by rw [update_frame_setLocal]; rfl, hm⟩

/-- What prefDown needs holds at every level above 0. -/
private theorem down_pre (C : Ctx P₀ R' p pAff pDown T r lim d x μ fr) {μ' : ℕ → ℤ} {ℓ : ℕ}
    (hℓ : ℓ + 1 ≤ ntLevels x.U) (hm : NtMem x μ fr (ℓ + 1) μ') :
    PrefPre lim μ' fr (fr + 3 * (x.n * x.n)) (2 ^ ntLevels x.U)
      ((negStart x.U x.AB x.BC x.AC).map (prefQ (ℓ + 1)))
      ((negStart x.U x.AB x.BC x.AC).map (prefR (ntLevels x.U) (ℓ + 1))) := by
  have hplaces := C.places
  have hlenZ := length_negStart C.pre
  have hL : ((2 ^ ntLevels x.U : ℕ) : ℤ) ≤ ((12 * x.U : ℕ) : ℤ) := by
    exact_mod_cast two_pow_ntLevels_le C.pre.U_pos
  push_cast at hL
  refine ⟨hm.1, hm.2.1, by simp, C.ok.space, by simp [hlenZ]; omega, by simp [hlenZ]; omega,
    by simp [hlenZ], by omega, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have := prefQ_range C.pre (ℓ + 1) hz
    simp only [abs_le]
    omega
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have h0 := prefR_nonneg (ntLevels x.U) (ℓ + 1) z
    have h1 := prefR_lt hℓ z
    simp only [abs_le]
    omega

/-- **One round**: from the level ℓ + 1 to the level ℓ, and the two questions at the level ℓ. -/
private theorem round_spec (C : Ctx P₀ R' p pAff pDown T r lim d x μ fr) {ℓ : ℕ}
    (hℓ : ℓ + 1 ≤ ntLevels x.U) {rd : ℤ} {σ : State}
    (hσ : St x μ fr rd (flag (NtFound x (ntLevels x.U) (ℓ + 1))) (ℓ + 1) σ) :
    Ends lim (P₀ ++ R') d (ntRound p pAff pDown) σ (154 * (x.n * x.n) + 70 + 2 * T x.n (6 * x.U))
      (St x μ fr rd (flag (NtFound x (ntLevels x.U) ℓ)) ℓ) := by
  obtain ⟨res, μ₀, rfl, hm⟩ := hσ
  have hplaces := C.places
  have hlenZ := length_negStart C.pre
  unfold ntRound
  -- Res := pDown(Cells3, PreAB, RestAB, Power)
  refine Ends.callToThen (prefDown_meets C.down (down_pre C hℓ hm)) ?_ (by simp [hlenZ])
    (hT := by simp [hlenZ]; omega)
  rintro r₁ μ₁ ⟨hq, hr, hrest⟩
  rw [zipWith_shiftQ hℓ] at hq
  rw [map_shiftR hℓ] at hr
  have hσ₁ : St x μ fr rd (flag (NtFound x (ntLevels x.U) (ℓ + 1))) ℓ
      ⟨frame (locals x fr (2 ^ ntLevels x.U : ℕ) (ntLevels x.U) rd
        (flag (NtFound x (ntLevels x.U) (ℓ + 1))) r₁), μ₁⟩ :=
    ⟨r₁, μ₁, rfl, hq, hr,
      fun c hc => (hrest c (Or.inl hc) (Or.inl (by omega))).trans (hm.2.2 c hc)⟩
  -- the question for e = 2, then the question for e = 3
  refine Ends.next _ ((probe_spec C (Or.inl rfl) hσ₁).mono le_rfl fun σ₂ hσ₂ => ?_)
    (by simp [hlenZ]; omega)
  refine (probe_spec C (Or.inr rfl) hσ₂).mono (by simp [hlenZ]; omega) fun σ₃ hσ₃ => ?_
  rwa [flag_congr (by simpa using ntFound_step x (Nat.lt_of_succ_le hℓ))] at hσ₃

/-- **The L rounds**: in the end Ans says whether one of the questions at the levels below L was
answered yes. -/
private theorem rounds_spec (C : Ctx P₀ R' p pAff pDown T r lim d x μ fr) {res : ℤ} {μ' : ℕ → ℤ}
    (hm : NtMem x μ fr (ntLevels x.U) μ') :
    Ends lim (P₀ ++ R') d (ntRounds p pAff pDown)
      ⟨frame (locals x fr (2 ^ ntLevels x.U : ℕ) (ntLevels x.U) 0 0 res), μ'⟩
      (8 + ntLevels x.U * (154 * (x.n * x.n) + 78 + 2 * T x.n (6 * x.U)))
      (St x μ fr (ntLevels x.U) (flag (NtFound x (ntLevels x.U) 0)) 0) := by
  have hplaces := C.places
  have hL : ((ntLevels x.U : ℕ) : ℤ) ≤ ((12 * x.U : ℕ) : ℤ) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := ntLevels x.U)).le.trans
      (two_pow_ntLevels_le C.pre.U_pos)
  push_cast at hL
  unfold ntRounds
  -- Ans := 0
  light_set 0
  -- for Round < Levels: the rounds
  refine Ends.for (fun t σ => St x μ fr t (flag (NtFound x (ntLevels x.U) (ntLevels x.U - t)))
    (ntLevels x.U - t) σ) (ntLevels x.U) (154 * (x.n * x.n) + 70 + 2 * T x.n (6 * x.U))
    ?start ?round ?done ?bound (by omega) ?time
  case start =>
    refine ⟨res, μ', ?_, hm⟩
    rw [flag_of_not (by rintro ⟨ℓ, h1, h2, -⟩; omega), update_frame_setLocal]
    rfl
  case round =>
    intro t σ ht _ hσ
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ntLevels x.U - t = ℓ + 1 := ⟨ntLevels x.U - t - 1, by omega⟩
    rw [show ntLevels x.U - (t + 1) = ℓ by omega]
    rw [hℓ] at hσ
    refine (round_spec C (by omega) hσ).mono le_rfl fun σ' hσ' => ?_
    exact_mod_cast hσ'.round ((t : ℤ) + 1)
  case done =>
    intro σ _ hσ
    simpa using hσ
  case bound =>
    rintro t _ - - ⟨res', μ'', rfl, -⟩
    exact ⟨trivial, rfl⟩
  case time =>
    simp
    ring_nf
    omega

/-! ## The procedure -/

/-- **nt is correct**, in every program that begins with the solver's program and has the two loops
over arrays. -/
theorem nt_spec (C : Ctx P₀ R' p pAff pDown T r lim d x μ fr) :
    Ends lim (P₀ ++ R') d (ntBody p pAff pDown) ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, fr], μ⟩
      (ntTime T x.n x.U) fun σ' =>
        σ'.loc 0 = flag (triOf x.n x.AB x.BC x.AC).HasNegativeTriangle ∧ Kept μ σ'.mem fr := by
  have hpre := C.pre
  have hrounds : ntLevels x.U * (154 * (x.n * x.n) + 92 + 2 * T x.n (6 * x.U)) =
      ntLevels x.U * (154 * (x.n * x.n) + 78 + 2 * T x.n (6 * x.U)) + 14 * ntLevels x.U := by
    ring
  unfold ntBody ntTime
  -- ntInit
  refine Ends.next _ ((init_spec C).mono le_rfl ?_) (by simp [ntInit]; omega)
  rintro _ rfl
  -- ntPow
  refine Ends.next _ ((pow_spec C).mono le_rfl ?_) (by simp [ntInit]; omega)
  rintro _ rfl
  -- ntFill
  refine Ends.next _ ((fill_spec C _ _ _ _ _).mono le_rfl ?_) (by simp [ntInit]; omega)
  rintro _ ⟨res, μ₁, rfl, hm⟩
  -- ntRounds
  refine Ends.next _ ((rounds_spec C hm).mono le_rfl ?_) (by simp [ntInit]; omega)
  rintro _ ⟨res', μ₂, rfl, hm₂⟩
  -- the result is Ans
  refine Ends.setTo (flag (NtFound x (ntLevels x.U) 0)) ⟨?_, hm₂.2.2⟩ (hT := by
    simp [ntInit]; omega)
  have h3 : 3 * x.U < 2 ^ ntLevels x.U := by have := lt_two_pow_ntLevels x.U; omega
  refine flag_congr ?_
  rw [hasNegativeTriangle_iff_exists_level hpre.lenAB hpre.lenBC hpre.lenAC hpre.leAB hpre.leBC
    hpre.leAC h3]
  exact ⟨fun ⟨ℓ, _, h2, h⟩ => ⟨ℓ, h2, h⟩, fun ⟨ℓ, h2, h⟩ => ⟨ℓ, Nat.zero_le _, h2, h⟩⟩

end NegHost

/-- The need of nt is polynomially bounded if the need of the solver is. -/
theorem polyNeed_ntNeed {r : ℕ → ℕ → Need} (h : PolyNeed r) : PolyNeed (ntNeed r) := by
  unfold ntNeed
  poly_need [h.word, h.cells, h.depth]

/-- **Negative Triangle from Exact Triangle**: from every solver of Exact Triangle, the three
procedures affine, prefDown, nt make a solver of Negative Triangle. -/
theorem isHost_nt : IsHost etTask ntTask ntTime ntNeed := by
  refine ⟨fun P p T r hsol => ⟨[affineBody, prefDownBody, ntBody p P.length (P.length + 1)],
    P.length + 2, ntBody p P.length (P.length + 1), by simp, fun R lim d x μ fr hpre hok => ?_⟩,
    fun r => polyNeed_ntNeed⟩
  rw [List.append_assoc]
  exact NegHost.nt_spec ⟨hsol, by simp, by simp, hpre, hok⟩

end Light.Sec3

end
end

section

/-!
# Theorem 17, second step: the instances

With `s = ⌊√D⌋`, the part `C` is split into `h` pieces of at most `⌈s/g⌉` vertices, the pairs
`(a,b)` are grouped by `ϱ = w(a,b) mod p` into the sets `W_ϱ`, and every `W_ϱ` is cut into chunks of
at most `n²/√D` pairs.  There is one instance of Lop-AE-SparseTri(n, D) for each chunk and each
piece.  As in the paper:

* the pieces, and `h ≤ ⌈ng/s⌉` (`existsUnique_mem_piece`, `card_piece_le`,
  `numPieces_le`);
* the sets `W_ϱ` and their chunks (`TriangleInstance.existsUnique_mem_residueClass`,
  `TriangleInstance.card_chunkOf_le`);
* there are at most `p + √D ≤ 2√D` chunks in all (`TriangleInstance.totalChunks_le`); as a chunk
  holds a whole number of pairs, this rests on `n² < (s + 1)⌊n²/√D⌋ + p` (`sq_lt_mul_queryCap_add`);
* the middle part has at most `sp ≤ D` vertices (`TriangleInstance.middleAtMost_lopInstance`);
* within a chunk, `S(a,b,c) ≡ 0 (mod p)` is an equality of labels
  (`TriangleInstance.S_modEq_zero_iff`), so a query pair has a common neighbor if and only if some
  `c` in the piece has `S(a,b,c) ≡ 0 (mod p)` (`TriangleInstance.inTriangle_lopInstance_iff`);
* there are at most `2√D h ≤ 4ng` instances (`le_sOf_and_sqrt_le`,
  `TriangleInstance.card_instanceIndices_le`).

The file ends with a remark of Section 3.1 and of Remark 20: a vertex of `A` or `B` has at most
`⌈s/g⌉` neighbors in an instance (`TriangleInstance.ncard_nbr_lopInstance_le`).  Nothing else rests
on it.
-/

@[expose] public section

namespace ThreeSumApsp

variable {n D g p : ℕ}

/-! ### The pieces -/

/-- `s = ⌊√D⌋ ≤ √D`. -/
theorem sOf_le_sqrt (D : ℕ) : (sOf D : ℝ) ≤ Real.sqrt D := Nat.floor_le (Real.sqrt_nonneg _)

/-- `√D < s + 1`. -/
theorem sqrt_lt_sOf_add_one (D : ℕ) : Real.sqrt D < (sOf D : ℝ) + 1 := Nat.lt_floor_add_one _

/-- `s > 0` because `D ≥ 16`. -/
private theorem sOf_pos (hD : 16 ≤ D) : (0 : ℝ) < sOf D := by
  linarith [Real.four_le_sqrt_natCast_of_sixteen_le hD, sqrt_lt_sOf_add_one D]

/-- The bound `⌈s/g⌉` on the size of a piece is at least 1. -/
theorem pieceSize_pos (hD : 16 ≤ D) (hg1 : 1 ≤ g) : 0 < pieceSize D g :=
  Nat.ceil_pos.mpr (div_pos (sOf_pos hD) (by exact_mod_cast hg1))

/-- `⌈s/g⌉ ≤ s` because `g ≥ 1`. -/
private theorem pieceSize_le_sOf (hg1 : 1 ≤ g) : pieceSize D g ≤ sOf D :=
  Nat.ceil_le.mpr (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hg1))

/-- A vertex lies in the piece number `k` exactly if its number divided by `⌈s/g⌉` is `k`. -/
theorem mem_piece {k : ℕ} (c : Fin n) : c ∈ piece n D g k ↔ c.val / pieceSize D g = k := by
  simp [piece]

/-- Proof of Theorem 17: "split C into pieces C₁, …, C_h of at most ⌈s/g⌉ vertices each": every
vertex of `C` lies in exactly one of the `h` pieces. -/
theorem existsUnique_mem_piece (hD : 16 ≤ D) (hg1 : 1 ≤ g) (c : Fin n) :
    ∃! k, k < numPieces n D g ∧ c ∈ piece n D g k := by
  refine ⟨c.val / pieceSize D g, ⟨?_, (mem_piece c).mpr rfl⟩,
    fun k hk => ((mem_piece c).mp hk.2).symm⟩
  refine Nat.lt_ceil.mpr (lt_of_le_of_lt Nat.cast_div_le ?_)
  exact div_lt_div_of_pos_right (by exact_mod_cast c.isLt)
    (by exact_mod_cast pieceSize_pos hD hg1)

/-- Proof of Theorem 17, "pieces [...] of at most ⌈s/g⌉ vertices each": `|C_k| ≤ ⌈s/g⌉`, because the
numbers of the vertices of the piece number `k` lie in `[k ⌈s/g⌉, (k + 1) ⌈s/g⌉)`. -/
theorem card_piece_le (hD : 16 ≤ D) (hg1 : 1 ≤ g) (n k : ℕ) :
    (piece n D g k).card ≤ pieceSize D g :=
  Finset.univ.card_filter_div_eq_le (fun _ _ _ _ h => Fin.ext h) (pieceSize_pos hD hg1) k

/-- Proof of Theorem 17: "so that h ≤ ⌈ng/s⌉". -/
theorem numPieces_le (hD : 16 ≤ D) (hg1 : 1 ≤ g) :
    numPieces n D g ≤ ⌈(n : ℝ) * (g : ℝ) / (sOf D : ℝ)⌉₊ := by
  have hsize : (0 : ℝ) < pieceSize D g := by exact_mod_cast pieceSize_pos hD hg1
  have hg : (0 : ℝ) < g := by exact_mod_cast hg1
  -- `s ≤ ⌈s/g⌉ g`
  have hs : (sOf D : ℝ) ≤ (pieceSize D g : ℝ) * (g : ℝ) := (div_le_iff₀ hg).mp (Nat.le_ceil _)
  refine Nat.ceil_mono ?_
  rw [div_le_div_iff₀ hsize (sOf_pos hD)]
  calc (n : ℝ) * (sOf D : ℝ) ≤ (n : ℝ) * ((pieceSize D g : ℝ) * (g : ℝ)) := by gcongr
    _ = (n : ℝ) * (g : ℝ) * (pieceSize D g : ℝ) := by ring

/-! ### Residues -/

/-- The residue of the integer `x` modulo `p`, as an element of `Fin p`. -/
def resFin (hp : p ≠ 0) (x : ℤ) : Fin p :=
  ⟨(x % (p : ℤ)).toNat, Int.toNat_emod_lt (Nat.pos_of_ne_zero hp) x⟩

/-- The residue of `x` is congruent to `x`. -/
theorem resFin_modEq (hp : p ≠ 0) (x : ℤ) : ((resFin hp x : ℕ) : ℤ) ≡ x [ZMOD (p : ℤ)] := by
  rw [resFin, Int.natCast_toNat_emod (Nat.pos_of_ne_zero hp)]
  exact Int.mod_modEq x p

/-- An element of `Fin p` is congruent to `x` modulo `p` exactly if it is the residue of `x`. -/
private theorem modEq_iff_eq_resFin (hp : p ≠ 0) (σ : Fin p) (x : ℤ) :
    ((σ : ℕ) : ℤ) ≡ x [ZMOD (p : ℤ)] ↔ σ = resFin hp x := by
  refine ⟨fun h => ?_, fun h => h ▸ resFin_modEq hp x⟩
  -- Two congruent numbers in `{0, …, p − 1}` are equal.
  have hmod : (σ : ℕ) ≡ (resFin hp x : ℕ) [MOD p] :=
    (Int.natCast_modEq_iff).mp (h.trans (resFin_modEq hp x).symm)
  exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hmod σ.isLt (resFin hp x).isLt)

/-! ### The arithmetic behind the two counts -/

/-- The number `⌈|S|/cap⌉` of chunks of `S` satisfies `⌈|S|/cap⌉ cap ≤ |S| + cap − 1`. -/
private theorem numChunks_mul_le (S : Finset (Fin n × Fin n)) (cap : ℕ) (hcap : 1 ≤ cap) :
    numChunks S cap * cap + 1 ≤ S.card + cap := by
  rw [numChunks, Nat.ceil_div_eq_ceilDiv _ hcap]
  exact Nat.ceilDiv_mul_lt hcap

/-- `s + 1` exceeds `√D` by at least `1/(2√D + 1)`: since `(s + 1)²` and `D` are integers,
`1 ≤ (s + 1)² − D = (s + 1 − √D)(s + 1 + √D)`. -/
private theorem one_le_gap_mul (D : ℕ) :
    1 ≤ ((sOf D : ℝ) + 1 - Real.sqrt D) * (2 * Real.sqrt D + 1) := by
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (Nat.cast_nonneg D)
  have hle := sOf_le_sqrt D
  have hlt := sqrt_lt_sOf_add_one D
  have hinteger : (D : ℝ) + 1 ≤ ((sOf D : ℝ) + 1) ^ 2 := by
    have hreal : (D : ℝ) < ((sOf D : ℝ) + 1) ^ 2 :=
      hsq ▸ pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero
    have hnat : D < (sOf D + 1) ^ 2 := by exact_mod_cast hreal
    exact_mod_cast hnat
  calc (1 : ℝ) ≤ ((sOf D : ℝ) + 1) ^ 2 - Real.sqrt D ^ 2 := by linarith [hinteger, hsq]
    _ = ((sOf D : ℝ) + 1 - Real.sqrt D) * ((sOf D : ℝ) + 1 + Real.sqrt D) := by ring
    _ ≤ ((sOf D : ℝ) + 1 - Real.sqrt D) * (2 * Real.sqrt D + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- The inequality behind "at most p + √D [...] chunks": `n² < (s + 1) ⌊n²/√D⌋ + p`.

Write `r = √D`, `x = n²/r` and `δ = s + 1 − r`.  Then
`(s + 1)⌊x⌋ > (s + 1)(x − 1) = n² + xδ − (s + 1)`, so it is enough that `xδ ≥ r/2 + 1 ≥ s + 1 − p`.
This holds because `x ≥ r³` (as `D ≤ n`), `δ ≥ 1/(2r + 1)` (as `D` is an integer) and `r ≥ 4`. -/
private theorem sq_lt_mul_queryCap_add (hD : 16 ≤ D) (hDn : D ≤ n)
    (hp : Real.sqrt D / 2 ≤ (p : ℝ)) : n ^ 2 < (sOf D + 1) * queryCap n D + p := by
  have hgap := one_le_gap_mul D
  have hs := sOf_le_sqrt D
  set r := Real.sqrt D with hr
  set δ := (sOf D : ℝ) + 1 - r with hδ
  set x := (n : ℝ) ^ 2 / r with hx
  have hr4 : 4 ≤ r := Real.four_le_sqrt_natCast_of_sixteen_le hD
  have hxr : x * r = (n : ℝ) ^ 2 := div_mul_cancel₀ _ (by linarith)
  have hx3 : r ^ 3 ≤ x := by
    rw [hx, le_div_iff₀ (by linarith)]
    calc r ^ 3 * r = (r ^ 2) ^ 2 := by ring
      _ = (D : ℝ) ^ 2 := by rw [hr, Real.sq_sqrt (Nat.cast_nonneg D)]
      _ ≤ (n : ℝ) ^ 2 := by gcongr
  have hxδ : r / 2 + 1 ≤ x * δ := by
    refine le_of_mul_le_mul_right ?_ (show 0 < 2 * r + 1 by linarith)
    calc (r / 2 + 1) * (2 * r + 1) ≤ r ^ 3 := by
          -- `r³ ≥ 4r²` and `r² ≥ 4r`
          linarith [mul_le_mul_of_nonneg_right hr4 (sq_nonneg r),
            mul_le_mul_of_nonneg_right hr4 (show 0 ≤ r by linarith)]
      _ ≤ x * 1 := by rw [mul_one]; exact hx3
      _ ≤ x * (δ * (2 * r + 1)) :=
          mul_le_mul_of_nonneg_left hgap (le_trans (by positivity) hx3)
      _ = x * δ * (2 * r + 1) := by ring
  have hfloor : x < (queryCap n D : ℝ) + 1 := Nat.lt_floor_add_one _
  have hmain : (n : ℝ) ^ 2 < ((sOf D : ℝ) + 1) * (queryCap n D : ℝ) + p :=
    calc (n : ℝ) ^ 2 = x * r := hxr.symm
      _ ≤ x * r + x * δ - ((sOf D : ℝ) + 1) + r / 2 := by
          -- `s + 1 ≤ r + 1 ≤ xδ + r/2`
          linarith [hxδ, hs]
      _ = ((sOf D : ℝ) + 1) * (x - 1) + r / 2 := by rw [hδ]; ring
      _ < ((sOf D : ℝ) + 1) * (queryCap n D : ℝ) + p :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith [hfloor]) (by positivity)) hp
  exact_mod_cast hmain

/-- Proof of Theorem 17: the two facts used for the count of the instances, "s ≥ √D − 1 ≥ 3√D/4
because D ≥ 16, and √D ≤ √n ≤ 2n/3 because D ≤ n and we may assume n ≥ 3". -/
theorem le_sOf_and_sqrt_le (hD : 16 ≤ D) (hDn : D ≤ n) :
    3 * Real.sqrt D / 4 ≤ (sOf D : ℝ) ∧ Real.sqrt D ≤ 2 * (n : ℝ) / 3 := by
  have hsqrtD := Real.four_le_sqrt_natCast_of_sixteen_le hD
  have hsqrtn := Real.four_le_sqrt_natCast_of_sixteen_le (hD.trans hDn)
  constructor
  · calc 3 * Real.sqrt D / 4 ≤ Real.sqrt D - 1 := by linarith
      _ ≤ (sOf D : ℝ) := by linarith [sqrt_lt_sOf_add_one D]
  · calc Real.sqrt D ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hDn)
      _ ≤ 2 * (n : ℝ) / 3 := by
          -- `n = √n √n ≥ 4√n`
          linarith [mul_le_mul_of_nonneg_right hsqrtn (Real.sqrt_nonneg n),
            Real.mul_self_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

namespace TriangleInstance

variable (T : TriangleInstance ℤ n)

/-! ### The sets `W_ϱ` -/

/-- A pair lies in `W_ϱ` exactly if `ϱ` is the residue of its weight. -/
theorem mem_residueClass (hp : p ≠ 0) (ϱ : Fin p) (q : Fin n × Fin n) :
    q ∈ T.residueClass p ϱ ↔ ϱ = resFin hp (T.wAB q.1 q.2) := by
  rw [← modEq_iff_eq_resFin]
  simp only [residueClass, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨Int.ModEq.symm, Int.ModEq.symm⟩

/-- Proof of Theorem 17, the sets `W_ϱ` for `ϱ ∈ ℤ_p`: every pair `(a,b) ∈ A × B` lies in exactly
one of them. -/
theorem existsUnique_mem_residueClass (hp : p ≠ 0) (q : Fin n × Fin n) :
    ∃! ϱ : Fin p, q ∈ T.residueClass p ϱ :=
  ⟨resFin hp (T.wAB q.1 q.2), (T.mem_residueClass hp _ q).mpr rfl,
    fun ϱ hϱ => (T.mem_residueClass hp ϱ q).mp hϱ⟩

/-- The sets `W_ϱ` have `n²` pairs in all. -/
private theorem sum_card_residueClass (hp : p ≠ 0) :
    ∑ ϱ : Fin p, (T.residueClass p ϱ).card = n ^ 2 := by
  calc ∑ ϱ : Fin p, (T.residueClass p ϱ).card
      = ∑ ϱ : Fin p, ((Finset.univ : Finset (Fin n × Fin n)).filter
          fun q => resFin hp (T.wAB q.1 q.2) = ϱ).card := by
        refine Finset.sum_congr rfl fun ϱ _ => congrArg Finset.card ?_
        ext q
        rw [T.mem_residueClass hp]
        simp [eq_comm]
    _ = (Finset.univ : Finset (Fin n × Fin n)).card :=
        (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)).symm
    _ = n ^ 2 := by simp [sq]

/-! ### The chunks -/

/-- Proof of Theorem 17: "cut it into chunks of at most n²/√D query pairs".  (The chunks of `W_ϱ`
cover it: `biUnion_chunk`.) -/
theorem card_chunkOf_le (hD : 1 ≤ D) (hDn : D ≤ n) (ϱ : Fin p) (j : ℕ) :
    ((T.chunkOf D p ϱ j).card : ℝ) ≤ (n : ℝ) ^ 2 / Real.sqrt D :=
  calc ((T.chunkOf D p ϱ j).card : ℝ) ≤ (queryCap n D : ℝ) := by
        exact_mod_cast card_chunk_le _ (one_le_queryCap hD hDn) j
    _ ≤ (n : ℝ) ^ 2 / Real.sqrt D := Nat.floor_le (by positivity)

/-- There are at most `p + s` chunks in all.  Each `W_ϱ` has at most `(|W_ϱ| + cap − 1)/cap` chunks,
where `cap = ⌊n²/√D⌋`, so `p + s + 1` chunks or more would need `n² ≥ (s + 1) cap + p` pairs. -/
private theorem totalChunks_le_add_sOf (hD : 16 ≤ D) (hDn : D ≤ n) (hp0 : p ≠ 0)
    (hp : Real.sqrt D / 2 ≤ (p : ℝ)) : T.totalChunks D p ≤ p + sOf D := by
  have hsum : T.totalChunks D p * queryCap n D + p ≤ n ^ 2 + p * queryCap n D := by
    have h := Finset.sum_le_sum fun ϱ (_ : ϱ ∈ (Finset.univ : Finset (Fin p))) =>
      numChunks_mul_le (T.residueClass p ϱ) (queryCap n D) (one_le_queryCap (by omega) hDn)
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one] at h
    rwa [T.sum_card_residueClass hp0] at h
  have hpairs := sq_lt_mul_queryCap_add hD hDn hp
  by_contra hmany
  have hmul : (p + sOf D + 1) * queryCap n D ≤ T.totalChunks D p * queryCap n D :=
    Nat.mul_le_mul_right _ (by omega)
  rw [show (p + sOf D + 1) * queryCap n D = p * queryCap n D + (sOf D + 1) * queryCap n D by
    ring] at hmul
  -- `hsum` and `hmul` give `(s + 1) cap + p ≤ n²`, against `hpairs`.
  omega

/-- Proof of Theorem 17: "There are at most p + √D ≤ 2√D chunks in all."

NOTE.  A chunk holds a whole number of pairs, at most `⌊n²/√D⌋`, so the count is at most
`p + (n² − p)/⌊n²/√D⌋`, and the second term can exceed `√D` slightly.  The printed bound is still
true, because the count is an integer, `D` is an integer and `D ≤ n` (`sq_lt_mul_queryCap_add`). -/
theorem totalChunks_le (hD : 16 ≤ D) (hDn : D ≤ n) (hp : p ∈ primesInRange D) :
    (T.totalChunks D p : ℝ) ≤ (p : ℝ) + Real.sqrt D ∧
    (p : ℝ) + Real.sqrt D ≤ 2 * Real.sqrt D := by
  obtain ⟨hprime, hge, hlt⟩ := mem_primesInRange.mp hp
  have hnat : (T.totalChunks D p : ℝ) ≤ (p : ℝ) + (sOf D : ℝ) := by
    exact_mod_cast T.totalChunks_le_add_sOf hD hDn hprime.ne_zero hge
  exact ⟨by linarith [sOf_le_sqrt D], by linarith⟩

/-! ### The instances -/

/-- Proof of Theorem 17: "middle part C_k × ℤ_p, of size at most sp ≤ D".  So each instance is an
instance of Lop-AE-SparseTri(n, D). -/
theorem middleAtMost_lopInstance (hD : 16 ≤ D) (hg1 : 1 ≤ g) (hp : p ∈ primesInRange D)
    (ι : InstanceIndex p) : (T.lopInstance D g p ι).MiddleAtMost D := by
  obtain ⟨-, -, hlt⟩ := mem_primesInRange.mp hp
  have hsp : (sOf D : ℝ) * (p : ℝ) ≤ D :=
    calc (sOf D : ℝ) * (p : ℝ) ≤ Real.sqrt D * Real.sqrt D :=
          mul_le_mul (sOf_le_sqrt D) hlt.le (Nat.cast_nonneg p) (Real.sqrt_nonneg _)
      _ = D := Real.mul_self_sqrt (Nat.cast_nonneg D)
  calc Fintype.card ({c : Fin n // c ∈ piece n D g ι.2.2} × Fin p)
      = (piece n D g ι.2.2).card * p := by
        rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    _ ≤ sOf D * p := Nat.mul_le_mul_right p
        ((card_piece_le hD hg1 n ι.2.2).trans (pieceSize_le_sOf hg1))
    _ ≤ D := by exact_mod_cast hsp

/-- A query pair of the instance with index `(ϱ, j, k)` lies in `W_ϱ`, and `j` is the number of its
chunk. -/
theorem mem_lopInstance_W {T : TriangleInstance ℤ n} {ι : InstanceIndex p} {q : Fin n × Fin n}
    (hq : q ∈ (T.lopInstance D g p ι).W) :
    q ∈ T.residueClass p ι.1 ∧ rankIn (T.residueClass p ι.1) q / queryCap n D = ι.2.1 :=
  Finset.mem_filter.mp hq

/-- Proof of Theorem 17: "Within the chunk, the condition S(a,b,c) ≡ 0 (mod p) has become the
equality w(a,c) + ϱ ≡ −w(b,c) of a label of (a,c) and a label of (b,c)". -/
theorem S_modEq_zero_iff {p ϱ : ℤ} {a b : Fin n} (hϱ : T.wAB a b ≡ ϱ [ZMOD p]) (c : Fin n) :
    T.S a b c ≡ 0 [ZMOD p] ↔ T.wAC a c + ϱ ≡ -T.wBC b c [ZMOD p] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd,
    show 0 - T.S a b c = -T.wBC b c - (T.wAC a c + ϱ) + (ϱ - T.wAB a b) by
      simp only [S]; ring]
  exact dvd_add_left (Int.modEq_iff_dvd.mp hϱ)

/-- Proof of Theorem 17: "a query pair (a,b) ∈ 𝒬 has a common neighbor if and only if some c ∈ C_k
has S(a,b,c) ≡ 0 (mod p)". -/
theorem inTriangle_lopInstance_iff (hp : p ≠ 0) {ι : InstanceIndex p} {q : Fin n × Fin n}
    (hq : q ∈ (T.lopInstance D g p ι).W) :
    (T.lopInstance D g p ι).InTriangle q.1 q.2 ↔
      ∃ c ∈ piece n D g ι.2.2, T.S q.1 q.2 c ≡ 0 [ZMOD (p : ℤ)] := by
  have hϱ : T.wAB q.1 q.2 ≡ ((ι.1 : ℕ) : ℤ) [ZMOD (p : ℤ)] :=
    (Finset.mem_filter.mp (mem_lopInstance_W hq).1).2
  constructor
  · -- A common neighbor `(c, σ)` carries the label `σ` of `(a,c)` and of `(b,c)`.
    rintro ⟨⟨c, σ⟩, hA, hB⟩
    exact ⟨c, c.2, (T.S_modEq_zero_iff hϱ c).mpr (hA.symm.trans hB)⟩
  · -- If the two labels agree, the vertex `c` with that label is a common neighbor.
    rintro ⟨c, hc, hS⟩
    have hB := resFin_modEq hp (-T.wBC q.2 c)
    exact ⟨(⟨c, hc⟩, resFin hp (-T.wBC q.2 c)),
      hB.trans ((T.S_modEq_zero_iff hϱ c).mp hS).symm, hB⟩

/-- Proof of Theorem 17, "For each chunk 𝒬 ⊆ W_ϱ and each piece C_k": `(ϱ, j, k)` is the index of an
instance exactly if `j` is the number of a chunk of `W_ϱ` and `k` the number of a piece. -/
theorem mem_instanceIndices (ι : InstanceIndex p) :
    ι ∈ T.instanceIndices D g p ↔
      ι.2.1 < numChunks (T.residueClass p ι.1) (queryCap n D) ∧ ι.2.2 < numPieces n D g := by
  obtain ⟨ϱ, j, k⟩ := ι
  simp only [instanceIndices, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.mk.injEq, Prod.exists]
  exact ⟨fun ⟨_, _, _, h, h1, h2, h3⟩ => by subst h1 h2 h3; exact h,
    fun h => ⟨ϱ, j, k, h, rfl, rfl, rfl⟩⟩

/-- There are as many instances as chunks times pieces. -/
theorem card_instanceIndices (D g p : ℕ) :
    (T.instanceIndices D g p).card = T.totalChunks D p * numPieces n D g := by
  unfold instanceIndices totalChunks
  rw [Finset.card_biUnion, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun ϱ _ => ?_
    rw [Finset.card_image_of_injective _ (Prod.mk_right_injective ϱ), Finset.card_product,
      Finset.card_range, Finset.card_range]
  · intro ϱ _ ϱ' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx'
    exact hne (congrArg Prod.fst h).symm

/-- Proof of Theorem 17: "There are at most 2√D h ≤ 2√D(ng/s + 1) ≤ 4ng instances". -/
theorem card_instanceIndices_le (hD : 16 ≤ D) (hDn : D ≤ n) (hg1 : 1 ≤ g)
    (hp : p ∈ primesInRange D) :
    ((T.instanceIndices D g p).card : ℝ) ≤ 4 * (n : ℝ) * (g : ℝ) := by
  obtain ⟨hs, hsqrt⟩ := le_sOf_and_sqrt_le hD hDn
  obtain ⟨hchunks, hchunks'⟩ := T.totalChunks_le hD hDn hp
  have hs0 := sOf_pos hD
  have hpieces : (numPieces n D g : ℝ) ≤ (n : ℝ) * (g : ℝ) / (sOf D : ℝ) + 1 :=
    calc (numPieces n D g : ℝ) ≤ (⌈(n : ℝ) * (g : ℝ) / (sOf D : ℝ)⌉₊ : ℝ) := by
          exact_mod_cast numPieces_le hD hg1
      _ ≤ (n : ℝ) * (g : ℝ) / (sOf D : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  -- `2√D · ng/s ≤ 8ng/3` because `s ≥ 3√D/4`, and `2√D ≤ 4n/3 ≤ 4ng/3`.
  have hmain :
      Real.sqrt D * ((n : ℝ) * (g : ℝ) / (sOf D : ℝ)) ≤ 4 / 3 * ((n : ℝ) * (g : ℝ)) := by
    rw [← mul_div_assoc, div_le_iff₀ hs0]
    calc Real.sqrt D * ((n : ℝ) * (g : ℝ))
        = 4 / 3 * ((n : ℝ) * (g : ℝ)) * (3 * Real.sqrt D / 4) := by ring
      _ ≤ 4 / 3 * ((n : ℝ) * (g : ℝ)) * (sOf D : ℝ) := by gcongr
  have hng : (n : ℝ) ≤ (n : ℝ) * (g : ℝ) :=
    le_mul_of_one_le_right (Nat.cast_nonneg n) (by exact_mod_cast hg1)
  calc ((T.instanceIndices D g p).card : ℝ)
      = (T.totalChunks D p : ℝ) * (numPieces n D g : ℝ) := by
        rw [card_instanceIndices, Nat.cast_mul]
    _ ≤ 2 * Real.sqrt D * (numPieces n D g : ℝ) := by gcongr; exact hchunks.trans hchunks'
    _ ≤ 2 * Real.sqrt D * ((n : ℝ) * (g : ℝ) / (sOf D : ℝ) + 1) := by gcongr
    _ ≤ 4 * (n : ℝ) * (g : ℝ) := by linarith [hmain, hng, hsqrt]

end TriangleInstance

/-! ### The neighborhoods in an instance -/

/-- Section 3.1, offline Set Disjointness: "the sets are the neighborhoods in M of the vertices of A
and B".  The set of `a ∈ A`. -/
def LopInstance.nbrA (I : LopInstance n) (a : Fin n) : Set I.M := {v | I.adjA a v}

/-- Section 3.1, offline Set Disjointness: the set of `b ∈ B`. -/
def LopInstance.nbrB (I : LopInstance n) (b : Fin n) : Set I.M := {v | I.adjB v b}

/-- The graph of a function into `Fin p` has as many points as the domain. -/
private theorem ncard_graph {α : Type} [Fintype α] (f : α → Fin p) :
    {v : α × Fin p | v.2 = f v.1}.ncard = Fintype.card α := by
  have h : {v : α × Fin p | v.2 = f v.1} = Set.range fun c : α => (c, f c) := by
    ext ⟨c, σ⟩
    simp [eq_comm]
  rw [h, ← Set.image_univ, Set.ncard_image_of_injective _ fun c c' hc => congrArg Prod.fst hc,
    Set.ncard_univ, Nat.card_eq_fintype_card]

/-- Section 3.1, "The reductions below [...] produce at most n²/√D query pairs and sets of at most
√D elements", and Remark 20, "every vertex of A has O(√D/g) neighbors in the middle part": in an
instance of the reduction, a vertex of `A` or of `B` has exactly one neighbor `(c, σ)` for every
`c ∈ C_k`, hence at most `⌈s/g⌉` neighbors.  (And `⌈s/g⌉ ≤ s ≤ √D`; for `g ≤ √D` also
`⌈s/g⌉ ≤ 2√D/g`, `pieceSize_le_two_mul_sqrt_div`.) -/
theorem TriangleInstance.ncard_nbr_lopInstance_le (T : TriangleInstance ℤ n) (hD : 16 ≤ D)
    (hg1 : 1 ≤ g) (hp : p ≠ 0) (ι : InstanceIndex p) :
    (∀ a, ((T.lopInstance D g p ι).nbrA a).ncard ≤ pieceSize D g) ∧
    (∀ b, ((T.lopInstance D g p ι).nbrB b).ncard ≤ pieceSize D g) := by
  -- The neighbors of a vertex are the graph of the function that sends `c` to its label.
  have hgraph : ∀ (f : {c : Fin n // c ∈ piece n D g ι.2.2} → ℤ),
      {v : {c : Fin n // c ∈ piece n D g ι.2.2} × Fin p |
        ((v.2 : ℕ) : ℤ) ≡ f v.1 [ZMOD (p : ℤ)]}.ncard ≤ pieceSize D g := by
    intro f
    refine le_trans (le_of_eq ?_) (card_piece_le hD hg1 n ι.2.2)
    rw [← Fintype.card_coe, ← ncard_graph fun c => resFin hp (f c)]
    congr 1
    ext v
    exact modEq_iff_eq_resFin hp v.2 _
  exact ⟨fun a => hgraph fun c => T.wAC a c + ((ι.1 : ℕ) : ℤ), fun b => hgraph fun c => -T.wBC b c⟩

end ThreeSumApsp

end
end

section

/-!
# Theorem 17, third step: witnesses

For every query pair that the oracle accepts, the piece `C_k` of its instance is scanned for a `c`
with `S(a,b,c) = 0`, and the scans stop at the first zero triangle.  As in the paper:

* a zero triangle is always found (`TriangleInstance.exists_mem_acceptedPairs`);
* a failed scan contains a false positive of `p`
  (`TriangleInstance.exists_isFalsePositive_of_mem_failedScans`), and distinct scans contain
  distinct false positives (`TriangleInstance.eq_of_mem_acceptedPairs`), so there are at most `F(p)`
  failed scans (`TriangleInstance.card_le_F_of_distinct_scans`,
  `TriangleInstance.card_failedScans_le`);
* a scan looks at at most `⌈s/g⌉ ≤ 2√D/g` vertices (`pieceSize_le_two_mul_sqrt_div`), so the scans
  cost `O((F(p) + 1)√D/g) = O(κ n³ log n/g)` (`TriangleInstance.F_add_one_mul_pieceSize_le`).

`Theorem17.correctness` puts the first two together.

The program for Theorem 17 works on lists, and for its lists the sentences of this step are lemmas
of their own: `HostData.found_m` answers `TriangleInstance.exists_mem_acceptedPairs`,
`HostData.exists_false_positive` answers
`TriangleInstance.exists_isFalsePositive_of_mem_failedScans`, `HostData.Valid.eq_of_place_eq`
answers `TriangleInstance.eq_of_mem_acceptedPairs`, and `HostData.sum_fails_le` answers
`TriangleInstance.card_failedScans_le`.  The two proofs share `F(p)`, the first step of the
proof, the number of instances and the counting step `TriangleInstance.card_le_F_of_distinct_scans`;
no theorem about programs rests on another lemma of this file.
-/

@[expose] public section

namespace ThreeSumApsp

variable {n D g p : ℕ}

namespace TriangleInstance

variable {T : TriangleInstance ℤ n}

/-! ### Scans and accepted pairs -/

/-- Proof of Theorem 17, "scan the piece C_k of its instance for a c with S(a,b,c) = 0": a `c` that
a scan returns lies in the piece and has `S(a,b,c) = 0`. -/
theorem scanPiece_eq_some {k : ℕ} {a b c : Fin n} (h : T.scanPiece D g k a b = some c) :
    c ∈ piece n D g k ∧ T.S a b c = 0 := by
  have hmem := List.mem_of_find?_eq_some h
  rw [List.mem_filter] at hmem
  exact ⟨by simpa using hmem.2, by simpa using List.find?_some h⟩

/-- A scan fails exactly if the piece has no `c` with `S(a,b,c) = 0`. -/
theorem scanPiece_eq_none_iff {k : ℕ} {a b : Fin n} :
    T.scanPiece D g k a b = none ↔ ∀ c ∈ piece n D g k, T.S a b c ≠ 0 := by
  unfold scanPiece
  rw [List.find?_eq_none]
  simp [List.mem_filter]

variable (T) (D g)

/-- The scan that belongs to `x = ((ϱ, j, k), (a, b))`, a query pair `(a, b)` of the instance with
index `(ϱ, j, k)`: the piece `C_k` is scanned for the pair `(a, b)`. -/
noncomputable abbrev scanOf (x : InstanceIndex p × (Fin n × Fin n)) : Option (Fin n) :=
  T.scanPiece D g x.1.2.2 x.2.1 x.2.2

/-- What the scans over a list of pairs return: a triangle that is returned is a zero triangle; if
none is returned, then every scan failed; and all the scans that are carried out, except possibly
the last one, fail. -/
private theorem runScans_spec (l : List (InstanceIndex p × (Fin n × Fin n))) :
    (∀ a b c, (T.runScans D g l).1 = some (a, b, c) → T.IsZeroTriangle a b c) ∧
    ((T.runScans D g l).1 = none → ∀ x ∈ l, T.scanOf D g x = none) ∧
    (T.runScans D g l).2 ≤ (l.filter fun x => decide (T.scanOf D g x = none)).length + 1 := by
  induction l with
  | nil => simp [runScans]
  | cons x rest ih =>
    obtain ⟨ihzero, ihnone, ihcount⟩ := ih
    cases hscan : T.scanOf D g x with
    | some c =>
      -- The first scan finds `c`, and the scans stop.
      have hrun : T.runScans D g (x :: rest) = (some (x.2.1, x.2.2, c), 1) := by
        simp only [runScans, hscan]
      rw [hrun]
      refine ⟨fun a b c' h => ?_, fun h => by simp at h, by simp⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact (scanPiece_eq_some hscan).2
    | none =>
      -- The first scan fails, and the scans go on with the rest of the list.
      have hrun : T.runScans D g (x :: rest)
          = ((T.runScans D g rest).1, (T.runScans D g rest).2 + 1) := by
        simp only [runScans, hscan]
      rw [hrun, List.filter_cons_of_pos (by simpa using hscan), List.length_cons]
      refine ⟨ihzero, fun h y hy => ?_, by omega⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hscan
      · exact ihnone h y hy

variable (p) (ans : InstanceIndex p → Fin n × Fin n → Bool)

/-- The hypothesis on the oracle: `ans ι` is a correct answer to the instance with index `ι`, for
every instance of the reduction. -/
def IsOracleAnswer : Prop :=
  ∀ ι ∈ T.instanceIndices D g p, (T.lopInstance D g p ι).IsDetectionAnswer (ans ι)

/-- Proof of Theorem 17: a "failed scan, of a piece C_k for a pair (a,b)": the oracle accepted the
pair in the instance, and the piece contains no `c` with `S(a,b,c) = 0`. -/
noncomputable def failedScans : Finset (InstanceIndex p × (Fin n × Fin n)) :=
  (T.acceptedPairs D g p ans).filter fun x => T.scanOf D g x = none

variable {T D g p ans}

/-- The accepted pairs: an index of an instance, a query pair of that instance, and the answer
"yes". -/
theorem mem_acceptedPairs {ι : InstanceIndex p} {q : Fin n × Fin n} :
    (ι, q) ∈ T.acceptedPairs D g p ans ↔
      ι ∈ T.instanceIndices D g p ∧ q ∈ (T.lopInstance D g p ι).W ∧ ans ι q = true := by
  simp [acceptedPairs]

/-! ### The sentences of the paragraph "Witnesses" -/

/-- Proof of Theorem 17: "A zero triangle is always found, since its c lies in some piece and makes
the oracle accept its pair." -/
theorem exists_mem_acceptedPairs (hD : 16 ≤ D) (hDn : D ≤ n) (hg1 : 1 ≤ g) (hp : p ≠ 0)
    (hans : T.IsOracleAnswer D g p ans) {a b c : Fin n} (h0 : T.IsZeroTriangle a b c) :
    ∃ ϱ j k, ((ϱ, j, k), (a, b)) ∈ T.acceptedPairs D g p ans ∧ c ∈ piece n D g k := by
  -- The piece of `c`, the residue class of `(a, b)` and the chunk of `(a, b)` in it.
  obtain ⟨k, ⟨hk, hck⟩, -⟩ := existsUnique_mem_piece hD hg1 c
  obtain ⟨ϱ, hab, -⟩ := T.existsUnique_mem_residueClass hp (a, b)
  obtain ⟨j, hj, hW⟩ := Finset.mem_biUnion.mp
    ((biUnion_chunk (T.residueClass p ϱ) (one_le_queryCap (by omega) hDn)).symm ▸ hab)
  have hι : ((ϱ, j, k) : InstanceIndex p) ∈ T.instanceIndices D g p :=
    (T.mem_instanceIndices _).mpr ⟨Finset.mem_range.mp hj, hk⟩
  have hquery : (a, b) ∈ (T.lopInstance D g p (ϱ, j, k)).W := hW
  refine ⟨ϱ, j, k, mem_acceptedPairs.mpr ⟨hι, hquery, ?_⟩, hck⟩
  -- The vertex `c` makes the oracle accept the pair.
  rw [hans _ hι _ hquery, T.inTriangle_lopInstance_iff hp hquery]
  exact ⟨c, hck, by rw [show T.S a b c = 0 from h0]⟩

/-- Proof of Theorem 17: "A failed scan, of a piece C_k for a pair (a,b), contains a c ∈ C_k with
S(a,b,c) ≡ 0 (mod p) but S(a,b,c) ≠ 0, that is, a false positive (a,b,c) of p". -/
theorem exists_isFalsePositive_of_mem_failedScans (hp : p ≠ 0) (hans : T.IsOracleAnswer D g p ans)
    {ϱ : Fin p} {j k : ℕ} {a b : Fin n} (hx : ((ϱ, j, k), (a, b)) ∈ T.failedScans D g p ans) :
    ∃ c ∈ piece n D g k, T.IsFalsePositive p (a, b, c) := by
  obtain ⟨hacc, hnone⟩ := Finset.mem_filter.mp hx
  obtain ⟨hι, hquery, htrue⟩ := mem_acceptedPairs.mp hacc
  obtain ⟨c, hc, hS⟩ := (T.inTriangle_lopInstance_iff hp hquery).mp ((hans _ hι _ hquery).mp htrue)
  exact ⟨c, hc, scanPiece_eq_none_iff.mp hnone c hc, Int.modEq_zero_iff_dvd.mp hS⟩

/-- Proof of Theorem 17: "distinct scans contain distinct false positives": a triple `(a,b,c)`
belongs to the scan of at most one accepted pair. -/
theorem eq_of_mem_acceptedPairs {ϱ ϱ' : Fin p} {j j' k k' : ℕ} {q : Fin n × Fin n}
    (hx : ((ϱ, j, k), q) ∈ T.acceptedPairs D g p ans)
    (hy : ((ϱ', j', k'), q) ∈ T.acceptedPairs D g p ans) {c : Fin n} (hc : c ∈ piece n D g k)
    (hc' : c ∈ piece n D g k') : (ϱ, j, k) = (ϱ', j', k') := by
  have hp : p ≠ 0 := by
    rintro rfl
    exact ϱ.elim0
  obtain ⟨hclass, hchunk⟩ := mem_lopInstance_W (mem_acceptedPairs.mp hx).2.1
  obtain ⟨hclass', hchunk'⟩ := mem_lopInstance_W (mem_acceptedPairs.mp hy).2.1
  -- The pair determines its residue class, then its chunk; the vertex `c` determines the piece.
  obtain rfl : ϱ = ϱ' := (T.existsUnique_mem_residueClass hp q).unique hclass hclass'
  obtain rfl : j = j' := hchunk.symm.trans hchunk'
  obtain rfl : k = k' := ((mem_piece c).mp hc).symm.trans ((mem_piece c).mp hc')
  rfl

/-- Proof of Theorem 17: "distinct scans contain distinct false positives, so there are at most F(p)
failed scans", for any finite family `s` of scans and any notion "the scan `x` contains the triple
`t`".  The scans of the accepted pairs (`card_failedScans_le`) and the scans of the program
(`HostData.sum_fails_le`) are two such families. -/
theorem card_le_F_of_distinct_scans (T : TriangleInstance ℤ n) {σ : Type*} (s : Finset σ)
    (contains : σ → Fin n × Fin n × Fin n → Prop)
    (hfalse : ∀ x ∈ s, ∃ t, contains x t ∧ T.IsFalsePositive p t)
    (hdistinct : ∀ t, ∀ x ∈ s, ∀ y ∈ s, contains x t → contains y t → x = y) :
    s.card ≤ T.F p := by
  classical
  refine Finset.card_le_card_of_forall_subsingleton contains (fun x hx => ?_)
    fun t _ x hx y hy => hdistinct t x hx.1 y hy.1 hx.2 hy.2
  obtain ⟨t, ht, hfp⟩ := hfalse x hx
  exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfp⟩, ht⟩

/-- Proof of Theorem 17: "so there are at most F(p) failed scans". -/
theorem card_failedScans_le (hp : p ≠ 0) (hans : T.IsOracleAnswer D g p ans) :
    (T.failedScans D g p ans).card ≤ T.F p := by
  -- The scan of the piece `C_k` for the pair `(a, b)` contains the triples `(a, b, c)`, `c ∈ C_k`.
  refine T.card_le_F_of_distinct_scans _
    (fun x t => x.2 = (t.1, t.2.1) ∧ t.2.2 ∈ piece n D g x.1.2.2) ?_ ?_
  · rintro ⟨⟨ϱ, j, k⟩, a, b⟩ hx
    obtain ⟨c, hc, hfalse⟩ := exists_isFalsePositive_of_mem_failedScans hp hans hx
    exact ⟨(a, b, c), ⟨rfl, hc⟩, hfalse⟩
  · rintro ⟨a, b, c⟩ ⟨⟨ϱ, j, k⟩, q⟩ hx ⟨⟨ϱ', j', k'⟩, q'⟩ hy ⟨rfl, hc⟩ ⟨rfl, hc'⟩
    rw [eq_of_mem_acceptedPairs (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hc hc']

end TriangleInstance

/-- Proof of Theorem 17: the length of a scan, the `O(√D/g)` in "the scans cost O((F(p) + 1)√D/g)":
a piece has at most `⌈s/g⌉ ≤ 2√D/g` vertices. -/
theorem pieceSize_le_two_mul_sqrt_div (hg1 : 1 ≤ g) (hg : (g : ℝ) ≤ Real.sqrt D) :
    (pieceSize D g : ℝ) ≤ 2 * Real.sqrt D / (g : ℝ) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
  calc (pieceSize D g : ℝ) ≤ (sOf D : ℝ) / (g : ℝ) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ Real.sqrt D / (g : ℝ) + Real.sqrt D / (g : ℝ) :=
        add_le_add (div_le_div_of_nonneg_right (sOf_le_sqrt D) hg0.le)
          ((one_le_div hg0).mpr hg)
    _ = 2 * Real.sqrt D / (g : ℝ) := by ring

/-- Proof of Theorem 17: "the scans cost O((F(p) + 1)√D/g) = O(ν n³ log n/g)". -/
theorem TriangleInstance.F_add_one_mul_pieceSize_le {κ : ℝ} (T : TriangleInstance ℤ n)
    (hD : 16 ≤ D) (hDn : D ≤ n) (hg1 : 1 ≤ g) (hg : (g : ℝ) ≤ Real.sqrt D) (hκ : 1 ≤ κ)
    (hT : T.WeightsPolyBounded κ) (hp : T.IsSelectedPrime D p) :
    ((T.F p : ℝ) + 1) * (pieceSize D g : ℝ)
      ≤ (2 * Hashing.falsePositiveConst + 2) * (κ * (n : ℝ) ^ 3 * Real.log n / (g : ℝ)) := by
  have hsqrt := Real.four_le_sqrt_natCast_of_sixteen_le hD
  have hn : (16 : ℝ) ≤ n := by exact_mod_cast hD.trans hDn
  have hlog : 1 ≤ Real.log n := Real.one_le_log_natCast_of_three_le (by omega)
  set B := κ * (n : ℝ) ^ 3 * Real.log n with hB
  -- The two terms: `F(p) √D = O(B)` by the bound on `F(p)`, and `√D ≤ n ≤ n³ ≤ B`.
  have hfalse : (T.F p : ℝ) * Real.sqrt D ≤ Hashing.falsePositiveConst * B := by
    have hF := Hashing.F_le_falsePositiveConst_mul hD hDn hκ T hT hp
    rwa [← mul_div_assoc, le_div_iff₀ (by linarith)] at hF
  have hone : Real.sqrt D ≤ B :=
    calc Real.sqrt D ≤ n := sqrt_le_natCast (by omega) hDn
      _ ≤ (n : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      _ ≤ κ * (n : ℝ) ^ 3 := le_mul_of_one_le_left (by positivity) hκ
      _ ≤ B := le_mul_of_one_le_right (by positivity) hlog
  calc ((T.F p : ℝ) + 1) * (pieceSize D g : ℝ)
      ≤ ((T.F p : ℝ) + 1) * (2 * Real.sqrt D / (g : ℝ)) := by
        gcongr
        exact pieceSize_le_two_mul_sqrt_div hg1 hg
    _ = (2 * ((T.F p : ℝ) * Real.sqrt D) + 2 * Real.sqrt D) / (g : ℝ) := by ring
    _ ≤ (2 * (Hashing.falsePositiveConst * B) + 2 * B) / (g : ℝ) := by gcongr
    _ = (2 * Hashing.falsePositiveConst + 2) * (B / (g : ℝ)) := by ring

/-! ### The output of the reduction -/

/-- **Theorem 17, correctness.**  Given any correct answers of an oracle for
Lop-AE-SparseTri to the instances of the reduction, and whatever the order `L` of the scans, the
reduction's output is correct: it is a zero triangle if one exists, and `none` otherwise.  It
carries out at most `F(p) + 1` scans ("We stop as soon as a zero triangle is found"). -/
theorem Theorem17.correctness (hD : 16 ≤ D) (hDn : D ≤ n) (hg1 : 1 ≤ g)
    (T : TriangleInstance ℤ n) (hp : T.IsSelectedPrime D p)
    {ans : InstanceIndex p → Fin n × Fin n → Bool} (hans : T.IsOracleAnswer D g p ans)
    {L : List (InstanceIndex p × (Fin n × Fin n))} (hL : T.IsScanOrder D g p ans L) :
    T.IsSearchAnswer (T.runScans D g L).1 ∧ (T.runScans D g L).2 ≤ T.F p + 1 := by
  have hp0 : p ≠ 0 := (mem_primesInRange.mp hp.1).1.ne_zero
  obtain ⟨hzero, hnone, hcount⟩ := T.runScans_spec D g L
  refine ⟨⟨hzero, fun hout ⟨a, b, c, h0⟩ => ?_⟩, ?_⟩
  · -- "A zero triangle is always found": its scan cannot have failed.
    obtain ⟨ϱ, j, k, hx, hc⟩ := TriangleInstance.exists_mem_acceptedPairs hD hDn hg1 hp0 hans h0
    exact TriangleInstance.scanPiece_eq_none_iff.mp (hnone hout _ ((hL.2 _).mpr hx)) c hc h0
  · -- All the scans except possibly the last one fail, and there are at most `F(p)` failed scans.
    have hfailed : (L.filter fun x => decide (T.scanOf D g x = none)).length
        ≤ (T.failedScans D g p ans).card := by
      rw [← List.toFinset_card_of_nodup (hL.1.filter _)]
      refine Finset.card_le_card fun x hx => ?_
      obtain ⟨hxL, hxnone⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
      exact Finset.mem_filter.mpr ⟨(hL.2 x).mp hxL, by simpa using hxnone⟩
    have hF := TriangleInstance.card_failedScans_le hp0 hans
    omega

end ThreeSumApsp

end
end

section

/-!
# The host of Theorem 17: failed scans and false positives

Proof of Theorem 17: "distinct scans contain distinct false positives, so there are at most F(p)
failed scans" (`HostData.sum_fails_le`).  An accepted query pair `(a, b)` of an instance whose scan
fails has a vertex `c` in the piece of the instance with `p ∣ S(a,b,c)` and `S(a,b,c) ≠ 0`
(`exists_false_positive`); such a triple is a false positive of `p`, and `F(p)` is their number.
Different pairs (instance, query pair) give different triples (`Valid.eq_of_place_eq`): `c`
determines the piece; `(a, b)` determines the place `a n + b`; the place determines the position in
the list of all pairs, which has no repetition; and the position determines the chunk.

The statement `theorem_17` is about the reduction on finite sets, and there the same sentences are
`TriangleInstance.exists_isFalsePositive_of_mem_failedScans`,
`TriangleInstance.eq_of_mem_acceptedPairs` and `TriangleInstance.card_failedScans_le`.  The two
proofs run in parallel.  They share `F(p)` and the counting step, which is stated for any family of
scans (`TriangleInstance.card_le_F_of_distinct_scans`).
-/

public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec Finset

namespace HostData

variable {X : HostData}

/-- Two query pairs at the same place, of instances with the same piece, are the same. -/
theorem Valid.eq_of_place_eq (hv : X.Valid) {t t' i i' : ℕ} (ht : t < X.m) (ht' : t' < X.m)
    (hi : i < X.w t) (hi' : i' < X.w t') (hplace : X.place t i = X.place t' i')
    (hpiece : t / X.chunkCount = t' / X.chunkCount) : t = t' ∧ i = i' := by
  have hlen := hv.length_sortedIdx
  have hend := hv.lo_add_le ht
  have hend' := hv.lo_add_le ht'
  -- The list of all pairs has no repetition, so the two pairs stand at the same position in it.
  have hpos : X.lo t + i = X.lo t' + i' := by
    rw [place, place, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      at hplace
    exact (List.Nodup.getElem_inj_iff (sortedIdx_nodup X.n X.p X.RAB)).1 hplace
  -- A position lies in one chunk only.
  have hchunk : ∀ s (hs : s % X.chunkCount < (chunkTab X.n X.p X.cap X.RAB).length),
      (chunkTab X.n X.p X.cap X.RAB)[s % X.chunkCount] = X.chunk s := fun s hs =>
    (List.getD_eq_getElem _ _ hs).symm
  have hmod : t % X.chunkCount = t' % X.chunkCount :=
    chunkTab_unique hv.cap_pos (j := X.lo t + i) (mod_chunkCount_lt ht) (mod_chunkCount_lt ht')
      (hchunk t _ ▸ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi _⟩)
      (hchunk t' _ ▸ hpos ▸ ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hi' _⟩)
  obtain rfl : t = t' := by
    rw [← Nat.div_add_mod t X.chunkCount, ← Nat.div_add_mod t' X.chunkCount, hpiece, hmod]
  exact ⟨rfl, by omega⟩

/-- Proof of Theorem 17: "A failed scan [...] contains a c ∈ C_k with S(a,b,c) ≡ 0 (mod p) but
S(a,b,c) ≠ 0". -/
theorem exists_false_positive (hv : X.Valid) {t i : ℕ} (ht : t < X.m) (hi : i < X.w t)
    (hacc : X.acc t i = true) (hhit : X.hit t i = false) :
    ∃ c < X.len t, (X.p : ℤ) ∣ X.sumAt (X.rowOf t i) (X.colOf t i) (X.c0 t + c) ∧
      X.sumAt (X.rowOf t i) (X.colOf t i) (X.c0 t + c) ≠ 0 := by
  obtain ⟨c, hc, hdvd⟩ := (acc_iff hv ht hi).1 hacc
  refine ⟨c, hc, hdvd, fun hzero => ?_⟩
  rw [(hit_iff hi).2 ⟨c, hc, hzero⟩] at hhit
  exact absurd hhit (by decide)

/-- A vertex of the piece of an instance determines the number of the piece. -/
theorem c0_add_div {t c : ℕ} (hc : c < X.len t) : (X.c0 t + c) / X.q = t / X.chunkCount := by
  rw [c0, Nat.mul_add_div_of_lt (hc.trans_le (X.len_le t))]

/-- The length of a filtered range, as the size of a set. -/
private theorem length_filter_range (k : ℕ) (f : ℕ → Bool) :
    ((List.range k).filter f).length = #{i ∈ range k | f i = true} := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range]

/-- Proof of Theorem 17: "distinct scans contain distinct false positives, so there are at most F(p)
failed scans". -/
theorem sum_fails_le (hv : X.Valid) :
    ∑ t ∈ range X.m, X.fails t ≤ (triOf X.n X.AB X.BC X.AC).F X.p := by
  -- The failed scans, as a set of pairs (instance, query pair).
  set failed : Finset (Σ _ : ℕ, ℕ) :=
    (range X.m).sigma fun t => {i ∈ range (X.w t) | (X.acc t i && !X.hit t i) = true} with hfailed
  have hcard : ∑ t ∈ range X.m, X.fails t = failed.card := by
    rw [hfailed, Finset.card_sigma]
    exact Finset.sum_congr rfl fun t _ => length_filter_range _ _
  have hmem : ∀ z ∈ failed,
      z.1 < X.m ∧ z.2 < X.w z.1 ∧ X.acc z.1 z.2 = true ∧ X.hit z.1 z.2 = false := by
    intro z hz
    simpa [hfailed, and_assoc] using hz
  rw [hcard]
  -- The scan `z` contains the triples of its query pair and a vertex of its piece.
  refine TriangleInstance.card_le_F_of_distinct_scans _ failed
    (fun z τ => τ.1.val = X.rowOf z.1 z.2 ∧ τ.2.1.val = X.colOf z.1 z.2 ∧
      ∃ c < X.len z.1, τ.2.2.val = X.c0 z.1 + c) (fun z hz => ?_) ?_
  · obtain ⟨ht, hi, hacc, hhit⟩ := hmem z hz
    obtain ⟨c, hc, hdvd, hne⟩ := exists_false_positive hv ht hi hacc hhit
    have hpiece := hv.piece_le ht
    exact ⟨(⟨_, hv.rowOf_lt ht hi⟩, ⟨_, hv.colOf_lt ht hi⟩, ⟨X.c0 z.1 + c, by omega⟩),
      ⟨rfl, rfl, c, hc, rfl⟩, hne, hdvd⟩
  · rintro τ z hz z' hz' ⟨hrow, hcol, c, hc, hvertex⟩ ⟨hrow', hcol', c', hc', hvertex'⟩
    obtain ⟨ht, hi, -, -⟩ := hmem z hz
    obtain ⟨ht', hi', -, -⟩ := hmem z' hz'
    have hplace : X.place z.1 z.2 = X.place z'.1 z'.2 := by
      rw [← rowOf_mul_add_colOf, ← rowOf_mul_add_colOf, ← hrow, ← hcol, hrow', hcol']
    have hpiece : z.1 / X.chunkCount = z'.1 / X.chunkCount := by
      rw [← c0_add_div hc, ← c0_add_div hc', ← hvertex, hvertex']
    obtain ⟨ht_eq, hi_eq⟩ := hv.eq_of_place_eq ht ht' hi hi' hplace hpiece
    exact Sigma.ext ht_eq (heq_of_eq hi_eq)

end HostData

end Light.Sec3

end
end

section

/-!
# All-edges host: the marks, as pure data

The all-edges host runs the instances of Theorem 17 and keeps a mark for every pair `(a, b)`.
`HostData.marks t` are the marks before instance `t`; `HostData.aeExecs t` is the number of scans
of instance `t`.  A scan is a failed scan or sets a new mark, so all instances together make at most
`F(p) + n²` scans (`HostData.sum_aeExecs_le`).  After all instances the mark of `(a, b)` is set if
and only if some `c` has `S(a,b,c) = 0` (`HostData.marks_m_iff`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

namespace HostData

variable (X : HostData)

/-- The place of the query pair number `i` of instance `t`, as scanPairsAE computes it. -/
abbrev aePl (t : ℕ) : ℕ → ℕ := plOf X.n (X.WI t) (X.WJ t)

/-- The marks before instance `t`. -/
def marks : ℕ → ℕ → Bool
  | 0 => fun _ => false
  | t + 1 => marksUpto (X.acc t) (X.hit t) (X.aePl t) (marks t) (X.w t)

/-- The number of scans of instance `t`. -/
def aeExecs (t : ℕ) : ℕ := aeExecsUpto (X.acc t) (X.hit t) (X.aePl t) (X.marks t) (X.w t)

variable {X}

theorem aePl_eq {t i : ℕ} (hi : i < X.w t) : X.aePl t i = X.place t i := by
  rw [aePl, plOf, getD_WI hi, getD_WJ hi, rowOf_mul_add_colOf]

/-- Scans are failures or new marks. -/
theorem sum_aeExecs_le (hv : X.Valid) :
    ∑ t ∈ Finset.range X.m, X.aeExecs t
      ≤ (triOf X.n X.AB X.BC X.AC).F X.p + X.n * X.n := by
  have key : ∀ T, T ≤ X.m → ∑ t ∈ Finset.range T, X.aeExecs t
      ≤ ∑ t ∈ Finset.range T, X.fails t + markCount (X.n * X.n) (X.marks T) := by
    intro T
    induction T with
    | zero => intro _; simp [markCount, marks]
    | succ T ih =>
      intro hT
      have hstep := aeExecsUpto_le (X.acc T) (X.hit T) (X.aePl T) (X.marks T) (X.n * X.n) (X.w T)
        fun i hi => (aePl_eq hi).trans_lt (hv.place_lt (by omega) hi)
      have := ih (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hstep' : X.aeExecs T + markCount (X.n * X.n) (X.marks T)
          ≤ X.fails T + markCount (X.n * X.n) (X.marks (T + 1)) := hstep
      omega
  have h1 := key X.m le_rfl
  have h2 := sum_fails_le hv
  have h3 := markCount_le (X.n * X.n) (X.marks X.m)
  omega

/-- The marks: a mark is set if and only if an accepted query pair at its place has a successful
scan. -/
theorem marks_iff (T q : ℕ) :
    X.marks T q = true ↔ ∃ t < T, ∃ i < X.w t,
      X.acc t i = true ∧ X.hit t i = true ∧ X.aePl t i = q := by
  induction T with
  | zero => simp [marks]
  | succ T ih =>
    rw [marks, marksUpto, Bool.or_eq_true, ih, List.any_eq_true]
    constructor
    · rintro (⟨t, ht, h⟩ | ⟨i, hi, h⟩)
      · exact ⟨t, by omega, h⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨T, by omega, i, List.mem_range.1 hi, h.1.1, h.1.2, h.2⟩
    · rintro ⟨t, ht, i, hi, ha, hh, hq⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with hlt | rfl
      · exact Or.inl ⟨t, hlt, i, hi, ha, hh, hq⟩
      · exact Or.inr ⟨i, List.mem_range.2 hi, by simp [ha, hh, hq]⟩

/-- **After all instances the mark of `(a, b)` is set if and only if some `c` has `S(a,b,c) = 0`.**
-/
theorem marks_m_iff (hv : X.Valid) {q : ℕ} (hq : q < X.n * X.n) :
    X.marks X.m q = true ↔ ∃ c < X.n, X.sumAt (q / X.n) (q % X.n) c = 0 := by
  have hn := hv.n_pos
  rw [marks_iff]
  constructor
  · rintro ⟨t, ht, i, hi, -, hhit, hpl⟩
    obtain ⟨c, hc, hzero⟩ := (hit_iff hi).1 hhit
    have hpiece := hv.piece_le ht
    have hcol := hv.colOf_lt ht hi
    rw [aePl_eq hi, ← rowOf_mul_add_colOf] at hpl
    have hdiv : q / X.n = X.rowOf t i := by
      rw [← hpl, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hcol,
        Nat.zero_add]
    have hmod : q % X.n = X.colOf t i := by
      rw [← hpl, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcol]
    exact ⟨X.c0 t + c, by omega, by rw [hdiv, hmod]; exact hzero⟩
  · rintro ⟨c, hc, hzero⟩
    obtain ⟨t, ht, i, hi, ha, hb, c', hc', rfl⟩ :=
      hv.exists_query (Nat.div_lt_of_lt_mul hq) (Nat.mod_lt _ (by omega)) hc
    refine ⟨t, ht, i, hi, (acc_iff hv ht hi).2 ⟨c', hc', ?_⟩, (hit_iff hi).2 ⟨c', hc', ?_⟩, ?_⟩
    · rw [ha, hb, hzero]; exact dvd_zero _
    · rw [ha, hb]; exact hzero
    · rw [aePl_eq hi, ← rowOf_mul_add_colOf, ha, hb, Nat.div_add_mod']

/-- The marks after all instances are the flags of all-edges Exact Triangle. -/
theorem bit_marks_m (hv : X.Valid) {q : ℕ} (hq : q < X.n * X.n) :
    bit (X.marks X.m q) = bit (aeHit X.n X.AB X.BC X.AC q) := by
  congr 1
  rw [Bool.eq_iff_iff, marks_m_iff hv hq, aeHit_iff hq]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [sumAt, Nat.div_add_mod']

end HostData

end Light.Sec3

end
end

section

/-!
# The two matrices of an instance (proof of Theorem 17)

"a ∼ (c, σ) ⟺ σ ≡ w(a,c) + ϱ, (c, σ) ∼ b ⟺ σ ≡ -w(b,c) (mod p)."

writeY(y, rbc, n, D, p, c0, len) writes the D × n matrix Y of the instances for the piece
{c0, …, c0 + len - 1} of C: the middle vertex (c, σ) is the row (c - c0) p + σ.  The n² cells from
rbc hold the residues of the weights w(b,c) mod p, that of (b, c) at place b n + c.
writeX(x, rac, n, D, p, c0, len, rho) writes the n × D matrix X for the residue rho; the cells from
rac hold the residues of the weights w(a,c), that of (a, c) at place a n + c.  In the statements and
docstrings below, c counts from 0 within the piece: the c-th member of the piece is the vertex
c0 + c.

Both clear the matrix and then run through the pairs of a vertex and a member of the piece; each
pair marks one cell with a 1.  So both are instances of one pair of loops:

* `markVal` says what a cell holds when the pairs before (u, w) have been handled, and `Marked` says
  it of the memory;
* `markPairs` runs the two loops, given what the body does for one pair (`MarkCtx`);
* `writeYCell_spec` and `writeXCell_spec` treat the bodies: read a residue, form the label, mark the
  cell;
* `getElem_yList` and `getElem_xList` identify the marks of all pairs with the matrices.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## Marking cells: the pure side -/

section marks

/-- The cell i has been marked when the pairs (u', w'), w' < W, before (u, w) in lexicographic order
have been handled; the pair (u', w') marks the cell pos u' w'. -/
def CellMarked (pos : ℕ → ℕ → ℕ) (W u w i : ℕ) : Prop :=
  ∃ u' w', (u' < u ∨ (u' = u ∧ w' < w)) ∧ w' < W ∧ pos u' w' = i

open Classical in
/-- The content of the cell i when the pairs before (u, w) have been handled: 1 if it has been
marked, else 0. -/
noncomputable def markVal (pos : ℕ → ℕ → ℕ) (W u w i : ℕ) : ℤ :=
  if CellMarked pos W u w i then 1 else 0

variable {pos : ℕ → ℕ → ℕ} {W u w i : ℕ}

theorem markVal_zero : markVal pos W 0 0 i = 0 := by
  unfold markVal
  rw [if_neg]
  rintro ⟨u', w', h, -, -⟩
  omega

theorem markVal_step (hlt : w < W) :
    markVal pos W u (w + 1) i = if i = pos u w then 1 else markVal pos W u w i := by
  unfold markVal
  by_cases h : i = pos u w
  · rw [if_pos h, if_pos ⟨u, w, Or.inr ⟨rfl, by omega⟩, hlt, h.symm⟩]
  · rw [if_neg h]
    congr 1
    refine propext ⟨?_, ?_⟩
    · rintro ⟨u', w', h1, h2, h3⟩
      refine ⟨u', w', ?_, h2, h3⟩
      rcases h1 with h1 | ⟨rfl, h1⟩
      · exact Or.inl h1
      · refine Or.inr ⟨rfl, ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h4 | rfl
        · exact h4
        · exact absurd h3.symm h
    · rintro ⟨u', w', h1, h2, h3⟩
      exact ⟨u', w', by omega, h2, h3⟩

theorem markVal_row : markVal pos W u W i = markVal pos W (u + 1) 0 i := by
  unfold markVal
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro ⟨u', w', h1, h2, h3⟩
    exact ⟨u', w', by omega, h2, h3⟩
  · rintro ⟨u', w', h1, h2, h3⟩
    exact ⟨u', w', by omega, h2, h3⟩

/-- At the end, a cell is marked iff it is the cell of one of the pairs. -/
theorem markVal_end {U : ℕ} (q : Prop) [Decidable q] (h : q ↔ ∃ u' < U, ∃ w' < W, pos u' w' = i) :
    markVal pos W U 0 i = if q then 1 else 0 := by
  unfold markVal
  have : CellMarked pos W U 0 i ↔ q := by
    rw [h]
    constructor
    · rintro ⟨u', w', h1, h2, h3⟩
      exact ⟨u', by omega, w', h2, h3⟩
    · rintro ⟨u', h1, w', h2, h3⟩
      exact ⟨u', w', Or.inl h1, h2, h3⟩
  by_cases hq : q
  · rw [if_pos hq, if_pos (this.2 hq)]
  · rw [if_neg hq, if_neg fun h' => hq (this.1 h')]

end marks

/-! ## Marking cells: the memory -/

/-- The m cells from base hold the marks of the pairs before (u, w), and no other cell has
changed. -/
structure Marked (μ μ' : ℕ → ℤ) (base m : ℕ) (pos : ℕ → ℕ → ℕ) (W u w : ℕ) : Prop where
  cells : ∀ i < m, μ' (base + i) = markVal pos W u w i
  rest : SameOutside μ μ' base m

namespace Marked

variable {μ μ' : ℕ → ℤ} {base m : ℕ} {pos : ℕ → ℕ → ℕ} {U W u w : ℕ}

/-- After the clearing no pair has been handled. -/
theorem start (hzero : ∀ i < m, μ' (base + i) = 0) (hrest : SameOutside μ μ' base m) :
    Marked μ μ' base m pos W 0 0 :=
  ⟨fun i hi => by rw [markVal_zero]; exact hzero i hi, hrest⟩

/-- The pair (u, w) marks its cell. -/
theorem step (h : Marked μ μ' base m pos W u w) (hlt : w < W) (hpos : pos u w < m) :
    Marked μ (Function.update μ' (base + pos u w) 1) base m pos W u (w + 1) := by
  refine ⟨fun i hi => ?_, h.rest.update ⟨by omega, by omega⟩ _⟩
  rw [markVal_step hlt]
  split_ifs with e
  · rw [e, Function.update_self]
  · rw [Function.update_of_ne (by omega)]
    exact h.cells i hi

/-- The end of a row of pairs is the beginning of the next row. -/
theorem row (h : Marked μ μ' base m pos W u W) : Marked μ μ' base m pos W (u + 1) 0 :=
  ⟨fun i hi => by rw [← markVal_row]; exact h.cells i hi, h.rest⟩

/-- When all pairs have been handled, the cells hold the list of all marks. -/
theorem seg {l : List ℤ} (h : Marked μ μ' base m pos W U 0) (hlen : l.length = m)
    (hget : ∀ i (hi : i < l.length), l[i] = markVal pos W U 0 i) : Seg μ' base l :=
  fun i hi => by rw [hget i hi]; exact h.cells i (hlen ▸ hi)

end Marked

/-! ## Marking cells: the two loops -/

/-- What the two loops `for u < U: for w < W: cell` need.  L u w t is the list of the locals: u and
w are the counters, in the locals cu and cw, and t is a temporary of the body.  The body takes at
most b steps and marks the cell of the pair (u, w). -/
structure MarkCtx (lim : Limits) (P : Program) (d : ℕ) (μ : ℕ → ℤ) (base m U W b : ℕ)
    (pos : ℕ → ℕ → ℕ) (cu cw : ℕ) (hiU hiW : Expr) (cell : Stmt) (L : ℤ → ℤ → ℤ → List ℤ) :
    Prop where
  wordU : (U : ℤ) ≤ lim.word
  wordW : (W : ℤ) ≤ lim.word
  atU : ∀ u w t, frame (L u w t) cu = u
  atW : ∀ u w t, frame (L u w t) cw = w
  setU : ∀ u w t z, setLocal (L u w t) cu z = L z w t
  setW : ∀ u w t z, setLocal (L u w t) cw z = L u z t
  boundU : ∀ u w t μ', hiU.Gives lim ⟨frame (L u w t), μ'⟩ U
  boundW : ∀ u w t μ', hiW.Gives lim ⟨frame (L u w t), μ'⟩ W
  pos_lt : ∀ u w, u < U → w < W → pos u w < m
  cell_spec : ∀ (u w : ℕ) (t : ℤ) (μ' : ℕ → ℤ), u < U → w < W → SameOutside μ μ' base m →
    Ends lim P d cell ⟨frame (L u w t), μ'⟩ b fun σ' =>
      ∃ t', σ' = ⟨frame (L u w t'), Function.update μ' (base + pos u w) 1⟩

section loops

variable {μ μ' : ℕ → ℤ} {base m U W b : ℕ} {pos : ℕ → ℕ → ℕ} {cu cw : ℕ} {hiU hiW : Expr}
  {cell : Stmt} {L : ℤ → ℤ → ℤ → List ℤ}

/-- The inner loop: the pairs (u, 0), …, (u, W - 1) mark their cells. -/
theorem markRow (C : MarkCtx lim P d μ base m U W b pos cu cw hiU hiW cell L) {u : ℕ} (hu : u < U)
    (w₀ t₀ : ℤ) (h : Marked μ μ' base m pos W u 0) :
    Ends lim P d (.for cw hiW cell) ⟨frame (L u w₀ t₀), μ'⟩ (W * (hiW.cost + b + 7) + hiW.cost + 5)
      fun σ' => ∃ w t μ'', σ' = ⟨frame (L u w t), μ''⟩ ∧ Marked μ μ'' base m pos W (u + 1) 0 := by
  refine Ends.for
    (fun w σ => ∃ t μ'', σ = ⟨frame (L u w t), μ''⟩ ∧ Marked μ μ'' base m pos W u w) W b
    ?start ?round ?done ?bound C.wordW le_rfl
  case start => exact ⟨t₀, μ', by simp only [update_frame_setLocal, C.setW, Nat.cast_zero], h⟩
  case bound =>
    rintro w _ - - ⟨t, μ'', rfl, -⟩
    exact C.boundW _ _ _ _
  case round =>
    rintro w _ hlt - ⟨t, μ'', rfl, hm⟩
    refine (C.cell_spec u w t μ'' hu hlt hm.rest).mono le_rfl ?_
    rintro _ ⟨t', rfl⟩
    exact ⟨C.atW _ _ _, t', _,
      by simp only [update_frame_setLocal, C.setW, Nat.cast_add, Nat.cast_one],
      hm.step hlt (C.pos_lt u w hu hlt)⟩
  case done =>
    rintro _ - ⟨t, μ'', rfl, hm⟩
    exact ⟨W, t, μ'', rfl, hm.row⟩

/-- **The two loops**: all pairs mark their cells. -/
theorem markPairs (C : MarkCtx lim P d μ base m U W b pos cu cw hiU hiW cell L) (u₀ w₀ t₀ : ℤ)
    (h : Marked μ μ' base m pos W 0 0) :
    Ends lim P d (.for cu hiU (.for cw hiW cell)) ⟨frame (L u₀ w₀ t₀), μ'⟩
      (U * (hiU.cost + (W * (hiW.cost + b + 7) + hiW.cost + 5) + 7) + hiU.cost + 5)
      fun σ' => Marked μ σ'.mem base m pos W U 0 := by
  refine Ends.for
    (fun u σ => ∃ w t μ'', σ = ⟨frame (L u w t), μ''⟩ ∧ Marked μ μ'' base m pos W u 0) U _
    ?start ?round ?done ?bound C.wordU le_rfl
  case start => exact ⟨w₀, t₀, μ', by simp only [update_frame_setLocal, C.setU, Nat.cast_zero], h⟩
  case bound =>
    rintro u _ - - ⟨w, t, μ'', rfl, -⟩
    exact C.boundU _ _ _ _
  case round =>
    rintro u _ hu - ⟨w, t, μ'', rfl, hm⟩
    refine (markRow C hu w t hm).mono le_rfl ?_
    rintro _ ⟨w', t', μ₃, rfl, hm'⟩
    exact ⟨C.atU _ _ _, w', t', μ₃,
      by simp only [update_frame_setLocal, C.setU, Nat.cast_add, Nat.cast_one], hm'⟩
  case done =>
    rintro _ - ⟨w, t, μ'', rfl, hm⟩
    exact hm

end loops

/-! ## Clearing the matrix -/

/-- The loop that clears a matrix: local 0 holds its address base, local t the number m of its
cells, and local c is the counter.  Afterwards the m cells hold 0, and no other cell has changed. -/
theorem clear_spec {μ : ℕ → ℤ} {l : List ℤ} {c t base m : ℕ} {Q : State → Prop}
    (hw : (lim.space : ℤ) ≤ lim.word) (hspace : base + m < lim.space) (hc : 0 ≠ c) (ht : t ≠ c)
    (hbase : frame l 0 = base) (hm : frame l t = m)
    (h : ∀ μ', (∀ i < m, μ' (base + i) = 0) → SameOutside μ μ' base m →
      Q ⟨frame (setLocal l c m), μ'⟩) :
    Ends lim P d (.for c (v t) (.store (v 0 +' v c) (k 0))) ⟨frame l, μ⟩ (13 * m + 6) Q := by
  refine Ends.pass (x := t) (y := 0) (dst := base) (n := m) (fun _ => 0)
    (fun j _ => ⟨?_, by simp⟩) ?_ hw (by omega) hm hbase ht hc
  · change ((0 : ℕ) : ℤ) ≤ lim.word
    omega
  · rw [update_frame_setLocal]
    exact h _ (fun i hi => wrote_done hi) (sameOutside_wrote le_rfl)

/-! ## What both routines assume -/

/-- The residues R of the n² weights, all below p, stand at res.  The matrix has m = D n cells at
base, apart from the residues.  The piece {c0, …, c0 + len - 1} lies within the n vertices, and its
len p labels within the D middle vertices. -/
structure WritePre (lim : Limits) (μ : ℕ → ℤ) (base m res n D p c0 len : ℕ) (R : List ℕ) :
    Prop where
  hw : (lim.space : ℤ) ≤ lim.word
  seg : SegN μ res R
  length : R.length = n * n
  lt : ∀ r ∈ R, r < p
  fits : len * p ≤ D
  piece : c0 + len ≤ n
  size : m = D * n
  spaceM : base + m < lim.space
  spaceR : res + n * n < lim.space
  spaceP : 2 * p < lim.space
  apart : Apart base m res (n * n)

namespace WritePre

variable {μ μ' : ℕ → ℤ} {base m res n D p c0 len : ℕ} {R : List ℕ}

/-- The number n of vertices fits in a word. -/
theorem n_le_word (pre : WritePre lim μ base m res n D p c0 len R) : (n : ℤ) ≤ lim.word := by
  have := pre.hw
  have := pre.spaceR
  have := Nat.le_mul_self n
  omega

/-- The length of the piece fits in a word. -/
theorem len_le_word (pre : WritePre lim μ base m res n D p c0 len R) : (len : ℤ) ≤ lim.word := by
  have := pre.n_le_word
  have := pre.piece
  omega

/-- The place of the weight between the vertex u and the c-th member c0 + c of the piece. -/
theorem index_lt (pre : WritePre lim μ base m res n D p c0 len R) {u c : ℕ} (hu : u < n)
    (hc : c < len) : u * n + c0 + c < n * n := by
  have := pre.piece
  have := Nat.mul_add_lt_mul hu (show c0 + c < n by omega)
  omega

/-- The residues can be read at any time. -/
theorem read (pre : WritePre lim μ base m res n D p c0 len R) (h : SameOutside μ μ' base m) {i : ℕ}
    (hi : i < n * n) : μ' (res + i) = (R.getD i 0 : ℕ) := by
  have hap := pre.apart
  have hil : i < R.length := pre.length ▸ hi
  rw [h _ (by omega), pre.seg _ (by simpa using hil), List.getElem_map,
    List.getD_eq_getElem _ 0 hil]

/-- The residues are below p. -/
theorem getD_lt (pre : WritePre lim μ base m res n D p c0 len R) {i : ℕ} (hi : i < n * n) :
    R.getD i 0 < p := by
  have hil : i < R.length := pre.length ▸ hi
  rw [List.getD_eq_getElem _ 0 hil]
  exact pre.lt _ (List.getElem_mem hil)

/-- The label s of the c-th member of the piece is one of the D middle vertices. -/
theorem middle_lt (pre : WritePre lim μ base m res n D p c0 len R) {c s : ℕ} (hc : c < len)
    (hs : s < p) : c * p + s < D :=
  (Nat.mul_add_lt_mul hc hs).trans_le pre.fits

end WritePre

/-! ## The matrix Y -/

namespace WriteY

/-- The local variables of writeY: the arguments y, rbc, n, D, p, c0, len; the number c of the
member of the piece (before that, the counter of the clearing); the vertex b; the residue, then the
label, r; the number D n of cells. -/
abbrev Y : ℕ := 0
@[inherit_doc Y] abbrev RES : ℕ := 1
@[inherit_doc Y] abbrev N : ℕ := 2
@[inherit_doc Y] abbrev DD : ℕ := 3
@[inherit_doc Y] abbrev PR : ℕ := 4
@[inherit_doc Y] abbrev C0 : ℕ := 5
@[inherit_doc Y] abbrev LEN : ℕ := 6
@[inherit_doc Y] abbrev C : ℕ := 7
@[inherit_doc Y] abbrev B : ℕ := 8
@[inherit_doc Y] abbrev R : ℕ := 9
@[inherit_doc Y] abbrev SZ : ℕ := 10

end WriteY

open WriteY in
/-- The pair (c, b) marks its cell: r := rbc[b n + c0 + c]; if r ≠ 0 then r := p - r;
y[(c p + r) n + b] := 1. -/
def writeYCell : Stmt :=
  .set R (M (v RES +' v B *' v N +' v C0 +' v C)) ;;
  .ite (v R =' k 0) .skip (.set R (v PR -' v R)) ;;
  .store (v Y +' (v C *' v PR +' v R) *' v N +' v B) (k 1)

open WriteY in
/-- writeY(y, rbc, n, D, p, c0, len). -/
def writeYBody : Stmt :=
  .set SZ (v DD *' v N) ;;
  .for C (v SZ) (.store (v Y +' v C) (k 0)) ;;
  .for C (v LEN) (.for B (v N) writeYCell)

/-- The time of writeY. -/
def tWriteY (n D len : ℕ) : ℕ := 13 * (D * n) + len * (40 * n + 14) + 16

/-- The label of the row that the pair (c, b) marks. -/
def labY (n p c0 : ℕ) (RBC : List ℕ) (c b : ℕ) : ℕ := (p - RBC.getD (b * n + c0 + c) 0) % p

/-- The cell that the pair (c, b) marks. -/
def posY (n p c0 : ℕ) (RBC : List ℕ) (c b : ℕ) : ℕ := (c * p + labY n p c0 RBC c b) * n + b

/-- Entry i of yList, the matrix Y row by row, is 1 if one of the pairs (c, b) marks the cell i, and
0 if not. -/
theorem getElem_yList {n D p c0 len : ℕ} {RBC : List ℕ} (hp : 0 < p) {i : ℕ}
    (hi : i < (yList n D p c0 len RBC).length) :
    (yList n D p c0 len RBC)[i] = markVal (posY n p c0 RBC) n len 0 i := by
  have hi' : i < D * n := by simpa [yList] using hi
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hi'
  rw [markVal_end
    (i / n / p < len ∧ i / n % p = (p - RBC.getD (i % n * n + c0 + i / n / p) 0) % p)]
  · simp [yList]
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨i / n / p, h1, i % n, Nat.mod_lt _ hn, ?_⟩
      rw [posY, labY, ← h2, Nat.mul_comm (i / n / p) p, Nat.div_add_mod, Nat.mul_comm (i / n) n,
        Nat.div_add_mod]
    · rintro ⟨c, hc, b, hb, rfl⟩
      have hl : labY n p c0 RBC c b < p := Nat.mod_lt _ hp
      rw [posY, Nat.mul_add_div_of_lt hb, Nat.mul_add_mod_of_lt hb, Nat.mul_add_div_of_lt hl,
        Nat.mul_add_mod_of_lt hl]
      exact ⟨hc, rfl⟩

section writeY

variable {μ μ' : ℕ → ℤ} {y rbc n D p c0 len : ℕ} {RBC : List ℕ}

/-- The cell of a pair lies in the matrix. -/
theorem posY_lt (pre : WritePre lim μ y (D * n) rbc n D p c0 len RBC) {c b : ℕ} (hc : c < len)
    (hb : b < n) : posY n p c0 RBC c b < D * n := by
  have hp := pre.getD_lt (pre.index_lt hb hc)
  exact Nat.mul_add_lt_mul (pre.middle_lt hc (Nat.mod_lt _ (by omega))) hb

/-- The label, as the program computes it. -/
theorem labY_eq {c b : ℕ} (hr : RBC.getD (b * n + c0 + c) 0 < p) : labY n p c0 RBC c b =
    if RBC.getD (b * n + c0 + c) 0 = 0 then 0 else p - RBC.getD (b * n + c0 + c) 0 := by
  unfold labY
  split_ifs with h
  · rw [h, Nat.sub_zero, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

open WriteY in
/-- **One pair of writeY.** -/
theorem writeYCell_spec (pre : WritePre lim μ y (D * n) rbc n D p c0 len RBC) {c b : ℕ} (t : ℤ)
    (hc : c < len) (hb : b < n) (hrest : SameOutside μ μ' y (D * n)) :
    Ends lim P d writeYCell ⟨frame [y, rbc, n, D, p, c0, len, c, b, t, (D * n : ℕ)], μ'⟩ 32
      fun σ' => ∃ t', σ' = ⟨frame [y, rbc, n, D, p, c0, len, c, b, t', (D * n : ℕ)],
        Function.update μ' (y + posY n p c0 RBC c b) 1⟩ := by
  light_facts pre
  have hidx := pre.index_lt hb hc
  have hread := pre.read hrest hidx
  have hr := pre.getD_lt hidx
  have hlab := labY_eq hr
  have hpos : (c * p + labY n p c0 RBC c b) * n + b < D * n := posY_lt pre hc hb
  have hrow : c * p + labY n p c0 RBC c b < D := pre.middle_lt hc (Nat.mod_lt _ (by omega))
  have hDn : D ≤ D * n := Nat.le_mul_of_pos_right D (by omega)
  have hposZ : ((c : ℤ) * p + labY n p c0 RBC c b) * n + b < D * n := by exact_mod_cast hpos
  have hpos0 : 0 ≤ ((c : ℤ) * p + labY n p c0 RBC c b) * n := by positivity
  have haddr : ((rbc : ℤ) + b * n + c0 + c).toNat = rbc + (b * n + c0 + c) := by omega
  generalize RBC.getD (b * n + c0 + c) 0 = r at hread hr hlab
  -- y[(c p + r) n + b] := 1, once r is the label
  have mark : ∀ s : ℕ, labY n p c0 RBC c b = s →
      Ends lim P d (.store (v Y +' (v C *' v PR +' v R) *' v N +' v B) (k 1))
        ⟨frame [y, rbc, n, D, p, c0, len, c, b, s, (D * n : ℕ)], μ'⟩ 13 fun σ' =>
          ∃ t', σ' = ⟨frame [y, rbc, n, D, p, c0, len, c, b, t', (D * n : ℕ)],
            Function.update μ' (y + posY n p c0 RBC c b) 1⟩ := by
    rintro _ rfl
    exact Ends.storeTo (y + posY n p c0 RBC c b) 1 ⟨_, rfl⟩
      (by light_side [posY])
  -- r := rbc[b n + c0 + c]
  light_set (r : ℕ) using haddr, hread
  -- if r ≠ 0 then r := p - r
  refine Ends.next 8 (Ends.iteLast (fun h0 => Ends.skip (mark _ ?_)) fun h0 =>
    Ends.setTo (p - r : ℕ) (mark _ ?_))
  · have h0 : r = 0 := by simpa using h0
    rw [hlab, if_pos h0, h0]
  · have h0 : r ≠ 0 := by simpa using h0
    rw [hlab, if_neg h0]

open WriteY in
/-- The two loops of writeY are loops that mark cells. -/
theorem writeY_markCtx (pre : WritePre lim μ y (D * n) rbc n D p c0 len RBC) :
    MarkCtx lim P d μ y (D * n) len n 32 (posY n p c0 RBC) C B (v LEN) (v N) writeYCell
      fun c b t => [y, rbc, n, D, p, c0, len, c, b, t, (D * n : ℕ)] where
  wordU := pre.len_le_word
  wordW := pre.n_le_word
  atU _ _ _ := rfl
  atW _ _ _ := rfl
  setU _ _ _ _ := rfl
  setW _ _ _ _ := rfl
  boundU _ _ _ _ := by simp
  boundW _ _ _ _ := by simp
  pos_lt _ _ hc hb := posY_lt pre hc hb
  cell_spec _ _ t _ hc hb hrest := writeYCell_spec pre t hc hb hrest

open WriteY in
/-- **writeY** writes the matrix Y and changes nothing else. -/
theorem writeY_spec (pre : WritePre lim μ y (D * n) rbc n D p c0 len RBC) :
    Ends lim P d writeYBody ⟨frame [y, rbc, n, D, p, c0, len], μ⟩ (tWriteY n D len) fun σ' =>
      Seg σ'.mem y (yList n D p c0 len RBC) ∧ SameOutside μ σ'.mem y (D * n) := by
  light_facts pre
  unfold tWriteY
  -- sz := D n
  light_set (D * n : ℕ)
  -- for c < sz: y[c] := 0
  refine Ends.next _
    (clear_spec pre.hw pre.spaceM (by decide) (by decide) rfl rfl fun μ' hzero hrest => ?_)
  -- for c < len: for b < n: the pair (c, b) marks its cell
  refine ((markPairs (writeY_markCtx pre) _ _ _ (.start hzero hrest)).mono ?_ fun σ' hm =>
    ⟨hm.seg (by simp [yList]) fun i hi => getElem_yList ?_ hi, hm.rest⟩)
  · light_time
  · have hi' : i < D * n := by simpa [yList] using hi
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hi'
    have hl : 0 < RBC.length := by rw [pre.length]; exact Nat.mul_pos hn hn
    have := pre.lt _ (List.getElem_mem hl)
    omega

end writeY

/-! ## The matrix X -/

namespace WriteX

/-- The local variables of writeX: the arguments x, rac, n, D, p, c0, len, rho; the vertex a (before
that, the counter of the clearing); the number c of the member of the piece; the label t; the number
n D of cells. -/
abbrev X : ℕ := 0
@[inherit_doc X] abbrev RES : ℕ := 1
@[inherit_doc X] abbrev N : ℕ := 2
@[inherit_doc X] abbrev DD : ℕ := 3
@[inherit_doc X] abbrev PR : ℕ := 4
@[inherit_doc X] abbrev C0 : ℕ := 5
@[inherit_doc X] abbrev LEN : ℕ := 6
@[inherit_doc X] abbrev RHO : ℕ := 7
@[inherit_doc X] abbrev A : ℕ := 8
@[inherit_doc X] abbrev C : ℕ := 9
@[inherit_doc X] abbrev T : ℕ := 10
@[inherit_doc X] abbrev SZ : ℕ := 11

end WriteX

open WriteX in
/-- The pair (a, c) marks its cell: t := rac[a n + c0 + c] + rho; if p ≤ t then t := t - p;
x[a D + c p + t] := 1. -/
def writeXCell : Stmt :=
  .set T (M (v RES +' v A *' v N +' v C0 +' v C) +' v RHO) ;;
  .ite (v T <' v PR) .skip (.set T (v T -' v PR)) ;;
  .store (v X +' v A *' v DD +' v C *' v PR +' v T) (k 1)

open WriteX in
/-- writeX(x, rac, n, D, p, c0, len, rho). -/
def writeXBody : Stmt :=
  .set SZ (v N *' v DD) ;;
  .for A (v SZ) (.store (v X +' v A) (k 0)) ;;
  .for A (v N) (.for C (v LEN) writeXCell)

/-- The time of writeX. -/
def tWriteX (n D len : ℕ) : ℕ := 13 * (n * D) + n * (42 * len + 14) + 16

/-- The label of the column that the pair (a, c) marks. -/
def labX (n p c0 rho : ℕ) (RAC : List ℕ) (a c : ℕ) : ℕ := (RAC.getD (a * n + c0 + c) 0 + rho) % p

/-- The cell that the pair (a, c) marks. -/
def posX (n D p c0 rho : ℕ) (RAC : List ℕ) (a c : ℕ) : ℕ :=
  a * D + (c * p + labX n p c0 rho RAC a c)

/-- Entry i of xList, the matrix X row by row, is 1 if one of the pairs (a, c) marks the cell i, and
0 if not. -/
theorem getElem_xList {n D p c0 len rho : ℕ} {RAC : List ℕ} (hp : 0 < p) (hD : len * p ≤ D) {i : ℕ}
    (hi : i < (xList n D p c0 len rho RAC).length) :
    (xList n D p c0 len rho RAC)[i] = markVal (posX n D p c0 rho RAC) len n 0 i := by
  have hi' : i < n * D := by simpa [xList] using hi
  rw [markVal_end
    (i % D / p < len ∧ i % D % p = (RAC.getD (i / D * n + c0 + i % D / p) 0 + rho) % p)]
  · simp [xList]
  · constructor
    · rintro ⟨h1, h2⟩
      refine ⟨i / D, Nat.div_lt_of_lt_mul' hi', i % D / p, h1, ?_⟩
      rw [posX, labX, ← h2, Nat.mul_comm (i % D / p) p, Nat.div_add_mod, Nat.mul_comm (i / D) D,
        Nat.div_add_mod]
    · rintro ⟨a, ha, c, hc, rfl⟩
      have hl : labX n p c0 rho RAC a c < p := Nat.mod_lt _ hp
      have hcol : c * p + labX n p c0 rho RAC a c < D := (Nat.mul_add_lt_mul hc hl).trans_le hD
      rw [posX, Nat.mul_add_div_of_lt hcol, Nat.mul_add_mod_of_lt hcol, Nat.mul_add_div_of_lt hl,
        Nat.mul_add_mod_of_lt hl]
      exact ⟨hc, rfl⟩

section writeX

variable {μ μ' : ℕ → ℤ} {x rac n D p c0 len rho : ℕ} {RAC : List ℕ}

/-- The cell of a pair lies in the matrix. -/
theorem posX_lt (pre : WritePre lim μ x (n * D) rac n D p c0 len RAC) {a c : ℕ} (ha : a < n)
    (hc : c < len) : posX n D p c0 rho RAC a c < n * D := by
  have hp := pre.getD_lt (pre.index_lt ha hc)
  exact Nat.mul_add_lt_mul ha (pre.middle_lt hc (Nat.mod_lt _ (by omega)))

/-- The label, as the program computes it. -/
theorem labX_eq {a c : ℕ} (hr : RAC.getD (a * n + c0 + c) 0 < p) (hrho : rho < p) :
    labX n p c0 rho RAC a c = if RAC.getD (a * n + c0 + c) 0 + rho < p
      then RAC.getD (a * n + c0 + c) 0 + rho else RAC.getD (a * n + c0 + c) 0 + rho - p := by
  unfold labX
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

open WriteX in
/-- **One pair of writeX.** -/
theorem writeXCell_spec (pre : WritePre lim μ x (n * D) rac n D p c0 len RAC) (hrho : rho < p)
    {a c : ℕ} (t : ℤ) (ha : a < n) (hc : c < len) (hrest : SameOutside μ μ' x (n * D)) :
    Ends lim P d writeXCell ⟨frame [x, rac, n, D, p, c0, len, rho, a, c, t, (n * D : ℕ)], μ'⟩ 34
      fun σ' => ∃ t', σ' = ⟨frame [x, rac, n, D, p, c0, len, rho, a, c, t', (n * D : ℕ)],
        Function.update μ' (x + posX n D p c0 rho RAC a c) 1⟩ := by
  light_facts pre
  have hidx := pre.index_lt ha hc
  have hread := pre.read hrest hidx
  have hr := pre.getD_lt hidx
  have hlab := labX_eq hr hrho
  have hpos : a * D + (c * p + labX n p c0 rho RAC a c) < n * D := posX_lt pre ha hc
  have haddr : ((rac : ℤ) + a * n + c0 + c).toNat = rac + (a * n + c0 + c) := by omega
  generalize RAC.getD (a * n + c0 + c) 0 = r at hread hr hlab
  -- x[a D + c p + t] := 1, once t is the label
  have mark : ∀ s : ℕ, labX n p c0 rho RAC a c = s →
      Ends lim P d (.store (v X +' v A *' v DD +' v C *' v PR +' v T) (k 1))
        ⟨frame [x, rac, n, D, p, c0, len, rho, a, c, s, (n * D : ℕ)], μ'⟩ 13 fun σ' =>
          ∃ t', σ' = ⟨frame [x, rac, n, D, p, c0, len, rho, a, c, t', (n * D : ℕ)],
            Function.update μ' (x + posX n D p c0 rho RAC a c) 1⟩ := by
    rintro _ rfl
    exact Ends.storeTo (x + posX n D p c0 rho RAC a c) 1 ⟨_, rfl⟩ (by light_side [posX])
  -- t := rac[a n + c0 + c] + rho
  light_set (r + rho : ℕ) using haddr, hread
  -- if p ≤ t then t := t - p
  refine Ends.next 8 (Ends.iteLast (fun h0 => Ends.skip (mark _ ?_)) fun h0 => ?_)
  · have h0 : r + rho < p := by simp at h0; omega
    rw [hlab, if_pos h0]
  · have h0 : ¬ r + rho < p := by simp at h0; omega
    exact Ends.setTo (r + rho - p : ℕ) (mark _ (by rw [hlab, if_neg h0]))

open WriteX in
/-- The two loops of writeX are loops that mark cells. -/
theorem writeX_markCtx (pre : WritePre lim μ x (n * D) rac n D p c0 len RAC) (hrho : rho < p) :
    MarkCtx lim P d μ x (n * D) n len 34 (posX n D p c0 rho RAC) A C (v N) (v LEN) writeXCell
      fun a c t => [x, rac, n, D, p, c0, len, rho, a, c, t, (n * D : ℕ)] where
  wordU := pre.n_le_word
  wordW := pre.len_le_word
  atU _ _ _ := rfl
  atW _ _ _ := rfl
  setU _ _ _ _ := rfl
  setW _ _ _ _ := rfl
  boundU _ _ _ _ := by simp
  boundW _ _ _ _ := by simp
  pos_lt _ _ ha hc := posX_lt pre ha hc
  cell_spec _ _ t _ ha hc hrest := writeXCell_spec pre hrho t ha hc hrest

open WriteX in
/-- **writeX** writes the matrix X and changes nothing else. -/
theorem writeX_spec (pre : WritePre lim μ x (n * D) rac n D p c0 len RAC) (hrho : rho < p) :
    Ends lim P d writeXBody ⟨frame [x, rac, n, D, p, c0, len, rho], μ⟩ (tWriteX n D len) fun σ' =>
      Seg σ'.mem x (xList n D p c0 len rho RAC) ∧ SameOutside μ σ'.mem x (n * D) := by
  light_facts pre
  unfold tWriteX
  -- sz := n D
  light_set (n * D : ℕ)
  -- for a < sz: x[a] := 0
  refine Ends.next _
    (clear_spec pre.hw pre.spaceM (by decide) (by decide) rfl rfl fun μ' hzero hrest => ?_)
  -- for a < n: for c < len: the pair (a, c) marks its cell
  refine ((markPairs (writeX_markCtx pre hrho) _ _ _ (.start hzero hrest)).mono ?_ fun σ' hm =>
    ⟨hm.seg (by simp [xList]) fun i hi => getElem_xList (by omega) pre.fits hi, hm.rest⟩)
  light_time

end writeX

end Light.Sec3

end
end

section

/-!
# The host of Theorem 17: the loop over the instances

Proof of Theorem 17.  After the prime has been chosen and the query pairs have been sorted into
classes and cut into chunks, the host runs through all instances: instance number t belongs to the
piece number t / chunkCount of the third part of the vertices and to the chunk number t % chunkCount
of the table of chunks.  For each instance it writes the two biadjacency matrices, calls the solver
of Lop-AE-SparseTri on the chunk (a segment of the sorted arrays of query pairs, so nothing is
copied), and scans the piece for every accepted query pair, as long as no zero triangle has been
found.

The solver is arbitrary.  The facts about the data that the loop relies on are collected in the
structure `HostOk`.

* What the four calls assume is proved without any program: `HostSetting.writeX`,
  `HostSetting.writeY`, `HostSetting.solver`, `HostSetting.weights`, `HostSetting.answers`.
* The program has one lemma for each part of a round: `hostParams_spec` (the parameters of the
  instance), `hostCalls_spec` (the four calls) and `hostNext_spec` (the counters).
  `hostRound_spec` puts them together, and `hostLoop_spec` is the loop: hostLoop returns 1 if a scan
  has found a zero triangle (`X.found X.m`) and 0 if not, changes no cell below x, and takes at most
  `tHostLoop` steps, the sum over the instances of the times of the four calls.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {d : ℕ}

/-! ## The procedure -/

namespace HostLocal

/-- The number n of vertices of a part. -/
abbrev Size : ℕ := 0
/-- The inner dimension D. -/
abbrev ParD : ℕ := 1
/-- The prime p. -/
abbrev ThePrime : ℕ := 2
/-- The number q of vertices of a piece. -/
abbrev PieceLen : ℕ := 3
/-- The number chunkCount of chunks. -/
abbrev NumChunks : ℕ := 4
/-- The number m of instances. -/
abbrev NumInst : ℕ := 5
/-- The weights w(a,b). -/
abbrev AdrAB : ℕ := 6
/-- The weights w(b,c). -/
abbrev AdrBC : ℕ := 7
/-- The weights w(a,c). -/
abbrev AdrAC : ℕ := 8
/-- The residues of the weights w(a,c). -/
abbrev ResAC : ℕ := 9
/-- The residues of the weights w(b,c). -/
abbrev ResBC : ℕ := 10
/-- The rows of the sorted query pairs. -/
abbrev Rows : ℕ := 11
/-- The columns of the sorted query pairs. -/
abbrev Cols : ℕ := 12
/-- The classes of the chunks. -/
abbrev TabR : ℕ := 13
/-- The first places of the chunks. -/
abbrev TabL : ℕ := 14
/-- The numbers of query pairs of the chunks. -/
abbrev TabW : ℕ := 15
/-- The matrix X. -/
abbrev MatX : ℕ := 16
/-- The matrix Y. -/
abbrev MatY : ℕ := 17
/-- The answers of the solver. -/
abbrev AdrOut : ℕ := 18
/-- The free pointer. -/
abbrev SolverFree : ℕ := 19
/-- The number t of the instance. -/
abbrev Inst : ℕ := 20
/-- The number ch of its chunk. -/
abbrev ChunkNo : ℕ := 21
/-- The first vertex c0 of its piece. -/
abbrev PieceStart : ℕ := 22
/-- 1 if a zero triangle has been found. -/
abbrev Found : ℕ := 23
/-- The number len of vertices of the piece. -/
abbrev Len : ℕ := 24
/-- The class rho of the chunk. -/
abbrev Residue : ℕ := 25
/-- The first place lo of the chunk. -/
abbrev Start : ℕ := 26
/-- The number w of query pairs of the chunk. -/
abbrev NumPairs : ℕ := 27
/-- Results that are not used. -/
abbrev Unused : ℕ := 28

end HostLocal

open HostLocal

/-- The four calls for one instance: the two matrices, the solver, the scans. -/
def hostCalls (pS pWriteX pWriteY pScanPairs : ℕ) : Stmt :=
  .call pWriteX [v MatX, v ResAC, v Size, v ParD, v ThePrime, v PieceStart, v Len, v Residue]
    Unused ;;
  .call pWriteY [v MatY, v ResBC, v Size, v ParD, v ThePrime, v PieceStart, v Len] Unused ;;
  .call pS [v Size, v ParD, v NumPairs, k 1, v MatX, v MatY, v Rows +' v Start, v Cols +' v Start,
    v AdrOut, v SolverFree] Unused ;;
  .call pScanPairs [v AdrOut, v Rows +' v Start, v Cols +' v Start, v NumPairs, v Found, v AdrAB,
    v AdrBC, v AdrAC, v Size, v PieceStart, v Len] Found

/-- The numbers of the next instance, of its chunk, and the first vertex of its piece. -/
def hostNext : Stmt :=
  .set ChunkNo (v ChunkNo +' k 1) ;;
  .ite (v ChunkNo =' v NumChunks)
    (.set ChunkNo (k 0) ;; .set PieceStart (v PieceStart +' v PieceLen)) .skip ;;
  .set Inst (v Inst +' k 1)

/-- The parameters of the instance: the number of vertices of its piece, and the class, the first
place and the number of query pairs of its chunk. -/
def hostParams : Stmt :=
  .set Len (v PieceLen) ;;
  .ite (v Size -' v PieceStart <' v PieceLen) (.set Len (v Size -' v PieceStart)) .skip ;;
  .set Residue (M (v TabR +' v ChunkNo)) ;;
  .set Start (M (v TabL +' v ChunkNo)) ;;
  .set NumPairs (M (v TabW +' v ChunkNo))

/-- One round of hostLoop. -/
def hostRound (pS pWriteX pWriteY pScanPairs : ℕ) : Stmt :=
  hostParams ;;
  hostCalls pS pWriteX pWriteY pScanPairs ;;
  hostNext

/-- hostLoop(n, D, p, q, chunkCount, m, ab, bc, ac, rac, rbc, qi, qj, cr, cl, cw, x, y, out, fr). -/
def hostLoopBody (pS pWriteX pWriteY pScanPairs : ℕ) : Stmt :=
  .set Inst (k 0) ;; .set ChunkNo (k 0) ;; .set PieceStart (k 0) ;; .set Found (k 0) ;;
  .while (v Inst <' v NumInst) (hostRound pS pWriteX pWriteY pScanPairs) ;;
  .set 0 (v Found)

/-- The time for writing the two matrices of an instance whose piece has len vertices, with the
calls and the bookkeeping of a round. -/
def tWrites (n D len : ℕ) : ℕ := 101 + tWriteX n D len + tWriteY n D len

/-- The number of steps of hostLoop, if the solver takes Tn. -/
def tHostLoop (Tn : List ℕ → ℕ) (X : HostData) : ℕ :=
  (∑ t ∈ Finset.range X.m, (tWrites X.n X.D (X.len t) + Tn [X.n, X.D, X.w t] +
    tScanPairs (X.w t) (X.len t) (X.execs t))) + 14

/-! ## What the loop relies on -/

/-- The facts about the data that the loop relies on; U is a bound on the weights. -/
structure HostOk (X : HostData) (U : ℕ) : Prop where
  valid : X.Valid
  leAB : AbsLe X.AB U
  leBC : AbsLe X.BC U
  leAC : AbsLe X.AC U

/-- The addresses of the arrays. -/
structure HostAddr : Type where
  ab : ℕ
  bc : ℕ
  ac : ℕ
  rac : ℕ
  rbc : ℕ
  qi : ℕ
  qj : ℕ
  cr : ℕ
  cl : ℕ
  cw : ℕ
  x : ℕ
  y : ℕ
  out : ℕ
  fr : ℕ

/-- What the memory holds: the weights, the residues of w(a,c) and w(b,c), the sorted query pairs,
and the three components of the table of chunks. -/
structure HostMem (X : HostData) (A : HostAddr) (μ : ℕ → ℤ) : Prop where
  segAB : Seg μ A.ab X.AB
  segBC : Seg μ A.bc X.BC
  segAC : Seg μ A.ac X.AC
  segRAC : SegN μ A.rac X.RAC
  segRBC : SegN μ A.rbc X.RBC
  segQI : SegN μ A.qi X.QI
  segQJ : SegN μ A.qj X.QJ
  segCR : SegN μ A.cr (X.CT.map fun c => c.residue)
  segCL : SegN μ A.cl (X.CT.map fun c => c.start)
  segCW : SegN μ A.cw (X.CT.map fun c => c.len)

/-- Where the arrays lie: everything that is read lies below x; then come the two matrices, the
answers, and the free pointer. -/
structure HostLay (X : HostData) (A : HostAddr) : Prop where
  bAB : A.ab + X.n * X.n ≤ A.x
  bBC : A.bc + X.n * X.n ≤ A.x
  bAC : A.ac + X.n * X.n ≤ A.x
  bRAC : A.rac + X.n * X.n ≤ A.x
  bRBC : A.rbc + X.n * X.n ≤ A.x
  bQI : A.qi + X.n * X.n ≤ A.x
  bQJ : A.qj + X.n * X.n ≤ A.x
  bCR : A.cr + X.chunkCount ≤ A.x
  bCL : A.cl + X.chunkCount ≤ A.x
  bCW : A.cw + X.chunkCount ≤ A.x
  xy : A.x + X.n * X.D ≤ A.y
  yo : A.y + X.D * X.n ≤ A.out
  ofr : ∀ t < X.m, A.out + X.w t ≤ A.fr

/-- What the limits have to allow for; need is the need of the solver. -/
structure HostLim (lim : Limits) (d : ℕ) (X : HostData) (U : ℕ) (A : HostAddr)
    (need : List ℕ → Need) : Prop where
  space : (lim.space : ℤ) ≤ lim.word
  fr : A.fr < lim.space
  prime : 2 * X.p < lim.space
  count : (X.m : ℤ) ≤ lim.word
  step : ((X.n + X.q : ℕ) : ℤ) ≤ lim.word
  weights : ((3 * U + 1 : ℕ) : ℤ) ≤ lim.word
  depth : d + 2 ≤ lim.depth
  solver : ∀ t < X.m, (need [X.n, X.D, X.w t]).Ok lim A.fr (d + 1)

/-- The context of hostLoop: a solver of Lop-AE-SparseTri, and the procedures writeX, writeY,
scanPairs, scan in the program. -/
structure HostCtx (P₀ R : Program) (pS pWriteX pWriteY pScanPairs pScan : ℕ) (Tn : List ℕ → ℕ)
    (need : List ℕ → Need) : Prop where
  sol : SolvesN lopDetectTask P₀ pS Tn need
  writeX : (P₀ ++ R)[pWriteX]? = some writeXBody
  writeY : (P₀ ++ R)[pWriteY]? = some writeYBody
  scanPairs : (P₀ ++ R)[pScanPairs]? = some (scanPairsBody pScan)
  scan : (P₀ ++ R)[pScan]? = some scanBody

/-- The arguments of hostLoop. -/
def hostLoopArgs (X : HostData) (A : HostAddr) : List ℤ :=
  [X.n, X.D, X.p, X.q, X.chunkCount, X.m, A.ab, A.bc, A.ac, A.rac, A.rbc, A.qi, A.qj, A.cr, A.cl,
    A.cw, A.x, A.y, A.out, A.fr]

/-! ## What the calls assume -/

/-- Everything that hostLoop assumes, and a memory μ' that agrees with the first memory μ below
x. -/
structure HostSetting (lim : Limits) (d : ℕ) (X : HostData) (U : ℕ) (A : HostAddr)
    (need : List ℕ → Need) (μ μ' : ℕ → ℤ) : Prop where
  ok : HostOk X U
  mem : HostMem X A μ
  lay : HostLay X A
  fits : HostLim lim d X U A need
  kept : Kept μ μ' A.x

/-- Entries 0 and 1 have absolute value at most 1. -/
private theorem absLe_one_of_zero_or_one {L : List ℤ} (h : ∀ e ∈ L, e = 0 ∨ e = 1) :
    AbsLe L ((1 : ℕ) : ℤ) := by
  intro e he
  rcases h e he with rfl | rfl <;> simp

namespace HostSetting

variable {X : HostData} {U : ℕ} {A : HostAddr} {need : List ℕ → Need} {μ μ' μ'' : ℕ → ℤ} {t : ℕ}

/-- The order of the regions of the memory, the limits, and the sizes of instance t. -/
theorem places (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) :
    A.ab + X.n * X.n ≤ A.x ∧ A.bc + X.n * X.n ≤ A.x ∧ A.ac + X.n * X.n ≤ A.x ∧
      A.rac + X.n * X.n ≤ A.x ∧ A.rbc + X.n * X.n ≤ A.x ∧ A.qi + X.n * X.n ≤ A.x ∧
      A.qj + X.n * X.n ≤ A.x ∧ A.cr + X.chunkCount ≤ A.x ∧ A.cl + X.chunkCount ≤ A.x ∧
      A.cw + X.chunkCount ≤ A.x ∧ A.x + X.n * X.D ≤ A.y ∧ A.y + X.D * X.n ≤ A.out ∧
      A.out + X.w t ≤ A.fr ∧
      (lim.space : ℤ) ≤ lim.word ∧ A.fr < lim.space ∧ 2 * X.p < lim.space ∧
      (X.m : ℤ) ≤ lim.word ∧ ((X.n + X.q : ℕ) : ℤ) ≤ lim.word ∧ d + 2 ≤ lim.depth ∧
      X.c0 t + X.len t ≤ X.n ∧ X.lo t + X.w t ≤ X.n * X.n ∧ t % X.chunkCount < X.chunkCount :=
  ⟨S.lay.bAB, S.lay.bBC, S.lay.bAC, S.lay.bRAC, S.lay.bRBC, S.lay.bQI, S.lay.bQJ, S.lay.bCR,
    S.lay.bCL, S.lay.bCW, S.lay.xy, S.lay.yo, S.lay.ofr t ht, S.fits.space, S.fits.fr, S.fits.prime,
    S.fits.count, S.fits.step, S.fits.depth, S.ok.valid.piece_le ht, S.ok.valid.lo_add_le ht,
    HostData.mod_chunkCount_lt ht⟩

/-- A later memory that agrees with μ' below x. -/
theorem next (S : HostSetting lim d X U A need μ μ') (h : ∀ a < A.x, μ'' a = μ' a) :
    HostSetting lim d X U A need μ μ'' :=
  { S with kept := fun a ha => (h a ha).trans (S.kept a ha) }

/-- There are `n²` residues of the weights `w(a,c)`. -/
theorem length_RAC (S : HostSetting lim d X U A need μ μ') : X.RAC.length = X.n * X.n := by
  simp [HostData.RAC, residList, S.ok.valid.lenAC]

/-- There are `n²` residues of the weights `w(b,c)`. -/
theorem length_RBC (S : HostSetting lim d X U A need μ μ') : X.RBC.length = X.n * X.n := by
  simp [HostData.RBC, residList, S.ok.valid.lenBC]

/-- What the loop reads stands in μ' as it stood in μ. -/
theorem mem' (S : HostSetting lim d X U A need μ μ') : HostMem X A μ' := by
  light_facts S S.lay S.ok.valid
  have lenRAC := S.length_RAC
  have lenRBC := S.length_RBC
  have lenQI := S.ok.valid.length_QI
  have lenQJ := S.ok.valid.length_QJ
  have lenCT : X.CT.length = X.chunkCount := rfl
  have h := S.mem
  exact
    { segAB := h.segAB.keep
      segBC := h.segBC.keep
      segAC := h.segAC.keep
      segRAC := h.segRAC.keep
      segRBC := h.segRBC.keep
      segQI := h.segQI.keep
      segQJ := h.segQJ.keep
      segCR := h.segCR.keep
      segCL := h.segCL.keep
      segCW := h.segCW.keep }

/-- Reading an entry of a component of the table of chunks. -/
theorem read_tab {a : ℕ} (f : Chunk → ℕ) (h : SegN μ a (X.CT.map f)) {i : ℕ}
    (hi : i < X.chunkCount) : μ (a + i) = (f (X.CT.getD i ⟨0, 0, 0⟩) : ℤ) := by
  have hi' : i < X.CT.length := hi
  rw [h i (by simpa using hi'), List.getD_eq_getElem _ _ hi']
  simp

/-- The three parameters of the chunk of instance t, in the memory. -/
theorem read_chunk (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) :
    μ' (A.cr + t % X.chunkCount) = X.rho t ∧ μ' (A.cl + t % X.chunkCount) = X.lo t ∧
      μ' (A.cw + t % X.chunkCount) = X.w t :=
  ⟨read_tab (fun c => c.residue) S.mem'.segCR (HostData.mod_chunkCount_lt ht),
    read_tab (fun c => c.start) S.mem'.segCL (HostData.mod_chunkCount_lt ht),
    read_tab (fun c => c.len) S.mem'.segCW (HostData.mod_chunkCount_lt ht)⟩

/-- What writeX and writeY assume, for a matrix of size cells at dst and the residues of a list of
weights at r. -/
private theorem write (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) {dst size r : ℕ}
    {weights : List ℤ} (seg : SegN μ' r (residList X.p weights))
    (length : (residList X.p weights).length = X.n * X.n) (hsize : size = X.D * X.n)
    (hdst : dst + size < lim.space) (hr : r + X.n * X.n ≤ dst) :
    WritePre lim μ' dst size r X.n X.D X.p (X.c0 t) (X.len t) (residList X.p weights) where
  hw := S.fits.space
  seg := seg
  length := length
  lt := fun x hx => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hx
    exact resid_lt S.ok.valid.p_ne z
  fits := S.ok.valid.len_mul_le t
  piece := S.ok.valid.piece_le ht
  size := hsize
  spaceM := hdst
  spaceR := by omega
  spaceP := S.fits.prime
  apart := Or.inr hr

/-- The precondition of writeX holds. -/
theorem writeX (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) :
    WritePre lim μ' A.x (X.n * X.D) A.rac X.n X.D X.p (X.c0 t) (X.len t) X.RAC := by
  have hplaces := S.places ht
  exact S.write ht S.mem'.segRAC S.length_RAC (Nat.mul_comm _ _) (by omega) (by omega)

/-- The precondition of writeY holds. -/
theorem writeY (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) :
    WritePre lim μ' A.y (X.D * X.n) A.rbc X.n X.D X.p (X.c0 t) (X.len t) X.RBC := by
  have hplaces := S.places ht
  exact S.write ht S.mem'.segRBC S.length_RBC rfl (by omega) (by omega)

/-- The instance number t, as the solver gets it. -/
def inst (X : HostData) (A : HostAddr) (t : ℕ) : ThinInst :=
  { N := X.n, D := X.D, w := X.w t, U := 1, x := A.x, y := A.y, wi := A.qi + X.lo t,
    wj := A.qj + X.lo t, out := A.out, X := X.matX t, Y := X.matY t, WI := X.WI t, WJ := X.WJ t }

/-- The precondition of the solver holds, once the two matrices are written. -/
theorem solver (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) (hX : Seg μ' A.x (X.matX t))
    (hY : Seg μ' A.y (X.matY t)) : lopDetectTask.Pre (inst X A t) μ' A.fr := by
  have hplaces := S.places ht
  have hv := S.ok.valid
  refine ⟨?_, ⟨X.matX_zero_or_one t, X.matY_zero_or_one t⟩, rfl⟩
  exact
    { N_pos := hv.n_pos
      D_pos := le_trans (Nat.mul_pos hv.q_pos hv.p_pos) hv.qp_le
      U_pos := le_rfl
      lenX := X.length_matX t
      lenY := X.length_matY t
      lenWI := hv.length_WI ht
      lenWJ := hv.length_WJ ht
      segX := hX
      segY := hY
      segWI := SegN.drop_take S.mem'.segQI _ _
      segWJ := SegN.drop_take S.mem'.segQJ _ _
      leX := absLe_one_of_zero_or_one (X.matX_zero_or_one t)
      leY := absLe_one_of_zero_or_one (X.matY_zero_or_one t)
      ltWI := fun _ => HostData.lt_of_mem_WI
      ltWJ := fun _ => HostData.lt_of_mem_WJ
      nodup := X.nodup_zip t
      belowX := by simp only [inst]; omega
      belowY := by simp only [inst]; omega
      belowWI := by simp only [inst]; omega
      belowWJ := by simp only [inst]; omega
      belowOut := by simp only [inst]; omega
      apartX := by simp only [inst]; omega
      apartY := by simp only [inst]; omega
      apartWI := by simp only [inst]; omega
      apartWJ := by simp only [inst]; omega }

/-- The weights are where the scans read them. -/
theorem weights (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) :
    Weights lim μ' A.ab A.bc A.ac X.n U X.AB X.BC X.AC := by
  have hplaces := S.places ht
  have hm := S.mem'
  have hv := S.ok.valid
  exact
    { hw := S.fits.space
      hU := by exact_mod_cast S.fits.weights
      arrAB := { len := hv.lenAB, seg := hm.segAB, bound := S.ok.leAB }
      arrBC := { len := hv.lenBC, seg := hm.segBC, bound := S.ok.leBC }
      arrAC := { len := hv.lenAC, seg := hm.segAC, bound := S.ok.leAC } }

/-- The answers of the solver and the query pairs of the chunk are where the scans read them. -/
theorem answers (S : HostSetting lim d X U A need μ μ') (ht : t < X.m)
    (hans : Seg μ' A.out (X.ans t)) :
    Answers lim μ' A.out (A.qi + X.lo t) (A.qj + X.lo t) (X.w t) X.n (X.ans t) (X.WI t)
      (X.WJ t) := by
  have hplaces := S.places ht
  have hv := S.ok.valid
  exact
    { arrOUT :=
        { len := by simp [HostData.ans, thinOut, hv.length_WI ht, hv.length_WJ ht], seg := hans }
      arrQA :=
        { len := hv.length_WI ht, seg := SegN.drop_take S.mem'.segQI _ _
          lt := fun _ => HostData.lt_of_mem_WI }
      arrQB :=
        { len := hv.length_WJ ht, seg := SegN.drop_take S.mem'.segQJ _ _
          lt := fun _ => HostData.lt_of_mem_WJ }
      w_lt := by omega }

end HostSetting

/-! ## The parts of a round -/

variable {P₀ R : Program} {pS pWriteX pWriteY pScanPairs pScan : ℕ} {Tn : List ℕ → ℕ}
  {need : List ℕ → Need} {X : HostData} {U : ℕ} {A : HostAddr} {μ μ' : ℕ → ℤ} {t : ℕ}

/-- The state of hostLoop: the arguments, the numbers t, ch and c0 of the instance, and what the
locals Found, Len, Residue, Start, NumPairs and Unused hold. -/
abbrev hostState (X : HostData) (A : HostAddr) (t ch c0 : ℕ) (fnd len rho lo w res : ℤ)
    (μ' : ℕ → ℤ) : State :=
  ⟨frame [X.n, X.D, X.p, X.q, X.chunkCount, X.m, A.ab, A.bc, A.ac, A.rac, A.rbc, A.qi, A.qj, A.cr,
    A.cl, A.cw, A.x, A.y, A.out, A.fr, t, ch, c0, fnd, len, rho, lo, w, res], μ'⟩

/-- **The parameters of instance t.** -/
theorem hostParams_spec {P : Program} (S : HostSetting lim d X U A need μ μ') (ht : t < X.m)
    (fnd len rho lo w res : ℤ) :
    Ends lim P d hostParams (hostState X A t (t % X.chunkCount) (X.c0 t) fnd len rho lo w res μ') 27
      (· = hostState X A t (t % X.chunkCount) (X.c0 t) fnd (X.len t) (X.rho t) (X.lo t) (X.w t) res
        μ') := by
  have hplaces := S.places ht
  obtain ⟨hrho, hlo, hw⟩ := S.read_chunk ht
  have hlen : X.len t = min X.q (X.n - X.c0 t) := rfl
  generalize t % X.chunkCount = ch at *
  -- rho := mem[cr + ch]; lo := mem[cl + ch]; w := mem[cw + ch]
  have htail : ∀ len' : ℤ, len' = X.len t → Ends lim P d
      (.set Residue (M (v TabR +' v ChunkNo)) ;; .set Start (M (v TabL +' v ChunkNo)) ;;
        .set NumPairs (M (v TabW +' v ChunkNo)))
      (hostState X A t ch (X.c0 t) fnd len' rho lo w res μ') 15
      (· = hostState X A t ch (X.c0 t) fnd (X.len t) (X.rho t) (X.lo t) (X.w t) res μ') := by
    rintro _ rfl
    refine Ends.setToThen (X.rho t : ℤ) ?_ (by light_side [hrho])
    refine Ends.setToThen (X.lo t : ℤ) ?_ (by light_side [hlo])
    exact Ends.setTo (X.w t : ℤ) rfl (by light_side [hw])
  unfold hostParams
  -- len := q
  light_set X.q
  -- if n - c0 < q then len := n - c0
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_)
  · replace hc : (X.n : ℤ) - X.c0 t < X.q := by simpa using hc
    exact Ends.setToThen (X.len t : ℤ) ((htail _ rfl).mono (by light_time) fun _ h => h)
  · replace hc : ¬ (X.n : ℤ) - X.c0 t < X.q := by simpa using hc
    refine Ends.next 0 (Ends.skip ?_)
    exact (htail _ (by omega)).mono (by light_time) fun _ h => h

/-- The time of the four calls. -/
def tCalls (Tn : List ℕ → ℕ) (X : HostData) (t : ℕ) : ℕ :=
  tWriteX X.n X.D (X.len t) + tWriteY X.n X.D (X.len t) + Tn [X.n, X.D, X.w t] +
    tScanPairs (X.w t) (X.len t) (X.execs t) + 52

/-- The call of writeX for instance t. -/
theorem HostCtx.writeX_meets (C : HostCtx P₀ R pS pWriteX pWriteY pScanPairs pScan Tn need)
    (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) :
    Meets lim (P₀ ++ R) pWriteX (d + 1)
      [(A.x : ℤ), A.rac, X.n, X.D, X.p, X.c0 t, X.len t, X.rho t] μ' (tWriteX X.n X.D (X.len t))
      fun _ μ₁ => Seg μ₁ A.x (X.matX t) ∧ SameOutside μ' μ₁ A.x (X.n * X.D) :=
  Meets.of_body C.writeX (writeX_spec (S.writeX ht) (S.ok.valid.rho_lt ht))

/-- The call of writeY for instance t. -/
theorem HostCtx.writeY_meets (C : HostCtx P₀ R pS pWriteX pWriteY pScanPairs pScan Tn need)
    (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) :
    Meets lim (P₀ ++ R) pWriteY (d + 1) [(A.y : ℤ), A.rbc, X.n, X.D, X.p, X.c0 t, X.len t] μ'
      (tWriteY X.n X.D (X.len t))
      fun _ μ₁ => Seg μ₁ A.y (X.matY t) ∧ SameOutside μ' μ₁ A.y (X.D * X.n) :=
  Meets.of_body C.writeY (writeY_spec (S.writeY ht))

/-- The call of the solver for instance t, once the two matrices are written. -/
theorem HostCtx.solver_meets (C : HostCtx P₀ R pS pWriteX pWriteY pScanPairs pScan Tn need)
    (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) (hX : Seg μ' A.x (X.matX t))
    (hY : Seg μ' A.y (X.matY t)) :
    Meets lim (P₀ ++ R) pS (d + 1)
      [(X.n : ℤ), X.D, X.w t, (1 : ℕ), A.x, A.y, (A.qi + X.lo t : ℕ), (A.qj + X.lo t : ℕ), A.out,
        A.fr] μ' (Tn [X.n, X.D, X.w t])
      fun _ μ₁ => Seg μ₁ A.out (X.ans t) ∧ KeptBut μ' μ₁ A.fr A.out (X.w t) :=
  C.sol.meets R (HostSetting.inst X A t) (S.solver ht hX hY) (S.fits.solver t ht)

/-- The call of scanPairs for instance t, once the solver has answered. -/
theorem HostCtx.scanPairs_meets (C : HostCtx P₀ R pS pWriteX pWriteY pScanPairs pScan Tn need)
    (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) (hans : Seg μ' A.out (X.ans t)) :
    Meets lim (P₀ ++ R) pScanPairs (d + 1)
      [(A.out : ℤ), (A.qi + X.lo t : ℕ), (A.qj + X.lo t : ℕ), X.w t, bit (X.found t), A.ab, A.bc,
        A.ac, X.n, X.c0 t, X.len t] μ' (tScanPairs (X.w t) (X.len t) (X.execs t))
      fun r μ₁ => r = bit (X.found (t + 1)) ∧ μ₁ = μ' := by
  have hplaces := S.places ht
  exact Meets.of_body C.scanPairs (scanPairs_spec (f := X.found t) C.scan (S.weights ht)
    (S.answers ht hans) (by omega) (S.ok.valid.piece_le ht))

/-- **The four calls for instance t.** -/
theorem hostCalls_spec (C : HostCtx P₀ R pS pWriteX pWriteY pScanPairs pScan Tn need)
    (S : HostSetting lim d X U A need μ μ') (ht : t < X.m) (ch : ℕ) (res : ℤ) :
    Ends lim (P₀ ++ R) d (hostCalls pS pWriteX pWriteY pScanPairs)
      (hostState X A t ch (X.c0 t) (bit (X.found t)) (X.len t) (X.rho t) (X.lo t) (X.w t) res μ')
      (tCalls Tn X t) fun σ => ∃ (res' : ℤ) (μ'' : ℕ → ℤ),
        σ = hostState X A t ch (X.c0 t) (bit (X.found (t + 1))) (X.len t) (X.rho t) (X.lo t)
          (X.w t) res' μ'' ∧ HostSetting lim d X U A need μ μ'' := by
  have hplaces := S.places ht
  unfold hostCalls tCalls
  -- res := writeX(x, rac, n, D, p, c0, len, rho)
  light_call (C.writeX_meets S ht) with r₁ μ₁ ⟨hX, hrest₁⟩
  have S₁ := S.next fun a ha => hrest₁ a (Or.inl ha)
  -- res := writeY(y, rbc, n, D, p, c0, len)
  light_call (C.writeY_meets S₁ ht) with r₂ μ₂ ⟨hY, hrest₂⟩
  have S₂ := S₁.next fun a ha => hrest₂ a (Or.inl (by omega))
  replace hX : Seg μ₂ A.x (X.matX t) :=
    hX.keep (by light_keep [X.length_matX t])
  -- res := solver(n, D, w, 1, x, y, qi + lo, qj + lo, out, fr)
  light_call (C.solver_meets S₂ ht hX hY) with r₃ μ₃ ⟨hans, hkept₃⟩
  have S₃ := S₂.next fun a ha => hkept₃ a (by omega)
  -- fnd := scanPairs(out, qi + lo, qj + lo, w, fnd, ab, bc, ac, n, c0, len)
  light_call (C.scanPairs_meets S₃ ht hans) with _ μ₄ ⟨rfl, rfl⟩
  exact ⟨r₃, μ₄, rfl, S₃⟩

/-- **The counters**: from instance t to instance t + 1. -/
theorem hostNext_spec {P : Program} (S : HostSetting lim d X U A need μ μ') (ht : t < X.m)
    (fnd len rho lo w res : ℤ) :
    Ends lim P d hostNext (hostState X A t (t % X.chunkCount) (X.c0 t) fnd len rho lo w res μ') 18
      (· = hostState X A (t + 1) ((t + 1) % X.chunkCount) (X.c0 (t + 1)) fnd len rho lo w res
        μ') := by
  have hplaces := S.places ht
  have hlast := Nat.succ_div_mod_of_eq (n := X.chunkCount) (i := t)
  have hinner := Nat.succ_div_mod_of_ne (n := X.chunkCount) (i := t) (by omega)
  have hc0 : X.c0 t = t / X.chunkCount * X.q := rfl
  have hc0' : X.c0 (t + 1) = (t + 1) / X.chunkCount * X.q := rfl
  generalize t % X.chunkCount = ch at *
  generalize (t + 1) % X.chunkCount = ch' at *
  -- t := t + 1
  have htail : Ends lim P d (.set Inst (v Inst +' k 1))
      (hostState X A t ch' (X.c0 (t + 1)) fnd len rho lo w res μ') 4
      (· = hostState X A (t + 1) ch' (X.c0 (t + 1)) fnd len rho lo w res μ') :=
    Ends.setTo (t + 1 : ℕ) rfl
  unfold hostNext
  -- ch := ch + 1
  light_set (ch + 1 : ℕ)
  -- if ch = chunkCount
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_)
  · replace hc : ch + 1 = X.chunkCount := by
      have : ((ch + 1 : ℕ) : ℤ) = X.chunkCount := by simpa using hc
      exact_mod_cast this
    obtain ⟨hdiv, rfl⟩ := hlast hc
    have hstep : X.c0 (t + 1) = X.c0 t + X.q := by rw [hc0', hc0, hdiv, Nat.succ_mul]
    -- ch := 0; c0 := c0 + q
    have hwrap : Ends lim P d (.set ChunkNo (k 0) ;; .set PieceStart (v PieceStart +' v PieceLen))
        (hostState X A t (ch + 1) (X.c0 t) fnd len rho lo w res μ') 6
        (· = hostState X A t 0 (X.c0 (t + 1)) fnd len rho lo w res μ') :=
      Ends.setToThen ((0 : ℕ) : ℤ)
        (Ends.setTo (X.c0 (t + 1) : ℕ) rfl (by light_side [hstep]))
    refine Ends.next _ (hwrap.mono le_rfl ?_)
    rintro _ rfl
    exact htail.mono (by light_time) fun _ h => h
  · replace hc : ch + 1 ≠ X.chunkCount := fun h => hc (by simp; exact_mod_cast h)
    obtain ⟨hdiv, rfl⟩ := hinner hc
    have hstep : X.c0 (t + 1) = X.c0 t := by rw [hc0', hc0, hdiv]
    -- skip
    refine Ends.next 0 (Ends.skip ?_)
    rw [← hstep]
    exact htail.mono (by light_time) fun _ h => h

/-! ## The loop -/

/-- The invariant of the loop, before instance t. -/
def HostInv (lim : Limits) (d : ℕ) (X : HostData) (U : ℕ) (A : HostAddr) (need : List ℕ → Need)
    (μ : ℕ → ℤ) (t : ℕ) (σ : State) : Prop :=
  ∃ (len rho lo w res : ℤ) (μ' : ℕ → ℤ),
    σ = hostState X A t (t % X.chunkCount) (X.c0 t) (bit (X.found t)) len rho lo w res μ' ∧
    HostSetting lim d X U A need μ μ'

/-- **One round of the loop.** -/
theorem hostRound_spec (C : HostCtx P₀ R pS pWriteX pWriteY pScanPairs pScan Tn need)
    (ht : t < X.m) {σ : State} (hσ : HostInv lim d X U A need μ t σ) :
    Ends lim (P₀ ++ R) d (hostRound pS pWriteX pWriteY pScanPairs) σ (tCalls Tn X t + 45)
      (HostInv lim d X U A need μ (t + 1)) := by
  obtain ⟨len, rho, lo, w, res, μ', rfl, S⟩ := hσ
  unfold hostRound
  -- the parameters of the instance
  light_piece (hostParams_spec S ht _ len rho lo w res) with _ rfl
  -- the four calls
  light_piece (hostCalls_spec C S ht _ res) with _ ⟨res', μ'', rfl, S'⟩
  -- the counters
  light_piece (hostNext_spec S' ht _ _ _ _ _ res') with _ rfl
  exact ⟨_, _, _, _, _, μ'', rfl, S'⟩

/-- **hostLoop** returns 1 if a scan has found a zero triangle, and 0 if not, and changes no cell
below x. -/
theorem hostLoop_spec (C : HostCtx P₀ R pS pWriteX pWriteY pScanPairs pScan Tn need)
    (hok : HostOk X U) (hmem : HostMem X A μ) (hlay : HostLay X A)
    (hlim : HostLim lim d X U A need) :
    Ends lim (P₀ ++ R) d (hostLoopBody pS pWriteX pWriteY pScanPairs)
      ⟨frame (hostLoopArgs X A), μ⟩ (tHostLoop Tn X) fun σ' =>
      σ'.loc 0 = bit (X.found X.m) ∧ Kept μ σ'.mem A.x := by
  have hw := hlim.space
  have hT : ∑ t ∈ Finset.range X.m, (4 + (tCalls Tn X t + 45))
      ≤ ∑ t ∈ Finset.range X.m, (tWrites X.n X.D (X.len t) + Tn [X.n, X.D, X.w t] +
        tScanPairs (X.w t) (X.len t) (X.execs t)) :=
    Finset.sum_le_sum fun t _ => by simp [tCalls, tWrites]; omega
  unfold hostLoopBody tHostLoop hostLoopArgs
  -- t := 0; ch := 0; c0 := 0; fnd := 0
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- while t < m
  refine Ends.next _ (Ends.while (HostInv lim d X U A need μ) X.m (fun t => tCalls Tn X t + 45)
    ?start ?round ?done) (by simp only [Cond.cost, Expr.cost, Nat.reduceAdd]; omega)
  case start =>
    refine ⟨0, 0, 0, 0, 0, μ, ?_, hok, hmem, hlay, hlim, fun _ _ => rfl⟩
    rw [hostState, ← frame_append_zeros _ 5]
    simp [HostData.c0, HostData.found, bit]
  case round =>
    intro t σ ht hσ
    obtain ⟨len, rho, lo, w, res, μ', rfl, -⟩ := id hσ
    exact ⟨⟨trivial, trivial⟩, by simpa using ht, hostRound_spec C ht hσ⟩
  case done =>
    rintro _ ⟨len, rho, lo, w, res, μ', rfl, S⟩
    -- return fnd
    exact ⟨⟨trivial, trivial⟩, by simp, Ends.setTo (bit (X.found X.m)) ⟨by simp, S.kept⟩
      (hT := by simp only [Cond.cost, Expr.cost, Nat.reduceAdd]; omega)⟩

end Light.Sec3

end
end

section

/-!
# All-edges host: the loop over the instances

The loop of the host of Theorem 17, with `scanPairsAE` in the place of `scanPairs`: the marks of the
`n²` pairs lie in `n²` cells from `fl`, below the matrices of the instances.  The loop writes, for
every pair, whether a zero triangle through it has been found (`aeLoop_spec`).

The memory before instance `t` agrees below `x` with the first memory, with the marks `marks t` in
the cells from `fl`; so the facts `HostSetting` of the loop of Theorem 17 hold with that memory as
the first one, and the lemmas about the calls of writeX, writeY and the solver are used unchanged.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {d : ℕ}

/-! ## The procedure -/

namespace AELocal

/-- The address of the marks; the arguments before it are those of hostLoop. -/
abbrev Fl : ℕ := 20
/-- The number t of the instance. -/
abbrev Inst : ℕ := 21
/-- The number ch of its chunk. -/
abbrev ChunkNo : ℕ := 22
/-- The first vertex c0 of its piece. -/
abbrev PieceStart : ℕ := 23

end AELocal

open HostLocal AELocal

/-- The four calls for one instance: the two matrices, the solver, the scans. -/
def aeCalls (pS pWriteX pWriteY pScanPairs : ℕ) : Stmt :=
  .call pWriteX [v MatX, v ResAC, v Size, v ParD, v ThePrime, v AELocal.PieceStart, v Len,
    v Residue] Unused ;;
  .call pWriteY [v MatY, v ResBC, v Size, v ParD, v ThePrime, v AELocal.PieceStart, v Len] Unused ;;
  .call pS [v Size, v ParD, v NumPairs, k 1, v MatX, v MatY, v Rows +' v Start, v Cols +' v Start,
    v AdrOut, v SolverFree] Unused ;;
  .call pScanPairs [v AdrOut, v Rows +' v Start, v Cols +' v Start, v NumPairs, v Fl, v AdrAB,
    v AdrBC, v AdrAC, v Size, v AELocal.PieceStart, v Len] Unused

/-- The numbers of the next instance, of its chunk, and the first vertex of its piece. -/
def aeNext : Stmt :=
  .set AELocal.ChunkNo (v AELocal.ChunkNo +' k 1) ;;
  .ite (v AELocal.ChunkNo =' v NumChunks)
    (.set AELocal.ChunkNo (k 0) ;; .set AELocal.PieceStart (v AELocal.PieceStart +' v PieceLen))
    .skip ;;
  .set AELocal.Inst (v AELocal.Inst +' k 1)

/-- The parameters of the instance. -/
def aeParams : Stmt :=
  .set Len (v PieceLen) ;;
  .ite (v Size -' v AELocal.PieceStart <' v PieceLen) (.set Len (v Size -' v AELocal.PieceStart))
    .skip ;;
  .set Residue (M (v TabR +' v AELocal.ChunkNo)) ;;
  .set Start (M (v TabL +' v AELocal.ChunkNo)) ;;
  .set NumPairs (M (v TabW +' v AELocal.ChunkNo))

/-- One round of aeLoop. -/
def aeRound (pS pWriteX pWriteY pScanPairs : ℕ) : Stmt :=
  aeParams ;;
  aeCalls pS pWriteX pWriteY pScanPairs ;;
  aeNext

/-- aeLoop(n, D, p, q, chunkCount, m, ab, bc, ac, rac, rbc, qi, qj, cr, cl, cw, x, y, out, fr, fl).
-/
def aeLoopBody (pS pWriteX pWriteY pScanPairs : ℕ) : Stmt :=
  .set AELocal.Inst (k 0) ;; .set AELocal.ChunkNo (k 0) ;; .set AELocal.PieceStart (k 0) ;;
  .while (v AELocal.Inst <' v NumInst) (aeRound pS pWriteX pWriteY pScanPairs) ;;
  .set 0 (k 0)

/-- The number of steps of aeLoop, if the solver takes Tn. -/
def tAELoop (Tn : List ℕ → ℕ) (X : HostData) : ℕ :=
  (∑ t ∈ Finset.range X.m, (tWrites X.n X.D (X.len t) + Tn [X.n, X.D, X.w t] +
    tScanPairsAE (X.w t) (X.len t) (X.aeExecs t))) + 14

/-! ## What the loop relies on -/

/-- The marks lie below x, apart from everything that the loop reads. -/
structure AEMarksLay (X : HostData) (A : HostAddr) (fl : ℕ) : Prop where
  below : fl + X.n * X.n ≤ A.x
  ab : Apart A.ab (X.n * X.n) fl (X.n * X.n)
  bc : Apart A.bc (X.n * X.n) fl (X.n * X.n)
  ac : Apart A.ac (X.n * X.n) fl (X.n * X.n)
  rac : Apart A.rac (X.n * X.n) fl (X.n * X.n)
  rbc : Apart A.rbc (X.n * X.n) fl (X.n * X.n)
  qi : Apart A.qi (X.n * X.n) fl (X.n * X.n)
  qj : Apart A.qj (X.n * X.n) fl (X.n * X.n)
  cr : Apart A.cr X.chunkCount fl (X.n * X.n)
  cl : Apart A.cl X.chunkCount fl (X.n * X.n)
  cw : Apart A.cw X.chunkCount fl (X.n * X.n)

/-- The context of aeLoop: a solver of Lop-AE-SparseTri, and the procedures writeX, writeY,
scanPairsAE, scan in the program. -/
structure AEHostCtx (P₀ R : Program) (pS pWriteX pWriteY pScanPairs pScan : ℕ) (Tn : List ℕ → ℕ)
    (need : List ℕ → Need) : Prop where
  sol : SolvesN lopDetectTask P₀ pS Tn need
  writeX : (P₀ ++ R)[pWriteX]? = some writeXBody
  writeY : (P₀ ++ R)[pWriteY]? = some writeYBody
  scanPairs : (P₀ ++ R)[pScanPairs]? = some (scanPairsAEBody pScan)
  scan : (P₀ ++ R)[pScan]? = some scanBody

/-- The context of hostLoop, for the lemmas on the first three calls. -/
def AEHostCtx.toHost {P₀ R : Program} {pS pWriteX pWriteY pScanPairs pScan : ℕ} {Tn : List ℕ → ℕ}
    {need : List ℕ → Need} (C : AEHostCtx P₀ R pS pWriteX pWriteY pScanPairs pScan Tn need)
    (p : ℕ) (hp : (P₀ ++ R)[p]? = some (scanPairsBody pScan)) :
    HostCtx P₀ R pS pWriteX pWriteY p pScan Tn need :=
  ⟨C.sol, C.writeX, C.writeY, hp, C.scan⟩

/-- The arguments of aeLoop. -/
def aeLoopArgs (X : HostData) (A : HostAddr) (fl : ℕ) : List ℤ :=
  [X.n, X.D, X.p, X.q, X.chunkCount, X.m, A.ab, A.bc, A.ac, A.rac, A.rbc, A.qi, A.qj, A.cr, A.cl,
    A.cw, A.x, A.y, A.out, A.fr, fl]

/-! ## Marks in the memory -/

/-- A memory that holds the marks already. -/
theorem withMarks_self {μ : ℕ → ℤ} {fl N : ℕ} {g : ℕ → Bool}
    (h : ∀ q < N, μ (fl + q) = bit (g q)) : withMarks μ fl N g = μ := by
  funext a
  unfold withMarks
  split_ifs with ha
  · have := h (a - fl) (by omega)
    rw [Nat.add_sub_cancel' ha.1] at this
    exact this.symm
  · rfl

/-- What the loop reads stands in a memory with other marks as it stood before. -/
theorem HostMem.withMarks {X : HostData} {A : HostAddr} {fl : ℕ} {μ : ℕ → ℤ}
    (h : HostMem X A μ) (L : AEMarksLay X A fl) (hv : X.Valid) (g' : ℕ → Bool) :
    HostMem X A (Light.Sec3.withMarks μ fl (X.n * X.n) g') := by
  have lenAB := hv.lenAB
  have lenBC := hv.lenBC
  have lenAC := hv.lenAC
  have lenRAC : X.RAC.length = X.n * X.n := by simp [HostData.RAC, residList, hv.lenAC]
  have lenRBC : X.RBC.length = X.n * X.n := by simp [HostData.RBC, residList, hv.lenBC]
  have lenQI := hv.length_QI
  have lenQJ := hv.length_QJ
  have lenCT : X.CT.length = X.chunkCount := rfl
  have hout : SameOn (Outside fl (X.n * X.n)) μ (Light.Sec3.withMarks μ fl (X.n * X.n) g') :=
    fun a ha => withMarks_out _ ha
  have lenCR : (X.CT.map fun c => c.residue).length = X.chunkCount := by simp [lenCT]
  have lenCL : (X.CT.map fun c => c.start).length = X.chunkCount := by simp [lenCT]
  have lenCW : (X.CT.map fun c => c.len).length = X.chunkCount := by simp [lenCT]
  exact
    { segAB := h.segAB.keep (SameOn.mono hout fun a ha => by have := L.ab; simp only [Inside] at ha; omega)
      segBC := h.segBC.keep (SameOn.mono hout fun a ha => by have := L.bc; simp only [Inside] at ha; omega)
      segAC := h.segAC.keep (SameOn.mono hout fun a ha => by have := L.ac; simp only [Inside] at ha; omega)
      segRAC := h.segRAC.keep (SameOn.mono hout fun a ha => by have := L.rac; simp only [Inside] at ha; omega)
      segRBC := h.segRBC.keep (SameOn.mono hout fun a ha => by have := L.rbc; simp only [Inside] at ha; omega)
      segQI := h.segQI.keep (SameOn.mono hout fun a ha => by have := L.qi; simp only [Inside] at ha; omega)
      segQJ := h.segQJ.keep (SameOn.mono hout fun a ha => by have := L.qj; simp only [Inside] at ha; omega)
      segCR := h.segCR.keep (SameOn.mono hout fun a ha => by
        have := L.cr
        simp only [Inside, lenCR] at ha; omega)
      segCL := h.segCL.keep (SameOn.mono hout fun a ha => by
        have := L.cl
        simp only [Inside, lenCL] at ha; omega)
      segCW := h.segCW.keep (SameOn.mono hout fun a ha => by
        have := L.cw
        simp only [Inside, lenCW] at ha; omega) }

/-! ## The parts of a round -/

variable {P₀ R : Program} {pS pWriteX pWriteY pScanPairs pScan : ℕ} {Tn : List ℕ → ℕ}
  {need : List ℕ → Need} {X : HostData} {U : ℕ} {A : HostAddr} {fl : ℕ} {μ μ' : ℕ → ℤ} {t : ℕ}

/-- The state of aeLoop: the arguments, the numbers t, ch and c0 of the instance, and what the
locals Len, Residue, Start, NumPairs and Unused hold. -/
abbrev aeState (X : HostData) (A : HostAddr) (fl t ch c0 : ℕ) (len rho lo w res : ℤ)
    (μ' : ℕ → ℤ) : State :=
  ⟨frame [X.n, X.D, X.p, X.q, X.chunkCount, X.m, A.ab, A.bc, A.ac, A.rac, A.rbc, A.qi, A.qj, A.cr,
    A.cl, A.cw, A.x, A.y, A.out, A.fr, fl, t, ch, c0, len, rho, lo, w, res], μ'⟩

/-- The memory before instance `t`, below `x`: the first memory with the marks of `t`. -/
abbrev aeBase (X : HostData) (fl : ℕ) (μ : ℕ → ℤ) (t : ℕ) : ℕ → ℤ :=
  withMarks μ fl (X.n * X.n) (X.marks t)

/-- **The parameters of instance t.** -/
theorem aeParams_spec {P : Program} {B : ℕ → ℤ} (S : HostSetting lim d X U A need B μ')
    (ht : t < X.m) (len rho lo w res : ℤ) :
    Ends lim P d aeParams (aeState X A fl t (t % X.chunkCount) (X.c0 t) len rho lo w res μ') 27
      (· = aeState X A fl t (t % X.chunkCount) (X.c0 t) (X.len t) (X.rho t) (X.lo t) (X.w t) res
        μ') := by
  have hplaces := S.places ht
  obtain ⟨hrho, hlo, hw⟩ := S.read_chunk ht
  have hlen : X.len t = min X.q (X.n - X.c0 t) := rfl
  generalize t % X.chunkCount = ch at *
  have htail : ∀ len' : ℤ, len' = X.len t → Ends lim P d
      (.set Residue (M (v TabR +' v AELocal.ChunkNo)) ;; .set Start (M (v TabL +' v AELocal.ChunkNo)) ;;
        .set NumPairs (M (v TabW +' v AELocal.ChunkNo)))
      (aeState X A fl t ch (X.c0 t) len' rho lo w res μ') 15
      (· = aeState X A fl t ch (X.c0 t) (X.len t) (X.rho t) (X.lo t) (X.w t) res μ') := by
    rintro _ rfl
    refine Ends.setToThen (X.rho t : ℤ) ?_ (by light_side [hrho])
    refine Ends.setToThen (X.lo t : ℤ) ?_ (by light_side [hlo])
    exact Ends.setTo (X.w t : ℤ) rfl (by light_side [hw])
  unfold aeParams
  -- len := q
  light_set X.q
  -- if n - c0 < q then len := n - c0
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_)
  · replace hc : (X.n : ℤ) - X.c0 t < X.q := by simpa using hc
    exact Ends.setToThen (X.len t : ℤ) ((htail _ rfl).mono (by light_time) fun _ h => h)
  · replace hc : ¬ (X.n : ℤ) - X.c0 t < X.q := by simpa using hc
    refine Ends.next 0 (Ends.skip ?_)
    exact (htail _ (by omega)).mono (by light_time) fun _ h => h

/-- The time of the four calls. -/
def tAECalls (Tn : List ℕ → ℕ) (X : HostData) (t : ℕ) : ℕ :=
  tWriteX X.n X.D (X.len t) + tWriteY X.n X.D (X.len t) + Tn [X.n, X.D, X.w t] +
    tScanPairsAE (X.w t) (X.len t) (X.aeExecs t) + 52

/-- The marks lie apart from what scanPairsAE reads for instance t. -/
theorem AEMarksLay.marksApart {B : ℕ → ℤ} (L : AEMarksLay X A fl) (S : HostSetting lim d X U A need B μ')
    (ht : t < X.m) :
    MarksApart lim fl A.out (A.qi + X.lo t) (A.qj + X.lo t) (X.w t) A.ab A.bc A.ac X.n := by
  have hplaces := S.places ht
  have hb := L.below
  exact
    { out := by omega
      qa := by have := L.qi; omega
      qb := by have := L.qj; omega
      ab := L.ab
      bc := L.bc
      ac := L.ac
      space := by omega }

/-- **The four calls for instance t.** -/
theorem aeCalls_spec (C : AEHostCtx P₀ R pS pWriteX pWriteY pScanPairs pScan Tn need)
    (hmem : HostMem X A μ) (L : AEMarksLay X A fl)
    (S : HostSetting lim d X U A need (aeBase X fl μ t) μ') (ht : t < X.m) (ch : ℕ) (res : ℤ) :
    Ends lim (P₀ ++ R) d (aeCalls pS pWriteX pWriteY pScanPairs)
      (aeState X A fl t ch (X.c0 t) (X.len t) (X.rho t) (X.lo t) (X.w t) res μ')
      (tAECalls Tn X t) fun σ => ∃ (res' : ℤ) (μ'' : ℕ → ℤ),
        σ = aeState X A fl t ch (X.c0 t) (X.len t) (X.rho t) (X.lo t) (X.w t) res' μ'' ∧
          HostSetting lim d X U A need (aeBase X fl μ (t + 1)) μ'' := by
  have hplaces := S.places ht
  have hb := L.below
  unfold aeCalls tAECalls
  -- res := writeX(x, rac, n, D, p, c0, len, rho)
  have hWX : Meets lim (P₀ ++ R) pWriteX (d + 1)
      [(A.x : ℤ), A.rac, X.n, X.D, X.p, X.c0 t, X.len t, X.rho t] μ' (tWriteX X.n X.D (X.len t))
      fun _ μ₁ => Seg μ₁ A.x (X.matX t) ∧ SameOutside μ' μ₁ A.x (X.n * X.D) :=
    Meets.of_body C.writeX (writeX_spec (S.writeX ht) (S.ok.valid.rho_lt ht))
  light_call hWX with r₁ μ₁ ⟨hX, hrest₁⟩
  have S₁ := S.next fun a ha => hrest₁ a (Or.inl ha)
  -- res := writeY(y, rbc, n, D, p, c0, len)
  have hWY : Meets lim (P₀ ++ R) pWriteY (d + 1) [(A.y : ℤ), A.rbc, X.n, X.D, X.p, X.c0 t, X.len t]
      μ₁ (tWriteY X.n X.D (X.len t))
      fun _ μ₂ => Seg μ₂ A.y (X.matY t) ∧ SameOutside μ₁ μ₂ A.y (X.D * X.n) :=
    Meets.of_body C.writeY (writeY_spec (S₁.writeY ht))
  light_call hWY with r₂ μ₂ ⟨hY, hrest₂⟩
  have S₂ := S₁.next fun a ha => hrest₂ a (Or.inl (by omega))
  replace hX : Seg μ₂ A.x (X.matX t) :=
    hX.keep (by light_keep [X.length_matX t])
  -- res := solver(n, D, w, 1, x, y, qi + lo, qj + lo, out, fr)
  have hSol : Meets lim (P₀ ++ R) pS (d + 1)
      [(X.n : ℤ), X.D, X.w t, (1 : ℕ), A.x, A.y, (A.qi + X.lo t : ℕ), (A.qj + X.lo t : ℕ), A.out,
        A.fr] μ₂ (Tn [X.n, X.D, X.w t])
      fun _ μ₃ => Seg μ₃ A.out (X.ans t) ∧ KeptBut μ₂ μ₃ A.fr A.out (X.w t) :=
    C.sol.meets R (HostSetting.inst X A t) (S₂.solver ht hX hY) (S₂.fits.solver t ht)
  light_call hSol with r₃ μ₃ ⟨hans, hkept₃⟩
  have S₃ := S₂.next fun a ha => hkept₃ a (by omega)
  -- res := scanPairsAE(out, qi + lo, qj + lo, w, fl, ab, bc, ac, n, c0, len)
  have hself : withMarks μ₃ fl (X.n * X.n) (X.marks t) = μ₃ := withMarks_self fun q hq => by
    rw [S₃.kept (fl + q) (by omega)]
    exact withMarks_in _ hq
  have hcall := scanPairsAE_spec (d := d + 1) (g := X.marks t) C.scan (S₃.weights ht) (S₃.answers ht hans)
    (L.marksApart S₃ ht) (by omega) (S₃.ok.valid.piece_le ht)
  rw [hself] at hcall
  have hSP : Meets lim (P₀ ++ R) pScanPairs (d + 1)
      [(A.out : ℤ), (A.qi + X.lo t : ℕ), (A.qj + X.lo t : ℕ), X.w t, fl, A.ab, A.bc, A.ac, X.n,
        X.c0 t, X.len t] μ₃ (tScanPairsAE (X.w t) (X.len t) (X.aeExecs t))
      fun _ μ₄ => μ₄ = withMarks μ₃ fl (X.n * X.n) (X.marks (t + 1)) :=
    Meets.of_body C.scanPairs hcall
  light_call hSP with _ μ₄ hμ₄
  refine ⟨_, μ₄, rfl, ?_⟩
  refine { S₃ with mem := HostMem.withMarks hmem L S.ok.valid _, kept := fun a ha => ?_ }
  rw [hμ₄]
  change withMarks μ₃ fl (X.n * X.n) (X.marks (t + 1)) a = withMarks μ fl (X.n * X.n) (X.marks (t + 1)) a
  unfold withMarks
  split_ifs with hin
  · rfl
  · rw [S₃.kept a ha]
    exact withMarks_out _ (by omega)

/-- **The counters**: from instance t to instance t + 1. -/
theorem aeNext_spec {P : Program} {B : ℕ → ℤ} (S : HostSetting lim d X U A need B μ')
    (ht : t < X.m) (len rho lo w res : ℤ) :
    Ends lim P d aeNext (aeState X A fl t (t % X.chunkCount) (X.c0 t) len rho lo w res μ') 18
      (· = aeState X A fl (t + 1) ((t + 1) % X.chunkCount) (X.c0 (t + 1)) len rho lo w res
        μ') := by
  have hplaces := S.places ht
  have hlast := Nat.succ_div_mod_of_eq (n := X.chunkCount) (i := t)
  have hinner := Nat.succ_div_mod_of_ne (n := X.chunkCount) (i := t) (by omega)
  have hc0 : X.c0 t = t / X.chunkCount * X.q := rfl
  have hc0' : X.c0 (t + 1) = (t + 1) / X.chunkCount * X.q := rfl
  generalize t % X.chunkCount = ch at *
  generalize (t + 1) % X.chunkCount = ch' at *
  -- t := t + 1
  have htail : Ends lim P d (.set AELocal.Inst (v AELocal.Inst +' k 1))
      (aeState X A fl t ch' (X.c0 (t + 1)) len rho lo w res μ') 4
      (· = aeState X A fl (t + 1) ch' (X.c0 (t + 1)) len rho lo w res μ') :=
    Ends.setTo (t + 1 : ℕ) rfl
  unfold aeNext
  -- ch := ch + 1
  light_set (ch + 1 : ℕ)
  -- if ch = chunkCount
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_)
  · replace hc : ch + 1 = X.chunkCount := by
      have : ((ch + 1 : ℕ) : ℤ) = X.chunkCount := by simpa using hc
      exact_mod_cast this
    obtain ⟨hdiv, rfl⟩ := hlast hc
    have hstep : X.c0 (t + 1) = X.c0 t + X.q := by rw [hc0', hc0, hdiv, Nat.succ_mul]
    -- ch := 0; c0 := c0 + q
    have hwrap : Ends lim P d
        (.set AELocal.ChunkNo (k 0) ;; .set AELocal.PieceStart (v AELocal.PieceStart +' v PieceLen))
        (aeState X A fl t (ch + 1) (X.c0 t) len rho lo w res μ') 6
        (· = aeState X A fl t 0 (X.c0 (t + 1)) len rho lo w res μ') :=
      Ends.setToThen ((0 : ℕ) : ℤ)
        (Ends.setTo (X.c0 (t + 1) : ℕ) rfl (by light_side [hstep]))
    refine Ends.next _ (hwrap.mono le_rfl ?_)
    rintro _ rfl
    exact htail.mono (by light_time) fun _ h => h
  · replace hc : ch + 1 ≠ X.chunkCount := fun h => hc (by simp; exact_mod_cast h)
    obtain ⟨hdiv, rfl⟩ := hinner hc
    have hstep : X.c0 (t + 1) = X.c0 t := by rw [hc0', hc0, hdiv]
    -- skip
    refine Ends.next 0 (Ends.skip ?_)
    rw [← hstep]
    exact htail.mono (by light_time) fun _ h => h

/-! ## The loop -/

/-- The invariant of the loop, before instance t. -/
def AEInv (lim : Limits) (d : ℕ) (X : HostData) (U : ℕ) (A : HostAddr) (fl : ℕ)
    (need : List ℕ → Need) (μ : ℕ → ℤ) (t : ℕ) (σ : State) : Prop :=
  ∃ (len rho lo w res : ℤ) (μ' : ℕ → ℤ),
    σ = aeState X A fl t (t % X.chunkCount) (X.c0 t) len rho lo w res μ' ∧
    HostSetting lim d X U A need (aeBase X fl μ t) μ'

/-- **One round of the loop.** -/
theorem aeRound_spec (C : AEHostCtx P₀ R pS pWriteX pWriteY pScanPairs pScan Tn need)
    (hmem : HostMem X A μ) (L : AEMarksLay X A fl)
    (ht : t < X.m) {σ : State} (hσ : AEInv lim d X U A fl need μ t σ) :
    Ends lim (P₀ ++ R) d (aeRound pS pWriteX pWriteY pScanPairs) σ (tAECalls Tn X t + 45)
      (AEInv lim d X U A fl need μ (t + 1)) := by
  obtain ⟨len, rho, lo, w, res, μ', rfl, S⟩ := hσ
  unfold aeRound
  -- the parameters of the instance
  light_piece (aeParams_spec S ht len rho lo w res) with _ rfl
  -- the four calls
  light_piece (aeCalls_spec C hmem L S ht _ res) with _ ⟨res', μ'', rfl, S'⟩
  -- the counters
  light_piece (aeNext_spec S' ht _ _ _ _ res') with _ rfl
  exact ⟨_, _, _, _, _, μ'', rfl, S'⟩

/-- **aeLoop** writes the marks of all pairs: below x the final memory is the first one with the
marks after all instances.  The marks start at 0. -/
theorem aeLoop_spec (C : AEHostCtx P₀ R pS pWriteX pWriteY pScanPairs pScan Tn need)
    (hok : HostOk X U) (hmem : HostMem X A μ) (hlay : HostLay X A)
    (hlim : HostLim lim d X U A need) (L : AEMarksLay X A fl)
    (hzero : ∀ q < X.n * X.n, μ (fl + q) = 0) :
    Ends lim (P₀ ++ R) d (aeLoopBody pS pWriteX pWriteY pScanPairs)
      ⟨frame (aeLoopArgs X A fl), μ⟩ (tAELoop Tn X) fun σ' =>
      Kept (aeBase X fl μ X.m) σ'.mem A.x := by
  have hw := hlim.space
  have hT : ∑ t ∈ Finset.range X.m, (4 + (tAECalls Tn X t + 45))
      ≤ ∑ t ∈ Finset.range X.m, (tWrites X.n X.D (X.len t) + Tn [X.n, X.D, X.w t] +
        tScanPairsAE (X.w t) (X.len t) (X.aeExecs t)) :=
    Finset.sum_le_sum fun t _ => by simp [tAECalls, tWrites]; omega
  have hbase : aeBase X fl μ 0 = μ := withMarks_self fun q hq => by
    rw [hzero q hq]
    rfl
  unfold aeLoopBody tAELoop aeLoopArgs
  -- t := 0; ch := 0; c0 := 0
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- while t < m
  refine Ends.next _ (Ends.while (AEInv lim d X U A fl need μ) X.m (fun t => tAECalls Tn X t + 45)
    ?start ?round ?done) (by simp only [Cond.cost, Expr.cost, Nat.reduceAdd]; omega)
  case start =>
    refine ⟨0, 0, 0, 0, 0, μ, ?_, ⟨hok, by rw [hbase]; exact hmem, hlay, hlim, fun a _ => by rw [hbase]⟩⟩
    rw [aeState, ← frame_append_zeros _ 5]
    simp [HostData.c0]
  case round =>
    intro t σ ht hσ
    obtain ⟨len, rho, lo, w, res, μ', rfl, -⟩ := id hσ
    exact ⟨⟨trivial, trivial⟩, by simpa using ht, aeRound_spec C hmem L ht hσ⟩
  case done =>
    rintro _ ⟨len, rho, lo, w, res, μ', rfl, S⟩
    exact ⟨⟨trivial, trivial⟩, by simp, Ends.setTo 0 S.kept
      (by simp; omega) (hT := by simp only [Cond.cost, Expr.cost, Nat.reduceAdd]; omega)⟩

end Light.Sec3

end
end

section

/-!
# The number of instances of the host of Theorem 17

Proof of Theorem 17: "There are at most 2√D h ≤ 2√D(ng/s + 1) ≤ 4ng instances", where `s = ⌊√D⌋` and
`h` is the number of pieces.  The host's table of chunks has as many entries as the paper's count of
the chunks (`length_chunkTab_eq_totalChunks`), and its number of pieces is the paper's
(`numPiecesNat_eq`), so the bound of `TriangleInstance.card_instanceIndices_le` applies.
-/

public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-- Proof of Theorem 17: "There are at most 2√D h ≤ 2√D(ng/s + 1) ≤ 4ng instances".  Here `m` is the
number of instances of the host. -/
theorem HostData.m_le {n D g p : ℕ} {AB BC AC : List ℤ} (h : BigCase n D g)
    (hp : p ∈ primesInRange D) :
    (⟨n, D, p, pieceSizeNat D g, queryCapNat n D, AB, BC, AC⟩ : HostData).m ≤ 4 * n * g := by
  obtain ⟨hD, hDn, hg, -⟩ := h
  have hD1 : 1 ≤ D := by omega
  have hcap : 1 ≤ queryCapNat n D := by rw [queryCapNat_eq n hD1]; exact one_le_queryCap hD1 hDn
  -- The host's numbers of pieces and of chunks are the paper's.
  have hpieces :
      (⟨n, D, p, pieceSizeNat D g, queryCapNat n D, AB, BC, AC⟩ : HostData).h = numPieces n D g :=
    numPiecesNat_eq n D hg (pieceSize_pos hD hg)
  have hchunks : (⟨n, D, p, pieceSizeNat D g, queryCapNat n D, AB, BC, AC⟩ : HostData).chunkCount
      = (triOf n AB BC AC).totalChunks D p :=
    length_chunkTab_eq_totalChunks n AB BC AC (mem_primesInRange.mp hp).1.ne_zero hD1 hcap
  have hcard : (((triOf n AB BC AC).instanceIndices D g p).card : ℝ) ≤ ((4 * n * g : ℕ) : ℝ) := by
    push_cast
    exact (triOf n AB BC AC).card_instanceIndices_le hD hDn hg hp
  rw [HostData.m, hpieces, hchunks, Nat.mul_comm, ← TriangleInstance.card_instanceIndices]
  exact_mod_cast hcard

end Light.Sec3

end
end

section

/-!
# Vectors: sums, differences, and the product in ℤ[x]/(x^p - 1)

The proof of Theorem 17 computes with matrices over the ring ℤ[x]/(x^p - 1); an element of the ring
is a vector of p integers, and a ring operation takes "O(p²) word operations".

* vlin(dst, a, b, n, s): dst[i] := a[i] + s b[i] for i < n, with s = 1 or s = -1; dst may be the
  segment a itself (accumulation).  It is one pass (`vlin_spec`), and what it writes is `vadd` or
  `vsub` (`vlinList_one`, `vlinList_neg_one`).
* cconv(dst, a, b, p): dst := the cyclic convolution of a and b.  The inner loop adds up the p terms
  of one entry (`cconvEntry_spec`), the outer loop stores the p entries (`cconv_spec`).  The partial
  sums stay below p α β if the entries of a and b are bounded by α and β (`abs_convPartialSum_le`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## Sums and differences -/

namespace Vlin

/-- The local variables of vlin: the arguments dst, a, b, n, s, and the counter. -/
abbrev Dst : ℕ := 0
@[inherit_doc Dst] abbrev ArgA : ℕ := 1
@[inherit_doc Dst] abbrev ArgB : ℕ := 2
@[inherit_doc Dst] abbrev Len : ℕ := 3
@[inherit_doc Dst] abbrev Sign : ℕ := 4
@[inherit_doc Dst] abbrev Idx : ℕ := 5

end Vlin

open Vlin in
/-- vlin(dst, a, b, n, s): for i < n: dst[i] := a[i] + s b[i]. -/
def vlinBody : Stmt :=
  pass Idx (v Len) (v Dst) (M (v ArgA +' v Idx) +' v Sign *' M (v ArgB +' v Idx))

/-- The list that vlin writes. -/
def vlinList (s : ℤ) (A B : List ℤ) : List ℤ := List.zipWith (fun x y => x + s * y) A B

/-- With s = 1 it is the sum. -/
theorem vlinList_one (A B : List ℤ) : vlinList 1 A B = vadd A B := by
  simp [vlinList, vadd]

/-- With s = -1 it is the difference. -/
theorem vlinList_neg_one (A B : List ℤ) : vlinList (-1) A B = vsub A B := by
  unfold vlinList vsub
  congr 1
  funext x y
  ring

/-- Entry j of that list. -/
def vlinAt (s : ℤ) (A B : List ℤ) (j : ℕ) : ℤ := A.getD j 0 + s * B.getD j 0

/-- What vlin assumes: the lists A and B of n numbers of absolute value at most V stand at a and b;
the n cells at dst lie in the memory, do not meet b, and are the cells at a or do not meet them. -/
structure VlinPre (lim : Limits) (μ : ℕ → ℤ) (dst a b n : ℕ) (s V : ℤ) (A B : List ℤ) : Prop where
  opA : ArrayAt μ a A n V lim.space
  opB : ArrayAt μ b B n V lim.space
  sign : |s| ≤ 1
  word : 2 * V ≤ lim.word := by light_arith
  space : dst + n ≤ lim.space := by light_arith
  apartA : dst = a ∨ dst + n ≤ a ∨ a + n ≤ dst := by light_arith
  apartB : dst + n ≤ b ∨ b + n ≤ dst := by light_arith

open Vlin in
/-- **vlin** writes a + s b to dst and changes nothing else, in at most 23 n + 6 steps. -/
theorem vlin_spec {μ : ℕ → ℤ} {dst a b n : ℕ} {s V : ℤ} {A B : List ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (pre : VlinPre lim μ dst a b n s V A B) :
    Ends lim P d vlinBody ⟨frame [dst, a, b, n, s], μ⟩ (23 * n + 6) fun σ' =>
      Seg σ'.mem dst (vlinList s A B) ∧ SameOutside μ σ'.mem dst n := by
  light_facts pre pre.opA pre.opB
  refine Ends.pass (x := Len) (y := Dst) (dst := dst) (n := n) (vlinAt s A B) ?round ?done hw
    pre.space rfl rfl
  case round =>
    intro j hj
    -- The two cells that round j reads have not been written yet.
    have hreadA : wrote μ dst (vlinAt s A B) j (a + j) = A.getD j 0 :=
      (wrote_rest (by omega)).trans (pre.opA.read hj)
    have hreadB : wrote μ dst (vlinAt s A B) j (b + j) = B.getD j 0 :=
      (wrote_rest (by omega)).trans (pre.opB.read hj)
    have hx : |A.getD j 0| ≤ V := pre.opA.read hj ▸ pre.opA.abs_read_le hj
    have hy : |B.getD j 0| ≤ V := pre.opB.read hj ▸ pre.opB.abs_read_le hj
    have hsy : |s * B.getD j 0| ≤ V := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) pre.sign).trans hy
    rw [abs_le] at hx hsy
    rw [vlinAt]
    generalize A.getD j 0 = x at hreadA hx
    generalize B.getD j 0 = y at hreadB hsy
    simp [Limits.Addr, abs_le, hreadA, hreadB, -abs_mul]
    omega
  case done =>
    refine ⟨fun i hi => ?_, sameOutside_wrote (j := n) le_rfl⟩
    have hi' : i < n := by
      simp only [vlinList, List.length_zipWith] at hi
      omega
    change wrote μ dst (vlinAt s A B) n (dst + i) = _
    simp only [vlinList, List.getElem_zipWith]
    rw [wrote_done hi', vlinAt, List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ (by omega)]

/-- **vlin** as a procedure. -/
theorem vlin_meets {μ : ℕ → ℤ} {pVlin dst a b n : ℕ} {s V : ℤ} {A B : List ℤ}
    (hP : P[pVlin]? = some vlinBody) (hw : (lim.space : ℤ) ≤ lim.word)
    (pre : VlinPre lim μ dst a b n s V A B) :
    Meets lim P pVlin d [dst, a, b, n, s] μ (23 * n + 6) fun _ μ' =>
      Seg μ' dst (vlinList s A B) ∧ SameOutside μ μ' dst n :=
  Meets.of_body hP (vlin_spec hw pre)

/-! ## The product -/

/-- A term of the convolution. -/
def convTerm (p : ℕ) (A B : List ℤ) (r i : ℕ) : ℤ :=
  A.getD i 0 * B.getD (if i ≤ r then r - i else r + p - i) 0

/-- The sum of the first j terms of entry r of the convolution. -/
def convPartialSum (p : ℕ) (A B : List ℤ) (r j : ℕ) : ℤ :=
    ((List.range j).map (convTerm p A B r)).sum

/-- One more term. -/
theorem convPartialSum_succ (p : ℕ) (A B : List ℤ) (r j : ℕ) :
    convPartialSum p A B r (j + 1) = convPartialSum p A B r j + convTerm p A B r j :=
  List.sum_range_succ _ _

/-- The convolution is the list of these sums. -/
theorem cconv_eq_map_convPartialSum (p : ℕ) (A B : List ℤ) :
    cconv p A B = (List.range p).map fun r => convPartialSum p A B r p := rfl

section bounds

variable {p : ℕ} {A B : List ℤ} {α β : ℤ}

/-- A term is at most α β in absolute value. -/
theorem abs_convTerm_le (leA : AbsLe A α) (leB : AbsLe B β) (hα : 0 ≤ α) (hβ : 0 ≤ β) (r i : ℕ) :
    |convTerm p A B r i| ≤ α * β := by
  rw [convTerm, abs_mul]
  exact mul_le_mul (AbsLe.abs_getD_le hα leA _) (AbsLe.abs_getD_le hβ leB _) (abs_nonneg _) hα

/-- A sum of j terms is at most j α β in absolute value. -/
theorem abs_convPartialSum_le (leA : AbsLe A α) (leB : AbsLe B β) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (r j : ℕ) :
    |convPartialSum p A B r j| ≤ j * (α * β) := by
  simpa [convPartialSum] using List.abs_sum_map_le (List.range j) (convTerm p A B r)
    fun i _ => abs_convTerm_le leA leB hα hβ r i

end bounds

namespace Cconv

/-- The local variables of cconv: the arguments dst, a, b, p; the number r of the entry; the number
i of the term; the sum (Acc); the index into b. -/
abbrev Dst : ℕ := 0
@[inherit_doc Dst] abbrev ArgA : ℕ := 1
@[inherit_doc Dst] abbrev ArgB : ℕ := 2
@[inherit_doc Dst] abbrev Len : ℕ := 3
@[inherit_doc Dst] abbrev Row : ℕ := 4
@[inherit_doc Dst] abbrev Idx : ℕ := 5
@[inherit_doc Dst] abbrev Acc : ℕ := 6
@[inherit_doc Dst] abbrev Jdx : ℕ := 7

end Cconv

open Cconv in
/-- One term: j := r - i or r + p - i; sum := sum + a[i] b[j]. -/
def cconvTerm : Stmt :=
  .ite (v Idx ≤' v Row) (.set Jdx (v Row -' v Idx)) (.set Jdx (v Row +' v Len -' v Idx)) ;;
  .set Acc (v Acc +' M (v ArgA +' v Idx) *' M (v ArgB +' v Jdx))

open Cconv in
/-- One entry: sum := the entry number r of the convolution. -/
def cconvEntry : Stmt :=
  .set Acc (k 0) ;;
  .for Idx (v Len) cconvTerm

open Cconv in
/-- cconv(dst, a, b, p): for r < p: dst[r] := the entry number r. -/
def cconvBody : Stmt :=
  .for Row (v Len) (cconvEntry ;; .store (v Dst +' v Row) (v Acc))

/-- What the inner loop of cconv assumes: the lists A and B of p numbers, bounded by α and β, stand
at a and b, and p α β fits in a word. -/
structure CconvPre (lim : Limits) (μ : ℕ → ℤ) (a b p : ℕ) (α β : ℤ) (A B : List ℤ) : Prop where
  opA : ArrayAt μ a A p α lim.space
  opB : ArrayAt μ b B p β lim.space
  word : p * (α * β) ≤ lim.word
  nonnegA : 0 ≤ α := by light_arith
  nonnegB : 0 ≤ β := by light_arith
  room : 2 * p < lim.space := by light_arith

section cconv

variable {μ : ℕ → ℤ} {dst a b p r : ℕ} {α β : ℤ} {A B : List ℤ}

open Cconv in
/-- **One term of cconv.** -/
theorem cconvTerm_spec (hw : (lim.space : ℤ) ≤ lim.word) (pre : CconvPre lim μ a b p α β A B)
    (hr : r < p) {i : ℕ} (hi : i < p) (t : ℤ) :
    Ends lim P d cconvTerm ⟨frame [dst, a, b, p, r, i, convPartialSum p A B r i, t], μ⟩ 24 fun σ' =>
      ∃ t', σ' = ⟨frame [dst, a, b, p, r, i, convPartialSum p A B r (i + 1), t'], μ⟩ := by
  obtain ⟨opA, opB, hword, hα, hβ, room⟩ := pre
  light_facts opA opB
  have hreadA : μ (a + i) = A.getD i 0 := opA.read hi
  have hterm := abs_le.1 (abs_convTerm_le (p := p) opA.bound opB.bound hα hβ r i)
  have hsum := abs_le.1 (abs_convPartialSum_le (p := p) opA.bound opB.bound hα hβ r (i + 1))
  have hfits : ((i + 1 : ℕ) : ℤ) * (α * β) ≤ lim.word :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (mul_nonneg hα hβ)).trans hword
  have hone : α * β ≤ ((i + 1 : ℕ) : ℤ) * (α * β) :=
    le_mul_of_one_le_left (mul_nonneg hα hβ) (by push_cast; omega)
  rw [convPartialSum_succ] at hsum ⊢
  -- sum := sum + a[i] b[j], once j is the index of the term
  have add : ∀ j : ℕ, j < p → convTerm p A B r i = A.getD i 0 * B.getD j 0 →
      Ends lim P d (.set Acc (v Acc +' M (v ArgA +' v Idx) *' M (v ArgB +' v Jdx)))
        ⟨frame [dst, a, b, p, r, i, convPartialSum p A B r i, j], μ⟩ 12 fun σ' => ∃ t',
          σ' = ⟨frame [dst, a, b, p, r, i, convPartialSum p A B r i + convTerm p A B r i, t'],
            μ⟩ := by
    intro j hj hc
    have hreadB : μ (b + j) = B.getD j 0 := opB.read hj
    rw [hc] at hterm hsum ⊢
    generalize A.getD i 0 = x at hreadA hterm hsum
    generalize B.getD j 0 = y at hreadB hterm hsum
    exact Ends.setTo _ ⟨j, rfl⟩ (by light_side [hreadA, hreadB])
  -- if i ≤ r then j := r - i else j := r + p - i
  refine Ends.next 12 (Ends.iteLast (fun hc => ?_) fun hc => ?_)
  · have hir : i ≤ r := by simpa using hc
    exact Ends.setTo (r - i : ℕ) (add _ (by omega) (by rw [convTerm, if_pos hir]))
  · have hir : ¬ i ≤ r := by simpa using hc
    exact Ends.setTo (r + p - i : ℕ) (add _ (by omega) (by rw [convTerm, if_neg hir]))

open Cconv in
/-- **One entry of cconv**, in at most 32 p + 8 steps. -/
theorem cconvEntry_spec (hw : (lim.space : ℤ) ≤ lim.word) (pre : CconvPre lim μ a b p α β A B)
    (hr : r < p) (i₀ s₀ t₀ : ℤ) :
    Ends lim P d cconvEntry ⟨frame [dst, a, b, p, r, i₀, s₀, t₀], μ⟩ (32 * p + 8) fun σ' =>
      ∃ t, σ' = ⟨frame [dst, a, b, p, r, p, convPartialSum p A B r p, t], μ⟩ := by
  have room := pre.room
  -- sum := 0
  light_set 0
  -- for i < p: one term
  refine Ends.for (fun i σ => ∃ t, σ = ⟨frame [dst, a, b, p, r, i, convPartialSum p A B r i, t], μ⟩)
      p 24
    ⟨t₀, by simp [update_frame_setLocal, convPartialSum]⟩ ?round ?done ?bound
  case bound =>
    rintro i _ - - ⟨t, rfl⟩
    simp
  case round =>
    rintro i _ hi - ⟨t, rfl⟩
    refine (cconvTerm_spec hw pre hr hi t).mono le_rfl ?_
    rintro _ ⟨t', rfl⟩
    exact ⟨by simp, t', by simp [update_frame_setLocal]⟩
  case done => exact fun _ _ h => h

open Cconv in
/-- The state of cconv before round r: the first r entries are written, and no cell outside dst has
changed. -/
def CconvInv (μ : ℕ → ℤ) (dst a b p : ℕ) (A B : List ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ (i s t : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [dst, a, b, p, r, i, s, t], μ'⟩ ∧
    (∀ e < r, μ' (dst + e) = convPartialSum p A B e p) ∧ SameOutside μ μ' dst p

open Cconv in
/-- **cconv** writes the cyclic convolution to dst and changes nothing else, in at most
32 p² + 21 p + 6 steps. -/
theorem cconv_spec (hw : (lim.space : ℤ) ≤ lim.word) (pre : CconvPre lim μ a b p α β A B)
    (spaceDst : dst + p ≤ lim.space) (apartA : dst + p ≤ a ∨ a + p ≤ dst)
    (apartB : dst + p ≤ b ∨ b + p ≤ dst) :
    Ends lim P d cconvBody ⟨frame [dst, a, b, p], μ⟩ (32 * p * p + 21 * p + 6) fun σ' =>
      Seg σ'.mem dst (cconv p A B) ∧ SameOutside μ σ'.mem dst p := by
  have room := pre.room
  -- for r < p
  refine Ends.for (CconvInv μ dst a b p A B) p (32 * p + 13) ?start ?round ?done ?bound
  case start =>
    exact ⟨0, 0, 0, μ, congrArg (fun loc => (⟨loc, μ⟩ : State))
      ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 3).symm),
      fun e he => absurd he (by omega), .refl⟩
  case bound =>
    rintro r _ - - ⟨i, s, t, μ', rfl, -, -⟩
    simp
  case round =>
    rintro r _ hr - ⟨i, s, t, μ', rfl, filled, rest⟩
    have pre' : CconvPre lim μ' a b p α β A B :=
      { pre with
        opA := pre.opA.keep, opB := pre.opB.keep }
    -- sum := the entry number r
    light_piece (cconvEntry_spec hw pre' hr i s t) with _ ⟨t', rfl⟩
    -- dst[r] := sum
    light_store (dst + r) (convPartialSum p A B r p)
    refine ⟨by simp, p, convPartialSum p A B r p, t',
      Function.update μ' (dst + r) (convPartialSum p A B r p), by simp [update_frame_setLocal],
      fun e he => ?_, rest.update ⟨by omega, by omega⟩ _⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 he with he | rfl
    · exact (Function.update_of_ne (by omega) _ _).trans (filled e he)
    · exact Function.update_self ..
  case done =>
    rintro _ - ⟨i, s, t, μ', rfl, filled, rest⟩
    refine ⟨fun e he => ?_, rest⟩
    have he' : e < p := by simpa [cconv_eq_map_convPartialSum] using he
    simpa [cconv_eq_map_convPartialSum] using filled e he'

/-- **cconv** as a procedure. -/
theorem cconv_meets {pCconv : ℕ} (hP : P[pCconv]? = some cconvBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (pre : CconvPre lim μ a b p α β A B)
    (spaceDst : dst + p ≤ lim.space := by light_arith)
    (apartA : dst + p ≤ a ∨ a + p ≤ dst := by light_arith)
    (apartB : dst + p ≤ b ∨ b + p ≤ dst := by light_arith) :
    Meets lim P pCconv d [dst, a, b, p] μ (32 * p * p + 21 * p + 6) fun _ μ' =>
      Seg μ' dst (cconv p A B) ∧ SameOutside μ μ' dst p :=
  Meets.of_body hP (cconv_spec hw pre spaceDst apartA apartB)

end cconv

end Light.Sec3

end
end

section

/-!
# Strassen's algorithm in seven uniform phases: the pure side

An entry of a matrix is a vector of `p` numbers, an element of the ring ℤ[x]/(x^p - 1), whose
product is `cconv p`; `vlinList s A B` is the list `A + s B`, which the routine vlin writes.  The
routine for Strassen's algorithm clears the four quarters of the result and then runs seven
phases.  A phase forms `S = A₁ + s_A A₂`, `T = B₁ + s_B B₂`, `M = S · T` (recursively) and adds
`s₁ M` and `s₂ M` to two quarters of the result; the signs are 1, -1 or 0.  This file has the facts
about lists that the proof about the routine uses:

* lengths (`length_vlinList`, `length_quarter`, `length_strassenList`);
* magnitudes: for operands bounded by `α` and `β`, all numbers that are formed at level `j` are
  bounded by `strassenBound p j α β = 16^j p α β` (`absLe_strassenList`);
* the seven phases give `strassenList` (`strassenList_succ_eq_phases`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-- The list that vlin writes is as long as its operands. -/
theorem length_vlinList (s : ℤ) {A B : List ℤ} {n : ℕ} (hA : A.length = n) (hB : B.length = n) :
    (vlinList s A B).length = n := by
  simp [vlinList, hA, hB]

/-- With the sign 0 the first operand is kept. -/
theorem vlinList_zero {A B : List ℤ} (h : A.length = B.length) : vlinList 0 A B = A := by
  apply List.ext_getElem
  · simp [vlinList, h]
  · intro i h1 h2
    simp [vlinList]

/-- With the sign 0 and twice the same operand, the operand is kept. -/
theorem vlinList_zero_self (A : List ℤ) : vlinList 0 A A = A := vlinList_zero rfl

/-- Adding a list to zeros gives the list. -/
theorem vlinList_zeros_left {q : ℕ} {B : List ℤ} (h : B.length = q) :
    vlinList 1 (zeros q) B = B := by
  apply List.ext_getElem
  · simp [vlinList, zeros, h]
  · intro i h1 h2
    simp [vlinList, zeros]

/-- The bounds of the two operands add up. -/
theorem _root_.ThreeSumApsp.AbsLe.vlinList {s a b : ℤ} {A B : List ℤ} (hA : AbsLe A a)
    (hB : AbsLe B b)
    (hs : |s| ≤ 1) : AbsLe (vlinList s A B) (a + b) := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hiA : i < A.length := by simp only [Sec3.vlinList, List.length_zipWith] at hi; omega
  have hiB : i < B.length := by simp only [Sec3.vlinList, List.length_zipWith] at hi; omega
  simp only [Sec3.vlinList, List.getElem_zipWith]
  have hsy : |s * B[i]| ≤ b := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans (hB.getElem hiB)
  exact le_trans (abs_add_le _ _) (add_le_add (hA.getElem hiA) hsy)

/-- A larger bound. -/
theorem _root_.ThreeSumApsp.AbsLe.trans_le {l : List ℤ} {a b : ℤ} (h : AbsLe l a) (hab : a ≤ b) :
    AbsLe l b := fun x hx => (h x hx).trans hab

/-- Zeros are bounded by 0. -/
theorem absLe_zeros (q : ℕ) : AbsLe (zeros q) 0 := by
  intro x hx
  simp only [zeros, List.mem_replicate] at hx
  simp [hx.2]

/-- A quarter of a list of 4 q numbers has q numbers. -/
theorem length_quarter {q t : ℕ} {l : List ℤ} (h : l.length = 4 * q) (ht : t < 4) :
    (quarter q t l).length = q := by
  have h1 : (t + 1) * q ≤ 4 * q := Nat.mul_le_mul_right q (by omega)
  have h2 : (t + 1) * q = t * q + q := by ring
  rw [quarter, List.length_take, List.length_drop, h]
  omega

/-- A bound for a list is a bound for its quarters. -/
theorem _root_.ThreeSumApsp.AbsLe.quarter {q t : ℕ} {l : List ℤ} {a : ℤ} (h : AbsLe l a) :
    AbsLe (quarter q t l) a :=
  fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

/-- A quarter of a segment is a segment. -/
theorem _root_.Light.Seg.quarter {μ : ℕ → ℤ} {a q t : ℕ} {l : List ℤ} (h : Seg μ a l) :
    Seg μ (a + t * q) (quarter q t l) :=
  (h.drop (t * q)).take q

/-- A quarter of an array of 4 q numbers is an array of q numbers. -/
theorem _root_.Light.ArrayAt.quarter {μ : ℕ → ℤ} {a q t top : ℕ} {l : List ℤ} {U : ℤ}
    (h : ArrayAt μ a l (4 * q) U top) (ht : t < 4) :
    ArrayAt μ (a + t * q) (quarter q t l) q U top :=
  h.drop_take (Nat.mul_add_le_mul ht le_rfl)

/-- The list A + s B, once it stands at dst, is an array, and the bounds of A and B add up. -/
theorem _root_.Light.ArrayAt.vlinList {μ μ' : ℕ → ℤ} {a dst n top top' : ℕ} {A B : List ℤ}
    {s U V W : ℤ} (hA : ArrayAt μ a A n U top) (lenB : B.length = n) (leB : AbsLe B V)
    (hs : |s| ≤ 1) (seg : Seg μ' dst (vlinList s A B)) (hW : U + V ≤ W := by light_arith)
    (below : dst + n ≤ top' := by light_arith) : ArrayAt μ' dst (vlinList s A B) n W top' :=
  { len := length_vlinList s hA.len lenB, seg, bound := (hA.bound.vlinList leB hs).trans_le hW
    below }

/-- A product in the ring has p numbers. -/
theorem length_cconv (p : ℕ) (A B : List ℤ) : (cconv p A B).length = p := by simp [cconv]

/-- The product of two matrices of 4^j vectors has 4^j vectors. -/
theorem length_strassenList (p : ℕ) :
    ∀ (j : ℕ) (A B : List ℤ), A.length = 4 ^ j * p → B.length = 4 ^ j * p →
      (strassenList p j A B).length = 4 ^ j * p
  | 0, A, B, _, _ => by simp [strassenList, length_cconv]
  | j + 1, A, B, hA, hB => by
    have hA' : A.length = 4 * (4 ^ j * p) := by rw [hA]; ring
    have hB' : B.length = 4 * (4 ^ j * p) := by rw [hB]; ring
    have qa : ∀ t < 4, (quarter (4 ^ j * p) t A).length = 4 ^ j * p :=
      fun t ht => length_quarter hA' ht
    have qb : ∀ t < 4, (quarter (4 ^ j * p) t B).length = 4 ^ j * p :=
      fun t ht => length_quarter hB' ht
    have hs : ∀ X Y : List ℤ, X.length = 4 ^ j * p → Y.length = 4 ^ j * p →
        (strassenList p j X Y).length = 4 ^ j * p := length_strassenList p j
    have ha : ∀ X Y : List ℤ, X.length = 4 ^ j * p → Y.length = 4 ^ j * p →
        (vadd X Y).length = 4 ^ j * p :=
      fun X Y hX hY => by simp [vadd, hX, hY]
    have hb : ∀ X Y : List ℤ, X.length = 4 ^ j * p → Y.length = 4 ^ j * p →
        (vsub X Y).length = 4 ^ j * p :=
      fun X Y hX hY => by simp [vsub, hX, hY]
    simp only [strassenList, List.length_append]
    rw [ha, ha, ha, ha]
    · ring
    all_goals
      repeat' first
        | apply ha | apply hb | apply hs | exact qa _ (by omega) | exact qb _ (by omega)

/-- The product of a phase. -/
def phaseM (p j : ℕ) (sA : ℤ) (A1 A2 : List ℤ) (sB : ℤ) (B1 B2 : List ℤ) : List ℤ :=
  strassenList p j (vlinList sA A1 A2) (vlinList sB B1 B2)

/-- The bound on all the numbers that the routine forms at level `j`, for operands bounded by `α`
and `β`. -/
def strassenBound (p j : ℕ) (α β : ℤ) : ℤ := 16 ^ j * (p * α * β)

/-- The bound is not negative. -/
theorem strassenBound_nonneg {p j : ℕ} {α β : ℤ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    0 ≤ strassenBound p j α β := by
  unfold strassenBound
  positivity

/-- The bound of level j + 1 in terms of the bound of level j, for operands that are sums of two. -/
theorem strassenBound_succ (p j : ℕ) (α β : ℤ) :
    strassenBound p (j + 1) α β = 4 * strassenBound p j (2 * α) (2 * β) := by
  unfold strassenBound
  ring

/-- The bound on the entries of the product of two matrices of zeros and ones. -/
theorem strassenBound_one_one (p K : ℕ) : strassenBound p K 1 1 = ((16 ^ K * p : ℕ) : ℤ) := by
  unfold strassenBound
  push_cast
  ring

/-- The bound is at least the bound α for the first operand. -/
theorem le_strassenBound_left {p j : ℕ} {α β : ℤ} (hp : 1 ≤ p) (hα : 1 ≤ α) (hβ : 1 ≤ β) :
    α ≤ strassenBound p j α β := by
  have hpow : (1 : ℤ) ≤ 16 ^ j := one_le_pow₀ (by norm_num)
  have hpZ : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hα0 : 0 ≤ α := by omega
  calc α = 1 * (1 * α * 1) := by ring
    _ ≤ 16 ^ j * (p * α * β) := by gcongr

/-- The bound is at least the bound β for the second operand. -/
theorem le_strassenBound_right {p j : ℕ} {α β : ℤ} (hp : 1 ≤ p) (hα : 1 ≤ α) (hβ : 1 ≤ β) :
    β ≤ strassenBound p j α β := by
  have hpow : (1 : ℤ) ≤ 16 ^ j := one_le_pow₀ (by norm_num)
  have hpZ : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hβ0 : 0 ≤ β := by omega
  calc β = 1 * (1 * 1 * β) := by ring
    _ ≤ 16 ^ j * (p * α * β) := by gcongr

/-- A product in the ring is bounded by p α β. -/
theorem absLe_cconv {p : ℕ} {A B : List ℤ} {α β : ℤ} (leA : AbsLe A α) (leB : AbsLe B β)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) : AbsLe (cconv p A B) (p * α * β) := by
  intro x hx
  rw [cconv_eq_map_convPartialSum] at hx
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hx
  have := abs_convPartialSum_le (p := p) leA leB hα hβ r p
  rwa [← mul_assoc] at this

/-- The entries of a sum. -/
theorem _root_.ThreeSumApsp.AbsLe.vadd {X Y : List ℤ} {x y : ℤ} (hX : AbsLe X x) (hY : AbsLe Y y) :
    AbsLe (vadd X Y) (x + y) := by
  rw [← vlinList_one]
  exact hX.vlinList hY (by simp)

/-- The entries of a difference. -/
theorem _root_.ThreeSumApsp.AbsLe.vsub {X Y : List ℤ} {x y : ℤ} (hX : AbsLe X x) (hY : AbsLe Y y) :
    AbsLe (vsub X Y) (x + y) := by
  rw [← vlinList_neg_one]
  exact hX.vlinList hY (by simp)

/-- The entries of a sum of two lists with the same bound. -/
theorem _root_.ThreeSumApsp.AbsLe.vadd_self {X Y : List ℤ} {c : ℤ} (hX : AbsLe X c)
    (hY : AbsLe Y c) :
    AbsLe (vadd X Y) (2 * c) :=
  (hX.vadd hY).trans_le (by omega)

/-- The entries of a difference of two lists with the same bound. -/
theorem _root_.ThreeSumApsp.AbsLe.vsub_self {X Y : List ℤ} {c : ℤ} (hX : AbsLe X c)
    (hY : AbsLe Y c) :
    AbsLe (vsub X Y) (2 * c) :=
  (hX.vsub hY).trans_le (by omega)

/-- The entries of the result of the routine, and of the products of its phases, are bounded. -/
theorem absLe_strassenList (p : ℕ) :
    ∀ (j : ℕ) (A B : List ℤ) (α β : ℤ), AbsLe A α → AbsLe B β → 0 ≤ α → 0 ≤ β →
      AbsLe (strassenList p j A B) (strassenBound p j α β)
  | 0, A, B, α, β, leA, leB, hα, hβ => by
    simpa [strassenList, strassenBound] using absLe_cconv (p := p) leA leB hα hβ
  | j + 1, A, B, α, β, leA, leB, hα, hβ => by
    have ih : ∀ X Y : List ℤ, AbsLe X (2 * α) → AbsLe Y (2 * β) →
        AbsLe (strassenList p j X Y) (strassenBound p j (2 * α) (2 * β)) := fun X Y hX hY =>
      absLe_strassenList p j X Y _ _ hX hY (by omega) (by omega)
    have qa : ∀ t, AbsLe (quarter (4 ^ j * p) t A) α := fun t => leA.quarter
    have qb : ∀ t, AbsLe (quarter (4 ^ j * p) t B) β := fun t => leB.quarter
    have qa2 : ∀ t, AbsLe (quarter (4 ^ j * p) t A) (2 * α) := fun t => (qa t).trans_le (by omega)
    have qb2 : ∀ t, AbsLe (quarter (4 ^ j * p) t B) (2 * β) := fun t => (qb t).trans_le (by omega)
    -- the seven products of Strassen's algorithm
    have m1 := ih _ _ ((qa 0).vadd_self (qa 3)) ((qb 0).vadd_self (qb 3))
    have m2 := ih _ _ ((qa 2).vadd_self (qa 3)) (qb2 0)
    have m3 := ih _ _ (qa2 0) ((qb 1).vsub_self (qb 3))
    have m4 := ih _ _ (qa2 3) ((qb 2).vsub_self (qb 0))
    have m5 := ih _ _ ((qa 0).vadd_self (qa 1)) (qb2 3)
    have m6 := ih _ _ ((qa 2).vsub_self (qa 0)) ((qb 0).vadd_self (qb 1))
    have m7 := ih _ _ ((qa 1).vsub_self (qa 3)) ((qb 2).vadd_self (qb 3))
    have hR : 0 ≤ strassenBound p j (2 * α) (2 * β) :=
      strassenBound_nonneg (by omega) (by omega)
    rw [strassenBound_succ]
    simp only [strassenList]
    intro x hx
    simp only [List.mem_append] at hx
    -- each quadrant of the result is a sum of at most four of them
    rcases hx with ((hx | hx) | hx) | hx
    · exact (((m1.vadd m4).vsub m5).vadd m7).trans_le (by omega) x hx
    · exact (m3.vadd m5).trans_le (by omega) x hx
    · exact (m2.vadd m4).trans_le (by omega) x hx
    · exact (((m1.vsub m2).vadd m3).vadd m6).trans_le (by omega) x hx

/-- The product of a phase on quarters of the operands has the length of a quarter. -/
theorem length_phaseM_quarter {p j : ℕ} {A B : List ℤ} (hA : A.length = 4 * (4 ^ j * p))
    (hB : B.length = 4 * (4 ^ j * p)) (sA sB : ℤ) {t1 t2 t3 t4 : ℕ}
    (ht : t1 < 4 ∧ t2 < 4 ∧ t3 < 4 ∧ t4 < 4 := by omega) :
    (phaseM p j sA (quarter (4 ^ j * p) t1 A) (quarter (4 ^ j * p) t2 A) sB
      (quarter (4 ^ j * p) t3 B) (quarter (4 ^ j * p) t4 B)).length = 4 ^ j * p := by
  obtain ⟨h1, h2, h3, h4⟩ := ht
  exact length_strassenList p j _ _
    (length_vlinList _ (length_quarter hA h1) (length_quarter hA h2))
    (length_vlinList _ (length_quarter hB h3) (length_quarter hB h4))

/-- **The seven phases give Strassen's algorithm.** -/
theorem strassenList_succ_eq_phases (p j : ℕ) (A B : List ℤ) (hA : A.length = 4 ^ (j + 1) * p)
    (hB : B.length = 4 ^ (j + 1) * p) :
    let q := 4 ^ j * p
    let a := fun t => quarter q t A
    let b := fun t => quarter q t B
    let m1 := phaseM p j 1 (a 0) (a 3) 1 (b 0) (b 3)
    let m2 := phaseM p j 1 (a 2) (a 3) 0 (b 0) (b 0)
    let m3 := phaseM p j 0 (a 0) (a 0) (-1) (b 1) (b 3)
    let m4 := phaseM p j 0 (a 3) (a 3) (-1) (b 2) (b 0)
    let m5 := phaseM p j 1 (a 0) (a 1) 0 (b 3) (b 3)
    let m6 := phaseM p j (-1) (a 2) (a 0) 1 (b 0) (b 1)
    let m7 := phaseM p j (-1) (a 1) (a 3) 1 (b 2) (b 3)
    strassenList p (j + 1) A B
      = vlinList 1 (vlinList 0 (vlinList (-1) (vlinList 1 (vlinList 1 (zeros q) m1) m4) m5) m6) m7
        ++ vlinList 1 (vlinList 1 (zeros q) m3) m5
        ++ vlinList 1 (vlinList 1 (zeros q) m2) m4
        ++ vlinList 0 (vlinList 1 (vlinList 1 (vlinList (-1) (vlinList 1 (zeros q) m1) m2) m3) m6)
          m7 := by
  intro q a b m1 m2 m3 m4 m5 m6 m7
  have hA' : A.length = 4 * q := by rw [hA]; ring
  have hB' : B.length = 4 * q := by rw [hB]; ring
  have len1 : m1.length = q := length_phaseM_quarter hA' hB' _ _
  have len2 : m2.length = q := length_phaseM_quarter hA' hB' _ _
  have len3 : m3.length = q := length_phaseM_quarter hA' hB' _ _
  have len4 : m4.length = q := length_phaseM_quarter hA' hB' _ _
  have len5 : m5.length = q := length_phaseM_quarter hA' hB' _ _
  have len6 : m6.length = q := length_phaseM_quarter hA' hB' _ _
  have len7 : m7.length = q := length_phaseM_quarter hA' hB' _ _
  rw [vlinList_zeros_left len1, vlinList_zeros_left len3, vlinList_zeros_left len2,
    vlinList_zero (A := vlinList (-1) (vlinList 1 m1 m4) m5) (B := m6)
      (by rw [length_vlinList _ (length_vlinList _ len1 len4) len5, len6]),
    vlinList_zero (A := vlinList 1 (vlinList 1 (vlinList (-1) m1 m2) m3) m6) (B := m7)
      (by rw [length_vlinList _ (length_vlinList _ (length_vlinList _ len1 len2) len3) len6, len7])]
  simp only [m1, m2, m3, m4, m5, m6, m7, phaseM, vlinList_one, vlinList_neg_one, vlinList_zero_self]
  rfl

end Light.Sec3

end
end

section

/-!
# Strassen's algorithm for matrices over ℤ[x]/(x^p - 1) in Z-order

"Computing PQ takes […] O(n^{log₂ 7}) with Strassen's algorithm" (proof of Theorem 17).

strassen(dst, a, b, j, szt, p, scr): dst := a · b for 2^j × 2^j matrices whose entries are vectors
of p numbers, stored in Z-order, so that the four quadrants of a matrix are the four quarters of its
segment.  szt is the address of the table of the sizes 4^i p, and scr is scratch space.

* At level 0 the product is one product in the ring (`strassen_zero`).
* At level j + 1 the routine clears dst and runs seven phases (`strassen_succ`).  phase(a1, a2, sA,
  b1, b2, sB, c1, s1, c2, s2, j, szt, p, scr, q) forms S = a1 + sA a2 and T = b1 + sB b2 in the
  scratch space, M = S · T by a recursive call, and adds s1 M to c1 and s2 M to c2 (`phase_meets`).
* Between two phases the four quarters of dst hold four lists, and the operands and the table are in
  place (`StrInv`); a phase changes two of the lists (`phase_step`).  After the seven phases the
  four lists are the four quadrants of the product (`sevenPhases_spec`).
* `strassen_spec` is the induction on the level: the product stands at dst after at most
  `strSteps p j` steps, and nothing has changed outside dst and `strScr p j` cells of scratch space.
  The recursion `strSteps` is bounded where the running times are added up.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The program -/

/-- The numbers of the procedures that Strassen's algorithm consists of. -/
structure StrNums : Type where
  pVlin : ℕ
  pCconv : ℕ
  pFill : ℕ
  pPhase : ℕ
  pStr : ℕ

namespace Phase

/-- The local variables of phase: the arguments a1, a2, sA, b1, b2, sB, c1, s1, c2, s2, j, szt, p,
scr, q, and a local that takes the results of the calls. -/
abbrev OpA1 : ℕ := 0
@[inherit_doc OpA1] abbrev OpA2 : ℕ := 1
@[inherit_doc OpA1] abbrev SignA : ℕ := 2
@[inherit_doc OpA1] abbrev OpB1 : ℕ := 3
@[inherit_doc OpA1] abbrev OpB2 : ℕ := 4
@[inherit_doc OpA1] abbrev SignB : ℕ := 5
@[inherit_doc OpA1] abbrev Out1 : ℕ := 6
@[inherit_doc OpA1] abbrev Sign1 : ℕ := 7
@[inherit_doc OpA1] abbrev Out2 : ℕ := 8
@[inherit_doc OpA1] abbrev Sign2 : ℕ := 9
@[inherit_doc OpA1] abbrev Level : ℕ := 10
@[inherit_doc OpA1] abbrev Sizes : ℕ := 11
@[inherit_doc OpA1] abbrev Prime : ℕ := 12
@[inherit_doc OpA1] abbrev Scr : ℕ := 13
@[inherit_doc OpA1] abbrev Size : ℕ := 14
@[inherit_doc OpA1] abbrev Res : ℕ := 15

end Phase

open Phase in
/-- The operands of a phase: S := a1 + sA a2 at scr, and T := b1 + sB b2 at scr + q. -/
def phaseOpnds (ν : StrNums) : Stmt :=
  .call ν.pVlin [v Scr, v OpA1, v OpA2, v Size, v SignA] Res ;;
  .call ν.pVlin [v Scr +' v Size, v OpB1, v OpB2, v Size, v SignB] Res

open Phase in
/-- The end of a phase: c1 := c1 + s1 M and c2 := c2 + s2 M, where M stands at scr + 2 q. -/
def phaseAccum (ν : StrNums) : Stmt :=
  .call ν.pVlin [v Out1, v Out1, v Scr +' v Size +' v Size, v Size, v Sign1] Res ;;
  .call ν.pVlin [v Out2, v Out2, v Scr +' v Size +' v Size, v Size, v Sign2] Res

open Phase in
/-- phase(a1, a2, sA, b1, b2, sB, c1, s1, c2, s2, j, szt, p, scr, q): the operands; M := S · T at
scr + 2 q, with the scratch space from scr + 3 q on; the end. -/
def phaseBody (ν : StrNums) : Stmt :=
  phaseOpnds ν ;;
  .call ν.pStr [v Scr +' v Size +' v Size, v Scr, v Scr +' v Size, v Level, v Sizes, v Prime,
    v Scr +' v Size +' v Size +' v Size] Res ;;
  phaseAccum ν

namespace Str

/-- The local variables of strassen: the arguments dst, a, b, j, szt, p, scr; the numbers q, 2q, 3q,
where q is the size of a quarter; j - 1; a local that is not used; a local that takes the results of
the calls. -/
abbrev Dst : ℕ := 0
@[inherit_doc Dst] abbrev ArgA : ℕ := 1
@[inherit_doc Dst] abbrev ArgB : ℕ := 2
@[inherit_doc Dst] abbrev Level : ℕ := 3
@[inherit_doc Dst] abbrev Sizes : ℕ := 4
@[inherit_doc Dst] abbrev Prime : ℕ := 5
@[inherit_doc Dst] abbrev Scr : ℕ := 6
@[inherit_doc Dst] abbrev Size1 : ℕ := 7
@[inherit_doc Dst] abbrev Size2 : ℕ := 8
@[inherit_doc Dst] abbrev Size3 : ℕ := 9
@[inherit_doc Dst] abbrev Below : ℕ := 10
@[inherit_doc Dst] abbrev Res : ℕ := 12

end Str

open Str in
/-- The address of the quarter number t of the segment whose address is in local x. -/
@[simp] def qAddr (x : ℕ) : ℕ → Expr
  | 0 => v x
  | 1 => v x +' v Size1
  | 2 => v x +' v Size2
  | _ => v x +' v Size3

/-- The sign 1. -/
@[simp] def sPos : Expr := k 1

/-- The sign 0. -/
@[simp] def sNil : Expr := k 0

/-- The sign -1. -/
@[simp] def sNeg : Expr := k 0 -' k 1

open Str in
/-- A call of phase from the body of strassen: the operands are the quarters number a1, a2 of a and
b1, b2 of b, and the results go to the quarters number c1, c2 of dst. -/
def phaseCall (ν : StrNums) (a1 a2 : ℕ) (sA : Expr) (b1 b2 : ℕ) (sB : Expr) (c1 : ℕ) (s1 : Expr)
    (c2 : ℕ) (s2 : Expr) : Stmt :=
  .call ν.pPhase [qAddr ArgA a1, qAddr ArgA a2, sA, qAddr ArgB b1, qAddr ArgB b2, sB, qAddr Dst c1,
    s1, qAddr Dst c2, s2, v Below, v Sizes, v Prime, v Scr, v Size1] Res

/-- The seven phases. -/
def sevenPhases (ν : StrNums) : Stmt :=
  phaseCall ν 0 3 sPos 0 3 sPos 0 sPos 3 sPos ;;
  phaseCall ν 2 3 sPos 0 0 sNil 2 sPos 3 sNeg ;;
  phaseCall ν 0 0 sNil 1 3 sNeg 1 sPos 3 sPos ;;
  phaseCall ν 3 3 sNil 2 0 sNeg 0 sPos 2 sPos ;;
  phaseCall ν 0 1 sPos 3 3 sNil 0 sNeg 1 sPos ;;
  phaseCall ν 2 0 sNeg 0 1 sPos 3 sPos 0 sNil ;;
  phaseCall ν 1 3 sNeg 2 3 sPos 0 sPos 3 sNil

open Str in
/-- strassen(dst, a, b, j, szt, p, scr). -/
def strBody (ν : StrNums) : Stmt :=
  .ite (v Level =' k 0)
    (.call ν.pCconv [v Dst, v ArgA, v ArgB, v Prime] Res)
    (.set Below (v Level -' k 1) ;;
     .set Size1 (M (v Sizes +' v Below)) ;;
     .set Size2 (v Size1 +' v Size1) ;;
     .set Size3 (v Size2 +' v Size1) ;;
     .call ν.pFill [v Dst, v Size3 +' v Size1, k 0] Res ;;
     sevenPhases ν)

/-- The procedures of Strassen's algorithm stand in the program at their numbers. -/
structure StrProg (P : Program) (ν : StrNums) : Prop where
  vlin : P[ν.pVlin]? = some vlinBody
  cconv : P[ν.pCconv]? = some cconvBody
  fill : P[ν.pFill]? = some fillBody
  phase : P[ν.pPhase]? = some (phaseBody ν)
  str : P[ν.pStr]? = some (strBody ν)

/-! ## The specification -/

/-- The scratch space of strassen at level j. -/
def strScr (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 3 * (4 ^ j * p) + strScr p j

/-- The steps of strassen at level j.  At level j + 1, with q = 4^j p: seven phases, each with a
recursive call and 92 q further steps, and the clearing of 4 q cells in 13 steps each, so that
696 = 7 · 92 + 4 · 13; the 900 covers the steps that do not depend on q. -/
def strSteps (p : ℕ) : ℕ → ℕ
  | 0 => 32 * p * p + 21 * p + 16
  | j + 1 => 7 * strSteps p j + 696 * (4 ^ j * p) + 900

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The arguments of strassen other than the level, with the data behind them: the operands `A` and
`B` have `len` numbers each, bounded by `α` and `β`, and the table of sizes reaches level `J`. -/
structure StrArgs : Type where
  (dst a b szt p scr : ℕ)
  (len J : ℕ)
  (A B : List ℤ)
  (α β : ℤ)

/-- The values of the arguments of strassen at level j. -/
abbrev StrArgs.vals (x : StrArgs) (j : ℕ) : List ℤ := [x.dst, x.a, x.b, j, x.szt, x.p, x.scr]

/-- What strassen assumes at level j.  The operands have len = 4^j p numbers each.  They and the
table of sizes lie below dst, and dst lies below the scratch space. -/
structure StrPre (lim : Limits) (μ : ℕ → ℤ) (j : ℕ) (x : StrArgs) : Prop where
  size : x.len = 4 ^ j * x.p
  prime : 1 ≤ x.p
  opA : ArrayAt μ x.a x.A x.len x.α x.dst
  opB : ArrayAt μ x.b x.B x.len x.β x.dst
  table : ListAt μ x.szt (szList x.p x.J) (x.J + 1) x.dst
  oneA : 1 ≤ x.α := by light_arith
  oneB : 1 ≤ x.β := by light_arith
  word : 4 * strassenBound x.p j x.α x.β ≤ lim.word := by light_arith
  level : j ≤ x.J := by light_arith
  dstBelow : x.dst + x.len ≤ x.scr := by light_arith
  space : x.scr + strScr x.p j ≤ lim.space := by light_arith
  room : 8 * x.len < lim.space := by light_arith

/-- What strassen assumes still holds when no cell below dst has changed. -/
theorem StrPre.keep {μ μ' : ℕ → ℤ} {j : ℕ} {x : StrArgs} (pre : StrPre lim μ j x)
    (hs : Kept μ μ' x.dst := by light_keep) : StrPre lim μ' j x :=
  { pre with opA := pre.opA.keep, opB := pre.opB.keep, table := pre.table.keep }

/-- What strassen does at level j, in the program P: it writes the product to dst and changes
nothing else but the scratch space. -/
def StrSpec (lim : Limits) (P : Program) (ν : StrNums) (j : ℕ) : Prop :=
  ∀ (x : StrArgs) (μ : ℕ → ℤ), StrPre lim μ j x → ∀ d, d + 2 * j + 1 ≤ lim.depth →
    Meets lim P ν.pStr d (x.vals j) μ (strSteps x.p j) fun _ μ' =>
      Seg μ' x.dst (strassenList x.p j x.A x.B) ∧ SameOutside2 μ μ' x.dst x.len x.scr (strScr x.p j)

/-! ## A phase -/

/-- The arguments of phase other than the level, with the data behind them: the six lists that stand
at the six addresses, the bounds `α` and `β` on the operands, and the level `J` that the table of
sizes reaches. -/
structure PhaseArgs : Type where
  (a1 a2 : ℕ) (sA : ℤ) (b1 b2 : ℕ) (sB : ℤ) (c1 : ℕ) (s1 : ℤ) (c2 : ℕ) (s2 : ℤ)
  (szt p scr q J : ℕ)
  (A1 A2 B1 B2 C1 C2 : List ℤ)
  (α β : ℤ)

namespace PhaseArgs

variable (x : PhaseArgs) (j : ℕ)

/-- The values of the arguments of phase at level j. -/
abbrev vals : List ℤ :=
  [x.a1, x.a2, x.sA, x.b1, x.b2, x.sB, x.c1, x.s1, x.c2, x.s2, j, x.szt, x.p, x.scr, x.q]

/-- The first operand of the product of the phase, S = A1 + sA A2. -/
abbrev S : List ℤ := vlinList x.sA x.A1 x.A2

/-- The second operand of the product of the phase, T = B1 + sB B2. -/
abbrev T : List ℤ := vlinList x.sB x.B1 x.B2

/-- The product of the phase, M = S · T. -/
abbrev prod : List ℤ := phaseM x.p j x.sA x.A1 x.A2 x.sB x.B1 x.B2

/-- The arguments of the recursive call: S stands at scr, T at scr + q, the product goes to
scr + 2 q, and the scratch space begins at scr + 3 q. -/
@[simp] def inner : StrArgs :=
  { dst := x.scr + x.q + x.q, a := x.scr, b := x.scr + x.q, szt := x.szt, p := x.p
    scr := x.scr + x.q + x.q + x.q, len := x.q, J := x.J, A := x.S, B := x.T
    α := 2 * x.α, β := 2 * x.β }

end PhaseArgs

/-- What a phase assumes at level j + 1.  The six lists have q = 4^j p numbers each.  All of them
and the table of sizes lie below the scratch space, and the two results do not meet. -/
structure PhasePre (lim : Limits) (μ : ℕ → ℤ) (j : ℕ) (x : PhaseArgs) : Prop where
  size : x.q = 4 ^ j * x.p
  prime : 1 ≤ x.p
  opA1 : ArrayAt μ x.a1 x.A1 x.q x.α x.scr
  opA2 : ArrayAt μ x.a2 x.A2 x.q x.α x.scr
  opB1 : ArrayAt μ x.b1 x.B1 x.q x.β x.scr
  opB2 : ArrayAt μ x.b2 x.B2 x.q x.β x.scr
  out1 : ArrayAt μ x.c1 x.C1 x.q (2 * strassenBound x.p (j + 1) x.α x.β) x.scr
  out2 : ArrayAt μ x.c2 x.C2 x.q (2 * strassenBound x.p (j + 1) x.α x.β) x.scr
  table : ListAt μ x.szt (szList x.p x.J) (x.J + 1) x.scr
  signA : |x.sA| ≤ 1
  signB : |x.sB| ≤ 1
  sign1 : |x.s1| ≤ 1
  sign2 : |x.s2| ≤ 1
  oneA : 1 ≤ x.α
  oneB : 1 ≤ x.β
  word : 4 * strassenBound x.p (j + 1) x.α x.β ≤ lim.word
  space : x.scr + strScr x.p (j + 1) ≤ lim.space
  apart : Apart x.c1 x.q x.c2 x.q := by light_arith
  level : j ≤ x.J := by light_arith
  room : 8 * x.q < lim.space := by light_arith

/-- What a phase promises: s1 M has been added to the list at c1 and s2 M to the list at c2, and
nothing else has changed but the scratch space. -/
structure PhasePost (μ : ℕ → ℤ) (j : ℕ) (x : PhaseArgs) (μ' : ℕ → ℤ) : Prop where
  out1 : Seg μ' x.c1 (vlinList x.s1 x.C1 (x.prod j))
  out2 : Seg μ' x.c2 (vlinList x.s2 x.C2 (x.prod j))
  same : SameOutside3 μ μ' x.c1 x.q x.c2 x.q x.scr (strScr x.p (j + 1))

section phase

variable {ν : StrNums} {μ μ' : ℕ → ℤ} {j : ℕ} {x : PhaseArgs}

namespace PhasePre

/-- The product of a phase has q numbers. -/
theorem length_prod (pre : PhasePre lim μ j x) : (x.prod j).length = x.q := by
  have hq := pre.size
  rw [hq]
  exact length_strassenList x.p j _ _ (hq ▸ length_vlinList _ pre.opA1.len pre.opA2.len)
    (hq ▸ length_vlinList _ pre.opB1.len pre.opB2.len)

/-- The bound of level j for operands that are sums of two is not negative. -/
theorem bound_nonneg (pre : PhasePre lim μ j x) :
    0 ≤ strassenBound x.p j (2 * x.α) (2 * x.β) :=
  strassenBound_nonneg (by have := pre.oneA; omega) (by have := pre.oneB; omega)

/-- The product of a phase is bounded by strassenBound p j (2 α) (2 β). -/
theorem absLe_prod (pre : PhasePre lim μ j x) :
    AbsLe (x.prod j) (strassenBound x.p j (2 * x.α) (2 * x.β)) := by
  have hα := pre.oneA
  have hβ := pre.oneB
  exact absLe_strassenList x.p j _ _ (2 * x.α) (2 * x.β)
    ((pre.opA1.bound.vlinList pre.opA2.bound pre.signA).trans_le (by omega))
    ((pre.opB1.bound.vlinList pre.opB2.bound pre.signB).trans_le (by omega)) (by omega) (by omega)

/-- The scratch space of level j + 1: three lists of q numbers, and the scratch space of level j. -/
theorem space_inner (pre : PhasePre lim μ j x) : x.scr + (3 * x.q + strScr x.p j) ≤ lim.space := by
  have := pre.space
  rwa [strScr, ← pre.size] at this

/-- What a phase assumes still holds when no cell below scr has changed. -/
theorem keep (pre : PhasePre lim μ j x) (hs : Kept μ μ' x.scr := by light_keep) :
    PhasePre lim μ' j x :=
  { pre with
    opA1 := pre.opA1.keep, opA2 := pre.opA2.keep, opB1 := pre.opB1.keep, opB2 := pre.opB2.keep
    out1 := pre.out1.keep, out2 := pre.out2.keep, table := pre.table.keep }

/-- What the recursive call of a phase assumes, once the two operands stand in the scratch space. -/
theorem inner (pre : PhasePre lim μ j x) (segS : Seg μ x.scr x.S)
    (segT : Seg μ (x.scr + x.q) x.T) : StrPre lim μ j x.inner := by
  have hB4 := strassenBound_succ x.p j x.α x.β
  have hB0 := pre.bound_nonneg
  have space := pre.space_inner
  light_facts pre
  exact
    { size := pre.size, prime := pre.prime, table := pre.table.mono
      opA := pre.opA1.vlinList pre.opA2.len pre.opA2.bound pre.signA segS
      opB := pre.opB1.vlinList pre.opB2.len pre.opB2.bound pre.signB segT }

end PhasePre

variable (prog : StrProg P ν) (hw : (lim.space : ℤ) ≤ lim.word)
include prog hw

/-- **The operands of a phase.** -/
theorem phaseOpnds_spec (pre : PhasePre lim μ j x) (hd : d < lim.depth) :
    Ends lim P d (phaseOpnds ν) ⟨frame (x.vals j), μ⟩ (46 * x.q + 28) fun σ' =>
      ∃ (r : ℤ) (μ' : ℕ → ℤ), σ' = ⟨frame (x.vals j ++ [r]), μ'⟩ ∧
        Seg μ' x.scr x.S ∧ Seg μ' (x.scr + x.q) x.T ∧ SameOutside μ μ' x.scr (2 * x.q) := by
  have space := pre.space_inner
  have word := pre.word
  have hleα := le_strassenBound_left (j := j + 1) pre.prime pre.oneA pre.oneB
  have hleβ := le_strassenBound_right (j := j + 1) pre.prime pre.oneA pre.oneB
  have lenS := length_vlinList x.sA pre.opA1.len pre.opA2.len
  light_facts pre.opA1 pre.opA2 pre.opB1 pre.opB2
  -- S := a1 + sA a2
  light_call (vlin_meets prog.vlin hw (dst := x.scr) (V := x.α)
    { opA := pre.opA1.mono, opB := pre.opA2.mono, sign := pre.signA }) with _ μ₁ ⟨segS, rest₁⟩
  -- T := b1 + sB b2
  light_call (vlin_meets prog.vlin hw (dst := x.scr + x.q) (V := x.β)
    { opA := pre.opB1.keep.mono, opB := pre.opB2.keep.mono, sign := pre.signB })
    with r μ₂ ⟨segT, rest₂⟩
  exact ⟨r, μ₂, rfl, segS.keep, segT, by light_keep⟩

/-- **The end of a phase.** -/
theorem phaseAccum_spec (pre : PhasePre lim μ j x) (segM : Seg μ (x.scr + x.q + x.q) (x.prod j))
    (hd : d < lim.depth) (r : ℤ) :
    Ends lim P d (phaseAccum ν) ⟨frame (x.vals j ++ [r]), μ⟩ (46 * x.q + 34) fun σ' =>
      Seg σ'.mem x.c1 (vlinList x.s1 x.C1 (x.prod j)) ∧
        Seg σ'.mem x.c2 (vlinList x.s2 x.C2 (x.prod j)) ∧
        SameOutside2 μ σ'.mem x.c1 x.q x.c2 x.q := by
  have space := pre.space_inner
  have word := pre.word
  have apart := pre.apart
  have hB4 := strassenBound_succ x.p j x.α x.β
  have hB0 := pre.bound_nonneg
  have len1 := length_vlinList x.s1 pre.out1.len pre.length_prod
  light_facts pre.out1 pre.out2
  have opM : ArrayAt μ (x.scr + x.q + x.q) (x.prod j) x.q (2 * strassenBound x.p (j + 1) x.α x.β)
      lim.space :=
    { len := pre.length_prod, seg := segM, bound := pre.absLe_prod.trans_le (by omega) }
  -- c1 := c1 + s1 M
  light_call (vlin_meets prog.vlin hw (dst := x.c1)
    { opA := pre.out1.mono, opB := opM, sign := pre.sign1 }) with _ μ₁ ⟨seg1, rest₁⟩
  -- c2 := c2 + s2 M
  light_call (vlin_meets prog.vlin hw (dst := x.c2)
    { opA := pre.out2.keep.mono, opB := opM.keep, sign := pre.sign2 }) with _ μ₂ ⟨seg2, rest₂⟩
  exact ⟨seg1.keep, seg2, by light_keep⟩

/-- **A phase** adds s1 M to c1 and s2 M to c2, where M = (a1 + sA a2) · (b1 + sB b2), and changes
nothing else but the scratch space. -/
theorem phase_meets (H : StrSpec lim P ν j) (pre : PhasePre lim μ j x)
    (hd : d + 2 * j + 2 ≤ lim.depth) :
    Meets lim P ν.pPhase d (x.vals j) μ (92 * x.q + 83 + strSteps x.p j) fun _ =>
      PhasePost μ j x := by
  have space := pre.space_inner
  have hscr : strScr x.p (j + 1) = 3 * x.q + strScr x.p j := by rw [strScr, pre.size]
  refine Meets.of_body prog.phase ?_
  -- S := a1 + sA a2; T := b1 + sB b2
  light_piece (phaseOpnds_spec prog hw pre (by omega)) with _ ⟨r, μ₁, rfl, segS, segT, rest₁⟩
  -- M := S · T
  light_call (H x.inner μ₁ (pre.keep.inner segS segT) _ (by omega)) with r' μ₂ ⟨segM, rest₂⟩
  dsimp only [PhaseArgs.inner] at segM rest₂
  -- c1 := c1 + s1 M; c2 := c2 + s2 M
  light_piece (phaseAccum_spec prog hw pre.keep segM (by omega) r') with σ' ⟨seg1, seg2, rest₃⟩
  exact ⟨seg1, seg2, by light_keep⟩

end phase

/-! ## Between two phases -/

/-- A row of the table of Strassen's seven products.  With a[t], b[t] and c[t] for the quarters
number t of the operands and of the result, the product is
M = (a[a1] + sA a[a2]) · (b[b1] + sB b[b2]), and s1 M is added to c[c1] and s2 M to c[c2]. -/
structure PhaseRow : Type where
  (a1 a2 : ℕ) (sA : ℤ) (b1 b2 : ℕ) (sB : ℤ) (c1 : ℕ) (s1 : ℤ) (c2 : ℕ) (s2 : ℤ)

/-- The entries of a row are numbers of quarters and signs, and the two results are different
quarters. -/
structure PhaseRow.Ok (row : PhaseRow) : Prop where
  a1 : row.a1 < 4
  a2 : row.a2 < 4
  b1 : row.b1 < 4
  b2 : row.b2 < 4
  c1 : row.c1 < 4
  c2 : row.c2 < 4
  ne : row.c1 ≠ row.c2
  sA : |row.sA| ≤ 1
  sB : |row.sB| ≤ 1
  s1 : |row.s1| ≤ 1
  s2 : |row.s2| ≤ 1

/-- The arguments of the phase of a row, called from strassen with the arguments x, when a
quarter has q numbers and the four quarters of dst hold the lists L 0, …, L 3. -/
@[simp] def StrArgs.phase (x : StrArgs) (q : ℕ) (L : ℕ → List ℤ) (row : PhaseRow) : PhaseArgs :=
  { a1 := x.a + row.a1 * q, a2 := x.a + row.a2 * q, sA := row.sA
    b1 := x.b + row.b1 * q, b2 := x.b + row.b2 * q, sB := row.sB
    c1 := x.dst + row.c1 * q, s1 := row.s1, c2 := x.dst + row.c2 * q, s2 := row.s2
    szt := x.szt, p := x.p, scr := x.scr, q := q, J := x.J
    A1 := quarter q row.a1 x.A, A2 := quarter q row.a2 x.A
    B1 := quarter q row.b1 x.B, B2 := quarter q row.b2 x.B
    C1 := L row.c1, C2 := L row.c2, α := x.α, β := x.β }

/-- The four lists after the phase of a row. -/
def StrArgs.after (x : StrArgs) (j q : ℕ) (L : ℕ → List ℤ) (row : PhaseRow) : ℕ → List ℤ :=
  Function.update (Function.update L row.c1 (vlinList row.s1 (L row.c1) ((x.phase q L row).prod j)))
    row.c2 (vlinList row.s2 (L row.c2) ((x.phase q L row).prod j))

/-- The state of strassen at level j + 1 after κ phases: what strassen assumes still holds, and the
four quarters of dst hold the lists L 0, …, L 3, of q = 4^j p numbers each, bounded by κ times the
bound on a product. -/
structure StrInv (lim : Limits) (μ : ℕ → ℤ) (j q : ℕ) (x : StrArgs) (L : ℕ → List ℤ) (κ : ℕ) : Prop
    extends StrPre lim μ (j + 1) x where
  quarterLen : q = 4 ^ j * x.p
  out : ∀ t < 4, ArrayAt μ (x.dst + t * q) (L t) q (κ * strassenBound x.p j (2 * x.α) (2 * x.β))
    x.scr

/-- Two different quarters do not meet. -/
theorem quarter_apart {t t' : ℕ} (q : ℕ) (h : t ≠ t') :
    t * q + q ≤ t' * q ∨ t' * q + q ≤ t * q :=
  (Nat.lt_or_gt_of_ne h).imp (fun h' => Nat.mul_add_le_mul h' le_rfl)
    fun h' => Nat.mul_add_le_mul h' le_rfl

/-- A property of the four lists after two of them have been replaced. -/
theorem forall_update_update {Φ : ℕ → List ℤ → Prop} {L : ℕ → List ℤ} {t₁ t₂ : ℕ}
    {X₁ X₂ : List ℤ} (h : ∀ t < 4, t ≠ t₁ → t ≠ t₂ → Φ t (L t)) (h₁ : Φ t₁ X₁) (h₂ : Φ t₂ X₂) :
    ∀ t < 4, Φ t (Function.update (Function.update L t₁ X₁) t₂ X₂ t) := by
  intro t ht
  by_cases e₂ : t = t₂
  · rw [e₂, Function.update_self]
    exact h₂
  by_cases e₁ : t = t₁
  · rw [Function.update_of_ne e₂, e₁, Function.update_self]
    exact h₁
  · rw [Function.update_of_ne e₂, Function.update_of_ne e₁]
    exact h t ht e₁ e₂

section step

variable {ν : StrNums} {μ μ' : ℕ → ℤ} {j q κ : ℕ} {x : StrArgs} {L : ℕ → List ℤ} {row : PhaseRow}

namespace StrInv

/-- An operand has four quarters. -/
theorem size_eq (inv : StrInv lim μ j q x L κ) : x.len = 4 * q := by
  rw [inv.size, inv.quarterLen]
  ring

/-- What the phase of a row assumes holds between two phases. -/
theorem phasePre (inv : StrInv lim μ j q x L κ) (hκ : κ ≤ 7) (hr : row.Ok) :
    PhasePre lim μ j (x.phase q L row) := by
  have hB0 : 0 ≤ strassenBound x.p j (2 * x.α) (2 * x.β) :=
    strassenBound_nonneg (by have := inv.oneA; omega) (by have := inv.oneB; omega)
  have hbound : (κ : ℤ) * strassenBound x.p j (2 * x.α) (2 * x.β) ≤
      2 * strassenBound x.p (j + 1) x.α x.β := by
    rw [strassenBound_succ]
    calc (κ : ℤ) * strassenBound x.p j (2 * x.α) (2 * x.β)
        ≤ 8 * strassenBound x.p j (2 * x.α) (2 * x.β) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hκ.trans (by norm_num)) hB0
      _ = 2 * (4 * strassenBound x.p j (2 * x.α) (2 * x.β)) := by ring
  have hq := inv.size_eq
  have opA := (hq ▸ inv.opA).mono le_rfl (Nat.le_of_add_right_le inv.dstBelow)
  have opB := (hq ▸ inv.opB).mono le_rfl (Nat.le_of_add_right_le inv.dstBelow)
  have hapart := quarter_apart q hr.ne
  light_facts inv.toStrPre
  exact
    { size := inv.quarterLen, prime := inv.prime, table := inv.table.mono
      opA1 := opA.quarter hr.a1, opA2 := opA.quarter hr.a2
      opB1 := opB.quarter hr.b1, opB2 := opB.quarter hr.b2
      out1 := (inv.out _ hr.c1).mono hbound le_rfl, out2 := (inv.out _ hr.c2).mono hbound le_rfl
      signA := hr.sA, signB := hr.sB, sign1 := hr.s1, sign2 := hr.s2
      oneA := inv.oneA, oneB := inv.oneB, word := inv.word, space := inv.space }

/-- The state after a phase: two of the four lists are replaced, the rest is as before. -/
theorem step (inv : StrInv lim μ j q x L κ) (hκ : κ ≤ 7) (hr : row.Ok)
    (post : PhasePost μ j (x.phase q L row) μ') :
    StrInv lim μ' j q x (x.after j q L row) (κ + 1) := by
  have pre := inv.phasePre hκ hr
  have hB0 : 0 ≤ strassenBound x.p j (2 * x.α) (2 * x.β) := pre.bound_nonneg
  have hsucc : ((κ + 1 : ℕ) : ℤ) * strassenBound x.p j (2 * x.α) (2 * x.β) =
      κ * strassenBound x.p j (2 * x.α) (2 * x.β) + strassenBound x.p j (2 * x.α) (2 * x.β) := by
    push_cast
    ring
  have hq := inv.size_eq
  have dstBelow := inv.dstBelow
  have same : SameOutside3 μ μ' (x.dst + row.c1 * q) q (x.dst + row.c2 * q) q x.scr
      (strScr x.p (j + 1)) := post.same
  have pre' : StrPre lim μ' (j + 1) x := inv.toStrPre.keep
  refine
    { toStrPre := pre'
      quarterLen := inv.quarterLen
      out := forall_update_update
        (Φ := fun t X => ArrayAt μ' (x.dst + t * q) X q _ x.scr) (fun t ht e₁ e₂ => ?_)
        ((inv.out _ hr.c1).vlinList pre.length_prod pre.absLe_prod hr.s1 post.out1 hsucc.ge
          pre.out1.below)
        ((inv.out _ hr.c2).vlinList pre.length_prod pre.absLe_prod hr.s2 post.out2 hsucc.ge
          pre.out2.below) }
  · have hapart₁ := quarter_apart q e₁
    have hapart₂ := quarter_apart q e₂
    have hin : t * q + q ≤ 4 * q := Nat.mul_add_le_mul ht le_rfl
    exact (inv.out t ht).keep.mono

end StrInv

/-- **A phase, called from the body of strassen**: with M the product of the row, s1 M is added to
the list number c1 and s2 M to the list number c2. -/
theorem phase_step (prog : StrProg P ν) (hw : (lim.space : ℤ) ≤ lim.word)
    (H : StrSpec lim P ν j) (inv : StrInv lim μ j q x L κ) (hd : d + 2 * j + 2 ≤ lim.depth)
    (row : PhaseRow) (hκ : κ ≤ 7 := by omega)
    (hr : row.Ok := by constructor <;> simp) :
    Meets lim P ν.pPhase d ((x.phase q L row).vals j) μ (92 * q + 83 + strSteps x.p j) fun _ μ' =>
      StrInv lim μ' j q x (x.after j q L row) (κ + 1) ∧
        SameOutside2 μ μ' x.dst (4 * q) x.scr (strScr x.p (j + 1)) := by
  refine (phase_meets prog hw H (inv.phasePre hκ hr) hd).mono le_rfl fun _ μ' post => ?_
  have hin₁ : row.c1 * q + q ≤ 4 * q := Nat.mul_add_le_mul hr.c1 le_rfl
  have hin₂ : row.c2 * q + q ≤ 4 * q := Nat.mul_add_le_mul hr.c2 le_rfl
  have same : SameOutside3 μ μ' (x.dst + row.c1 * q) q (x.dst + row.c2 * q) q x.scr
      (strScr x.p (j + 1)) := post.same
  exact ⟨inv.step hκ hr post, by light_keep⟩

end step

/-- Four lists of q numbers in the four quarters of a segment are one list. -/
theorem seg_of_quarters {μ : ℕ → ℤ} {dst q : ℕ} {L : ℕ → List ℤ}
    (seg : ∀ t < 4, Seg μ (dst + t * q) (L t)) (len : ∀ t < 4, (L t).length = q) :
    Seg μ dst (L 0 ++ L 1 ++ L 2 ++ L 3) := by
  rw [seg_append, seg_append, seg_append]
  simp only [List.length_append, len 0 (by omega), len 1 (by omega), len 2 (by omega)]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simpa using seg 0 (by omega)
  · simpa using seg 1 (by omega)
  · rw [show dst + (q + q) = dst + 2 * q by ring]
    exact seg 2 (by omega)
  · rw [show dst + (q + q + q) = dst + 3 * q by ring]
    exact seg 3 (by omega)

/-- A quarter of a cleared segment is cleared. -/
theorem seg_zeros_quarter {μ : ℕ → ℤ} {dst q t : ℕ} (h : Seg μ dst (List.replicate (4 * q) 0))
    (ht : t < 4) : Seg μ (dst + t * q) (zeros q) := by
  intro i hi
  have hi' : i < q := by simpa [zeros] using hi
  have hin : t * q + q ≤ 4 * q := Nat.mul_add_le_mul ht le_rfl
  have hcell := h (t * q + i) (by simp; omega)
  rw [List.getElem_replicate, ← Nat.add_assoc] at hcell
  simpa [zeros] using hcell

/-! ## The seven phases -/

section levels

variable {ν : StrNums} {μ : ℕ → ℤ} {j q : ℕ} {x : StrArgs} (prog : StrProg P ν)
  (hw : (lim.space : ℤ) ≤ lim.word)
include prog hw

/-- **The seven phases** turn four cleared quarters into the product. -/
theorem sevenPhases_spec (H : StrSpec lim P ν j)
    (inv : StrInv lim μ j q x (fun _ => zeros q) 0) (hd : d + 2 * j + 3 ≤ lim.depth)
    (lvl z r : ℤ) :
    Ends lim P d (sevenPhases ν)
      ⟨frame [x.dst, x.a, x.b, lvl, x.szt, x.p, x.scr, q, (2 * q : ℕ), (3 * q : ℕ), j, z, r], μ⟩
      (7 * (92 * q + 123 + strSteps x.p j)) fun σ' =>
        Seg σ'.mem x.dst (strassenList x.p (j + 1) x.A x.B) ∧
        SameOutside2 μ σ'.mem x.dst x.len x.scr (strScr x.p (j + 1)) := by
  have hq := inv.size_eq
  have hd' : d + 1 + 2 * j + 2 ≤ lim.depth := by omega
  light_facts inv.toStrPre inv.opA inv.opB
  -- M₁ = (a₀ + a₃) (b₀ + b₃) goes to the quarters 0 and 3
  refine Ends.callToThen (phase_step prog hw H inv hd' ⟨0, 3, 1, 0, 3, 1, 0, 1, 3, 1⟩) ?_
    (hT := by simp; omega)
  rintro _ μ₁ ⟨inv₁, rest₁⟩
  -- M₂ = (a₂ + a₃) b₀ goes to 2 and, with the sign -1, to 3
  refine Ends.callToThen (phase_step prog hw H inv₁ hd' ⟨2, 3, 1, 0, 0, 0, 2, 1, 3, -1⟩) ?_
    (hT := by simp; omega)
  rintro _ μ₂ ⟨inv₂, rest₂⟩
  -- M₃ = a₀ (b₁ - b₃) goes to 1 and 3
  refine Ends.callToThen (phase_step prog hw H inv₂ hd' ⟨0, 0, 0, 1, 3, -1, 1, 1, 3, 1⟩) ?_
    (hT := by simp; omega)
  rintro _ μ₃ ⟨inv₃, rest₃⟩
  -- M₄ = a₃ (b₂ - b₀) goes to 0 and 2
  refine Ends.callToThen (phase_step prog hw H inv₃ hd' ⟨3, 3, 0, 2, 0, -1, 0, 1, 2, 1⟩) ?_
    (hT := by simp; omega)
  rintro _ μ₄ ⟨inv₄, rest₄⟩
  -- M₅ = (a₀ + a₁) b₃ goes, with the sign -1, to 0, and to 1
  refine Ends.callToThen (phase_step prog hw H inv₄ hd' ⟨0, 1, 1, 3, 3, 0, 0, -1, 1, 1⟩) ?_
    (hT := by simp; omega)
  rintro _ μ₅ ⟨inv₅, rest₅⟩
  -- M₆ = (a₂ - a₀) (b₀ + b₁) goes to 3
  refine Ends.callToThen (phase_step prog hw H inv₅ hd' ⟨2, 0, -1, 0, 1, 1, 3, 1, 0, 0⟩) ?_
    (hT := by simp; omega)
  rintro _ μ₆ ⟨inv₆, rest₆⟩
  -- M₇ = (a₁ - a₃) (b₂ + b₃) goes to 0
  refine Ends.callTo (phase_step prog hw H inv₆ hd' ⟨1, 3, -1, 2, 3, 1, 0, 1, 3, 0⟩) ?_
    (hT := by simp; omega)
  rintro _ μ₇ ⟨inv₇, rest₇⟩
  -- The four lists are the four quadrants of the product.
  have hseg := seg_of_quarters (fun t ht => (inv₇.out t ht).seg) fun t ht => (inv₇.out t ht).len
  simp only [StrArgs.after, StrArgs.phase, Function.update_apply, Nat.reduceEqDiff, reduceIte,
    OfNat.zero_ne_ofNat, OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat, OfNat.ofNat_ne_one, zero_ne_one,
    one_ne_zero] at hseg
  have key := strassenList_succ_eq_phases x.p j x.A x.B (inv.opA.len.trans inv.size)
    (inv.opB.len.trans inv.size)
  simp only [← inv.quarterLen] at key
  exact ⟨key ▸ hseg, by light_keep⟩

/-! ## The two cases and the induction -/

/-- **Level 0**: one product in the ring. -/
theorem strassen_zero : StrSpec lim P ν 0 := by
  intro x μ pre d hd
  have hq : x.len = x.p := by simpa using pre.size
  have hword : (x.p : ℤ) * (x.α * x.β) ≤ lim.word := by
    have h := pre.word
    have h0 : (0 : ℤ) ≤ x.p * (x.α * x.β) := by have := pre.oneA; have := pre.oneB; positivity
    rw [strassenBound, pow_zero, one_mul, mul_assoc] at h
    omega
  light_facts pre pre.opA pre.opB
  refine Meets.of_body prog.str ?_
  -- if j = 0 then cconv(dst, a, b, p)
  refine Ends.iteLast (fun _ => ?_) (fun hc => absurd (by simp) hc) (hT := by simp [strSteps])
  refine Ends.callTo (cconv_meets prog.cconv hw (dst := x.dst)
    { opA := (hq ▸ pre.opA).mono, opB := (hq ▸ pre.opB).mono, word := hword }) ?_
    (hT := by simp [strSteps]; omega)
  rintro _ μ' ⟨seg, rest⟩
  exact ⟨seg, by light_keep⟩

/-- **Level j + 1**: clear the result, then the seven phases. -/
theorem strassen_succ (H : StrSpec lim P ν j) : StrSpec lim P ν (j + 1) := by
  intro x μ pre d hd
  obtain ⟨q, hq⟩ : ∃ q, q = 4 ^ j * x.p := ⟨_, rfl⟩
  have hsize : x.len = 4 * q := by rw [pre.size, hq]; ring
  light_facts pre pre.opA pre.opB pre.table
  have hread : μ (x.szt + j) = q := by
    rw [pre.table.read (by omega), hq]
    simp [szList, show j < x.J + 1 by omega]
  refine Meets.of_body prog.str ?_
  rw [show strSteps x.p (j + 1) = 7 * strSteps x.p j + 696 * q + 900 by rw [strSteps, hq]]
  -- if level = 0 … else; the level is j + 1
  refine Ends.iteLast (fun hc => absurd hc (by simp; omega)) fun _ => ?_
  -- below := level - 1, which is j; q := szt[below]; q2 := q + q; q3 := q2 + q
  light_set j
  light_set q using hread
  light_set (2 * q : ℕ)
  light_set (3 * q : ℕ)
  -- fill(dst, 4 q, 0)
  light_call (fill_meets prog.fill (dst := x.dst) (n := 4 * q) (x := 0) hw (by omega))
    with r μ₁ ⟨segF, rest⟩
  have inv : StrInv lim μ₁ j q x (fun _ => zeros q) 0 :=
    { toStrPre := pre.keep
      quarterLen := hq
      out := fun t ht =>
        { len := by simp [zeros], seg := seg_zeros_quarter segF ht
          bound := by simpa using absLe_zeros q
          below := by have := Nat.mul_add_le_mul ht (le_refl q); omega } }
  -- the seven phases
  light_piece (sevenPhases_spec prog hw H inv (by omega) _ _ _) with σ' ⟨seg, rest'⟩
  exact ⟨seg, by light_keep⟩

/-- **Strassen's algorithm**, at every level. -/
theorem strassen_spec : ∀ j, StrSpec lim P ν j
  | 0 => strassen_zero prog hw
  | j + 1 => strassen_succ prog hw (strassen_spec j)

end levels

end Light.Sec3

end
end

section

/-!
# The steps and the scratch space of Strassen's recursion

At level j the operands are 2^j × 2^j matrices whose entries are vectors of p numbers, so that an
operand has 4^j · p numbers.  strScr p j ≤ 4^j · p (`strScr_le`), and both strScr and strSteps are
monotone in p.
-/

public section

namespace Light.Sec3

/-- The scratch space, exactly. -/
theorem strScr_add (p j : ℕ) : strScr p j + p = 4 ^ j * p := by
  induction j with
  | zero => simp [strScr]
  | succ j ih =>
    rw [strScr, pow_succ]
    have : 4 ^ j * 4 * p = 4 * (4 ^ j * p) := by ring
    omega

/-- The scratch space is at most the size of an operand. -/
theorem strScr_le (p j : ℕ) : strScr p j ≤ 4 ^ j * p := by
  have := strScr_add p j
  omega

/-- The scratch space grows with p. -/
theorem strScr_mono {p q : ℕ} (h : p ≤ q) (j : ℕ) : strScr p j ≤ strScr q j := by
  induction j with
  | zero => simp [strScr]
  | succ j ih =>
    rw [strScr, strScr]
    have := Nat.mul_le_mul_left (4 ^ j) h
    omega

/-- The number of steps grows with p. -/
theorem strSteps_mono {p q : ℕ} (h : p ≤ q) (j : ℕ) : strSteps p j ≤ strSteps q j := by
  induction j with
  | zero =>
    rw [strSteps, strSteps]
    have h2 : p * p ≤ q * q := Nat.mul_le_mul h h
    have e1 : 32 * p * p = 32 * (p * p) := by ring
    have e2 : 32 * q * q = 32 * (q * q) := by ring
    omega
  | succ j ih =>
    rw [strSteps, strSteps]
    have := Nat.mul_le_mul_left (4 ^ j) h
    omega

end Light.Sec3

end
end

section

/-!
# The primes of the window (proof of Theorem 17)

The hashing of the proof of Theorem 17 uses "a prime p ∈ [√D/2, √D)".  primes(dst, D) lists these
primes in increasing order and returns their number (`primes_spec`).

* It computes s = ⌊√D⌋ and calls the sieve of Eratosthenes, which writes all primes up to s to dst.
  The sieve gets the s + 1 cells behind these s cells for its table.
* One pass keeps the primes p with D ≤ 4p² and p² < D and moves them to the front (`pass_spec`, with
  the round `keep_spec`).  What it keeps is the list of the window (`filter_primesBelow`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The pure side -/

/-- The number p lies in the window: √D/2 ≤ p < √D, by integer comparisons. -/
abbrev InWindow (D p : ℕ) : Prop := D ≤ 4 * (p * p) ∧ p * p < D

/-- The numbers of the list L that lie in the window. -/
abbrev inWindow (D : ℕ) (L : List ℕ) : List ℕ := L.filter fun p => InWindow D p

/-- The primes of the window are those of the primes up to ⌊√D⌋ that lie in the window. -/
theorem filter_primesBelow (D : ℕ) :
    inWindow D (Sieve.primesBelow (Nat.sqrt D + 1)) = primesList D := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ?_ ?_ ?_
  · exact ((List.pairwise_le_range).filter _).filter _
  · exact (List.pairwise_le_range).filter _
  · refine (List.perm_ext_iff_of_nodup ((List.nodup_range.filter _).filter _)
      (List.nodup_range.filter _)).2 fun q => ?_
    refine Iff.trans ?_ (Spec.mem_primesList (D := D) (q := q)).symm
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq, sq]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨Nat.lt_succ_of_le (Nat.le_sqrt.2 h.2.2.le), h.1⟩, h.2⟩⟩

theorem mul_self_le_of_mem_primesBelow {D p : ℕ} (hp : p ∈ Sieve.primesBelow (Nat.sqrt D + 1)) :
    p * p ≤ D :=
  Nat.le_sqrt.1 (Nat.lt_succ_iff.1 (List.mem_range.1 (List.mem_filter.1 hp).1))

/-- There are at most s - 1 primes up to s. -/
theorem length_primesBelow_succ_le (s : ℕ) : (Sieve.primesBelow (s + 1)).length ≤ s - 1 := by
  rcases Nat.eq_zero_or_pos s with rfl | hpos
  · simp [Sieve.primesBelow_one]
  · have := Sieve.length_primesBelow_add_two_le (i := s + 1) (by omega)
    omega

theorem inWindow_take_succ_of_mem {D j : ℕ} {L : List ℕ} (hj : j < L.length) (h : InWindow D L[j]) :
    inWindow D (L.take (j + 1)) = inWindow D (L.take j) ++ [L[j]] := by
  unfold inWindow
  rw [List.take_succ_eq_append_getElem hj, List.filter_append,
    List.filter_cons_of_pos (by simpa using h), List.filter_nil]

theorem inWindow_take_succ_of_not_mem {D j : ℕ} {L : List ℕ} (hj : j < L.length)
    (h : ¬ InWindow D L[j]) : inWindow D (L.take (j + 1)) = inWindow D (L.take j) := by
  unfold inWindow
  rw [List.take_succ_eq_append_getElem hj, List.filter_append,
    List.filter_cons_of_neg (by simpa using h), List.filter_nil, List.append_nil]

/-! ## The program -/

namespace Primes

/-- The local variables of primes: the arguments dst and D; s = ⌊√D⌋; the number of primes up to s;
the number j of those that have been looked at; the prime p that is looked at and its square; the
number cnt of primes that have been kept. -/
abbrev Dest : ℕ := 0
@[inherit_doc Dest] abbrev Size : ℕ := 1
@[inherit_doc Dest] abbrev Root : ℕ := 2
@[inherit_doc Dest] abbrev Total : ℕ := 3
@[inherit_doc Dest] abbrev Index : ℕ := 4
@[inherit_doc Dest] abbrev Prime : ℕ := 5
@[inherit_doc Dest] abbrev Square : ℕ := 6
@[inherit_doc Dest] abbrev Count : ℕ := 7

end Primes

open Primes

/-- The prime number j of the list is kept if it lies in the window. -/
def primesKeep : Stmt :=
  .set Prime (M (v Dest +' v Index)) ;;
  .set Square (v Prime *' v Prime) ;;
  .set Index (v Index +' k 1) ;;
  .ite (v Size ≤' k 4 *' v Square)
    (.ite (v Square <' v Size)
      (.store (v Dest +' v Count) (v Prime) ;; .set Count (v Count +' k 1))
      .skip)
    .skip

/-- The pass over the primes up to s; the result is the number of primes that are kept. -/
def primesPass : Stmt :=
  .set Count (k 0) ;;
  .set Index (k 0) ;;
  .while (v Index <' v Total) primesKeep ;;
  .set 0 (v Count)

/-- primes(dst, D), with the numbers of the procedure sqrt and of the sieve. -/
def primesBody (pSqrt pSieve : ℕ) : Stmt :=
  .call pSqrt [v Size] Root ;;
  .call pSieve [v Root, v Dest, v Dest +' v Root] Total ;;
  primesPass

/-- The number of steps of primes(dst, D). -/
def tPrimes (D : ℕ) : ℕ := 80 * (Nat.sqrt D ^ 3 + 1)

namespace Primes

variable {μ : ℕ → ℤ} {dst D s : ℕ} {L : List ℕ}

/-- The first j primes of the list L have been looked at: those in the window stand at the front of
dst, the primes from number j on are still in their places, and no cell outside the list has
changed. -/
def Sifted (μ : ℕ → ℤ) (dst D s : ℕ) (L : List ℕ) (j : ℕ) (σ : State) : Prop :=
  ∃ (μ' : ℕ → ℤ) (p q : ℤ),
    σ = ⟨frame [dst, D, s, L.length, j, p, q, (inWindow D (L.take j)).length], μ'⟩ ∧
    SegN μ' dst (inWindow D (L.take j)) ∧ SegN μ' (dst + j) (L.drop j) ∧
    SameOutside μ μ' dst L.length

/-- One round of the pass. -/
theorem keep_spec {j : ℕ} {σ : State} (hw : (lim.space : ℤ) ≤ lim.word)
    (hD : ((4 * D + 4 : ℕ) : ℤ) ≤ lim.word) (hdst : dst + L.length ≤ lim.space)
    (hL : ∀ p ∈ L, p * p ≤ D) (hj : j < L.length) (h : Sifted μ dst D s L j σ) :
    Ends lim P d primesKeep σ primesKeep.blockCost (Sifted μ dst D s L (j + 1)) := by
  obtain ⟨μ', p₀, q₀, rfl, front, rest, same⟩ := h
  rw [List.drop_eq_getElem_cons hj] at rest
  obtain ⟨hread, hrest⟩ : μ' (dst + j) = (L[j] : ℕ) ∧ SegN μ' (dst + (j + 1)) (L.drop (j + 1)) :=
    seg_cons.1 rest
  have hcnt : (inWindow D (L.take j)).length ≤ j :=
    (List.length_filter_le _ _).trans (List.length_take_le _ _)
  have hsq : ((L[j] : ℕ) : ℤ) * (L[j] : ℕ) ≤ D := by exact_mod_cast hL _ (List.getElem_mem hj)
  have hsq0 : (0 : ℤ) ≤ ((L[j] : ℕ) : ℤ) * (L[j] : ℕ) := by positivity
  have hle : L[j] ≤ D := (Nat.le_mul_self _).trans (hL _ (List.getElem_mem hj))
  have htake := inWindow_take_succ_of_mem (D := D) hj
  have hpass := inWindow_take_succ_of_not_mem (D := D) hj
  unfold Sifted
  generalize L[j] = p at *
  generalize inWindow D (L.take j) = F at *
  push_cast at hD
  unfold primesKeep
  -- p := dst[j]; q := p * p; j := j + 1
  refine Ends.setToThen (p : ℕ) ?_ (by simp [Limits.Addr, abs_le, hread]; omega)
  refine Ends.setToThen (p * p : ℕ) ?_ (by simp [abs_le, -abs_mul]; omega)
  refine Ends.setToThen (j + 1 : ℕ) ?_
  -- if D ≤ 4 q and q < D
  refine Ends.iteLast (fun hlow => Ends.iteLast (fun hhigh => ?_) fun hnhigh => ?_) fun hnlow => ?_
  · have hin : InWindow D p :=
      ⟨by exact_mod_cast (by simpa [Cond.holds_le] using hlow : (D : ℤ) ≤ 4 * ((p : ℤ) * p)),
        by exact_mod_cast (by simpa using hhigh : (p : ℤ) * p < D)⟩
    rw [htake hin]
    -- dst[cnt] := p; cnt := cnt + 1
    refine Ends.storeToThen (dst + F.length) p ?_
    exact Ends.setTo (F.length + 1 : ℕ) ⟨Function.update μ' (dst + F.length) p, p, (p * p : ℕ),
      by simp, front.snoc p, hrest.update_out (Or.inl (by omega)) _,
      same.update ⟨by omega, by omega⟩ _⟩
  · rw [hpass fun hin => hnhigh (by simpa using (by exact_mod_cast hin.2 : (p : ℤ) * p < D))]
    exact Ends.skip ⟨μ', p, (p * p : ℕ), rfl, front, hrest, same⟩
  · rw [hpass fun hin => hnlow (by
      simpa [Cond.holds_le] using (by exact_mod_cast hin.1 : (D : ℤ) ≤ 4 * ((p : ℤ) * p)))]
    exact Ends.skip ⟨μ', p, (p * p : ℕ), rfl, front, hrest, same⟩

/-- The pass keeps the numbers of the list that lie in the window, and returns how many they are. -/
theorem pass_spec (hw : (lim.space : ℤ) ≤ lim.word) (hD : ((4 * D + 4 : ℕ) : ℤ) ≤ lim.word)
    (hdst : dst + L.length ≤ lim.space) (hL : ∀ p ∈ L, p * p ≤ D) (seg : SegN μ dst L) :
    Ends lim P d primesPass ⟨frame [dst, D, s, L.length], μ⟩ (38 * L.length + 10) fun σ' =>
      σ'.loc 0 = ((inWindow D L).length : ℕ) ∧ SegN σ'.mem dst (inWindow D L) ∧
        SameOutside μ σ'.mem dst L.length := by
  -- cnt := 0; j := 0
  refine Ends.setToThen (0 : ℕ) (Ends.setToThen (0 : ℕ) ?_)
  -- while j < total
  refine Ends.next _ (Ends.whileConst (Sifted μ dst D s L) L.length primesKeep.blockCost ?start
    ?round ?done le_rfl) (by simp [primesKeep]; omega)
  case start =>
    exact ⟨μ, 0, 0, by simp, by rw [List.take_zero]; exact Seg.nil, by simpa using seg, .refl⟩
  case round =>
    rintro j σ hj h
    have hrun := keep_spec (P := P) (d := d) hw hD hdst hL hj h
    obtain ⟨μ', p, q, rfl, -⟩ := h
    exact ⟨by light_side, by light_side, hrun⟩
  case done =>
    rintro _ h
    rw [Sifted, List.take_length] at h
    obtain ⟨μ', p, q, rfl, front, -, same⟩ := h
    refine ⟨by light_side, by light_side, ?_⟩
    -- the result is cnt
    exact Ends.setTo ((inWindow D L).length : ℕ) ⟨by simp, front, same⟩ (by simp)
      (by simp [primesKeep]; omega)

/-- What primes needs of the program: the procedures sqrt and the sieve of Eratosthenes. -/
structure Ctx (P : Program) (pSqrt pSieve : ℕ) : Prop where
  hSqrt : P[pSqrt]? = some sqrtBody
  hSieve : P[pSieve]? = some sieveBody

/-- The square root, the sieve up to s, and a pass over n ≤ s - 1 primes. -/
theorem time_le {s n : ℕ} (hn : n ≤ s - 1) :
    18 * s + sieveTime s + 38 * n + 32 ≤ 80 * (s ^ 3 + 1) := by
  unfold sieveTime
  rcases Nat.lt_or_ge s 2 with hs | hs
  · interval_cases s <;> simp at hn ⊢ <;> omega
  · have hlog : 15 * s * (Nat.log 2 s + 5) ≤ 15 * s * (s + 4) :=
      Nat.mul_le_mul_left _ (by have := Nat.log_lt_self 2 (x := s) (by omega); omega)
    have hsq : 2 * (s * s) ≤ s ^ 3 := by
      rw [pow_succ, sq, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ hs
    have hlin : 2 * s ≤ s * s := Nat.mul_le_mul_right _ hs
    have hmul : 15 * s * (s + 4) = 15 * (s * s) + 60 * s := by ring
    omega

end Primes

/-- **primes** writes the primes of the window, in increasing order, to dst, and returns their
number.  Only the 2 ⌊√D⌋ + 1 cells from dst may change. -/
theorem primes_spec {μ : ℕ → ℤ} {dst D pSqrt pSieve : ℕ} (C : Primes.Ctx P pSqrt pSieve)
    (hw : (lim.space : ℤ) ≤ lim.word) (hD : ((4 * D + 4 : ℕ) : ℤ) ≤ lim.word)
    (hdst : dst + (2 * Nat.sqrt D + 1) ≤ lim.space) (hd : d < lim.depth) :
    Ends lim P d (primesBody pSqrt pSieve) ⟨frame [dst, D], μ⟩ (tPrimes D) fun σ' =>
      σ'.loc 0 = ((primesList D).length : ℕ) ∧ SegN σ'.mem dst (primesList D) ∧
        SameOutside μ σ'.mem dst (2 * Nat.sqrt D + 1) := by
  have hsD : Nat.sqrt D ≤ D := Nat.sqrt_le_self D
  have hL := fun p => mul_self_le_of_mem_primesBelow (D := D) (p := p)
  have hlen := length_primesBelow_succ_le (Nat.sqrt D)
  have htime := time_le hlen
  have hsqrt : Meets lim P pSqrt (d + 1) [D] μ (18 * Nat.sqrt D + 12) fun r μ' =>
      r = Nat.sqrt D ∧ μ' = μ :=
    sqrt_meets C.hSqrt μ (by push_cast at hD ⊢; omega)
  have hsieve := sieve_meets (μ := μ) (d := d + 1) (out := dst) (fr := dst + Nat.sqrt D) C.hSieve
    ⟨hw, by push_cast at hD ⊢; omega, le_rfl, by omega⟩
  rw [Sieve.sort_primesLE, ← Sieve.length_primesBelow] at hsieve
  rw [← filter_primesBelow D, tPrimes]
  generalize Sieve.primesBelow (Nat.sqrt D + 1) = L at *
  generalize Nat.sqrt D = s at *
  -- s := sqrt(D)
  refine Ends.callToThen hsqrt ?_
  rintro _ μ₀ ⟨rfl, hμ₀⟩
  obtain rfl : μ = μ₀ := hμ₀.symm
  -- total := sieve(s, dst, dst + s)
  refine Ends.callToThen hsieve ?_
  rintro _ μ₁ ⟨rfl, seg, kept⟩
  -- the pass
  refine (pass_spec hw hD (by omega) hL seg).mono (by light_time) ?_
  rintro σ' ⟨hcount, front, same⟩
  exact ⟨hcount, front, kept.then same fun b hb => ⟨⟨by omega, by omega⟩, by omega⟩⟩

end Light.Sec3

end
end

section

/-!
# The classes W_ϱ of the pairs (proof of Theorem 17)

"For ϱ ∈ ℤ_p let W_ϱ be the set of edges (a,b) ∈ A × B with w(a,b) ≡ ϱ (mod p)".  (The cutting of
the classes into chunks, with which the sentence goes on, is a routine of its own.)

classes(rab, n, p, cls, cur, qi, qj) sorts the n² pairs (a, b) by the residue of w(a,b), which is in
the cell rab + a n + b, keeping the row-major order within a class: a stable counting sort.  It
writes the rows of the sorted pairs to qi, their columns to qj, and the places where the classes
start to cls.  The row and the column of the current pair are kept in two counters, so that no
division is needed.  `classes_meets` proves this, within `tClasses n p` steps, a number linear in
n² + p.

The routine has five phases.  Between them the state is described by `ClsState`:

* `clsZero_ends`: the counters are cleared;
* `clsCount_ends`: the sizes of the classes are counted;
* `clsPrefix_ends`: prefix sums turn the sizes into the starts;
* `clsCopy_ends`: the starts are copied to cur, the next free places;
* `clsPlace_ends`: each pair goes to the next free place of its class (`ClsPlaced.step` for the
  memory, `clsPlaceOne_ends` for the program), and row and column step to the next pair.

The place of a pair is its place `sortPos` in a stable sort; `getD_sortedIdx` and
`segN_map_sortedIdx` identify what stands there with the lists of the specification.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The pure side: the lists of the specification and the places of a stable sort -/

section pure

/-- The key of the pair number i. -/
def clsKey (RAB : List ℕ) : ℕ → ℕ := fun i => RAB.getD i 0

/-- The size of a class, as a count of keys. -/
theorem length_classIdx (n : ℕ) (RAB : List ℕ) (r : ℕ) :
    (classIdx n RAB r).length = cntEq (clsKey RAB) r (n * n) :=
  List.length_filter_range (fun i => RAB.getD i 0 = r) (n * n)

/-- The sizes of the classes before `r` add up to the number of smaller keys. -/
theorem sum_length_classIdx (n : ℕ) (RAB : List ℕ) (r : ℕ) :
    ((List.range r).map fun r' => (classIdx n RAB r').length).sum =
      cntLt (clsKey RAB) r (n * n) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, cntLt_succ_left]
    simp [length_classIdx]

/-- An entry of the list of the starts. -/
theorem getD_classStarts (n p : ℕ) (RAB : List ℕ) {r : ℕ} (hr : r ≤ p) :
    (classStarts n p RAB).getD r 0 = cntLt (clsKey RAB) r (n * n) := by
  have h : r < p + 1 := by omega
  simp [classStarts, classStart, List.getD_eq_getElem?_getD, h, sum_length_classIdx]

/-- The pair number i stands at its place in the list of all the pairs, class after class. -/
theorem getD_sortedIdx (n p : ℕ) (RAB : List ℕ) {i : ℕ} (hi : i < n * n) (hk : clsKey RAB i < p) :
    (sortedIdx n p RAB).getD (sortPos (clsKey RAB) (n * n) i) 0 = i := by
  have ho : cntEq (clsKey RAB) (clsKey RAB i) i < (classIdx n RAB (clsKey RAB i)).length := by
    rw [length_classIdx]
    exact cntEq_lt_of_lt hi
  rw [sortedIdx, sortPos, ← sum_length_classIdx, List.getD_flatMap_range_sum _ hk ho]
  exact List.getD_filter_range_count (fun j => RAB.getD j 0 = clsKey RAB i) (n * n) hi rfl

/-- All the pairs are listed if all the keys are below `p`. -/
theorem length_sortedIdx (n p : ℕ) (RAB : List ℕ) (h : ∀ i < n * n, clsKey RAB i < p) :
    (sortedIdx n p RAB).length = n * n := by
  rw [sortedIdx, List.length_flatMap, sum_length_classIdx, cntLt_of_forall_lt h]

/-- What stands at the places of a stable sort is the list of the pairs, class after class. -/
theorem segN_map_sortedIdx {μ' : ℕ → ℤ} {n p : ℕ} {RAB : List ℕ}
    (hkeys : ∀ j < n * n, clsKey RAB j < p) {base : ℕ} (f : ℕ → ℕ)
    (h : ∀ j < n * n, μ' (base + sortPos (clsKey RAB) (n * n) j) = (f j : ℕ)) :
    SegN μ' base ((sortedIdx n p RAB).map f) := by
  have hlen := length_sortedIdx n p RAB hkeys
  intro q hq
  have hq' : q < n * n := by simpa [hlen] using hq
  obtain ⟨j, hj, rfl⟩ := exists_sortPos_eq (clsKey RAB) hq'
  have hg := getD_sortedIdx n p RAB hj (hkeys j hj)
  rw [List.getD_eq_getElem _ 0 (by rw [hlen]; exact hq')] at hg
  simp only [List.getElem_map, hg]
  exact h j hj

end pure

/-! ## The routine -/

namespace Classes

/-- Local 0 of classes: the address of the residues. -/
abbrev Rab : ℕ := 0
/-- Local 1 of classes: the number n of vertices of a part. -/
abbrev Size : ℕ := 1
/-- Local 2 of classes: the prime p. -/
abbrev Prime : ℕ := 2
/-- Local 3 of classes: the address of the starts of the classes. -/
abbrev Cls : ℕ := 3
/-- Local 4 of classes: the address of the next free places. -/
abbrev Cur : ℕ := 4
/-- Local 5 of classes: the address of the rows of the sorted pairs. -/
abbrev Rows : ℕ := 5
/-- Local 6 of classes: the address of their columns. -/
abbrev Cols : ℕ := 6
/-- Local 7 of classes: the number n² of pairs. -/
abbrev Pairs : ℕ := 7
/-- Local 8 of classes: a counter. -/
abbrev Idx : ℕ := 8
/-- Local 9 of classes: an address. -/
abbrev Addr : ℕ := 9
/-- Local 10 of classes: the row of the current pair. -/
abbrev Row : ℕ := 10
/-- Local 11 of classes: its column. -/
abbrev Col : ℕ := 11
/-- Local 12 of classes: its place. -/
abbrev Place : ℕ := 12

end Classes

open Classes in
/-- cls[t] := 0 for t ≤ p. -/
def clsZero : Stmt := .for Idx (v Prime +' k 1) (.store (v Cls +' v Idx) (k 0))

open Classes in
/-- cls[rab[i] + 1] += 1 for i < n². -/
def clsCount : Stmt :=
  .for Idx (v Pairs) (
    .set Addr (v Cls +' M (v Rab +' v Idx) +' k 1) ;;
    .store (v Addr) (M (v Addr) +' k 1))

open Classes in
/-- cls[t] += cls[t - 1] for t = 1, …, p. -/
def clsPrefix : Stmt :=
  .set Idx (k 1) ;;
  .while (v Idx ≤' v Prime) (
    .store (v Cls +' v Idx) (M (v Cls +' v Idx) +' M (v Cls +' v Idx -' k 1)) ;;
    .set Idx (v Idx +' k 1))

open Classes in
/-- cur[t] := cls[t] for t < p. -/
def clsCopy : Stmt := pass Idx (v Prime) (v Cur) (M (v Cls +' v Idx))

open Classes in
/-- The pair number i, which is (row, col), goes to the next free place of its class. -/
def clsPlaceOne : Stmt :=
  .set Addr (v Cur +' M (v Rab +' v Idx)) ;;
  .set Place (M (v Addr)) ;;
  .store (v Rows +' v Place) (v Row) ;;
  .store (v Cols +' v Place) (v Col) ;;
  .store (v Addr) (v Place +' k 1)

open Classes in
/-- All pairs go to their places. -/
def clsPlace : Stmt :=
  .set Row (k 0) ;; .set Col (k 0) ;; .for Idx (v Pairs) (clsPlaceOne ;; nextPair Row Col Size)

open Classes in
/-- classes(rab, n, p, cls, cur, qi, qj). -/
def classesBody : Stmt :=
  .set Pairs (v Size *' v Size) ;; clsZero ;; clsCount ;; clsPrefix ;; clsCopy ;; clsPlace

/-- The time of classes. -/
def tClasses (n p : ℕ) : ℕ := 70 * (n * n) + 56 * p + 57

/-- The arguments of classes, and the list `RAB` of the residues, which stands at `rab`. -/
structure ClassesArgs : Type where
  (rab n p cls cur qi qj : ℕ)
  (RAB : List ℕ)

/-- The values of the arguments of classes. -/
abbrev ClassesArgs.vals (x : ClassesArgs) : List ℤ := [x.rab, x.n, x.p, x.cls, x.cur, x.qi, x.qj]

/-- The locals of classes: the arguments, the number n² of pairs, and the five that change. -/
abbrev ClassesArgs.locals (x : ClassesArgs) (i ad row col pl : ℤ) : List ℤ :=
  [x.rab, x.n, x.p, x.cls, x.cur, x.qi, x.qj, (x.n * x.n : ℕ), i, ad, row, col, pl]

/-- Only cells of the four areas that classes writes have changed. -/
abbrev ClassesArgs.Same (x : ClassesArgs) (μ μ' : ℕ → ℤ) : Prop :=
  SameOutside μ μ' x.cls (x.qj + x.n * x.n - x.cls)

/-- What classes assumes: the residues, below p, stand at rab; behind them lie, in this order, the
four areas cls, cur, qi and qj that it writes; everything is inside the memory. -/
structure ClassesPre (lim : Limits) (μ : ℕ → ℤ) (x : ClassesArgs) : Prop where
  seg : SegN μ x.rab x.RAB
  len : x.RAB.length = x.n * x.n
  lt : ∀ r ∈ x.RAB, r < x.p
  rab_le : x.rab + x.n * x.n ≤ x.cls := by light_arith
  cls_le : x.cls + (x.p + 1) ≤ x.cur := by light_arith
  cur_le : x.cur + x.p ≤ x.qi := by light_arith
  qi_le : x.qi + x.n * x.n ≤ x.qj := by light_arith
  qj_le : x.qj + x.n * x.n < lim.space := by light_arith

section phases

variable {μ μ' : ℕ → ℤ} {x : ClassesArgs}

/-- The keys are below p. -/
theorem ClassesPre.key_lt (pre : ClassesPre lim μ x) {i : ℕ} (hi : i < x.n * x.n) :
    clsKey x.RAB i < x.p := by
  have hl : i < x.RAB.length := pre.len ▸ hi
  rw [clsKey, List.getD_eq_getElem _ 0 hl]
  exact pre.lt _ (List.getElem_mem hl)

/-- The residues lie before the areas that are written, so they can be read at any time. -/
theorem ClassesPre.read (pre : ClassesPre lim μ x) (h : x.Same μ μ') {i : ℕ}
    (hi : i < x.n * x.n) : μ' (x.rab + i) = (clsKey x.RAB i : ℕ) := by
  have hl : i < x.RAB.length := pre.len ▸ hi
  have := pre.rab_le
  rw [h _ (by omega), pre.seg _ (by simpa using hl), List.getElem_map, clsKey,
    List.getD_eq_getElem _ 0 hl]

/-- A state of classes between two phases: the locals hold the arguments and n², only the four areas
have been written, and R holds of the memory. -/
def ClsState (μ : ℕ → ℤ) (x : ClassesArgs) (R : (ℕ → ℤ) → Prop) (σ : State) : Prop :=
  ∃ (i ad row col pl : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (x.locals i ad row col pl), μ'⟩ ∧ x.Same μ μ' ∧ R μ'

/-- After the first phase: the counters are 0. -/
def ClsZeroed (x : ClassesArgs) (μ' : ℕ → ℤ) : Prop := ∀ t ≤ x.p, μ' (x.cls + t) = 0

/-- After the second phase: the cell t + 1 holds the size of the class t. -/
def ClsCounted (x : ClassesArgs) (μ' : ℕ → ℤ) : Prop :=
  μ' x.cls = 0 ∧ ∀ t < x.p, μ' (x.cls + (t + 1)) = (cntEq (clsKey x.RAB) t (x.n * x.n) : ℕ)

/-- After the third phase: the cell t holds the start of the class t. -/
def ClsStarts (x : ClassesArgs) (μ' : ℕ → ℤ) : Prop :=
  ∀ t ≤ x.p, μ' (x.cls + t) = (cntLt (clsKey x.RAB) t (x.n * x.n) : ℕ)

variable {σ : State} (hw : (lim.space : ℤ) ≤ lim.word)

include hw

/-- cls[t] := 0 for t ≤ p. -/
theorem clsZero_ends (pre : ClassesPre lim μ x) (h : ClsState μ x (fun _ => True) σ) :
    Ends lim P d clsZero σ (15 * x.p + 23) (ClsState μ x (ClsZeroed x)) := by
  obtain ⟨i, ad, row, col, pl, μ', rfl, hrest, -⟩ := h
  light_facts pre
  refine Ends.forFrame
    (fun j μ'' => x.Same μ μ'' ∧ ∀ t < j, μ'' (x.cls + t) = 0) (x.p + 1)
    ⟨hrest, fun t ht => absurd ht (by omega)⟩ ?round ?done
  case round =>
    rintro j μ'' hj ⟨hr, hz⟩
    refine Ends.storeTo (x.cls + j) 0 ⟨rfl, hr.update ⟨by omega, by omega⟩ _, fun t ht => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
    · exact (Function.update_of_ne (by omega) _ _).trans (hz t ht)
    · exact Function.update_self ..
  case done =>
    exact fun μ'' ⟨hr, hz⟩ => ⟨_, ad, row, col, pl, μ'', rfl, hr, fun t ht => hz t (by omega)⟩

/-- cls[rab[i] + 1] += 1 for i < n². -/
theorem clsCount_ends (pre : ClassesPre lim μ x) (h : ClsState μ x (ClsZeroed x) σ) :
    Ends lim P d clsCount σ (23 * (x.n * x.n) + 6) (ClsState μ x (ClsCounted x)) := by
  obtain ⟨i, ad, row, col, pl, μ', rfl, hrest, hz⟩ := h
  light_facts pre
  refine Ends.for (fun j σ => ∃ (ad : ℤ) (μ'' : ℕ → ℤ),
      σ = ⟨frame (x.locals j ad row col pl), μ''⟩ ∧ x.Same μ μ'' ∧ μ'' x.cls = 0 ∧
      ∀ t < x.p, μ'' (x.cls + (t + 1)) = (cntEq (clsKey x.RAB) t j : ℕ)) (x.n * x.n) 15
    ?start ?round ?done ?bound
  case start =>
    exact ⟨ad, μ', by rw [update_frame_setLocal]; rfl, hrest, hz 0 (by omega),
      fun t ht => by simpa [cntEq] using hz (t + 1) (by omega)⟩
  case bound =>
    rintro j _ - - ⟨ad, μ'', rfl, -⟩
    simp
  case done =>
    rintro _ - ⟨ad, μ'', rfl, hr, hfirst, hc⟩
    exact ⟨_, ad, row, col, pl, μ'', rfl, hr, hfirst, hc⟩
  case round =>
    rintro j _ hj - ⟨ad, μ'', rfl, hr, hfirst, hc⟩
    have hread := pre.read hr hj
    have hk := pre.key_lt hj
    have hcell := hc _ hk
    have hle : cntEq (clsKey x.RAB) (clsKey x.RAB j) j ≤ j := Nat.count_le _
    have haddr :
        ((x.cls : ℤ) + ((clsKey x.RAB j : ℤ) + 1)).toNat = x.cls + (clsKey x.RAB j + 1) := by
      omega
    -- ad := cls + rab[i] + 1
    light_set (x.cls + (clsKey x.RAB j + 1) : ℕ) using hread
    -- mem[ad] := mem[ad] + 1
    refine Ends.storeTo (x.cls + (clsKey x.RAB j + 1))
      (cntEq (clsKey x.RAB) (clsKey x.RAB j) j + 1 : ℕ)
      ⟨by simp, _, _, by rw [update_frame_setLocal]; rfl, hr.update ⟨by omega, by omega⟩ _,
        (Function.update_of_ne (by omega) _ _).trans hfirst, fun t ht => ?_⟩
      (by light_side [haddr, hcell])
    rw [cntEq_succ]
    by_cases e : clsKey x.RAB j = t
    · subst e
      rw [if_pos rfl, Function.update_self]
    · rw [if_neg e, Function.update_of_ne (by omega)]
      exact hc t ht

/-- cls[t] += cls[t - 1] for t = 1, …, p. -/
theorem clsPrefix_ends (pre : ClassesPre lim μ x) (h : ClsState μ x (ClsCounted x) σ) :
    Ends lim P d clsPrefix σ (25 * x.p + 8) (ClsState μ x (ClsStarts x)) := by
  obtain ⟨i, ad, row, col, pl, μ', rfl, hrest, hfirst, hc⟩ := h
  light_facts pre
  -- i := 1
  light_set (1 : ℕ)
  -- while i ≤ p; before round j the counter is j + 1, and the cells up to j hold the starts
  refine Ends.whileConst (fun j σ => ∃ μ'' : ℕ → ℤ,
      σ = ⟨frame (x.locals (j + 1 : ℕ) ad row col pl), μ''⟩ ∧ x.Same μ μ'' ∧
      (∀ t ≤ j, μ'' (x.cls + t) = (cntLt (clsKey x.RAB) t (x.n * x.n) : ℕ)) ∧
      ∀ t < x.p, j ≤ t → μ'' (x.cls + (t + 1)) = (cntEq (clsKey x.RAB) t (x.n * x.n) : ℕ)) x.p 19
    ?start ?round ?done (by light_time)
  case start =>
    refine ⟨μ', rfl, hrest, fun t ht => ?_, fun t ht _ => hc t ht⟩
    obtain rfl : t = 0 := by omega
    simpa [cntLt] using hfirst
  case done =>
    rintro _ ⟨μ'', rfl, hr, hs, -⟩
    exact ⟨by light_side, by light_side, _, ad, row, col, pl, μ'', rfl, hr, hs⟩
  case round =>
    rintro j _ hj ⟨μ'', rfl, hr, hs, hc⟩
    have hprev := hs j le_rfl
    have hcell := hc j hj le_rfl
    have hle : cntLt (clsKey x.RAB) (j + 1) (x.n * x.n) ≤ x.n * x.n := cntLt_le _ _ _
    have hsum := cntLt_succ_left (clsKey x.RAB) j (x.n * x.n)
    have haddr : ((x.cls : ℤ) + ((j : ℤ) + 1)).toNat = x.cls + (j + 1) := by omega
    have haddr' : ((x.cls : ℤ) + ((j : ℤ) + 1) - 1).toNat = x.cls + j := by omega
    refine ⟨by light_side, by light_side, ?_⟩
    -- cls[i] := cls[i] + cls[i - 1]
    refine Ends.storeToThen (x.cls + (j + 1)) (cntLt (clsKey x.RAB) (j + 1) (x.n * x.n) : ℕ) ?_
      (by light_side [haddr, haddr', hprev, hcell])
    -- i := i + 1
    light_set (j + 1 + 1 : ℕ)
    refine ⟨_, rfl, hr.update ⟨by omega, by omega⟩ _, fun t ht => ?_,
      fun t ht hjt => (Function.update_of_ne (by omega) _ _).trans (hc t ht (by omega))⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le ht) with ht | rfl
    · exact (Function.update_of_ne (by omega) _ _).trans (hs t (by omega))
    · exact Function.update_self ..

/-- After the fourth phase: cur holds the starts as well. -/
def ClsCopied (x : ClassesArgs) (μ' : ℕ → ℤ) : Prop :=
  ClsStarts x μ' ∧ ∀ t < x.p, μ' (x.cur + t) = (cntLt (clsKey x.RAB) t (x.n * x.n) : ℕ)

open Classes in
/-- cur[t] := cls[t] for t < p. -/
theorem clsCopy_ends (pre : ClassesPre lim μ x) (h : ClsState μ x (ClsStarts x) σ) :
    Ends lim P d clsCopy σ (16 * x.p + 6) (ClsState μ x (ClsCopied x)) := by
  obtain ⟨i, ad, row, col, pl, μ', rfl, hrest, hs⟩ := h
  light_facts pre
  refine Ends.pass (x := Prime) (y := Cur) (dst := x.cur) (n := x.p)
    (fun t => (cntLt (clsKey x.RAB) t (x.n * x.n) : ℕ)) (fun j hj => ?_) ?_ hw (by omega) rfl rfl
  · have hcell := (wrote_rest (μ := μ') (dst := x.cur) (j := j)
      (f := fun t => (cntLt (clsKey x.RAB) t (x.n * x.n) : ℕ)) (a := x.cls + j) (by omega)).trans
      (hs j (by omega))
    simp [Limits.Addr, abs_le, hcell]
    omega
  · rw [update_frame_setLocal]
    exact ⟨_, ad, row, col, pl, _, rfl,
      hrest.trans ((sameOutside_wrote le_rfl).mono (by omega) (by omega)),
      fun t ht => (wrote_rest (by omega)).trans (hs t ht), fun t ht => wrote_done ht⟩

/-- While the pairs are placed, before the pair number i: cls holds the starts, cur the next free
place of each class, and the pairs before i stand at their places. -/
structure ClsPlaced (x : ClassesArgs) (i : ℕ) (μ' : ℕ → ℤ) : Prop where
  keep : ClsStarts x μ'
  next : ∀ t < x.p,
    μ' (x.cur + t) = ((cntLt (clsKey x.RAB) t (x.n * x.n) + cntEq (clsKey x.RAB) t i : ℕ) : ℤ)
  done : ∀ j < i, μ' (x.qi + sortPos (clsKey x.RAB) (x.n * x.n) j) = (j / x.n : ℕ) ∧
    μ' (x.qj + sortPos (clsKey x.RAB) (x.n * x.n) j) = (j % x.n : ℕ)

omit hw in
/-- **The pair number i is placed**: its row and its column are written to its place, and the next
free place of its class moves on. -/
theorem ClsPlaced.step (pre : ClassesPre lim μ x) {i : ℕ} (hi : i < x.n * x.n)
    (h : ClsPlaced x i μ') :
    ClsPlaced x (i + 1)
      (Function.update (Function.update (Function.update μ'
        (x.qi + sortPos (clsKey x.RAB) (x.n * x.n) i) (i / x.n : ℕ))
        (x.qj + sortPos (clsKey x.RAB) (x.n * x.n) i) (i % x.n : ℕ))
        (x.cur + clsKey x.RAB i) (sortPos (clsKey x.RAB) (x.n * x.n) i + 1 : ℕ)) := by
  light_facts pre
  have hk := pre.key_lt hi
  have hpos := sortPos_lt (clsKey x.RAB) hi
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun j hj => ?_⟩
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact h.keep t ht
  · rw [cntEq_succ]
    by_cases e : clsKey x.RAB i = t
    · subst e
      rw [Function.update_self, if_pos rfl, sortPos, Nat.add_assoc]
    · rw [if_neg e, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact h.next t ht
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · have hne : sortPos (clsKey x.RAB) (x.n * x.n) j ≠ sortPos (clsKey x.RAB) (x.n * x.n) i :=
        fun e => absurd (eq_of_sortPos_eq (by omega) hi e) (by omega)
      have hlt := sortPos_lt (clsKey x.RAB) (show j < x.n * x.n by omega)
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact h.done j hj
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self, Function.update_of_ne (by omega), Function.update_self]
      exact ⟨rfl, rfl⟩

/-- **The pair number i is written to its place.** -/
theorem clsPlaceOne_ends (pre : ClassesPre lim μ x) {i : ℕ} (hi : i < x.n * x.n) (ad pl : ℤ)
    (hrest : x.Same μ μ') (h : ClsPlaced x i μ') :
    Ends lim P d clsPlaceOne ⟨frame (x.locals i ad (i / x.n : ℕ) (i % x.n : ℕ) pl), μ'⟩ 25
      fun σ' => ∃ (ad' pl' : ℤ) (μ'' : ℕ → ℤ),
        σ' = ⟨frame (x.locals i ad' (i / x.n : ℕ) (i % x.n : ℕ) pl'), μ''⟩ ∧
          x.Same μ μ'' ∧ ClsPlaced x (i + 1) μ'' := by
  light_facts pre
  have hread := pre.read hrest hi
  have hk := pre.key_lt hi
  have hpos : sortPos (clsKey x.RAB) (x.n * x.n) i < x.n * x.n := sortPos_lt (clsKey x.RAB) hi
  have hcell : μ' (x.cur + clsKey x.RAB i) = (sortPos (clsKey x.RAB) (x.n * x.n) i : ℕ) :=
    h.next _ hk
  have hrow := Nat.div_le_self i x.n
  have hcol := Nat.mod_le i x.n
  have hstep := h.step pre hi
  have hrest' := ((hrest.update (b := x.qi + sortPos (clsKey x.RAB) (x.n * x.n) i)
    ⟨by omega, by omega⟩ (i / x.n : ℕ)).update (b := x.qj + sortPos (clsKey x.RAB) (x.n * x.n) i)
    ⟨by omega, by omega⟩ (i % x.n : ℕ)).update (b := x.cur + clsKey x.RAB i) ⟨by omega, by omega⟩
    (sortPos (clsKey x.RAB) (x.n * x.n) i + 1 : ℕ)
  generalize i / x.n = row at *
  generalize i % x.n = col at *
  -- ad := cur + rab[i]; pl := mem[ad]
  light_set (x.cur + clsKey x.RAB i : ℕ) using hread
  light_set (sortPos (clsKey x.RAB) (x.n * x.n) i : ℕ) using hcell
  -- qi[pl] := row; qj[pl] := col; mem[ad] := pl + 1
  light_store (x.qi + sortPos (clsKey x.RAB) (x.n * x.n) i) (row : ℕ)
  light_store (x.qj + sortPos (clsKey x.RAB) (x.n * x.n) i) (col : ℕ)
  light_store (x.cur + clsKey x.RAB i) (sortPos (clsKey x.RAB) (x.n * x.n) i + 1 : ℕ)
  exact ⟨_, _, _, rfl, hrest', hstep⟩

/-- All pairs go to their places. -/
theorem clsPlace_ends (pre : ClassesPre lim μ x) (h : ClsState μ x (ClsCopied x) σ) :
    Ends lim P d clsPlace σ (47 * (x.n * x.n) + 10) (ClsState μ x (ClsPlaced x (x.n * x.n))) := by
  obtain ⟨i, ad, row, col, pl, μ', rfl, hrest, hs, hcur⟩ := h
  light_facts pre
  -- row := 0; col := 0
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- for i < nn
  refine Ends.for (fun j σ => ∃ (ad pl : ℤ) (μ'' : ℕ → ℤ),
      σ = ⟨frame (x.locals j ad (j / x.n : ℕ) (j % x.n : ℕ) pl), μ''⟩ ∧
        x.Same μ μ'' ∧ ClsPlaced x j μ'') (x.n * x.n) 39
    ?start ?round ?done ?bound
  case start =>
    exact ⟨ad, pl, μ', by rw [update_frame_setLocal, Nat.zero_div, Nat.zero_mod]; rfl, hrest, hs,
      fun t ht => by simpa [cntEq] using hcur t ht, fun j hj => absurd hj (by omega)⟩
  case bound =>
    rintro j _ - - ⟨ad, pl, μ'', rfl, -⟩
    simp
  case done =>
    rintro _ - ⟨ad, pl, μ'', rfl, hr, hp⟩
    exact ⟨_, ad, _, _, pl, μ'', rfl, hr, hp⟩
  case round =>
    rintro j _ hj - ⟨ad, pl, μ'', rfl, hr, hp⟩
    have hn : 0 < x.n := Nat.pos_of_ne_zero fun e => by simp [e] at hj
    have hnn : x.n ≤ x.n * x.n := Nat.le_mul_of_pos_left x.n hn
    refine Ends.next 25 ((clsPlaceOne_ends hw pre hj ad pl hr hp).mono le_rfl ?_)
    rintro _ ⟨ad', pl', μ₃, rfl, hr', hp'⟩
    refine Ends.nextPair ?_ hn (by omega) (by omega) rfl rfl rfl
    exact ⟨by simp, ad', pl', μ₃, by rw [update_frame_setLocal]; rfl, hr', hp'⟩

end phases

open Classes in
/-- **classes** writes the starts of the classes and the rows and columns of the pairs, class after
class. -/
theorem classes_meets {pClasses : ℕ} (hP : P[pClasses]? = some classesBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (x : ClassesArgs) (μ : ℕ → ℤ) (pre : ClassesPre lim μ x) :
    Meets lim P pClasses d x.vals μ (tClasses x.n x.p) fun _ μ' =>
      SegN μ' x.cls (classStarts x.n x.p x.RAB) ∧ SegN μ' x.qi (queryRows x.n x.p x.RAB) ∧
        SegN μ' x.qj (queryCols x.n x.p x.RAB) ∧ x.Same μ μ' := by
  refine .of_body hP ?_
  light_facts pre
  unfold tClasses
  -- pairs := n * n
  light_set (x.n * x.n : ℕ)
  have h0 : ClsState μ x (fun _ => True) ⟨frame (setLocal x.vals Pairs (x.n * x.n : ℕ)), μ⟩ :=
    ⟨0, 0, 0, 0, 0, μ, by rw [← frame_append_zeros _ 5]; rfl, .refl, trivial⟩
  -- the five phases
  refine Ends.next _ ((clsZero_ends hw pre h0).mono le_rfl fun _ h1 => ?_)
  refine Ends.next _ ((clsCount_ends hw pre h1).mono le_rfl fun _ h2 => ?_)
  refine Ends.next _ ((clsPrefix_ends hw pre h2).mono le_rfl fun _ h3 => ?_)
  refine Ends.next _ ((clsCopy_ends hw pre h3).mono le_rfl fun _ h4 => ?_)
  light_piece (clsPlace_ends hw pre h4) with _ ⟨_, _, _, _, _, μ', rfl, hrest, hp⟩
  have hkeys : ∀ j < x.n * x.n, clsKey x.RAB j < x.p := fun j hj => pre.key_lt hj
  refine ⟨fun t ht => ?_, segN_map_sortedIdx hkeys _ fun j hj => (hp.done j hj).1,
    segN_map_sortedIdx hkeys _ fun j hj => (hp.done j hj).2, hrest⟩
  have hl : t < (classStarts x.n x.p x.RAB).length := by simpa using ht
  have ht' : t < x.p + 1 := by simpa [classStarts] using hl
  rw [List.getElem_map, ← List.getD_eq_getElem _ 0 hl, getD_classStarts x.n x.p x.RAB (by omega)]
  exact hp.keep t (by omega)

end Light.Sec3

end
end

section

/-!
# The table of the chunks

Proof of Theorem 17: "cut it into chunks of at most n²/√D query pairs".  chunks(cls, p, cap, cr, cl,
cw) goes through the `p` classes, whose starts are in the `p + 1` cells from `cls`, cuts each of
them into chunks of at most `cap` places, and writes the residues, the starts and the lengths of the
chunks to `cr`, `cl` and `cw`; the residue of a chunk is the number `rho < p` of its class.  It
returns the number of chunks (`chunks_meets`).  The proof follows the program: one chunk
(`chunksRound_runs`), the chunks of one class (`chunksClass_ends`), all classes.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Chunks

/-- The locals of `chunks`.  The arguments: the address of the starts of the classes, the number `p`
of classes, the largest size `cap` of a chunk, and the addresses of the three tables.  Then the
residue, the start of the next chunk, the end of the class, the number of chunks so far, and the
length of the chunk. -/
abbrev Cls : ℕ := 0
@[inherit_doc Cls] abbrev Num : ℕ := 1
@[inherit_doc Cls] abbrev Cap : ℕ := 2
@[inherit_doc Cls] abbrev TabR : ℕ := 3
@[inherit_doc Cls] abbrev TabL : ℕ := 4
@[inherit_doc Cls] abbrev TabW : ℕ := 5
@[inherit_doc Cls] abbrev Rho : ℕ := 6
@[inherit_doc Cls] abbrev Pos : ℕ := 7
@[inherit_doc Cls] abbrev End : ℕ := 8
@[inherit_doc Cls] abbrev Cnt : ℕ := 9
@[inherit_doc Cls] abbrev Len : ℕ := 10

end Chunks

open Chunks in
/-- One chunk: len := min(cap, end - pos); the three tables get (rho, pos, len) at place cnt;
cnt := cnt + 1; pos := pos + len. -/
def chunksRound : Stmt :=
  .set Len (v End -' v Pos) ;;
  .ite (v Cap <' v Len) (.set Len (v Cap)) .skip ;;
  .store (v TabR +' v Cnt) (v Rho) ;;
  .store (v TabL +' v Cnt) (v Pos) ;;
  .store (v TabW +' v Cnt) (v Len) ;;
  .set Cnt (v Cnt +' k 1) ;;
  .set Pos (v Pos +' v Len)

open Chunks in
/-- The chunks of the class rho: pos := cls[rho]; end := cls[rho + 1]; while pos < end: one
chunk. -/
def chunksClass : Stmt :=
  .set Pos (M (v Cls +' v Rho)) ;;
  .set End (M (v Cls +' v Rho +' k 1)) ;;
  .while (v Pos <' v End) chunksRound

open Chunks in
/-- chunks(cls, p, cap, cr, cl, cw). -/
def chunksBody : Stmt :=
  .set Rho (k 0) ;;
  .set Cnt (k 0) ;;
  .while (v Rho <' v Num) (chunksClass ;; .set Rho (v Rho +' k 1)) ;;
  .set 0 (v Cnt)

/-- The time of chunks, for p classes and nCh chunks. -/
def tChunks (p nCh : ℕ) : ℕ := 37 * nCh + 24 * p + 10

/-- The arguments of chunks; the room `R` of each of the three tables; the list `C` of the starts of
the classes, which stands at `cls`, and a bound `B` on them. -/
structure ChunksArgs : Type where
  (cls p cap cr cl cw : ℕ)
  (R B : ℕ) (C : List ℕ)

/-- The values of the arguments of chunks. -/
abbrev ChunksArgs.vals (x : ChunksArgs) : List ℤ := [x.cls, x.p, x.cap, x.cr, x.cl, x.cw]

/-- The locals of chunks: the arguments and the five locals that change. -/
abbrev ChunksArgs.locals (x : ChunksArgs) (rho pos hi cnt len : ℤ) : List ℤ :=
  [x.cls, x.p, x.cap, x.cr, x.cl, x.cw, rho, pos, hi, cnt, len]

/-- The table that chunks writes. -/
abbrev ChunksArgs.table (x : ChunksArgs) : List Chunk := chunkTabOf x.p x.cap x.C

/-- Only cells of the three tables have changed. -/
abbrev ChunksArgs.Same (x : ChunksArgs) (μ μ' : ℕ → ℤ) : Prop :=
  SameOutside3 μ μ' x.cr x.R x.cl x.R x.cw x.R

/-- What chunks assumes: the starts, at most B, at cls; room for R chunks in each of the three
tables; the areas lie apart and inside the memory. -/
structure ChunksPre (lim : Limits) (μ : ℕ → ℤ) (x : ChunksArgs) : Prop where
  seg : SegN μ x.cls x.C
  len : x.C.length = x.p + 1
  le : ∀ s ∈ x.C, s ≤ x.B
  room : (chunkTabOf x.p x.cap x.C).length ≤ x.R
  hcap : 1 ≤ x.cap := by light_arith
  hB : x.B < lim.space := by light_arith
  cls_le : x.cls + (x.p + 1) < lim.space := by light_arith
  cr_le : x.cr + x.R < lim.space := by light_arith
  cl_le : x.cl + x.R < lim.space := by light_arith
  cw_le : x.cw + x.R < lim.space := by light_arith
  cls_cr : Apart x.cls (x.p + 1) x.cr x.R := by light_arith
  cls_cl : Apart x.cls (x.p + 1) x.cl x.R := by light_arith
  cls_cw : Apart x.cls (x.p + 1) x.cw x.R := by light_arith
  cr_cl : Apart x.cr x.R x.cl x.R := by light_arith
  cr_cw : Apart x.cr x.R x.cw x.R := by light_arith
  cl_cw : Apart x.cl x.R x.cw x.R := by light_arith

/-! ## The pure side -/

section pure

/-- A class of `hi - lo` places has `⌈(hi - lo)/cap⌉` chunks. -/
theorem length_chunksOf (cap lo hi rho : ℕ) :
    (chunksOf cap lo hi rho).length = (hi - lo) ⌈/⌉ cap := by
  simp [chunksOf]

/-- The chunks of the class number rho. -/
def chunkRow (cap : ℕ) (C : List ℕ) (rho : ℕ) : List Chunk :=
  chunksOf cap (C.getD rho 0) (C.getD (rho + 1) 0) rho

theorem length_chunkRow (cap : ℕ) (C : List ℕ) (rho : ℕ) :
    (chunkRow cap C rho).length = (C.getD (rho + 1) 0 - C.getD rho 0) ⌈/⌉ cap :=
  length_chunksOf _ _ _ _

/-- The table when the classes before rho and i chunks of the class rho have been handled. -/
def tabAt (cap : ℕ) (C : List ℕ) (rho i : ℕ) : List Chunk :=
  (List.range rho).flatMap (chunkRow cap C) ++ (chunkRow cap C rho).take i

/-- At the start the table is empty. -/
theorem tabAt_zero_zero (cap : ℕ) (C : List ℕ) : tabAt cap C 0 0 = [] := by simp [tabAt]

/-- After all classes the table is complete. -/
theorem tabAt_end (p cap : ℕ) (C : List ℕ) : tabAt cap C p 0 = chunkTabOf p cap C := by
  rw [tabAt, List.take_zero, List.append_nil]
  rfl

/-- After the last chunk of a class the next class begins. -/
theorem tabAt_row (cap : ℕ) (C : List ℕ) (rho : ℕ) :
    tabAt cap C rho ((C.getD (rho + 1) 0 - C.getD rho 0) ⌈/⌉ cap)
      = tabAt cap C (rho + 1) 0 := by
  rw [tabAt, ← length_chunkRow, List.take_length, tabAt, List.range_succ, List.flatMap_append]
  simp

/-- One more chunk of the class `rho`. -/
theorem tabAt_succ (cap : ℕ) (C : List ℕ) (rho : ℕ) {i : ℕ}
    (hi : i < (C.getD (rho + 1) 0 - C.getD rho 0) ⌈/⌉ cap) :
    tabAt cap C rho (i + 1) = tabAt cap C rho i ++
      [⟨rho, C.getD rho 0 + i * cap, min cap (C.getD (rho + 1) 0 - C.getD rho 0 - i * cap)⟩] := by
  have hrow : i < (chunkRow cap C rho).length := by rw [length_chunkRow]; exact hi
  rw [tabAt, tabAt, ← List.take_append_getElem hrow, List.append_assoc]
  simp [chunkRow, chunksOf]

/-- As long as a chunk is missing, the table is shorter than the complete one. -/
theorem length_tabAt_lt {p cap : ℕ} (C : List ℕ) {rho i : ℕ} (hrho : rho < p)
    (hi : i < (C.getD (rho + 1) 0 - C.getD rho 0) ⌈/⌉ cap) :
    (tabAt cap C rho i).length < (chunkTabOf p cap C).length := by
  have hrow := length_chunkRow cap C rho
  have hrows :=
    List.sum_map_range_mono (fun r => (chunkRow cap C r).length) (show rho + 1 ≤ p by omega)
  rw [List.range_succ, List.map_append, List.sum_append] at hrows
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hrows
  have hall : (chunkTabOf p cap C).length
      = ((List.range p).map fun r => (chunkRow cap C r).length).sum := by
    rw [chunkTabOf, List.length_flatMap]
    rfl
  rw [hall, tabAt, List.length_append, List.length_flatMap, List.length_take]
  omega

/-- The time of the rounds, added up: 37 steps for each chunk and 24 for each class. -/
theorem sum_chunks_rounds (cap : ℕ) (C : List ℕ) (q : ℕ) :
    ∑ rho ∈ Finset.range q, (4 + (37 * ((C.getD (rho + 1) 0 - C.getD rho 0) ⌈/⌉ cap) + 20))
      = 37 * (tabAt cap C q 0).length + 24 * q := by
  induction q with
  | zero => simp [tabAt]
  | succ q ih =>
    have hrow : (tabAt cap C (q + 1) 0).length
        = (tabAt cap C q 0).length + (C.getD (q + 1) 0 - C.getD q 0) ⌈/⌉ cap := by
      rw [← tabAt_row cap C q]
      simp [tabAt, length_chunkRow]
    rw [Finset.sum_range_succ, ih, hrow]
    omega

end pure

/-! ## The tables in the memory -/

variable {μ μ' : ℕ → ℤ} {x : ChunksArgs}

/-- The three tables hold the list T, and nothing else has changed. -/
structure TabInv (μ μ' : ℕ → ℤ) (x : ChunksArgs) (T : List Chunk) : Prop where
  sr : SegN μ' x.cr (T.map (·.residue))
  sl : SegN μ' x.cl (T.map (·.start))
  sw : SegN μ' x.cw (T.map (·.len))
  same : x.Same μ μ'

/-- One more chunk: each table gets one more entry, and the writes to the other two tables do not
touch it. -/
theorem TabInv.push {T : List Chunk} (h : TabInv μ μ' x T) (pre : ChunksPre lim μ x)
    (hlen : T.length < x.R) (c : Chunk) :
    TabInv μ (Function.update (Function.update (Function.update μ' (x.cr + T.length) c.residue)
      (x.cl + T.length) c.start) (x.cw + T.length) c.len) x (T ++ [c]) := by
  light_facts pre
  have hr := h.sr.snoc c.residue
  have hl :=
    SegN.snoc (h.sl.update_out (b := x.cr + T.length) (by simp; omega) (c.residue : ℤ)) c.start
  have hw := SegN.snoc
    ((h.sw.update_out (b := x.cr + T.length) (by simp; omega) (c.residue : ℤ)).update_out
      (b := x.cl + T.length) (by simp; omega) (c.start : ℤ)) c.len
  simp only [List.length_map] at hr hl hw
  refine ⟨?_, ?_, ?_, fun b hb => ?_⟩
  · rw [List.map_append]
    exact (hr.update_out (by simp; omega) _).update_out (by simp; omega) _
  · rw [List.map_append]
    exact hl.update_out (by simp; omega) _
  · rw [List.map_append]
    exact hw
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact h.same b hb

/-- A start of a class, read from a memory in which only the tables have changed. -/
theorem ChunksPre.start (pre : ChunksPre lim μ x) (hsame : x.Same μ μ') {t : ℕ} (ht : t ≤ x.p) :
    μ' (x.cls + t) = ((x.C.getD t 0 : ℕ) : ℤ) ∧ x.C.getD t 0 ≤ x.B := by
  light_facts pre
  have hlen : t < x.C.length := by omega
  rw [hsame _ ⟨by omega, by omega, by omega⟩, pre.seg.read hlen]
  exact ⟨rfl, by rw [List.getD_eq_getElem _ 0 hlen]; exact pre.le _ (List.getElem_mem hlen)⟩

/-! ## The program -/

variable (hw : (lim.space : ℤ) ≤ lim.word)

include hw

/-- One chunk. -/
theorem chunksRound_runs {rho pos hi cnt : ℕ} {len : ℤ} (hpos : pos < hi) (hhi : hi < lim.space)
    (hr : x.cr + cnt < lim.space) (hl : x.cl + cnt < lim.space) (hc : x.cw + cnt < lim.space) :
    chunksRound.Runs lim ⟨frame (x.locals rho pos hi cnt len), μ'⟩
      (· = ⟨frame (x.locals rho (pos + min x.cap (hi - pos) : ℕ) hi (cnt + 1 : ℕ)
          (min x.cap (hi - pos) : ℕ)),
        Function.update (Function.update (Function.update μ' (x.cr + cnt) rho) (x.cl + cnt) pos)
          (x.cw + cnt) (min x.cap (hi - pos) : ℕ)⟩) := by
  by_cases hcap : x.cap < hi - pos
  · have htest : (x.cap : ℤ) < (hi : ℤ) - pos := by omega
    rw [show min x.cap (hi - pos) = x.cap by omega]
    exact ⟨by light_side [chunksRound, update_frame_setLocal, htest],
      by simp [chunksRound, update_frame_setLocal, htest]⟩
  · have htest : ¬ (x.cap : ℤ) < (hi : ℤ) - pos := by omega
    rw [show min x.cap (hi - pos) = hi - pos by omega]
    exact ⟨by light_side [chunksRound, update_frame_setLocal, htest],
      by simp [chunksRound, update_frame_setLocal, htest, Nat.cast_sub hpos.le]⟩

/-- The state of `chunks` when the residue is `rho` and the three tables hold the list `T`. -/
def ChunksInv (μ : ℕ → ℤ) (x : ChunksArgs) (rho : ℕ) (T : List Chunk) (σ : State) : Prop :=
  ∃ (pos hi len : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (x.locals rho pos hi T.length len), μ'⟩ ∧ TabInv μ μ' x T

/-- The chunks of one class. -/
theorem chunksClass_ends {rho : ℕ} {σ : State} (pre : ChunksPre lim μ x) (hrho : rho < x.p)
    (hσ : ChunksInv μ x rho (tabAt x.cap x.C rho 0) σ) :
    Ends lim P d chunksClass σ (37 * ((x.C.getD (rho + 1) 0 - x.C.getD rho 0) ⌈/⌉ x.cap) + 16)
      (ChunksInv μ x rho (tabAt x.cap x.C (rho + 1) 0)) := by
  obtain ⟨pos₀, end₀, len₀, μ', rfl, hT⟩ := hσ
  light_facts pre
  have hroom : x.table.length ≤ x.R := pre.room
  obtain ⟨hreadLo, hloB⟩ := pre.start hT.same (show rho ≤ x.p by omega)
  obtain ⟨hreadHi, hhiB⟩ := pre.start hT.same (show rho + 1 ≤ x.p by omega)
  have hsucc := fun i hlt => tabAt_succ x.cap x.C rho (i := i) hlt
  have hlenlt : ∀ i, i < (x.C.getD (rho + 1) 0 - x.C.getD rho 0) ⌈/⌉ x.cap →
      (tabAt x.cap x.C rho i).length < x.table.length := fun i hlt => length_tabAt_lt x.C hrho hlt
  have hiff : ∀ i, i < (x.C.getD (rho + 1) 0 - x.C.getD rho 0) ⌈/⌉ x.cap ↔
      i * x.cap < x.C.getD (rho + 1) 0 - x.C.getD rho 0 := fun i => Nat.lt_ceilDiv_iff pre.hcap
  rw [← tabAt_row x.cap x.C rho]
  generalize x.C.getD rho 0 = lo at *
  generalize x.C.getD (rho + 1) 0 = hi at *
  generalize (hi - lo) ⌈/⌉ x.cap = rounds at *
  have haddr : ((x.cls : ℤ) + rho + 1).toNat = x.cls + (rho + 1) := by omega
  -- pos := cls[rho]; end := cls[rho + 1]
  light_set lo using hreadLo
  light_set hi using haddr, hreadHi
  -- while pos < end.  Before round i, the first i chunks of the class are in the tables.
  refine Ends.whileBlock (fun i σ => ∃ (len : ℤ) (μ₁ : ℕ → ℤ),
    σ = ⟨frame (x.locals rho (lo + min (i * x.cap) (hi - lo) : ℕ) hi
      (tabAt x.cap x.C rho i).length len), μ₁⟩ ∧
    TabInv μ μ₁ x (tabAt x.cap x.C rho i)) rounds ?start ?round ?done
    (by simp [chunksRound]; omega)
  case start => exact ⟨len₀, μ', by simp, hT⟩
  case round =>
    rintro i _ hround ⟨len, μ₁, rfl, hT₁⟩
    have hlt : i * x.cap < hi - lo := (hiff i).1 hround
    have hlen := hlenlt i hround
    have hpush := hT₁.push pre (by omega) ⟨rho, lo + i * x.cap, min x.cap (hi - lo - i * x.cap)⟩
    rw [← hsucc i hround] at hpush
    rw [show lo + min (i * x.cap) (hi - lo) = lo + i * x.cap by omega]
    refine ⟨by simp, by simp; omega, (chunksRound_runs hw (by omega) (by omega) (by omega)
      (by omega) (by omega)).mono ?_⟩
    rintro _ rfl
    have hleft : hi - (lo + i * x.cap) = hi - lo - i * x.cap := by omega
    have hnext : lo + i * x.cap + min x.cap (hi - lo - i * x.cap) =
        lo + min ((i + 1) * x.cap) (hi - lo) := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hlength : (tabAt x.cap x.C rho (i + 1)).length = (tabAt x.cap x.C rho i).length + 1 := by
      rw [hsucc i hround, List.length_append, List.length_singleton]
    exact ⟨(min x.cap (hi - lo - i * x.cap) : ℕ), _, by rw [hleft, hnext, hlength], hpush⟩
  case done =>
    rintro _ ⟨len, μ₁, rfl, hT₁⟩
    have hge : ¬ rounds * x.cap < hi - lo := fun h => absurd ((hiff rounds).2 h) (lt_irrefl _)
    exact ⟨by simp, by simp; omega, _, _, _, _, rfl, hT₁⟩

omit hw in
/-- **chunks** writes the table of the chunks and returns their number. -/
theorem chunks_meets {pChunks : ℕ} (hP : P[pChunks]? = some chunksBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (x : ChunksArgs) (μ : ℕ → ℤ) (pre : ChunksPre lim μ x) :
    Meets lim P pChunks d x.vals μ (tChunks x.p x.table.length) fun r μ' =>
      r = (x.table.length : ℕ) ∧ SegN μ' x.cr (x.table.map (·.residue)) ∧
        SegN μ' x.cl (x.table.map (·.start)) ∧ SegN μ' x.cw (x.table.map (·.len)) ∧
        x.Same μ μ' := by
  refine .of_body hP ?_
  light_facts pre
  have hsum := sum_chunks_rounds x.cap x.C x.p
  rw [tabAt_end, ← ChunksArgs.table] at hsum
  unfold tChunks
  -- rho := 0; cnt := 0
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- while rho < p
  refine Ends.next _ (Ends.while (fun rho σ => ChunksInv μ x rho (tabAt x.cap x.C rho 0) σ) x.p
    (fun rho => 37 * ((x.C.getD (rho + 1) 0 - x.C.getD rho 0) ⌈/⌉ x.cap) + 20) ?start ?round ?done)
    (by simp only [Cond.cost, Expr.cost, Nat.reduceAdd]; omega)
  case start =>
    refine ⟨0, 0, 0, μ, ?_, by simp [tabAt_zero_zero, SegN], by simp [tabAt_zero_zero, SegN],
      by simp [tabAt_zero_zero, SegN], .refl⟩
    simpa [tabAt_zero_zero] using
      (frame_append_zeros [(x.cls : ℤ), x.p, x.cap, x.cr, x.cl, x.cw, 0, 0, 0, 0] 1).symm
  case round =>
    rintro rho σ hrho hσ
    have hclass := chunksClass_ends (P := P) (d := d) hw pre hrho hσ
    obtain ⟨pos, hi, len, μ', rfl, -⟩ := hσ
    -- the chunks of the class rho; then rho := rho + 1
    refine ⟨by simp, by simp; omega, Ends.next _ (hclass.mono le_rfl ?_) (by omega)⟩
    rintro _ ⟨pos₁, hi₁, len₁, μ₁, rfl, hT⟩
    light_set (rho + 1 : ℕ)
    exact ⟨pos₁, hi₁, len₁, μ₁, by simp, hT⟩
  case done =>
    rintro _ ⟨pos, hi, len, μ', rfl, hT⟩
    rw [tabAt_end] at hT
    -- return cnt
    exact ⟨by simp, by simp, Ends.setTo ((tabAt x.cap x.C x.p 0).length : ℕ)
      ⟨by simp [tabAt_end], hT.sr, hT.sl, hT.sw, hT.same⟩ (by simp)
      (by simp only [Cond.cost, Expr.cost, Nat.reduceAdd]; omega)⟩

end Light.Sec3

end
end

section

/-!
# Corollary 15: counting triangles with the thin matrix product, and detecting with counting

Two steps of the proof of Corollary 15, with "the problem is solved in time T" read as
`ThinSolvedIn` and `LopSolvedIn`.

* `Claim.LopCountFromThinProduct`: "Apply Theorem 5 with N = n to the two biadjacency matrices".  An
  instance of #Lop-AE-SparseTri is given by its two biadjacency matrices, so a solver of the thin
  matrix product is a solver of #Lop-AE-SparseTri as it stands, called with U = 1, where U, the
  fourth argument and parameter, is the bound on the entries of the matrices
  (`solvesN_count_of_thin`, `claim_lopCountFromThinProduct`).
* `Claim.LopDetectFromCount`: the counts "are nonzero exactly for the query pairs that lie in a
  triangle".  One more procedure calls the counting solver and replaces every nonzero count by 1
  (`detect_spec`, `claim_lopDetectFromCount`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {d : ℕ}

namespace LopHosts

/-! ## Bounds -/

/-- One more parameter with the value 1 costs a factor `2^e`. -/
theorem polyBound_snoc_one (s e : ℕ) (ps : List ℕ) :
    polyBound s e (ps ++ [1]) = polyBound (s + e) e ps := by
  simp only [polyBound, List.map_append, List.map_cons, List.map_nil, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one,
    mul_pow, pow_add]
  norm_num
  ring

/-- Twice the bound leaves room for one more. -/
theorem polyBound_le_succ (s e : ℕ) (ps : List ℕ) :
    polyBound s e ps + 1 ≤ polyBound (1 + s) e ps := by
  have h1 := one_le_polyBound s e ps
  rw [← polyBound_mul]
  omega

/-! ## Counting with the thin matrix product -/

/-- A solver of the thin matrix product solves #Lop-AE-SparseTri. -/
theorem solvesN_count_of_thin {P : Program} {p : ℕ} {Tn : List ℕ → ℕ} {need : List ℕ → Need}
    (h : SolvesN thinTask P p Tn need) :
    SolvesN lopCountTask P p (fun ps => Tn (ps ++ [1])) fun ps => need (ps ++ [1]) := by
  obtain ⟨body, hp, hb⟩ := h
  refine ⟨body, hp, fun R lim d x μ fr hpre hok => ?_⟩
  obtain ⟨h1, -, h3⟩ := hpre
  have hpars : thinTask.pars x = lopCountTask.pars x ++ [1] := by
    simp only [thinTask, lopCountTask, List.cons_append, List.nil_append]
    rw [h3]
  have hrun := hb R lim d x μ fr h1 (hpars ▸ hok)
  rwa [hpars] at hrun

/-- A polynomially bounded need stays so when a parameter is fixed to 1. -/
theorem polyNeedN_snoc_one {need : List ℕ → Need} (h : PolyNeedN need) :
    PolyNeedN fun ps => need (ps ++ [1]) := by
  obtain ⟨s, e, h⟩ := h
  refine ⟨s + e, e, fun ps => ?_⟩
  rw [← polyBound_snoc_one]
  exact h _

end LopHosts

open LopHosts

/-- **Counting common neighbours is a thin matrix product** (Section 3.1). -/
theorem claim_lopCountFromThinProduct : Claim.LopCountFromThinProduct lightModel := by
  refine ⟨0, fun T hT => ?_⟩
  obtain ⟨P, p, Tn, need, hneed, hsol, htime⟩ := hT
  refine ⟨P, p, _, _, polyNeedN_snoc_one hneed, solvesN_count_of_thin hsol,
    fun n D w w' hn hD hw => ?_⟩
  have := htime n D w w' 1 1 hn hD le_rfl hw (by norm_num)
  simpa using this

/-! ## Detecting with counting -/

namespace LopArgs

/-- The local variables that hold the arguments of a solver of the thin matrix product or of a
lopsided triangle problem: N, D, w, U, x, y, wi, wj, out, fr. -/
abbrev N : ℕ := 0
@[inherit_doc N] abbrev DD : ℕ := 1
@[inherit_doc N] abbrev W : ℕ := 2
@[inherit_doc N] abbrev U : ℕ := 3
@[inherit_doc N] abbrev X : ℕ := 4
@[inherit_doc N] abbrev Y : ℕ := 5
@[inherit_doc N] abbrev WI : ℕ := 6
@[inherit_doc N] abbrev WJ : ℕ := 7
@[inherit_doc N] abbrev OUT : ℕ := 8
@[inherit_doc N] abbrev FR : ℕ := 9

end LopArgs

open LopArgs in
/-- detect(N, D, w, U, x, y, wi, wj, out, fr): calls the counting solver on the same arguments, then
replaces every nonzero answer by 1.  Local 10 takes the result of the call and is then the
counter. -/
def lopDetectBody (pCount : ℕ) : Stmt :=
  .call pCount [v N, v DD, v W, v U, v X, v Y, v WI, v WJ, v OUT, v FR] 10 ;;
  .for 10 (v W) (.ite (M (v OUT +' v 10) =' k 0) .skip (.store (v OUT +' v 10) (k 1)))

/-- The number of steps of detect, if the counting solver takes Tn; the third parameter is w. -/
def lopDetectTime (Tn : List ℕ → ℕ) (ps : List ℕ) : ℕ := Tn ps + 20 * ps.getD 2 0 + 18

/-- What detect needs: one more level of calls. -/
def lopDetectNeed (need : List ℕ → Need) (ps : List ℕ) : Need :=
  ⟨(need ps).word, (need ps).cells, (need ps).depth + 1⟩

namespace LopHosts

/-- There is one answer for each wanted position. -/
theorem length_thinOut (N D : ℕ) (X Y : List ℤ) {WI WJ : List ℕ} {w : ℕ} (h1 : WI.length = w)
    (h2 : WJ.length = w) : (thinOut N D X Y WI WJ).length = w := by
  simp [thinOut, h1, h2]

/-- **detect** solves Lop-AE-SparseTri. -/
theorem detect_spec {P₀ R : Program} {p : ℕ} {Tn : List ℕ → ℕ} {need : List ℕ → Need}
    (hsol : SolvesN lopCountTask P₀ p Tn need) {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : lopDetectTask.Pre x μ fr)
    (hok : (lopDetectNeed need (lopDetectTask.pars x)).Ok lim fr d) :
    Ends lim (P₀ ++ R) d (lopDetectBody p) ⟨frame (lopDetectTask.args x ++ [(fr : ℤ)]), μ⟩
      (lopDetectTime Tn (lopDetectTask.pars x))
      fun σ' => lopDetectTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  have hw := hok.space
  have hcells := hok.cells
  have hdep : d + ((need [x.N, x.D, x.w]).depth + 1) ≤ lim.depth := hok.depth
  have bO := hpre.1.belowOut
  have hlen := length_thinOut x.N x.D x.X x.Y hpre.1.lenWI hpre.1.lenWJ
  have hm : Meets lim (P₀ ++ R) p (d + 1)
      [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out, fr] μ (Tn [x.N, x.D, x.w]) fun _ μ₁ =>
        Seg μ₁ x.out (thinOut x.N x.D x.X x.Y x.WI x.WJ) ∧ KeptBut μ μ₁ fr x.out x.w :=
    hsol.meets R x hpre (hok.mono le_rfl le_rfl (by
      change d + 1 + (need [x.N, x.D, x.w]).depth ≤ d + ((need [x.N, x.D, x.w]).depth + 1)
      omega))
  change Ends lim (P₀ ++ R) d (lopDetectBody p)
    ⟨frame [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out, fr], μ⟩
    (Tn [x.N, x.D, x.w] + 20 * x.w + 18) _
  -- the counts
  refine Ends.callToThen hm fun r μ₁ ⟨hseg, hk⟩ => ?_
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ, ∀ i, f i = if μ₁ (x.out + i) = 0 then 0 else 1 := ⟨_, fun _ => rfl⟩
  -- for i < w: the first i counts have been replaced
  refine Ends.forFrame (fun j μ' => μ' = wrote μ₁ x.out f j) x.w wrote_zero.symm ?round ?done
    (hT := by simp; omega)
  case round =>
    rintro j _ hj rfl
    have hread : wrote μ₁ x.out f j (x.out + j) = μ₁ (x.out + j) := wrote_rest (by omega)
    rw [← wrote_succ]
    -- if out[i] ≠ 0 then out[i] := 1
    refine Ends.iteLast (fun hc => Ends.skip ⟨rfl, ?_⟩) fun hc =>
      Ends.storeTo (x.out + j) 1 ⟨rfl, ?_⟩
    · have hc : μ₁ (x.out + j) = 0 := by simpa [hread] using hc
      have e : f j = wrote μ₁ x.out f j (x.out + j) := by rw [hf, if_pos hc, hread, hc]
      rw [e, Function.update_eq_self]
    · have hc : μ₁ (x.out + j) ≠ 0 := by simpa [hread] using hc
      rw [hf, if_neg hc]
  case done =>
    rintro _ rfl
    refine ⟨fun i hi => ?_, fun a ha => (wrote_rest ha.2).trans (hk a ha)⟩
    have hi' : i < x.w := by simpa [hlen] using hi
    rw [List.getElem_map, ← hseg i (by omega), ← hf]
    exact wrote_done hi'

/-- The need of detect is polynomially bounded if that of the counting solver is. -/
theorem polyNeedN_detect {need : List ℕ → Need} (h : PolyNeedN need) :
    PolyNeedN (lopDetectNeed need) := by
  obtain ⟨s, e, h⟩ := h
  refine ⟨1 + s, e, fun ps => ?_⟩
  have h1 := polyBound_le_succ s e ps
  obtain ⟨a, b, c⟩ := h ps
  simp only [lopDetectNeed]
  omega

end LopHosts

open LopHosts

/-- **Detection from counting** (proof of Corollary 15). -/
theorem claim_lopDetectFromCount : Claim.LopDetectFromCount lightModel := by
  refine ⟨20, fun T hT => ?_⟩
  obtain ⟨P, p, Tn, need, hneed, hsol, htime⟩ := hT
  refine ⟨P ++ [lopDetectBody p], P.length, lopDetectTime Tn, lopDetectNeed need,
    polyNeedN_detect hneed, ?_, fun n D w w' hn hD hw => ?_⟩
  · refine ⟨lopDetectBody p, by simp, fun R lim d x μ fr hpre hok => ?_⟩
    rw [List.append_assoc]
    exact detect_spec hsol hpre hok
  · have h1 := htime n D w w' hn hD hw
    have h2 : (w : ℝ) ≤ w' := by exact_mod_cast hw
    simp only [lopDetectTime, List.getD_cons_succ, List.getD_cons_zero]
    push_cast
    linarith

end Light.Sec3

end
end

section

/-!
# Corollaries 15 and 16: the number of pieces, and the bound for few query pairs

The theorems about programs are `wordRam_corollary_15` and `wordRam_corollary_16`.  This file has
two computations from the text around the corollaries.

* **Corollary 15.**  Its pieces are the chunks of `W` with `cap = ⌊n²/√D⌋`.  There are at most
  `⌈|W|√D/n²⌉ + 1` of them (`Corollary15.split`).  The program cuts `W` into pieces of
  `splitCap n D = max(1, ⌊n²/√D⌋)` pairs, and there are at most `2(n² + |W|√D)/n²` of these
  (`ceil_div_splitCap_le`, which the running-time claim uses).  So `n²` operations for each piece
  are `O(n² + |W|√D)` in all (`Corollary15.pieces_cost`).  Nothing else rests on
  `Corollary15.split` and `Corollary15.pieces_cost`.
* **After Corollary 16.**  For `|W| = O(n²/√D)` its bound is `O(n²/D^{0.063})`
  (`Corollary16.bound_le_of_card_le`; nothing else rests on it).
-/

public section

namespace ThreeSumApsp

/-! ### Corollary 15 -/

/-- `D ≤ D^18 ≤ n`. -/
private theorem le_of_pow_eighteen_le {n D : ℕ} (hn : D ^ 18 ≤ n) : D ≤ n :=
  (Nat.le_self_pow (by norm_num) D).trans hn

/-- Under the hypotheses of Corollary 15, `√D + 1 ≤ n²/√D`, because `(√D + 1)√D ≤ 2D ≤ D² ≤ n²`. -/
private theorem sqrt_add_one_le_div {n D : ℕ} (hD : 4 ≤ D) (hn : D ^ 18 ≤ n) :
    Real.sqrt D + 1 ≤ (n : ℝ) ^ 2 / Real.sqrt D := by
  have hD4 : (4 : ℝ) ≤ D := by exact_mod_cast hD
  have hsqrt : 1 ≤ Real.sqrt D := Real.one_le_sqrt.mpr (by linarith)
  have hDn : (D : ℝ) ≤ n := by exact_mod_cast le_of_pow_eighteen_le hn
  rw [le_div_iff₀ (by linarith)]
  calc (Real.sqrt D + 1) * Real.sqrt D ≤ (Real.sqrt D + Real.sqrt D) * Real.sqrt D := by gcongr
    _ = 2 * D := by rw [← two_mul, mul_assoc, Real.mul_self_sqrt (by linarith)]
    _ ≤ D * D := by gcongr; linarith
    _ ≤ (n : ℝ) ^ 2 := by rw [sq]; gcongr

/-- The inequality behind the number of pieces in Corollary 15: `|W|/⌊r⌋ ≤ |W|/r + 1` for
`r = n²/√D`.  It holds because `y = |W|/r` is at most `√D ≤ r − 1`, so that
`|W| = y r ≤ (y + 1)(r − 1) ≤ (y + 1)⌊r⌋`. -/
private theorem card_div_queryCap_le {n D : ℕ} (hD : 4 ≤ D) (hn : D ^ 18 ≤ n)
    (W : Finset (Fin n × Fin n)) :
    (W.card : ℝ) / (queryCap n D : ℝ) ≤ (W.card : ℝ) * Real.sqrt D / (n : ℝ) ^ 2 + 1 := by
  have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < D))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by positivity) hn
  have hcap : (0 : ℝ) < queryCap n D := by
    exact_mod_cast one_le_queryCap (by omega) (le_of_pow_eighteen_le hn)
  have hW : (W.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (Finset.card_le_univ W).trans_eq (by simp [sq])
  set y := (W.card : ℝ) * Real.sqrt D / (n : ℝ) ^ 2 with hy
  set r := (n : ℝ) ^ 2 / Real.sqrt D with hr
  have hyr : y * r = W.card := by rw [hy, hr]; field_simp
  have hy0 : 0 ≤ y := by positivity
  have hysqrt : y ≤ Real.sqrt D := by
    rw [hy, div_le_iff₀ (by positivity), mul_comm]
    gcongr
  have hsqrtr : Real.sqrt D + 1 ≤ r := sqrt_add_one_le_div hD hn
  have hfloor : r < (queryCap n D : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [div_le_iff₀ hcap]
  calc (W.card : ℝ) ≤ y * r + (r - 1 - y) := by linarith [hyr, hysqrt, hsqrtr]
    _ = (y + 1) * (r - 1) := by ring
    _ ≤ (y + 1) * (queryCap n D : ℝ) := by gcongr; linarith [hfloor]

/-- **Corollary 15**, proof: "apply the theorem to each of at most ⌈|W|√D/n²⌉ + 1 pieces".  (That
`D` is a power of four is needed to apply Theorem 5, not to count the pieces.) -/
theorem Corollary15.split {n D : ℕ} (hD : 4 ≤ D) (hn : D ^ 18 ≤ n) (W : Finset (Fin n × Fin n)) :
    numChunks W (queryCap n D) ≤ ⌈(W.card : ℝ) * Real.sqrt D / (n : ℝ) ^ 2⌉₊ + 1 := by
  refine Nat.ceil_le.mpr ((card_div_queryCap_le hD hn W).trans ?_)
  push_cast
  gcongr
  exact Nat.le_ceil _

/-- A piece has at least half of `n² / √D` query pairs. -/
theorem sq_div_sqrt_le_two_mul_splitCap (n D : ℕ) :
    (n : ℝ) ^ 2 / Real.sqrt D ≤ 2 * (splitCap n D : ℝ) := by
  have hfloor := Nat.lt_floor_add_one ((n : ℝ) ^ 2 / Real.sqrt D)
  have hone : (1 : ℝ) ≤ splitCap n D := by exact_mod_cast le_max_left 1 (queryCap n D)
  have hcap : (⌊(n : ℝ) ^ 2 / Real.sqrt D⌋₊ : ℝ) ≤ splitCap n D :=
    Nat.cast_le.2 (le_max_right 1 (queryCap n D))
  linarith [hfloor, hone, hcap]

/-- The number of pieces: `⌈w / cap⌉ ≤ 2 (n² + w √D) / n²`. -/
theorem ceil_div_splitCap_le {n D : ℕ} (w : ℕ) (hD : 1 ≤ D) (hn : 1 ≤ n) :
    (⌈(w : ℝ) / (splitCap n D : ℝ)⌉₊ : ℝ)
      ≤ 2 * (((n : ℝ) ^ 2 + (w : ℝ) * Real.sqrt D) / (n : ℝ) ^ 2) := by
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt D := Real.sqrt_pos.2 (Nat.cast_pos.2 hD)
  have hcap : (0 : ℝ) < splitCap n D := by exact_mod_cast lt_max_of_lt_left one_pos
  have hhalf : (n : ℝ) ^ 2 ≤ 2 * (splitCap n D : ℝ) * Real.sqrt D :=
    (div_le_iff₀ hsqrt).1 (sq_div_sqrt_le_two_mul_splitCap n D)
  have hquot : (w : ℝ) / (splitCap n D : ℝ) ≤ 2 * ((w : ℝ) * Real.sqrt D) / (n : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hcap hn0]
    calc (w : ℝ) * (n : ℝ) ^ 2 ≤ (w : ℝ) * (2 * (splitCap n D : ℝ) * Real.sqrt D) :=
          mul_le_mul_of_nonneg_left hhalf w.cast_nonneg
      _ = 2 * ((w : ℝ) * Real.sqrt D) * (splitCap n D : ℝ) := by ring
  have hceil := Nat.ceil_lt_add_one (div_nonneg w.cast_nonneg hcap.le)
  rw [add_div, div_self hn0.ne']
  linarith [hceil, hquot, mul_div_assoc 2 ((w : ℝ) * Real.sqrt D) ((n : ℝ) ^ 2)]

/-- **Corollary 15**, the arithmetic behind "solves it deterministically in time O((n² + |W|√D) log²
D / D^{1/18})": the number of pieces times `n²` is at most `2(n² + |W|√D)`. -/
theorem Corollary15.pieces_cost {n D : ℕ} (hD : 4 ≤ D) (hn : D ^ 18 ≤ n)
    (W : Finset (Fin n × Fin n)) :
    (numChunks W (queryCap n D) : ℝ) * (n : ℝ) ^ 2
      ≤ 2 * ((n : ℝ) ^ 2 + (W.card : ℝ) * Real.sqrt D) := by
  have hDn := le_of_pow_eighteen_le hn
  have hn0 : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    positivity
  -- Under the hypotheses of Corollary 15 a piece has `⌊n²/√D⌋ ≥ 1` pairs.
  have hcap : splitCap n D = queryCap n D := max_eq_right (one_le_queryCap (by omega) hDn)
  have hcount := ceil_div_splitCap_le (n := n) (D := D) W.card (by omega) (by omega)
  rw [hcap] at hcount
  calc (numChunks W (queryCap n D) : ℝ) * (n : ℝ) ^ 2
      ≤ 2 * (((n : ℝ) ^ 2 + (W.card : ℝ) * Real.sqrt D) / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hcount hn0.le
    _ = 2 * ((n : ℝ) ^ 2 + (W.card : ℝ) * Real.sqrt D) := by
        rw [mul_assoc, div_mul_cancel₀ _ hn0.ne']

/-! ### After Corollary 16 -/

/-- After **Corollary 16**: "For |W| = O(n²/√D), which is what the reductions below produce, the
running time in Corollary 16 is O(n²/D^{0.063})."

NOTE.  Corollary 16 states no lower bound on `D`; this computation is stated for `D ≥ 1`. -/
theorem Corollary16.bound_le_of_card_le {n D : ℕ} (hD : 1 ≤ D) (C : ℝ) (Wcard : ℕ)
    (hW : (Wcard : ℝ) ≤ C * ((n : ℝ) ^ 2 / Real.sqrt D)) :
    (Wcard : ℝ) * (D : ℝ) ^ (0.437 : ℝ) + (n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ)
      ≤ (C + 1) * ((n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ)) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hsqrt : Real.sqrt D = (D : ℝ) ^ (0.437 : ℝ) * (D : ℝ) ^ (0.063 : ℝ) := by
    rw [← Real.rpow_add hD0, Real.sqrt_eq_rpow]
    norm_num
  have hpow437 : 0 < (D : ℝ) ^ (0.437 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hpow063 : 0 < (D : ℝ) ^ (0.063 : ℝ) := Real.rpow_pos_of_pos hD0 _
  -- `|W| D^{0.437} ≤ C n² D^{0.437}/√D = C n²/D^{0.063}`.
  have hfirst : (Wcard : ℝ) * (D : ℝ) ^ (0.437 : ℝ) ≤ C * ((n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ)) :=
    calc (Wcard : ℝ) * (D : ℝ) ^ (0.437 : ℝ)
        ≤ C * ((n : ℝ) ^ 2 / Real.sqrt D) * (D : ℝ) ^ (0.437 : ℝ) := by gcongr
      _ = C * ((n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ)) := by rw [hsqrt]; field_simp
  linarith [hfirst]

end ThreeSumApsp

end
end

section

/-!
# The arithmetic behind the running-time claims of Section 3

Elementary inequalities that the deductions between running-time claims use silently.

* `⌈n^{1/3}⌉ ≥ 1` and `(log s + 1)^e ≥ 1`.
* Thin instances, `n ≥ D^18` (Theorem 5, Corollaries 15, 16 and 26): the overheads `n D`, `n² / √D`
  and `1` are at most `n² / D^a`, and so at most the bounds `n² log² D / D^{1/18}` and
  `n² / D^{0.063}`.
* The pieces into which Corollary 15 splits `W` have at most `n² / √D` query pairs (`splitCap_le`).
-/

public section

namespace ThreeSumApsp

/-! ## Two quantities that are at least 1 -/

/-- `⌈n^{1/3}⌉ ≥ 1` for `n ≥ 1`. -/
theorem one_le_cbrtCeil {n : ℕ} (hn : 1 ≤ n) : 1 ≤ cbrtCeil n :=
  Nat.ceil_pos.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) _)

/-- `(log s + 1)^e ≥ 1`. -/
theorem one_le_log_add_one_pow (s e : ℕ) : 1 ≤ (Real.log s + 1) ^ e :=
  one_le_pow₀ (le_add_of_nonneg_left (Real.log_natCast_nonneg s))

/-! ## Thin instances: `n ≥ D^18` -/

/-- `D^{1+a} ≤ n` for `a ≤ 17`. -/
theorem mul_rpow_le_of_pow_le {n D : ℕ} {a : ℝ} (hD : 1 ≤ D) (hDn : D ^ 18 ≤ n) (ha : a ≤ 17) :
    (D : ℝ) * (D : ℝ) ^ a ≤ n := by
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 hD
  calc (D : ℝ) * (D : ℝ) ^ a = (D : ℝ) ^ (1 + a) := by
        rw [Real.rpow_add (zero_lt_one.trans_le hD1), Real.rpow_one]
    _ ≤ (D : ℝ) ^ ((18 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hD1 (by push_cast; linarith)
    _ = ((D ^ 18 : ℕ) : ℝ) := by rw [Real.rpow_natCast, Nat.cast_pow]
    _ ≤ n := Nat.cast_le.2 hDn

/-- Writing the matrices: `n D ≤ n² / D^a`. -/
theorem mul_le_sq_div_rpow {n D : ℕ} {a : ℝ} (hD : 1 ≤ D) (hDn : D ^ 18 ≤ n) (ha : a ≤ 17) :
    (n : ℝ) * (D : ℝ) ≤ (n : ℝ) ^ 2 / (D : ℝ) ^ a := by
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (Nat.cast_pos.2 hD) a), mul_assoc, sq]
  exact mul_le_mul_of_nonneg_left (mul_rpow_le_of_pow_le hD hDn ha) n.cast_nonneg

/-- `1 ≤ n² / D^a`. -/
theorem one_le_sq_div_rpow {n D : ℕ} {a : ℝ} (hD : 1 ≤ D) (hDn : D ^ 18 ≤ n) (ha : a ≤ 17) :
    1 ≤ (n : ℝ) ^ 2 / (D : ℝ) ^ a :=
  (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 ((Nat.one_le_pow _ _ hD).trans hDn))
    (Nat.one_le_cast.2 hD)).trans (mul_le_sq_div_rpow hD hDn ha)

/-- `n² / √D ≤ n² / D^a` for `a ≤ 1/2`. -/
theorem sq_div_sqrt_le_sq_div_rpow (n : ℕ) {D : ℕ} {a : ℝ} (hD : 1 ≤ D) (ha : a ≤ 1 / 2) :
    (n : ℝ) ^ 2 / Real.sqrt D ≤ (n : ℝ) ^ 2 / (D : ℝ) ^ a := by
  rw [Real.sqrt_eq_rpow]
  exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (Nat.cast_pos.2 hD) a)
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hD) ha)

/-- `1 ≤ n² / √D`. -/
theorem one_le_sq_div_sqrt {n D : ℕ} (hD : 1 ≤ D) (hDn : D ^ 18 ≤ n) :
    1 ≤ (n : ℝ) ^ 2 / Real.sqrt D := by
  rw [Real.sqrt_eq_rpow]
  exact one_le_sq_div_rpow hD hDn (by norm_num)

/-- The factor `log² D` of Theorem 5 is at least 1: `n² / D^a ≤ n² log² D / D^a` for `D ≥ 3`. -/
theorem sq_div_rpow_le_sq_mul_log_sq_div (n : ℕ) {D : ℕ} (a : ℝ) (hD : 3 ≤ D) :
    (n : ℝ) ^ 2 / (D : ℝ) ^ a ≤ (n : ℝ) ^ 2 * Real.log D ^ 2 / (D : ℝ) ^ a :=
  div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Real.one_le_log_natCast_of_three_le hD)))
    (Real.rpow_nonneg D.cast_nonneg a)

/-- Writing the matrices costs at most the bound of Theorem 5: `n D ≤ n² log² D / D^{1/18}`. -/
theorem mul_le_thinBound {n D : ℕ} (hD : 4 ≤ D) (hDn : D ^ 18 ≤ n) :
    (n : ℝ) * (D : ℝ) ≤ thinBound n D :=
  (mul_le_sq_div_rpow (by omega) hDn (by norm_num)).trans
    (sq_div_rpow_le_sq_mul_log_sq_div n _ (by omega))

/-- `1 ≤ n² log² D / D^{1/18}`. -/
theorem one_le_thinBound {n D : ℕ} (hD : 4 ≤ D) (hDn : D ^ 18 ≤ n) : 1 ≤ thinBound n D :=
  (one_le_sq_div_rpow (by omega) hDn (by norm_num)).trans
    (sq_div_rpow_le_sq_mul_log_sq_div n _ (by omega))

/-- Reading `n² / √D` answers costs at most the bound of Theorem 5:
`n² / √D ≤ n² log² D / D^{1/18}`. -/
theorem sq_div_sqrt_le_thinBound (n : ℕ) {D : ℕ} (hD : 4 ≤ D) :
    (n : ℝ) ^ 2 / Real.sqrt D ≤ thinBound n D :=
  (sq_div_sqrt_le_sq_div_rpow n (by omega) (by norm_num)).trans
    (sq_div_rpow_le_sq_mul_log_sq_div n _ (by omega))

/-! ## The pieces of Corollary 15 -/

/-- A piece has at most `n² / √D` query pairs. -/
theorem splitCap_le {n D : ℕ} (hD : 1 ≤ D) (hDn : D ^ 18 ≤ n) :
    (splitCap n D : ℝ) ≤ (n : ℝ) ^ 2 / Real.sqrt D := by
  rw [splitCap, Nat.cast_max, Nat.cast_one]
  exact max_le (one_le_sq_div_sqrt hD hDn) (Nat.floor_le (by positivity))

/-- `D^{1/18} ≤ √D log² D` for `D ≥ 3`. -/
theorem rpow_le_sqrt_mul_log_sq {D : ℕ} (hD : 3 ≤ D) :
    (D : ℝ) ^ (1 / 18 : ℝ) ≤ Real.sqrt D * Real.log D ^ 2 := by
  rw [Real.sqrt_eq_rpow]
  exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega)) (by norm_num)).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (Real.one_le_log_natCast_of_three_le hD)))

/-- The overhead `w + 1` is at most the bound of the general case of Corollary 15:
`w + 1 ≤ (n² + w √D) log² D / D^{1/18}`. -/
theorem add_one_le_splitBound {n D : ℕ} (w : ℕ) (hD : 4 ≤ D) (hDn : D ^ 18 ≤ n) :
    (w : ℝ) + 1 ≤ splitBound n D w := by
  have hpos : 0 < (D : ℝ) ^ (1 / 18 : ℝ) := Real.rpow_pos_of_pos (Nat.cast_pos.2 (by omega)) _
  have hw : (w : ℝ) ≤ (w : ℝ) * Real.sqrt D * Real.log D ^ 2 / (D : ℝ) ^ (1 / 18 : ℝ) := by
    rw [le_div_iff₀ hpos, mul_assoc]
    exact mul_le_mul_of_nonneg_left (rpow_le_sqrt_mul_log_sq (by omega)) w.cast_nonneg
  rw [splitBound, add_mul, add_div, add_comm]
  exact add_le_add (one_le_thinBound hD hDn) hw

/-- The second term of the bound of Corollaries 16 and 26 is at most the bound. -/
theorem sq_div_rpow_le_wantedBound (n D w : ℕ) :
    (n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ) ≤ wantedBound n D w :=
  le_add_of_nonneg_left (by positivity)

/-- `1 ≤ w D^{0.437} + n² / D^{0.063}`. -/
theorem one_le_wantedBound {n D : ℕ} (hD : 1 ≤ D) (hDn : D ^ 18 ≤ n) (w : ℕ) :
    1 ≤ wantedBound n D w :=
  (one_le_sq_div_rpow hD hDn (by norm_num)).trans (sq_div_rpow_le_wantedBound n D w)

end ThreeSumApsp

end
end

section

/-!
# Corollary 15: splitting the set of query pairs

Corollary 15: "splitting W into sets of at most n²/√D query pairs".  In full:
if #Lop-AE-SparseTri is solved in time T(n, D, w), then it is solved in time
⌈w/s⌉ (T(n, D, s) + O(n D + 1)) + O(w + 1), where s = max(1, ⌊n²/√D⌋) is `splitCap n D`.  This is
`Claim.LopSplit`, with "the problem is solved in time T" read as `LopSolvedIn lopCountTask T`
(`claim_lopSplit`).

The host computes c = max(1, min(⌊n²/√D⌋, w)) and calls the solver on the pieces of c query pairs
(the last piece may be shorter).  A piece is a segment of the arrays of query pairs and of answers,
so nothing is copied, and the two matrices stay where they are.  The number ⌊n²/√D⌋ is the greatest
c with c² D ≤ n⁴; it is found by counting up, and the counting stops at w, because the claim allows
only O(w + 1) steps outside the calls.  If w is smaller than ⌊n²/√D⌋, all query pairs form a single
piece, whether the length of a piece is ⌊n²/√D⌋ as in the claim or min(⌊n²/√D⌋, w) as computed here.

* `lopSplitCount_spec`, `lopSplitCap_spec`: the counting finds c.
* `lopSplitPiece_spec`: one call.  A piece of an instance is an instance (`piece_pre`), and its
  answers are a piece of the answers (`thinOut_piece`).
* `split_spec`: the loop over the pieces.
* `ceilDiv_capW_le`: there are at most as many pieces as in the claim; `polyNeedN_split`: the need
  stays polynomial.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {d : ℕ}

/-! ## The procedure -/

namespace LopSplit

/-- The local variables of split beside the ten arguments: the length c of the pieces; N⁴; first the
bound of the counting, then the number lo of query pairs that are done; the length len of the
piece; the result of the call. -/
abbrev C : ℕ := 10
@[inherit_doc C] abbrev N4 : ℕ := 11
@[inherit_doc C] abbrev LO : ℕ := 12
@[inherit_doc C] abbrev LEN : ℕ := 13
@[inherit_doc C] abbrev RES : ℕ := 14

end LopSplit

open LopArgs LopSplit in
/-- c counts up as long as c < lo and (c + 1)² D ≤ N⁴. -/
def lopSplitCount : Stmt :=
  .while (v C <' v LO) (
    .ite ((v C +' k 1) *' (v C +' k 1) *' v DD ≤' v N4) (.set C (v C +' k 1)) (.set LO (v C)))

open LopArgs LopSplit in
/-- c := max(1, min(⌊N²/√D⌋, w)). -/
def lopSplitCap : Stmt :=
  .set C (k 1) ;; .set N4 (v N *' v N *' v N *' v N) ;; .set LO (v W) ;; lopSplitCount

open LopArgs LopSplit in
/-- The solver is called on the piece of len = min(c, w - lo) query pairs from number lo on. -/
def lopSplitPiece (pCount : ℕ) : Stmt :=
  .set LEN (v C) ;;
  .ite (v W -' v LO <' v C) (.set LEN (v W -' v LO)) .skip ;;
  .call pCount [v N, v DD, v LEN, v U, v X, v Y, v WI +' v LO, v WJ +' v LO, v OUT +' v LO, v FR]
    RES ;;
  .set LO (v LO +' v LEN)

open LopArgs LopSplit in
/-- split(N, D, w, U, x, y, wi, wj, out, fr). -/
def lopSplitBody (pCount : ℕ) : Stmt :=
  lopSplitCap ;; .set LO (k 0) ;; .while (v LO <' v W) (lopSplitPiece pCount)

/-- The length of the pieces: max(1, min(⌊n²/√D⌋, w)). -/
def lopCapW (n D w : ℕ) : ℕ := max 1 (min (queryCapNat n D) w)

/-- The number of steps of split, if the solver takes Tn: one call for each piece. -/
def lopSplitTime (Tn : List ℕ → ℕ) : List ℕ → ℕ
  | [n, D, w] =>
    (∑ i ∈ Finset.range (w ⌈/⌉ lopCapW n D w),
      (Tn [n, D, min (lopCapW n D w) (w - i * lopCapW n D w)] + 38)) + 22 * w + 22
  | _ => 0

/-- What split needs: words for n⁴ and w² D, one more level of calls, and what the solver needs for
any number of query pairs up to w. -/
def lopSplitNeed (need : List ℕ → Need) : List ℕ → Need
  | [n, D, w] =>
    ⟨n ^ 4 + w * w * D + 2 + (Finset.range (w + 1)).sup fun l => (need [n, D, l]).word,
      (Finset.range (w + 1)).sup fun l => (need [n, D, l]).cells,
      1 + (Finset.range (w + 1)).sup fun l => (need [n, D, l]).depth⟩
  | _ => ⟨0, 0, 0⟩

namespace LopSplitHost

/-! ## Pieces -/

theorem one_le_capW (n D w : ℕ) : 1 ≤ lopCapW n D w := le_max_left _ _

theorem splitCap_eq (n : ℕ) {D : ℕ} (hD : 1 ≤ D) : splitCap n D = max 1 (queryCapNat n D) := by
  rw [splitCap, ← queryCapNat_eq n hD]

theorem capW_le_splitCap (n : ℕ) {D : ℕ} (hD : 1 ≤ D) (w : ℕ) : lopCapW n D w ≤ splitCap n D := by
  rw [splitCap_eq n hD]
  unfold lopCapW
  omega

/-- The number of pieces for w query pairs is at most the number of pieces of the claim,
⌈w'/splitCap n D⌉, for every w' ≥ w. -/
theorem ceilDiv_capW_le (n : ℕ) {D : ℕ} (hD : 1 ≤ D) {w w' : ℕ} (hw : w ≤ w') :
    w ⌈/⌉ lopCapW n D w ≤ ⌈(w' : ℝ) / (splitCap n D : ℝ)⌉₊ := by
  generalize hm : ⌈(w' : ℝ) / (splitCap n D : ℝ)⌉₊ = m
  have hS : 1 ≤ splitCap n D := le_max_left _ _
  have hSpos : (0 : ℝ) < (splitCap n D : ℝ) := by exact_mod_cast hS
  have hceil : (w' : ℝ) / (splitCap n D : ℝ) ≤ m := hm ▸ Nat.le_ceil _
  rw [div_le_iff₀ hSpos] at hceil
  have hcover : w' ≤ m * splitCap n D := by exact_mod_cast hceil
  -- If m pieces of the computed length did not cover w, then m pieces of the claim's length would
  -- not cover w' either.
  by_contra hcon
  have hshort : m * lopCapW n D w < w :=
    (Nat.lt_ceilDiv_iff (one_le_capW n D w)).1 (show m < w ⌈/⌉ lopCapW n D w by omega)
  rw [splitCap_eq n hD] at hcover
  by_cases hcw : queryCapNat n D ≤ w
  · have : lopCapW n D w = max 1 (queryCapNat n D) := by unfold lopCapW; omega
    rw [this] at hshort
    omega
  · have e : lopCapW n D w = max 1 w := by unfold lopCapW; omega
    rw [e] at hshort
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp at hcover
      omega
    · have : max 1 w ≤ m * max 1 w := Nat.le_mul_of_pos_left _ hmpos
      omega

/-- The piece of len query pairs from the query pair number lo on. -/
def piece (x : ThinInst) (lo len : ℕ) : ThinInst :=
  { x with
    w := len, wi := x.wi + lo, wj := x.wj + lo, out := x.out + lo
    WI := (x.WI.drop lo).take len, WJ := (x.WJ.drop lo).take len }

/-- The pairs of a piece are a piece of the list of the pairs. -/
theorem zip_piece (A B : List ℕ) (lo len : ℕ) :
    ((A.drop lo).take len).zip ((B.drop lo).take len) = ((A.zip B).drop lo).take len := by
  simp only [List.zip, List.take_zipWith, List.drop_zipWith]

/-- The answers for a piece are a piece of the list of the answers. -/
theorem thinOut_piece (N D : ℕ) (X Y : List ℤ) (WI WJ : List ℕ) (lo len : ℕ) :
    thinOut N D X Y ((WI.drop lo).take len) ((WJ.drop lo).take len) =
      ((thinOut N D X Y WI WJ).drop lo).take len := by
  unfold thinOut
  rw [zip_piece, List.map_take, List.map_drop]

/-- A piece of an instance is an instance: the matrices are the same, and its query pairs and its
answers lie within those of the instance. -/
theorem piece_pre {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ} (h : x.Pre μ fr) {lo len : ℕ}
    (hl : lo + len ≤ x.w) : (piece x lo len).Pre μ fr := by
  light_facts h
  exact
    { h with
      lenWI := by simp only [piece, List.length_take, List.length_drop]; omega
      lenWJ := by simp only [piece, List.length_take, List.length_drop]; omega
      segWI := by
        have := (Seg.drop h.segWI lo).take len
        simpa only [SegN, piece, List.map_take, List.map_drop] using this
      segWJ := by
        have := (Seg.drop h.segWJ lo).take len
        simpa only [SegN, piece, List.map_take, List.map_drop] using this
      ltWI := fun i hi => h.ltWI i (List.mem_of_mem_drop (List.mem_of_mem_take hi))
      ltWJ := fun i hi => h.ltWJ i (List.mem_of_mem_drop (List.mem_of_mem_take hi))
      nodup := by
        simp only [piece, zip_piece]
        exact List.Nodup.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _)) h.nodup
      belowWI := by simp only [piece]; omega
      belowWJ := by simp only [piece]; omega
      belowOut := by simp only [piece]; omega
      apartX := by simp only [piece]; omega
      apartY := by simp only [piece]; omega
      apartWI := by simp only [piece]; omega
      apartWJ := by simp only [piece]; omega }

/-- An instance stays where it is if no cell below the free pointer changes, except the answers. -/
theorem pre_keptBut {x : ThinInst} {μ μ' : ℕ → ℤ} {fr : ℕ} (h : x.Pre μ fr)
    (hk : KeptBut μ μ' fr x.out x.w) : x.Pre μ' fr := by
  have keep : ∀ (a len : ℕ), a + len ≤ fr → Apart x.out x.w a len →
      ∀ i < len, μ' (a + i) = μ (a + i) := by
    intro a len hb hap i hi
    refine hk _ ⟨by omega, ?_⟩
    rcases hap with h1 | h1 <;> omega
  exact
    { h with
      segX := h.segX.congr fun i hi => keep _ _ h.belowX h.apartX i (by rw [← h.lenX]; exact hi)
      segY := h.segY.congr fun i hi => keep _ _ h.belowY h.apartY i (by rw [← h.lenY]; exact hi)
      segWI := Seg.congr h.segWI fun i hi => keep _ _ h.belowWI h.apartWI i
        (by rw [← h.lenWI]; simpa using hi)
      segWJ := Seg.congr h.segWJ fun i hi => keep _ _ h.belowWJ h.apartWJ i
        (by rw [← h.lenWJ]; simpa using hi) }

/-! ## The host -/

/-- What split needs covers what the solver needs for a piece. -/
theorem ok_piece {need : List ℕ → Need} {n D w fr l : ℕ}
    (hok : (lopSplitNeed need [n, D, w]).Ok lim fr d) (hl : l ≤ w) :
    (need [n, D, l]).Ok lim fr (d + 1) := by
  have hm : l ∈ Finset.range (w + 1) := Finset.mem_range.2 (by omega)
  have h1 := Finset.le_sup (f := fun l => (need [n, D, l]).word) hm
  have h2 := Finset.le_sup (f := fun l => (need [n, D, l]).cells) hm
  have h3 := Finset.le_sup (f := fun l => (need [n, D, l]).depth) hm
  refine hok.mono ?_ ?_ ?_ <;> simp only [lopSplitNeed] <;> omega

/-- The local variables of split, as a list. -/
abbrev locals (x : ThinInst) (fr : ℕ) (c n4 lo len res : ℤ) : List ℤ :=
  [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out, fr, c, n4, lo, len, res]

open LopArgs LopSplit in
/-- **The counting**: from c = 1 and lo = w it ends with c = max(1, min(⌊N²/√D⌋, w)). -/
theorem lopSplitCount_spec {P : Program} (x : ThinInst) (μ : ℕ → ℤ) (fr : ℕ) {N₄ w2 : ℕ}
    (hD : 1 ≤ x.D) (hn4 : x.N ^ 4 = N₄) (hw2 : x.w * x.w * x.D = w2)
    (hword : ((N₄ + w2 + 2 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d lopSplitCount ⟨frame (locals x fr (1 : ℕ) N₄ x.w 0 0), μ⟩ (22 * x.w + 4) fun σ' =>
      ∃ lo : ℤ, σ' = ⟨frame (locals x fr (lopCapW x.N x.D x.w : ℕ) N₄ lo 0 0), μ⟩ := by
  -- while c < lo; the counting has reached a, and it goes on (lo = w) or has ended (lo = a = c)
  refine Ends.whileVariant
    (fun σ => ∃ a l : ℕ, σ = ⟨frame (locals x fr a N₄ l 0 0), μ⟩ ∧ 1 ≤ a ∧
      a ≤ lopCapW x.N x.D x.w ∧ (l = x.w ∨ (l = a ∧ a = lopCapW x.N x.D x.w)))
    (fun σ => (σ.loc LO - σ.loc C).toNat) 18 ?start (fun _ _ => ⟨trivial, trivial⟩) ?round ?done
    (by simp; omega)
  case start => exact ⟨1, x.w, rfl, le_rfl, one_le_capW _ _ _, Or.inl rfl⟩
  case done =>
    rintro _ ⟨a, l, rfl, ha1, hac, hl⟩ hlt
    have hle : l ≤ a := by simp at hlt; omega
    obtain rfl : a = lopCapW x.N x.D x.w := by
      unfold lopCapW at hac hl ⊢
      omega
    exact ⟨l, rfl⟩
  case round =>
    rintro _ ⟨a, l, rfl, ha1, hac, hl⟩ hlt
    have hal : a < l := by simp at hlt; omega
    obtain rfl : l = x.w := by omega
    -- The numbers that the test forms are at most w² D.
    have m1 : (a + 1) * (a + 1) ≤ x.w * x.w := Nat.mul_le_mul hal hal
    have m2 : ((a : ℤ) + 1) * ((a : ℤ) + 1) * x.D ≤ w2 := by
      exact_mod_cast hw2 ▸ Nat.mul_le_mul_right x.D m1
    have m3 : ((a : ℤ) + 1) * ((a : ℤ) + 1) ≤ ((a : ℤ) + 1) * ((a : ℤ) + 1) * x.D := by
      exact_mod_cast Nat.le_mul_of_pos_right ((a + 1) * (a + 1)) hD
    have m4 : (a : ℤ) + 1 ≤ ((a : ℤ) + 1) * ((a : ℤ) + 1) := by
      exact_mod_cast Nat.le_mul_of_pos_right (a + 1) (show 0 < a + 1 by omega)
    have hiff := queryCapNat_succ_le_iff (n := x.N) hD a
    rw [hn4] at hiff
    -- if (c + 1)² D ≤ n4 then c := c + 1 else lo := c
    refine Ends.iteLast (fun hcond => ?_) (fun hcond => ?_) (by light_side)
    · have hcap : a + 1 ≤ queryCapNat x.N x.D := hiff.2 (by
        have h := Cond.holds_le.1 hcond
        simp at h
        exact_mod_cast h)
      refine Ends.setTo (a + 1 : ℕ) ⟨⟨a + 1, x.w, rfl, by omega, ?_, Or.inl rfl⟩, by simp; omega⟩
      unfold lopCapW
      omega
    · have hcap : ¬ a + 1 ≤ queryCapNat x.N x.D := fun h => hcond (Cond.holds_le.2 (by
        have h := hiff.1 h
        simp
        exact_mod_cast h))
      refine Ends.setTo (a : ℕ) ⟨⟨a, a, rfl, ha1, hac, Or.inr ⟨rfl, ?_⟩⟩, by simp; omega⟩
      unfold lopCapW at hac ⊢
      omega

open LopArgs LopSplit in
/-- **The length of the pieces.** -/
theorem lopSplitCap_spec {P : Program} (x : ThinInst) (μ : ℕ → ℤ) (fr : ℕ) (hN : 1 ≤ x.N)
    (hD : 1 ≤ x.D) (hword : ((x.N ^ 4 + x.w * x.w * x.D + 2 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d lopSplitCap
      ⟨frame [x.N, x.D, x.w, x.U, x.x, x.y, x.wi, x.wj, x.out, fr], μ⟩ (22 * x.w + 16) fun σ' =>
        ∃ lo : ℤ, σ' = ⟨frame (locals x fr (lopCapW x.N x.D x.w : ℕ) (x.N ^ 4 : ℕ) lo 0 0), μ⟩ := by
  have n2 : (x.N : ℤ) * x.N ≤ (x.N ^ 4 : ℕ) := by
    have h : x.N ^ 2 ≤ x.N ^ 4 := Nat.pow_le_pow_right hN (by norm_num)
    rw [sq] at h
    exact_mod_cast h
  have n3 : (x.N : ℤ) * x.N * x.N ≤ (x.N ^ 4 : ℕ) := by
    have h : x.N ^ 3 ≤ x.N ^ 4 := Nat.pow_le_pow_right hN (by norm_num)
    rw [pow_succ, sq] at h
    exact_mod_cast h
  have n4 : (x.N : ℤ) * x.N * x.N * x.N = (x.N ^ 4 : ℕ) := by
    push_cast
    ring
  have p2 : (0 : ℤ) ≤ (x.N : ℤ) * x.N := by positivity
  have p3 : (0 : ℤ) ≤ (x.N : ℤ) * x.N * x.N := by positivity
  generalize hn4 : x.N ^ 4 = N₄ at *
  generalize hw2 : x.w * x.w * x.D = w2 at hword
  -- c := 1; n4 := N N N N; lo := w
  light_set (1 : ℕ)
  light_set (N₄ : ℕ)
  light_set (x.w : ℕ)
  rw [← frame_append_zeros _ 2]
  light_piece (lopSplitCount_spec x μ fr hD hn4 hw2 hword)

open LopArgs LopSplit in
/-- **One piece**: the solver answers the query pairs lo, …, lo + len - 1, where
len = min(c, w - lo). -/
theorem lopSplitPiece_spec {P₀ R : Program} {p : ℕ} {Tn : List ℕ → ℕ} {need : List ℕ → Need}
    (hsol : SolvesN lopCountTask P₀ p Tn need) {x : ThinInst} {μ μ' : ℕ → ℤ} {fr : ℕ}
    (hpre : lopCountTask.Pre x μ fr) (hok : (lopSplitNeed need [x.N, x.D, x.w]).Ok lim fr d)
    {c lo : ℕ} (n4 len₀ res₀ : ℤ) (hlo : lo < x.w)
    (hseg : Seg μ' x.out ((thinOut x.N x.D x.X x.Y x.WI x.WJ).take lo))
    (hk : KeptBut μ μ' fr x.out x.w) :
    Ends lim (P₀ ++ R) d (lopSplitPiece p) ⟨frame (locals x fr c n4 lo len₀ res₀), μ'⟩
      (Tn [x.N, x.D, min c (x.w - lo)] + 34) fun σ' => ∃ (res : ℤ) (μ'' : ℕ → ℤ),
        σ' = ⟨frame (locals x fr c n4 (lo + min c (x.w - lo) : ℕ) (min c (x.w - lo) : ℕ) res),
          μ''⟩ ∧
        Seg μ'' x.out ((thinOut x.N x.D x.X x.Y x.WI x.WJ).take (lo + min c (x.w - lo))) ∧
        KeptBut μ μ'' fr x.out x.w := by
  obtain ⟨hp1, hzo, hU⟩ := hpre
  have hw := hok.space
  have hcells := hok.cells
  have hdep : d < lim.depth := by
    have := hok.depth
    simp only [lopSplitNeed] at this
    omega
  light_facts hp1
  have hlen := LopHosts.length_thinOut x.N x.D x.X x.Y hp1.lenWI hp1.lenWJ
  generalize hl : min c (x.w - lo) = len
  -- res := solver(N, D, len, U, x, y, wi + lo, wj + lo, out + lo, fr); lo := lo + len
  have fin : Ends lim (P₀ ++ R) d
      (.call p [v N, v DD, v LEN, v U, v X, v Y, v WI +' v LO, v WJ +' v LO, v OUT +' v LO, v FR]
        RES ;; .set LO (v LO +' v LEN)) ⟨frame (locals x fr c n4 lo len res₀), μ'⟩
      (Tn [x.N, x.D, len] + 22) fun σ' => ∃ (res : ℤ) (μ'' : ℕ → ℤ),
        σ' = ⟨frame (locals x fr c n4 (lo + len : ℕ) len res), μ''⟩ ∧
        Seg μ'' x.out ((thinOut x.N x.D x.X x.Y x.WI x.WJ).take (lo + len)) ∧
        KeptBut μ μ'' fr x.out x.w := by
    have hm : Meets lim (P₀ ++ R) p (d + 1)
        [x.N, x.D, len, x.U, x.x, x.y, (x.wi + lo : ℕ), (x.wj + lo : ℕ), (x.out + lo : ℕ), fr] μ'
        (Tn [x.N, x.D, len]) fun _ μ'' =>
          Seg μ'' (x.out + lo)
            (thinOut x.N x.D x.X x.Y ((x.WI.drop lo).take len) ((x.WJ.drop lo).take len)) ∧
          KeptBut μ' μ'' fr (x.out + lo) len :=
      hsol.meets R (piece x lo len) ⟨piece_pre (pre_keptBut hp1 hk) (by omega), hzo, hU⟩
        (ok_piece (l := len) hok (by omega))
    refine Ends.callToThen hm fun r μ'' ⟨hseg3, hk3⟩ => ?_
    rw [thinOut_piece] at hseg3
    refine Ends.setTo (lo + len : ℕ) ⟨r, μ'', rfl, ?_, fun b hb => ?_⟩
    · rw [List.take_add, seg_append, List.length_take, hlen, Nat.min_eq_left hlo.le]
      exact ⟨hseg.congr fun j hj => hk3 _ (by simp [hlen] at hj; omega), hseg3⟩
    · rw [hk3 b (by omega)]
      exact hk b hb
  -- len := c
  light_set (c : ℕ)
  -- if w - lo < c then len := w - lo
  refine Ends.next 10 (Ends.iteLast (fun h => ?_) (fun h => ?_))
  · obtain rfl : len = x.w - lo := by simp at h; omega
    exact Ends.setTo (x.w - lo : ℕ) fin
  · obtain rfl : len = c := by simp at h; omega
    exact Ends.skip fin

open LopArgs LopSplit in
/-- **split** solves #Lop-AE-SparseTri. -/
theorem split_spec {P₀ R : Program} {p : ℕ} {Tn : List ℕ → ℕ} {need : List ℕ → Need}
    (hsol : SolvesN lopCountTask P₀ p Tn need) {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : lopCountTask.Pre x μ fr) (hok : (lopSplitNeed need [x.N, x.D, x.w]).Ok lim fr d) :
    Ends lim (P₀ ++ R) d (lopSplitBody p) ⟨frame (lopCountTask.args x ++ [(fr : ℤ)]), μ⟩
      (lopSplitTime Tn [x.N, x.D, x.w]) fun σ' => lopCountTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  have hp1 := hpre.1
  have hcells := hok.cells
  light_facts hok hp1
  have hword : ((x.N ^ 4 + x.w * x.w * x.D + 2 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by simp only [lopSplitNeed]; exact_mod_cast (by omega)) hok.word
  have hlen := LopHosts.length_thinOut x.N x.D x.X x.Y hp1.lenWI hp1.lenWJ
  simp only [lopSplitTime]
  generalize hc : lopCapW x.N x.D x.w = c
  have hc1 : 1 ≤ c := hc ▸ one_le_capW _ _ _
  -- c := the length of the pieces
  light_piece (lopSplitCap_spec x μ fr hp1.N_pos hp1.D_pos hword) with _ ⟨lo, rfl⟩
  rw [hc]
  -- lo := 0
  light_set (0 : ℕ)
  -- while lo < w; before round i the first i pieces are answered
  refine (Ends.while (fun i σ => ∃ (len res : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame (locals x fr c (x.N ^ 4 : ℕ) (min (i * c) x.w : ℕ) len res), μ'⟩ ∧
      Seg μ' x.out ((thinOut x.N x.D x.X x.Y x.WI x.WJ).take (min (i * c) x.w)) ∧
      KeptBut μ μ' fr x.out x.w)
    (x.w ⌈/⌉ c) (fun i => Tn [x.N, x.D, min c (x.w - i * c)] + 34) ?start ?round ?done).mono
    ?time fun _ h => h
  case time =>
    rw [Finset.sum_congr rfl fun i _ =>
      show (v LO <' v W).cost + 1 + (Tn [x.N, x.D, min c (x.w - i * c)] + 34)
        = Tn [x.N, x.D, min c (x.w - i * c)] + 38 by simp only [Cond.cost, Expr.cost]; omega]
    simp only [Cond.cost, Expr.cost]
    omega
  case start =>
    exact ⟨0, 0, μ, by rw [Nat.zero_mul, Nat.zero_min]; rfl, by simp, fun _ _ => rfl⟩
  case done =>
    rintro _ ⟨len, res, μ', rfl, hseg, hk⟩
    have hcover : x.w ≤ x.w ⌈/⌉ c * c := Nat.le_ceilDiv_mul hc1
    rw [Nat.min_eq_right hcover] at hseg ⊢
    refine ⟨by light_side, by light_side, ?_, hk⟩
    rwa [← hlen, List.take_length] at hseg
  case round =>
    rintro i _ hi ⟨len, res, μ', rfl, hseg, hk⟩
    have hilt : i * c < x.w := (Nat.lt_ceilDiv_iff hc1).1 hi
    have hnext : min ((i + 1) * c) x.w = i * c + min c (x.w - i * c) := by
      have : (i + 1) * c = i * c + c := by ring
      omega
    rw [Nat.min_eq_left hilt.le] at hseg ⊢
    rw [hnext]
    refine ⟨by light_side, by light_side,
      (lopSplitPiece_spec hsol hpre hok _ len res hilt hseg hk).mono le_rfl ?_⟩
    rintro _ ⟨res', μ'', rfl, hseg', hk'⟩
    exact ⟨_, res', μ'', rfl, hseg', hk'⟩

/-! ## The need stays polynomial -/

/-- The numbers that the host itself forms: each parameter is at most X = (n + 1) (D + 1) (w + 1),
so n⁴ + w² D + 2 ≤ X⁴ + X³ + 2 ≤ 4 X⁴. -/
private theorem own_le_polyBound (n D w : ℕ) :
    n ^ 4 + w * w * D + 2 ≤ polyBound 2 4 [n, D, w] := by
  rw [show polyBound 2 4 [n, D, w] = 4 * ((n + 1) * ((D + 1) * (w + 1))) ^ 4 by simp [polyBound]]
  have hn : n + 1 ≤ (n + 1) * ((D + 1) * (w + 1)) := Nat.le_mul_of_pos_right _ (by positivity)
  have hDw : (D + 1) * (w + 1) ≤ (n + 1) * ((D + 1) * (w + 1)) :=
    Nat.le_mul_of_pos_left _ n.succ_pos
  have hD : D + 1 ≤ (D + 1) * (w + 1) := Nat.le_mul_of_pos_right _ w.succ_pos
  have hw : w + 1 ≤ (D + 1) * (w + 1) := Nat.le_mul_of_pos_left _ D.succ_pos
  generalize (n + 1) * ((D + 1) * (w + 1)) = X at *
  have hn' : n ≤ X := by omega
  have hD' : D ≤ X := by omega
  have hw' : w ≤ X := by omega
  have h1 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ (by omega)
  have h4 : n ^ 4 ≤ X ^ 4 := by gcongr
  have h3 : w * w * D ≤ X ^ 4 :=
    calc w * w * D ≤ X * X * X := by gcongr
      _ = X ^ 3 := by ring
      _ ≤ X ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

/-- What the solver needs on the pieces, which have at most w query pairs. -/
private theorem sup_le_polyBound {f : List ℕ → ℕ} {s e : ℕ} (hf : ∀ ps, f ps ≤ polyBound s e ps)
    (n D w : ℕ) : ((Finset.range (w + 1)).sup fun l => f [n, D, l]) ≤ polyBound s e [n, D, w] := by
  refine Finset.sup_le fun l hl => (hf _).trans ?_
  have hl' : l ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  gcongr

/-- The need of the host is polynomially bounded if that of the solver is. -/
theorem polyNeedN_split {need : List ℕ → Need} (h : PolyNeedN need) :
    PolyNeedN (lopSplitNeed need) := by
  obtain ⟨s, e, h⟩ := h
  refine ⟨1 + (2 + s), 4 + e, fun ps => ?_⟩
  match ps with
  | [n, D, w] =>
    have own := own_le_polyBound n D w
    exact ⟨add_le_polyBound own (sup_le_polyBound (fun ps => (h ps).1) n D w),
      (sup_le_polyBound (fun ps => (h ps).2.1) n D w).trans
        (polyBound_mono (by omega) (by omega) _),
      add_le_polyBound (le_trans (by omega) own) (sup_le_polyBound (fun ps => (h ps).2.2) n D w)⟩
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
    exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

end LopSplitHost

open LopSplitHost

/-- **Corollary 15, the general case**: a solver for the instances
of #Lop-AE-SparseTri(n, D) with at most n²/√D query pairs gives one for every set W of query pairs.
"For larger W, apply the theorem [Theorem 5] to each of at most ⌈|W|√D/n²⌉ + 1 pieces." -/
theorem claim_lopSplit : Claim.LopSplit lightModel := by
  refine ⟨38, fun T hT => ?_⟩
  obtain ⟨P, p, Tn, need, hneed, hsol, htime⟩ := hT
  refine ⟨P ++ [lopSplitBody p], P.length, lopSplitTime Tn, lopSplitNeed need, polyNeedN_split
    hneed, ?_, fun n D w w' hn hD hw => ?_⟩
  · refine ⟨lopSplitBody p, by simp, fun R lim d x μ fr hpre hok => ?_⟩
    rw [List.append_assoc]
    exact split_spec hsol hpre hok
  · beta_reduce
    generalize hS : splitCap n D = S
    have hTS : ∀ l ≤ S, (Tn [n, D, l] : ℝ) ≤ T n D S := fun l hl => htime n D l S hn hD hl
    have hT0 : (0 : ℝ) ≤ T n D S := le_trans (by positivity) (hTS 0 (Nat.zero_le _))
    have hR : ((w ⌈/⌉ lopCapW n D w : ℕ) : ℝ) ≤ (⌈(w' : ℝ) / (S : ℝ)⌉₊ : ℝ) := by
      rw [← hS]
      exact_mod_cast ceilDiv_capW_le n hD hw
    have hsum : ((∑ i ∈ Finset.range (w ⌈/⌉ lopCapW n D w),
      (Tn [n, D, min (lopCapW n D w) (w - i * lopCapW n D w)] + 38) : ℕ) : ℝ) ≤
        ((w ⌈/⌉ lopCapW n D w : ℕ) : ℝ) * (T n D S + 38) := by
      push_cast
      calc ∑ i ∈ Finset.range (w ⌈/⌉ lopCapW n D w),
        ((Tn [n, D, min (lopCapW n D w) (w - i * lopCapW n D w)] : ℝ) + 38)
          ≤ ∑ _i ∈ Finset.range (w ⌈/⌉ lopCapW n D w), (T n D S + 38) :=
            Finset.sum_le_sum fun i _ => by
              have := hTS (min (lopCapW n D w) (w - i * lopCapW n D w))
                ((Nat.min_le_left _ _).trans (hS ▸ capW_le_splitCap n hD w))
              linarith
        _ = ((w ⌈/⌉ lopCapW n D w : ℕ) : ℝ) * (T n D S + 38) := by simp; ring
    have hnD : (0 : ℝ) ≤ (n : ℝ) * (D : ℝ) := by positivity
    have h1 : ((w ⌈/⌉ lopCapW n D w : ℕ) : ℝ) * (T n D S + 38) ≤ (⌈(w' : ℝ) / (S : ℝ)⌉₊ : ℝ) *
      (T n D S + 38 * ((n : ℝ) * (D : ℝ) + 1)) :=
      mul_le_mul hR (by linarith) (by linarith) (by positivity)
    have h2 : (w : ℝ) ≤ w' := by exact_mod_cast hw
    simp only [lopSplitTime]
    push_cast at hsum ⊢
    linarith

end Light.Sec3

end
end

section

/-!
# Running-time claims of Section 3.1: Corollaries 15 and 16

All lemmas are about an arbitrary interpretation `M : DetTimeModel` of "is solved in time T".

* Corollary 15, first case, from Theorem 5 ("Apply Theorem 5 with N = n to the two biadjacency
  matrices"): `Corollary15.first_of_theorem_5`.
* Corollary 15, general case ("splitting W into sets of at most n²/√D query pairs"):
  `Corollary15.general_of_theorem_5`.  One call costs `O(n² log² D / D^{1/18})`, and all calls
  with the overhead cost `O((n² + |W| √D) log² D / D^{1/18})` (`dominated_calls`).
* Corollary 16 from Corollary 26 ("This is Corollary 26 with N = n"):
  `Corollary16.of_corollary_26`.

In each deduction the overheads `n D`, `|W|` and `1` of writing the matrices and copying the answers
are at most the bound of the corollary, because `n ≥ D^18`.  The bounds are added up by the calculus
of `Dominated` on the parameters `n`, `D`, `w`.
-/

@[expose] public section

namespace ThreeSumApsp

/-! ## The calculus on the parameters `n`, `D`, `w` -/

/-- The parameters of an instance of (#)Lop-AE-SparseTri: `n` and `D` as in Definition 13, and the
number `w` of query pairs. -/
structure LopSize where
  /-- The number of vertices of the two large parts. -/
  n : ℕ
  /-- The bound on the number of vertices of the middle part. -/
  D : ℕ
  /-- The number of query pairs. -/
  w : ℕ

/-- From the time `T` for the product of the two biadjacency matrices to the times for counting and
for detection (the claims `LopCountFromThinProduct` and `LopDetectFromCount`): if `T` and the
overheads `n D`, `w` and `1` are `O(g)`, so are the two times, with one constant. -/
private theorem exists_const_count_detect {dom : LopSize → Prop} {T g : LopSize → ℝ} (C₁ C₃ : ℝ)
    (hT : Dominated dom T g) (hnD : Dominated dom (fun p => (p.n : ℝ) * p.D) g)
    (hw : Dominated dom (fun p => (p.w : ℝ)) g) (hone : Dominated dom (fun _ => (1 : ℝ)) g)
    (hg : ∀ p, dom p → 0 ≤ g p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, dom p → T p + C₁ * ((p.n : ℝ) * p.D + p.w + 1) ≤ C * g p ∧
      T p + C₁ * ((p.n : ℝ) * p.D + p.w + 1) + C₃ * ((p.w : ℝ) + 1) ≤ C * g p := by
  have hcount := hT.add (((hnD.add hw).add hone).const_mul_of_nonneg C₁ fun p _ => by positivity)
  exact hcount.exists_const_and
    (hcount.add ((hw.add hone).const_mul_of_nonneg C₃ fun p _ => by positivity)) hg hg

/-! ## Corollary 15, the first case -/

/-- The deduction of the first case of Corollary 15 from Theorem 5: "Apply Theorem 5 with
N = n to the two biadjacency matrices". -/
theorem Corollary15.first_of_theorem_5 (M : DetTimeModel) (h5 : Claim.Theorem_5 M)
    (hlop : Claim.LopCountFromThinProduct M) (hdet : Claim.LopDetectFromCount M) :
    Claim.Corollary_15_first M := by
  obtain ⟨C₁, hlop⟩ := hlop
  obtain ⟨C₃, hdet⟩ := hdet
  obtain ⟨C, T, hT, hb⟩ := h5 0
  obtain ⟨K, hK0, hK⟩ := exists_const_count_detect C₁ C₃
    (dom := fun p => (∃ k : ℕ, p.D = 4 ^ k) ∧ 4 ≤ p.D ∧ p.D ^ 18 ≤ p.n ∧
      (p.w : ℝ) ≤ (p.n : ℝ) ^ 2 / Real.sqrt p.D)
    (T := fun p => T p.n p.D p.w 1)
    (g := fun p => thinBound p.n p.D)
    (.of_exists_const ⟨C, fun p ⟨hk, hD, hDn, hw⟩ =>
      hb p.n p.D p.w 1 hk hD hDn hw (Real.rpow_zero _).ge⟩ fun p _ => by positivity)
    (.of_le fun p ⟨_, hD, hDn, _⟩ => mul_le_thinBound hD hDn)
    (.of_le fun p ⟨_, hD, _, hw⟩ => hw.trans (sq_div_sqrt_le_thinBound p.n hD))
    (.of_le fun p ⟨_, hD, hDn, _⟩ => one_le_thinBound hD hDn)
    fun p _ => by positivity
  exact ⟨K, _, _, hK0, hlop T hT, hdet _ (hlop T hT), fun n D w hk hD hDn hw =>
    hK ⟨n, D, w⟩ ⟨hk, hD, hDn, hw⟩⟩

/-! ## Corollary 15, the general case -/

/-- "For larger W, apply the theorem to each of at most [...] pieces": if one call costs
`O(n² log² D / D^{1/18})`, then all calls cost `O((n² + w √D) log² D / D^{1/18})`. -/
private theorem dominated_calls {dom : LopSize → Prop} {call : LopSize → ℝ}
    (hdom : ∀ p, dom p → 1 ≤ p.D ∧ 1 ≤ p.n)
    (hcall : Dominated dom call fun p => thinBound p.n p.D) :
    Dominated dom (fun p => (⌈(p.w : ℝ) / (splitCap p.n p.D : ℝ)⌉₊ : ℝ) * call p)
      fun p => splitBound p.n p.D p.w := by
  have hnumber : Dominated dom (fun p => (⌈(p.w : ℝ) / (splitCap p.n p.D : ℝ)⌉₊ : ℝ)) fun p =>
      ((p.n : ℝ) ^ 2 + (p.w : ℝ) * Real.sqrt p.D) / (p.n : ℝ) ^ 2 :=
    .of_le_const_mul zero_le_two fun p hp => ceil_div_splitCap_le p.w (hdom p hp).1 (hdom p hp).2
  refine ((hcall.mul_left fun p _ => Nat.cast_nonneg _).trans
    (hnumber.mul_right fun p _ => by positivity)).congr (fun _ _ => rfl) fun p hp => ?_
  have hn0 : (p.n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (hdom p hp).2)
  rw [thinBound, splitBound]
  field_simp

/-- The deduction of the general case of Corollary 15 from Theorem 5: "For larger W, apply
the theorem to each of at most [...] pieces." -/
theorem Corollary15.general_of_theorem_5 (M : DetTimeModel) (h5 : Claim.Theorem_5 M)
    (hlop : Claim.LopCountFromThinProduct M) (hsplit : Claim.LopSplit M)
    (hdet : Claim.LopDetectFromCount M) : Claim.Corollary_15_general M := by
  obtain ⟨C₁, hlop⟩ := hlop
  obtain ⟨C₂, hsplit⟩ := hsplit
  obtain ⟨C₃, hdet⟩ := hdet
  obtain ⟨C, T, hT, hb⟩ := h5 0
  have hcount := hsplit _ (hlop T hT)
  set dom : LopSize → Prop := fun p => (∃ k : ℕ, p.D = 4 ^ k) ∧ 4 ≤ p.D ∧ p.D ^ 18 ≤ p.n
  -- The parts of one call, on a piece of `splitCap n D ≤ n² / √D` query pairs.
  have hproduct : Dominated dom (fun p => T p.n p.D (splitCap p.n p.D) 1) fun p =>
      thinBound p.n p.D :=
    .of_exists_const ⟨C, fun p ⟨hk, hD, hDn⟩ => hb p.n p.D _ 1 hk hD hDn
      (splitCap_le (by omega) hDn) (Real.rpow_zero _).ge⟩ fun p _ => by positivity
  have hnD : Dominated dom (fun p => (p.n : ℝ) * p.D) fun p => thinBound p.n p.D :=
    .of_le fun p ⟨_, hD, hDn⟩ => mul_le_thinBound hD hDn
  have hcap : Dominated dom (fun p => (splitCap p.n p.D : ℝ)) fun p => thinBound p.n p.D :=
    .of_le fun p ⟨_, hD, hDn⟩ =>
      (splitCap_le (by omega) hDn).trans (sq_div_sqrt_le_thinBound p.n hD)
  have hone : Dominated dom (fun _ => (1 : ℝ)) fun p => thinBound p.n p.D :=
    .of_le fun p ⟨_, hD, hDn⟩ => one_le_thinBound hD hDn
  -- All calls, and the overhead `w + 1`.
  have hcalls := dominated_calls
    (fun p ⟨_, hD, hDn⟩ => ⟨by omega, (Nat.one_le_pow _ _ (by omega)).trans hDn⟩)
    ((hproduct.add (((hnD.add hcap).add hone).const_mul_of_nonneg C₁ fun p _ => by positivity)).add
      ((hnD.add hone).const_mul_of_nonneg C₂ fun p _ => by positivity))
  have hover : Dominated dom (fun p => (p.w : ℝ) + 1) fun p => splitBound p.n p.D p.w :=
    .of_le fun p ⟨_, hD, hDn⟩ => add_one_le_splitBound p.w hD hDn
  have htotal := hcalls.add (hover.const_mul_of_nonneg C₂ fun p _ => by positivity)
  obtain ⟨K, hK0, hK⟩ := htotal.exists_const_and
    (htotal.add (hover.const_mul_of_nonneg C₃ fun p _ => by positivity))
    (fun p _ => by positivity) fun p _ => by positivity
  exact ⟨K, _, _, hK0, hcount, hdet _ hcount, fun n D w hk hD hDn => hK ⟨n, D, w⟩ ⟨hk, hD, hDn⟩⟩

/-! ## Corollary 16 -/

/-- The deduction of Corollary 16 from Corollary 26: "This is Corollary 26 with N = n,
applied to the two biadjacency matrices as above." -/
theorem Corollary16.of_corollary_26 (M : DetTimeModel)
    (h26 : Claim.Corollary_26_wanted M) (hlop : Claim.LopCountFromThinProduct M)
    (hdet : Claim.LopDetectFromCount M) : Claim.Corollary_16 M := by
  obtain ⟨C₁, hlop⟩ := hlop
  obtain ⟨C₃, hdet⟩ := hdet
  obtain ⟨C, T, hT, hb⟩ := h26 0
  obtain ⟨K, hK0, hK⟩ := exists_const_count_detect C₁ C₃
    (dom := fun p => 1 ≤ p.D ∧ p.D ^ 18 ≤ p.n) (T := fun p => T p.n p.D p.w 1)
    (g := fun p => wantedBound p.n p.D p.w)
    (.of_exists_const ⟨C, fun p ⟨hD, hDn⟩ => hb p.n p.D p.w 1 hD hDn (Real.rpow_zero _).ge⟩
      fun p _ => by positivity)
    (.of_le fun p ⟨hD, hDn⟩ => (mul_le_sq_div_rpow hD hDn (by norm_num)).trans
      (sq_div_rpow_le_wantedBound p.n p.D p.w))
    (.of_le fun p ⟨hD, _⟩ => (le_mul_of_one_le_right p.w.cast_nonneg
      (Real.one_le_rpow (Nat.one_le_cast.2 hD) (by norm_num))).trans
        (le_add_of_nonneg_right (by positivity)))
    (.of_le fun p ⟨hD, hDn⟩ => one_le_wantedBound hD hDn p.w)
    fun p _ => by positivity
  exact ⟨K, _, _, hK0, hlop T hT, hdet _ (hlop T hT), fun n D w hD hDn => hK ⟨n, D, w⟩ ⟨hD, hDn⟩⟩

end ThreeSumApsp

end
end

section

/-!
# The cost analysis of Theorem 19 for a general choice of the parameters

The two halves of the proof of Theorem 19 are the same computation with different numbers.  Both
apply Theorem 17 with a number `D ≥ 16` between `n^{1/18}/c` and `n^{1/18}` and with `g = ⌈D^η⌉`,
and solve each of the at most `4ng` instances with a saving `D^{2η}`.  Such a pair `D`, `η` is a
`Choice`, and the computation is carried out here for every choice.

1. A choice satisfies the hypotheses `16 ≤ D ≤ n` and `1 ≤ g ≤ √D` of Theorem 17 and the hypothesis
   `D^18 ≤ n` of Corollaries 15 and 16 (`Choice.sixteen_le`, `Choice.le_n`, `Choice.one_le_ceil`,
   `Choice.ceil_le_sqrt`, `Choice.pow_eighteen_le`).
2. The lower bound on `D` gives `D^{-η} ≤ c^η n^{-η/18}` (`Choice.saving`), and the upper bound
   gives `D^a ≤ n^{a/18}` (`Choice.rpow_le_rpow_div`).
3. Each of the four terms of the running time is `O(n^{3-η/18})` up to logarithms: the instances
   (`Choice.instances_le`) and the scans (`Choice.scans_le`) by the first bound, the choice of `p`
   (`Choice.strassen_le`) and building the instances (`Choice.build_le`) by the second.
4. So is their sum (`exists_total_le`).
-/

@[expose] public section

namespace ThreeSumApsp

namespace Theorem19

/-- A choice of the parameters of Theorem 17 as in both halves of the proof of Theorem 19: `D ≥ 16`
lies between `n^{1/18}/c` and `n^{1/18}`, and `g = ⌈D^η⌉` with `0 ≤ η ≤ 1/4`. -/
structure Choice (n D : ℕ) (η c : ℝ) : Prop where
  /-- `D ≥ 16`, as Theorem 17 asks. -/
  sixteen_le : 16 ≤ D
  /-- `D ≤ n^{1/18}`. -/
  le_root : (D : ℝ) ≤ (n : ℝ) ^ (1 / 18 : ℝ)
  /-- `D ≥ n^{1/18}/c`. -/
  root_div_le : (n : ℝ) ^ (1 / 18 : ℝ) / c ≤ (D : ℝ)
  /-- The constant `c` is positive. -/
  c_pos : 0 < c
  /-- `η ≥ 0`. -/
  η_nonneg : 0 ≤ η
  /-- `η ≤ 1/4`, so that `g ≤ √D`. -/
  η_le : η ≤ 1 / 4

/-- `x ≤ n^{1/18}` says that `x^18 ≤ n`. -/
theorem le_root_iff (x n : ℕ) : (x : ℝ) ≤ (n : ℝ) ^ (1 / 18 : ℝ) ↔ x ^ 18 ≤ n := by
  have h := Real.natCast_le_rpow_inv_iff (e := 18) (by norm_num) x n
  rwa [show ((18 : ℕ) : ℝ)⁻¹ = 1 / 18 by norm_num] at h

/-- `n^{1/18} ≥ 16` for `n ≥ 16^18`. -/
theorem sixteen_le_root {n : ℕ} (hn : 16 ^ 18 ≤ n) : (16 : ℝ) ≤ (n : ℝ) ^ (1 / 18 : ℝ) := by
  exact_mod_cast (le_root_iff 16 n).mpr hn

namespace Choice

variable {n D : ℕ} {η c : ℝ} (P : Choice n D η c)
include P

/-! ### The hypotheses of Theorem 17 and of Corollaries 15 and 16 -/

/-- "Corollary 15 [...] applies because D^{18} ≤ n", and likewise Corollary 16. -/
theorem pow_eighteen_le : D ^ 18 ≤ n :=
  (le_root_iff D n).mp P.le_root

/-- `D ≤ n`, as Theorem 17 asks. -/
theorem le_n : D ≤ n :=
  (Nat.le_self_pow (by norm_num) D).trans P.pow_eighteen_le

private theorem one_le_D : (1 : ℝ) ≤ D :=
  Nat.one_le_cast.mpr (le_trans (by norm_num) P.sixteen_le)

private theorem D_pos : (0 : ℝ) < D :=
  zero_lt_one.trans_le P.one_le_D

private theorem one_le_n : (1 : ℝ) ≤ n :=
  P.one_le_D.trans (Nat.cast_le.mpr P.le_n)

private theorem n_pos : (0 : ℝ) < n :=
  zero_lt_one.trans_le P.one_le_n

private theorem one_le_rpow : 1 ≤ (D : ℝ) ^ η :=
  Real.one_le_rpow P.one_le_D P.η_nonneg

/-- `g ≥ 1`, as Theorem 17 asks. -/
theorem one_le_ceil : 1 ≤ ⌈(D : ℝ) ^ η⌉₊ :=
  Nat.ceil_pos.mpr (zero_lt_one.trans_le P.one_le_rpow)

/-- `g ≤ 2 D^η`: rounding up a number that is at least 1 at most doubles it. -/
private theorem ceil_le : (⌈(D : ℝ) ^ η⌉₊ : ℝ) ≤ 2 * (D : ℝ) ^ η :=
  Nat.ceil_le_two_mul ((by norm_num : (2 : ℝ)⁻¹ ≤ 1).trans P.one_le_rpow)

/-- `g ≤ √D`, as Theorem 17 asks: with `r = D^{1/4} ≥ 2` we have `g ≤ 2 D^η ≤ 2r ≤ r² = √D`. -/
theorem ceil_le_sqrt : (⌈(D : ℝ) ^ η⌉₊ : ℝ) ≤ √(D : ℝ) := by
  have htwo : (2 : ℝ) ≤ (D : ℝ) ^ (1 / 4 : ℝ) :=
    calc (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
          rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
      _ ≤ (D : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by exact_mod_cast P.sixteen_le) (by norm_num)
  calc (⌈(D : ℝ) ^ η⌉₊ : ℝ) ≤ 2 * (D : ℝ) ^ η := P.ceil_le
    _ ≤ 2 * (D : ℝ) ^ (1 / 4 : ℝ) := by
        gcongr
        exacts [P.one_le_D, P.η_le]
    _ ≤ (D : ℝ) ^ (1 / 4 : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ) := by gcongr
    _ = √(D : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add P.D_pos]
        norm_num

/-! ### Logarithms -/

/-- `log n ≥ 1`, because `n ≥ D ≥ 16`. -/
theorem one_le_log : 1 ≤ Real.log n :=
  Real.one_le_log_natCast_of_three_le ((by norm_num : 3 ≤ 16).trans (P.sixteen_le.trans P.le_n))

/-- `log D ≤ log n`. -/
theorem log_le_log : Real.log D ≤ Real.log n :=
  Real.log_le_log P.D_pos (Nat.cast_le.mpr P.le_n)

/-! ### Powers of `D` in terms of `n` -/

/-- "Finally D^{−1/36} ≤ 4^{1/36} n^{−1/648}", and "D ≥ n^{1/18}/2 gives D^{−0.0315} ≤ 2
n^{−0.0315/18}".  In general, `D ≥ n^{1/18}/c` gives `D^{-η} ≤ c^η n^{-η/18}`. -/
private theorem saving : (D : ℝ) ^ (-η) ≤ c ^ η * (n : ℝ) ^ (-(η / 18)) := by
  have hroot : 0 < (n : ℝ) ^ (1 / 18 : ℝ) := Real.rpow_pos_of_pos P.n_pos _
  calc (D : ℝ) ^ (-η) ≤ ((n : ℝ) ^ (1 / 18 : ℝ) / c) ^ (-η) :=
        Real.rpow_le_rpow_of_nonpos (div_pos hroot P.c_pos) P.root_div_le
          (neg_nonpos.mpr P.η_nonneg)
    _ = ((n : ℝ) ^ (1 / 18 : ℝ)) ^ (-η) / c ^ (-η) := Real.div_rpow hroot.le P.c_pos.le _
    _ = c ^ η * (n : ℝ) ^ (-(η / 18)) := by
        rw [← Real.rpow_mul P.n_pos.le, Real.rpow_neg P.c_pos.le, div_inv_eq_mul, mul_comm,
          show 1 / 18 * -η = -(η / 18) by ring]

/-- `n³ D^{-η} ≤ c^η n^{3-η/18}`. -/
private theorem cube_mul_saving_le :
    (n : ℝ) ^ 3 * (D : ℝ) ^ (-η) ≤ c ^ η * (n : ℝ) ^ (3 - η / 18) :=
  calc (n : ℝ) ^ 3 * (D : ℝ) ^ (-η) ≤ (n : ℝ) ^ 3 * (c ^ η * (n : ℝ) ^ (-(η / 18))) := by
        gcongr
        exact P.saving
    _ = c ^ η * (n : ℝ) ^ (3 - η / 18) := by
        rw [sub_eq_add_neg, Real.rpow_add P.n_pos, Real.rpow_ofNat]
        ring

/-- `D^a ≤ n^{a/18}` for `a ≥ 0`. -/
private theorem rpow_le_rpow_div {a : ℝ} (ha : 0 ≤ a) : (D : ℝ) ^ a ≤ (n : ℝ) ^ (a / 18) :=
  calc (D : ℝ) ^ a ≤ ((n : ℝ) ^ (1 / 18 : ℝ)) ^ a := Real.rpow_le_rpow D.cast_nonneg P.le_root ha
    _ = (n : ℝ) ^ (a / 18) := by
        rw [← Real.rpow_mul n.cast_nonneg, show 1 / 18 * a = a / 18 by ring]

/-- A power `n^b` with `b ≤ 2.9` is at most `n^{3-η/18} Λ`, for every factor `Λ ≥ 1`. -/
private theorem rpow_le_of_le {b Λ : ℝ} (hb : b ≤ 2.9) (hΛ : 1 ≤ Λ) :
    (n : ℝ) ^ b ≤ (n : ℝ) ^ (3 - η / 18) * Λ :=
  (Real.rpow_le_rpow_of_exponent_le P.one_le_n (by linarith [P.η_le])).trans
    (le_mul_of_one_le_right (Real.rpow_nonneg n.cast_nonneg _) hΛ)

/-! ### The four terms of the running time

`Λ` is the logarithmic factor of the result, `log² n` or `log n`. -/

/-- "The O(nD^{1/36}) instances cost O(n² log² D/D^{1/18}) each, so O(n³ D^{−1/36} log² n) in all",
and "The instances cost O(nD^{0.0315}) · O(n²/D^{0.063}) = O(n³ D^{−0.0315})".  `X` is the
logarithmic factor in the cost of one instance, `log² D` or 1. -/
private theorem instances_le {X Λ : ℝ} (hX : 0 ≤ X) (hXΛ : X ≤ Λ) :
    4 * (n : ℝ) * (⌈(D : ℝ) ^ η⌉₊ : ℝ) * ((n : ℝ) ^ 2 * X / (D : ℝ) ^ (2 * η))
      ≤ 8 * (c ^ η * ((n : ℝ) ^ (3 - η / 18) * Λ)) := by
  have hΛ : 0 ≤ Λ := hX.trans hXΛ
  have hdiv : (D : ℝ) ^ η / (D : ℝ) ^ (2 * η) = (D : ℝ) ^ (-η) := by
    rw [← Real.rpow_sub P.D_pos, show η - 2 * η = -η by ring]
  calc 4 * (n : ℝ) * (⌈(D : ℝ) ^ η⌉₊ : ℝ) * ((n : ℝ) ^ 2 * X / (D : ℝ) ^ (2 * η))
      ≤ 4 * (n : ℝ) * (2 * (D : ℝ) ^ η) * ((n : ℝ) ^ 2 * Λ / (D : ℝ) ^ (2 * η)) := by
        gcongr
        exact P.ceil_le
    _ = 8 * ((n : ℝ) ^ 3 * ((D : ℝ) ^ η / (D : ℝ) ^ (2 * η)) * Λ) := by ring
    _ ≤ 8 * (c ^ η * (n : ℝ) ^ (3 - η / 18) * Λ) := by
        rw [hdiv]
        gcongr 8 * (?_ * Λ)
        exact P.cube_mul_saving_le
    _ = 8 * (c ^ η * ((n : ℝ) ^ (3 - η / 18) * Λ)) := by ring

/-- "the scans cost O(n³ D^{−1/36} log n)", and "the scans O(n³ D^{−0.0315} log n)", from the term
`κ n³ log n/g` of Theorem 17. -/
private theorem scans_le {κ Λ : ℝ} (hκ : 0 ≤ κ) (hΛ : Real.log n ≤ Λ) :
    termScans n ⌈(D : ℝ) ^ η⌉₊ κ ≤ κ * (c ^ η * ((n : ℝ) ^ (3 - η / 18) * Λ)) := by
  have hpos : 0 < (D : ℝ) ^ η := Real.rpow_pos_of_pos P.D_pos η
  have hΛ0 : 0 ≤ Λ := (Real.log_natCast_nonneg n).trans hΛ
  calc κ * (n : ℝ) ^ 3 * Real.log n / (⌈(D : ℝ) ^ η⌉₊ : ℝ)
      ≤ κ * (n : ℝ) ^ 3 * Λ / (D : ℝ) ^ η := by
        gcongr
        exact Nat.le_ceil _
    _ = κ * ((n : ℝ) ^ 3 * (D : ℝ) ^ (-η) * Λ) := by
        rw [Real.rpow_neg P.D_pos.le]
        ring
    _ ≤ κ * (c ^ η * (n : ℝ) ^ (3 - η / 18) * Λ) := by
        gcongr κ * (?_ * Λ)
        exact P.cube_mul_saving_le
    _ = κ * (c ^ η * ((n : ℝ) ^ (3 - η / 18) * Λ)) := by ring

/-- "the choice of p costs O(n^{log₂ 7} D^{3/2}) = O(n^{2.9}) with Strassen's algorithm" (both
cases): `log₂ 7 + (3/2)/18 < 2.81 + 0.09`.  Strassen's exponent stands for the `ω + o(1)` of
Theorem 17. -/
private theorem strassen_le {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    termPrime strassen n D ≤ (n : ℝ) ^ (3 - η / 18) * Λ :=
  calc (n : ℝ) ^ (Real.logb 2 7) * (D : ℝ) ^ (3 / 2 : ℝ)
      ≤ (n : ℝ) ^ (Real.logb 2 7) * (n : ℝ) ^ (3 / 2 / 18 : ℝ) := by
        gcongr
        exact P.rpow_le_rpow_div (by norm_num)
    _ = (n : ℝ) ^ (Real.logb 2 7 + 3 / 2 / 18) := (Real.rpow_add P.n_pos _ _).symm
    _ ≤ (n : ℝ) ^ (3 - η / 18) * Λ := P.rpow_le_of_le (by linarith [Real.logb_two_seven_lt]) hΛ

/-- "building the instances costs O(n² D^{1.03})", respectively "O(n² D^{1.04})", from the term
`n² D g` of Theorem 17: it is at most `2 n² D^{1+η} ≤ 2 n^{2+(1+η)/18}`. -/
private theorem build_le {Λ : ℝ} (hΛ : 1 ≤ Λ) :
    termBuild n D ⌈(D : ℝ) ^ η⌉₊ ≤ 2 * ((n : ℝ) ^ (3 - η / 18) * Λ) :=
  calc (n : ℝ) ^ 2 * (D : ℝ) * (⌈(D : ℝ) ^ η⌉₊ : ℝ)
      ≤ (n : ℝ) ^ 2 * (D : ℝ) * (2 * (D : ℝ) ^ η) := by
        gcongr
        exact P.ceil_le
    _ = 2 * ((n : ℝ) ^ 2 * (D : ℝ) ^ (1 + η)) := by
        rw [Real.rpow_add P.D_pos, Real.rpow_one]
        ring
    _ ≤ 2 * ((n : ℝ) ^ 2 * (n : ℝ) ^ ((1 + η) / 18)) := by
        gcongr
        exact P.rpow_le_rpow_div (by linarith [P.η_nonneg])
    _ = 2 * (n : ℝ) ^ (2 + (1 + η) / 18) := by rw [Real.rpow_add P.n_pos, Real.rpow_ofNat]
    _ ≤ 2 * ((n : ℝ) ^ (3 - η / 18) * Λ) := by
        gcongr
        exact P.rpow_le_of_le (by linarith [P.η_le]) hΛ

end Choice

/-- **The cost analysis of Theorem 19**, for every choice of the parameters: the time is `O(κ
n^{3-η/18} Λ)`.  The left side is the bound of Theorem 17: the number `4ng` of instances times the
cost `a n² X/D^{2η}` of one instance, plus `b` times the three terms of the additional time (with
Strassen's exponent).  `a` and `b` stand for the constants hidden in the two `O(·)`, `X` is the
logarithmic factor in the cost of one instance, and `Λ` the one in the result.  `κ` is the exponent
in the bound on the weights, the paper's ν; the paper hides it in the `O(·)`.  The constant `C`
depends only on `c` and `η` and is chosen before `n` and `D`, which is why `c ≥ 0` is asked for
separately. -/
theorem exists_total_le {c : ℝ} (hc : 0 ≤ c) (η : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n D : ℕ}, Choice n D η c → ∀ {a b κ X Λ : ℝ}, 0 ≤ a → 0 ≤ b → 1 ≤ κ →
      0 ≤ X → X ≤ Λ → Real.log n ≤ Λ →
      4 * (n : ℝ) * (⌈(D : ℝ) ^ η⌉₊ : ℝ) * (a * ((n : ℝ) ^ 2 * X / (D : ℝ) ^ (2 * η)))
        + b * (termScans n ⌈(D : ℝ) ^ η⌉₊ κ + termPrime strassen n D + termBuild n D ⌈(D : ℝ) ^ η⌉₊)
        ≤ C * ((a + b) * (κ * ((n : ℝ) ^ (3 - η / 18) * Λ))) := by
  have hcη : 0 ≤ c ^ η := Real.rpow_nonneg hc η
  refine ⟨8 * c ^ η + 3, by positivity, fun {n D} P {a b κ X Λ} ha hb hκ hX hXΛ hlogΛ => ?_⟩
  -- The scans carry the factor `κ`.  The other three terms are bounded with the logarithmic factor
  -- `κ Λ`, which is at least `Λ`, hence at least `X` and 1.
  have hΛ : 1 ≤ Λ := P.one_le_log.trans hlogΛ
  have hΛκ : Λ ≤ κ * Λ := le_mul_of_one_le_left (zero_le_one.trans hΛ) hκ
  have hinstances := P.instances_le hX (hXΛ.trans hΛκ)
  have hscans := P.scans_le (zero_le_one.trans hκ) hlogΛ
  have hstrassen := P.strassen_le (hΛ.trans hΛκ)
  have hbuild := P.build_le (hΛ.trans hΛκ)
  set R := (n : ℝ) ^ (3 - η / 18) * (κ * Λ) with hR
  have hR0 : 0 ≤ R := by positivity
  have hcηR : 0 ≤ c ^ η * R := mul_nonneg hcη hR0
  rw [show κ * (c ^ η * ((n : ℝ) ^ (3 - η / 18) * Λ)) = c ^ η * R by rw [hR]; ring] at hscans
  -- Now `hinstances` bounds the instances by `8 c^η R`, `hscans` the scans by `c^η R`,
  -- `hstrassen` the choice of `p` by `R`, and `hbuild` the building by `2 R`.
  calc _ = a * (4 * (n : ℝ) * (⌈(D : ℝ) ^ η⌉₊ : ℝ) * ((n : ℝ) ^ 2 * X / (D : ℝ) ^ (2 * η)))
        + b * (termScans n ⌈(D : ℝ) ^ η⌉₊ κ + termPrime strassen n D
          + termBuild n D ⌈(D : ℝ) ^ η⌉₊) := by ring
    _ ≤ a * ((8 * c ^ η + 3) * R) + b * ((8 * c ^ η + 3) * R) := by
        gcongr a * ?_ + b * ?_
        · linarith [hinstances, hR0]
        · linarith [hscans, hstrassen, hbuild, hcηR]
    _ = (8 * c ^ η + 3) * ((a + b) * (κ * ((n : ℝ) ^ (3 - η / 18) * Λ))) := by
        rw [hR]
        ring

end Theorem19

end ThreeSumApsp

end
end

section

/-!
# Theorem 19 and Remark 20: Exact Triangle in truly subcubic time (Section 3.3)

Theorem 19 applies the reduction of Theorem 17 with `D` about `n^{1/18}` and `g = ⌈D^η⌉`, and solves
each instance by a corollary of Section 3.1: by Corollary 15 with `η = 1/36`, where `D` is the
largest power of four with `D ≤ n^{1/18}`, and by Corollary 16 with `η = 0.0315`, where
`D = ⌊n^{1/18}⌋`.  This file has the arithmetic of the proof.  The deduction of the running time
from Theorem 17 that uses it is `Theorem19.explicit_of_theorem_17_corollary_15` and
`Theorem19.explicit_of_theorem_17_corollary_16`, and the theorem about programs is
`wordRam_theorem_19`.

1. Both choices of the parameters, `paramD₅` with `paramG₅` and `paramD₂₆` with `paramG₂₆`, are a
   `Theorem19.Choice` (`Theorem19.choice_theorem_5`, `Theorem19.choice_corollary_26`).  So they
   satisfy the hypotheses of Theorem 17 and of the two corollaries (`Choice.sixteen_le`,
   `Choice.le_n`, `Choice.one_le_ceil`, `Choice.ceil_le_sqrt`, `Choice.pow_eighteen_le`).
2. By the cost analysis for a general choice (`Theorem19.exists_total_le`), the number of instances
   times the cost of one instance, plus the additional time of Theorem 17, is
   `O(n^{3-1/648} log² n)`, respectively `O(n^{3-0.00175} log n)` (`Theorem19.total_theorem_5`,
   `Theorem19.total_corollary_26`).  The step "O(n^{3−ε'} log n) ≤ O(n^{3−ε_T})" of the
   statement is the general fact that a larger exponent absorbs logarithms
   (`IsPowPolylog.isBigOPow`); it is applied in `Theorem19.second_of_explicit`.

NOTE.  "Assume n is larger than a constant depending on ν": the two choices of `D` below are stated
for `n ≥ 16^18`, which makes `D ≥ 16`.

Remark 20 explains the values of `η`: the exponents `η - γ` of the instances and `-η` of the scans
balance at `η = γ/2` (`remark_20_balance`, `remark_20_numbers`), and the straightforward algorithm
for the instances gives back the bound `n³` (`remark_20_brute_force`).
-/

public section

namespace ThreeSumApsp

/-! ### The two choices of the parameters -/

/-- `paramD₅ n` is what the proof of Theorem 19 asks for: "the largest power of four with
D ≤ n^{1/18}". -/
theorem paramD₅_largest_pow_four (n : ℕ) (hn : 1 ≤ n) :
    (∃ k : ℕ, paramD₅ n = 4 ^ k) ∧ (paramD₅ n : ℝ) ≤ (n : ℝ) ^ (1 / 18 : ℝ) ∧
    ∀ k : ℕ, ((4 : ℝ) ^ k) ≤ (n : ℝ) ^ (1 / 18 : ℝ) → 4 ^ k ≤ paramD₅ n := by
  have hroot : 1 ≤ (n : ℝ) ^ (1 / 18 : ℝ) := Real.one_le_rpow (Nat.one_le_cast.2 hn) (by norm_num)
  have hfloor : ⌊(n : ℝ) ^ (1 / 18 : ℝ)⌋₊ ≠ 0 :=
    Nat.one_le_iff_ne_zero.1 (Nat.le_floor (by simpa only [Nat.cast_one] using hroot))
  refine ⟨⟨_, rfl⟩, ?_, fun k hk => ?_⟩
  · exact (Nat.cast_le.2 (Nat.pow_log_le_self 4 hfloor)).trans
      (Nat.floor_le (zero_le_one.trans hroot))
  · exact Nat.pow_le_pow_right (by norm_num)
      (Nat.le_log_of_pow_le (by norm_num) (Nat.le_floor (by push_cast; exact hk)))

/-- The largest power of four with `D ≤ n^{1/18}` is at least 16 and at least `n^{1/18}/4`. -/
theorem Theorem19.Choice.of_largest_pow_four {n D : ℕ} (hn : 16 ^ 18 ≤ n) (hD4 : ∃ k : ℕ, D = 4 ^ k)
    (hDle : (D : ℝ) ≤ (n : ℝ) ^ (1 / 18 : ℝ))
    (hDmax : ∀ k : ℕ, ((4 : ℝ) ^ k) ≤ (n : ℝ) ^ (1 / 18 : ℝ) → 4 ^ k ≤ D) :
    Theorem19.Choice n D (1 / 36) 4 where
  -- `16 = 4²` is a power of four that is at most `n^{1/18}`.
  sixteen_le := hDmax 2 (by norm_num; exact Theorem19.sixteen_le_root hn)
  le_root := hDle
  root_div_le := by
    -- Otherwise `4D` would be a larger power of four that is at most `n^{1/18}`.
    obtain ⟨k, rfl⟩ := hD4
    by_contra hlt
    have hquarter : (4 : ℝ) ^ k < (n : ℝ) ^ (1 / 18 : ℝ) / 4 := by exact_mod_cast not_le.mp hlt
    have hnext : (4 : ℝ) ^ (k + 1) ≤ (n : ℝ) ^ (1 / 18 : ℝ) := by
      rw [pow_succ]
      linarith [hquarter]
    exact absurd (hDmax (k + 1) hnext) (Nat.pow_lt_pow_right (by norm_num) k.lt_succ_self).not_ge
  c_pos := by norm_num
  η_nonneg := by norm_num
  η_le := by norm_num

/-- Proof of Theorem 19, by Theorem 5: "Let D be the largest power of four with D ≤
n^{1/18}, so that D ≥ n^{1/18}/4, and let g := ⌈D^{1/36}⌉." -/
theorem Theorem19.choice_theorem_5 {n : ℕ} (hn : 16 ^ 18 ≤ n) :
    Theorem19.Choice n (paramD₅ n) (1 / 36) 4 :=
  have ⟨hD4, hDle, hDmax⟩ := paramD₅_largest_pow_four n (le_trans (by norm_num) hn)
  Theorem19.Choice.of_largest_pow_four hn hD4 hDle hDmax

/-- Proof of Theorem 19, by Corollary 26: "Let D := ⌊n^{1/18}⌋ and g := ⌈D^{0.0315}⌉", and
"D ≥ n^{1/18}/2". -/
theorem Theorem19.choice_corollary_26 {n : ℕ} (hn : 16 ^ 18 ≤ n) :
    Theorem19.Choice n (paramD₂₆ n) 0.0315 2 where
  sixteen_le := Nat.le_floor (by exact_mod_cast Theorem19.sixteen_le_root hn)
  le_root := Nat.floor_le (by positivity)
  root_div_le := by
    -- With `r = n^{1/18} ≥ 16`: `D > r - 1 ≥ r/2`.
    have hlt : (n : ℝ) ^ (1 / 18 : ℝ) < (paramD₂₆ n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith [Theorem19.sixteen_le_root hn, hlt]
  c_pos := by norm_num
  η_nonneg := by norm_num
  η_le := by norm_num

/-! ### The costs added up -/

/-- **Theorem 19, first bound**, the costs added up: "so the time is
O(n^{3−1/648} log² n)".  The left side is the bound of Theorem 17 at `D = paramD₅ n` and
`g = paramG₅ n`: the number of instances times the bound of Corollary 15 for one instance, plus the
three terms of the additional time (with Strassen's exponent).  `a` and `b` stand for the constants
hidden in the two `O(·)`, and `κ` is the exponent in the bound on the weights, the paper's ν. -/
theorem Theorem19.total_theorem_5 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 16 ^ 18 ≤ n → ∀ {a b κ : ℝ}, 0 ≤ a → 0 ≤ b → 1 ≤ κ →
      4 * (n : ℝ) * (paramG₅ n : ℝ)
          * (a * ((n : ℝ) ^ 2 * Real.log (paramD₅ n) ^ 2 / (paramD₅ n : ℝ) ^ (1 / 18 : ℝ)))
        + b * (termScans n (paramG₅ n) κ + termPrime strassen n (paramD₅ n)
          + termBuild n (paramD₅ n) (paramG₅ n))
        ≤ C * ((a + b) * (κ * ((n : ℝ) ^ (3 - 1 / 648 : ℝ) * Real.log n ^ 2))) := by
  obtain ⟨C, hC, htotal⟩ := Theorem19.exists_total_le (c := 4) (by norm_num) (1 / 36)
  refine ⟨C, hC, fun {n} hn {a b κ} ha hb hκ => ?_⟩
  have P := Theorem19.choice_theorem_5 hn
  -- The logarithmic factors `log² D` and `log n` are at most `log² n`.
  have h := htotal P ha hb hκ (sq_nonneg (Real.log (paramD₅ n)))
    (pow_le_pow_left₀ (Real.log_natCast_nonneg _) P.log_le_log 2)
    (le_self_pow₀ P.one_le_log two_ne_zero)
  rwa [show (2 * (1 / 36) : ℝ) = 1 / 18 by norm_num,
    show (3 - 1 / 36 / 18 : ℝ) = 3 - 1 / 648 by norm_num] at h

/-- **Theorem 19, second bound**, the costs added up: "so the time is O(n^{3−ε'} log n)",
`ε' = 0.00175`.  The letters are as in `Theorem19.total_theorem_5`, with Corollary 16 in place of
Corollary 15. -/
theorem Theorem19.total_corollary_26 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ}, 16 ^ 18 ≤ n → ∀ {a b κ : ℝ}, 0 ≤ a → 0 ≤ b → 1 ≤ κ →
      4 * (n : ℝ) * (paramG₂₆ n : ℝ) * (a * ((n : ℝ) ^ 2 / (paramD₂₆ n : ℝ) ^ (0.063 : ℝ)))
        + b * (termScans n (paramG₂₆ n) κ + termPrime strassen n (paramD₂₆ n)
          + termBuild n (paramD₂₆ n) (paramG₂₆ n))
        ≤ C * ((a + b) * (κ * ((n : ℝ) ^ (3 - 0.00175 : ℝ) * Real.log n))) := by
  obtain ⟨C, hC, htotal⟩ := Theorem19.exists_total_le (c := 2) (by norm_num) 0.0315
  refine ⟨C, hC, fun {n} hn {a b κ} ha hb hκ => ?_⟩
  have P := Theorem19.choice_corollary_26 hn
  -- The cost of one instance has no logarithmic factor: `X = 1 ≤ log n`.
  have h := htotal P ha hb hκ zero_le_one P.one_le_log le_rfl
  rwa [mul_one, show (2 * 0.0315 : ℝ) = 0.063 by norm_num,
    show (3 - 0.0315 / 18 : ℝ) = 3 - 0.00175 by norm_num] at h

/-! ### Remark 20 -/

/-- **Remark 20**: "With g = D^η and a saving D^γ per instance, the instances cost n³
D^{η−γ} and the scans n³ D^{−η} [...].  They balance at η = γ/2": the larger of the two exponents
`η − γ` and `−η` is smallest, namely `−γ/2`, exactly at `η = γ/2`. -/
theorem remark_20_balance (γ η : ℝ) :
    -(γ / 2) ≤ max (η - γ) (-η) ∧ (max (η - γ) (-η) = -(γ / 2) ↔ η = γ / 2) := by
  have hinstances : η - γ ≤ max (η - γ) (-η) := le_max_left _ _
  have hscans : -η ≤ max (η - γ) (-η) := le_max_right _ _
  -- The maximum is at least the mean `-γ/2` of the two exponents, with equality only if both are
  -- equal to it.
  refine ⟨by linarith [hinstances, hscans], ⟨fun h => by linarith [hinstances, hscans, h], ?_⟩⟩
  rintro rfl
  rw [max_eq_right (by linarith)]

/-- **Remark 20**: "that is, at η = 1/36 for the saving D^{1/18} of Theorem 5 and at η =
0.0315 for the saving D^{0.063} of Corollary 26 [...] the final exponent η/18". -/
theorem remark_20_numbers :
    ((1 / 18 : ℝ) / 2 = 1 / 36) ∧ ((0.063 : ℝ) / 2 = 0.0315) ∧ ((1 / 36 : ℝ) / 18 = 1 / 648) ∧
    ((0.0315 : ℝ) / 18 = 0.00175) := by
  norm_num

/-- **Remark 20**: "With the straightforward algorithm (O(n²/g) per instance, since every
vertex of A has O(√D/g) neighbors in the middle part) the reduction recovers the brute-force bound
n³": `n²/√D` query pairs times `⌈s/g⌉` neighbors is at most `2n²/g`, and `4ng` instances at `2n²/g`
each come to `8n³`.  (That a vertex of `A` has at most `⌈s/g⌉` neighbors in the middle part is the
library's lemma `TriangleInstance.ncard_nbr_lopInstance_le`.)  The paper adds "up to a logarithmic
factor".  The cost of the instances has no such factor; the term ν n³ log n/g of Theorem 17, for the
scans, has one.  Only the cost of the instances is treated here. -/
theorem remark_20_brute_force {n D g : ℕ} (hD : 16 ≤ D) (hg1 : 1 ≤ g)
    (hg : (g : ℝ) ≤ Real.sqrt D) :
    (n : ℝ) ^ 2 / Real.sqrt D * (pieceSize D g : ℝ) ≤ 2 * (n : ℝ) ^ 2 / (g : ℝ) ∧
    4 * (n : ℝ) * (g : ℝ) * (2 * (n : ℝ) ^ 2 / (g : ℝ)) = 8 * (n : ℝ) ^ 3 := by
  have hsqrt : 0 < Real.sqrt D := by linarith [Real.four_le_sqrt_natCast_of_sixteen_le hD]
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg1
  refine ⟨?_, by field_simp; ring⟩
  calc (n : ℝ) ^ 2 / Real.sqrt D * (pieceSize D g : ℝ)
      ≤ (n : ℝ) ^ 2 / Real.sqrt D * (2 * Real.sqrt D / g) := by
        gcongr
        exact pieceSize_le_two_mul_sqrt_div hg1 hg
    _ = 2 * (n : ℝ) ^ 2 / (g : ℝ) := by field_simp

end ThreeSumApsp

end
end

section

/-!
# `logU`, the paper's `log U`

`logU u` is `log u`, read as `log 2` for `u < 2`.

* It is positive and nondecreasing, and `log (cu) ≤ log c + log u` for `c ≥ 1`.
* `log (cU) = O(log U)` (`dominated_logU_mul`) and `log (c n^κ) = O(log n)`
  (`dominated_logU_mul_rpow`).
* Along bounds `u(n) ≤ c n^κ` it is `Õ(1)` (`isPowPolylog_logU_of_le`).
-/

public section

namespace ThreeSumApsp

/-- `logU u ≥ log 2`. -/
theorem log_two_le_logU (u : ℝ) : Real.log 2 ≤ logU u :=
  Real.log_le_log two_pos (le_max_right _ _)

/-- `logU u > 0`. -/
theorem logU_pos (u : ℝ) : 0 < logU u :=
  (Real.log_pos one_lt_two).trans_le (log_two_le_logU u)

/-- `1 + logU u ≥ 1`. -/
theorem one_le_one_add_logU (u : ℝ) : 1 ≤ 1 + logU u :=
  le_add_of_nonneg_right (logU_pos u).le

/-- `log u ≤ logU u` for `u > 0`. -/
theorem log_le_logU {u : ℝ} (hu : 0 < u) : Real.log u ≤ logU u :=
  Real.log_le_log hu (le_max_left _ _)

/-- `logU` is nondecreasing. -/
theorem logU_mono {u v : ℝ} (h : u ≤ v) : logU u ≤ logU v :=
  Real.log_le_log (lt_max_of_lt_right two_pos) (max_le_max_right _ h)

/-- `logU (c u) ≤ log c + logU u` for `c ≥ 1`. -/
theorem logU_mul_le {c : ℝ} (hc : 1 ≤ c) (u : ℝ) : logU (c * u) ≤ Real.log c + logU u := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  have hmax : (0 : ℝ) < max u 2 := lt_max_of_lt_right two_pos
  rw [logU, logU, ← Real.log_mul hc0.ne' hmax.ne']
  exact Real.log_le_log (lt_max_of_lt_right two_pos) (max_le
    (mul_le_mul_of_nonneg_left (le_max_left _ _) hc0.le)
    ((le_max_right u 2).trans (le_mul_of_one_le_left hmax.le hc)))

/-- `logU u ≤ logU (c u)` for `c ≥ 1`, also for negative `u`. -/
theorem logU_le_logU_mul {c : ℝ} (hc : 1 ≤ c) (u : ℝ) : logU u ≤ logU (c * u) := by
  rcases le_or_gt 0 u with hu | hu
  · exact logU_mono (le_mul_of_one_le_left hu hc)
  · have hcu : c * u < 0 := mul_neg_of_pos_of_neg (zero_lt_one.trans_le hc) hu
    rw [logU, logU, max_eq_right (by linarith), max_eq_right (by linarith)]

/-- `logU (n^κ) ≤ log 2 + κ log n` for `n ≥ 1` and `κ ≥ 0`. -/
theorem logU_rpow_le {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 ≤ κ) :
    logU ((n : ℝ) ^ κ) ≤ Real.log 2 + κ * Real.log n := by
  have hpow : 1 ≤ (n : ℝ) ^ κ := Real.one_le_rpow (Nat.one_le_cast.2 hn) hκ
  rw [← Real.log_rpow (Nat.cast_pos.2 hn), ← Real.log_mul two_ne_zero (by positivity)]
  exact Real.log_le_log (lt_max_of_lt_right two_pos) (max_le (by linarith) (by linarith))

/-! ## `logU` of a multiple -/

/-- `log (cU) = O(log U)` for a constant `c ≥ 1`. -/
theorem dominated_logU_mul {c : ℝ} (hc : 1 ≤ c) :
    Dominated (fun _ : ℝ => True) (fun U => logU (c * U)) logU := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc
  refine .of_le_const_mul (C := 1 + Real.log c / Real.log 2) (by positivity) fun U _ => ?_
  have hscale : Real.log c ≤ Real.log c / Real.log 2 * logU U := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left (log_two_le_logU U) hlogc
  linarith [logU_mul_le hc U, hscale]

/-- `log (c n^κ) = O(log n)` on `n ≥ 2`. -/
theorem dominated_logU_mul_rpow {c κ : ℝ} (hc : 1 ≤ c) (hκ : 0 ≤ κ) :
    Dominated (fun n : ℕ => 2 ≤ n) (fun n => logU (c * (n : ℝ) ^ κ)) fun n => Real.log n := by
  have hlogc : 0 ≤ Real.log c := Real.log_nonneg hc
  have hlog : Dominated (fun n : ℕ => 2 ≤ n) (fun n => Real.log n + 1) fun n => Real.log n :=
    dominated_log_add_one_log.comp (fun n : ℕ => (n : ℝ)) fun _ h => by exact_mod_cast h
  refine (hlog.const_mul (c := Real.log c + 1 + κ) (by positivity)).mono_left fun n hn => ?_
  have hlogn : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  -- `log (c n^κ) ≤ log c + log 2 + κ log n ≤ (log c + 1 + κ) (log n + 1)`
  nlinarith [logU_mul_le hc ((n : ℝ) ^ κ), logU_rpow_le (one_le_two.trans hn) hκ,
    Real.log_two_lt_one, mul_nonneg hlogc hlogn]

/-! ## `logU` along bounds that are polynomial in `n` -/

/-- `log u(n) = Õ(1)` for bounds `1 ≤ u(n) ≤ c n^κ` on the numbers. -/
theorem isPowPolylog_logU_of_le {mag : ℕ → ℝ} {c κ : ℝ}
    (h : ∀ n : ℕ, 1 ≤ n → 1 ≤ mag n ∧ mag n ≤ c * (n : ℝ) ^ κ) :
    IsPowPolylog (fun n => logU (mag n)) 0 := by
  refine (isPowPolylog_log_mul_rpow (2 * c) κ).mono_left_of_nonneg
    (.of_forall fun n => (logU_pos _).le) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  obtain ⟨hone, hle⟩ := h n hn
  refine Real.log_le_log (lt_max_of_lt_right two_pos) (max_le ?_ ?_) <;> rw [mul_assoc] <;> linarith

/-- `log (c n^κ) = Õ(1)`. -/
theorem isPowPolylog_logU_mul_rpow {c κ : ℝ} (hc : 1 ≤ c) (hκ : 0 ≤ κ) :
    IsPowPolylog (fun n : ℕ => logU (c * (n : ℝ) ^ κ)) 0 :=
  isPowPolylog_logU_of_le fun _ hn =>
    ⟨one_le_mul_of_one_le_of_one_le hc (Real.one_le_rpow (Nat.one_le_cast.2 hn) hκ), le_rfl⟩

end ThreeSumApsp

end
end

section

/-!
# The entries of a (min,+)-product, found bit by bit

Theorem 21(b), after [VW18, Theorem 4.2]: the (min,+)-product is computed
by a binary search for all entries at once.  An entry `c` with `-2U ≤ c ≤ 2U` is approached from
below: `bitLo U t c` is `c` with the lowest `t` bits of `c + 2U` cleared.

* The search starts at `t = R`, where `4U < 2^R`, with `-2U` (`bitLo_top`), and it ends at `t = 0`
  with `c` (`bitLo_zero`).
* One round goes from `t + 1` to `t`: it asks whether `c < bitLo U (t + 1) c + 2^t` and adds `2^t`
  if not (`bitLo_step`).
* The question is whether the pair `(i, j)` has a witness: `c` is below a number exactly if one of
  the sums `A[i,k] + B[k,j]` is (`exists_sum_lt_iff`).  So one round for all entries is one call of
  a routine that finds all pairs with a witness.
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-- Some sum `A[i,k] + B[k,j]` is below `z` exactly if the entry `(i, j)` of the product is. -/
theorem exists_sum_lt_iff {n : ℕ} (hn : 1 ≤ n) (A B : List ℤ) (i j : ℕ) (z : ℤ) :
    (∃ k < n, entry n A i k + entry n B k j < z) ↔ minPlusEntry n A B i j < z := by
  constructor
  · rintro ⟨k, hk, h⟩
    exact (minPlusEntry_le n A B i j hk).trans_lt h
  · intro h
    obtain ⟨k, hk, he⟩ := exists_minPlusEntry_eq hn A B i j
    exact ⟨k, hk, he ▸ h⟩

/-- `c` with the lowest `t` bits of `c + 2U` cleared. -/
def bitLo (U : ℤ) (t : ℕ) (c : ℤ) : ℤ := -(2 * U) + (((c + 2 * U).toNat / 2 ^ t * 2 ^ t : ℕ) : ℤ)

/-- With no bit cleared the number is `c`: the end of the search. -/
theorem bitLo_zero {U c : ℤ} (h : -(2 * U) ≤ c) : bitLo U 0 c = c := by
  rw [bitLo, pow_zero, Nat.div_one, Nat.mul_one, Int.toNat_of_nonneg (by linarith)]
  ring

/-- With all bits cleared the number is `-2U`: the start of the search. -/
theorem bitLo_top {U c : ℤ} {R : ℕ} (h : c + 2 * U < 2 ^ R) : bitLo U R c = -(2 * U) := by
  have hlt : (c + 2 * U).toNat < 2 ^ R := by
    rw [Int.toNat_lt' (by positivity)]
    exact_mod_cast h
  simp [bitLo, Nat.div_eq_of_lt hlt]

/-- The search never goes below `-2U`. -/
theorem le_bitLo (U : ℤ) (t : ℕ) (c : ℤ) : -(2 * U) ≤ bitLo U t c :=
  le_add_of_nonneg_right (Int.natCast_nonneg _)

/-- The search never goes above `c`. -/
theorem bitLo_le {U c : ℤ} (h : -(2 * U) ≤ c) (t : ℕ) : bitLo U t c ≤ c := by
  have hle : (c + 2 * U).toNat / 2 ^ t * 2 ^ t ≤ (c + 2 * U).toNat := Nat.div_mul_le_self _ _
  have hcast : ((c + 2 * U).toNat : ℤ) = c + 2 * U := Int.toNat_of_nonneg (by linarith)
  rw [bitLo]
  linarith [Int.ofNat_le.2 hle]

/-- Clearing one bit less: the bit number `t` of `y` is 0 exactly if `y` is less than `2^t` above
`y` with its lowest `t + 1` bits cleared. -/
private theorem div_mul_pow_step (y t : ℕ) :
    y / 2 ^ t * 2 ^ t = y / 2 ^ (t + 1) * 2 ^ (t + 1) +
      if y < y / 2 ^ (t + 1) * 2 ^ (t + 1) + 2 ^ t then 0 else 2 ^ t := by
  have hp : 0 < 2 ^ t := by positivity
  rw [pow_succ, ← Nat.div_div_eq_div_mul]
  generalize 2 ^ t = p at hp
  have hlow : y / p * p ≤ y := Nat.div_mul_le_self y p
  have hhigh : y < y / p * p + p := Nat.lt_div_mul_add hp
  generalize y / p = q at hlow hhigh
  rcases Nat.even_or_odd' q with ⟨b, rfl | rfl⟩
  · rw [show 2 * b / 2 = b by omega, show b * (p * 2) = 2 * b * p by ring, if_pos hhigh,
      Nat.add_zero]
  · have hle : b * (p * 2) + p ≤ y := (show _ = (2 * b + 1) * p by ring).trans_le hlow
    rw [show (2 * b + 1) / 2 = b by omega, if_neg (not_lt.2 hle)]
    ring

/-- **One round of the search**: `bitLo U t c` is `bitLo U (t + 1) c`, plus `2^t` unless
`c < bitLo U (t + 1) c + 2^t`. -/
theorem bitLo_step {U c : ℤ} (h : -(2 * U) ≤ c) (t : ℕ) :
    bitLo U t c = bitLo U (t + 1) c + 2 ^ t * (1 - flag (c < bitLo U (t + 1) c + 2 ^ t)) := by
  have hy : ((c + 2 * U).toNat : ℤ) = c + 2 * U := Int.toNat_of_nonneg (by linarith)
  have hstep := div_mul_pow_step (c + 2 * U).toNat t
  have hpow : ((2 ^ t : ℕ) : ℤ) = 2 ^ t := by push_cast; rfl
  simp only [bitLo, hstep]
  generalize (c + 2 * U).toNat = y at hy
  generalize y / 2 ^ (t + 1) * 2 ^ (t + 1) = z
  rw [← hpow]
  generalize 2 ^ t = p
  -- With `y = c + 2U` the question is whether `y < z + 2^t`.
  split_ifs with hlt
  · rw [flag_of (by omega)]
    push_cast
    ring
  · rw [flag_of_not (by omega)]
    push_cast
    ring

end ThreeSumApsp.Spec

end
end
