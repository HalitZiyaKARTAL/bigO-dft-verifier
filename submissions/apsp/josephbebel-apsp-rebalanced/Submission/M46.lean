module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.List.GetD
public import Mathlib.Data.List.Induction
public import Mathlib.Data.List.TakeWhile
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.SplitIfs
public import Submission.M32
public import Submission.M33
public import Submission.M35
public import Submission.M7

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# One computable layout of the tiling

The statements of Section 2.3.4 about the tiling hold for every `Layout`: every numbering of the
rows and columns of a block by strings, and every table of `K₀²` subsets of size `m`.  A
program needs one layout that it can compute.  In `stdLayout` the rows and columns of a block are
numbered by the base-3 codes of their strings, the columns of `X` by base-4 codes, and the block
product `(g, h)` of a tile gets the subset number `g K₀ + h` of the enumeration `unrank`.

The strings of Lemma 9 are glued from an inner part, at the levels of a set `Q`, and an outer part,
at the other levels.  Their codes are formed digit by digit:

1. the digits of a glued string are the digits of its two parts, interleaved along the mask of `Q`
   by `weaveList` (`ofFn_glue`), because the `k`-th level of `Q` has exactly `k` levels of `Q` below
   it (`Finset.card_filter_lt_orderEmbOfFin`, `count_take_maskOf`);
2. so `outDigitsOfPos` lists the digits, and `outCodeOfPos` is the code, of the output string of a
   position `(I, J)` (Section 2.4.4, `codeO_outStrOfPos`, `digitList_outCodeOfPos`);
3. and `gluedCode` is the code of the left or right string with given parts (`codeL_leftStrOf`,
   `codeR_rightStrOf`).  The input array of a band holds the entries of `X` or `Y` at these codes
   and 0 elsewhere (`bandArrayL_at`, `bandArrayL_eq_zero`, and the same for `R`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## The layout -/

/-- `g K₀ + h` is below `binom(L, m)` for `g, h < K₀`. -/
theorem tableIndex_lt (L m : ℕ) (gh : Fin (K0 L m) × Fin (K0 L m)) :
    (gh.1 : ℕ) * K0 L m + gh.2 < L.choose m :=
  (Nat.mul_add_lt_mul gh.1.isLt gh.2.isLt).trans_le (Nat.sqrt_le _)

/-- The computable layout: the rows and columns of a block are numbered by the base-3 codes of their
strings, the columns of `X` by base-4 codes, and the block product `(g, h)` of a tile gets the
subset number `g K₀ + h` of the enumeration `unrank`. -/
def stdLayout {L m : ℕ} (hmL : m ≤ L) : Layout L m where
  hmL := hmL
  rowIdx := (codeEquiv 3 (L - m)).symm
  colIdx := (codeEquiv 3 (L - m)).symm
  innerIdx := (strEquiv pairEquiv m).symm
  table gh := maskSet L (unrank L m (gh.1 * K0 L m + gh.2))
  table_card gh := card_maskSet_unrank (tableIndex_lt L m gh)
  table_injective gh gh' h := by
    obtain ⟨hg, hh⟩ := Nat.mul_add_inj_of_lt gh.2.isLt gh'.2.isLt
      (eq_of_maskSet_unrank_eq (tableIndex_lt L m gh) (tableIndex_lt L m gh') h)
    exact Prod.ext (Fin.ext hg) (Fin.ext hh)

section
variable {L m : ℕ} (hmL : m ≤ L)

/-- The row with number `k` of a block is indexed by the string with code `k`. -/
private theorem codeOuter_rowIdx (k : Fin (N0 L m)) : codeOuter ((stdLayout hmL).rowIdx k) = k :=
  congrArg Fin.val ((codeEquiv 3 (L - m)).apply_symm_apply k)

/-- The column with number `k` of a block is indexed by the string with code `k`. -/
private theorem codeOuter_colIdx (k : Fin (N0 L m)) : codeOuter ((stdLayout hmL).colIdx k) = k :=
  codeOuter_rowIdx hmL k

/-- The string that indexes the row with number `k` of a block consists of the base-3 digits of
`k`. -/
private theorem ofFn_rowIdx (k : Fin (N0 L m)) :
    (List.ofFn fun ℓ => ((stdLayout hmL).rowIdx k ℓ : ℕ)) = digitList 3 (L - m) k :=
  (digitList_codeStr (Equiv.refl (Fin 3)) _).symm.trans
    (congrArg (digitList 3 (L - m)) (codeOuter_rowIdx hmL k))

/-- The string that indexes the column with number `k` of a block consists of the base-3 digits of
`k`. -/
private theorem ofFn_colIdx (k : Fin (N0 L m)) :
    (List.ofFn fun ℓ => ((stdLayout hmL).colIdx k ℓ : ℕ)) = digitList 3 (L - m) k :=
  ofFn_rowIdx hmL k

/-- The column with number `k` of `X` is indexed by the string with code `k`. -/
private theorem codeInner_innerIdx (k : Fin (D m)) : codeInner ((stdLayout hmL).innerIdx k) = k :=
  -- The number that `strEquiv` gives to a string is its code, by definition.
  congrArg Fin.val ((strEquiv pairEquiv m).apply_symm_apply k)

/-- The mask of the subset of a block product. -/
private theorem maskOf_table (gh : Fin (K0 L m) × Fin (K0 L m)) :
    maskOf ((stdLayout hmL).table gh) = unrank L m (gh.1 * K0 L m + gh.2) :=
  maskOf_maskSet _ (length_unrank _ _ _)

end

/-! ## Counting the levels of a set below a level -/

/-- The entries `true` (and `false`) among the first `n` entries of the mask of `Q` count the levels
of `Q` (and outside `Q`) below `n`. -/
private theorem count_take_maskOf {L : ℕ} (Q : Finset (Fin L)) (n : ℕ) :
    ((maskOf Q).take n).count true = (Q.filter fun x : Fin L => (x : ℕ) < n).card ∧
      ((maskOf Q).take n).count false = (Qᶜ.filter fun x : Fin L => (x : ℕ) < n).card := by
  constructor <;> rw [maskOf, List.count_take_ofFn] <;> congr 1 <;> ext x <;> simp [and_comm]

/-! ## The code of a glued string -/

/-- The digits of a string glued from `inner` at the levels of `Q` and `outer` at the other levels
are interleaved along the mask of `Q`. -/
theorem ofFn_glue {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) (inner : Fin m → ℕ)
    (outer : Fin (L - m) → ℕ) :
    List.ofFn (glue Q hQ inner outer)
      = weaveList (maskOf Q) (List.ofFn outer) (List.ofFn inner) := by
  refine List.ext_getElem (by simp [length_maskOf]) fun n hn hweave => ?_
  replace hn : n < L := by simpa using hn
  obtain ⟨htrue, hfalse⟩ := count_take_maskOf Q n
  rw [List.getElem_ofFn, ← List.getD_eq_getElem _ 0 hweave, getD_weaveList,
    if_pos (by rwa [length_maskOf]), htrue, hfalse, getD_maskOf Q hn]
  by_cases hmem : (⟨n, hn⟩ : Fin L) ∈ Q
  · -- Level `n` is the `k`-th level of `Q`, and `k` levels of `Q` lie below it.
    obtain ⟨k, hk⟩ := exists_innerLevel Q hQ hmem
    have hcount := Finset.card_filter_lt_orderEmbOfFin Q hQ k
    rw [show ((Q.orderEmbOfFin hQ k : Fin L) : ℕ) = n from congrArg Fin.val hk] at hcount
    rw [← hk, glue_innerLevel, hk, hcount]
    simp [hmem]
  · -- Level `n` is the `k`-th level outside `Q`, and `k` levels outside `Q` lie below it.
    obtain ⟨k, hk⟩ := exists_outerLevel Q hQ hmem
    have hcount := Finset.card_filter_lt_orderEmbOfFin Qᶜ (card_compl_of_card_eq Q hQ) k
    rw [show ((Qᶜ.orderEmbOfFin (card_compl_of_card_eq Q hQ) k : Fin L) : ℕ) = n from
      congrArg Fin.val hk] at hcount
    rw [← hk, glue_outerLevel, hk, hcount]
    simp [hmem]

/-- The code of a string of digits glued from `inner` at the levels of `Q` and `outer` at the other
levels, by Horner's rule on the interleaved digits. -/
theorem code_glue (b : ℕ) {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) (inner : Fin m → ℕ)
    (outer : Fin (L - m) → ℕ) :
    code b (glue Q hQ inner outer)
      = ofDigitList b (weaveList (maskOf Q) (List.ofFn outer) (List.ofFn inner)) := by
  rw [code_eq_ofDigitList, ofFn_glue]

/-! ## The digits and the code of the output string of a position -/

section outDigits
variable {m ℓ : ℕ} {mask : List Bool} {rI rJ : List ℕ}

/-- The digits of the output string whose inner set has the mask `mask`, with `m` levels, and whose
row and column have the digits `rI` and `rJ` in base 3: 9 at the levels of the set, and `3 x + y` at
the other levels, where `x` and `y` run through `rI` and `rJ`. -/
def outDigits (m : ℕ) (mask : List Bool) (rI rJ : List ℕ) : List ℕ :=
  weaveList mask (List.zipWith (fun x y => 3 * x + y) rI rJ) (List.replicate m 9)

/-- An output string has one digit for each level. -/
@[simp] theorem length_outDigits : (outDigits m mask rI rJ).length = mask.length :=
  length_weaveList ..

/-- The digit at a level of the inner set is 9. -/
theorem getD_outDigits_of_true (hm : mask.count true = m) (hℓ : ℓ < mask.length)
    (hb : mask.getD ℓ false = true) : (outDigits m mask rI rJ).getD ℓ 0 = 9 := by
  have hlt := List.count_take_lt hℓ false hb
  rw [outDigits, getD_weaveList, if_pos hℓ, if_pos hb,
    List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]

/-- The digit at a level outside the inner set is `3 x + y` for the next digits `x` of the row and
`y` of the column. -/
theorem getD_outDigits_of_false (hI : rI.length = mask.count false)
    (hJ : rJ.length = mask.count false) (hℓ : ℓ < mask.length) (hb : mask.getD ℓ false = false) :
    (outDigits m mask rI rJ).getD ℓ 0
      = 3 * rI.getD ((mask.take ℓ).count false) 0 + rJ.getD ((mask.take ℓ).count false) 0 := by
  have hlt := List.count_take_lt hℓ false hb
  rw [outDigits, getD_weaveList, if_pos hℓ, if_neg (by rw [hb]; exact Bool.false_ne_true),
    List.getD_eq_getElem _ _ (by rw [List.length_zipWith]; omega), List.getElem_zipWith,
    List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]

/-- The digits of an output string are below 10. -/
theorem lt_of_mem_outDigits (hI : ∀ x ∈ rI, x < 3) (hJ : ∀ y ∈ rJ, y < 3) :
    ∀ d ∈ outDigits m mask rI rJ, d < 10 := by
  refine lt_of_mem_weaveList (by norm_num) (fun d hd => ?_) fun d hd => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    rw [List.length_zipWith, lt_min_iff] at hi
    have hx := hI _ (List.getElem_mem hi.1)
    have hy := hJ _ (List.getElem_mem hi.2)
    rw [List.getElem_zipWith]
    omega
  · rw [List.eq_of_mem_replicate hd]
    norm_num

end outDigits

/-- The code of the output string with inner set `Q`, row `r` and column `c`. -/
theorem codeO_outStrOf {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) (r c : OuterStr L m) :
    codeO (outStrOf Q hQ r c)
      = ofDigitList 10 (outDigits m (maskOf Q) (List.ofFn fun k => (r k : ℕ))
          (List.ofFn fun k => (c k : ℕ))) := by
  rw [outStrOf, codeO, codeStr,
    map_glue Q hQ (fun z => ((outEquiv z : Fin 10) : ℕ)), code_glue, outDigits,
    ← List.ofFn_const]
  simp only [outEquiv_apply, outIdx_z, outIdx_z0]
  congr 2
  exact List.ext_getElem (by simp) fun n _ _ => by simp

/-- The number, in the enumeration `unrank`, of the subset of the block product of the position
`(I, J)`. -/
def maskNo (L m I J : ℕ) : ℕ := I / N0 L m % K0 L m * K0 L m + J / N0 L m % K0 L m

/-- The subset of a position is one of the subsets of size `m`. -/
theorem maskNo_lt {L m : ℕ} (hmL : m ≤ L) (I J : ℕ) : maskNo L m I J < L.choose m :=
  tableIndex_lt L m (⟨_, Nat.mod_lt _ (K0_pos hmL)⟩, ⟨_, Nat.mod_lt _ (K0_pos hmL)⟩)

/-- The digits of the output string of the position `(I, J)`, from the block numbers and the base-3
digits of the offsets of `I` and `J`. -/
def outDigitsOfPos (L m I J : ℕ) : List ℕ :=
  outDigits m (unrank L m (maskNo L m I J)) (digitList 3 (L - m) (I % N0 L m))
    (digitList 3 (L - m) (J % N0 L m))

/-- The code of the output string of the position `(I, J)`: Horner's rule on its digits. -/
def outCodeOfPos (L m I J : ℕ) : ℕ := ofDigitList 10 (outDigitsOfPos L m I J)

/-- The output string of a position has `L` digits. -/
@[simp] theorem length_outDigitsOfPos (L m I J : ℕ) : (outDigitsOfPos L m I J).length = L := by
  rw [outDigitsOfPos, length_outDigits, length_unrank]

/-- The digits of the code of the output string of a position. -/
theorem digitList_outCodeOfPos (L m I J : ℕ) :
    digitList 10 L (outCodeOfPos L m I J) = outDigitsOfPos L m I J := by
  have hdigits := digitList_ofDigitList (outDigitsOfPos L m I J)
    (lt_of_mem_outDigits (fun _ => lt_of_mem_digitList (by norm_num))
      fun _ => lt_of_mem_digitList (by norm_num))
  rwa [length_outDigitsOfPos] at hdigits

/-- `outCodeOfPos` computes the code of the output string of a position, for the computable layout.
-/
theorem codeO_outStrOfPos {L m : ℕ} (hmL : m ≤ L) (I J : ℕ) :
    codeO (outStrOfPos (stdLayout hmL) I J) = outCodeOfPos L m I J := by
  rw [outStrOfPos, codeO_outStrOf, outCodeOfPos, outDigitsOfPos, maskOf_table, ofFn_rowIdx,
    ofFn_colIdx]
  -- By definition the block of `I` is `I / N₀ % K₀`, and its offset is `I % N₀`.
  rfl

/-! ## The codes of the left and right strings, and the input arrays of the bands -/

/-- The digits of the left string with inner set given by `mask`, outer part with the digits `o` and
inner part with the digits `i`: `o_j` at the `j`-th level outside the set, and `3 + i_j` at the
`j`-th level of the set.  The right string with the same parts has the same digits. -/
def gluedDigits (mask : List Bool) (o i : List ℕ) : List ℕ := weaveList mask o (i.map (3 + ·))

/-- A left or right string has one digit for each level. -/
@[simp] theorem length_gluedDigits (mask : List Bool) (o i : List ℕ) :
    (gluedDigits mask o i).length = mask.length :=
  length_weaveList ..

/-- The digits of a left or right string are below 7. -/
theorem lt_of_mem_gluedDigits {mask : List Bool} {o i : List ℕ} (ho : ∀ x ∈ o, x < 3)
    (hi : ∀ x ∈ i, x < 4) : ∀ d ∈ gluedDigits mask o i, d < 7 := by
  refine lt_of_mem_weaveList (by norm_num) (fun d hd => (ho d hd).trans (by norm_num))
    fun d hd => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  have hlt := hi x hx
  omega

/-- The code of the left string, and of the right string, with inner set given by `mask`, outer part
with code `r` and inner part with code `k`. -/
def gluedCode (L m : ℕ) (mask : List Bool) (r k : ℕ) : ℕ :=
  ofDigitList 7 (gluedDigits mask (digitList 3 (L - m) r) (digitList 4 m k))

/-- The code of a left or right string of `L` levels is below `7^L`. -/
theorem gluedCode_lt {L : ℕ} (m : ℕ) {mask : List Bool} (hmask : mask.length = L) (r k : ℕ) :
    gluedCode L m mask r k < 7 ^ L := by
  have hlt := ofDigitList_lt (gluedDigits mask (digitList 3 (L - m) r) (digitList 4 m k))
    (lt_of_mem_gluedDigits (fun _ => lt_of_mem_digitList (by norm_num))
      fun _ => lt_of_mem_digitList (by norm_num))
  rwa [length_gluedDigits, hmask] at hlt

/-- Left and right strings at once: over an alphabet of seven letters in which the outer letter
number `i` has the digit `i` and the inner letter of the pair `p` the digit 3 plus the digit of `p`,
the string glued from the inner letters of `π` and the outer letters of `r` has the code
`gluedCode`. -/
private theorem codeStr_glue {α : Type} (e : α ≃ Fin 7) {inner : Fin 2 × Fin 2 → α}
    {outer : Fin 3 → α} (hinner : ∀ p, (e (inner p) : ℕ) = 3 + pairIdx p)
    (houter : ∀ i, (e (outer i) : ℕ) = i) {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m)
    (r : OuterStr L m) (π : InnerStr m) :
    codeStr e (glue Q hQ (fun k => inner (π k)) fun k => outer (r k))
      = gluedCode L m (maskOf Q) (codeOuter r) (codeInner π) := by
  rw [gluedCode, gluedDigits, codeOuter, codeInner, digitList_codeStr, digitList_codeStr,
    List.map_ofFn, codeStr, map_glue Q hQ (fun s => ((e s : Fin 7) : ℕ)), code_glue]
  simp only [hinner, houter, pairEquiv_apply, Equiv.refl_apply, Function.comp_def]

/-- The code of the left string with inner set `Q`, outer part `r` and inner part `π`. -/
theorem codeL_leftStrOf {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) (r : OuterStr L m)
    (π : InnerStr m) :
    codeL (leftStrOf Q hQ r π) = gluedCode L m (maskOf Q) (codeOuter r) (codeInner π) :=
  codeStr_glue leftEquiv (inner := fun p => .p p.1 p.2) (fun p => leftIdx_p p.1 p.2)
    (fun _ => rfl) Q hQ r π

/-- The code of the right string with inner set `Q`, inner part `π` and outer part `c`. -/
theorem codeR_rightStrOf {L m : ℕ} (Q : Finset (Fin L)) (hQ : Q.card = m) (π : InnerStr m)
    (c : OuterStr L m) :
    codeR (rightStrOf Q hQ π c) = gluedCode L m (maskOf Q) (codeOuter c) (codeInner π) :=
  codeStr_glue rightEquiv (inner := fun p => .q p.1 p.2) (fun p => rightIdx_q p.1 p.2)
    (fun _ => rfl) Q hQ c π

section
variable {L m N : ℕ} (hmL : m ≤ L)

/-- `gluedCode` at the subset of the block product `(g, h)`, a row number and a column number is the
code of a left string. -/
private theorem gluedCode_table_left (gh : Fin (K0 L m) × Fin (K0 L m)) (r : Fin (N0 L m))
    (k : Fin (D m)) :
    gluedCode L m (unrank L m (gh.1 * K0 L m + gh.2)) r k
      = codeL (leftStrOf ((stdLayout hmL).table gh) ((stdLayout hmL).table_card gh)
          ((stdLayout hmL).rowIdx r) ((stdLayout hmL).innerIdx k)) := by
  rw [codeL_leftStrOf, codeOuter_rowIdx, codeInner_innerIdx, maskOf_table]

/-- `gluedCode` at the subset of the block product `(g, h)`, a column number of the block and a row
number of `Y` is the code of a right string. -/
private theorem gluedCode_table_right (gh : Fin (K0 L m) × Fin (K0 L m)) (c : Fin (N0 L m))
    (k : Fin (D m)) :
    gluedCode L m (unrank L m (gh.1 * K0 L m + gh.2)) c k
      = codeR (rightStrOf ((stdLayout hmL).table gh) ((stdLayout hmL).table_card gh)
          ((stdLayout hmL).innerIdx k) ((stdLayout hmL).colIdx c)) := by
  rw [codeR_rightStrOf, codeOuter_colIdx, codeInner_innerIdx, maskOf_table]

/-- The input array of a row band, entry by entry: at the code `gluedCode` of the subset of the
block product `(g, h)`, the row `r` of the block and the column `k`, it holds the entry of (the
padded) `X` in row `(β K₀ + g) N₀ + r` and column `k`. -/
theorem bandArrayL_at (X : Matrix (Fin N) (Fin (D m)) ℤ) (β : ℕ) (g h : Fin (K0 L m))
    (r : Fin (N0 L m)) (k : Fin (D m)) :
    (arrL (bandArrayL (stdLayout hmL) X β)).getD
        (gluedCode L m (unrank L m (g * K0 L m + h)) r k) 0
      = padRows X ((β * K0 L m + g) * N0 L m + r) k := by
  rw [gluedCode_table_left hmL (g, h) r k, getD_arrL, bandArrayL, arrayL_leftStrOf,
    bandFamilyL_table, rowBlock, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The input array of a column band, entry by entry: at the code `gluedCode` of the subset of the
block product `(g, h)`, the column `c` of the block and the row `k`, it holds the entry of (the
padded) `Y` in row `k` and column `(β K₀ + h) N₀ + c`. -/
theorem bandArrayR_at (Y : Matrix (Fin (D m)) (Fin N) ℤ) (β : ℕ) (g h : Fin (K0 L m))
    (c : Fin (N0 L m)) (k : Fin (D m)) :
    (arrR (bandArrayR (stdLayout hmL) Y β)).getD
        (gluedCode L m (unrank L m (g * K0 L m + h)) c k) 0
      = padCols Y k ((β * K0 L m + h) * N0 L m + c) := by
  rw [gluedCode_table_right hmL (g, h) c k, getD_arrR, bandArrayR, arrayR_rightStrOf,
    bandFamilyR_table, colBlock, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end

/-- The input array of a row band is 0 at every left string whose inner set is not in the table. -/
private theorem bandArrayL_apply_eq_zero {L m N : ℕ} (lay : Layout L m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (β : ℕ) (u : LeftStr L)
    (hu : ∀ gh r π, u ≠ leftStrOf (lay.table gh) (lay.table_card gh) r π) :
    bandArrayL lay X β u = 0 := by
  rw [bandArrayL, arrayL]
  split_ifs with hcard
  · -- Section 2.3.4: "let X_Q = Y_Q = 0 for the other subsets Q".
    rw [bandFamilyL_eq_zero lay X β fun gh hgh =>
      hu gh _ _ (leftStr_eq_leftStrOf (lay.table_card gh) hgh.symm hcard)]
    rfl
  · rfl

/-- The input array of a column band is 0 at every right string whose inner set is not in the
table. -/
private theorem bandArrayR_apply_eq_zero {L m N : ℕ} (lay : Layout L m)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (β : ℕ) (v : RightStr L)
    (hv : ∀ gh π c, v ≠ rightStrOf (lay.table gh) (lay.table_card gh) π c) :
    bandArrayR lay Y β v = 0 := by
  rw [bandArrayR, arrayR]
  split_ifs with hcard
  · -- Section 2.3.4: "let X_Q = Y_Q = 0 for the other subsets Q".
    rw [bandFamilyR_eq_zero lay Y β fun gh hgh =>
      hv gh _ _ (rightStr_eq_rightStrOf (lay.table_card gh) hgh.symm hcard)]
    rfl
  · rfl

/-- The input array of a row band is 0 at every place that is not a code `gluedCode` as in
`bandArrayL_at`. -/
theorem bandArrayL_eq_zero {L m N : ℕ} (hmL : m ≤ L) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (β pos : ℕ) (hpos : ∀ (g h : Fin (K0 L m)) (r : Fin (N0 L m)) (k : Fin (D m)),
      pos ≠ gluedCode L m (unrank L m (g * K0 L m + h)) r k) :
    (arrL (bandArrayL (stdLayout hmL) X β)).getD pos 0 = 0 := by
  refine getD_arrStr_eq_zero leftEquiv _ fun u hcode =>
    bandArrayL_apply_eq_zero _ X β u fun gh r π hu =>
      hpos gh.1 gh.2 ((stdLayout hmL).rowIdx.symm r) ((stdLayout hmL).innerIdx.symm π) ?_
  rw [gluedCode_table_left hmL gh, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hu]
  exact hcode.symm

/-- The input array of a column band is 0 at every place that is not a code `gluedCode` as in
`bandArrayR_at`. -/
theorem bandArrayR_eq_zero {L m N : ℕ} (hmL : m ≤ L) (Y : Matrix (Fin (D m)) (Fin N) ℤ)
    (β pos : ℕ) (hpos : ∀ (g h : Fin (K0 L m)) (c : Fin (N0 L m)) (k : Fin (D m)),
      pos ≠ gluedCode L m (unrank L m (g * K0 L m + h)) c k) :
    (arrR (bandArrayR (stdLayout hmL) Y β)).getD pos 0 = 0 := by
  refine getD_arrStr_eq_zero rightEquiv _ fun v hcode =>
    bandArrayR_apply_eq_zero _ Y β v fun gh π c hv =>
      hpos gh.1 gh.2 ((stdLayout hmL).colIdx.symm c) ((stdLayout hmL).innerIdx.symm π) ?_
  rw [gluedCode_table_right hmL gh, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hv]
  exact hcode.symm

end ThreeSumApsp.Spec

end
end

section

/-!
# Sections 2.4.1 and 2.4.2: the encodings, the recursion `Pruned`, and Lemma 10

The encoding of an array is computed by `Full` with the other array left out (`computeEncoding_phi`,
`computeEncoding_psi`).  `Pruned(S)` is `Full` without that phase, and each call computes only the
outputs in the set `S` that is passed to it.  Lemma 10 (`lemma_10`) has three claims.

* Values.  One induction gives a closed form (`Pruned_eq_restrictTo_sum`): at a string of `S`,
  `Pruned` returns the sum, over the leaves contributing to the string, of the product of the two
  numbers looked up at the leaf.  With the encodings of `a` and `b` this sum is `Mult(a, b)` by
  definition (`Lemma10.values`), which is what `Full` returns by Lemma 7
  (`Pruned_eq_restrictTo_Full`).  The paper compares `Pruned` with `Full` level by level instead.
* Leaves visited.  A vertex below the root is called exactly if it contributes to a string of `U`
  (`Pruned.called_iff_root_or`, `Pruned.called_iff`; the step of the induction is
  `Pruned.called_succ`).  For leaves this is `Lemma10.leaves_visited`.  The set passed to a vertex
  consists of the suffixes of these strings (`Pruned.mem_passed_iff`; no later proof uses this).
* Total size.  A set of strings is no larger than its set of leaves, because a string is determined
  by its private leaf (`card_le_card_Leaves`), and the leaves of `Leaves(S)` that begin with
  `λ` are the leaves of `Leaves(S_λ)` with `λ` put in front (`card_Leaves_succ`).  So the
  sets passed at one depth have total size at most `|Leaves(U)|` (`Pruned.sum_card_passed_le`), and
  there are `L + 1` depths (`Lemma10.total_size`).

Which calls `Pruned` makes depends only on the set passed to it, so the second and the third claim
are proved for any two arrays in place of the two encodings.
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

/-! ### Section 2.4.1: the encodings -/

/-- Section 2.4.1, the procedure that computes the encoding of `a`: "we run Full with b left out and
without step (4): […] the left number at the leaf τ is Φ_τ(a), and the leaf stores it." What is left
of `Full` is step (2) for `a`, the recursive calls of step (3), and at depth `L` the number that has
been reached. "The encoding of b […] is computed in the same way", so the procedure is written once,
for the coefficients `c` of any family of linear forms: `c = φ` for `a`, and `c = ψ` for `b`. -/
def computeEncoding {α : Type} [Fintype α] (c : Term → α → ℤ) :
    (L : ℕ) → ((Fin L → α) → ℤ) → Leaf L → ℤ
  | 0, a, _ => a Fin.elim0
  | L + 1, a, τ => computeEncoding c L (fun u' => ∑ s, c (τ 0) s * sliceAt a s u') (Fin.tail τ)

/-- At the leaf `τ` the procedure of Section 2.4.1 stores `∑_u a[u] ∏_ℓ c_{τ_ℓ}(u_ℓ)`. -/
theorem computeEncoding_eq_encodeWith {α : Type} [Fintype α] (c : Term → α → ℤ) {L : ℕ}
    (a : (Fin L → α) → ℤ) (τ : Leaf L) : computeEncoding c L a τ = encodeWith c τ a := by
  induction L with
  | zero => rw [computeEncoding, encodeWith_zero]
  | succ n ih => rw [computeEncoding, ih, ← encodeWith_cons, Fin.cons_self_tail]

/-- The procedure of Section 2.4.1 computes the encoding of `a`. -/
theorem computeEncoding_phi {L : ℕ} (a : LeftStr L → ℤ) : computeEncoding phi L a = encodingL a :=
  funext (computeEncoding_eq_encodeWith phi a)

/-- The procedure of Section 2.4.1 computes the encoding of `b`. -/
theorem computeEncoding_psi {L : ℕ} (b : RightStr L → ℤ) : computeEncoding psi L b = encodingR b :=
  funext (computeEncoding_eq_encodeWith psi b)

/-! ### Section 2.4.2: the sets `S_λ` of step (2) -/

/-- Membership in a slice of a set of output strings. -/
@[simp]
theorem mem_sliceSet {n : ℕ} (S : Finset (OutStr (n + 1))) (z : OutVar) (w' : OutStr n) :
    w' ∈ sliceSet S z ↔ (Fin.cons z w' : OutStr (n + 1)) ∈ S := by
  simp [sliceSet]

/-- Section 2.4.2, step (2): "i.e., S_{P_ij} := S_{z_ij} ∪ S_{z₀}". -/
theorem childSet_P {n : ℕ} (S : Finset (OutStr (n + 1))) (i j : Fin 3) :
    childSet S (.P i j) = sliceSet S (.z i j) ∪ sliceSet S .z0 := by
  have hz : (univ.filter fun z => (Term.P i j).Contributes z) = {.z i j, .z0} := by
    decide +revert
  rw [childSet, hz, biUnion_insert, singleton_biUnion]

/-- Section 2.4.2, step (2): "and S_{P₀} := S_{z₀}". -/
theorem childSet_P0 {n : ℕ} (S : Finset (OutStr (n + 1))) :
    childSet S .P0 = sliceSet S .z0 := by
  have hz : (univ.filter fun z => Term.P0.Contributes z) = {.z0} := by decide
  rw [childSet, hz, singleton_biUnion]

/-- Section 2.4.2, step (4): "These restrictions make sense, since S_{z_ij} ⊆ S_{P_ij} and S_{z₀} ⊆
S_λ for every λ, by step (2)": `S_z ⊆ S_λ` whenever `λ` contributes to `z`. -/
theorem sliceSet_subset_childSet {n : ℕ} (S : Finset (OutStr (n + 1))) {lam : Term} {z : OutVar}
    (h : lam.Contributes z) : sliceSet S z ⊆ childSet S lam :=
  subset_biUnion_of_mem (fun z => sliceSet S z) (mem_filter.mpr ⟨mem_univ z, h⟩)

/-- In the proof of Lemma 10: "S_λ consists of the last L-k-1 variables of each string in S
such that λ contributes to the first variable of that string." -/
theorem mem_childSet {n : ℕ} {S : Finset (OutStr (n + 1))} {lam : Term} {w' : OutStr n} :
    w' ∈ childSet S lam ↔ ∃ w ∈ S, lam.Contributes (w 0) ∧ Fin.tail w = w' := by
  simp only [childSet, mem_biUnion, mem_filter, mem_univ, true_and, mem_sliceSet]
  constructor
  · rintro ⟨z, hz, hw⟩
    exact ⟨_, hw, by simpa using hz, by simp⟩
  · rintro ⟨w, hw, hz, rfl⟩
    exact ⟨w 0, hz, by rwa [Fin.cons_self_tail]⟩

/-! ### Lemma 10, first claim: the values -/

/-- At a string of `S`, an array restricted to `S` has its own entry. -/
theorem restrictTo_of_mem {n : ℕ} {S : Finset (OutStr n)} {w : OutStr n} (h : w ∈ S)
    (c : OutStr n → ℤ) : restrictTo S c w = c w :=
  if_pos h

/-- An array restricted to the empty set is the zero array. -/
@[simp]
theorem restrictTo_empty {n : ℕ} (c : OutStr n → ℤ) : restrictTo ∅ c = 0 :=
  rfl

/-- The array `C_λ` of step (3) of `Pruned`; it is the zero array if `S_λ = ∅`. -/
def Pruned.childResult {n : ℕ} (encA encB : Leaf (n + 1) → ℤ) (S : Finset (OutStr (n + 1)))
    (lam : Term) : OutStr n → ℤ :=
  if (childSet S lam).Nonempty then
    Pruned n (sliceAt encA lam) (sliceAt encB lam) (childSet S lam)
  else 0

/-- Steps (2) to (4) of `Pruned`, written out. -/
theorem Pruned_succ {n : ℕ} (encA encB : Leaf (n + 1) → ℤ) (S : Finset (OutStr (n + 1))) :
    Pruned (n + 1) encA encB S = restrictTo S fun w =>
      match w 0 with
      | .z i j => Pruned.childResult encA encB S (.P i j) (Fin.tail w)
      | .z0 => ∑ lam, Pruned.childResult encA encB S lam (Fin.tail w) := by
  simp only [Pruned, Pruned.run, Pruned.childResult, apply_ite Prod.fst]
  try rfl

/-- Step (4) of `Pruned` at one string: the entry at `w ∈ S` is the sum of the `C_λ`, at the rest of
`w`, over the terms `λ` that contribute to the first variable of `w`. -/
theorem Pruned_succ_apply {n : ℕ} (encA encB : Leaf (n + 1) → ℤ)
    (S : Finset (OutStr (n + 1))) (w : OutStr (n + 1)) :
    Pruned (n + 1) encA encB S w = if w ∈ S then
      ∑ lam : Term with lam.Contributes (w 0), Pruned.childResult encA encB S lam (Fin.tail w)
    else 0 := by
  rw [Pruned_succ, restrictTo, Term.sum_contributes]
  try rfl

/-- What `Pruned` returns, for arbitrary arrays in place of the two encodings: at each string of
`S`, the sum, over the leaves contributing to it, of the product of the two numbers looked up at the
leaf in step (1). -/
theorem Pruned_eq_restrictTo_sum {n : ℕ} (encA encB : Leaf n → ℤ) (S : Finset (OutStr n)) :
    Pruned n encA encB S
      = restrictTo S fun w => ∑ τ : Leaf n with Leaf.Contributes τ w, encA τ * encB τ := by
  induction n with
  | zero =>
    -- The only leaf is the empty string, and it contributes to the empty output string.
    have hleaf (w : OutStr 0) :
        (univ.filter fun τ : Leaf 0 => Leaf.Contributes τ w) = {Fin.elim0} :=
      eq_singleton_iff_unique_mem.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, fun ℓ => ℓ.elim0⟩, fun _ _ => Subsingleton.elim _ _⟩
    simp only [Pruned, Pruned.run, hleaf, sum_singleton]
  | succ n ih =>
    -- The induction hypothesis describes each `C_λ`, also when `S_λ = ∅`.
    have hC (lam : Term) : Pruned.childResult encA encB S lam
        = restrictTo (childSet S lam) fun w' =>
          ∑ τ' : Leaf n with Leaf.Contributes τ' w',
            encA (Fin.cons lam τ') * encB (Fin.cons lam τ') := by
      unfold Pruned.childResult
      split_ifs with hne
      · exact ih _ _ _
      · rw [not_nonempty_iff_eq_empty.mp hne, restrictTo_empty]
    -- Step (4) reads `C_λ` only at strings of `S_λ`, and a leaf is its first term and the rest.
    funext w
    rw [Pruned_succ_apply, restrictTo, Leaf.sum_contributes_succ]
    split_ifs with hw
    · refine sum_congr rfl fun lam hlam => ?_
      have hmem : Fin.tail w ∈ childSet S lam :=
        mem_childSet.mpr ⟨w, hw, (mem_filter.mp hlam).2, rfl⟩
      rw [hC, restrictTo_of_mem hmem]
    · rfl

/-- **Lemma 10**, first claim.  "Let a and b be input arrays, and let U be a set of output
strings of length L. Called at the root, Pruned(U) returns Mult(a, b) restricted to U." -/
theorem Lemma10.values {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (U : Finset (OutStr L)) :
    Pruned L (encodingL a) (encodingR b) U = restrictTo U (Mult a b) :=
  -- By definition, `Mult` is the sum over the contributing leaves of the products of the encoded
  -- numbers.
  Pruned_eq_restrictTo_sum _ _ U

/-- Section 2.4.2, the specification of `Pruned`: it "returns the array returned by the vertex
τ₁⋯τ_k of Full, restricted to the strings in S".  Here `a` and `b` are the input arrays of that
vertex: by `Phi_cons` and `Psi_cons`, applied once for each level, the parts of the two encodings
below a vertex are the encodings of its input arrays. -/
theorem Pruned_eq_restrictTo_Full {n : ℕ} (a : LeftStr n → ℤ) (b : RightStr n → ℤ)
    (S : Finset (OutStr n)) :
    Pruned n (encodingL a) (encodingR b) S = restrictTo S (Full n a b) := by
  rw [Lemma10.values, Lemma7.returns_Mult]

/-! ### Lemma 10, second claim: the calls that are made and the sets passed to them -/

/-- Section 2.3.2: "a vertex τ₁ ⋯ τ_k contributes to an output string w if τ_ℓ contributes to w_ℓ at
every level ℓ ≤ k."  Only `k ≤ L` occurs; the hypothesis `h` is there so that `w_ℓ` makes sense. -/
def Vertex.Contributes {k L : ℕ} (τ : Vertex k) (w : OutStr L) : Prop :=
  ∀ (ℓ : Fin k) (h : (ℓ : ℕ) < L), (τ ℓ).Contributes (w ⟨ℓ, h⟩)

/-- Section 2.3.2: for a vertex at depth `L`, that is, a leaf, "contributes to" means that `τ_ℓ`
contributes to `w_ℓ` at every level. -/
theorem Vertex.contributes_iff_leaf {L : ℕ} (τ : Leaf L) (w : OutStr L) :
    Vertex.Contributes τ w ↔ Leaf.Contributes τ w :=
  ⟨fun h ℓ => h ℓ ℓ.2, fun h ℓ _ => h ℓ⟩

/-- The vertex `λ τ₁⋯τ_k` contributes to `w` if and only if `λ` contributes to the first variable of
`w` and `τ₁⋯τ_k` contributes to the rest of `w`. -/
theorem Vertex.contributes_cons {k L : ℕ} {lam : Term} {τ : Vertex k} {w : OutStr (L + 1)} :
    Vertex.Contributes (Fin.cons lam τ : Vertex (k + 1)) w
      ↔ lam.Contributes (w 0) ∧ Vertex.Contributes τ (Fin.tail w) := by
  constructor
  · intro h
    exact ⟨h 0 (Nat.succ_pos L), fun ℓ hℓ => h ℓ.succ (Nat.succ_lt_succ hℓ)⟩
  · rintro ⟨h0, h1⟩ ℓ h
    induction ℓ using Fin.cases with
    | zero => exact h0
    | succ i => exact h1 i (Nat.lt_of_succ_lt_succ h)

/-- The calls made by the child `λ` of `Pruned(S)`: none if `S_λ = ∅`. -/
def Pruned.childCalls {n : ℕ} (encA encB : Leaf (n + 1) → ℤ) (S : Finset (OutStr (n + 1)))
    (lam : Term) : Multiset PrunedCall :=
  if (childSet S lam).Nonempty then
    Pruned.calls n (sliceAt encA lam) (sliceAt encB lam) (childSet S lam)
  else 0

/-- The calls made by `Pruned(S)`: the call itself, and the calls made by the children `λ` with
`S_λ ≠ ∅`. -/
theorem Pruned.calls_succ {n : ℕ} (encA encB : Leaf (n + 1) → ℤ) (S : Finset (OutStr (n + 1))) :
    Pruned.calls (n + 1) encA encB S = ⟨⟨0, Fin.elim0⟩, ⟨n + 1, S⟩⟩ ::ₘ
      univ.val.bind fun lam => (Pruned.childCalls encA encB S lam).map (.under lam) := by
  simp only [Pruned.calls, Pruned.run, Pruned.childCalls, apply_ite Prod.snd]

/-- The calls of `Pruned(S)`, one level unfolded (steps (2) and (3)): the call itself, and for each
term `λ` with `S_λ ≠ ∅` the calls of `Pruned_λ(S_λ)`. -/
theorem Pruned.mem_calls_succ {n : ℕ} {encA encB : Leaf (n + 1) → ℤ}
    {S : Finset (OutStr (n + 1))} {c : PrunedCall} :
    c ∈ Pruned.calls (n + 1) encA encB S ↔
      c = ⟨⟨0, Fin.elim0⟩, ⟨n + 1, S⟩⟩
        ∨ ∃ lam : Term, (childSet S lam).Nonempty
            ∧ ∃ c' ∈ Pruned.calls n (sliceAt encA lam) (sliceAt encB lam) (childSet S lam),
                c = c'.under lam := by
  rw [Pruned.calls_succ, Multiset.mem_cons, Multiset.mem_bind]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨lam, -, h⟩
    obtain ⟨c', hc', rfl⟩ := Multiset.mem_map.mp h
    unfold Pruned.childCalls at hc'
    split_ifs at hc' with hne
    · exact ⟨lam, hne, c', hc', rfl⟩
    · simp at hc'
  · rintro ⟨lam, hne, c', hc', rfl⟩
    refine ⟨lam, mem_univ lam, Multiset.mem_map.mpr ⟨c', ?_, rfl⟩⟩
    rwa [Pruned.childCalls, if_pos hne]

/-- A call below the child `λ` is at the vertex `τ` of depth `k + 1` exactly if `λ` is the first
term of `τ` and, seen from the child, the call is at the rest of `τ`. -/
private theorem PrunedCall.vertex_under_eq_iff {lam : Term} {c : PrunedCall} {k : ℕ}
    {τ : Vertex (k + 1)} :
    (c.under lam).vertex = ⟨k + 1, τ⟩ ↔ lam = τ 0 ∧ c.vertex = ⟨k, Fin.tail τ⟩ := by
  obtain ⟨⟨k', τ'⟩, T⟩ := c
  constructor
  · intro h
    simp only [PrunedCall.under, Sigma.mk.injEq, Nat.add_right_cancel_iff] at h
    obtain ⟨rfl, h⟩ := h
    obtain rfl := eq_of_heq h
    simp
  · rintro ⟨rfl, h⟩
    simp only [Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain rfl := eq_of_heq h
    simp [PrunedCall.under]

/-- `Pruned(U)`, called at the root, calls the vertex `τ`.  For a leaf this is `Pruned.Visits`. -/
def Pruned.Called {L k : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L)) (τ : Vertex k) :
    Prop :=
  ∃ c ∈ Pruned.calls L encA encB U, c.vertex = ⟨k, τ⟩

/-- The root is called. -/
theorem Pruned.called_root {L : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L))
    (τ : Vertex 0) : Pruned.Called encA encB U τ := by
  obtain rfl : τ = Fin.elim0 := Subsingleton.elim _ _
  cases L with
  | zero => exact ⟨_, Multiset.mem_singleton_self _, rfl⟩
  | succ n => exact ⟨_, Pruned.mem_calls_succ.mpr (.inl rfl), rfl⟩

/-- Step (3): a vertex `λ τ'` below the root is called exactly if `S_λ ≠ ∅` and the child `λ` calls
`τ'`. -/
theorem Pruned.called_succ {n k : ℕ} (encA encB : Leaf (n + 1) → ℤ) (S : Finset (OutStr (n + 1)))
    (τ : Vertex (k + 1)) :
    Pruned.Called encA encB S τ ↔ (childSet S (τ 0)).Nonempty ∧
      Pruned.Called (sliceAt encA (τ 0)) (sliceAt encB (τ 0)) (childSet S (τ 0)) (Fin.tail τ) := by
  constructor
  · rintro ⟨c, hc, hcτ⟩
    rcases Pruned.mem_calls_succ.mp hc with rfl | ⟨lam, hne, c', hc', rfl⟩
    · exact absurd (congrArg Sigma.fst hcτ) (by simp)
    · obtain ⟨rfl, hc'τ⟩ := PrunedCall.vertex_under_eq_iff.mp hcτ
      exact ⟨hne, c', hc', hc'τ⟩
  · rintro ⟨hne, c', hc', hc'τ⟩
    exact ⟨c'.under (τ 0), Pruned.mem_calls_succ.mpr (.inr ⟨τ 0, hne, c', hc', rfl⟩),
      PrunedCall.vertex_under_eq_iff.mpr ⟨rfl, hc'τ⟩⟩

/-- The vertex `λ τ'` contributes to a string of `S` exactly if `τ'` contributes to a string of
`S_λ`. -/
private theorem exists_contributes_childSet {n k : ℕ} (S : Finset (OutStr (n + 1)))
    (τ : Vertex (k + 1)) :
    (∃ w' ∈ childSet S (τ 0), Vertex.Contributes (Fin.tail τ) w')
      ↔ ∃ w ∈ S, Vertex.Contributes τ w := by
  have hcons (w : OutStr (n + 1)) : Vertex.Contributes τ w
      ↔ (τ 0).Contributes (w 0) ∧ Vertex.Contributes (Fin.tail τ) (Fin.tail w) := by
    rw [← Vertex.contributes_cons, Fin.cons_self_tail]
  constructor
  · rintro ⟨w', hw', hτ'⟩
    obtain ⟨w, hw, hz, rfl⟩ := mem_childSet.mp hw'
    exact ⟨w, hw, (hcons w).mpr ⟨hz, hτ'⟩⟩
  · rintro ⟨w, hw, hτ⟩
    exact ⟨_, mem_childSet.mpr ⟨w, hw, ((hcons w).mp hτ).1, rfl⟩, ((hcons w).mp hτ).2⟩

/-- A vertex at depth `k ≤ L` is called by `Pruned(U)` if and only if it is the root or it
contributes to some string of `U` (proof of Lemma 10).  The induction follows the
recursion: the vertex `λ τ'` is called by `Pruned(U)` exactly if `τ'` is called by `Pruned(U_λ)`. -/
theorem Pruned.called_iff_root_or {L k : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L))
    (hkL : k ≤ L) (τ : Vertex k) :
    Pruned.Called encA encB U τ ↔ k = 0 ∨ ∃ w ∈ U, Vertex.Contributes τ w := by
  induction L generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact iff_of_true (Pruned.called_root encA encB U τ) (.inl rfl)
  | succ n ih =>
    cases k with
    | zero => exact iff_of_true (Pruned.called_root encA encB U τ) (.inl rfl)
    | succ k =>
      have ihτ := ih (sliceAt encA (τ 0)) (sliceAt encB (τ 0)) (childSet U (τ 0))
        (Nat.le_of_succ_le_succ hkL) (Fin.tail τ)
      rw [Pruned.called_succ, ← exists_contributes_childSet]
      constructor
      · rintro ⟨⟨w', hw'⟩, hcalled⟩
        rcases ihτ.mp hcalled with rfl | hτ'
        · -- The child `λ` itself, as a vertex at depth 0, contributes to every string of `U_λ`.
          exact .inr ⟨w', hw', fun ℓ => ℓ.elim0⟩
        · exact .inr hτ'
      · rintro (hk | ⟨w', hw', hτ'⟩)
        · exact absurd hk (Nat.succ_ne_zero k)
        · exact ⟨⟨w', hw'⟩, ihτ.mpr (.inr ⟨w', hw', hτ'⟩)⟩

/-- In the proof of Lemma 10: "the vertex is called if and only if this set is nonempty",
that is, if and only if the vertex contributes to some string of `U`.

NOTE.  As printed this fails for the root when `U = ∅` (the root is always called).  The hypothesis
`hk` excludes only that case.  `hkL` says that `τ` is a vertex of the recursion tree, whose depth is
at most `L` (Section 2.3.1); the type `Vertex k` exists for every `k`. -/
theorem Pruned.called_iff {L k : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L))
    (hk : 1 ≤ k ∨ U.Nonempty) (hkL : k ≤ L) (τ : Vertex k) :
    Pruned.Called encA encB U τ ↔ ∃ w ∈ U, Vertex.Contributes τ w := by
  rw [Pruned.called_iff_root_or _ _ U hkL τ]
  constructor
  · rintro (rfl | h)
    · obtain ⟨w, hw⟩ := hk.resolve_left (by omega)
      exact ⟨w, hw, fun ℓ => ℓ.elim0⟩
    · exact h
  · exact Or.inr

/-- A call at depth `k` is passed strings of length `L - k`. -/
theorem Pruned.depth_add_length {L : ℕ} {encA encB : Leaf L → ℤ} {U : Finset (OutStr L)}
    {c : PrunedCall} (hc : c ∈ Pruned.calls L encA encB U) : c.vertex.1 + c.passed.1 = L := by
  induction L generalizing c with
  | zero =>
    obtain rfl := Multiset.mem_singleton.mp hc
    rfl
  | succ n ih =>
    rcases Pruned.mem_calls_succ.mp hc with rfl | ⟨lam, -, c', hc', rfl⟩
    · exact Nat.zero_add _
    · have hlen := ih hc'
      change c'.vertex.1 + 1 + c'.passed.1 = n + 1
      omega

/-- `w'` is the suffix of `w` that is left when the first `k` variables are removed. -/
def IsSuffixFrom {n L : ℕ} (k : ℕ) (w' : OutStr n) (w : OutStr L) : Prop :=
  ∀ (i : Fin n) (hi : k + (i : ℕ) < L), w' i = w ⟨k + i, hi⟩

/-- Removing no variable leaves the string as it is. -/
private theorem isSuffixFrom_zero {n : ℕ} (w' w : OutStr n) : IsSuffixFrom 0 w' w ↔ w' = w := by
  have hidx (i : Fin n) (hi : 0 + (i : ℕ) < n) : (⟨0 + i, hi⟩ : Fin n) = i :=
    Fin.ext (Nat.zero_add _)
  constructor
  · intro h
    funext i
    rw [h i (by simp), hidx]
  · rintro rfl i hi
    rw [hidx]

/-- Removing `k + 1` variables is removing the first variable and then `k` more. -/
private theorem isSuffixFrom_succ {n L k : ℕ} {w' : OutStr n} {w : OutStr (L + 1)} :
    IsSuffixFrom (k + 1) w' w ↔ IsSuffixFrom k w' (Fin.tail w) := by
  have hidx (i : Fin n) (h₁ : k + 1 + (i : ℕ) < L + 1) (h₂ : k + (i : ℕ) < L) :
      w ⟨k + 1 + i, h₁⟩ = Fin.tail w ⟨k + i, h₂⟩ :=
    congrArg w (Fin.ext (by simp only [Fin.val_succ]; omega))
  exact ⟨fun h i hi => (h i (by omega)).trans (hidx i _ hi),
    fun h i hi => (h i (by omega)).trans (hidx i hi _).symm⟩

/-- The set passed to the root is `U`, and the root contributes to every string. -/
private theorem mem_iff_root {L : ℕ} (U : Finset (OutStr L)) (w' : OutStr L) :
    w' ∈ U ↔ ∃ w ∈ U, Vertex.Contributes (Fin.elim0 : Vertex 0) w ∧ IsSuffixFrom 0 w' w := by
  simp only [isSuffixFrom_zero]
  exact ⟨fun h => ⟨w', h, fun ℓ => ℓ.elim0, rfl⟩, fun ⟨_, hw, _, h⟩ => h ▸ hw⟩

/-- Proof of Lemma 10 (announced in Section 2.4.2): "the set passed to the vertex τ₁⋯τ_k
consists of the suffixes w_{k+1}⋯w_L of the strings w of U to which the vertex contributes".  For a
call `c`, `c.vertex.1` is the depth `k`, `c.vertex.2` the vertex, `c.passed.1` the length `L - k` of
the strings passed, and `c.passed.2` the set passed. -/
theorem Pruned.mem_passed_iff {L : ℕ} {encA encB : Leaf L → ℤ} {U : Finset (OutStr L)}
    {c : PrunedCall} (hc : c ∈ Pruned.calls L encA encB U) (w' : OutStr c.passed.1) :
    w' ∈ c.passed.2 ↔
      ∃ w ∈ U, Vertex.Contributes c.vertex.2 w ∧ IsSuffixFrom c.vertex.1 w' w := by
  induction L generalizing c with
  | zero =>
    obtain rfl := Multiset.mem_singleton.mp hc
    exact mem_iff_root U w'
  | succ n ih =>
    rcases Pruned.mem_calls_succ.mp hc with rfl | ⟨lam, -, c', hc', rfl⟩
    · exact mem_iff_root U w'
    · -- A vertex below the child `λ`: the induction hypothesis for `S_λ`, whose strings are the
      -- rests of the strings of `U` to whose first variable `λ` contributes.
      refine (ih hc' w').trans ⟨?_, ?_⟩
      · rintro ⟨_, hw₁, hτ, hsuffix⟩
        obtain ⟨w, hw, hz, rfl⟩ := mem_childSet.mp hw₁
        exact ⟨w, hw, Vertex.contributes_cons.mpr ⟨hz, hτ⟩, isSuffixFrom_succ.mpr hsuffix⟩
      · rintro ⟨w, hw, hτ, hsuffix⟩
        obtain ⟨hz, hτ'⟩ := Vertex.contributes_cons.mp hτ
        exact ⟨Fin.tail w, mem_childSet.mpr ⟨w, hw, hz, rfl⟩, hτ', isSuffixFrom_succ.mp hsuffix⟩

/-- **Lemma 10**, second claim.  "The leaves it visits are exactly those of Leaves(U)".  The
hypothesis `0 < L ∨ U.Nonempty` is explained at `lemma_10`. -/
theorem Lemma10.leaves_visited {L : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L))
    (h : 0 < L ∨ U.Nonempty) (τ : Leaf L) : Pruned.Visits encA encB U τ ↔ τ ∈ Leaves U :=
  -- A leaf is a vertex at depth `L`.
  (Pruned.called_iff encA encB U h le_rfl τ).trans
    (by simp only [mem_Leaves, Vertex.contributes_iff_leaf])

/-! ### Lemma 10, third claim: the total size of the sets passed -/

/-- The leaf `λ τ'` is in `Leaves(S)` if and only if `τ'` is in `Leaves(S_λ)`. -/
theorem mem_Leaves_succ {n : ℕ} {S : Finset (OutStr (n + 1))} {τ : Leaf (n + 1)} :
    τ ∈ Leaves S ↔ Fin.tail τ ∈ Leaves (childSet S (τ 0)) := by
  rw [mem_Leaves, mem_Leaves]
  constructor
  · rintro ⟨w, hw, hcon⟩
    obtain ⟨h0, h1⟩ := Leaf.contributes_succ.mp hcon
    exact ⟨Fin.tail w, mem_childSet.mpr ⟨w, hw, h0, rfl⟩, h1⟩
  · rintro ⟨w', hw', h1⟩
    obtain ⟨w, hw, h0, rfl⟩ := mem_childSet.mp hw'
    exact ⟨w, hw, Leaf.contributes_succ.mpr ⟨h0, h1⟩⟩

/-- `Leaves(S)` is the disjoint union, over the terms `λ`, of the leaves `λ τ'` with `τ'` in
`Leaves(S_λ)`. -/
theorem card_Leaves_succ {n : ℕ} (S : Finset (OutStr (n + 1))) :
    (Leaves S).card = ∑ lam, (Leaves (childSet S lam)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun τ : Leaf (n + 1) => τ 0) (t := univ)
    (fun _ _ => mem_coe.mpr (mem_univ _))]
  refine sum_congr rfl fun lam _ => ?_
  rw [← card_image_of_injective (Leaves (childSet S lam))
    (Fin.cons_right_injective (α := fun _ : Fin (n + 1) => Term) lam)]
  congr 1
  ext τ
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨hτ, rfl⟩
    exact ⟨Fin.tail τ, mem_Leaves_succ.mp hτ, Fin.cons_self_tail τ⟩
  · rintro ⟨τ', hτ', rfl⟩
    refine ⟨mem_Leaves_succ.mpr ?_, Fin.cons_zero _ _⟩
    simpa using hτ'

/-- Different output strings have different private leaves. -/
theorem privateLeaf_injective {L : ℕ} : Function.Injective (privateLeaf (L := L)) :=
  have hterm : Function.Injective OutVar.privateTerm := by decide
  fun _ _ h => funext fun ℓ => hterm (congrFun h ℓ)

/-- The map of the proof of Lemma 10, at the root: an output string goes to the leaf that
picks `P_ij` where the string has `z_ij` and `P₀` where it has `z₀`.  The leaf contributes to the
string and determines it, so a set of output strings is no larger than its set of leaves. -/
theorem card_le_card_Leaves {n : ℕ} (S : Finset (OutStr n)) : S.card ≤ (Leaves S).card := by
  refine card_le_card_of_injOn privateLeaf (fun w hw => ?_) privateLeaf_injective.injOn
  exact mem_coe.mpr (mem_Leaves.mpr
    ⟨w, hw, fun _ => (Term.contributes_iff _ _).mpr (.inr rfl)⟩)

/-- The total size of the sets passed to the calls at depth `k` in a list of calls. -/
private def sizeAt (s : Multiset PrunedCall) (k : ℕ) : ℕ :=
  ((s.filter fun c => c.vertex.1 = k).map fun c => c.passed.2.card).sum

/-- The size at depth `k` of a list of calls with one more call. -/
private theorem sizeAt_cons (c : PrunedCall) (s : Multiset PrunedCall) (k : ℕ) :
    sizeAt (c ::ₘ s) k
      = (if c.vertex.1 = k then c.passed.2.card else 0) + sizeAt s k := by
  unfold sizeAt
  rw [Multiset.filter_cons]
  split_ifs <;> simp

/-- The size at depth `k` of the lists of calls of the ten children together. -/
private theorem sizeAt_bind (f : Term → Multiset PrunedCall) (k : ℕ) :
    sizeAt (univ.val.bind f) k = ∑ lam, sizeAt (f lam) k := by
  unfold sizeAt
  rw [Multiset.filter_bind, Multiset.map_bind, Multiset.sum_bind]
  rfl

/-- Seen from one level higher, the calls at depth `k` are at depth `k + 1`. -/
private theorem sizeAt_under_succ (lam : Term) (s : Multiset PrunedCall) (k : ℕ) :
    sizeAt (s.map (PrunedCall.under lam)) (k + 1) = sizeAt s k := by
  unfold sizeAt
  rw [Multiset.filter_map, Multiset.map_map]
  rw [Multiset.filter_congr (q := fun c => c.vertex.1 = k) (by simp [PrunedCall.under])]
  rfl

/-- Seen from one level higher, no call is at depth `0`. -/
private theorem sizeAt_under_zero (lam : Term) (s : Multiset PrunedCall) :
    sizeAt (s.map (PrunedCall.under lam)) 0 = 0 := by
  unfold sizeAt
  rw [Multiset.filter_map, Multiset.filter_eq_nil.mpr (by simp [PrunedCall.under])]
  rfl

/-- The total size of the sets passed is the sum, over the depths, of the sizes at each depth. -/
private theorem sum_sizeAt (s : Multiset PrunedCall) (N : ℕ) (h : ∀ c ∈ s, c.vertex.1 < N) :
    (s.map fun c => c.passed.2.card).sum = ∑ k ∈ range N, sizeAt s k := by
  induction s using Multiset.induction_on with
  | empty => simp [sizeAt]
  | cons c s ih =>
    simp only [sizeAt_cons, Multiset.map_cons, Multiset.sum_cons, sum_add_distrib]
    rw [ih fun c' hc' => h c' (Multiset.mem_cons_of_mem hc'), sum_ite_eq,
      if_pos (mem_range.mpr (h c (Multiset.mem_cons_self c s)))]

/-- End of the proof of Lemma 10: "the sets passed to the vertices at each of the L+1
depths have total size at most |Leaves(U)|." -/
theorem Pruned.sum_card_passed_le {L : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L)) (k : ℕ) :
    (((Pruned.calls L encA encB U).filter fun c => c.vertex.1 = k).map fun c => c.passed.2.card).sum
      ≤ (Leaves U).card := by
  -- The paper's injection (vertex, suffix) ↦ leaf, organised as an induction on `L`: the strings
  -- passed to the root inject into `Leaves(U)`, and the calls at depth `k + 1` are the calls at
  -- depth `k` of the children `λ`, whose leaves, with `λ` put in front, are pairwise disjoint parts
  -- of `Leaves(U)`.
  change sizeAt (Pruned.calls L encA encB U) k ≤ _
  induction L generalizing k with
  | zero =>
    have hcalls : Pruned.calls 0 encA encB U = ⟨⟨0, Fin.elim0⟩, ⟨0, U⟩⟩ ::ₘ 0 := rfl
    rw [hcalls, sizeAt_cons]
    split_ifs
    · simpa [sizeAt] using card_le_card_Leaves U
    · simp [sizeAt]
  | succ n ih =>
    rw [Pruned.calls_succ, sizeAt_cons, sizeAt_bind]
    cases k with
    | zero =>
      simp only [sizeAt_under_zero, sum_const_zero, if_true, add_zero]
      exact card_le_card_Leaves U
    | succ k =>
      simp only [sizeAt_under_succ]
      rw [if_neg (by simp), zero_add, card_Leaves_succ]
      refine sum_le_sum fun lam _ => ?_
      unfold Pruned.childCalls
      split_ifs
      · exact ih _ _ _ _
      · simp [sizeAt]

/-- **Lemma 10**, third claim.  "the sets passed to the calls it makes have total size at
most (L+1) |Leaves(U)|." -/
theorem Lemma10.total_size {L : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L)) :
    Pruned.totalSize encA encB U ≤ (L + 1) * (Leaves U).card := by
  have hdepth : ∀ c ∈ Pruned.calls L encA encB U, c.vertex.1 < L + 1 :=
    fun c hc => by have := Pruned.depth_add_length hc; omega
  rw [Pruned.totalSize, sum_sizeAt _ (L + 1) hdepth]
  calc ∑ k ∈ range (L + 1), sizeAt (Pruned.calls L encA encB U) k
      ≤ ∑ _k ∈ range (L + 1), (Leaves U).card :=
        sum_le_sum fun k _ => Pruned.sum_card_passed_le _ _ U k
    _ = (L + 1) * (Leaves U).card := by simp

/-- **Lemma 10**, its three claims together.  "Let a and b be input arrays, and let U be a
set of output strings of length L. Called at the root, Pruned(U) returns Mult(a, b) restricted to U.
The leaves it visits are exactly those of Leaves(U), and the sets passed to the calls it makes have
total size at most (L+1) |Leaves(U)|."

NOTE.  The hypothesis `0 < L ∨ U.Nonempty` of the second claim is not in the paper.  It excludes
only the case `L = 0`, `U = ∅`, in which the root is itself a leaf, so that the call at the root
visits it, while `Leaves(∅)` is empty.  In the paper `L ≥ m ≥ 1`, and `Pruned` is run only on
nonempty sets (Section 2.4.4). -/
theorem lemma_10 {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (U : Finset (OutStr L)) :
    Pruned L (encodingL a) (encodingR b) U = restrictTo U (Mult a b)
      ∧ (0 < L ∨ U.Nonempty →
          ∀ τ : Leaf L, Pruned.Visits (encodingL a) (encodingR b) U τ ↔ τ ∈ Leaves U)
      ∧ Pruned.totalSize (encodingL a) (encodingR b) U ≤ (L + 1) * (Leaves U).card :=
  ⟨Lemma10.values a b U, Lemma10.leaves_visited _ _ U, Lemma10.total_size _ _ U⟩

end ThreeSumApsp

end
end

section

/-!
# Sets of output strings as increasing lists of codes

Section 2.4.4: "we store the sets as sorted lists, so that a slice is a segment and a union of
slices is a merge".  A set `S` of output strings is stored as the strictly increasing list `codesOf
S` of its codes.  The operations of `Pruned` (Section 2.4.2) on sets become operations on lists.
None of them uses a division; a first digit is removed by a subtraction.

* The slice `S_z` is the segment `sliceList n z` of the list with first digit `z`
  (`codesOf_sliceSet`), and the list is the concatenation of its ten segments, with the first digits
  put back (`flatMap_sliceList`).
* A union is a merge, `mergeUnion` (`codesOf_union`).
* The set `S_λ` passed to the child `λ` in step (2) is `childList` (`codesOf_childSet`).
* The restriction of an array on a set to a subset is one pass, `restrictList`
  (`restrictList_spec`).

Two increasing lists are equal if they have the same elements (`List.Pairwise.eq_of_mem_iff`): the
facts on slices and on unions are proved by describing the elements of both sides.
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## The list of a set -/

/-- A set of output strings as the strictly increasing list of its codes. -/
def codesOf {n : ℕ} (S : Finset (OutStr n)) : List ℕ := (S.image codeO).sort (· ≤ ·)

section
variable {n : ℕ} (S : Finset (OutStr n))

/-- The list of codes is strictly increasing. -/
theorem pairwise_codesOf : (codesOf S).Pairwise (· < ·) :=
  (Finset.sortedLT_sort _).pairwise

/-- The elements of the list are the codes of the strings of the set. -/
theorem mem_codesOf (c : ℕ) : c ∈ codesOf S ↔ ∃ w ∈ S, codeO w = c := by
  simp [codesOf]

/-- Cardinalities are lengths. -/
theorem length_codesOf : (codesOf S).length = S.card := by
  rw [codesOf, Finset.length_sort, Finset.card_image_of_injective _ (codeO_injective n)]

/-- The codes are below `10^n`. -/
private theorem codesOf_lt : ∀ c ∈ codesOf S, c < 10 ^ n := by
  intro c hc
  obtain ⟨w, -, rfl⟩ := (mem_codesOf S c).mp hc
  exact codeO_lt w

/-- The list is empty exactly if the set is. -/
theorem codesOf_eq_nil : codesOf S = [] ↔ S = ∅ := by
  rw [← List.length_eq_zero_iff, length_codesOf, Finset.card_eq_zero]

end

/-- An increasing list of numbers below `10^n` is the list of codes of a set. -/
theorem exists_codesOf {n : ℕ} (l : List ℕ) (hl : l.Pairwise (· < ·)) (hlt : ∀ c ∈ l, c < 10 ^ n) :
    ∃ S : Finset (OutStr n), codesOf S = l := by
  refine ⟨l.toFinset.image (decodeO n), (pairwise_codesOf _).eq_of_mem_iff hl fun c => ?_⟩
  simp only [mem_codesOf, Finset.mem_image, List.mem_toFinset]
  constructor
  · rintro ⟨w, ⟨c', hc', rfl⟩, rfl⟩
    rwa [codeO_decodeO (hlt c' hc')]
  · exact fun hc => ⟨decodeO n c, ⟨c, hc, rfl⟩, codeO_decodeO (hlt c hc)⟩

/-! ## Slices are segments -/

/-- The numbers `c` with `a ≤ c < b` of an increasing list: skip the numbers below `a`, then take
the numbers below `b`. -/
def between (a b : ℕ) (l : List ℕ) : List ℕ :=
  (l.dropWhile fun c => c < a).takeWhile fun c => c < b

/-- The segment of an increasing list of codes with first digit `z`: the codes from `z · 10^n` on
that are below `(z+1) · 10^n`, with the first digit removed by a subtraction. -/
def sliceList (n z : ℕ) (l : List ℕ) : List ℕ :=
  (between (z * 10 ^ n) ((z + 1) * 10 ^ n) l).map fun c => c - z * 10 ^ n

/-- For an increasing list `l`, the elements of `between a b l` are the numbers `c` of `l` with
`a ≤ c < b`. -/
private theorem mem_between {a b c : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) :
    c ∈ between a b l ↔ c ∈ l ∧ a ≤ c ∧ c < b := by
  rw [between, List.mem_takeWhile_lt (h.sublist (List.dropWhile_sublist _)),
    List.mem_dropWhile_lt h,
    and_assoc]

/-- The numbers between two bounds of an increasing list form an increasing list. -/
private theorem pairwise_between {l : List ℕ} (h : l.Pairwise (· < ·)) (a b : ℕ) :
    (between a b l).Pairwise (· < ·) :=
  (h.sublist (List.dropWhile_sublist _)).sublist (List.takeWhile_sublist _)

/-- A number belongs to the segment with first digit `z` of an increasing list exactly if it is
below `10^n` and, with the digit `z` before it, belongs to the list. -/
theorem mem_sliceList {n z c : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) :
    c ∈ sliceList n z l ↔ c < 10 ^ n ∧ z * 10 ^ n + c ∈ l := by
  simp only [sliceList, List.mem_map, mem_between h, Nat.succ_mul]
  constructor
  · rintro ⟨c', ⟨hc', hle, hlt⟩, rfl⟩
    exact ⟨by omega, by rwa [Nat.add_sub_cancel' hle]⟩
  · exact fun ⟨hlt, hmem⟩ => ⟨_, ⟨hmem, by omega, by omega⟩, by omega⟩

/-- A segment is strictly increasing. -/
theorem pairwise_sliceList {n z : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) :
    (sliceList n z l).Pairwise (· < ·) := by
  rw [sliceList, List.pairwise_map]
  refine (pairwise_between h _ _).imp_of_mem fun {a b} ha _ hab => ?_
  have hle := ((mem_between h).mp ha).2.1
  omega

/-- A segment of an increasing list, with the first digit put back, is the part of the list from
`z 10^n` up to, but not including, `(z + 1) 10^n`. -/
private theorem map_sliceList {n z : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) :
    ((sliceList n z l).map fun c => z * 10 ^ n + c)
      = between (z * 10 ^ n) ((z + 1) * 10 ^ n) l := by
  rw [sliceList, List.map_map]
  refine (List.map_congr_left fun c hc => ?_).trans (List.map_id _)
  exact Nat.add_sub_cancel' ((mem_between h).mp hc).2.1

/-- The first `k` segments, with the first digits put back, are the codes below `k · 10^n`. -/
theorem flatMap_sliceList_eq_takeWhile {n : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) (k : ℕ) :
    (List.range k).flatMap (fun z => (sliceList n z l).map fun c => z * 10 ^ n + c)
      = l.takeWhile fun c => c < k * 10 ^ n := by
  induction k with
  | zero => cases l <;> simp
  | succ k ih =>
    -- Split `l` at `k · 10^n`.  The first part lies below `(k+1) · 10^n`, so it is taken whole;
    -- what is taken of the rest is segment number `k`.
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, map_sliceList h, between]
    conv_rhs => rw [← List.takeWhile_append_dropWhile (p := fun c => c < k * 10 ^ n) (l := l)]
    rw [List.takeWhile_append_of_pos]
    intro a ha
    have hlt := List.mem_takeWhile_imp ha
    simp only [decide_eq_true_eq, Nat.succ_mul] at hlt ⊢
    exact Nat.lt_add_right _ hlt

/-- A slice of a set is a segment of the list. -/
theorem codesOf_sliceSet {n : ℕ} (S : Finset (OutStr (n + 1))) (z : OutVar) :
    codesOf (sliceSet S z) = sliceList n (outIdx z) (codesOf S) := by
  refine (pairwise_codesOf _).eq_of_mem_iff (pairwise_sliceList (pairwise_codesOf _)) fun c => ?_
  rw [mem_sliceList (pairwise_codesOf _), mem_codesOf, mem_codesOf]
  constructor
  · rintro ⟨w', hw', rfl⟩
    exact ⟨codeO_lt w', _, (mem_sliceSet S z w').mp hw', codeO_cons z w'⟩
  · rintro ⟨hc, w, hw, hwc⟩
    have hcons : w = Fin.cons z (decodeO n c) := by
      apply codeO_injective
      rw [hwc, codeO_cons, codeO_decodeO hc]
    exact ⟨decodeO n c, (mem_sliceSet S z _).mpr (hcons ▸ hw), codeO_decodeO hc⟩

/-- The list is the concatenation of its ten segments (with the first digits put back). -/
theorem flatMap_sliceList {n : ℕ} (S : Finset (OutStr (n + 1))) :
    (List.range 10).flatMap (fun z => (sliceList n z (codesOf S)).map fun c => z * 10 ^ n + c)
      = codesOf S := by
  rw [flatMap_sliceList_eq_takeWhile (pairwise_codesOf S), List.takeWhile_eq_self_iff]
  intro c hc
  simpa only [decide_eq_true_eq, pow_succ'] using codesOf_lt S c hc

/-- The lengths of the ten segments add up to the length of the list. -/
theorem sum_length_sliceList {n : ℕ} (S : Finset (OutStr (n + 1))) :
    ((List.range 10).map fun z => (sliceList n z (codesOf S)).length).sum = (codesOf S).length := by
  conv_rhs => rw [← flatMap_sliceList S]
  simp [List.length_flatMap]

/-! ## Unions are merges -/

/-- The union of two strictly increasing lists, by merging; a number in both lists is kept once. -/
def mergeUnion : List ℕ → List ℕ → List ℕ
  | [], l => l
  | a :: as, [] => a :: as
  | a :: as, b :: bs =>
    if a < b then a :: mergeUnion as (b :: bs)
    else if b < a then b :: mergeUnion (a :: as) bs
    else a :: mergeUnion as bs

/-- A number belongs to a merge exactly if it belongs to one of the two lists. -/
theorem mem_mergeUnion {c : ℕ} {l l' : List ℕ} : c ∈ mergeUnion l l' ↔ c ∈ l ∨ c ∈ l' := by
  -- Along the recursion of `mergeUnion`.  If neither head is smaller, they are equal: nothing is
  -- lost.
  fun_induction mergeUnion l l' <;> grind

/-- A number below all elements of two lists is below all elements of their merge. -/
private theorem lt_of_mem_mergeUnion {x : ℕ} {l l' : List ℕ} (hl : ∀ c ∈ l, x < c)
    (hl' : ∀ c ∈ l', x < c) (c : ℕ) (hc : c ∈ mergeUnion l l') : x < c :=
  (mem_mergeUnion.mp hc).elim (hl c) (hl' c)

/-- The merge of two strictly increasing lists is strictly increasing. -/
theorem pairwise_mergeUnion : ∀ {l l' : List ℕ}, l.Pairwise (· < ·) → l'.Pairwise (· < ·) →
    (mergeUnion l l').Pairwise (· < ·)
  | [], l', _, h' => by simpa [mergeUnion] using h'
  | a :: as, [], h, _ => by simpa [mergeUnion] using h
  | a :: as, b :: bs, h, h' => by
    obtain ⟨ha, has⟩ := List.pairwise_cons.mp h
    obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp h'
    rw [mergeUnion]
    split_ifs with hab hba
    · -- `a` comes first: it is below `as`, below `b`, and so below `bs`.
      exact List.pairwise_cons.mpr ⟨lt_of_mem_mergeUnion ha
        (List.forall_mem_cons.mpr ⟨hab, fun c hc => hab.trans (hb c hc)⟩),
        pairwise_mergeUnion has h'⟩
    · -- `b` comes first: it is below `a`, so below `as`, and below `bs`.
      exact List.pairwise_cons.mpr ⟨lt_of_mem_mergeUnion
        (List.forall_mem_cons.mpr ⟨hba, fun c hc => hba.trans (ha c hc)⟩) hb,
        pairwise_mergeUnion h hbs⟩
    · -- `a = b` is kept once.
      obtain rfl : a = b := by omega
      exact List.pairwise_cons.mpr ⟨lt_of_mem_mergeUnion ha hb, pairwise_mergeUnion has hbs⟩

/-- A union of sets is a merge of the lists. -/
theorem codesOf_union {n : ℕ} (S T : Finset (OutStr n)) :
    codesOf (S ∪ T) = mergeUnion (codesOf S) (codesOf T) := by
  refine (pairwise_codesOf _).eq_of_mem_iff
    (pairwise_mergeUnion (pairwise_codesOf _) (pairwise_codesOf _)) fun c => ?_
  simp only [mem_mergeUnion, mem_codesOf, Finset.mem_union, or_and_right, exists_or]

/-- A merge is not longer than the two lists together. -/
theorem length_mergeUnion_le (l l' : List ℕ) : (mergeUnion l l').length ≤ l.length + l'.length := by
  -- Each step of `mergeUnion` puts out one number and removes at least one.
  fun_induction mergeUnion l l' <;> grind

/-- Step (2) of `Pruned` on lists: the set passed to the child with digit `t`.  The digit 9 is that
of `P₀` and of `z₀`: the child `P₀` gets the slice at `z₀`, and the child `P_ij` the union of the
slices at `z_ij` and at `z₀`. -/
def childList (n t : ℕ) (l : List ℕ) : List ℕ :=
  if t = 9 then sliceList n 9 l else mergeUnion (sliceList n t l) (sliceList n 9 l)

/-- The list of the set `S_λ` of step (2) of `Pruned`. -/
theorem codesOf_childSet {n : ℕ} (S : Finset (OutStr (n + 1))) (lam : Term) :
    codesOf (childSet S lam) = childList n (termIdx lam) (codesOf S) := by
  rcases lam with ⟨i, j⟩ | _
  · have hne : ((termIdx (.P i j) : Fin 10) : ℕ) ≠ 9 := by rw [termIdx_P]; omega
    -- `P_ij` and `z_ij` have the same digit, and `z₀` has the digit 9.
    rw [childList, if_neg hne, childSet_P, codesOf_union, codesOf_sliceSet, codesOf_sliceSet,
      outIdx_z, outIdx_z0, termIdx_P]
  · rw [childList, if_pos termIdx_P0, childSet_P0, codesOf_sliceSet, outIdx_z0]

/-! ## Restriction to a subset is one pass -/

/-- Restriction of an array on a set to a subset, on lists: `big` is the increasing list of the set,
`vals` the list of the values in the same order, `small` the increasing list of the subset.  One
pass. -/
def restrictList : List ℕ → List ℤ → List ℕ → List ℤ
  | b :: bs, v :: vs, s :: ss =>
    if b = s then v :: restrictList bs vs ss else restrictList bs vs (s :: ss)
  | _, _, _ => []

/-- On strictly increasing lists, the second contained in the first: from the values of `f` along
`big`, `restrictList` returns the values of `f` along `small`. -/
theorem restrictList_map (f : ℕ → ℤ) : ∀ {big small : List ℕ}, big.Pairwise (· < ·) →
    small.Pairwise (· < ·) → (∀ c ∈ small, c ∈ big) →
    restrictList big (big.map f) small = small.map f
  | [], [], _, _, _ => by simp [restrictList]
  | [], s :: ss, _, _, h => by simpa using h s (List.mem_cons_self ..)
  | b :: bs, [], _, _, _ => by simp [restrictList]
  | b :: bs, s :: ss, hbig, hsmall, h => by
    obtain ⟨hb, hbs⟩ := List.pairwise_cons.mp hbig
    obtain ⟨hs, hss⟩ := List.pairwise_cons.mp hsmall
    rw [List.map_cons, restrictList]
    split_ifs with heq
    · -- `b = s` is picked; the rest of `small` is above `b`, so it lies in `bs`.
      subst heq
      rw [List.map_cons, restrictList_map f hbs hss fun c hc =>
        (List.mem_cons.mp (h c (List.mem_cons_of_mem _ hc))).resolve_left (hs c hc).ne']
    · -- `b` is skipped; `s` lies in `bs`, so all of `small` is above `b` and lies in `bs`.
      have hlt : b < s :=
        hb s ((List.mem_cons.mp (h s (List.mem_cons_self ..))).resolve_left (Ne.symm heq))
      refine restrictList_map f hbs hsmall fun c hc => (List.mem_cons.mp (h c hc)).resolve_left ?_
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hlt.ne'
      · exact (hlt.trans (hs c hc)).ne'

/-- `restrictList` picks the values at the subset. -/
theorem restrictList_spec {n : ℕ} (S T : Finset (OutStr n)) (hTS : T ⊆ S) (f : ℕ → ℤ) :
    restrictList (codesOf S) ((codesOf S).map f) (codesOf T) = (codesOf T).map f := by
  refine restrictList_map f (pairwise_codesOf S) (pairwise_codesOf T) fun c hc => ?_
  obtain ⟨w, hw, rfl⟩ := (mem_codesOf T c).mp hc
  exact (mem_codesOf S _).mpr ⟨w, hTS hw, rfl⟩

end ThreeSumApsp.Spec

end
end

section

/-!
# The pruned recursion on lists

`Pruned` (Section 2.4.2) restated on increasing lists of codes: `prunedList`.  The two encodings are
two lists of `10^L` numbers, and a vertex `τ₁ ⋯ τ_k` is given by the position `base` at which its
part of the encodings begins, that is, by the code of `τ₁ ⋯ τ_k` times `10^{L-k}`.  The result is
the list of the values in the order of the list passed.

* **Correctness** (`prunedList_spec`, `prunedList_root`): by induction on the length `n = L - k` of
  the strings passed, as in the proof of Lemma 10.  A child returns the array `C_λ` of step (3) by
  the induction hypothesis.  Step (4), which puts the output together from restrictions of the
  `C_λ`, is a function of its own, `gather`, with its own lemma (`gather_spec`): the slice at `z_ij`
  comes from `C_{P_ij}`, and the slice at `z₀` is the sum of all ten `C_λ`.
* **Work** (`prunedWork_le`): `callSizes` follows the recursion of `prunedList` and lists the
  lengths of the lists passed to its calls.  These are the sizes of the sets passed to the calls of
  `Pruned` (`callSizes_spec`), and Lemma 10 bounds their total.  The work of a call is its own plus
  that of the children that are called (`prunedWork_succ`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## The function -/

/-- Step (4) of `Pruned` on lists.  `l` is the list passed to the call, its strings have length
`n + 1`, and `C t` is the list that the child with digit `t` has returned.  The segment of the
output with first digit `t < 9` (the slice at `z_ij`) is the restriction of `C t`, and the segment
with first digit 9 (the slice at `z₀`) is the sum of the restrictions of all ten `C t`. -/
def gather (n : ℕ) (l : List ℕ) (C : ℕ → List ℤ) : List ℤ :=
  (List.range 9).flatMap (fun t => restrictList (childList n t l) (C t) (sliceList n t l))
    ++ sumLists (sliceList n 9 l).length
      ((List.range 10).map fun t => restrictList (childList n t l) (C t) (sliceList n 9 l))

/-- `Pruned` on lists, steps (1) to (4) of Section 2.4.2: `prunedList EA EB n base l` is the call
that is passed the list `l` of codes of strings of length `n`, at the vertex whose part of the
encodings `EA` and `EB` begins at the position `base`.  A child whose list is empty is not called.
-/
def prunedList (EA EB : List ℤ) : ℕ → ℕ → List ℕ → List ℤ
  | 0, base, l => l.map fun _ => EA.getD base 0 * EB.getD base 0
  | n + 1, base, l => gather n l fun t =>
    if childList n t l = [] then [] else prunedList EA EB n (base + t * 10 ^ n) (childList n t l)

/-! ## The ten terms, in the order of their digits -/

/-- The numbers below 10 are the digits of the terms. -/
private theorem range_ten_eq_map :
    List.range 10
      = (List.finRange 10).map fun k => ((termIdx (termEquiv.symm k) : Fin 10) : ℕ) := by
  have hdigit : ∀ k : Fin 10, termIdx (termEquiv.symm k) = k := termEquiv.apply_symm_apply
  simp only [hdigit]
  exact (List.map_coe_finRange_eq_range (n := 10)).symm

/-- All the terms, as a multiset, in the order of their digits. -/
private theorem univ_term_val :
    (Finset.univ : Finset Term).val = ((List.finRange 10).map termEquiv.symm : List Term) := by
  rw [← Finset.map_univ_equiv termEquiv.symm, Finset.map_val]
  rfl

/-- A sum over the terms is a sum over the digits. -/
private theorem sum_term_eq (f : ℕ → ℤ) :
    ∑ lam : Term, f (termIdx lam) = ((List.range 10).map f).sum := by
  rw [List.sum_map_range, ← Fin.sum_univ_eq_sum_range]
  exact termEquiv.sum_comp fun k : Fin 10 => f k

/-- A concatenation over the digits, as a multiset, is a union over the terms. -/
private theorem flatMap_term_eq {α : Type} (F : ℕ → List α) :
    (((List.range 10).flatMap F : List α) : Multiset α)
      = (Finset.univ : Finset Term).val.bind fun lam => (F (termIdx lam) : Multiset α) := by
  rw [range_ten_eq_map, univ_term_val, Multiset.coe_bind, List.flatMap_map, List.flatMap_map]

/-- A digit below 9 is the digit of a term `P_ij` and of the output variable `z_ij`. -/
private theorem exists_P_of_lt_nine {t : ℕ} (h : t < 9) :
    ∃ i j, termOfNat t = .P i j ∧ ((outIdx (.z i j) : Fin 10) : ℕ) = t := by
  have hdigit := termIdx_termOfNat (t := t) (by omega)
  rcases hlam : termOfNat t with ⟨i, j⟩ | _ <;> rw [hlam] at hdigit
  · -- `P_ij` and `z_ij` have the same digit, by definition.
    exact ⟨i, j, rfl, hdigit⟩
  · rw [termIdx_P0] at hdigit
    omega

/-- `codesOf_childSet` read by digits: the list passed to the child with digit `t` is the list of
the set `S_λ` of the term `λ` with that digit. -/
private theorem childList_codesOf {n t : ℕ} (ht : t < 10) (S : Finset (OutStr (n + 1))) :
    childList n t (codesOf S) = codesOf (childSet S (termOfNat t)) := by
  rw [codesOf_childSet, termIdx_termOfNat ht]

/-! ## Step (4): the output from the arrays of the children -/

/-- A function applied along the list of a set, slice by slice: first the slices at the nine `z_ij`,
then the slice at `z₀`. -/
private theorem map_codesOf_succ {n : ℕ} (S : Finset (OutStr (n + 1))) (F : ℕ → ℤ) :
    (codesOf S).map F
      = (List.range 9).flatMap
          (fun z => (sliceList n z (codesOf S)).map fun c => F (z * 10 ^ n + c))
        ++ (sliceList n 9 (codesOf S)).map fun c => F (9 * 10 ^ n + c) := by
  conv_lhs => rw [← flatMap_sliceList S, List.map_flatMap, List.range_succ, List.flatMap_append,
    List.flatMap_singleton]
  simp only [List.map_map, Function.comp_def]

/-- The restriction of the array of the child with digit `t` to a slice contained in its set. -/
private theorem restrictList_child {n : ℕ} (S : Finset (OutStr (n + 1))) (g : Term → OutStr n → ℤ)
    {C : ℕ → List ℤ} (hC : ∀ t < 10, C t = (codesOf (childSet S (termOfNat t))).map fun c =>
      g (termOfNat t) (decodeO n c))
    {t : ℕ} (ht : t < 10) {z : OutVar} (hz : sliceSet S z ⊆ childSet S (termOfNat t)) :
    restrictList (childList n t (codesOf S)) (C t) (sliceList n (outIdx z) (codesOf S))
      = (sliceList n (outIdx z) (codesOf S)).map fun c => g (termOfNat t) (decodeO n c) := by
  rw [hC t ht, ← codesOf_sliceSet, childList_codesOf ht, restrictList_spec _ _ hz]

/-- What step (4) returns.  If the child with digit `t` has returned the list `C t` of the array
`g λ` on `S_λ`, then `gather` returns the list, on `S`, of any array `F` with
`F[z_ij w'] = g P_ij [w']` and `F[z₀ w'] = ∑_λ g λ [w']` for the strings of `S`. -/
theorem gather_spec {n : ℕ} (S : Finset (OutStr (n + 1))) (g : Term → OutStr n → ℤ)
    {C : ℕ → List ℤ} (hC : ∀ t < 10, C t = (codesOf (childSet S (termOfNat t))).map fun c =>
      g (termOfNat t) (decodeO n c))
    (F : OutStr (n + 1) → ℤ)
    (hF : ∀ i j, ∀ w' ∈ sliceSet S (.z i j), F (Fin.cons (.z i j) w') = g (.P i j) w')
    (hF₀ : ∀ w' ∈ sliceSet S .z0, F (Fin.cons .z0 w') = ∑ lam, g lam w') :
    gather n (codesOf S) C = (codesOf S).map fun c => F (decodeO (n + 1) c) := by
  rw [gather, map_codesOf_succ]
  refine congrArg₂ (· ++ ·) (List.flatMap_congr fun t ht => ?_) ?_
  · -- The slice at `z_ij` is the restriction of `C_{P_ij}`.
    obtain ⟨i, j, hlam, rfl⟩ := exists_P_of_lt_nine (List.mem_range.mp ht)
    have hsub : sliceSet S (.z i j) ⊆ childSet S (termOfNat (outIdx (.z i j) : Fin 10)) :=
      hlam ▸ sliceSet_subset_childSet S ((Term.contributes_z_iff _ i j).mpr rfl)
    rw [restrictList_child S g hC (Fin.isLt _) hsub, ← codesOf_sliceSet]
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨w', hw', rfl⟩ := (mem_codesOf _ c).mp hc
    rw [decodeO_cons, hF i j w' hw', decodeO_codeO, hlam]
  · -- The slice at `z₀` is the sum of the restrictions of all the `C_λ`.
    have hpick : ∀ t ∈ List.range 10,
        restrictList (childList n t (codesOf S)) (C t) (sliceList n 9 (codesOf S))
          = (sliceList n 9 (codesOf S)).map fun c => g (termOfNat t) (decodeO n c) := fun t ht =>
      restrictList_child S g hC (List.mem_range.mp ht) (z := .z0)
        (sliceSet_subset_childSet S (Term.contributes_z0 _))
    rw [List.map_congr_left hpick, sumLists_map, ← outIdx_z0, ← codesOf_sliceSet]
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨w', hw', rfl⟩ := (mem_codesOf _ c).mp hc
    rw [decodeO_cons, hF₀ w' hw', decodeO_codeO, ← sum_term_eq fun t => g (termOfNat t) w']
    simp only [termOfNat_termIdx]

/-! ## Correctness -/

/-- The part of an encoding below the child with digit `t` begins `t · 10^n` places further on. -/
private theorem getD_sliceAt {E : List ℤ} {n base t : ℕ} (ht : t < 10) {enc : Leaf (n + 1) → ℤ}
    (h : ∀ τ, E.getD (base + codeT τ) 0 = enc τ) (τ : Leaf n) :
    E.getD (base + t * 10 ^ n + codeT τ) 0 = sliceAt enc (termOfNat t) τ := by
  rw [sliceAt, ← h, codeT_cons, termIdx_termOfNat ht, Nat.add_assoc]

/-- `prunedList` computes `Pruned`, at any vertex: if the parts of `EA` and `EB` that begin at the
position `base` hold the encodings `encA` and `encB` below the vertex, then on the list of a set `S`
it returns the values of `Pruned(S)` in the order of the list. -/
theorem prunedList_spec (EA EB : List ℤ) {n : ℕ} (base : ℕ) (encA encB : Leaf n → ℤ)
    (hA : ∀ τ, EA.getD (base + codeT τ) 0 = encA τ) (hB : ∀ τ, EB.getD (base + codeT τ) 0 = encB τ)
    (S : Finset (OutStr n)) :
    prunedList EA EB n base (codesOf S)
      = (codesOf S).map fun c => Pruned n encA encB S (decodeO n c) := by
  induction n generalizing base with
  | zero =>
    -- Step (1): at a leaf, the product of the two encoded numbers.  The code of the empty string
    -- is 0, so they stand at the position `base`.
    refine List.map_congr_left fun c hc => ?_
    obtain ⟨w, hw, rfl⟩ := (mem_codesOf S c).mp hc
    have hA₀ : EA.getD base 0 = encA Fin.elim0 := hA Fin.elim0
    have hB₀ : EB.getD base 0 = encB Fin.elim0 := hB Fin.elim0
    rw [decodeO_codeO, hA₀, hB₀]
    exact (if_pos hw).symm
  | succ n ih =>
    -- Step (3): the child with digit `t` returns the array `C_λ`, or is not called.
    have hC : ∀ t < 10, (if childList n t (codesOf S) = [] then []
          else prunedList EA EB n (base + t * 10 ^ n) (childList n t (codesOf S)))
        = (codesOf (childSet S (termOfNat t))).map fun c =>
          Pruned.childResult encA encB S (termOfNat t) (decodeO n c) := by
      intro t ht
      rw [childList_codesOf ht]
      split_ifs with hnil
      · rw [hnil, List.map_nil]
      · have hne : (childSet S (termOfNat t)).Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr fun he => hnil ((codesOf_eq_nil _).mpr he)
        rw [ih _ _ _ (getD_sliceAt ht hA) (getD_sliceAt ht hB), Pruned.childResult, if_pos hne]
    -- Step (4): the entry of `Pruned` at `z_ij w'` is `C_{P_ij}[w']`, and at `z₀ w'` it is
    -- `∑_λ C_λ[w']`.
    refine gather_spec S _ hC _ (fun i j w' hw' => ?_) fun w' hw' => ?_
    all_goals
      rw [Pruned_succ, restrictTo, if_pos ((mem_sliceSet _ _ _).mp hw')]
      rfl

/-- `prunedList` at the root: with the lists of the two full encodings and `base = 0`. -/
theorem prunedList_root {L : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L)) :
    prunedList (arrT encA) (arrT encB) L 0 (codesOf U)
      = (codesOf U).map fun c => Pruned L encA encB U (decodeO L c) :=
  prunedList_spec _ _ 0 encA encB (fun τ => by rw [Nat.zero_add, getD_arrT])
    (fun τ => by rw [Nat.zero_add, getD_arrT]) U

/-! ## The calls and their work -/

/-- The lengths of the lists passed to all the calls that `prunedList` makes, this one included: the
same recursion as `prunedList`, with the same test for an empty list. -/
def callSizes : ℕ → List ℕ → List ℕ
  | 0, l => [l.length]
  | n + 1, l =>
    l.length :: (List.range 10).flatMap fun t =>
      if childList n t l = [] then [] else callSizes n (childList n t l)

/-- The lengths that `callSizes` lists are the sizes of the sets passed to the calls of `Pruned`. -/
theorem callSizes_spec {n : ℕ} (encA encB : Leaf n → ℤ) (S : Finset (OutStr n)) :
    (callSizes n (codesOf S) : Multiset ℕ)
      = (Pruned.calls n encA encB S).map fun c => c.passed.2.card := by
  induction n with
  | zero =>
    simp only [callSizes, Pruned.calls, Pruned.run, length_codesOf]
    rfl
  | succ n ih =>
    rw [callSizes, Pruned.calls_succ, Multiset.map_cons, ← Multiset.cons_coe, length_codesOf,
      flatMap_term_eq, Multiset.map_bind]
    refine congrArg (Multiset.cons _) (Multiset.bind_congr fun lam _ => ?_)
    rw [← codesOf_childSet, Multiset.map_map, Pruned.childCalls]
    -- Seen from the parent, a call of the child `λ` has `λ` before its vertex, and the same set.
    by_cases hne : (childSet S lam).Nonempty
    · rw [if_neg (mt (codesOf_eq_nil _).mp hne.ne_empty), if_pos hne, ih]
      rfl
    · rw [if_pos ((codesOf_eq_nil _).mpr (Finset.not_nonempty_iff_eq_empty.mp hne)), if_neg hne]
      rfl

/-- The total length of the lists passed is the total size of Lemma 10. -/
private theorem sum_callSizes {L : ℕ} (encA encB : Leaf L → ℤ) (U : Finset (OutStr L)) :
    (callSizes L (codesOf U)).sum = Pruned.totalSize encA encB U := by
  rw [Pruned.totalSize, ← callSizes_spec encA encB U, Multiset.sum_coe]

/-- The work of all the calls of `prunedList`, if a call that receives a list of length `s` does
`s + 1` units of work (Section 2.4.4: "each of its steps handles each string of S a constant number
of times"; here a string is one number). -/
def prunedWork (n : ℕ) (l : List ℕ) : ℕ := ((callSizes n l).map fun s => s + 1).sum

/-- The work of a call and of its children. -/
theorem prunedWork_succ (n : ℕ) (l : List ℕ) :
    prunedWork (n + 1) l = (l.length + 1) + ((List.range 10).map fun t =>
      if childList n t l = [] then 0 else prunedWork n (childList n t l)).sum := by
  rw [prunedWork, callSizes, List.map_cons, List.sum_cons, List.map_flatMap, List.flatMap_def,
    List.sum_flatten, List.map_map]
  congr 2
  refine List.map_congr_left fun t _ => ?_
  rw [Function.comp_apply]
  split_ifs <;> rfl

/-- Every call receives a nonempty list, if the first one does. -/
private theorem callSizes_pos : ∀ (n : ℕ) (l : List ℕ), l ≠ [] → ∀ s ∈ callSizes n l, 1 ≤ s
  | 0, l, hl, s, hs => by
    obtain rfl : s = l.length := by simpa [callSizes] using hs
    exact List.length_pos_iff.mpr hl
  | n + 1, l, hl, s, hs => by
    rw [callSizes, List.mem_cons, List.mem_flatMap] at hs
    rcases hs with rfl | ⟨t, -, hs⟩
    · exact List.length_pos_iff.mpr hl
    · split_ifs at hs with hnil
      · exact absurd hs List.not_mem_nil
      · exact callSizes_pos n _ hnil s hs

/-- Section 2.4.4: "By Lemma 10, the total number of operations per leaf of Leaves(W_T) is thus
O(L²)"; with one number for each string it is `O(L)`: the work of `Pruned(U)` is at most
`2 (L + 1) |Leaves(U)|`. -/
theorem prunedWork_le {L : ℕ} (U : Finset (OutStr L)) (hU : U.Nonempty) :
    prunedWork L (codesOf U) ≤ 2 * ((L + 1) * (Leaves U).card) := by
  -- The work is the total length of the lists plus the number of calls, and no list is empty.
  have hwork : prunedWork L (codesOf U)
      = (callSizes L (codesOf U)).sum + (callSizes L (codesOf U)).length := by
    simp [prunedWork, List.sum_map_add]
  have hcalls := List.length_le_sum_of_one_le _
    (callSizes_pos L (codesOf U) (mt (codesOf_eq_nil U).mp hU.ne_empty))
  -- Lemma 10, with any two arrays on the leaves: the calls do not depend on the numbers.
  have hsize := Lemma10.total_size (fun _ => 0) (fun _ => 0) U
  rw [← sum_callSizes] at hsize
  omega

end ThreeSumApsp.Spec

end
end

section

/-!
# Theorem 5 in the light language: the map

One file that fixes everything on which two routines have to agree, besides the sizes and the places
of the arrays: the numbers of the procedures, and for every procedure its arguments, what it needs,
what it leaves behind, which cells it may change, and the shape of its running time. A routine is
proved against its own entry; a caller assumes the entries of the routines it calls. So the proof of
a routine does not depend on the proofs of the routines that it calls.

* Routines never contain an address.  They receive scalars and base addresses as arguments.  Only
  the two main routines (Theorem 5 here, the data structure of Section 4) know the places.
* The stages up to the encodings of all bands are shared with Section 4: procedure pShared fills the
  shared block, which starts at an address b0 above the input and the output of the program that
  calls it (the free pointer).
* An entry XSpec lim P c says: in the program P, within the limits lim, procedure number pX does its
  job within c times the shape of its running time (Meets).  The theorem on a routine proves its
  entry for every c from the constant of the routine on, so a caller can assume several entries at
  one constant.
* The entries of encStep, encodeBands, countSort, copy, runTiles and report stand with these
  routines.
* Strings are numbers: a string over an alphabet of b symbols is its code in base b, level 1 most
  significant (namespace Spec).
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-! ## Vocabulary -/

/-- The cells from a on hold a list of bits, as 1 and 0. -/
def SegB (μ : ℕ → ℤ) (a : ℕ) (l : List Bool) : Prop :=
  Seg μ a (l.map fun b : Bool => if b then (1 : ℤ) else 0)

/-- A cell of a segment of bits. -/
theorem SegB.get {μ : ℕ → ℤ} {a : ℕ} {l : List Bool} (h : SegB μ a l) {q : ℕ} (hq : q < l.length) :
    μ (a + q) = if l.getD q false then 1 else 0 :=
  (Seg.getD h (by rwa [List.length_map]) 0).trans (List.getD_map_of_lt _ hq false 0)

/-! ## The numbers of the procedures

Number 0 is empty.  1 to 25: the shared routines and those of Theorem 5.  26 to 28: the test of the
regime, the brute force, and the solver for all instances.  29 to 39 are not used.  From 40 on:
Section 4. -/

/-- The number of shared. -/
def pShared : ℕ := 1
/-- The number of pow. -/
def pPow : ℕ := 2
/-- The number of binom. -/
def pBinom : ℕ := 3
/-- The number of sqrt. -/
def pSqrt : ℕ := 4
/-- The number of subsets. -/
def pSubsets : ℕ := 5
/-- The number of counters. -/
def pCounters : ℕ := 6
/-- The number of digits. -/
def pDigits : ℕ := 7
/-- The number of coef. -/
def pCoef : ℕ := 8
/-- The number of bandArray. -/
def pBandArray : ℕ := 9
/-- The number of encStep. -/
def pEncStep : ℕ := 10
/-- The number of encode. -/
def pEncode : ℕ := 11
/-- The number of encodeBands. -/
def pEncodeBands : ℕ := 12
/-- The number of wanted. -/
def pWanted : ℕ := 13
/-- The number of countSort. -/
def pCountSort : ℕ := 14
/-- The number of sortWanted. -/
def pSortWanted : ℕ := 15
/-- The number of segBounds. -/
def pSegBounds : ℕ := 16
/-- The number of union. -/
def pUnion : ℕ := 17
/-- The number of pick. -/
def pPick : ℕ := 18
/-- The number of pruned. -/
def pPruned : ℕ := 19
/-- The number of runTiles. -/
def pRunTiles : ℕ := 20
/-- The number of report. -/
def pReport : ℕ := 21
/-- The number of fill. -/
def pFill : ℕ := 22
/-- The number of copy. -/
def pCopy : ℕ := 23
/-- The number of gather. -/
def pGather : ℕ := 24
/-- The number of the solver of Theorem 5. -/
def pThm5 : ℕ := 25
/-- The number of the test of the regime. -/
def pRegime : ℕ := 26
/-- The number of the brute force. -/
def pThinBrute : ℕ := 27
/-- The number of the solver for all instances. -/
def pThin : ℕ := 28

/-! ## The entries of the shared routines -/

section Entries

variable (lim : Limits) (P : Program) (c : ℕ)

/-- pow(b, n, dst): writes b^0, …, b^n to dst. -/
def PowSpec : Prop :=
  ∀ (b n dst : ℕ) (μ : ℕ → ℤ),
    1 ≤ dst → dst + (n + 1) ≤ lim.space → 1 ≤ b →
    ((b ^ (n + 1) : ℕ) : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth → Meets lim P pPow d [b, n, dst] μ (c * (n + 1)) fun _ μ' =>
      Seg μ' dst (powList b (n + 1)) ∧ SameOutside μ μ' dst (n + 1)

/-- binom(L, m, pas): returns binom(L, m), by Pascal's triangle in the L + 2 cells from pas. -/
def BinomSpec : Prop :=
  ∀ (L m pas : ℕ) (μ : ℕ → ℤ),
    pas + (L + 2) ≤ lim.space → m ≤ L → ((2 ^ L : ℕ) : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth → Meets lim P pBinom d [L, m, pas] μ (c * (L + 1) ^ 2) fun r μ' =>
      r = (L.choose m : ℕ) ∧ SameOutside μ μ' pas (L + 2)

/-- sqrt(K): returns ⌊√K⌋, by counting up.  Changes no cell. -/
def SqrtSpec : Prop :=
  ∀ (K : ℕ) (μ : ℕ → ℤ),
    ((4 * K + 4 : ℕ) : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth → Meets lim P pSqrt d [K] μ (c * (Nat.sqrt K + 1)) fun r μ' =>
      r = (Nat.sqrt K : ℕ) ∧ μ' = μ

/-- subsets(L, m, KK, mask): writes the first KK subsets of size m of the L levels, as rows of L
bits, in the order of Spec.unrank. -/
def SubsetsSpec : Prop :=
  ∀ (L m KK mask : ℕ) (μ : ℕ → ℤ),
    mask + KK * L ≤ lim.space → m ≤ L → KK ≤ L.choose m →
    ((KK + L : ℕ) : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth →
    Meets lim P pSubsets d [L, m, KK, mask] μ (c * ((KK + 1) * (L + 1))) fun _ μ' =>
      (∀ s < KK, SegB μ' (mask + s * L) (Spec.unrank L m s)) ∧ SameOutside μ μ' mask (KK * L)

/-- counters(N, K0, N0, band): for every row I < N writes its band I / (K0 N0) to band + I and its
block I / N0 % K0 to band + N + I, by counting. -/
def CountersSpec : Prop :=
  ∀ (N K0 N0 band : ℕ) (μ : ℕ → ℤ),
    band + 2 * N ≤ lim.space → 0 < K0 → 0 < N0 →
    ((K0 + N0 : ℕ) : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth → Meets lim P pCounters d [N, K0, N0, band] μ (c * (N + 1)) fun _ μ' =>
      (∀ I < N, μ' (band + I) = (I / (K0 * N0) : ℕ) ∧ μ' (band + N + I) = (I / N0 % K0 : ℕ))
      ∧ SameOutside μ μ' band (2 * N)

/-- digits(n, b, len, dst): for every x < n writes the len digits of x % b^len in base b, most
significant first, to dst + x len, by an odometer. -/
def DigitsSpec : Prop :=
  ∀ (n b len dst : ℕ) (μ : ℕ → ℤ),
    dst + n * len ≤ lim.space → 2 ≤ b → (b : ℤ) ≤ lim.word →
    (n : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth →
    Meets lim P pDigits d [n, b, len, dst] μ (c * ((n + 1) * (len + 1))) fun _ μ' =>
      (∀ x < n, SegN μ' (dst + x * len) (ThreeSumApsp.digitList b len (x % b ^ len)))
      ∧ SameOutside μ μ' dst (n * len)

/-- coef(phi): writes the 70 coefficients φ_λ(s) to phi and the 70 coefficients ψ_λ(t) to phi + 70.
-/
def CoefSpec : Prop :=
  ∀ (phi : ℕ) (μ : ℕ → ℤ),
    phi + 140 ≤ lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P pCoef d [phi] μ c fun _ μ' =>
      Seg μ' phi Spec.phiFlat ∧ Seg μ' (phi + 70) Spec.psiFlat
      ∧ SameOutside μ μ' phi 140

/-- What bandArray reads, apart from the matrix: the table of subsets and the two tables of digits,
all below the array it writes. -/
structure BandTables (p : Par) (μ : ℕ → ℤ) (mask dig3 dig4 arr : ℕ) : Prop where
  hmask : ∀ s < p.KK, SegB μ (mask + s * p.L) (Spec.unrank p.L p.m s)
  hdig3 : ∀ I < p.N, SegN μ (dig3 + I * p.Lo) (ThreeSumApsp.digitList 3 p.Lo (I % p.N0))
  hdig4 : ∀ x < p.D, SegN μ (dig4 + x * p.m) (ThreeSumApsp.digitList 4 p.m x)
  mask_le : mask + p.KK * p.L ≤ arr
  dig3_le : dig3 + p.N * p.Lo ≤ arr
  dig4_le : dig4 + p.D * p.m ≤ arr

/-- The shape of the running time of bandArray: clear 7^L cells, then one entry in O(L) steps for
each subset of the table, each row of a block and each column. -/
def bandArrayShape (p : Par) : ℕ := p.S7 + (p.KK * p.N0 * p.D + 1) * (p.L + 1)

/-- bandArray(L, m, N, D, K0, N0, S7, β, side, aA, sI, sK, mask, dig3, dig4, arr), for the left
side: side = 0, aA the address of X, sI = D, sK = 1 (sI and sK are the strides of the index I of the
band and of the inner index k: the entry is at aA + I sI + k sK).  Writes the input array of the row
band β (Section 2.3.4), in the order of the codes, to arr. -/
def BandArrayLSpec : Prop :=
  ∀ (p : Par) (hmL : p.m ≤ p.L) (β aX mask dig3 dig4 arr : ℕ) (μ : ℕ → ℤ)
    (X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ),
    arr + p.S7 ≤ lim.space → MatAt μ aX X → aX + p.N * p.D ≤ arr →
    BandTables p μ mask dig3 dig4 arr → β < p.nB →
    ∀ d, d ≤ lim.depth → Meets lim P pBandArray d
      [p.L, p.m, p.N, p.D, p.K0, p.N0, p.S7, β, 0, aX, p.D, 1, mask, dig3, dig4, arr] μ
      (c * bandArrayShape p) fun _ μ' =>
      Seg μ' arr (Spec.arrL (bandArrayL (Spec.stdLayout hmL) X β)) ∧ SameOutside μ μ' arr p.S7

/-- The same procedure for the right side: side = 1, aA the address of Y, sI = 1, sK = N. Writes the
input array of the column band β. -/
def BandArrayRSpec : Prop :=
  ∀ (p : Par) (hmL : p.m ≤ p.L) (β aY mask dig3 dig4 arr : ℕ) (μ : ℕ → ℤ)
    (Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ),
    arr + p.S7 ≤ lim.space → MatAt μ aY Y → aY + p.D * p.N ≤ arr →
    BandTables p μ mask dig3 dig4 arr → β < p.nB →
    ∀ d, d ≤ lim.depth → Meets lim P pBandArray d
      [p.L, p.m, p.N, p.D, p.K0, p.N0, p.S7, β, 1, aY, 1, p.N, mask, dig3, dig4, arr] μ
      (c * bandArrayShape p) fun _ μ' =>
      Seg μ' arr (Spec.arrR (bandArrayR (Spec.stdLayout hmL) Y β)) ∧ SameOutside μ μ' arr p.S7

/-- Where encode finds its tables and its areas: the tables lie below dst, the 10^n cells of dst
below src, the 7^n cells of src below scr, and scr has 7^n cells. -/
structure EncodePlaces (n Lmax src dst scr tab p7 p10 : ℕ) (μ : ℕ → ℤ) : Prop where
  n_le : n ≤ Lmax
  hp7 : Seg μ p7 (powList 7 (Lmax + 1))
  hp10 : Seg μ p10 (powList 10 (Lmax + 1))
  tab_le : tab + 70 ≤ dst
  p7_le : p7 + (Lmax + 1) ≤ dst
  p10_le : p10 + (Lmax + 1) ≤ dst
  dst_le : dst + 10 ^ n ≤ src
  src_le : src + 7 ^ n ≤ scr
  scr_le : scr + 7 ^ n ≤ lim.space

/-- encode(n, src, dst, scr, tab, p7, p10), the procedure of Section 2.4.1, recursive as
printed, with the coefficients φ: from the array a at src it computes the encoding of a at dst. -/
def EncodeLSpec : Prop :=
  ∀ (n Lmax src dst scr tab p7 p10 : ℕ) (μ : ℕ → ℤ) (a : LeftStr n → ℤ) (V : ℤ),
    EncodePlaces lim n Lmax src dst scr tab p7 p10 μ →
    Seg μ tab Spec.phiFlat → Seg μ src (Spec.arrL a) → (∀ u, |a u| ≤ V) →
    7 ^ (n + 1) * V ≤ lim.word →
    ∀ d, d + (n + 1) ≤ lim.depth →
    Meets lim P pEncode d [n, src, dst, scr, tab, p7, p10] μ (c * 10 ^ n) fun _ μ' =>
      Seg μ' dst (Spec.arrT (encodingL a)) ∧ SameOutside2 μ μ' dst (10 ^ n) scr (7 ^ n)

/-- The same procedure with the coefficients ψ. -/
def EncodeRSpec : Prop :=
  ∀ (n Lmax src dst scr tab p7 p10 : ℕ) (μ : ℕ → ℤ) (b : RightStr n → ℤ) (V : ℤ),
    EncodePlaces lim n Lmax src dst scr tab p7 p10 μ →
    Seg μ tab Spec.psiFlat → Seg μ src (Spec.arrR b) → (∀ v, |b v| ≤ V) →
    7 ^ (n + 1) * V ≤ lim.word →
    ∀ d, d + (n + 1) ≤ lim.depth →
    Meets lim P pEncode d [n, src, dst, scr, tab, p7, p10] μ (c * 10 ^ n) fun _ μ' =>
      Seg μ' dst (Spec.arrT (encodingR b)) ∧ SameOutside2 μ μ' dst (10 ^ n) scr (7 ^ n)

/-! ## The shared stage -/

/-- The tables of the powers of 3, 4, 7 and 10 in the shared block. -/
structure PowTables (p : Par) (b0 : ℕ) (μ : ℕ → ℤ) : Prop where
  p3 : Seg μ (p.aP3 b0) (powList 3 (p.L + 1))
  p4 : Seg μ (p.aP4 b0) (powList 4 (p.L + 1))
  p7 : Seg μ (p.aP7 b0) (powList 7 (p.L + 1))
  p10 : Seg μ (p.aP10 b0) (powList 10 (p.L + 1))

/-- The other tables of the shared block: the coefficients, the subsets, the band and the block of
every row, and the digits of the offsets and of the inner indices. -/
structure RowTables (p : Par) (b0 : ℕ) (μ : ℕ → ℤ) : Prop where
  phi : Seg μ (p.aPHI b0) Spec.phiFlat
  psi : Seg μ (p.aPSI b0) Spec.psiFlat
  mask : ∀ s < p.KK, SegB μ (p.aMASK b0 + s * p.L) (Spec.unrank p.L p.m s)
  band : ∀ I < p.N, μ (p.aBAND b0 + I) = (I / (p.K0 * p.N0) : ℕ)
  block : ∀ I < p.N, μ (p.aBLOCK b0 + I) = (I / p.N0 % p.K0 : ℕ)
  dig3 : ∀ I < p.N, SegN μ (p.aDIG3 b0 + I * p.Lo) (ThreeSumApsp.digitList 3 p.Lo (I % p.N0))
  dig4 : ∀ x < p.D, SegN μ (p.aDIG4 b0 + x * p.m) (ThreeSumApsp.digitList 4 p.m x)

/-- The tables of the shared block, all in one memory. -/
structure SharedTables (p : Par) (b0 : ℕ) (μ : ℕ → ℤ) : Prop
  extends PowTables p b0 μ, RowTables p b0 μ

/-- What the shared stage leaves behind: the tables, the directory, and the encodings of all bands.
(Cell 31 of the directory is not used by it.) -/
structure SharedReady (p : Par) (hmL : p.m ≤ p.L) (aX aY b0 : ℕ)
    (X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ)
    (Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ) (μ : ℕ → ℤ) : Prop
  extends SharedTables p b0 μ where
  dir : SegN μ (p.aDIR b0) (dirList p aX aY b0)
  encA : ∀ β < p.nB, Seg μ (p.aENCA b0 + β * p.T)
    (Spec.arrT (encodingL (bandArrayL (Spec.stdLayout hmL) X β)))
  encB : ∀ β < p.nB, Seg μ (p.aENCB b0 + β * p.T)
    (Spec.arrT (encodingR (bandArrayR (Spec.stdLayout hmL) Y β)))

/-- The shape of the running time of the shared stage. -/
def sharedShape (p : Par) : ℕ :=
  (p.L + 1) ^ 2 + (Nat.sqrt p.K + 1) + (p.KK + 1) * (p.L + 1) + (p.N + 1) * (p.Lo + 1)
    + (p.D + 1) * (p.m + 1)
    + p.nB * (p.T + bandArrayShape p)

/-- What the shared stage assumes: the shared block fits in the memory, X and Y stand below it, V
bounds their entries, and the encoded numbers and the powers of ten fit in a word. -/
structure SharedPre (p : Par) (aX aY b0 : ℕ) (X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ)
    (Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ) (V : ℤ) (μ : ℕ → ℤ) : Prop where
  space : p.sharedEnd b0 ≤ lim.space
  matX : MatAt μ aX X
  matY : MatAt μ aY Y
  belowX : aX + p.N * p.D ≤ b0
  belowY : aY + p.D * p.N ≤ b0
  absX : ∀ i j, |X i j| ≤ V
  absY : ∀ i j, |Y i j| ≤ V
  seven : 7 ^ (p.L + 1) * V ≤ lim.word
  ten : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word

/-- shared(L, m, N, D, aX, aY, b0): fills the shared block. -/
def SharedSpec : Prop :=
  ∀ (p : Par) (hmL : p.m ≤ p.L) (aX aY b0 : ℕ) (μ : ℕ → ℤ)
    (X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ)
    (Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ) (V : ℤ),
    SharedPre lim p aX aY b0 X Y V μ →
    ∀ d, d + (p.L + 3) ≤ lim.depth →
    Meets lim P pShared d [p.L, p.m, p.N, p.D, aX, aY, b0] μ (c * sharedShape p) fun _ μ' =>
      SharedReady p hmL aX aY b0 X Y μ' ∧ SameOutside μ μ' b0 (p.sharedEnd b0 - b0)

/-! ## Theorem 5 -/

/-- What wanted reads, apart from the positions: all of it lies below the area it writes. -/
structure WantedTables (p : Par) (μ : ℕ → ℤ) (band dig3 mask tid : ℕ) : Prop where
  hband : ∀ I < p.N, μ (band + I) = (I / (p.K0 * p.N0) : ℕ)
  hblock : ∀ I < p.N, μ (band + p.N + I) = (I / p.N0 % p.K0 : ℕ)
  hdig3 : ∀ I < p.N, SegN μ (dig3 + I * p.Lo) (ThreeSumApsp.digitList 3 p.Lo (I % p.N0))
  hmask : ∀ s < p.KK, SegB μ (mask + s * p.L) (Spec.unrank p.L p.m s)
  band_le : band + 2 * p.N ≤ tid
  dig3_le : dig3 + p.N * p.Lo ≤ tid
  mask_le : mask + p.KK * p.L ≤ tid

/-- What wanted assumes. -/
structure Wanted.WantedPre (p : Par) (w aWI aWJ band dig3 mask tid : ℕ) (I J : ℕ → ℕ)
    (μ : ℕ → ℤ) : Prop where
  hmL : p.m ≤ p.L
  tab : WantedTables p μ band dig3 mask tid
  hI : ∀ i < w, μ (aWI + i) = I i ∧ I i < p.N
  hJ : ∀ i < w, μ (aWJ + i) = J i ∧ J i < p.N
  hpow : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word
  hnB : (((p.nB + 1) * (p.nB + 1) : ℕ) : ℤ) ≤ lim.word
  room : tid + (2 * w + w * p.L) ≤ lim.space := by light_arith
  hWI : aWI + w ≤ tid := by light_arith
  hWJ : aWJ + w ≤ tid := by light_arith

/-- wanted(w, L, Lo, N, K0, nB, aWI, aWJ, band, dig3, mask, tid): "locate the output strings"
(Section 2.4.4). For the i-th wanted position (I, J) it writes the number of its tile to tid + i,
the code of its output string to tid + w + i, and the L digits of that code to tid + 2 w + i L. -/
def WantedSpec : Prop :=
  ∀ (p : Par) (w aWI aWJ band dig3 mask tid : ℕ) (μ : ℕ → ℤ) (I J : ℕ → ℕ),
    Wanted.WantedPre lim p w aWI aWJ band dig3 mask tid I J μ →
    ∀ d, d ≤ lim.depth →
    Meets lim P pWanted d [w, p.L, p.Lo, p.N, p.K0, p.nB, aWI, aWJ, band, dig3, mask, tid] μ
      (c * ((w + 1) * (p.L + 1))) fun _ μ' =>
      (∀ i < w, μ' (tid + i) = (I i / (p.K0 * p.N0) * p.nB + J i / (p.K0 * p.N0) : ℕ)
        ∧ μ' (tid + w + i) = (Spec.outCodeOfPos p.L p.m (I i) (J i) : ℕ)
        ∧ SegN μ' (tid + 2 * w + i * p.L)
          (ThreeSumApsp.digitList 10 p.L (Spec.outCodeOfPos p.L p.m (I i) (J i))))
      ∧ SameOutside μ μ' tid (2 * w + w * p.L)

namespace SortWanted

/-- The arguments of sortWanted. -/
structure Args where
  /-- the number of positions -/
  w : ℕ
  /-- the number of digits of a code -/
  L : ℕ
  /-- the number of tiles -/
  nT : ℕ
  /-- where the numbers of the tiles stand -/
  tid : ℕ
  /-- where the digits of the codes stand -/
  dgt : ℕ
  /-- where the sorted list goes -/
  perm : ℕ

/-- The number of cells from perm on that may change. -/
def Args.room (A : Args) : ℕ := 2 * A.w + (A.nT + 11) + (A.nT + 1)

/-- The number of cells, written out. -/
theorem Args.room_eq (A : Args) : A.room = 2 * A.w + (A.nT + 11) + (A.nT + 1) := rfl

end SortWanted

/-- What sortWanted assumes: t i and x i are the tile and the code of position i, and they stand
before the cells that may change. -/
structure SwPre (μ : ℕ → ℤ) (A : SortWanted.Args) (t x : ℕ → ℕ) : Prop where
  space : A.perm + A.room ≤ lim.space
  tidBefore : A.tid + A.w ≤ A.perm
  dgtBefore : A.dgt + A.w * A.L ≤ A.perm
  tiles : ∀ i < A.w, μ (A.tid + i) = t i
  tileLt : ∀ i < A.w, t i < A.nT
  codes : ∀ i < A.w, SegN μ (A.dgt + i * A.L) (ThreeSumApsp.digitList 10 A.L (x i))
  codeLt : ∀ i < A.w, x i < 10 ^ A.L

/-- sortWanted(w, L, nT, tid, dgt, perm): "sort the sets W_T" (Section 2.4.4), by a radix sort: L
stable counting sorts on the digits of the codes, the last digit first, then one on the numbers of
the tiles. t i and x i are the tile and the code of position i. It writes the sorting permutation to
perm and, for every s ≤ nT, the number of positions in tiles below s to perm + 2 w + nT + 11 + s.
The cells from perm + w to perm + 2 w + nT + 11 are scratch. -/
def SortWantedSpec : Prop :=
  ∀ (A : SortWanted.Args) (μ : ℕ → ℤ) (t x : ℕ → ℕ), SwPre lim μ A t x →
    ∀ d, d + 1 ≤ lim.depth →
    Meets lim P pSortWanted d [A.w, A.L, A.nT, A.tid, A.dgt, A.perm] μ
      (c * ((A.L + 1) * (A.w + 10) + A.nT + 1)) fun _ μ' =>
      (∃ π : List ℕ, π.Perm (List.range A.w) ∧ SegN μ' A.perm π
        ∧ (π.map fun i => t i * 10 ^ A.L + x i).Pairwise (· ≤ ·))
      ∧ (∀ s ≤ A.nT, μ' (A.perm + 2 * A.w + (A.nT + 11) + s)
        = (((List.range A.w).filter fun i => t i < s).length : ℕ))
      ∧ SameOutside μ μ' A.perm A.room

/-- fill(dst, n, x): dst[i] := x for i < n. -/
def FillSpec : Prop :=
  ∀ (dst n : ℕ) (x : ℤ) (μ : ℕ → ℤ),
    dst + n ≤ lim.space → n < lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P pFill d [dst, n, x] μ (c * (n + 1)) fun _ μ' =>
      Seg μ' dst (List.replicate n x) ∧ SameOutside μ μ' dst n

/-- The number of codes of an increasing list whose first digit (of n + 1) is below z. -/
def segStart (n : ℕ) (codes : List ℕ) (z : ℕ) : ℕ :=
  ((List.range z).map fun t => (Spec.sliceList n t codes).length).sum

/-- segBounds(l, len, pw, bnd), with pw = 10^n: one pass over an increasing list of codes of n + 1
digits. For z ≤ 10 it writes the number of codes with first digit below z to bnd + z, and it writes
the codes without their first digits to the len cells from bnd + 11. So the slice at z (Section
2.4.2), Spec.sliceList n z codes, is the segment that starts at bnd + 11 + segStart n codes z. -/
def SegBoundsSpec : Prop :=
  ∀ (n l bnd : ℕ) (codes : List ℕ) (μ : ℕ → ℤ),
    SegN μ l codes → codes.Pairwise (· < ·) → (∀ x ∈ codes, x < 10 ^ (n + 1)) →
    l + codes.length ≤ bnd → bnd + (11 + codes.length) ≤ lim.space →
    ((10 ^ (n + 2) : ℕ) : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth → Meets lim P pSegBounds d [l, codes.length, (10 ^ n : ℕ), bnd] μ
      (c * (codes.length + 11)) fun _ μ' =>
      (∀ z ≤ 10, μ' (bnd + z) = segStart n codes z)
      ∧ (∀ z < 10, SegN μ' (bnd + 11 + segStart n codes z) (Spec.sliceList n z codes))
      ∧ SameOutside μ μ' bnd (11 + codes.length)

/-- union(pa, na, pb, nb, pc): writes the merge of two lists, a number that heads both being taken
once, to pc, and returns its length. -/
def UnionSpec : Prop :=
  ∀ (pa pb pc : ℕ) (la lb : List ℕ) (μ : ℕ → ℤ),
    SegN μ pa la → SegN μ pb lb → pa + la.length ≤ pc → pb + lb.length ≤ pc →
    pc + (la.length + lb.length) ≤ lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P pUnion d [pa, la.length, pb, lb.length, pc] μ
      (c * (la.length + lb.length + 1)) fun r μ' =>
      r = ((Spec.mergeUnion la lb).length : ℕ) ∧ SegN μ' pc (Spec.mergeUnion la lb)
      ∧ SameOutside μ μ' pc (la.length + lb.length)

/-- The arguments of pick but for the mode, with the data behind them: the list small stands at
pSub, the list big at pU, the list values at pVal, and pDst is the destination. -/
structure PickArgs : Type where
  (pSub pU pVal pDst : ℕ)
  (small big : List ℕ) (values : List ℤ)

/-- The values of the arguments of pick. -/
abbrev PickArgs.vals (x : PickArgs) (add : ℕ) : List ℤ :=
  [x.pSub, x.small.length, x.pU, x.big.length, x.pVal, x.pDst, add]

/-- What pick assumes: big is an increasing list, values has a value for each of its numbers, and
small is an increasing list of numbers of big; all of it lies above the cells that pick writes. -/
structure PickPre (μ : ℕ → ℤ) (x : PickArgs) : Prop where
  small : SegN μ x.pSub x.small
  big : SegN μ x.pU x.big
  values : Seg μ x.pVal x.values
  len : x.values.length = x.big.length
  big_sorted : x.big.Pairwise (· < ·)
  small_sorted : x.small.Pairwise (· < ·)
  sub : ∀ c ∈ x.small, c ∈ x.big
  dst_sub : x.pDst + x.small.length ≤ x.pSub := by light_arith
  dst_big : x.pDst + x.small.length ≤ x.pU := by light_arith
  dst_val : x.pDst + x.small.length ≤ x.pVal := by light_arith
  sub_le : x.pSub + x.small.length ≤ lim.space := by light_arith
  big_le : x.pU + x.big.length ≤ lim.space := by light_arith
  val_le : x.pVal + x.big.length ≤ lim.space := by light_arith

/-- pick(pSub, nSub, pU, nU, pVal, pDst, 0): restriction of an array on a set to a subset (step (4)
of Pruned), in one walk through both lists: writes the values of the numbers of small to pDst. -/
def PickSetSpec : Prop :=
  ∀ (x : PickArgs) (μ : ℕ → ℤ), PickPre lim μ x →
    ∀ d, d ≤ lim.depth →
    Meets lim P pPick d (x.vals 0) μ (c * (x.small.length + x.big.length + 1)) fun _ μ' =>
      Seg μ' x.pDst (Spec.restrictList x.big x.values x.small) ∧
        SameOutside μ μ' x.pDst x.small.length

/-- pick(pSub, nSub, pU, nU, pVal, pDst, 1): the same, but the values are added to the cells from
pDst on, which hold the list acc. -/
def PickAddSpec : Prop :=
  ∀ (x : PickArgs) (acc : List ℤ) (μ : ℕ → ℤ), PickPre lim μ x → Seg μ x.pDst acc →
    acc.length = x.small.length →
    (∀ y ∈ List.zipWith (· + ·) acc (Spec.restrictList x.big x.values x.small), |y| ≤ lim.word) →
    ∀ d, d ≤ lim.depth →
    Meets lim P pPick d (x.vals 1) μ (c * (x.small.length + x.big.length + 1)) fun _ μ' =>
      Seg μ' x.pDst (List.zipWith (· + ·) acc (Spec.restrictList x.big x.values x.small))
      ∧ SameOutside μ μ' x.pDst x.small.length

/-- The arguments of pruned but for the number n of levels that are left, with the data behind them.
The two encodings are the lists EA at aEA and EB at aEB, and the parts of them below the current
vertex begin at the position base.  The list codes stands at l, the values are written to out, the
stack begins at sp, and the powers of ten up to 10^Lmax stand at p10.  A and B bound the numbers in
the two encodings. -/
structure PrunedArgs : Type where
  (aEA aEB base l out sp p10 : ℕ)
  (Lmax : ℕ) (EA EB : List ℤ) (codes : List ℕ) (A B : ℤ)

/-- The values of the arguments of pruned. -/
abbrev PrunedArgs.vals (x : PrunedArgs) (n : ℕ) : List ℤ :=
  [n, (x.aEA + x.base : ℕ), (x.aEB + x.base : ℕ), x.l, x.codes.length, x.out, x.sp, x.p10]

/-- What a call of pruned with n levels left assumes.  The list codes is an increasing list of
output strings, as numbers below 10^n.  The two encodings and the powers of ten lie below that list;
then come the cells of out, one for each code; then, from sp on, the stack, n frames of 3 len + 11
cells.  Sums of 10^n products of a number of EA and a number of EB fit in a word. -/
structure PrunedPre (μ : ℕ → ℤ) (n : ℕ) (x : PrunedArgs) : Prop where
  powers : Seg μ x.p10 (powList 10 (x.Lmax + 1))
  encA : Seg μ x.aEA x.EA
  encB : Seg μ x.aEB x.EB
  list : SegN μ x.l x.codes
  sorted : x.codes.Pairwise (· < ·)
  lt : ∀ c ∈ x.codes, c < 10 ^ n
  boundA : AbsLe x.EA x.A
  boundB : AbsLe x.EB x.B
  word : 10 ^ n * (x.A * x.B) ≤ lim.word
  pow : ((10 ^ (n + 1) : ℕ) : ℤ) ≤ lim.word
  levels : n ≤ x.Lmax := by light_arith
  partA : x.base + 10 ^ n ≤ x.EA.length := by light_arith
  partB : x.base + 10 ^ n ≤ x.EB.length := by light_arith
  belowPowers : x.p10 + (x.Lmax + 1) ≤ x.l := by light_arith
  belowA : x.aEA + x.EA.length ≤ x.l := by light_arith
  belowB : x.aEB + x.EB.length ≤ x.l := by light_arith
  belowOut : x.l + x.codes.length ≤ x.out := by light_arith
  belowStack : x.out + x.codes.length ≤ x.sp := by light_arith
  space : x.sp + n * (3 * x.codes.length + 11) ≤ lim.space := by light_arith

/-- pruned(n, ea, eb, l, len, out, sp, p10), the procedure Pruned of Section 2.4.2, recursive as
printed, on increasing lists of codes: a slice is a segment and a union of slices is a merge
(Section 2.4.4). ea = aEA + base and eb = aEB + base are the addresses at which the parts of the two
encodings below the current vertex begin. It writes the values, in the order of the list, to out,
and changes no other cell but those of its stack.
Time: c for each call and for each code passed to a call. -/
def PrunedSpec : Prop :=
  ∀ (n : ℕ) (x : PrunedArgs) (μ : ℕ → ℤ), PrunedPre lim μ n x →
    ∀ d, d + (n + 1) ≤ lim.depth →
    Meets lim P pPruned d (x.vals n) μ (c * Spec.prunedWork n x.codes) fun _ μ' =>
      Seg μ' x.out (Spec.prunedList x.EA x.EB n x.base x.codes) ∧
        SameOutside2 μ μ' x.out x.codes.length x.sp (n * (3 * x.codes.length + 11))

/-- gather(w, perm, src, dst): dst[i] := src[perm[i]] for i < w. -/
def GatherSpec : Prop :=
  ∀ (w perm src dst : ℕ) (μ : ℕ → ℤ) (π : List ℕ),
    dst + w ≤ lim.space → π.length = w → SegN μ perm π → (∀ i ∈ π, i < w) →
    perm + w ≤ dst → src + w ≤ dst →
    ∀ d, d ≤ lim.depth → Meets lim P pGather d [w, perm, src, dst] μ (c * (w + 1)) fun _ μ' =>
      (∀ i (h : i < π.length), μ' (dst + i) = μ (src + π[i])) ∧ SameOutside μ μ' dst w

/-- The shape of the running time of Theorem 5's program; work is the sum over the tiles of the work
of the pruned recursions. -/
def thm5Shape (p : Par) (w work : ℕ) : ℕ :=
  sharedShape p + (w + 1) * (p.L + 1) + ((p.L + 1) * (w + 10) + p.nT + 1) + (work + p.nT + 1)
    + (w + 1) + (p.m + 1)

end Entries

end Light.Sec2

end
end

section

/-!
# Section 2.4.3, first half: the orders of the leaves and equation (5)

A leaf that contributes to an output string with inner set `Q` is free at the `m` levels of `Q` and
fixed at the other levels.  Its order is `m` minus the number of levels at which it chooses `P₀`.

* One level.  A term contributes to `z` exactly if `z = z₀` or the term is the private term of `z`
  (`Term.contributes_iff`), so a leaf contributing to a string chooses `P₀` only at levels of the
  inner set (`P0Levels_subset`).  The numbers of terms of each kind that contribute to a variable,
  and of variables of each kind to which a term contributes, are read off the ten terms.
* Counts.  `10^m` leaves contribute to a string: ten terms for each level of `Q`
  (`card_filter_contributes`).  The other counts sort strings by the set of levels at which they
  have a letter of a given kind (`Finset.card_pi_places_card`, `Finset.card_places_card`): `α_d` of
  the leaves contributing to a string have order `d` (`sec2_card_contributing_of_order`), the whole
  tree has `β_d` leaves of order `d` (`card_filter_order_eq`), with `β₀ = M` (`beta_zero_eq_M`), and
  a leaf of order `d` contributes to `binom(L-m+d, d)` strings (`sec2_card_outStr_of_leaf`). Figure
  6 shows these numbers for `L = 6` and `m = 2` (`figure_6`).
* Equation (5): the quotient `β_d / β_{d-1}` comes from the recurrence of the binomial coefficients
  (`Equation5.ratio_nat`, `eq_5_ratio`); for `L = 19m` it is less than `1/2` (`eq_5_bound`); so
  `β_d ≤ 2^{-d} M` by induction on `d` (`eq_5`).
-/

public section

open Finset

namespace ThreeSumApsp

/-! ### One level: which terms contribute to which variables -/

/-- The private term of `z` is `P₀` exactly if `z = z₀`. -/
theorem OutVar.privateTerm_eq_P0_iff (z : OutVar) : z.privateTerm = Term.P0 ↔ z.IsInner := by
  cases z <;> simp [OutVar.IsInner, OutVar.privateTerm]

/-- One term is `P₀`. -/
private theorem card_term_P0 : (univ.filter fun lam : Term => lam = Term.P0).card = 1 := by decide

/-- Nine terms are different from `P₀`. -/
private theorem card_term_ne_P0 : (univ.filter fun lam : Term => ¬ lam = Term.P0).card = 9 := by
  decide

/-- Among the terms contributing to `z`, the number of those equal to `P₀`: one if `z = z₀`, none if
`z = z_ij`. -/
private theorem card_contributing_P0 (z : OutVar) :
    ((univ.filter fun lam : Term => lam.Contributes z).filter fun lam => lam = Term.P0).card
      = if z.IsInner then 1 else 0 := by
  decide +revert

/-- Among the terms contributing to `z`, the number of those different from `P₀`: nine if `z = z₀`,
one if `z = z_ij`. -/
private theorem card_contributing_ne_P0 (z : OutVar) :
    ((univ.filter fun lam : Term => lam.Contributes z).filter fun lam => ¬ lam = Term.P0).card
      = if z.IsInner then 9 else 1 := by
  decide +revert

/-- The number of terms contributing to `z`: ten if `z = z₀`, one if `z = z_ij`. -/
private theorem card_contributing_term (z : OutVar) :
    (univ.filter fun lam : Term => lam.Contributes z).card = if z.IsInner then 10 else 1 := by
  decide +revert

/-- Among the output variables to which `lam` contributes, exactly one is inner. -/
private theorem card_contributed_inner (lam : Term) :
    ((univ.filter fun z : OutVar => lam.Contributes z).filter fun z => z.IsInner).card = 1 := by
  decide +revert

/-- Among the output variables to which `lam` contributes, the number of outer ones: none if
`lam = P₀`, one if `lam = P_ij`. -/
private theorem card_contributed_outer (lam : Term) :
    ((univ.filter fun z : OutVar => lam.Contributes z).filter fun z => ¬ z.IsInner).card
      = if lam = Term.P0 then 0 else 1 := by
  decide +revert

/-! ### The order of a leaf -/

/-- Membership in the set of levels at which a leaf chooses `P₀`. -/
@[simp]
theorem mem_P0Levels {L : ℕ} {τ : Leaf L} {ℓ : Fin L} : ℓ ∈ P0Levels τ ↔ τ ℓ = Term.P0 := by
  simp [P0Levels]

/-- Membership in the inner set of an output string. -/
@[simp]
theorem mem_innerSetO {L : ℕ} {η : OutStr L} {ℓ : Fin L} : ℓ ∈ innerSetO η ↔ (η ℓ).IsInner := by
  simp [innerSetO]

/-- Section 2.4.3: "A leaf contributing to an output string chooses P₀ only at levels of the output
string's inner set". -/
theorem P0Levels_subset {L : ℕ} {τ : Leaf L} {w : OutStr L} (h : Leaf.Contributes τ w) :
    P0Levels τ ⊆ innerSetO w := by
  intro ℓ hℓ
  rw [mem_P0Levels] at hℓ
  rw [mem_innerSetO]
  rcases (Term.contributes_iff _ _).mp (h ℓ) with hinner | hprivate
  · exact hinner
  · exact (OutVar.privateTerm_eq_P0_iff _).mp (hprivate.symm.trans hℓ)

/-- Section 2.4.3: "so its order is at least 0." -/
theorem order_nonneg {L m : ℕ} {w : OutStr L} (hw : (innerSetO w).card = m) {τ : Leaf L}
    (h : Leaf.Contributes τ w) : 0 ≤ order m τ := by
  have hc := card_le_card (P0Levels_subset h)
  unfold order
  omega

/-- In the proof of Lemma 11: "every leaf of Leaves(U) has an order 0 ≤ d ≤ m".  The upper
bound holds for every leaf. -/
theorem order_le {L : ℕ} (m : ℕ) (τ : Leaf L) : order m τ ≤ m := by
  unfold order
  omega

/-- A leaf has order `d` exactly if it chooses `P₀` at `m - d` levels. -/
theorem order_eq_iff {L : ℕ} (m d : ℕ) (τ : Leaf L) :
    order m τ = d ↔ (P0Levels τ).card + d = m := by
  unfold order
  omega

/-! ### The counts -/

/-- Section 2.4.3: "A single output string has 10^m […] leaves contributing to it." -/
theorem card_filter_contributes {L m : ℕ} (w : OutStr L) (hw : (innerSetO w).card = m) :
    (univ.filter fun τ : Leaf L => Leaf.Contributes τ w).card = 10 ^ m := by
  -- Ten terms contribute to `z₀` and one to `z_ij`.
  simp only [Leaf.filter_contributes_eq_piFinset, Fintype.card_piFinset,
    card_contributing_term]
  rw [prod_ite, prod_const, prod_const_one, mul_one, ← hw]
  rfl

/-- Section 2.4.3: "exactly α_d := binom(m, d) 9^d leaves of order d contribute to an output
string".  As everywhere in Section 2.4.3, the output strings are those whose inner sets have exactly
m elements. -/
theorem sec2_card_contributing_of_order {L m : ℕ} (w : OutStr L) (hw : (innerSetO w).card = m)
    (d : ℕ) :
    (univ.filter fun τ : Leaf L => Leaf.Contributes τ w ∧ order m τ = d).card = alpha m d := by
  by_cases hd : d ≤ m
  · -- Sort the strings of terms that contribute to `w` level by level and have `P₀` at exactly
    -- `m - d` levels by the set `S` of these levels.
    have hcount := Finset.card_pi_places_card
      (fun ℓ => univ.filter fun lam : Term => lam.Contributes (w ℓ)) (fun lam => lam = Term.P0)
      (m - d)
    simp only [card_contributing_P0, card_contributing_ne_P0] at hcount
    -- Given `S`, there is no such string unless `S ⊆ Q`.  Then there are nine choices at each of
    -- the `|Q| - |S| = d` levels of `Q` outside `S`, and one choice at every other level.
    have hgiven : ∀ S ∈ powersetCard (m - d) (univ : Finset (Fin L)),
        (∏ ℓ, if ℓ ∈ S then (if (w ℓ).IsInner then 1 else 0) else (if (w ℓ).IsInner then 9 else 1))
          = if S ⊆ innerSetO w then 9 ^ d else 0 := by
      intro S hS
      have hQS := prod_ite_ite_subset (innerSetO w) S 9
      rw [hw, (mem_powersetCard.mp hS).2, Nat.sub_sub_self hd] at hQS
      rw [← hQS]
      exact prod_congr rfl fun ℓ _ => by simp
    -- There are `binom(m, m - d) = binom(m, d)` sets `S ⊆ Q`.
    rw [sum_congr rfl hgiven, sum_powersetCard_ite_subset, hw, Nat.choose_symm hd] at hcount
    -- These strings are the leaves of order `d` that contribute to `w`.
    rw [alpha, ← hcount]
    refine congrArg card (Finset.ext fun τ => ?_)
    simp only [mem_filter, mem_univ, true_and, order_eq_iff]
    exact and_congr Iff.rfl (by unfold P0Levels; omega)
  · -- No leaf has order more than `m`.
    rw [alpha, Nat.choose_eq_zero_of_lt (by omega), zero_mul, card_eq_zero]
    refine filter_eq_empty_iff.mpr fun τ _ h => ?_
    have hle := order_le m τ
    omega

/-- Section 2.4.3: "The total number of leaves of order d in the entire recursion tree is
β_d := binom(L, m-d) 9^{L-m+d}".

NOTE.  `d ≤ m` and `m ≤ L` are left implicit in the paper. -/
theorem card_filter_order_eq {L m : ℕ} (hmL : m ≤ L) (d : ℕ) (hd : d ≤ m) :
    (univ.filter fun τ : Leaf L => order m τ = d).card = beta L m d := by
  -- The leaves of order `d` are the strings of terms with `P₀` at exactly `m - d` levels.
  have hsort : (univ.filter fun τ : Leaf L => order m τ = d)
      = univ.filter fun τ : Leaf L => (univ.filter fun ℓ => τ ℓ = Term.P0).card = m - d := by
    ext τ
    simp only [mem_filter, mem_univ, true_and, order_eq_iff]
    unfold P0Levels
    omega
  rw [hsort, Finset.card_places_card (fun lam : Term => lam = Term.P0) (m - d), card_term_P0,
    card_term_ne_P0, one_pow, one_mul, Fintype.card_fin, beta,
    show L - (m - d) = L - m + d by omega]

/-- Section 2.4.3: "In particular, β₀ = binom(L, m) 9^{L-m}". -/
theorem beta_zero (L m : ℕ) : beta L m 0 = L.choose m * 9 ^ (L - m) := by
  simp [beta]

/-- Section 2.4.3: "β₀ = binom(L, m) 9^{L-m} = M". -/
theorem beta_zero_eq_M (L m : ℕ) : beta L m 0 = M L m := by
  rw [beta_zero, M, K, N0, ← pow_mul, mul_comm (L - m) 2, pow_mul]
  norm_num

/-- Section 2.4.3: "A leaf of order d contributes to binom(L-m+d, d) output strings, one for each
inner set of size m that contains the m-d levels at which it chooses P₀."  Only the number is
stated.  As everywhere in Section 2.4.3, the output strings are those whose inner sets have exactly
m elements.

NOTE.  `m ≤ L` is left implicit in the paper. -/
theorem sec2_card_outStr_of_leaf {L m : ℕ} (hmL : m ≤ L) (d : ℕ) (τ : Leaf L)
    (hτ : order m τ = d) :
    (univ.filter fun w : OutStr L => (innerSetO w).card = m ∧ Leaf.Contributes τ w).card
      = (L - m + d).choose d := by
  have hP0 : (P0Levels τ).card + d = m := (order_eq_iff m d τ).mp hτ
  -- Sort the output strings to which `τ` contributes level by level, with `z₀` at exactly `m`
  -- levels, by the set `S` of these levels, which is their inner set.
  have hcount := Finset.card_pi_places_card
    (fun ℓ => univ.filter fun z : OutVar => (τ ℓ).Contributes z) (fun z => z.IsInner) m
  simp only [card_contributed_inner, card_contributed_outer] at hcount
  -- Given `S`, there is one such string if `S` contains the levels at which `τ` chooses `P₀`, and
  -- none otherwise.
  have hgiven : ∀ S ∈ powersetCard m (univ : Finset (Fin L)),
      (∏ ℓ, if ℓ ∈ S then 1 else (if τ ℓ = Term.P0 then 0 else 1))
        = if P0Levels τ ⊆ S then 1 else 0 := by
    intro S _
    rw [← prod_ite_ite_superset]
    exact prod_congr rfl fun ℓ _ => by simp
  -- A set of `m` levels that contains these `m - d` levels is given by the `L - m` levels outside
  -- it, among the other `L - m + d` levels.
  rw [sum_congr rfl hgiven, ← card_filter,
    card_powersetCard_superset _ (by simpa using hmL), Fintype.card_fin,
    show L - (P0Levels τ).card = L - m + d by omega, Nat.choose_symm_add] at hcount
  rw [← hcount]
  refine congrArg card (Finset.ext fun w => ?_)
  simp only [mem_filter, mem_univ, true_and]
  exact and_comm

/-- `β_d` is positive when `m ≤ L`. -/
theorem beta_pos {L m : ℕ} (hmL : m ≤ L) (d : ℕ) : 0 < beta L m d :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)

/-- The equality in equation (5) without division: `β_d (L-m+d) = 9 (m-d+1) β_{d-1}` for
`1 ≤ d ≤ m ≤ L`. -/
theorem Equation5.ratio_nat {L m : ℕ} (hmL : m ≤ L) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ m) :
    beta L m d * (L - m + d) = 9 * (m - d + 1) * beta L m (d - 1) := by
  -- With `k = m - d` this is `binom(L, k) (L - k) = binom(L, k + 1) (k + 1)`, times a power of 9.
  have hchoose : L.choose (m - d + 1) * (m - d + 1) = L.choose (m - d) * (L - m + d) := by
    rw [Nat.choose_succ_right_eq, show L - (m - d) = L - m + d by omega]
  have hpow : 9 ^ (L - m + d) = 9 * 9 ^ (L - m + (d - 1)) := by
    rw [show L - m + d = L - m + (d - 1) + 1 by omega, pow_succ, mul_comm]
  rw [beta, beta, show m - (d - 1) = m - d + 1 by omega, hpow]
  calc L.choose (m - d) * (9 * 9 ^ (L - m + (d - 1))) * (L - m + d)
      = 9 * 9 ^ (L - m + (d - 1)) * (L.choose (m - d) * (L - m + d)) := by ring
    _ = 9 * 9 ^ (L - m + (d - 1)) * (L.choose (m - d + 1) * (m - d + 1)) := by rw [hchoose]
    _ = 9 * (m - d + 1) * (L.choose (m - d + 1) * 9 ^ (L - m + (d - 1))) := by ring

/-- Section 2.4.3, the equality in equation (5), for every `L ≥ m` (it is used again as equation (7)
in Section 4.3): "β_d / β_{d-1} = 9(m-d+1) / (L-m+d)" for `1 ≤ d ≤ m`.

NOTE.  The paper prints the equality under `L = 19m` in (5) and under `L ≥ 10m` in (7); here it is
stated for every `L ≥ m`. -/
theorem eq_5_ratio {L m : ℕ} (hmL : m ≤ L) (d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ m) :
    (beta L m d : ℚ) / (beta L m (d - 1) : ℚ)
      = 9 * ((m : ℚ) - (d : ℚ) + 1) / ((L : ℚ) - (m : ℚ) + (d : ℚ)) := by
  have hm : (m : ℚ) ≤ L := by exact_mod_cast hmL
  have hd0 : (1 : ℚ) ≤ d := by exact_mod_cast hd1
  have hbeta : (0 : ℚ) < beta L m (d - 1) := by exact_mod_cast beta_pos hmL (d - 1)
  have hnat := congrArg (Nat.cast : ℕ → ℚ) (Equation5.ratio_nat hmL d hd1 hd)
  push_cast [Nat.cast_sub hmL, Nat.cast_sub hd] at hnat
  rw [div_eq_div_iff hbeta.ne' (by linarith), hnat]

/-- Section 2.4.3, the inequalities in equation (5): "if L = 19m, then for 1 ≤ d ≤ m we have
β_d / β_{d-1} = 9(m-d+1)/(L-m+d) ≤ 9m/(18m+1) < 1/2". -/
theorem eq_5_bound (m d : ℕ) (hd1 : 1 ≤ d) (hd : d ≤ m) :
    (beta (19 * m) m d : ℚ) / (beta (19 * m) m (d - 1) : ℚ) ≤ 9 * (m : ℚ) / (18 * (m : ℚ) + 1)
      ∧ 9 * (m : ℚ) / (18 * (m : ℚ) + 1) < 1 / 2 := by
  have hm : (1 : ℚ) ≤ m := by exact_mod_cast hd1.trans hd
  have hd0 : (1 : ℚ) ≤ d := by exact_mod_cast hd1
  refine ⟨?_, ?_⟩
  · -- The numerator is at most `9m` and the denominator at least `18m + 1`, because `d ≥ 1`.
    rw [eq_5_ratio (by omega) d hd1 hd]
    push_cast
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- **Equation (5)**, conclusion: if `L = 19m` then "β_d ≤ 2^{-d} M", for `0 ≤ d ≤ m`.
The inequality is multiplied out. -/
theorem eq_5 (m d : ℕ) (hd : d ≤ m) : 2 ^ d * beta (19 * m) m d ≤ M (19 * m) m := by
  induction d with
  | zero => simp [beta_zero_eq_M]
  | succ d ih =>
    -- By the two inequalities of (5), `β_{d+1} < β_d / 2`.
    obtain ⟨hle, hlt⟩ := eq_5_bound m (d + 1) (by omega) hd
    rw [Nat.add_sub_cancel] at hle
    have hbeta : (0 : ℚ) < beta (19 * m) m d := by exact_mod_cast beta_pos (by omega) d
    have hhalf : 2 * beta (19 * m) m (d + 1) ≤ beta (19 * m) m d := by
      have hq := (div_lt_iff₀ hbeta).mp (hle.trans_lt hlt)
      exact_mod_cast (by linarith : (2 * beta (19 * m) m (d + 1) : ℚ) ≤ beta (19 * m) m d)
    calc 2 ^ (d + 1) * beta (19 * m) m (d + 1) = 2 ^ d * (2 * beta (19 * m) m (d + 1)) := by ring
      _ ≤ 2 ^ d * beta (19 * m) m d := Nat.mul_le_mul_left _ hhalf
      _ ≤ M (19 * m) m := ih (by omega)

/-- Figure 6, for `L = 6`, `m = 2` and the output string `w = z₁₃ z₀ z₂₁ z₃₃ z₀ z₁₂` of
Figure 4: its private leaf is `P₁₃ P₀ P₂₁ P₃₃ P₀ P₁₂`, and the numbers of the figure, evaluated:
`α₀ = 1`, `α₁ = 18`, `α₂ = 81`, `binom(5, 1) = 5` and `binom(6, 2) = 15` (the "1 output string" of
the private leaf, `binom(4, 0) = 1`, is left out).  That `α_d` leaves of order `d` contribute to
`w`, and that a leaf of order `d` contributes to `binom(L-m+d, d)` output strings, is stated in
general by `sec2_card_contributing_of_order` and `sec2_card_outStr_of_leaf`. -/
theorem figure_6 :
    privateLeaf (![.z 0 2, .z0, .z 1 0, .z 2 2, .z0, .z 0 1] : OutStr 6)
        = ![.P 0 2, .P0, .P 1 0, .P 2 2, .P0, .P 0 1]
      ∧ alpha 2 0 = 1 ∧ alpha 2 1 = 18 ∧ alpha 2 2 = 81
      ∧ (6 - 2 + 1).choose 1 = 5 ∧ (6 - 2 + 2).choose 2 = 15 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  funext ℓ
  fin_cases ℓ <;> rfl

end ThreeSumApsp

end
end

section

/-!
# Cubes and boxes (Section 4.2)

A cube is a string of `L` symbols, each of them one of the ten terms or a star, and its leaves are
obtained by replacing each star by any term. A box is a cube with at most `m - t` symbols `P₀` or
stars whose stars are all below its symbols `P₀`. This file proves what the paper says about cubes
and boxes before it turns to the boxes of one output string, in this order:

* from "Notions from Section 2": `M ≤ 10^L` (`M_le_ten_pow`);
* a cube with `e` stars has `10^e` leaves (`Cube.card_leaves`);
* the leaves, the stars and the symbols `P₀` of three cubes: a leaf read as a cube (`Cube.ofLeaf`),
  a cube with a star replaced by a term (`Cube.replace`), and a leaf with stars put at a set of
  levels (`Cube.starAt`); every cube that Section 4.2 makes from a leaf is of this third form;
* the leaves contributing to an output string `η` (w in the paper) are the leaves of the cube of `η`
  (`mem_leaves_cubeOf`), so the entry `(X_Q Y_Q)[η]` is the value of that cube
  (`mul_apply_eq_val_cubeOf`); Section 4.2 starts from this remark, and nothing else rests on it;
* the leaf obtained by replacing the stars of a cube with `P₀` chooses `P₀` where the cube has `P₀`
  or a star (`P0Levels_starsToP0`);
* a box only contains leaves of order at least `t` (`le_order_of_mem_leaves`);
* the `k` lowest levels of a set `S` lie below the other levels of `S` (`lowest_lt`), this property
  characterizes them (`eq_lowest_of_lt`), and there are `min k |S|` of them (`card_lowest`);
* a box is a leaf with its lowest symbols `P₀` replaced by stars (`eq_starLowest_starsToP0`), and
  every cube obtained in this way from a leaf with at most `m - t` symbols `P₀` is a box
  (`isBox_starLowest`).
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

variable {L : ℕ}

/-- Section 4, "Notions from Section 2": "we will use that M = β₀ ≤ 10^L". The equation is
`beta_zero_eq_M`; this is the inequality. -/
theorem M_le_ten_pow (L m : ℕ) : M L m ≤ 10 ^ L := by
  -- `binom(L, m) 9^{L-m}` is one summand of the binomial expansion of `(9 + 1)^L`
  rw [← beta_zero_eq_M, beta_zero]
  exact Nat.choose_mul_pow_le 9 L m

/-! ### Cubes and their leaves (Section 4.2) -/

/-- Membership in the set of leaves of a cube, level by level. -/
@[simp]
theorem Cube.mem_leaves {π : Cube L} {τ : Leaf L} :
    τ ∈ Cube.leaves π ↔ ∀ ℓ, π ℓ = CubeSymbol.star ∨ π ℓ = CubeSymbol.term (τ ℓ) := by
  simp only [Cube.leaves, mem_filter, mem_univ, true_and]
  rfl

/-- Where a cube has a term, its leaves have that term. -/
theorem Cube.eq_of_mem_leaves {π : Cube L} {τ : Leaf L} (hτ : τ ∈ Cube.leaves π) {ℓ : Fin L}
    {lam : Term} (h : π ℓ = CubeSymbol.term lam) : τ ℓ = lam := by
  simpa [h, eq_comm] using Cube.mem_leaves.1 hτ ℓ

/-- Membership in the set of star levels of a cube. -/
@[simp]
theorem Cube.mem_starLevels {π : Cube L} {ℓ : Fin L} :
    ℓ ∈ Cube.starLevels π ↔ π ℓ = CubeSymbol.star := by
  simp [Cube.starLevels]

/-- Membership in the set of levels at which a cube has `P₀`. -/
@[simp]
theorem Cube.mem_P0Levels {π : Cube L} {ℓ : Fin L} :
    ℓ ∈ Cube.P0Levels π ↔ π ℓ = CubeSymbol.term Term.P0 := by
  simp [Cube.P0Levels]

/-- No level of a cube has both a star and `P₀`. -/
theorem Cube.disjoint_starLevels_P0Levels (π : Cube L) :
    Disjoint (Cube.starLevels π) (Cube.P0Levels π) := by
  rw [disjoint_left]
  intro ℓ hstar hP0
  rw [Cube.mem_starLevels] at hstar
  rw [Cube.mem_P0Levels, hstar] at hP0
  cases hP0

/-- The terms that a leaf of a cube may have at a level with the given symbol. -/
private def symbolTerms : CubeSymbol → Finset Term
  | .term lam => {lam}
  | .star => univ

/-- The leaves of a cube form a product set: the choices at the levels are independent. -/
private lemma leaves_eq_piFinset (π : Cube L) :
    Cube.leaves π = Fintype.piFinset fun ℓ => symbolTerms (π ℓ) := by
  ext τ
  rw [Cube.mem_leaves, Fintype.mem_piFinset]
  refine forall_congr' fun ℓ => ?_
  cases h : π ℓ <;> simp [symbolTerms, eq_comm]

/-- Section 4.2: "a cube with e stars has 10^e leaves". -/
theorem Cube.card_leaves (π : Cube L) :
    (Cube.leaves π).card = 10 ^ (Cube.starLevels π).card := by
  have hcard : ∀ ℓ, (symbolTerms (π ℓ)).card = if ℓ ∈ Cube.starLevels π then 10 else 1 := by
    intro ℓ
    cases h : π ℓ <;> simp [symbolTerms, h, card_term]
  rw [leaves_eq_piFinset, Fintype.card_piFinset]
  simp only [hcard]
  rw [prod_ite_mem_const, one_pow, mul_one]

/-! ### A leaf as a cube without stars (Section 4.2) -/

/-- Section 4.2: "a cube without stars is a single leaf"; this is the cube without stars whose
single leaf is `τ`. -/
def Cube.ofLeaf (τ : Leaf L) : Cube L := fun ℓ => CubeSymbol.term (τ ℓ)

/-- The only leaf of the cube without stars made from `τ` is `τ`. -/
@[simp]
theorem Cube.leaves_ofLeaf (τ : Leaf L) : Cube.leaves (Cube.ofLeaf τ) = {τ} := by
  ext σ
  simp [Cube.ofLeaf, funext_iff, eq_comm]

/-- The cube made from a leaf has no stars. -/
@[simp]
theorem Cube.starLevels_ofLeaf (τ : Leaf L) : Cube.starLevels (Cube.ofLeaf τ) = ∅ := by
  ext ℓ
  simp [Cube.ofLeaf]

/-- The cube made from a leaf has `P₀` where the leaf chooses `P₀`. -/
@[simp]
theorem Cube.P0Levels_ofLeaf (τ : Leaf L) :
    Cube.P0Levels (Cube.ofLeaf τ) = ThreeSumApsp.P0Levels τ := by
  ext ℓ
  simp [Cube.ofLeaf]

/-! ### Replacing a star by a term (proof of Lemma 29) -/

/-- The leaves of `π[ℓ ← λ]`, for a star of `π` at level `ℓ`, are the leaves of `π` that choose `λ`
at level `ℓ`. -/
theorem Cube.mem_leaves_replace {π : Cube L} {ℓ : Fin L} (hℓ : π ℓ = CubeSymbol.star)
    (lam : Term) (τ : Leaf L) :
    τ ∈ Cube.leaves (Cube.replace π ℓ lam) ↔ τ ∈ Cube.leaves π ∧ τ ℓ = lam := by
  rw [Cube.mem_leaves, Cube.mem_leaves, Cube.replace,
    Function.forall_update_iff π fun k s => s = CubeSymbol.star ∨ s = CubeSymbol.term (τ k)]
  constructor
  · rintro ⟨hlam, h⟩
    refine ⟨fun k => ?_, by simpa [eq_comm] using hlam⟩
    by_cases hk : k = ℓ
    · exact Or.inl (hk ▸ hℓ)
    · exact h k hk
  · rintro ⟨h, rfl⟩
    exact ⟨Or.inr rfl, fun k _ => h k⟩

/-- Replacing a star by a term removes its level from the star levels. -/
theorem Cube.starLevels_replace (π : Cube L) (ℓ : Fin L) (lam : Term) :
    Cube.starLevels (Cube.replace π ℓ lam) = (Cube.starLevels π).erase ℓ := by
  ext k
  by_cases hk : k = ℓ <;> simp [Cube.replace, hk]

/-- After a star is replaced by a term, the symbols `P₀` are at the old levels and possibly at the
level of that star. -/
theorem Cube.P0Levels_replace_subset (π : Cube L) (ℓ : Fin L) (lam : Term) :
    Cube.P0Levels (Cube.replace π ℓ lam) ⊆ insert ℓ (Cube.P0Levels π) := by
  intro k hk
  by_cases hkl : k = ℓ
  · exact mem_insert.2 (Or.inl hkl)
  · simpa [Cube.replace, hkl] using hk

/-! ### Putting stars into a leaf (Section 4.2) -/

/-- The cube that agrees with the leaf `τ` except for stars at the levels of `F`. -/
def Cube.starAt (F : Finset (Fin L)) (τ : Leaf L) : Cube L :=
  fun ℓ => if ℓ ∈ F then CubeSymbol.star else CubeSymbol.term (τ ℓ)

/-- `τ` is a leaf of the cube obtained from `τ` by putting stars at some levels. -/
theorem Cube.mem_leaves_starAt (F : Finset (Fin L)) (τ : Leaf L) :
    τ ∈ Cube.leaves (Cube.starAt F τ) :=
  Cube.mem_leaves.2 fun ℓ => (em (ℓ ∈ F)).imp (if_pos ·) (if_neg ·)

/-- The stars of `Cube.starAt F τ` are at the levels of `F`. -/
@[simp]
theorem Cube.starLevels_starAt (F : Finset (Fin L)) (τ : Leaf L) :
    Cube.starLevels (Cube.starAt F τ) = F := by
  ext ℓ
  by_cases h : ℓ ∈ F <;> simp [Cube.starAt, h]

/-- The symbols `P₀` of `Cube.starAt F τ` are at the levels outside `F` at which `τ` chooses `P₀`.
-/
@[simp]
theorem Cube.P0Levels_starAt (F : Finset (Fin L)) (τ : Leaf L) :
    Cube.P0Levels (Cube.starAt F τ) = ThreeSumApsp.P0Levels τ \ F := by
  ext ℓ
  by_cases h : ℓ ∈ F <;> simp [Cube.starAt, h]

/-- If `τ` chooses `P₀` at the levels of `F`, then replacing the stars of `Cube.starAt F τ` with
`P₀` gives back `τ`. -/
theorem Cube.starsToP0_starAt {F : Finset (Fin L)} {τ : Leaf L}
    (h : F ⊆ ThreeSumApsp.P0Levels τ) :
    Cube.starsToP0 (Cube.starAt F τ) = τ := by
  funext ℓ
  unfold Cube.starsToP0 Cube.starAt
  split_ifs with hℓ
  · exact (ThreeSumApsp.mem_P0Levels.1 (h hℓ)).symm
  · rfl

/-! ### The cube of an output string (Section 4.2)

Section 4.2 starts from this remark. Nothing else rests on it. -/

/-- Section 4.2: "the cube of w, the cube π^w that has a star at each level where w has z₀ (the
levels of Q) and the term P_ij at each level where w has z_ij". Here w is `η`, `Q` is its inner set,
and the term P_ij is the term of the private leaf of `η`. -/
def cubeOf (η : OutStr L) : Cube L := Cube.starAt (innerSetO η) (privateLeaf η)

/-- Section 4.2: the leaves contributing to `η` "are the leaves of the cube of w". -/
theorem mem_leaves_cubeOf (η : OutStr L) (τ : Leaf L) :
    τ ∈ Cube.leaves (cubeOf η) ↔ Leaf.Contributes τ η := by
  rw [Cube.mem_leaves]
  refine forall_congr' fun ℓ => ?_
  rw [Term.contributes_iff, ← mem_innerSetO]
  unfold cubeOf Cube.starAt privateLeaf
  split_ifs with h <;> simp [-mem_innerSetO, h, eq_comm]

/-- Section 4.2: "Every output entry is the value of a cube": the leaves of the cube of `η` are
those contributing to `η`, "so that (X_Q Y_Q)[w] = val(π^w)", for the input arrays `a`, `b` built
from the matrices `X_Q`, `Y_Q` as in Section 2.3.3. -/
theorem mul_apply_eq_val_cubeOf (m : ℕ) (X : Finset (Fin L) → LeftMat L m)
    (Y : Finset (Fin L) → RightMat L m) (η : OutStr L) (hη : (innerSetO η).card = m) :
    (X (innerSetO η) * Y (innerSetO η)) (rowO η hη) (colO η hη) =
      Cube.val (arrayL m X) (arrayR m Y) (cubeOf η) := by
  rw [← lemma_9 X Y η hη, Mult, Cube.val]
  refine sum_congr ?_ fun _ _ => rfl
  ext τ
  rw [mem_leaves_cubeOf]
  simp

/-! ### Replacing the stars of a cube with `P₀` (proof of Lemma 29) -/

/-- The leaf obtained by replacing the stars of a cube with `P₀` is a leaf of the cube. -/
theorem Cube.starsToP0_mem_leaves (π : Cube L) : Cube.starsToP0 π ∈ Cube.leaves π := by
  rw [Cube.mem_leaves]
  intro ℓ
  unfold Cube.starsToP0
  cases π ℓ <;> simp

/-- A cube is the leaf obtained by replacing its stars with `P₀`, with stars at the star levels of
the cube. -/
theorem Cube.starAt_starLevels_starsToP0 (π : Cube L) :
    Cube.starAt (Cube.starLevels π) (Cube.starsToP0 π) = π := by
  funext ℓ
  unfold Cube.starAt Cube.starsToP0
  cases h : π ℓ <;> simp [h]

/-- Section 4.2: "a cube without stars is a single leaf", namely the leaf `Cube.starsToP0 π`. -/
theorem Cube.eq_ofLeaf_of_starLevels_eq_empty (π : Cube L) (hπ : Cube.starLevels π = ∅) :
    π = Cube.ofLeaf (Cube.starsToP0 π) := by
  conv_lhs => rw [← Cube.starAt_starLevels_starsToP0 π, hπ]
  funext ℓ
  simp [Cube.starAt, Cube.ofLeaf]

/-- The leaf obtained by replacing the stars of a cube with `P₀` chooses `P₀` where the cube has a
star or `P₀`. -/
theorem P0Levels_starsToP0 (π : Cube L) :
    P0Levels (Cube.starsToP0 π) = Cube.starLevels π ∪ Cube.P0Levels π := by
  ext ℓ
  rw [mem_P0Levels, mem_union, Cube.mem_starLevels, Cube.mem_P0Levels]
  unfold Cube.starsToP0
  cases h : π ℓ <;> simp

/-- Proof of Lemma 29: the leaf obtained by replacing the stars of a cube with `P₀` chooses `P₀` at
as many levels as the cube has symbols `P₀` or stars. -/
theorem card_P0Levels_starsToP0 (π : Cube L) :
    (P0Levels (Cube.starsToP0 π)).card = (Cube.starLevels π).card + (Cube.P0Levels π).card := by
  rw [P0Levels_starsToP0, card_union_of_disjoint (Cube.disjoint_starLevels_P0Levels π)]

/-! ### A box only contains leaves of order at least `t` (Section 4.2) -/

/-- Section 4.2: "the leaves of order at least t, i.e., the leaves that choose P₀ at most m - t
times". -/
theorem le_order_iff {m t : ℕ} (ht : t ≤ m) (τ : Leaf L) :
    (t : ℤ) ≤ order m τ ↔ (P0Levels τ).card ≤ m - t := by
  unfold order
  omega

/-- Section 4.2: "A leaf of π chooses P₀ at the f - e levels where π has P₀ and possibly at some of
its e star levels", and nowhere else. -/
theorem P0Levels_subset_of_mem_leaves {π : Cube L} {τ : Leaf L} (hτ : τ ∈ Cube.leaves π) :
    P0Levels τ ⊆ Cube.P0Levels π ∪ Cube.starLevels π := by
  intro ℓ hℓ
  rw [mem_P0Levels] at hℓ
  rw [mem_union, Cube.mem_P0Levels, Cube.mem_starLevels, ← hℓ]
  exact (Cube.mem_leaves.1 hτ ℓ).symm

/-- Section 4.2: "so a box only contains leaves of order at least t". -/
theorem le_order_of_mem_leaves {m t : ℕ} (ht : t ≤ m) {π : Cube L} (hπ : IsBox m t π)
    {τ : Leaf L} (hτ : τ ∈ Cube.leaves π) : (t : ℤ) ≤ order m τ := by
  rw [le_order_iff ht]
  calc (P0Levels τ).card ≤ (Cube.P0Levels π ∪ Cube.starLevels π).card :=
        card_le_card (P0Levels_subset_of_mem_leaves hτ)
    _ ≤ (Cube.P0Levels π).card + (Cube.starLevels π).card := card_union_le _ _
    _ ≤ m - t := (add_comm _ _).trans_le hπ.1

/-! ### The `k` lowest levels of a set (Section 4.2) -/

/-- The `k` lowest levels of `S` are levels of `S`. -/
theorem lowest_subset (k : ℕ) (S : Finset (Fin L)) : lowest k S ⊆ S :=
  filter_subset _ _

/-- Membership in the set of the `k` lowest levels of `S`. -/
private lemma mem_lowest {k : ℕ} {S : Finset (Fin L)} {ℓ : Fin L} :
    ℓ ∈ lowest k S ↔ ℓ ∈ S ∧ (S.filter fun ℓ' => ℓ' < ℓ).card < k := by
  simp [lowest]

/-- The number of levels of `S` below a level of `S` grows strictly with the level. -/
private lemma card_below_strictMonoOn (S : Finset (Fin L)) :
    StrictMonoOn (fun ℓ => (S.filter fun x => x < ℓ).card) S := by
  intro ℓ hℓ ℓ' _ hlt
  refine card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · exact mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.trans hlt⟩
  · exact lt_irrefl ℓ (mem_filter.1 (hsub (mem_filter.2 ⟨hℓ, hlt⟩))).2

/-- Each of the `k` lowest levels of `S` is below every other level of `S`. -/
theorem lowest_lt {k : ℕ} {S : Finset (Fin L)} {ℓ ℓ' : Fin L} (hℓ : ℓ ∈ lowest k S)
    (hℓ' : ℓ' ∈ S \ lowest k S) : ℓ < ℓ' := by
  obtain ⟨hS, hbelow⟩ := mem_lowest.1 hℓ
  obtain ⟨hS', hnot⟩ := mem_sdiff.1 hℓ'
  -- otherwise `ℓ' ≤ ℓ` would have at most as many levels of `S` below it as `ℓ`, fewer than `k`
  by_contra hlt
  exact hnot (mem_lowest.2
    ⟨hS', ((card_below_strictMonoOn S).monotoneOn hS' hS (not_lt.1 hlt)).trans_lt hbelow⟩)

/-- A subset `T` of `S` all of whose levels are below all the other levels of `S` consists of the
`|T|` lowest levels of `S`. -/
theorem eq_lowest_of_lt {S T : Finset (Fin L)} (hT : T ⊆ S)
    (h : ∀ ℓ ∈ T, ∀ ℓ' ∈ S \ T, ℓ < ℓ') : T = lowest T.card S := by
  ext ℓ
  rw [mem_lowest]
  constructor
  · -- The levels of `S` below a level `ℓ` of `T` are levels of `T` other than `ℓ`.
    refine fun hℓ => ⟨hT hℓ, card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩⟩
    · by_contra hxT
      exact lt_asymm (mem_filter.1 hx).2 (h ℓ hℓ x (mem_sdiff.2 ⟨(mem_filter.1 hx).1, hxT⟩))
    · exact lt_irrefl ℓ (mem_filter.1 (hsub hℓ)).2
  · -- All of `T` is below a level of `S` outside `T`.
    rintro ⟨hℓS, hcard⟩
    by_contra hℓT
    refine absurd (card_le_card fun x hx => ?_) (not_le.2 hcard)
    exact mem_filter.2 ⟨hT hx, h x hx ℓ (mem_sdiff.2 ⟨hℓS, hℓT⟩)⟩

/-- The numbers of levels of `S` below the levels of `S` are `0, …, |S| - 1`. -/
private lemma image_card_below (S : Finset (Fin L)) :
    (S.image fun ℓ => (S.filter fun x => x < ℓ).card) = range S.card := by
  refine eq_of_subset_of_card_le (fun n hn => ?_) ?_
  · obtain ⟨ℓ, hℓ, rfl⟩ := mem_image.1 hn
    exact mem_range.2
      (card_lt_card ⟨filter_subset _ _, fun hsub => lt_irrefl ℓ (mem_filter.1 (hsub hℓ)).2⟩)
  · rw [card_image_of_injOn (card_below_strictMonoOn S).injOn, card_range]

/-- The set of the `k` lowest levels of `S` has `min k |S|` elements. -/
theorem card_lowest (k : ℕ) (S : Finset (Fin L)) : (lowest k S).card = min k S.card := by
  -- The map from a level to the number of levels of `S` below it is injective on `S`, its image is
  -- `{0, …, |S| - 1}`, and by definition `lowest k S` is the preimage of the numbers below `k`.
  have hinj := (card_below_strictMonoOn S).injOn.mono (coe_subset.2 (lowest_subset k S))
  have hrange : ((range S.card).filter fun n => n < k) = range (min k S.card) := by
    ext n
    simp only [mem_filter, mem_range, lt_min_iff, and_comm]
  rw [← card_image_of_injOn hinj, ← card_range (min k S.card), ← hrange, ← image_card_below,
    filter_image]
  rfl

/-! ### Replacing the lowest symbols `P₀` of a leaf by stars (Section 4.2 and the proof of Lemma 29)
-/

/-- Section 4.2: the cube "obtained from a leaf […] by replacing its e lowest symbols P₀ […] by
stars". -/
def starLowest (e : ℕ) (τ : Leaf L) : Cube L := Cube.starAt (lowest e (P0Levels τ)) τ

/-- The stars of `starLowest e τ` are at the `e` lowest levels at which `τ` chooses `P₀`. -/
theorem starLevels_starLowest (e : ℕ) (τ : Leaf L) :
    Cube.starLevels (starLowest e τ) = lowest e (P0Levels τ) :=
  Cube.starLevels_starAt _ τ

/-- The symbols `P₀` of `starLowest e τ` are at the other levels at which `τ` chooses `P₀`. -/
theorem P0Levels_starLowest (e : ℕ) (τ : Leaf L) :
    Cube.P0Levels (starLowest e τ) = P0Levels τ \ lowest e (P0Levels τ) :=
  Cube.P0Levels_starAt _ τ

/-- Replacing the stars of `starLowest e τ` with `P₀` gives back `τ`. -/
theorem starsToP0_starLowest (e : ℕ) (τ : Leaf L) : Cube.starsToP0 (starLowest e τ) = τ :=
  Cube.starsToP0_starAt (lowest_subset _ _)

/-- Section 4.2: "By (ii), a box is obtained from a leaf of order at least t by replacing its e
lowest symbols P₀ (rather than an arbitrary subset of them) by stars." The leaf is
`Cube.starsToP0 π`, and only condition (ii) is used. -/
theorem eq_starLowest_starsToP0 (π : Cube L)
    (h : ∀ ℓ ∈ Cube.starLevels π, ∀ ℓ' ∈ Cube.P0Levels π, ℓ < ℓ') :
    π = starLowest (Cube.starLevels π).card (Cube.starsToP0 π) := by
  have hlow : Cube.starLevels π =
      lowest (Cube.starLevels π).card (P0Levels (Cube.starsToP0 π)) := by
    refine eq_lowest_of_lt ?_ fun ℓ hℓ ℓ' hℓ' => h ℓ hℓ ℓ' ?_
    · rw [P0Levels_starsToP0]
      exact subset_union_left
    · rw [P0Levels_starsToP0, mem_sdiff, mem_union] at hℓ'
      tauto
  rw [starLowest, ← hlow, Cube.starAt_starLevels_starsToP0]

/-- The converse: replacing the `e` lowest symbols `P₀` of a leaf with at most `m - t` symbols `P₀`
by stars gives a box. -/
theorem isBox_starLowest (m t e : ℕ) (τ : Leaf L) (hτ : (P0Levels τ).card ≤ m - t) :
    IsBox m t (starLowest e τ) := by
  rw [IsBox, ← card_P0Levels_starsToP0, starsToP0_starLowest, starLevels_starLowest,
    P0Levels_starLowest]
  exact ⟨hτ, fun ℓ hℓ ℓ' hℓ' => lowest_lt hℓ hℓ'⟩

end ThreeSumApsp

end
end

section

/-!
# Lemmas 27 and 28: the boxes of an output string (Section 4.2)

Let `η` be an output string (the paper's w) with inner set `Q` of `m` levels. A leaf `τ`
contributing to `η` chooses `P₀` at the set `Z` of levels of `Q`; `V` is `Z` padded from the bottom
to `m - t` levels; `F_V` is the longest initial segment of `Q` contained in `V`; and `𝓑_V` is the
set of the cubes with stars at `F_V`, with `P₀` at `V ∖ F_V`, with one of the nine terms `P_ij` at
each level of `Q ∖ V`, and with the terms of the private leaf of `η` outside `Q`. The file follows
the paper's order, except that Figure 10 comes after the definitions that it illustrates.

* *The sets `Z`, `V`, `F_V`.* The set `V` has `m - t` levels (`card_Vof`). The definition of `F_V`
  is the printed one (`FV_eq`). The condition `V ∖ F_V ⊆ Z` says that every level of `V ∖ Z` is
  below every level of `Q ∖ V` (`sdiff_FV_subset_iff`); this carries Lemma 27.
* *The sets `𝓑_V`.* They have `9^t` cubes (`card_BV`), which are boxes (`BV_isBox`), and they are
  disjoint (`BV_pairwiseDisjoint`). The box of a leaf is in `𝓑_V` for the `V` of the leaf
  (`boxOfLeaf_mem_BV`). A leaf contributing to `η` is a leaf of a box of `𝓑_V` if and only if
  `V ∖ F_V ⊆ Z ⊆ V` (`exists_mem_BV_leaf_iff`), and then of exactly one (`BV_leaf_unique`).
* *Figure 10*, for `m = 4` and `t = 2` (`figure_10_counts`, `figure_10_rows`, `figure_10_Vof`).
* **Lemma 27** (`lemma_27`): for `|Z| ≤ m - t`, the only `V` of `m - t` levels with
  `V ∖ F_V ⊆ Z ⊆ V` is `Z` padded from the bottom.
* **Lemma 28**: the leaves of order at least `t` contributing to `η` are the leaves of the boxes of
  the sets `𝓑_V` (`lemma_28_leaves`), and each of them lies in exactly one box (`lemma_28_unique`).
  So a sum over the leaves contributing to `η` splits into the leaves of order below `t` and the
  boxes (`Lemma28.sum_contributing`). For the products at the leaves this is the equation of the
  lemma (`lemma_28`), and for the constant 1 it counts the leaves (`Lemma28.card_leaves`). The
  numbers of terms are `∑_{d < t} α_d` and `α_t` (`lemma_28_counts`).
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

variable {L : ℕ}

/-! ### The sets `Z`, `V` and `F_V` (Section 4.2) -/

/-- Section 4.2: "Z := {ℓ ∈ Q : τ_ℓ = P₀} (the levels at which τ chooses P₀)". -/
def Zof (Q : Finset (Fin L)) (τ : Leaf L) : Finset (Fin L) :=
  Q.filter fun ℓ => τ ℓ = Term.P0

/-- Section 2.4.3: a leaf contributes to `η` exactly if it agrees with the private leaf of `η`
outside the inner set. -/
private lemma contributes_iff_eq_privateLeaf (η : OutStr L) (τ : Leaf L) :
    Leaf.Contributes τ η ↔ ∀ ℓ, ℓ ∉ innerSetO η → τ ℓ = privateLeaf η ℓ := by
  refine forall_congr' fun ℓ => ?_
  rw [Term.contributes_iff, mem_innerSetO]
  exact or_iff_not_imp_left

/-- Outside the inner set the private leaf does not choose `P₀`. -/
private lemma privateLeaf_ne_P0 {η : OutStr L} {ℓ : Fin L} (hℓ : ℓ ∉ innerSetO η) :
    privateLeaf η ℓ ≠ Term.P0 :=
  fun h => hℓ (mem_innerSetO.2 ((OutVar.privateTerm_eq_P0_iff _).1 h))

/-- `Z` is a set of levels of `Q`. -/
private lemma Zof_subset (Q : Finset (Fin L)) (τ : Leaf L) : Zof Q τ ⊆ Q :=
  filter_subset _ _

/-- A leaf contributing to `η` chooses `P₀` exactly at the levels of `Z`. -/
private lemma P0Levels_eq_Zof (η : OutStr L) (τ : Leaf L) (hτ : Leaf.Contributes τ η) :
    P0Levels τ = Zof (innerSetO η) τ := by
  ext ℓ
  rw [Zof, mem_filter, mem_P0Levels]
  exact ⟨fun h => ⟨P0Levels_subset hτ (mem_P0Levels.2 h), h⟩, fun h => h.2⟩

/-- Section 4.2: "the order of τ is m - |Z|", for a leaf `τ` contributing to an output string `η`
with inner set `Q`. -/
theorem order_eq_sub_card_Zof (m : ℕ) (η : OutStr L) (τ : Leaf L)
    (hτ : Leaf.Contributes τ η) :
    order m τ = (m : ℤ) - ((Zof (innerSetO η) τ).card : ℤ) := by
  rw [order, P0Levels_eq_Zof η τ hτ]

/-- A leaf of order at least `t` contributing to `η` chooses `P₀` at most `m - t` times. -/
private lemma card_Zof_le {m t : ℕ} {η : OutStr L} {τ : Leaf L} (hτ : Leaf.Contributes τ η)
    (hord : (t : ℤ) ≤ order m τ) : (Zof (innerSetO η) τ).card ≤ m - t := by
  have := order_eq_sub_card_Zof m η τ hτ
  omega

/-- `V` is a set of levels of `Q`. -/
theorem Vof_subset (m t : ℕ) {Q Z : Finset (Fin L)} (hZ : Z ⊆ Q) : Vof m t Q Z ⊆ Q :=
  union_subset hZ ((lowest_subset _ _).trans sdiff_subset)

/-- Section 4.2: "the set V has exactly m - t levels". -/
theorem card_Vof {m t : ℕ} (ht : t ≤ m) {Q Z : Finset (Fin L)} (hQ : Q.card = m) (hZ : Z ⊆ Q)
    (hZc : Z.card ≤ m - t) : (Vof m t Q Z).card = m - t := by
  have hdisj : Disjoint Z (lowest (m - t - Z.card) (Q \ Z)) :=
    disjoint_of_subset_right (lowest_subset _ _) disjoint_sdiff
  rw [Vof, card_union_of_disjoint hdisj, card_lowest, card_sdiff_of_subset hZ, hQ]
  -- `|Z| + min (m - t - |Z|) (m - |Z|) = m - t`, because `|Z| ≤ m - t ≤ m`
  omega

/-- `V` is `Z` "padded from the bottom" (Section 4.2): the levels added to `Z` are below the levels
of `Q` that are left out. -/
private lemma Vof_sdiff_lt (m t : ℕ) (Q Z : Finset (Fin L)) :
    ∀ ℓ ∈ Vof m t Q Z \ Z, ∀ ℓ' ∈ Q \ Vof m t Q Z, ℓ < ℓ' := by
  intro ℓ hℓ ℓ' hℓ'
  obtain ⟨hV, hZ⟩ := mem_sdiff.1 hℓ
  obtain ⟨hQ', hV'⟩ := mem_sdiff.1 hℓ'
  obtain ⟨hZ', hlow'⟩ := not_or.1 (mt mem_union.2 hV')
  -- `ℓ` is one of the lowest levels of `Q ∖ Z`, and `ℓ'` is another level of `Q ∖ Z`
  exact lowest_lt ((mem_union.1 hV).resolve_left hZ)
    (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hQ', hZ'⟩, hlow'⟩)

/-- Section 4.2: the definition `FV` agrees with the paper's two cases: "F_V := {ℓ ∈ Q : ℓ < min(Q ∖
V)}", "with F_V := Q if V = Q". -/
theorem FV_eq (Q V : Finset (Fin L)) :
    FV Q Q = Q ∧ ∀ h : (Q \ V).Nonempty, FV Q V = Q.filter fun ℓ => ℓ < (Q \ V).min' h := by
  refine ⟨by simp [FV], fun h => filter_congr fun ℓ _ => ?_⟩
  rw [lt_min'_iff]

/-- Section 4.2: `F_V` "is the longest initial segment of Q contained in V". Here: it is contained
in `V`. -/
theorem FV_subset (Q V : Finset (Fin L)) : FV Q V ⊆ V := by
  intro ℓ hℓ
  by_contra hV
  exact lt_irrefl ℓ ((mem_filter.1 hℓ).2 ℓ (mem_sdiff.2 ⟨(mem_filter.1 hℓ).1, hV⟩))

/-- Section 4.2: `F_V` "is the longest initial segment of Q contained in V". Here: it is an initial
segment of `Q`. -/
private lemma mem_FV_of_le {Q V : Finset (Fin L)} {ℓ ℓ' : Fin L} (hℓ : ℓ ∈ FV Q V)
    (hℓ' : ℓ' ∈ Q) (hle : ℓ' ≤ ℓ) : ℓ' ∈ FV Q V :=
  mem_filter.2 ⟨hℓ', fun x hx => hle.trans_lt ((mem_filter.1 hℓ).2 x hx)⟩

/-- The core of the proof of Lemma 27: "V ∖ F_V ⊆ Z says that every level of V ∖ Z is below" the
lowest level, that is every level, of `Q ∖ V`. The paper's case `V = Q` needs no separate treatment:
then `Q ∖ V` is empty. -/
private lemma sdiff_FV_subset_iff {Q V Z : Finset (Fin L)} (hV : V ⊆ Q) :
    V \ FV Q V ⊆ Z ↔ ∀ ℓ ∈ V \ Z, ∀ ℓ' ∈ Q \ V, ℓ < ℓ' := by
  constructor
  · intro h ℓ hℓ ℓ' hℓ'
    obtain ⟨hℓV, hℓZ⟩ := mem_sdiff.1 hℓ
    have hℓF : ℓ ∈ FV Q V := by
      by_contra hF
      exact hℓZ (h (mem_sdiff.2 ⟨hℓV, hF⟩))
    exact (mem_filter.1 hℓF).2 ℓ' hℓ'
  · intro h ℓ hℓ
    obtain ⟨hℓV, hℓF⟩ := mem_sdiff.1 hℓ
    by_contra hZ
    exact hℓF (mem_filter.2 ⟨hV hℓV, h ℓ (mem_sdiff.2 ⟨hℓV, hZ⟩)⟩)

/-! ### The sets `𝓑_V` (Section 4.2) -/

section BV

variable {η : OutStr L} {V : Finset (Fin L)} {π : Cube L} {ℓ : Fin L}

/-- A cube of `𝓑_V` has a star at each level of `F_V`. -/
private lemma BV_star (hπ : π ∈ BV η V) (hℓ : ℓ ∈ FV (innerSetO η) V) : π ℓ = CubeSymbol.star :=
  ((mem_filter.1 hπ).2 ℓ).1 hℓ

/-- A cube of `𝓑_V` has `P₀` at each level of `V ∖ F_V`. -/
private lemma BV_P0 (hπ : π ∈ BV η V) (hℓ : ℓ ∈ V \ FV (innerSetO η) V) :
    π ℓ = CubeSymbol.term Term.P0 :=
  ((mem_filter.1 hπ).2 ℓ).2.1 hℓ

/-- A cube of `𝓑_V` has one of the nine terms `P_ij` at each level of `Q ∖ V`. -/
private lemma BV_nine (hπ : π ∈ BV η V) (hℓ : ℓ ∈ innerSetO η \ V) :
    ∃ i j, π ℓ = CubeSymbol.term (Term.P i j) :=
  ((mem_filter.1 hπ).2 ℓ).2.2.1 hℓ

/-- A cube of `𝓑_V` has the term of the private leaf of `η` at each level outside `Q`. -/
private lemma BV_outside (hπ : π ∈ BV η V) (hℓ : ℓ ∉ innerSetO η) :
    π ℓ = CubeSymbol.term (privateLeaf η ℓ) :=
  ((mem_filter.1 hπ).2 ℓ).2.2.2 hℓ

/-- Every level is of one of the four kinds in the definition of `𝓑_V`. -/
private lemma level_cases (Q V : Finset (Fin L)) (ℓ : Fin L) :
    ℓ ∈ FV Q V ∨ ℓ ∈ V \ FV Q V ∨ ℓ ∈ Q \ V ∨ ℓ ∉ Q := by
  simp only [mem_sdiff]
  tauto

/-- The stars of a cube of `𝓑_V` are at the levels of `F_V`. -/
theorem BV_starLevels (hπ : π ∈ BV η V) : Cube.starLevels π = FV (innerSetO η) V := by
  ext ℓ
  rw [Cube.mem_starLevels]
  refine ⟨fun h => ?_, BV_star hπ⟩
  rcases level_cases (innerSetO η) V ℓ with hℓ | hℓ | hℓ | hℓ
  · exact hℓ
  · simp [BV_P0 hπ hℓ] at h
  · obtain ⟨i, j, hij⟩ := BV_nine hπ hℓ
    simp [hij] at h
  · simp [BV_outside hπ hℓ] at h

/-- The symbols `P₀` of a cube of `𝓑_V` are at the levels of `V ∖ F_V`. -/
theorem BV_P0Levels (hπ : π ∈ BV η V) : Cube.P0Levels π = V \ FV (innerSetO η) V := by
  ext ℓ
  rw [Cube.mem_P0Levels]
  refine ⟨fun h => ?_, BV_P0 hπ⟩
  rcases level_cases (innerSetO η) V ℓ with hℓ | hℓ | hℓ | hℓ
  · simp [BV_star hπ hℓ] at h
  · exact hℓ
  · obtain ⟨i, j, hij⟩ := BV_nine hπ hℓ
    simp [hij] at h
  · rw [BV_outside hπ hℓ] at h
    exact absurd (CubeSymbol.term.inj h) (privateLeaf_ne_P0 hℓ)

/-- The levels at which a cube of `𝓑_V` has a star or `P₀` are those of `V`. -/
theorem BV_starLevels_union_P0Levels (hπ : π ∈ BV η V) :
    Cube.starLevels π ∪ Cube.P0Levels π = V := by
  rw [BV_starLevels hπ, BV_P0Levels hπ, union_sdiff_of_subset (FV_subset _ _)]

/-- Two cubes of `𝓑_V` with the same symbols at the levels of `Q ∖ V` are equal. -/
private lemma BV_ext {π' : Cube L} (hπ : π ∈ BV η V) (hπ' : π' ∈ BV η V)
    (h : ∀ ℓ ∈ innerSetO η \ V, π ℓ = π' ℓ) : π = π' := by
  funext ℓ
  rcases level_cases (innerSetO η) V ℓ with hℓ | hℓ | hℓ | hℓ
  · rw [BV_star hπ hℓ, BV_star hπ' hℓ]
  · rw [BV_P0 hπ hℓ, BV_P0 hπ' hℓ]
  · exact h ℓ hℓ
  · rw [BV_outside hπ hℓ, BV_outside hπ' hℓ]

/-- At a level of `Q ∖ V`, a cube of `𝓑_V` has the term of each of its leaves. -/
private lemma BV_eq_term_of_leaf (hπ : π ∈ BV η V) {τ : Leaf L} (hτ : τ ∈ Cube.leaves π)
    (hℓ : ℓ ∈ innerSetO η \ V) : π ℓ = CubeSymbol.term (τ ℓ) := by
  obtain ⟨i, j, hij⟩ := BV_nine hπ hℓ
  rw [hij, Cube.eq_of_mem_leaves hτ hij]

end BV

/-- The symbols allowed at level `ℓ` in a cube of `𝓑_V`. -/
private def allowed (η : OutStr L) (V : Finset (Fin L)) (ℓ : Fin L) : Finset CubeSymbol :=
  univ.filter fun s =>
    (ℓ ∈ FV (innerSetO η) V → s = CubeSymbol.star) ∧
    (ℓ ∈ V \ FV (innerSetO η) V → s = CubeSymbol.term Term.P0) ∧
    (ℓ ∈ innerSetO η \ V → ∃ i j, s = CubeSymbol.term (Term.P i j)) ∧
    (ℓ ∉ innerSetO η → s = CubeSymbol.term (privateLeaf η ℓ))

/-- `𝓑_V` is the set of all cubes with an allowed symbol at every level. -/
private lemma BV_eq_piFinset (η : OutStr L) (V : Finset (Fin L)) :
    BV η V = Fintype.piFinset (allowed η V) := by
  ext π
  simp [BV, allowed, Fintype.mem_piFinset]

/-- Nine symbols are allowed at a level of `Q ∖ V`, and one at every other level. -/
private lemma card_allowed (η : OutStr L) (V : Finset (Fin L)) (hV : V ⊆ innerSetO η)
    (ℓ : Fin L) : (allowed η V ℓ).card = if ℓ ∈ innerSetO η \ V then 9 else 1 := by
  have hnine :
      (univ.filter fun s : CubeSymbol => ∃ i j, s = CubeSymbol.term (Term.P i j)).card = 9 := by
    decide
  have hFV := @FV_subset L (innerSetO η) V ℓ
  have hVQ := @hV ℓ
  unfold allowed
  by_cases hF : ℓ ∈ FV (innerSetO η) V
  · simp [hF, hFV hF, hVQ (hFV hF), filter_eq']
  by_cases hℓV : ℓ ∈ V
  · simp [hF, hℓV, hVQ hℓV, filter_eq']
  by_cases hℓQ : ℓ ∈ innerSetO η
  · simp [hF, hℓV, hℓQ, hnine]
  · simp [hF, hℓV, hℓQ, filter_eq']

/-- Section 4.2: `𝓑_V` is "the set of the 9^t cubes π with" the symbols above. -/
theorem card_BV (m t : ℕ) (ht : t ≤ m) (η : OutStr L) (hη : (innerSetO η).card = m)
    (V : Finset (Fin L)) (hV : V ∈ Vsets m t η) : (BV η V).card = 9 ^ t := by
  obtain ⟨hVQ, hVc⟩ := mem_powersetCard.1 hV
  rw [BV_eq_piFinset η V, Fintype.card_piFinset]
  simp only [card_allowed η V hVQ]
  rw [prod_ite_mem_const, one_pow, mul_one, card_sdiff_of_subset hVQ, hη, hVc,
    Nat.sub_sub_self ht]

/-- Section 4.2: "Every cube in 𝓑_V is a box: it satisfies condition (i) of the definition because
it has |V| = m - t symbols P₀ or stars, and condition (ii) because its stars are below its symbols
P₀, since F_V is an initial segment of Q." -/
theorem BV_isBox {m t : ℕ} {η : OutStr L} {V : Finset (Fin L)} (hV : V ∈ Vsets m t η) {π : Cube L}
    (hπ : π ∈ BV η V) : IsBox m t π := by
  obtain ⟨hVQ, hVc⟩ := mem_powersetCard.1 hV
  rw [IsBox, BV_starLevels hπ, BV_P0Levels hπ, add_comm,
    card_sdiff_add_card_eq_card (FV_subset _ _)]
  refine ⟨hVc.le, fun ℓ hℓ ℓ' hℓ' => ?_⟩
  -- otherwise `ℓ' ≤ ℓ` would be a level of the initial segment `F_V`
  obtain ⟨hℓ'V, hℓ'F⟩ := mem_sdiff.1 hℓ'
  by_contra hlt
  exact hℓ'F (mem_FV_of_le hℓ (hVQ hℓ'V) (not_lt.1 hlt))

/-- The sets `𝓑_V` for different `V` are disjoint, so that the double sum `∑_V ∑_{π ∈ 𝓑_V}` of Lemma
28 runs over each box of `⋃_V 𝓑_V` once. -/
theorem BV_pairwiseDisjoint (η : OutStr L) (s : Set (Finset (Fin L))) :
    s.PairwiseDisjoint (BV η) :=
  -- a cube of `𝓑_V` determines `V`
  fun _ _ _ _ hne => disjoint_left.2 fun _ hπ hπ' =>
    hne ((BV_starLevels_union_P0Levels hπ).symm.trans (BV_starLevels_union_P0Levels hπ'))

/-- If `τ` contributes to `η` and `V ∖ F_V ⊆ Z ⊆ V`, then `τ` with stars at the levels of `F_V` is a
cube of `𝓑_V`. -/
private lemma starAt_mem_BV {η : OutStr L} {V : Finset (Fin L)} {τ : Leaf L}
    (hτ : Leaf.Contributes τ η) (hVZ : V \ FV (innerSetO η) V ⊆ Zof (innerSetO η) τ)
    (hZV : Zof (innerSetO η) τ ⊆ V) : Cube.starAt (FV (innerSetO η) V) τ ∈ BV η V := by
  refine mem_filter.2
    ⟨mem_univ _, fun ℓ => ⟨fun hF => if_pos hF, fun hVF => ?_, fun hQV => ?_, fun hQ => ?_⟩⟩
  · -- at a level of `V ∖ F_V`, which is a level of `Z`, the leaf chooses `P₀`
    rw [Cube.starAt, if_neg (mem_sdiff.1 hVF).2, (mem_filter.1 (hVZ hVF)).2]
  · -- at a level of `Q ∖ V`, which is not a level of `Z`, the leaf chooses another term
    obtain ⟨hQ, hV⟩ := mem_sdiff.1 hQV
    rw [Cube.starAt, if_neg fun hF => hV (FV_subset _ _ hF)]
    cases hterm : τ ℓ with
    | P i j => exact ⟨i, j, rfl⟩
    | P0 => exact absurd (hZV (mem_filter.2 ⟨hQ, hterm⟩)) hV
  · -- outside `Q` the leaf agrees with the private leaf
    rw [Cube.starAt, if_neg fun hF : ℓ ∈ FV (innerSetO η) V => hQ (mem_filter.1 hF).1,
      (contributes_iff_eq_privateLeaf η τ).1 hτ ℓ hQ]

/-- Section 4.2: the box of a leaf `τ` of order at least `t` contributing to `η`: "The box of τ then
agrees with τ everywhere, except that it has a star at every level of Q below the level where we
stopped", these levels being those of `F_V` for the `V` of `τ`. -/
def boxOfLeaf (m t : ℕ) (η : OutStr L) (τ : Leaf L) : Cube L :=
  Cube.starAt (FV (innerSetO η) (Vof m t (innerSetO η) (Zof (innerSetO η) τ))) τ

/-- A leaf is a leaf of its box. -/
theorem mem_leaves_boxOfLeaf (m t : ℕ) (η : OutStr L) (τ : Leaf L) :
    τ ∈ Cube.leaves (boxOfLeaf m t η τ) :=
  Cube.mem_leaves_starAt _ τ

/-- Section 4.2: "When V is the set defined above from a leaf τ, the box of τ is the one in 𝓑_V with
the terms of τ at the levels of Q ∖ V": it is a cube of `𝓑_V`, for the set `V` of `τ`. -/
theorem boxOfLeaf_mem_BV (m t : ℕ) {η : OutStr L} {τ : Leaf L} (hτ : Leaf.Contributes τ η) :
    boxOfLeaf m t η τ ∈ BV η (Vof m t (innerSetO η) (Zof (innerSetO η) τ)) :=
  starAt_mem_BV hτ
    ((sdiff_FV_subset_iff (Vof_subset m t (Zof_subset _ τ))).2 (Vof_sdiff_lt m t _ _))
    subset_union_left

/-- Section 4.2: "A leaf contributing to w that chooses P₀ at the set Z of levels is a leaf of a box
of 𝓑_V if and only if it chooses P₀ at every level of V ∖ F_V and at no level of Q ∖ V, that is, V ∖
F_V ⊆ Z ⊆ V". -/
theorem exists_mem_BV_leaf_iff {η : OutStr L} {V : Finset (Fin L)} (hV : V ⊆ innerSetO η)
    {τ : Leaf L} (hτ : Leaf.Contributes τ η) :
    (∃ π ∈ BV η V, τ ∈ Cube.leaves π) ↔
      V \ FV (innerSetO η) V ⊆ Zof (innerSetO η) τ ∧ Zof (innerSetO η) τ ⊆ V := by
  constructor
  · rintro ⟨π, hπ, hτπ⟩
    refine ⟨fun ℓ hℓ => mem_filter.2 ⟨hV (mem_sdiff.1 hℓ).1, ?_⟩, fun ℓ hℓ => ?_⟩
    · exact Cube.eq_of_mem_leaves hτπ (BV_P0 hπ hℓ)
    · by_contra hℓV
      obtain ⟨hℓQ, hterm⟩ := mem_filter.1 hℓ
      obtain ⟨i, j, hij⟩ := BV_nine hπ (mem_sdiff.2 ⟨hℓQ, hℓV⟩)
      simp [Cube.eq_of_mem_leaves hτπ hij] at hterm
  · exact fun ⟨hVZ, hZV⟩ => ⟨_, starAt_mem_BV hτ hVZ hZV, Cube.mem_leaves_starAt _ τ⟩

/-- Section 4.2: "Furthermore, it is a leaf of exactly one of these boxes, namely, the one with its
terms at the levels of Q ∖ V." -/
theorem BV_leaf_unique {η : OutStr L} {V : Finset (Fin L)} {τ : Leaf L} {π π' : Cube L}
    (hπ : π ∈ BV η V) (hτπ : τ ∈ Cube.leaves π) (hπ' : π' ∈ BV η V) (hτπ' : τ ∈ Cube.leaves π') :
    π = π' :=
  BV_ext hπ hπ' fun _ hℓ =>
    (BV_eq_term_of_leaf hπ hτπ hℓ).trans (BV_eq_term_of_leaf hπ' hτπ' hℓ).symm

/-! ### Figure 10 -/

/-- Figure 10, for `m = 4` and `t = 2`: "these 6 · 81 = 486 = α₂ boxes contain each of the
α₂ + α₃ + α₄ = 9963 leaves of order at least 2". -/
theorem figure_10_counts :
    6 * 81 = 486 ∧ alpha 4 2 = 486 ∧ alpha 4 2 + alpha 4 3 + alpha 4 4 = 9963 := by
  refine ⟨by norm_num, ?_, ?_⟩ <;> simp [alpha, Nat.choose]

/-- Figure 10, the six rows, with the four levels `ℓ₁ < ℓ₂ < ℓ₃ < ℓ₄` of `Q` taken as
`0, 1, 2, 3`: the levels of `F_V`, which carry the stars; and the column "leaves per box" adds up,
over the 81 boxes of each row, to `81 · (10² + 10 + 10 + 1 + 1 + 1) = 9963`. (Here 81 and the powers
of ten are numerals.) -/
theorem figure_10_rows :
    FV (univ : Finset (Fin 4)) {0, 1} = {0, 1} ∧
      FV (univ : Finset (Fin 4)) {0, 2} = {0} ∧
      FV (univ : Finset (Fin 4)) {0, 3} = {0} ∧
      FV (univ : Finset (Fin 4)) {1, 2} = ∅ ∧
      FV (univ : Finset (Fin 4)) {1, 3} = ∅ ∧
      FV (univ : Finset (Fin 4)) {2, 3} = ∅ ∧
      81 * (10 ^ 2 + 10 + 10 + 1 + 1 + 1) = 9963 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by norm_num⟩ <;> decide

/-- Figure 10, column "sets Z of its leaves": the row `V` in which each set `Z` of at most
one level appears. (A set `Z` of two levels appears in the row `V = Z`; these six cases are not
written out.) -/
theorem figure_10_Vof :
    Vof 4 2 (univ : Finset (Fin 4)) ∅ = {0, 1} ∧
      Vof 4 2 (univ : Finset (Fin 4)) {0} = {0, 1} ∧
      Vof 4 2 (univ : Finset (Fin 4)) {1} = {0, 1} ∧
      Vof 4 2 (univ : Finset (Fin 4)) {2} = {0, 2} ∧
      Vof 4 2 (univ : Finset (Fin 4)) {3} = {0, 3} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-! ### Lemma 27 -/

/-- **Lemma 27**. "Let Q be a set of m levels, and let 0 ≤ t ≤ m. For every Z ⊆ Q
with |Z| ≤ m - t, there is exactly one set V ⊆ Q with |V| = m - t and V ∖ F_V ⊆ Z ⊆ V, namely Z
together with the m - t - |Z| lowest levels of Q ∖ Z." This set is `Vof m t Q Z`. -/
theorem lemma_27 {L : ℕ} (m t : ℕ) (ht : t ≤ m) (Q Z : Finset (Fin L)) (hQ : Q.card = m)
    (hZ : Z ⊆ Q) (hZc : Z.card ≤ m - t) (V : Finset (Fin L)) :
    (V ⊆ Q ∧ V.card = m - t ∧ V \ FV Q V ⊆ Z ∧ Z ⊆ V) ↔ V = Vof m t Q Z := by
  constructor
  · rintro ⟨hVQ, hVc, hVZ, hZV⟩
    -- "Q ∖ Z is the disjoint union of V ∖ Z and Q ∖ V", and `V ∖ Z` lies below `Q ∖ V`,
    -- so "V ∖ Z consists of the lowest levels of Q ∖ Z".
    have hrest : (Q \ Z) \ (V \ Z) = Q \ V := sdiff_sdiff_sdiff_cancel_right hZV
    have hlow := eq_lowest_of_lt (sdiff_subset_sdiff hVQ (le_refl Z))
      (hrest ▸ (sdiff_FV_subset_iff hVQ).1 hVZ)
    rw [card_sdiff_of_subset hZV, hVc] at hlow
    rw [Vof, ← hlow, union_sdiff_of_subset hZV]
  · rintro rfl
    have hVQ := Vof_subset m t hZ
    exact ⟨hVQ, card_Vof ht hQ hZ hZc, (sdiff_FV_subset_iff hVQ).2 (Vof_sdiff_lt m t Q Z),
      subset_union_left⟩

/-! ### Lemma 28 -/

/-- **Lemma 28**, first sentence, first half. "Let w be an output string, with inner set
Q. The leaves of order at least t contributing to w are exactly the leaves of the boxes in ⋃_V 𝓑_V,
the union over all V ⊆ Q with |V| = m - t". -/
theorem lemma_28_leaves {L : ℕ} (m t : ℕ) (ht : t ≤ m) (η : OutStr L) (hη : (innerSetO η).card = m)
    (τ : Leaf L) :
    (Leaf.Contributes τ η ∧ (t : ℤ) ≤ order m τ) ↔
      ∃ π ∈ (Vsets m t η).biUnion (BV η), τ ∈ Cube.leaves π := by
  constructor
  · -- "Conversely, a leaf τ contributing to w, of order at least t," is a leaf of its box.
    rintro ⟨hτ, hord⟩
    refine ⟨boxOfLeaf m t η τ, mem_biUnion.2 ⟨_, mem_powersetCard.2 ?_, boxOfLeaf_mem_BV m t hτ⟩,
      mem_leaves_boxOfLeaf m t η τ⟩
    exact ⟨Vof_subset m t (Zof_subset _ τ),
      card_Vof ht hη (Zof_subset _ τ) (card_Zof_le hτ hord)⟩
  · -- "Every leaf of a box of 𝓑_V agrees with the private leaf of w outside Q, so it contributes
    -- to w", and a box only contains leaves of order at least `t`.
    rintro ⟨π, hπ, hτπ⟩
    obtain ⟨V, hV, hπV⟩ := mem_biUnion.1 hπ
    exact ⟨(contributes_iff_eq_privateLeaf η τ).2 fun ℓ hℓ =>
        Cube.eq_of_mem_leaves hτπ (BV_outside hπV hℓ),
      le_order_of_mem_leaves ht (BV_isBox hV hπV) hτπ⟩

/-- Proof of Lemma 28: "By Lemma 27, exactly one V satisfies this condition": if a leaf of order at
least `t` contributing to `η` is a leaf of a box of `𝓑_V`, then `V` is the set of the leaf. -/
private lemma eq_Vof_of_mem_leaves {m t : ℕ} (ht : t ≤ m) {η : OutStr L}
    (hη : (innerSetO η).card = m) {τ : Leaf L} (hτ : Leaf.Contributes τ η)
    (hord : (t : ℤ) ≤ order m τ) {V : Finset (Fin L)} (hV : V ∈ Vsets m t η) {π : Cube L}
    (hπ : π ∈ BV η V) (hτπ : τ ∈ Cube.leaves π) :
    V = Vof m t (innerSetO η) (Zof (innerSetO η) τ) := by
  obtain ⟨hVQ, hVc⟩ := mem_powersetCard.1 hV
  obtain ⟨hVZ, hZV⟩ := (exists_mem_BV_leaf_iff hVQ hτ).1 ⟨π, hπ, hτπ⟩
  exact (lemma_27 m t ht _ _ hη (Zof_subset _ τ) (card_Zof_le hτ hord) V).1 ⟨hVQ, hVc, hVZ, hZV⟩

/-- **Lemma 28**, first sentence, second half: "and each of them is a leaf of exactly one
of these boxes." -/
theorem lemma_28_unique {L : ℕ} (m t : ℕ) (ht : t ≤ m) (η : OutStr L) (hη : (innerSetO η).card = m)
    (τ : Leaf L) (hτ : Leaf.Contributes τ η) (hord : (t : ℤ) ≤ order m τ) :
    ∃! π : Cube L, π ∈ (Vsets m t η).biUnion (BV η) ∧ τ ∈ Cube.leaves π := by
  obtain ⟨π, hπ, hτπ⟩ := (lemma_28_leaves m t ht η hη τ).1 ⟨hτ, hord⟩
  refine ⟨π, ⟨hπ, hτπ⟩, ?_⟩
  rintro π' ⟨hπ', hτπ'⟩
  -- the two boxes belong to the same `V`, and `𝓑_V` has only one box with the leaf `τ`
  obtain ⟨V, hV, hπV⟩ := mem_biUnion.1 hπ
  obtain ⟨V', hV', hπV'⟩ := mem_biUnion.1 hπ'
  obtain rfl : V' = V := (eq_Vof_of_mem_leaves ht hη hτ hord hV' hπV' hτπ').trans
    (eq_Vof_of_mem_leaves ht hη hτ hord hV hπV hτπ).symm
  exact BV_leaf_unique hπV' hτπ' hπV hτπ

/-- The equation of Lemma 28 for an arbitrary function `g` of the leaves in the place of the
products: the sum of `g` over the leaves contributing to `η` is the sum over the leaves of order
below `t` plus the sum over the leaves of the boxes. -/
theorem Lemma28.sum_contributing {G : Type*} [AddCommMonoid G] (m t : ℕ) (ht : t ≤ m)
    (η : OutStr L) (hη : (innerSetO η).card = m) (g : Leaf L → G) :
    ∑ τ : Leaf L with Leaf.Contributes τ η, g τ =
      ∑ τ ∈ lowLeaves m t η, g τ + ∑ V ∈ Vsets m t η, ∑ π ∈ BV η V, ∑ τ ∈ Cube.leaves π, g τ := by
  have hdisjoint :
      (((Vsets m t η).biUnion (BV η) : Finset (Cube L)) : Set (Cube L)).PairwiseDisjoint
        Cube.leaves := by
    intro π hπ π' hπ' hne
    rw [Function.onFun, disjoint_left]
    intro τ hτ hτ'
    obtain ⟨hc, hord⟩ := (lemma_28_leaves m t ht η hη τ).2 ⟨π, hπ, hτ⟩
    exact hne ((lemma_28_unique m t ht η hη τ hc hord).unique ⟨hπ, hτ⟩ ⟨hπ', hτ'⟩)
  have hhigh : ((Vsets m t η).biUnion (BV η)).biUnion Cube.leaves =
      univ.filter fun τ : Leaf L => Leaf.Contributes τ η ∧ ¬ order m τ < (t : ℤ) := by
    ext τ
    rw [mem_biUnion, mem_filter, not_lt, ← lemma_28_leaves m t ht η hη τ]
    simp
  -- The sums over the sets `V`, the boxes and their leaves are one sum over the contributing leaves
  -- of order at least `t`; the contributing leaves split into those of order below `t` and these.
  rw [← sum_biUnion (BV_pairwiseDisjoint η _), ← sum_biUnion hdisjoint, hhigh, lowLeaves,
    ← filter_filter, ← filter_filter, sum_filter_add_sum_filter_not]

/-- **Lemma 28**, the displayed equation, for arbitrary input arrays: the sum of the products at the
leaves contributing to `η`, which is `Mult(a, b)[η]`, equals the sum over the leaves of order below
`t` plus the sum of the values of the boxes. See `lemma_28` for the form with `(X_Q Y_Q)[η]` on the
left. -/
theorem Lemma28.Mult_eq_querySum (m t : ℕ) (ht : t ≤ m) (a : LeftStr L → ℤ) (b : RightStr L → ℤ)
    (η : OutStr L) (hη : (innerSetO η).card = m) : Mult a b η = querySum m t a b η :=
  Lemma28.sum_contributing m t ht η hη fun τ => Phi τ a * Psi τ b

/-- **Lemma 28**, the displayed equation. "Hence (X_Q Y_Q)[w] = ∑_{τ contributing to w, of
order < t} Φ_τ(a) Ψ_τ(b) + ∑_{V ⊆ Q, |V| = m - t} ∑_{π ∈ 𝓑_V} val(π)", for the input arrays `a`, `b`
built from the matrices `X_Q`, `Y_Q` as in Section 2.3.3. The right-hand side is `querySum`. -/
theorem lemma_28 {L : ℕ} (m t : ℕ) (ht : t ≤ m) (X : Finset (Fin L) → LeftMat L m)
    (Y : Finset (Fin L) → RightMat L m) (η : OutStr L) (hη : (innerSetO η).card = m) :
    (X (innerSetO η) * Y (innerSetO η)) (rowO η hη) (colO η hη) =
      querySum m t (arrayL m X) (arrayR m Y) η := by
  rw [← lemma_9 X Y η hη, Lemma28.Mult_eq_querySum m t ht _ _ η hη]

/-- The terms of the sum of Lemma 28 stand for the `10^m` leaves contributing to `η`, each of them
once: one leaf for each product, and its leaves for each box. The bound on the partial sums of a
query (word size, the proof of Theorem 30) rests on this count. -/
theorem Lemma28.card_leaves (m t : ℕ) (ht : t ≤ m) (η : OutStr L)
    (hη : (innerSetO η).card = m) :
    (lowLeaves m t η).card + ∑ π ∈ (Vsets m t η).biUnion (BV η), (Cube.leaves π).card = 10 ^ m := by
  have hsplit := Lemma28.sum_contributing m t ht η hη fun _ => 1
  rw [← card_eq_sum_ones, card_filter_contributes η hη] at hsplit
  rw [hsplit, sum_biUnion (BV_pairwiseDisjoint η _)]
  simp

/-- The leaves of order below `t` contributing to `η`, sorted by their order, which is at least 0.
-/
private lemma lowLeaves_eq_biUnion (m t : ℕ) (η : OutStr L) (hη : (innerSetO η).card = m) :
    lowLeaves m t η = (range t).biUnion fun d =>
      univ.filter fun τ : Leaf L => Leaf.Contributes τ η ∧ order m τ = d := by
  ext τ
  simp only [lowLeaves, mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
  constructor
  · rintro ⟨hτ, hlt⟩
    have hnonneg := order_nonneg hη hτ
    exact ⟨(order m τ).toNat, by omega, hτ, (Int.toNat_of_nonneg hnonneg).symm⟩
  · rintro ⟨d, hd, hτ, heq⟩
    exact ⟨hτ, by omega⟩

/-- **Lemma 28**, last line: "a sum of ∑_{d=0}^{t-1} α_d products and α_t values of
boxes."  The third clause says that these α_t cubes are different, that is, that the sets 𝓑_V are
disjoint; Section 4.2 has it in the words "w has exactly α_t boxes". -/
theorem lemma_28_counts {L : ℕ} (m t : ℕ) (ht : t ≤ m) (η : OutStr L)
    (hη : (innerSetO η).card = m) :
    (lowLeaves m t η).card = ∑ d ∈ range t, alpha m d ∧
      ∑ V ∈ Vsets m t η, (BV η V).card = alpha m t ∧
      ((Vsets m t η).biUnion (BV η)).card = alpha m t := by
  -- "there are binom(m, m-t) sets V with 9^t boxes each"
  have hsum : ∑ V ∈ Vsets m t η, (BV η V).card = alpha m t := by
    rw [sum_congr rfl fun V hV => card_BV m t ht η hη V hV, sum_const, Vsets,
      card_powersetCard, hη, Nat.choose_symm ht, smul_eq_mul, alpha]
  refine ⟨?_, hsum, ?_⟩
  · -- "α_d leaves of order d contribute to w"
    rw [lowLeaves_eq_biUnion m t η hη, card_biUnion]
    · exact sum_congr rfl fun d _ => sec2_card_contributing_of_order η hη d
    · intro d _ d' _ hne
      rw [Function.onFun, disjoint_left]
      intro τ hd hd'
      exact hne (by exact_mod_cast (mem_filter.1 hd).2.2.symm.trans (mem_filter.1 hd').2.2)
  · rw [card_biUnion (BV_pairwiseDisjoint η _), hsum]

/-- Section 4.2, on the cubes of 𝓑_V, which Lemma 28 calls "the boxes in ⋃_V 𝓑_V": "Every cube in
𝓑_V is a box: it satisfies condition (i) of the definition because it has |V| = m - t symbols P₀ or
stars, and condition (ii) because its stars are below its symbols P₀, since F_V is an initial
segment of Q."  Moreover "a box of 𝓑_V has stars at the levels of F_V", so it is one of the boxes
with |F_V| stars (`boxesWithStars`). -/
theorem lemma_28_boxes {L : ℕ} (m t : ℕ) (η : OutStr L) (V : Finset (Fin L)) (hV : V ∈ Vsets m t η)
    (π : Cube L) (hπ : π ∈ BV η V) : π ∈ boxesWithStars L m t (FV (innerSetO η) V).card :=
  mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, BV_isBox hV hπ⟩, by rw [BV_starLevels hπ]⟩

end ThreeSumApsp

end
end

section

/-!
# The boxes of an output string, from its leaves of order exactly `t` (Section 4.2)

Let `η` be an output string (the paper's w) with inner set `Q` of `m` levels. The boxes of `η` are
the cubes of the sets `𝓑_V`, over all `V ⊆ Q` with `|V| = m - t`. This file proves two passages of
the running text of Section 4.2 about them.

* *Every box of `η` has exactly `m - t` symbols that are `P₀` or stars*
  (`card_starLevels_add_card_P0Levels`).
* *The second description.* Take a leaf of order exactly `t` contributing to `η` and replace its
  `P₀` by a star at every level of `Q` below the lowest level of `Q` at which it chooses another
  term, or at every level of `Q` if `t = 0` (`starBelow`). For such a leaf this is the box of the
  leaf (`boxOfLeaf_eq_starBelow`), so it is a box of `η` (`starBelow_mem`). Replacing the stars with
  `P₀` gives the leaf back (`starsToP0_starBelow`), and it turns every box of `η` into a leaf of
  order exactly `t` contributing to `η` (`starsToP0_of_mem`). So each box of `η` arises exactly once
  (`existsUnique_starBelow_eq`).
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

variable {L m t : ℕ} {η : OutStr L} {τ : Leaf L}

/-- Section 4.2: "the boxes of an output string all have exactly m - t symbols that are P₀ or
stars." -/
theorem card_starLevels_add_card_P0Levels {π : Cube L} (hπ : π ∈ (Vsets m t η).biUnion (BV η)) :
    (Cube.starLevels π).card + (Cube.P0Levels π).card = m - t := by
  obtain ⟨V, hV, hπV⟩ := mem_biUnion.1 hπ
  rw [← card_union_of_disjoint (Cube.disjoint_starLevels_P0Levels π),
    BV_starLevels_union_P0Levels hπV, (mem_powersetCard.1 hV).2]

/-- Section 4.2, for a leaf `τ` of order exactly `t` contributing to `η`: "consider the lowest level
of Q at which it chooses a term other than P₀, and replace its P₀ by a star at every lower level of
Q (or at every level of Q, if t = 0)." With `Z` the set of the levels of `Q` at which `τ` chooses
`P₀`, these lower levels are those of `F_Z`, which is all of `Q` if `Z = Q`. -/
def starBelow (η : OutStr L) (τ : Leaf L) : Cube L :=
  Cube.starAt (FV (innerSetO η) (Zof (innerSetO η) τ)) τ

/-- A leaf of order exactly `t` contributing to `η` chooses `P₀` at exactly `m - t` levels. -/
private lemma card_Zof_eq (hτ : Leaf.Contributes τ η) (hord : order m τ = t) :
    (Zof (innerSetO η) τ).card = m - t := by
  have := order_eq_sub_card_Zof m η τ hτ
  omega

/-- A set `Z` of `m - t` levels needs no padding: `V = Z`. -/
private lemma Vof_eq_self (Q Z : Finset (Fin L)) (hZ : Z.card = m - t) : Vof m t Q Z = Z := by
  simp [Vof, lowest, hZ]

/-- For a leaf of order exactly `t` contributing to `η`, the cube of the second description is the
box of the leaf. -/
theorem boxOfLeaf_eq_starBelow (hτ : Leaf.Contributes τ η) (hord : order m τ = t) :
    boxOfLeaf m t η τ = starBelow η τ := by
  rw [boxOfLeaf, starBelow, Vof_eq_self _ _ (card_Zof_eq hτ hord)]

/-- A leaf is a leaf of the cube of the second description. -/
theorem mem_leaves_starBelow (η : OutStr L) (τ : Leaf L) : τ ∈ Cube.leaves (starBelow η τ) :=
  Cube.mem_leaves_starAt _ τ

/-- Section 4.2: "The result is a box of w". -/
theorem starBelow_mem (hτ : Leaf.Contributes τ η) (hord : order m τ = t) :
    starBelow η τ ∈ (Vsets m t η).biUnion (BV η) := by
  have hmem := boxOfLeaf_mem_BV m t hτ
  rw [boxOfLeaf_eq_starBelow hτ hord, Vof_eq_self _ _ (card_Zof_eq hτ hord)] at hmem
  exact mem_biUnion.2 ⟨_, mem_powersetCard.2 ⟨filter_subset _ _, card_Zof_eq hτ hord⟩, hmem⟩

/-- The stars of `starBelow η τ` stand where `τ` chooses `P₀`, so replacing them with `P₀` gives `τ`
back. -/
theorem starsToP0_starBelow (η : OutStr L) (τ : Leaf L) : Cube.starsToP0 (starBelow η τ) = τ :=
  Cube.starsToP0_starAt fun _ hℓ => mem_P0Levels.2 (mem_filter.1 (FV_subset _ _ hℓ)).2

/-- Replacing the stars of a box of `η` with `P₀` gives a leaf of order exactly `t` contributing to
`η`. -/
theorem starsToP0_of_mem (ht : t ≤ m) (hη : (innerSetO η).card = m) {π : Cube L}
    (hπ : π ∈ (Vsets m t η).biUnion (BV η)) :
    Leaf.Contributes (Cube.starsToP0 π) η ∧ order m (Cube.starsToP0 π) = t := by
  refine ⟨((lemma_28_leaves m t ht η hη _).2 ⟨π, hπ, Cube.starsToP0_mem_leaves π⟩).1, ?_⟩
  rw [order, card_P0Levels_starsToP0, card_starLevels_add_card_P0Levels hπ]
  omega

/-- Section 4.2: "each box of w arises exactly once in this way", from the leaves of order exactly
`t` contributing to `η`. -/
theorem existsUnique_starBelow_eq (ht : t ≤ m) (hη : (innerSetO η).card = m) {π : Cube L}
    (hπ : π ∈ (Vsets m t η).biUnion (BV η)) :
    ∃! τ : Leaf L, (Leaf.Contributes τ η ∧ order m τ = t) ∧ starBelow η τ = π := by
  obtain ⟨hτ, hord⟩ := starsToP0_of_mem ht hη hπ
  refine ⟨Cube.starsToP0 π, ⟨⟨hτ, hord⟩, ?_⟩, ?_⟩
  · -- both are boxes of `η` with this leaf, and by Lemma 28 there is only one
    exact (lemma_28_unique m t ht η hη _ hτ hord.ge).unique
      ⟨starBelow_mem hτ hord, mem_leaves_starBelow η _⟩ ⟨hπ, Cube.starsToP0_mem_leaves π⟩
  · rintro τ ⟨-, rfl⟩
    exact (starsToP0_starBelow η τ).symm

end ThreeSumApsp

end
end

section

/-!
# Lemma 29: the number of boxes, and their values (Section 4.3)

*The count* (`lemma_29_count`): there are at most `(m+1) ∑_{d=t}^{m} β_d` boxes. A box with `f`
symbols `P₀` or stars is a leaf with `f` symbols `P₀` in which the `e` lowest of them have been
turned into stars, for some `e ≤ f`. So these boxes correspond to the pairs of such a leaf and a
number `e ≤ f`, there are `(f+1) β_{m-f}` of them (`Lemma29.card_filter`), and we sum over
`f ≤ m - t`.

*The values* (`lemma_29_values`): the dynamic program `dpValue`, run on the two encodings of a tile,
returns the value of every box. This is an induction on the number of stars. The boxes without stars
are leaves (`Lemma29.no_stars`), and their values are products of two encoded numbers
(`Lemma29.val_ofLeaf`). Replacing the highest star of a box by the ten terms gives ten boxes with
one star fewer (`lemma_29_split`), whose values add up to the value of the box
(`Lemma29.recurrence`).
-/

public section

open Finset

namespace ThreeSumApsp

/-- Membership in the set of all boxes. -/
@[simp]
theorem mem_boxes {L m t : ℕ} {π : Cube L} : π ∈ boxes L m t ↔ IsBox m t π := by
  simp [boxes]

/-- Membership in the set of the boxes with `e` stars. -/
@[simp]
theorem mem_boxesWithStars {L m t e : ℕ} {π : Cube L} :
    π ∈ boxesWithStars L m t e ↔ IsBox m t π ∧ (Cube.starLevels π).card = e := by
  simp [boxesWithStars, boxes]

/-! ### The count -/

/-- For `f ≤ m ≤ L`, the number of leaves that choose `P₀` at exactly `f` levels is `β_{m-f}`
(Section 2.4.3). -/
private lemma card_leaves_P0 {L m f : ℕ} (hmL : m ≤ L) (hf : f ≤ m) :
    (univ.filter fun τ : Leaf L => (P0Levels τ).card = f).card = beta L m (m - f) := by
  rw [← card_filter_order_eq hmL (m - f) (Nat.sub_le _ _)]
  congr 1
  ext τ
  rw [mem_filter, mem_filter, order]
  simp only [mem_univ, true_and]
  omega

/-- Proof of Lemma 29, "The count": "There are hence (f+1) binom(L, f) 9^{L-f} = (f+1) β_{m-f} such
boxes", namely boxes with `f` symbols `P₀` or stars, for `f ≤ m - t`. -/
theorem Lemma29.card_filter (L m t f : ℕ) (hmL : m ≤ L) (hf : f ≤ m - t) :
    ((boxes L m t).filter fun π => (Cube.starLevels π).card + (Cube.P0Levels π).card = f).card
      = (f + 1) * beta L m (m - f) := by
  -- The pairs of a leaf with `f` symbols `P₀` and a number `e ≤ f`.
  have hpairs : ((univ.filter fun τ : Leaf L => (P0Levels τ).card = f) ×ˢ range (f + 1)).card
      = (f + 1) * beta L m (m - f) := by
    rw [card_product, card_leaves_P0 hmL (by omega), card_range, mul_comm]
  have hpair : ∀ p ∈ (univ.filter fun τ : Leaf L => (P0Levels τ).card = f) ×ˢ range (f + 1),
      (P0Levels p.1).card = f ∧ p.2 < f + 1 := fun p hp =>
    ⟨(mem_filter.1 (mem_product.1 hp).1).2, mem_range.1 (mem_product.1 hp).2⟩
  -- A box goes to "the leaf we get by replacing its stars with P₀" and the number of its stars;
  -- a pair goes to the cube obtained "by turning the e lowest symbols P₀ of that leaf into stars".
  rw [← hpairs]
  refine card_bij' (fun π _ => (Cube.starsToP0 π, (Cube.starLevels π).card))
    (fun p _ => starLowest p.2 p.1) (fun π hπ => ?_) (fun p hp => ?_) (fun π hπ => ?_)
    fun p hp => ?_
  · -- the pair of such a box is such a pair
    have hf := (mem_filter.1 hπ).2
    simp only [mem_product, mem_filter, mem_univ, true_and, mem_range,
      card_P0Levels_starsToP0]
    omega
  · -- the cube of such a pair is such a box: its leaf is the leaf of the pair
    obtain ⟨hτ, -⟩ := hpair p hp
    rw [mem_filter, mem_boxes, ← card_P0Levels_starsToP0, starsToP0_starLowest]
    exact ⟨isBox_starLowest m t p.2 p.1 (by omega), hτ⟩
  · -- from a box to its pair and back
    exact (eq_starLowest_starsToP0 π (mem_boxes.1 (mem_filter.1 hπ).1).2).symm
  · -- from a pair `(τ, e)` to its cube and back: the cube has `min e f = e` stars
    obtain ⟨hτ, he⟩ := hpair p hp
    rw [starsToP0_starLowest, starLevels_starLowest, card_lowest, hτ,
      min_eq_left (by omega)]

/-- **Lemma 29**, first sentence.  "There are at most (m+1) ∑_{d=t}^{m} β_d boxes." -/
theorem lemma_29_count (L m t : ℕ) (hL : 10 * m ≤ L) (ht : t ≤ m) :
    (boxes L m t).card ≤ (m + 1) * ∑ d ∈ Finset.Icc t m, beta L m d := by
  -- Sort the boxes by the number `f ≤ m - t` of their symbols `P₀` or stars.
  have hsort : (boxes L m t).card = ∑ f ∈ range (m - t + 1),
      ((boxes L m t).filter
        fun π => (Cube.starLevels π).card + (Cube.P0Levels π).card = f).card := by
    refine card_eq_sum_card_fiberwise fun π hπ => ?_
    have hi := (mem_boxes.1 (mem_coe.1 hπ)).1
    simp only [coe_range, Set.mem_Iio]
    omega
  -- The order `d = m - f` runs from `t` to `m`.
  have hreflect : ∑ f ∈ range (m - t + 1), beta L m (m - f) = ∑ d ∈ Finset.Icc t m, beta L m d := by
    rw [range_eq_Ico, sum_Ico_reflect _ _ (by omega)]
    congr 1
    ext d
    simp only [mem_Ico, mem_Icc]
    omega
  -- "summing over f ≤ m - t gives the upper bound on the number of boxes", since `f + 1 ≤ m + 1`
  rw [hsort, ← hreflect, mul_sum]
  refine sum_le_sum fun f hf => ?_
  have hfm : f < m - t + 1 := mem_range.1 hf
  rw [Lemma29.card_filter L m t f (by omega) (by omega)]
  exact Nat.mul_le_mul_right _ (by omega)

/-! ### The values -/

/-- Proof of Lemma 29, "The values": "The boxes without stars are the leaves with at most m - t
symbols P₀". -/
theorem Lemma29.no_stars {L : ℕ} (m t : ℕ) (π : Cube L) :
    π ∈ boxesWithStars L m t 0 ↔ ∃ τ : Leaf L, (P0Levels τ).card ≤ m - t ∧ π = Cube.ofLeaf τ := by
  rw [mem_boxesWithStars]
  constructor
  · rintro ⟨hbox, hstar⟩
    refine ⟨Cube.starsToP0 π, ?_,
      Cube.eq_ofLeaf_of_starLevels_eq_empty π (card_eq_zero.1 hstar)⟩
    rw [card_P0Levels_starsToP0]
    exact hbox.1
  · rintro ⟨τ, hτ, rfl⟩
    rw [IsBox, Cube.starLevels_ofLeaf, Cube.P0Levels_ofLeaf]
    simpa using hτ

/-- Proof of Lemma 29, "The values": "the value of each of them is the product of its two numbers in
the encodings." -/
theorem Lemma29.val_ofLeaf {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (τ : Leaf L) :
    Cube.val a b (Cube.ofLeaf τ) = Phi τ a * Psi τ b := by
  rw [Cube.val, Cube.leaves_ofLeaf, sum_singleton, productAt]

/-- Proof of **Lemma 29**, "The values": "For a box π with e ≥ 1 stars, let ℓ be the highest
level at which π has a star. [...] each of these strings is again a box, with e - 1 stars."  The
strings are the `π[ℓ ← λ]`, and `e + 1` stands for the paper's `e`. -/
theorem lemma_29_split {L m t e : ℕ} {π : Cube L} (hπ : π ∈ boxesWithStars L m t (e + 1))
    (hne : (Cube.starLevels π).Nonempty) (lam : Term) :
    Cube.replace π ((Cube.starLevels π).max' hne) lam ∈ boxesWithStars L m t e := by
  obtain ⟨⟨hcount, hbelow⟩, hcard⟩ := mem_boxesWithStars.1 hπ
  have hstar : (Cube.starLevels (Cube.replace π ((Cube.starLevels π).max' hne) lam)).card = e := by
    rw [Cube.starLevels_replace, card_erase_of_mem (max'_mem _ hne), hcard,
      Nat.add_sub_cancel]
  have hP0 := Cube.P0Levels_replace_subset π ((Cube.starLevels π).max' hne) lam
  refine mem_boxesWithStars.2 ⟨⟨?_, fun k hk k' hk' => ?_⟩, hstar⟩
  · -- One star fewer (`hstar`, `hcard`) and at most one symbol `P₀` more (`hmore`), so (i) stays.
    have hmore := (card_le_card hP0).trans (card_insert_le _ _)
    omega
  · -- The new symbol is above the remaining stars, and so are the old symbols `P₀`, by (ii).
    rw [Cube.starLevels_replace, mem_erase] at hk
    rcases mem_insert.1 (hP0 hk') with hnew | hold
    · exact hnew ▸ lt_of_le_of_ne (le_max' _ k hk.2) hk.1
    · exact hbelow k hk.2 k' hold

/-- Proof of Lemma 29, "The values", the displayed recurrence: "val(π) = ∑_λ val(π[ℓ ← λ])", because
"The leaves of π are the leaves of the ten strings π[ℓ ← λ]". It holds for a star at any level `ℓ`
of any cube `π`. -/
theorem Lemma29.recurrence {L : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (π : Cube L)
    (ℓ : Fin L) (hℓ : π ℓ = CubeSymbol.star) :
    Cube.val a b π = ∑ lam : Term, Cube.val a b (Cube.replace π ℓ lam) := by
  unfold Cube.val
  rw [← sum_fiberwise (Cube.leaves π) (fun τ => τ ℓ)]
  refine sum_congr rfl fun lam _ => sum_congr ?_ fun _ _ => rfl
  ext τ
  rw [mem_filter, Cube.mem_leaves_replace hℓ]

/-- **Lemma 29**, second sentence, correctness: "Given the two encodings of a tile, we can compute
the values of all these boxes". The recurrence of the dynamic program of the proof (`dpValue`), run
on the two encodings, returns `val(π)` for every box `π` with `e` stars. That the ten strings π[ℓ ←
λ] are boxes with `e - 1` stars, so that their values can be looked up, is `lemma_29_split`. -/
theorem lemma_29_values (L m t e : ℕ) (a : LeftStr L → ℤ) (b : RightStr L → ℤ) (π : Cube L)
    (hπ : π ∈ boxesWithStars L m t e) :
    dpValue (encodingL a) (encodingR b) e π = Cube.val a b π := by
  induction e generalizing π with
  | zero =>
    obtain ⟨τ, -, rfl⟩ := (Lemma29.no_stars m t π).1 hπ
    rw [Lemma29.val_ofLeaf]
    -- by definition, the leaf of the cube `Cube.ofLeaf τ` is `τ`, and the encodings hold `Φ_τ(a)`
    -- and `Ψ_τ(b)`
    rfl
  | succ e ih =>
    have hne : (Cube.starLevels π).Nonempty :=
      card_pos.1 ((mem_boxesWithStars.1 hπ).2 ▸ Nat.succ_pos e)
    rw [dpValue, dif_pos hne,
      Lemma29.recurrence a b π _ (Cube.mem_starLevels.1 (max'_mem _ hne))]
    exact sum_congr rfl fun lam _ => ih _ (lemma_29_split hπ hne lam)

end ThreeSumApsp

end
end

section

/-!
# Equation (7) and Theorem 30: the data structure (Section 4.3)

The running times of Theorem 30 on the word RAM are `wordRam_theorem_30` and
`wordRam_theorem_30_wanted`; the expressions inside their `O(·)` are `cost8`, `cost9` and
`costQuery`. This file has the mathematics of the paper's proof, in the paper's order.

* *The decay rate.* `ρ = 9m/(L-m+1)` is less than 1 (`sec4_rho_lt_one`), the ratio `β_d/β_{d-1}` is
  at most `ρ` (`eq_7_ratio`), and so `β_d ≤ ρ^d M` (`eq_7`). This is equation (7).
* *Preprocessing: the count behind (8).* Here `sqrtKN0 L m` is `√K N₀`. Padding at most doubles `N`
  (`Theorem30.padding`; nothing else rests on this lemma). The list of subsets takes `K L ≤ 10^L`
  operations (`Theorem30.subsets`), which the last term of (8) absorbs
  (`Theorem30.subsets_absorbed`). There are at most `4N/(√K N₀)` bands (`Theorem30.bands`), with `N`
  the given size, by a slightly finer count than `K₀ ≥ √K/2` gives (`Theorem30.numBands_mul_le`);
  the input array of a band has at most `K N₀ D ≤ 7^L` nonzero entries
  (`Theorem30.K_mul_N0_mul_D_le`), and `L · 7^L ≤ 2 · 10^L` (`Theorem30.form_array`). There are at
  most `4N²/M` tiles (`Theorem30.tiles`) with at most `(m+1) ∑_{d ≥ t} β_d` boxes each (Lemma 29),
  and `∑_{d ≥ t} β_d ≤ M ρ^t/(1-ρ)` by (7) (`Theorem30.sum_beta`), which bounds the number of all
  boxes (`Theorem30.boxes_total`). The boxes (`Theorem30.boxes_cost`), the bands
  (`Theorem30.bands_cost`) and the list add up to at most a constant times the expression in (8)
  (`Theorem30.cost8_assembly`).
* *Query.* The sum of Lemma 28 for the output string of the position `(I, J)` is `(XY)[I, J]` by
  Section 2.4.4 (`Theorem30.query`). Each box of that sum is a box of the tile (`Theorem30.lookup`),
  and the dynamic program of Lemma 29 has stored its value (`dpValue_card_starLevels`); so the query
  returns `(XY)[I, J]` (`Theorem30.correct`). Expression (9) is `|W|` queries on top of (8)
  (`Theorem30.cost9_eq`).
* *Word size.* `10^L ≤ N^{5/2}` (`Theorem30.ten_pow_le`).

Here `N` is the given size throughout, and the padded size is `padN L m N`.
-/

@[expose] public section

open Finset

namespace ThreeSumApsp

/-! ### The decay rate `ρ` and equation (7) -/

/-- Section 4.3: `ρ = 9m/(L-m+1)` "is less than 1 since L ≥ 10m". -/
theorem sec4_rho_lt_one (L m : ℕ) (hL : 10 * m ≤ L) : rho L m < 1 := by
  have hL' : (10 : ℝ) * m ≤ L := by exact_mod_cast hL
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [rho, div_lt_one (by linarith)]
  linarith

/-- The decay rate `ρ` is not negative when `L ≥ 10m`. -/
theorem rho_nonneg {L m : ℕ} (hL : 10 * m ≤ L) : 0 ≤ rho L m := by
  have hL' : (10 : ℝ) * m ≤ L := by exact_mod_cast hL
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  exact div_nonneg (by positivity) (by linarith)

/-- The factor `ρ^t/(1 - ρ)` of (8) is not negative when `L ≥ 10m`. -/
theorem rho_pow_div_nonneg {L m : ℕ} (t : ℕ) (hL : 10 * m ≤ L) :
    0 ≤ rho L m ^ t / (1 - rho L m) :=
  div_nonneg (pow_nonneg (rho_nonneg hL) t) (sub_nonneg.2 (sec4_rho_lt_one L m hL).le)

/-- Equation (7), first half: for `1 ≤ d ≤ m`,
`β_d / β_{d-1} = 9(m-d+1)/(L-m+d) ≤ 9m/(L-m+1) = ρ`. -/
theorem eq_7_ratio (L m d : ℕ) (hL : 10 * m ≤ L) (hd1 : 1 ≤ d) (hdm : d ≤ m) :
    (beta L m d : ℝ) / (beta L m (d - 1) : ℝ)
        = 9 * ((m : ℝ) - (d : ℝ) + 1) / ((L : ℝ) - (m : ℝ) + (d : ℝ)) ∧
      9 * ((m : ℝ) - (d : ℝ) + 1) / ((L : ℝ) - (m : ℝ) + (d : ℝ)) ≤ rho L m := by
  have hL' : (10 : ℝ) * m ≤ L := by exact_mod_cast hL
  have hd1' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hdm' : (d : ℝ) ≤ m := by exact_mod_cast hdm
  constructor
  · -- the ratio was computed for (5), in the rational numbers
    have hratio := congrArg (fun q : ℚ => (q : ℝ))
      (eq_5_ratio (L := L) (m := m) (by omega) d hd1 hdm)
    push_cast at hratio
    exact hratio
  · -- the numerator is at most `9m` and the denominator at least `L - m + 1`
    exact div_le_div₀ (by positivity) (by linarith) (by linarith) (by linarith)

/-- Equation (7), second half: "so β_d ≤ ρ^d M" (for `0 ≤ d ≤ m`). -/
theorem eq_7 (L m d : ℕ) (hL : 10 * m ≤ L) (hdm : d ≤ m) :
    (beta L m d : ℝ) ≤ rho L m ^ d * (M L m : ℝ) := by
  induction d with
  | zero => simp [beta_zero_eq_M]
  | succ d ih =>
    obtain ⟨hratio, hle⟩ := eq_7_ratio L m (d + 1) hL (by omega) hdm
    have hpos : (0 : ℝ) < (beta L m d : ℝ) := by
      exact_mod_cast beta_pos (L := L) (m := m) (by omega) d
    rw [← hratio, Nat.add_sub_cancel, div_le_iff₀ hpos] at hle
    calc (beta L m (d + 1) : ℝ) ≤ rho L m * (beta L m d : ℝ) := hle
      _ ≤ rho L m * (rho L m ^ d * (M L m : ℝ)) :=
          mul_le_mul_of_nonneg_left (ih (by omega)) (rho_nonneg hL)
      _ = rho L m ^ (d + 1) * (M L m : ℝ) := by ring

/-! ### Theorem 30, "Preprocessing": the count behind (8) -/

/-- The number `√K N₀` of the hypothesis "N ≥ √K N₀" of Theorem 30 and of the last term of (8). -/
noncomputable def sqrtKN0 (L m : ℕ) : ℝ := Real.sqrt (K L m : ℝ) * (N0 L m : ℝ)

/-- `√K N₀` is positive when `m ≤ L`. -/
theorem sqrtKN0_pos {L m : ℕ} (hmL : m ≤ L) : 0 < sqrtKN0 L m := by
  have hK : (0 : ℝ) < (K L m : ℝ) := by exact_mod_cast Nat.choose_pos hmL
  have hN0 : (0 : ℝ) < (N0 L m : ℝ) := by exact_mod_cast N0_pos L m
  exact mul_pos (Real.sqrt_pos.mpr hK) hN0

/-- `(√K N₀)² = K N₀² = M`. -/
theorem sqrtKN0_sq (L m : ℕ) : sqrtKN0 L m ^ 2 = (M L m : ℝ) := by
  rw [sqrtKN0, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp [M]

/-- `√K N₀ ≤ K N₀`, because `K ≥ 1`. -/
theorem sqrtKN0_le {L m : ℕ} (hmL : m ≤ L) : sqrtKN0 L m ≤ (K L m : ℝ) * (N0 L m : ℝ) := by
  have hK : (1 : ℝ) ≤ (K L m : ℝ) := by exact_mod_cast Nat.choose_pos hmL
  exact mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_sqrt (le_self_pow₀ hK two_ne_zero)).trans_eq (Real.sqrt_sq (by positivity)))
    (Nat.cast_nonneg _)

/-- The expression (8), with `√K N₀` under its name. -/
theorem cost8_eq (L m t N : ℕ) :
    cost8 L m t N = (L : ℝ) * (m : ℝ) * (rho L m ^ t / (1 - rho L m)) * (N : ℝ) ^ 2
      + (N : ℝ) * (10 : ℝ) ^ L / sqrtKN0 L m :=
  rfl

/-- The first term of (8) is not negative when `L ≥ 10m`. -/
theorem cost8_first_term_nonneg {L m : ℕ} (t N : ℕ) (hL : 10 * m ≤ L) :
    0 ≤ (L : ℝ) * (m : ℝ) * (rho L m ^ t / (1 - rho L m)) * (N : ℝ) ^ 2 :=
  mul_nonneg (mul_nonneg (by positivity) (rho_pow_div_nonneg t hL)) (by positivity)

/-- Proof of Theorem 30, "Preprocessing": "padding N to a multiple of K₀ N₀, which at most doubles
it since N ≥ √K N₀ ≥ K₀ N₀". -/
theorem Theorem30.padding {L m N : ℕ} (hN : sqrtKN0 L m ≤ N) :
    (padN L m N : ℝ) ≤ 2 * (N : ℝ) := by
  have hK0 : (K0 L m : ℝ) ≤ Real.sqrt (K L m : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast K0_sq_le_K L m)
  have hfits : ((K0 L m * N0 L m : ℕ) : ℝ) ≤ (N : ℝ) := by
    push_cast
    exact (mul_le_mul_of_nonneg_right hK0 (Nat.cast_nonneg _)).trans hN
  exact_mod_cast padN_le_two_mul L m N (by exact_mod_cast hfits)

/-- Proof of Theorem 30, "Preprocessing": "we store the K₀² subsets, in O(KL) ≤ O(10^L) operations".
Read as the inequality `K L ≤ 10^L` (constant 1). -/
theorem Theorem30.subsets (L m : ℕ) : K L m * L ≤ 10 ^ L := by
  calc K L m * L ≤ 2 ^ L * 2 ^ L :=
        Nat.mul_le_mul (Nat.choose_le_two_pow L m) Nat.lt_two_pow_self.le
    _ = 4 ^ L := by rw [← Nat.mul_pow]
    _ ≤ 10 ^ L := Nat.pow_le_pow_left (by norm_num) L

/-- Proof of Theorem 30, "Preprocessing": the `O(10^L)` operations for the list of subsets, which
are spent once, are within the last term of (8), because `N ≥ √K N₀`. -/
theorem Theorem30.subsets_absorbed {L m N : ℕ} (hL : 10 * m ≤ L) (hN : sqrtKN0 L m ≤ N) :
    (10 : ℝ) ^ L ≤ (N : ℝ) * (10 : ℝ) ^ L / sqrtKN0 L m := by
  rw [le_div_iff₀ (sqrtKN0_pos (by omega)), mul_comm (N : ℝ)]
  exact mul_le_mul_of_nonneg_left hN (by positivity)

/-- `binom(L, r) ≥ L` for `1 ≤ r ≤ L/2`: up to the middle the binomial coefficients increase. -/
private lemma le_choose_of_le_half (L : ℕ) : ∀ r, 1 ≤ r → r ≤ L / 2 → L ≤ L.choose r := by
  intro r h1
  induction r, h1 using Nat.le_induction with
  | base => intro _; simp
  | succ r hr ih =>
    intro h
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- `K₀ ≥ 3` in the range of Theorem 30, because `K = binom(L, m) ≥ L ≥ 10`. -/
private lemma three_le_K0 (L m : ℕ) (hm : 1 ≤ m) (hL : 10 * m ≤ L) : 3 ≤ K0 L m := by
  have hK : L ≤ K L m := le_choose_of_le_half L m hm (by omega)
  exact Nat.le_sqrt.2 (by omega)

/-- The number `b` of row bands, `N/(K₀ N₀)` rounded up, satisfies `b √K N₀ ≤ 2N`. The two bounds of
the paper's proof on the numbers of bands and of tiles rest on this. If `b ≤ 2` it is the hypothesis
`N ≥ √K N₀`. If `b ≥ 3` then `(b - 1) K₀ N₀ < N`, `b ≤ 3(b - 1)/2`, and `√K ≤ K₀ + 1 ≤ 4K₀/3`. -/
theorem Theorem30.numBands_mul_le {L m N : ℕ} (hm : 1 ≤ m) (hL : 10 * m ≤ L)
    (hN : sqrtKN0 L m ≤ N) :
    (numBands L m N : ℝ) * sqrtKN0 L m ≤ 2 * (N : ℝ) := by
  have hN0 : (0 : ℝ) < (N0 L m : ℝ) := by exact_mod_cast N0_pos L m
  have hK0 : (3 : ℝ) ≤ (K0 L m : ℝ) := by exact_mod_cast three_le_K0 L m hm hL
  have hsqrt : Real.sqrt (K L m : ℝ) ≤ (K0 L m : ℝ) + 1 :=
    Real.sqrt_le_iff.2 ⟨by positivity, by exact_mod_cast (Nat.lt_succ_sqrt' (K L m)).le⟩
  have hband : 0 < (K0 L m : ℝ) * (N0 L m : ℝ) := by positivity
  -- `b` is `N/(K₀ N₀)` rounded up
  have hceil : (numBands L m N : ℝ) * ((K0 L m : ℝ) * (N0 L m : ℝ))
      ≤ (N : ℝ) + (K0 L m : ℝ) * (N0 L m : ℝ) := by
    have h : numBands L m N * bandSize L m ≤ N + bandSize L m - 1 := Nat.div_mul_le_self _ _
    have h' : numBands L m N * (K0 L m * N0 L m) ≤ N + K0 L m * N0 L m := by
      unfold bandSize at h
      omega
    exact_mod_cast h'
  rcases Nat.lt_or_ge (numBands L m N) 3 with hb | hb
  · have hb' : (numBands L m N : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ hb
    exact (mul_le_mul_of_nonneg_right hb' (sqrtKN0_pos (by omega)).le).trans
      (mul_le_mul_of_nonneg_left hN zero_le_two)
  · have hb' : (3 : ℝ) ≤ (numBands L m N : ℝ) := by exact_mod_cast hb
    have hwide : sqrtKN0 L m ≤ 4 / 3 * ((K0 L m : ℝ) * (N0 L m : ℝ)) := by
      unfold sqrtKN0
      nlinarith [hsqrt, hK0, hN0]
    -- `b √K N₀ ≤ (4b/3) K₀ N₀ ≤ 2 (b - 1) K₀ N₀ ≤ 2N`
    nlinarith [mul_le_mul_of_nonneg_left hwide (by linarith : (0 : ℝ) ≤ (numBands L m N : ℝ)),
      mul_nonneg (by linarith : (0 : ℝ) ≤ (numBands L m N : ℝ) - 3) hband.le, hceil]

/-- Proof of Theorem 30, "Preprocessing": "all row bands and column bands, at most 4N/(√K N₀) of
them". There are `numBands L m N` row bands and as many column bands. Here `N` is the given size,
not the padded one, and the bound comes from `Theorem30.numBands_mul_le`. -/
theorem Theorem30.bands {L m N : ℕ} (hm : 1 ≤ m) (hL : 10 * m ≤ L) (hN : sqrtKN0 L m ≤ N) :
    (2 * numBands L m N : ℝ) ≤ 4 * (N : ℝ) / sqrtKN0 L m := by
  rw [le_div_iff₀ (sqrtKN0_pos (by omega))]
  linarith [Theorem30.numBands_mul_le hm hL hN]

/-- Proof of Theorem 30, "Preprocessing": "K N₀ D ≤ 7^L". This bounds the number of nonzero entries
of the input array of a band, which is why forming it takes `O(L · 7^L)` operations. -/
theorem Theorem30.K_mul_N0_mul_D_le (L m : ℕ) : K L m * N0 L m * D m ≤ 7 ^ L := by
  -- one summand of the binomial expansion of `(4 + 3)^L`
  calc K L m * N0 L m * D m = L.choose m * 4 ^ m * 3 ^ (L - m) := by unfold K N0 D; ring
    _ ≤ 7 ^ L := Nat.choose_mul_pow_mul_pow_le 4 3 L m

/-- Proof of Theorem 30, "Preprocessing": forming the input array of a band takes "O(L · 7^L)
operations", which is within the "O(10^L) operations" of its encoding ("This is the last term of
(8)"). Read as the inequality `L · 7^L ≤ 2 · 10^L`; the constant 1 fails at `L = 3`. From `L = 3`
on, one more level multiplies the left-hand side by `7(L+1)/L ≤ 10`. -/
theorem Theorem30.form_array : ∀ L : ℕ, L * 7 ^ L ≤ 2 * 10 ^ L
  | 0 => by norm_num
  | 1 => by norm_num
  | 2 => by norm_num
  | 3 => by norm_num
  | L + 4 =>
    calc (L + 4) * 7 ^ (L + 4) = (7 * (L + 4)) * 7 ^ (L + 3) := by ring
      _ ≤ (10 * (L + 3)) * 7 ^ (L + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = 10 * ((L + 3) * 7 ^ (L + 3)) := by ring
      _ ≤ 10 * (2 * 10 ^ (L + 3)) := Nat.mul_le_mul_left _ (Theorem30.form_array (L + 3))
      _ = 2 * 10 ^ (L + 4) := by ring

/-- Proof of Theorem 30, "Preprocessing": "the at most 4N²/M tiles, where M = K N₀² is the number of
output entries of a tile". There are `(numBands L m N)²` tiles. Here `N` is the given size, and the
bound comes from `Theorem30.numBands_mul_le`. -/
theorem Theorem30.tiles {L m N : ℕ} (hm : 1 ≤ m) (hL : 10 * m ≤ L) (hN : sqrtKN0 L m ≤ N) :
    ((numBands L m N : ℝ)) ^ 2 ≤ 4 * (N : ℝ) ^ 2 / (M L m : ℝ) := by
  have hpos := sqrtKN0_pos (L := L) (m := m) (by omega)
  rw [← sqrtKN0_sq, le_div_iff₀ (pow_pos hpos 2)]
  calc (numBands L m N : ℝ) ^ 2 * sqrtKN0 L m ^ 2
      = ((numBands L m N : ℝ) * sqrtKN0 L m) ^ 2 := (mul_pow _ _ 2).symm
    _ ≤ (2 * (N : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (Theorem30.numBands_mul_le hm hL hN) 2
    _ = 4 * (N : ℝ) ^ 2 := by ring

/-- Proof of Theorem 30, "Preprocessing": "∑_{d ≥ t} β_d ≤ M ρ^t / (1 - ρ) by (7)". The sum is over
`t ≤ d ≤ m`, as in Lemma 29. -/
theorem Theorem30.sum_beta {L m : ℕ} (t : ℕ) (hL : 10 * m ≤ L) :
    ∑ d ∈ Finset.Icc t m, (beta L m d : ℝ) ≤ (M L m : ℝ) * (rho L m ^ t / (1 - rho L m)) := by
  calc ∑ d ∈ Finset.Icc t m, (beta L m d : ℝ)
      ≤ ∑ d ∈ Finset.Icc t m, rho L m ^ d * (M L m : ℝ) :=
        sum_le_sum fun d hd => eq_7 L m d hL (mem_Icc.mp hd).2
    _ = (M L m : ℝ) * ∑ d ∈ Finset.Ico t (m + 1), rho L m ^ d := by
        rw [← sum_mul, mul_comm, Finset.Ico_add_one_right_eq_Icc]
    _ ≤ (M L m : ℝ) * (rho L m ^ t / (1 - rho L m)) :=
        mul_le_mul_of_nonneg_left
          (geom_sum_Ico_le_of_lt_one (rho_nonneg hL) (sec4_rho_lt_one L m hL))
          (Nat.cast_nonneg _)

/-- Proof of Theorem 30, "Preprocessing", "which gives the first term": the number of boxes of all
tiles together is at most `4 (m+1) ρ^t/(1 - ρ) N²`. -/
theorem Theorem30.boxes_total {L m t N : ℕ} (hm : 1 ≤ m) (hL : 10 * m ≤ L) (ht : t ≤ m)
    (hN : sqrtKN0 L m ≤ N) :
    ((numBands L m N : ℝ)) ^ 2 * ((boxes L m t).card : ℝ)
      ≤ 4 * ((m : ℝ) + 1) * (rho L m ^ t / (1 - rho L m)) * (N : ℝ) ^ 2 := by
  have hM : (0 : ℝ) < M L m := sqrtKN0_sq L m ▸ pow_pos (sqrtKN0_pos (by omega)) 2
  have hdecay := rho_pow_div_nonneg t hL
  -- the boxes of one tile, by Lemma 29 and (7)
  have hboxes : ((boxes L m t).card : ℝ)
      ≤ ((m : ℝ) + 1) * ((M L m : ℝ) * (rho L m ^ t / (1 - rho L m))) :=
    calc ((boxes L m t).card : ℝ) ≤ ((m : ℝ) + 1) * ∑ d ∈ Finset.Icc t m, (beta L m d : ℝ) := by
          exact_mod_cast lemma_29_count L m t hL ht
      _ ≤ ((m : ℝ) + 1) * ((M L m : ℝ) * (rho L m ^ t / (1 - rho L m))) :=
          mul_le_mul_of_nonneg_left (Theorem30.sum_beta t hL) (by positivity)
  -- times the number of tiles; `M` cancels
  calc ((numBands L m N : ℝ)) ^ 2 * ((boxes L m t).card : ℝ)
      ≤ (4 * (N : ℝ) ^ 2 / (M L m : ℝ))
          * (((m : ℝ) + 1) * ((M L m : ℝ) * (rho L m ^ t / (1 - rho L m)))) :=
        mul_le_mul (Theorem30.tiles hm hL hN) hboxes (Nat.cast_nonneg _) (by positivity)
    _ = 4 * ((m : ℝ) + 1) * (rho L m ^ t / (1 - rho L m)) * (N : ℝ) ^ 2 := by
        field_simp

/-- The first term of (8): `L` operations for each box of each tile. -/
theorem Theorem30.boxes_cost {L m t N : ℕ} (hm : 1 ≤ m) (hL : 10 * m ≤ L) (ht : t ≤ m)
    (hN : sqrtKN0 L m ≤ N) :
    (L : ℝ) * ((numBands L m N : ℝ) ^ 2 * ((boxes L m t).card : ℝ))
      ≤ 8 * ((L : ℝ) * (m : ℝ) * (rho L m ^ t / (1 - rho L m)) * (N : ℝ) ^ 2) := by
  have hdecay := rho_pow_div_nonneg t hL
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  calc (L : ℝ) * ((numBands L m N : ℝ) ^ 2 * ((boxes L m t).card : ℝ))
      ≤ (L : ℝ) * (4 * ((m : ℝ) + 1) * (rho L m ^ t / (1 - rho L m)) * (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (Theorem30.boxes_total hm hL ht hN) (Nat.cast_nonneg L)
    _ ≤ (L : ℝ) * (4 * (2 * (m : ℝ)) * (rho L m ^ t / (1 - rho L m)) * (N : ℝ) ^ 2) := by
        -- `m + 1 ≤ 2m`
        gcongr
        linarith
    _ = 8 * ((L : ℝ) * (m : ℝ) * (rho L m ^ t / (1 - rho L m)) * (N : ℝ) ^ 2) := by ring

/-- The last term of (8): `10^L + L · 7^L` operations for each row band and each column band. -/
theorem Theorem30.bands_cost {L m N : ℕ} (hm : 1 ≤ m) (hL : 10 * m ≤ L) (hN : sqrtKN0 L m ≤ N) :
    2 * (numBands L m N : ℝ) * ((10 : ℝ) ^ L + (L : ℝ) * (7 : ℝ) ^ L)
      ≤ 12 * ((N : ℝ) * (10 : ℝ) ^ L / sqrtKN0 L m) := by
  have hpos := sqrtKN0_pos (L := L) (m := m) (by omega)
  have hform : (L : ℝ) * (7 : ℝ) ^ L ≤ 2 * (10 : ℝ) ^ L := by
    exact_mod_cast Theorem30.form_array L
  calc 2 * (numBands L m N : ℝ) * ((10 : ℝ) ^ L + (L : ℝ) * (7 : ℝ) ^ L)
      ≤ (4 * (N : ℝ) / sqrtKN0 L m) * (3 * (10 : ℝ) ^ L) :=
        mul_le_mul (Theorem30.bands hm hL hN) (by linarith) (by positivity) (by positivity)
    _ = 12 * ((N : ℝ) * (10 : ℝ) ^ L / sqrtKN0 L m) := by ring

/-- **Theorem 30**, expression (8), as a count: the three parts of the preprocessing added up. `L`
operations for each box of each tile, `10^L + L · 7^L` for each row band and column band, and `K L`
for the list of subsets, are together at most 13 times the expression inside the `O(·)` of (8). The
count uses the hypotheses `m ≥ 1` (for `m + 1 ≤ 2m`, and for the numbers of bands and of tiles) and
`N ≥ √K N₀` of Theorem 30. -/
theorem Theorem30.cost8_assembly {L m t N : ℕ} (hm : 1 ≤ m) (hL : 10 * m ≤ L) (ht : t ≤ m)
    (hN : sqrtKN0 L m ≤ N) :
    (L : ℝ) * ((numBands L m N : ℝ) ^ 2 * ((boxes L m t).card : ℝ))
        + 2 * (numBands L m N : ℝ) * ((10 : ℝ) ^ L + (L : ℝ) * (7 : ℝ) ^ L) + (K L m : ℝ) * (L : ℝ)
      ≤ 13 * cost8 L m t N := by
  have hboxes := Theorem30.boxes_cost hm hL ht hN
  have hbands := Theorem30.bands_cost hm hL hN
  have htable : (K L m : ℝ) * (L : ℝ) ≤ (N : ℝ) * (10 : ℝ) ^ L / sqrtKN0 L m :=
    le_trans (by exact_mod_cast Theorem30.subsets L m) (Theorem30.subsets_absorbed hL hN)
  -- 8 times the first term of (8) and 12 + 1 times the second, and neither is negative
  have hfirst := cost8_first_term_nonneg t N hL
  have hlast := (pow_nonneg (by norm_num : (0 : ℝ) ≤ 10) L).trans
    (Theorem30.subsets_absorbed hL hN)
  rw [cost8_eq]
  linarith

/-! ### Theorem 30, "Query": a query returns `(XY)[I, J]` -/

/-- Proof of Theorem 30, "Query". "Given (I, J), we find its tile from the bands of row I and column
J, the subset Q of its block product, and its output string w […]. We then compute (X_Q Y_Q)[w] as
the sum in Lemma 28 […]. By Section 2.4.4, the sum is (XY)[I, J]." Here `a` and `b` are the input
arrays of the row band of `I` and of the column band of `J`, and `lay` is any choice of the indexing
bijections and of the subsets of the block products; it carries `m ≤ L`. (The hypotheses `m ≥ 1`,
`L ≥ 10m` and `N ≥ √K N₀` of Theorem 30 are not needed for correctness.) -/
theorem Theorem30.query {L m N : ℕ} (t : ℕ) (ht : t ≤ m) (lay : Layout L m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ) (I J : Fin N) :
    querySum m t (bandArrayL lay X (bandOf L m I)) (bandArrayR lay Y (bandOf L m J))
        (outStrOfPos lay I J)
      = (X * Y) I J := by
  rw [← Lemma28.Mult_eq_querySum m t ht _ _ _ (card_innerSetO_outStrOfPos lay I J)]
  exact Mult_bandArray_eq_mul lay X Y I J

/-- Proof of Theorem 30, "Query": "for every V ⊆ Q with |V| = m - t and every box of 𝓑_V, we look up
its value in the trie of the tile." It is there: it is a box. -/
theorem Theorem30.lookup {L m t : ℕ} {η : OutStr L} {V : Finset (Fin L)} (hV : V ∈ Vsets m t η)
    {π : Cube L} (hπ : π ∈ BV η V) : π ∈ boxes L m t :=
  mem_boxes.2 (BV_isBox hV hπ)

/-- What the dynamic program of Lemma 29 computes for a box, at the number of stars of the box, is
the value of the box. -/
theorem dpValue_card_starLevels {L m t : ℕ} (a : LeftStr L → ℤ) (b : RightStr L → ℤ) {π : Cube L}
    (hπ : π ∈ boxes L m t) :
    dpValue (encodingL a) (encodingR b) (Cube.starLevels π).card π = Cube.val a b π :=
  lemma_29_values L m t _ a b π
    (mem_boxesWithStars.2 ⟨mem_boxes.1 hπ, rfl⟩)

/-- A query, as in the proof of Theorem 30, for the output string `η` of the queried position,
reading only the two encodings of the tile and the stored values of its boxes: "for each such leaf τ
we look up its two numbers Φ_τ(a) and Ψ_τ(b) in the encodings of the tile and multiply them. The
second part is the sum of the values of the boxes of w: for every V ⊆ Q with |V| = m - t and every
box of 𝓑_V, we look up its value in the trie of the tile." The value stored for a box `π` with `e`
stars is the one that the dynamic program computed, `dpValue encA encB e π`. -/
def queryValue {L : ℕ} (m t : ℕ) (encA encB : Leaf L → ℤ) (η : OutStr L) : ℤ :=
  ∑ τ ∈ lowLeaves m t η, encA τ * encB τ
    + ∑ V ∈ Vsets m t η, ∑ π ∈ BV η V, dpValue encA encB (Cube.starLevels π).card π

/-- **Theorem 30**, correctness of the data structure from end to end: the preprocessing computes
the encodings of the bands and, from them, the values of the boxes of every tile by the dynamic
program of Lemma 29; a query for `(I, J)` reads only the two encodings of its tile and the stored
values of boxes, and returns `(XY)[I, J]`. -/
theorem Theorem30.correct {L m N : ℕ} (t : ℕ) (ht : t ≤ m) (lay : Layout L m)
    (X : Matrix (Fin N) (Fin (D m)) ℤ) (Y : Matrix (Fin (D m)) (Fin N) ℤ) (I J : Fin N) :
    queryValue m t (encodingL (bandArrayL lay X (bandOf L m I)))
        (encodingR (bandArrayR lay Y (bandOf L m J))) (outStrOfPos lay I J)
      = (X * Y) I J := by
  rw [← Theorem30.query t ht lay X Y I J]
  unfold queryValue querySum
  -- the products at the leaves are read from the encodings, by definition; the stored values of the
  -- boxes are their values, by Lemma 29
  congr 1
  exact sum_congr rfl fun V hV => sum_congr rfl fun π hπ =>
    dpValue_card_starLevels _ _ (Theorem30.lookup hV hπ)

/-- Proof of Theorem 30, "Query": "For a set W, we ask |W| queries, which gives (9)." -/
theorem Theorem30.cost9_eq (L m t N W : ℕ) :
    cost9 L m t N W = (W : ℝ) * costQuery L m t + cost8 L m t N := by
  unfold cost9 costQuery
  ring

/-! ### Theorem 30, "Word size" -/

/-- Proof of Theorem 30, "Word size": "Since N ≥ N₀ = 3^{L-m} and L ≥ 10m, we have 10^L ≤ N^{5/2}".
Stated after squaring, to stay in the natural numbers. -/
theorem Theorem30.ten_pow_le (L m N : ℕ) (hL : 10 * m ≤ L) (hN : N0 L m ≤ N) :
    (10 ^ L) ^ 2 ≤ N ^ 5 := by
  -- squared once more: `10^{4L} ≤ 3^{9L} ≤ 3^{10(L-m)}`
  have hsq : ((10 ^ L) ^ 2) ^ 2 ≤ ((3 ^ (L - m)) ^ 5) ^ 2 :=
    calc ((10 ^ L) ^ 2) ^ 2 = 10000 ^ L := by
          rw [← pow_mul, ← pow_mul, mul_comm L, pow_mul]; norm_num
      _ ≤ 19683 ^ L := Nat.pow_le_pow_left (by norm_num) L
      _ = 3 ^ (9 * L) := by rw [pow_mul]; norm_num
      _ ≤ 3 ^ ((L - m) * 5 * 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = ((3 ^ (L - m)) ^ 5) ^ 2 := by rw [pow_mul, pow_mul]
  exact ((Nat.pow_le_pow_iff_left (by norm_num)).mp hsq).trans (Nat.pow_le_pow_left hN 5)

end ThreeSumApsp

end
end

section

/-!
# Cubes, leaves and output strings as lists of digits (Sections 4.2 and 4.3)

A term has the digit P_ij ↦ 3(i - 1) + (j - 1), P₀ ↦ 9, and an output variable the digit
z_ij ↦ 3(i - 1) + (j - 1), z₀ ↦ 9.  A symbol of a cube that is a term keeps the digit of the term,
and the star has the digit 10.  A cube, a leaf or an output string is handled as the list of its L
digits, level 1 first: `digitsC` for cubes, `digitsT` for strings of terms (leaves), `digitsO` for
output strings.  This file translates the notions of Sections 4.2 and 4.3 into operations on such
lists:

* the inner set of an output string η (the paper's w) is the positions of its digit 9, the stars of
  π are the positions of 10, the symbols P₀ of τ the positions of 9, and their numbers are counts
  (`card_innerSetO`, `card_starLevels`, `card_P0Levels`);
* "replacing its e lowest symbols P₀ […] by stars" is `starFirst` (`digitsC_starLowest`);
* "replacing its stars with P₀" is `starsToNines` (`digitsT_starsToP0`);
* "the highest level at which π has a star" is `lastStar` (`lastStar_digitsC`), and π[ℓ ← λ] is
  `List.set` (`digitsC_replace`);
* the dynamic program of Lemma 29 is `dpValueD` (`dpValueD_digitsC`): the product `leafProduct` for
  a list without stars, and the step `sumAtLastStar`; `storedD` is what it computes for a box, at
  the number of stars of the box.
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## Cubes, leaves and output strings -/

/-- The digit of a symbol of a cube: a term keeps its digit, the star has 10. -/
def cubeIdx : CubeSymbol → Fin 11
  | .term lam => ⟨termIdx lam, by have := (termIdx lam).isLt; omega⟩
  | .star => 10

/-- The symbol with a given digit. -/
def cubeOfIdx (k : Fin 11) : CubeSymbol :=
  if h : (k : ℕ) < 10 then .term (termOfIdx ⟨k, h⟩) else .star

/-- The symbols of cubes and their digits. -/
def cubeEquiv : CubeSymbol ≃ Fin 11 where
  toFun := cubeIdx
  invFun := cubeOfIdx
  left_inv := by
    intro s
    cases s with
    | term lam =>
      cases lam with
      | P i j => fin_cases i <;> fin_cases j <;> rfl
      | P0 => rfl
    | star => rfl
  right_inv := by
    intro k
    fin_cases k <;> rfl

/-- The digits of a cube, level 1 first. -/
def digitsC {L : ℕ} (π : Cube L) : List ℕ := digitsStr cubeEquiv π
/-- The digits of a leaf, level 1 first. -/
def digitsT {L : ℕ} (τ : Leaf L) : List ℕ := digitsStr termEquiv τ
/-- The digits of an output string, level 1 first. -/
def digitsO {L : ℕ} (η : OutStr L) : List ℕ := digitsStr outEquiv η

section

variable {L : ℕ} (π : Cube L) (τ : Leaf L) (η : OutStr L)

theorem length_digitsC : (digitsC π).length = L := length_digitsStr _ π
theorem length_digitsT : (digitsT τ).length = L := length_digitsStr _ τ
theorem length_digitsO : (digitsO η).length = L := length_digitsStr _ η

theorem digitsC_lt : ∀ d ∈ digitsC π, d < 11 := digitsStr_lt _ π
theorem digitsT_lt : ∀ d ∈ digitsT τ, d < 10 := digitsStr_lt _ τ
theorem digitsO_lt : ∀ d ∈ digitsO η, d < 10 := digitsStr_lt _ η

private theorem getD_digitsC (ℓ : Fin L) : (digitsC π).getD ℓ 0 = cubeIdx (π ℓ) :=
  getD_digitsStr _ π ℓ
theorem getD_digitsT (ℓ : Fin L) : (digitsT τ).getD ℓ 0 = termIdx (τ ℓ) := getD_digitsStr _ τ ℓ
theorem getD_digitsO (ℓ : Fin L) : (digitsO η).getD ℓ 0 = outIdx (η ℓ) := getD_digitsStr _ η ℓ

/-- A list with L members and the right digit at every level is the list of digits of the cube. -/
theorem digitsC_eq_of_getD {l : List ℕ} (hl : l.length = L)
    (h : ∀ ℓ : Fin L, l.getD ℓ 0 = cubeIdx (π ℓ)) : digitsC π = l :=
  digitsStr_eq_of_getD cubeEquiv π hl h

theorem ofDigitList_digitsT : ofDigitList 10 (digitsT τ) = codeT τ := ofDigitList_digitsStr _ τ
theorem ofDigitList_digitsO : ofDigitList 10 (digitsO η) = codeO η := ofDigitList_digitsStr _ η

end

theorem digitsC_injective (L : ℕ) : Function.Injective (digitsC : Cube L → List ℕ) :=
  digitsStr_injective _
theorem digitsT_injective (L : ℕ) : Function.Injective (digitsT : Leaf L → List ℕ) :=
  digitsStr_injective _

/-- Every list of L digits below 10 is the list of digits of a leaf. -/
theorem exists_digitsT {L : ℕ} (l : List ℕ) (hl : l.length = L) (hd : ∀ d ∈ l, d < 10) :
    ∃ τ : Leaf L, digitsT τ = l := exists_digitsStr _ l hl hd

/-! ## The levels of a symbol are the positions of its digit -/

/-- The number of stars in a list of digits: the star has the digit 10. -/
abbrev starCount (l : List ℕ) : ℕ := l.count 10

private theorem cubeIdx_star : (cubeIdx .star : ℕ) = 10 := rfl

theorem cubeIdx_term (lam : Term) : (cubeIdx (.term lam) : ℕ) = termIdx lam := rfl

/-- The star is the only symbol with the digit 10. -/
private theorem cubeIdx_eq_ten (s : CubeSymbol) : (cubeIdx s : ℕ) = 10 ↔ s = .star := by
  cases s with
  | term lam =>
    have := (termIdx lam).isLt
    simp only [cubeIdx, reduceCtorEq, iff_false]
    omega
  | star => simp [cubeIdx]

/-- P₀ is the only term with the digit 9. -/
theorem termIdx_eq_nine (lam : Term) : (termIdx lam : ℕ) = 9 ↔ lam = .P0 := by
  cases lam with
  | P i j =>
    simp only [termIdx, reduceCtorEq, iff_false]
    omega
  | P0 => simp [termIdx]

section

variable {L : ℕ} (π : Cube L) (τ : Leaf L) (η : OutStr L)

/-- The levels of the inner set are the positions of the digit 9. -/
theorem getD_digitsO_eq_nine (ℓ : Fin L) : (digitsO η).getD ℓ 0 = 9 ↔ ℓ ∈ innerSetO η := by
  rw [getD_digitsO, innerSetO, Finset.mem_filter_univ, outVar_isInner_iff]

/-- A statement on all positions of the digit 9 is a statement on all levels of the inner set. -/
theorem forall_nine_digitsO (P : ℕ → Prop) :
    (∀ j, (digitsO η).getD j 0 = 9 → P j) ↔ ∀ ℓ ∈ innerSetO η, P ℓ :=
  (forall_getD_digitsStr outEquiv η (by norm_num) P).trans <| forall_congr' fun ℓ => by
    rw [← getD_digitsO_eq_nine, getD_digitsO]
    rfl

/-- A statement on all positions of the digit 10 is a statement on all levels with a star. -/
private theorem forall_ten_digitsC (P : ℕ → Prop) :
    (∀ j, (digitsC π).getD j 0 = 10 → P j) ↔ ∀ ℓ ∈ Cube.starLevels π, P ℓ :=
  (forall_getD_digitsStr cubeEquiv π (by norm_num) P).trans <| forall_congr' fun ℓ => by
    rw [Cube.starLevels, Finset.mem_filter_univ, ← cubeIdx_eq_ten]
    rfl

/-- The size of the inner set is the number of digits 9. -/
theorem card_innerSetO : (innerSetO η).card = (digitsO η).count 9 := by
  rw [digitsO, digitsStr, List.count_ofFn]
  exact congrArg Finset.card (Finset.filter_congr fun ℓ _ => outVar_isInner_iff (η ℓ))

/-- The number of stars is the number of digits 10. -/
theorem card_starLevels : (Cube.starLevels π).card = starCount (digitsC π) := by
  rw [starCount, digitsC, digitsStr, List.count_ofFn]
  exact congrArg Finset.card (Finset.filter_congr fun ℓ _ => (cubeIdx_eq_ten (π ℓ)).symm)

/-- The number of symbols P₀ is the number of digits 9. -/
theorem card_P0Levels : (P0Levels τ).card = (digitsT τ).count 9 := by
  rw [digitsT, digitsStr, List.count_ofFn]
  exact congrArg Finset.card (Finset.filter_congr fun ℓ _ => (termIdx_eq_nine (τ ℓ)).symm)

end

/-! ## The lowest symbols P₀ turned into stars -/

/-- The first e digits 9 turned into 10 (Section 4.2: "replacing its e lowest symbols P₀ […] by
stars"). -/
def starFirst : ℕ → List ℕ → List ℕ
  | 0, l => l
  | _ + 1, [] => []
  | e + 1, d :: l => if d = 9 then 10 :: starFirst e l else d :: starFirst (e + 1) l

theorem starFirst_zero (l : List ℕ) : starFirst 0 l = l := by
  cases l <;> rfl

theorem length_starFirst (e : ℕ) (l : List ℕ) : (starFirst e l).length = l.length := by
  fun_induction starFirst e l <;> simp_all

/-- The digits of `starFirst e l`: a digit 9 with fewer than e digits 9 before it becomes 10. -/
theorem getD_starFirst (e : ℕ) (l : List ℕ) (i : ℕ) :
    (starFirst e l).getD i 0
      = if l.getD i 0 = 9 ∧ (l.take i).count 9 < e then 10 else l.getD i 0 := by
  fun_induction starFirst e l generalizing i <;> cases i <;> simp_all

/-- Replacing the e lowest symbols P₀ of a leaf by stars is `starFirst e` on its digits. -/
theorem digitsC_starLowest {L : ℕ} (e : ℕ) (τ : Leaf L) :
    digitsC (starLowest e τ) = starFirst e (digitsT τ) := by
  refine digitsC_eq_of_getD _ (by rw [length_starFirst, length_digitsT]) fun ℓ => ?_
  have hcount : ((digitsT τ).take ℓ).count 9 = ((P0Levels τ).filter fun ℓ' => ℓ' < ℓ).card := by
    rw [digitsT, digitsStr, List.count_take_ofFn]
    refine congrArg Finset.card (Finset.ext fun ℓ' => ?_)
    rw [Finset.mem_filter_univ, Finset.mem_filter, P0Levels, Finset.mem_filter_univ, Fin.lt_def,
      and_comm]
    exact and_congr_left' (termIdx_eq_nine (τ ℓ'))
  have hmem : ℓ ∈ lowest e (P0Levels τ) ↔
      (digitsT τ).getD ℓ 0 = 9 ∧ ((digitsT τ).take ℓ).count 9 < e := by
    rw [hcount, getD_digitsT, termIdx_eq_nine, lowest, Finset.mem_filter, P0Levels,
      Finset.mem_filter_univ]
  rw [getD_starFirst, starLowest, Cube.starAt]
  by_cases hc : ℓ ∈ lowest e (P0Levels τ)
  · rw [if_pos hc, if_pos (hmem.mp hc), cubeIdx_star]
  · rw [if_neg hc, if_neg fun h => hc (hmem.mpr h), getD_digitsT, cubeIdx_term]

/-! ## Stars turned into P₀, and a symbol replaced by a term -/

/-- Stars turned into P₀ (proof of Lemma 29). -/
def starsToNines (l : List ℕ) : List ℕ := l.map fun d => if d = 10 then 9 else d

/-- A list without the digit 10 is not changed. -/
theorem starsToNines_of_notMem {s : List ℕ} (h : 10 ∉ s) : starsToNines s = s := by
  rw [starsToNines]
  conv_rhs => rw [← List.map_id s]
  exact List.map_congr_left fun d hd => if_neg fun h' : d = 10 => h (h' ▸ hd)

/-- Turning the stars back into nines undoes `starFirst`. -/
theorem starsToNines_starFirst (e : ℕ) {l : List ℕ} (h : 10 ∉ l) :
    starsToNines (starFirst e l) = l := by
  fun_induction starFirst e l with
  | case1 l => exact starsToNines_of_notMem h
  | case2 => rfl
  | case3 e l ih => simp_all [starsToNines]
  | case4 e d l hd ih =>
    rw [starsToNines, List.map_cons, if_neg fun h10 : d = 10 => h (h10 ▸ List.mem_cons_self)]
    exact congrArg (d :: ·) (ih fun h' => h (List.mem_cons_of_mem _ h'))

/-- Replacing the stars of a cube with P₀ is `starsToNines` on its digits. -/
private theorem digitsT_starsToP0 {L : ℕ} (π : Cube L) :
    digitsT (Cube.starsToP0 π) = starsToNines (digitsC π) := by
  rw [digitsT, starsToNines, digitsC, digitsStr, digitsStr, List.map_ofFn]
  refine congrArg List.ofFn (funext fun ℓ => ?_)
  simp only [Cube.starsToP0, Function.comp]
  cases π ℓ with
  | term lam => exact (if_neg (Nat.ne_of_lt (termIdx lam).isLt)).symm
  | star => rfl

/-- π[ℓ ← λ] (the proof of Lemma 29) on digits: the digit at position ℓ is set to the digit of λ. -/
theorem digitsC_replace {L : ℕ} (π : Cube L) (ℓ : Fin L) (lam : Term) :
    digitsC (Cube.replace π ℓ lam) = (digitsC π).set ℓ (termIdx lam) := by
  refine digitsC_eq_of_getD _ (by rw [List.length_set, length_digitsC]) fun i => ?_
  rw [Cube.replace, List.getD_eq_getElem?_getD]
  by_cases h : i = ℓ
  · rw [h, Function.update_self, List.getElem?_set_self (by rw [length_digitsC]; exact ℓ.isLt),
      cubeIdx_term, Option.getD_some]
  · rw [Function.update_of_ne h, List.getElem?_set_ne fun hℓi => h (Fin.ext hℓi.symm),
      ← List.getD_eq_getElem?_getD, getD_digitsC]

/-! ## The highest star -/

/-- The position of the last digit 10, if there is one (proof of Lemma 29: "the highest level at
which π has a star"). -/
def lastStar : List ℕ → Option ℕ
  | [] => none
  | d :: l =>
    match lastStar l with
    | some p => some (p + 1)
    | none => if d = 10 then some 0 else none

/-- `lastStar` finds nothing exactly if the digit 10 does not occur. -/
private theorem lastStar_eq_none_iff (l : List ℕ) : lastStar l = none ↔ ∀ j, l.getD j 0 ≠ 10 := by
  induction l with
  | nil => simp [lastStar]
  | cons d l ih =>
    rw [← Nat.and_forall_add_one, lastStar]
    simp only [List.getD_cons_zero, List.getD_cons_succ, ← ih]
    cases lastStar l <;> simp

/-- `lastStar` finds the last position of the digit 10. -/
theorem lastStar_eq_some_iff (l : List ℕ) (p : ℕ) :
    lastStar l = some p ↔ l.getD p 0 = 10 ∧ ∀ j, p < j → l.getD j 0 ≠ 10 := by
  induction l generalizing p with
  | nil => simp [lastStar]
  | cons d l ih =>
    rw [← Nat.and_forall_add_one, lastStar]
    cases p with
    | zero =>
      simp only [List.getD_cons_zero, List.getD_cons_succ, lt_irrefl, false_imp_iff, true_and,
        Nat.zero_lt_succ, forall_true_left, ← lastStar_eq_none_iff]
      cases lastStar l <;> simp
    | succ p =>
      simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.not_lt_zero, false_imp_iff,
        true_and, Nat.add_lt_add_iff_right, ← ih]
      cases lastStar l <;> simp

/-- On the digits of a cube with a star, `lastStar` finds the highest level at which it has a
star. -/
theorem lastStar_digitsC {L : ℕ} (π : Cube L) (h : (Cube.starLevels π).Nonempty) :
    lastStar (digitsC π) = some ((Cube.starLevels π).max' h : ℕ) := by
  have hmax := (forall_ten_digitsC π fun j => ¬ ((Cube.starLevels π).max' h : ℕ) < j).mpr
    fun ℓ hℓ => not_lt.mpr (Fin.le_def.mp (Finset.le_max' _ _ hℓ))
  refine (lastStar_eq_some_iff _ _).mpr ⟨?_, fun j hj h10 => hmax j h10 hj⟩
  rw [getD_digitsC, cubeIdx_eq_ten]
  simpa [Cube.starLevels] using Finset.max'_mem _ h

/-- `lastStar` finds nothing exactly if the cube has no star. -/
private theorem lastStar_digitsC_eq_none_iff {L : ℕ} (π : Cube L) :
    lastStar (digitsC π) = none ↔ Cube.starLevels π = ∅ := by
  rw [lastStar_eq_none_iff, Finset.eq_empty_iff_forall_notMem]
  exact forall_ten_digitsC π fun _ => False

/-! ## The dynamic program of Lemma 29 on digits -/

/-- The product of the two numbers that the encodings have for the leaf with the digits l; the
encodings are arrays indexed by the codes of the leaves. -/
def leafProduct (encA encB : List ℤ) (l : List ℕ) : ℤ :=
  encA.getD (ofDigitList 10 l) 0 * encB.getD (ofDigitList 10 l) 0

/-- The values val(π[ℓ ← λ]) for the ten terms λ, in the order of their digits; l is the list of
digits of π, and p is the position ℓ. -/
def tenValues (val : List ℕ → ℤ) (l : List ℕ) (p : ℕ) : List ℤ :=
  (List.range 10).map fun d => val (l.set p d)

/-- The step of the dynamic program of Lemma 29: the sum ∑_λ val(π[ℓ ← λ]), where ℓ is "the highest
level at which π has a star".  For a list without a star it is 0. -/
def sumAtLastStar (val : List ℕ → ℤ) (l : List ℕ) : ℤ :=
  match lastStar l with
  | some p => (tenValues val l p).sum
  | none => 0

/-- The step of the dynamic program uses only the ten values that it adds up. -/
theorem sumAtLastStar_congr {val val' : List ℕ → ℤ} {l : List ℕ} {p : ℕ} (hp : lastStar l = some p)
    (h : ∀ d < 10, val (l.set p d) = val' (l.set p d)) :
    sumAtLastStar val l = sumAtLastStar val' l := by
  rw [sumAtLastStar, sumAtLastStar, hp]
  exact congrArg List.sum (List.map_congr_left fun d hd => h d (List.mem_range.mp hd))

/-- The dynamic program of Lemma 29 on lists of digits; e is the number of stars. -/
def dpValueD (encA encB : List ℤ) : ℕ → List ℕ → ℤ
  | 0, l => leafProduct encA encB (starsToNines l)
  | e + 1, l => sumAtLastStar (dpValueD encA encB e) l

/-- The value that is stored for the box l: what the dynamic program of Lemma 29 computes for it, at
its number of stars. -/
def storedD (encA encB : List ℤ) (l : List ℕ) : ℤ := dpValueD encA encB (starCount l) l

/-- On the arrays of two encodings, the product at the digits of a leaf is the product of its two
numbers. -/
theorem leafProduct_digitsT {L : ℕ} (encA encB : Leaf L → ℤ) (τ : Leaf L) :
    leafProduct (arrT encA) (arrT encB) (digitsT τ) = encA τ * encB τ := by
  rw [leafProduct, ofDigitList_digitsT, getD_arrT, getD_arrT]

/-- The dynamic program on digits, run on the arrays of the two encodings, is the dynamic program
of Lemma 29. -/
theorem dpValueD_digitsC {L : ℕ} (encA encB : Leaf L → ℤ) (e : ℕ) (π : Cube L) :
    dpValueD (arrT encA) (arrT encB) e (digitsC π) = dpValue encA encB e π := by
  induction e generalizing π with
  | zero => rw [dpValueD, dpValue, ← digitsT_starsToP0, leafProduct_digitsT]
  | succ e ih =>
    rw [dpValueD, dpValue, sumAtLastStar]
    by_cases h : (Cube.starLevels π).Nonempty
    · rw [dif_pos h, lastStar_digitsC π h]
      -- a star is found: the sum of ten values
      simp only [tenValues]
      rw [List.sum_map_range, ← Fin.sum_univ_eq_sum_range, ← termEquiv.sum_comp]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [← ih, digitsC_replace]
      rfl
    · rw [dif_neg h, (lastStar_digitsC_eq_none_iff π).mpr (Finset.not_nonempty_iff_eq_empty.mp h)]

end ThreeSumApsp.Spec

end
end

section

/-!
# What a query reads (proof of Theorem 30, "Query")

The output string, which the paper calls w, is η as a string of variables and w as the list of its
digits; the levels of its inner set Q are the positions of the digit 9.  w is also the list of
digits of the private leaf of η, and `scatter w s` replaces its m nines by a string s of m digits:
the paper's "forming its leaf or its box from the private leaf".  A query adds up the products at
the leaves of order below t contributing to η, and the stored values of the boxes of η (steps (2)
and (3) of the query in Section 4.3).

* `lowList`: the strings with at least m - t + 1 nines give the leaves of order below t ("Each of
  these leaves is obtained from the private leaf of w, which has P₀ at every level of Q, by picking
  fewer than t of those levels and replacing P₀ with one of the nine other terms at each of them");
* `boxesOf`: the strings with exactly m - t nines give the leaves of order exactly t, and `starRun`
  turns the leading nines into stars.  This is the second description of the boxes of w in
  Section 4.2: "For such a leaf, consider the lowest level of Q at which it chooses a term other
  than P₀, and replace its P₀ by a star at every lower level of Q (or at every level of Q, if
  t = 0).  The result is a box of w, and each box of w arises exactly once in this way".  On cubes
  the result is `starBelow`, and the members of the list are exactly the strings of the cubes
  `starBelow η τ` for these leaves τ (`mem_boxesOf_iff`; no other proof rests on this statement).
  In the first description the nines are the levels of V, and the leading nines those of F_V, which
  "is the longest initial segment of Q contained in V".  `starRunIf` is `starRun` as a pass over the
  string with one flag.

The results are `sum_lowList` and `sum_boxesOf` (a sum over one of the lists is the sum over the set
of the paper) and `sum_queryTerms_storedD` (the numbers that a query adds up have the sum of the
query of the paper). Each list is compared with its set by counting
(`List.sum_map_eq_sum_of_length_eq_card`):
1. The list has no repetitions: `scatter w` is injective on strings of m digits, and `starRun` can
   be undone (`lowList_nodup`, `boxesOf_nodup`).
2. Each member is the list of digits of a member of the set.  `scatter w s` is a leaf τ contributing
   to η with as many symbols P₀ as s has nines (`exists_leaf_scatter`).  With at least m - t + 1
   nines its order is below t (`exists_of_mem_lowList`).  With exactly m - t nines its order is t.
   The cube `starBelow η τ` has the digits of τ with stars at the levels of F_Z, where Z, the set
   of the levels of Q at which τ chooses P₀, is the nines of s.  `Unreached` is the formula for F_Z
   read on digits (`unreached_iff_mem_FV`); it holds exactly at the leading nines of s
   (`getD_scatter_starRun`), so the cube has the digits `scatter w (starRun s)`
   (`digitsC_starBelow`, `exists_leaf_of_mem_boxesOf`), and it is a box of η (`starBelow_mem`,
   `exists_of_mem_boxesOf`).
3. The lists have ∑_{d<t} α_d and α_t members (`length_lowList`, `length_boxesOf`), and so have the
   sets, by the last line of Lemma 28 (`lemma_28_counts`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-- The list w with its digits 9 replaced, from the left, by the digits of s. -/
def scatter : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: w, [] => x :: w
  | x :: w, d :: s => if x = 9 then d :: scatter w s else x :: scatter w (d :: s)

/-- The leaves of order below t contributing to the output string with the digits w, in
lexicographic order: at the m levels of Q they have at least m - t + 1 digits 9. -/
def lowList (m t : ℕ) (w : List ℕ) : List (List ℕ) := (nineStrs m (m - t + 1) m).map (scatter w)

/-- The leading digits 9 turned into 10: F_V "is the longest initial segment of Q contained in V"
(Section 4.2). -/
def starRun : List ℕ → List ℕ
  | [] => []
  | d :: l => if d = 9 then 10 :: starRun l else d :: l

/-- The boxes of the output string with the digits w.  "There is another way to describe the boxes
of w, in terms of the leaves of order exactly t contributing to w.  For such a leaf, consider the
lowest level of Q at which it chooses a term other than P₀, and replace its P₀ by a star at every
lower level of Q (or at every level of Q, if t = 0)" (Section 4.2).  Such a leaf has at the m levels
of Q a string with exactly m - t digits 9, and the leading ones are turned into stars
(`mem_boxesOf_iff`). -/
def boxesOf (m t : ℕ) (w : List ℕ) : List (List ℕ) :=
  (nineStrs m (m - t) (m - t)).map fun s => scatter w (starRun s)

/-- The numbers that a query adds up, in the order in which it adds them: the products at the leaves
of `lowList`, read from the two encodings, then the stored values of the boxes of `boxesOf`;
`stored l` is the value stored for the box l. -/
def queryTerms (m t : ℕ) (encA encB : List ℤ) (stored : List ℕ → ℤ) (w : List ℕ) : List ℤ :=
  (lowList m t w).map (leafProduct encA encB) ++ (boxesOf m t w).map stored

/-! ## Putting a string at the positions of the nines -/

private theorem scatter_nil_right (w : List ℕ) : scatter w [] = w := by
  cases w <;> rfl

/-- A digit other than 9 is kept. -/
theorem scatter_cons_of_ne {x : ℕ} (hx : x ≠ 9) (w s : List ℕ) :
    scatter (x :: w) s = x :: scatter w s := by
  cases s with
  | nil => rw [scatter_nil_right, scatter_nil_right]
  | cons d s => simp [scatter, hx]

/-- A digit 9 is replaced by the next digit of the string. -/
theorem scatter_nine_cons (w : List ℕ) (d : ℕ) (s : List ℕ) :
    scatter (9 :: w) (d :: s) = d :: scatter w s := by
  simp [scatter]

/-- The string has the length of w. -/
theorem length_scatter (w s : List ℕ) : (scatter w s).length = w.length := by
  fun_induction scatter w s <;> simp_all

/-- Every digit of `scatter w s` is a digit of w or of s. -/
theorem mem_of_mem_scatter {w s : List ℕ} {d : ℕ} (h : d ∈ scatter w s) :
    d ∈ w ∨ d ∈ s := by
  fun_induction scatter w s <;> grind

/-- At a position where w has no 9, its digit is kept. -/
private theorem getD_scatter_of_ne (w s : List ℕ) (i : ℕ) (h : w.getD i 0 ≠ 9) :
    (scatter w s).getD i 0 = w.getD i 0 := by
  fun_induction scatter w s generalizing i <;> cases i <;> simp_all

/-- `scatter w s` has as many nines as s. -/
theorem count_nine_scatter (w s : List ℕ) (hs : s.length = w.count 9) :
    (scatter w s).count 9 = s.count 9 := by
  fun_induction scatter w s <;> grind

/-- Strings of the right length are determined by what `scatter w` makes of them. -/
private theorem scatter_inj (w s s' : List ℕ) (hs : s.length = w.count 9)
    (hs' : s'.length = w.count 9) (h : scatter w s = scatter w s') : s = s' := by
  fun_induction scatter w s generalizing s' <;> cases s' <;> grind [scatter]

/-! ## The leading nines turned into stars -/

private theorem length_starRun (s : List ℕ) : (starRun s).length = s.length := by
  fun_induction starRun s <;> simp_all

/-- Turning the stars back into nines undoes `starRun`. -/
private theorem starsToNines_starRun {s : List ℕ} (h : 10 ∉ s) : starsToNines (starRun s) = s := by
  fun_induction starRun s with
  | case1 => rfl
  | case2 l ih => simp_all [starsToNines]
  | case3 d l hd => exact starsToNines_of_notMem h

/-- `starRun` continued on the rest of a string that is read digit by digit: flag says that all the
digits read so far were nines, so the run of stars goes on; otherwise the rest is kept. -/
def starRunIf (flag : Bool) (s : List ℕ) : List ℕ := if flag then starRun s else s

/-- A digit other than 9 ends the run. -/
theorem starRunIf_cons_of_ne {d : ℕ} (hd : d ≠ 9) (flag : Bool) (s : List ℕ) :
    starRunIf flag (d :: s) = d :: starRunIf false s := by
  cases flag <;> simp [starRunIf, starRun, hd]

/-- A digit 9 becomes a star while the run goes on, and the run goes on. -/
theorem starRunIf_nine_cons (flag : Bool) (s : List ℕ) :
    starRunIf flag (9 :: s) = (if flag then 10 else 9) :: starRunIf flag s := by
  cases flag <;> simp [starRunIf, starRun]

/-- Position i is one of "the levels that we have not reached" (F_V, Section 4.2).  Here w is the
list of digits of the output string, so its nines are the levels of Q, and u is the list of digits
of a leaf, whose nines among them are the levels of V: i is a level of Q below every level of Q ∖ V.
-/
private def Unreached (w u : List ℕ) (i : ℕ) : Prop :=
  w.getD i 0 = 9 ∧ ∀ j, w.getD j 0 = 9 → u.getD j 0 ≠ 9 → i < j

/-- The first position is not reached if it is a level of V. -/
private theorem unreached_cons_zero (x y : ℕ) (w u : List ℕ) :
    Unreached (x :: w) (y :: u) 0 ↔ x = 9 ∧ y = 9 := by
  rw [Unreached, ← Nat.and_forall_add_one]
  simp only [List.getD_cons_zero, lt_irrefl, Nat.zero_lt_succ, implies_true, and_true]
  tauto

/-- A later position is not reached if the first position is no level of Q ∖ V and the position is
not reached in the rest. -/
private theorem unreached_cons_succ (x y : ℕ) (w u : List ℕ) (i : ℕ) :
    Unreached (x :: w) (y :: u) (i + 1) ↔ (x = 9 → y = 9) ∧ Unreached w u i := by
  rw [Unreached, Unreached, ← Nat.and_forall_add_one]
  simp only [List.getD_cons_zero, List.getD_cons_succ, Nat.not_lt_zero, Nat.add_lt_add_iff_right]
  tauto

/-- Turning the leading nines of s into stars puts stars at the positions given by the formula for
F_V, and changes nothing else. -/
private theorem getD_scatter_starRun (w s : List ℕ) (hs : s.length = w.count 9) (i : ℕ) :
    (Unreached w (scatter w s) i → (scatter w (starRun s)).getD i 0 = 10) ∧
      (¬ Unreached w (scatter w s) i →
        (scatter w (starRun s)).getD i 0 = (scatter w s).getD i 0) := by
  induction w generalizing s i with
  | nil => simp [scatter, Unreached]
  | cons x w ih =>
    by_cases hx : x = 9
    · subst hx
      rw [List.count_cons_self] at hs
      obtain ⟨d, s, rfl⟩ := List.exists_cons_of_length_eq_add_one hs
      by_cases hd : d = 9
      · subst hd
        rw [starRun, if_pos rfl, scatter_nine_cons, scatter_nine_cons]
        cases i with
        | zero => simp [unreached_cons_zero]
        | succ i => simpa [unreached_cons_succ] using ih s (by simpa using hs) i
      · rw [starRun, if_neg hd, scatter_nine_cons]
        exact ⟨fun h => absurd (h.2 0 rfl hd) (Nat.not_lt_zero i), fun _ => rfl⟩
    · rw [List.count_cons_of_ne hx] at hs
      rw [scatter_cons_of_ne hx, scatter_cons_of_ne hx]
      cases i with
      | zero => simp [unreached_cons_zero, hx]
      | succ i => simpa [unreached_cons_succ, hx] using ih s hs i

/-! ## The leaves of order below t -/

section

variable {L m t : ℕ} {η : OutStr L}

/-- The output string has m nines. -/
private theorem count_nine_digitsO (hη : (innerSetO η).card = m) :
    (digitsO η).count 9 = m := by
  rw [← card_innerSetO, hη]

/-- A string of digits below 10, put at the levels of Q, gives a leaf contributing to η that
chooses P₀ as often as the string has a nine. -/
private theorem exists_leaf_scatter {s : List ℕ} (hlen : s.length = (digitsO η).count 9)
    (hdig : ∀ d ∈ s, d < 10) :
    ∃ τ : Leaf L, digitsT τ = scatter (digitsO η) s ∧ Leaf.Contributes τ η ∧
      (P0Levels τ).card = s.count 9 := by
  obtain ⟨τ, hτ⟩ := exists_digitsT (L := L) (scatter (digitsO η) s)
    (by rw [length_scatter, length_digitsO])
    fun d hd => (mem_of_mem_scatter hd).elim (digitsO_lt η d) (hdig d)
  refine ⟨τ, hτ, fun ℓ => ?_, ?_⟩
  · rw [contributes_iff, ← getD_digitsO, ← getD_digitsT, hτ]
    by_cases h9 : (digitsO η).getD ℓ 0 = 9
    · exact Or.inl h9
    · exact Or.inr (getD_scatter_of_ne _ _ _ h9)
  · rw [card_P0Levels, hτ, count_nine_scatter _ _ hlen]

/-- Every member of the list is the list of digits of a leaf of order below t contributing to η. -/
theorem exists_of_mem_lowList (hη : (innerSetO η).card = m) (l : List ℕ)
    (h : l ∈ lowList m t (digitsO η)) : ∃ τ ∈ lowLeaves m t η, digitsT τ = l := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
  obtain ⟨hlen, hdig, hlo, -⟩ := (mem_nineStrs s).mp hs
  obtain ⟨τ, hτ, hcontr, hcard⟩ :=
    exists_leaf_scatter (hlen.trans (count_nine_digitsO hη).symm) hdig
  refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcontr, ?_⟩, hτ⟩
  -- the order is m minus the number of nines, of which there are at least m - t + 1 (hlo)
  rw [order, hcard]
  omega

private theorem lowList_nodup (hη : (innerSetO η).card = m) : (lowList m t (digitsO η)).Nodup := by
  have hcount := count_nine_digitsO hη
  exact (nineStrs_nodup _ _ _).map_on fun s hs s' hs' h => scatter_inj _ s s'
    (by rw [length_of_mem_nineStrs hs, hcount]) (by rw [length_of_mem_nineStrs hs', hcount]) h

/-- There are ∑_{d < t} α_d such leaves. -/
theorem length_lowList (ht : t ≤ m) (w : List ℕ) :
    (lowList m t w).length = ∑ d ∈ Finset.range t, alpha m d := by
  rw [lowList, List.length_map, length_nineStrs]
  -- a string with f nines gives a leaf of order d = m - f: reflect the sum
  refine Finset.sum_nbij' (fun f => m - f) (fun d => m - d) ?_ ?_ ?_ ?_
    fun f hf => by rw [alpha, Nat.choose_symm (Finset.mem_Icc.mp hf).2]
  all_goals
    simp only [Finset.mem_Icc, Finset.mem_range]
    intro a ha
    omega

/-- **The first sum of a query**: a sum over the list is the sum over the leaves of order below t
contributing to η. -/
theorem sum_lowList (ht : t ≤ m) (hη : (innerSetO η).card = m) (F : List ℕ → ℤ) :
    ((lowList m t (digitsO η)).map F).sum = ∑ τ ∈ lowLeaves m t η, F (digitsT τ) :=
  List.sum_map_eq_sum_of_length_eq_card _ (lowList_nodup hη) _ digitsT (digitsT_injective L)
    (exists_of_mem_lowList hη)
    ((length_lowList ht _).trans (lemma_28_counts m t ht η hη).1.symm) F

/-! ## The boxes -/

/-- The formula for F_V on digits is the formula of the paper, for V = Z. -/
private theorem unreached_iff_mem_FV (τ : Leaf L) (ℓ : Fin L) :
    Unreached (digitsO η) (digitsT τ) ℓ ↔ ℓ ∈ FV (innerSetO η) (Zof (innerSetO η) τ) := by
  rw [Unreached, getD_digitsO_eq_nine, FV, Finset.mem_filter,
    forall_nine_digitsO η fun j => (digitsT τ).getD j 0 ≠ 9 → (ℓ : ℕ) < j]
  refine and_congr_right fun _ => ⟨fun h ℓ' hℓ' => ?_, fun h ℓ' hℓ' h9 => ?_⟩
  · obtain ⟨hQ, hZ⟩ := Finset.mem_sdiff.mp hℓ'
    refine h ℓ' hQ fun h9 => hZ (Finset.mem_filter.mpr ⟨hQ, ?_⟩)
    rwa [getD_digitsT, termIdx_eq_nine] at h9
  · refine h ℓ' (Finset.mem_sdiff.mpr ⟨hℓ', fun hZ => h9 ?_⟩)
    rw [getD_digitsT, termIdx_eq_nine]
    exact (Finset.mem_filter.mp hZ).2

/-- The cube of the second description of the boxes (Section 4.2): its digits are those of the leaf,
with the leading nines of the string at the levels of Q turned into stars. -/
private theorem digitsC_starBelow {τ : Leaf L} {s : List ℕ} (hs : s.length = (digitsO η).count 9)
    (hτ : digitsT τ = scatter (digitsO η) s) :
    digitsC (starBelow η τ) = scatter (digitsO η) (starRun s) := by
  refine digitsC_eq_of_getD _ (by rw [length_scatter, length_digitsO]) fun ℓ => ?_
  obtain ⟨hstar, hterm⟩ := getD_scatter_starRun (digitsO η) s hs ℓ
  rw [← hτ, unreached_iff_mem_FV] at hstar hterm
  rw [starBelow, Cube.starAt]
  split_ifs with h
  · exact hstar h
  · rw [hterm h, getD_digitsT, cubeIdx_term]

/-- Every member of the list arises, as in the second description of the boxes, from a leaf of order
exactly t contributing to η. -/
private theorem exists_leaf_of_mem_boxesOf (ht : t ≤ m) (hη : (innerSetO η).card = m) (l : List ℕ)
    (h : l ∈ boxesOf m t (digitsO η)) :
    ∃ τ : Leaf L, (Leaf.Contributes τ η ∧ order m τ = t) ∧ digitsC (starBelow η τ) = l := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
  obtain ⟨hlen, hdig, hlo, hhi⟩ := (mem_nineStrs s).mp hs
  have hlen' : s.length = (digitsO η).count 9 := hlen.trans (count_nine_digitsO hη).symm
  obtain ⟨τ, hτ, hcontr, hcard⟩ := exists_leaf_scatter hlen' hdig
  refine ⟨τ, ⟨hcontr, ?_⟩, digitsC_starBelow hlen' hτ⟩
  -- exactly m - t nines (hlo, hhi): the order is t
  rw [order, hcard]
  omega

/-- Every member of the list is the list of digits of a box of η: "The result is a box of w". -/
theorem exists_of_mem_boxesOf (ht : t ≤ m) (hη : (innerSetO η).card = m) (l : List ℕ)
    (h : l ∈ boxesOf m t (digitsO η)) : ∃ π ∈ (Vsets m t η).biUnion (BV η), digitsC π = l := by
  obtain ⟨τ, ⟨hcontr, hord⟩, hl⟩ := exists_leaf_of_mem_boxesOf ht hη l h
  exact ⟨starBelow η τ, starBelow_mem hcontr hord, hl⟩

private theorem boxesOf_nodup (hη : (innerSetO η).card = m) : (boxesOf m t (digitsO η)).Nodup := by
  have hcount := count_nine_digitsO hη
  refine (nineStrs_nodup _ _ _).map_on fun s hs s' hs' h => ?_
  have hrun := scatter_inj _ (starRun s) (starRun s')
    (by rw [length_starRun, length_of_mem_nineStrs hs, hcount])
    (by rw [length_starRun, length_of_mem_nineStrs hs', hcount]) h
  rw [← starsToNines_starRun (ten_notMem_of_mem_nineStrs hs), hrun,
    starsToNines_starRun (ten_notMem_of_mem_nineStrs hs')]

/-- "This means that w has exactly α_t boxes." -/
theorem length_boxesOf (ht : t ≤ m) (w : List ℕ) : (boxesOf m t w).length = alpha m t := by
  rw [boxesOf, List.length_map, length_nineStrs, Finset.Icc_self, Finset.sum_singleton, alpha,
    Nat.choose_symm ht, Nat.sub_sub_self ht]

/-- **The list is the second description of the boxes** (Section 4.2): its members are exactly the
strings of the cubes obtained from the leaves τ of order exactly t contributing to η by replacing P₀
"by a star at every lower level of Q". -/
theorem mem_boxesOf_iff (ht : t ≤ m) (hη : (innerSetO η).card = m) (l : List ℕ) :
    l ∈ boxesOf m t (digitsO η) ↔
      ∃ τ : Leaf L, (Leaf.Contributes τ η ∧ order m τ = t) ∧ digitsC (starBelow η τ) = l := by
  classical
  have hinj : Function.Injective fun τ : Leaf L => digitsC (starBelow η τ) := fun τ σ h => by
    rw [← starsToP0_starBelow η τ, digitsC_injective L h, starsToP0_starBelow]
  have himage := List.toFinset_eq_image_of_length_eq_card _ (boxesOf_nodup hη)
    (Finset.univ.filter fun τ : Leaf L => Leaf.Contributes τ η ∧ order m τ = t) _ hinj
    (fun l hl => by simpa using exists_leaf_of_mem_boxesOf ht hη l hl)
    ((length_boxesOf ht _).trans (sec2_card_contributing_of_order η hη t).symm)
  rw [← List.mem_toFinset, himage]
  simp

/-- **The second sum of a query**: a sum over the list is the sum over the boxes of η. -/
theorem sum_boxesOf (ht : t ≤ m) (hη : (innerSetO η).card = m) (F : List ℕ → ℤ) :
    ((boxesOf m t (digitsO η)).map F).sum = ∑ π ∈ (Vsets m t η).biUnion (BV η), F (digitsC π) :=
  List.sum_map_eq_sum_of_length_eq_card _ (boxesOf_nodup hη) _ digitsC (digitsC_injective L)
    (exists_of_mem_boxesOf ht hη)
    ((length_boxesOf ht _).trans (lemma_28_counts m t ht η hη).2.2.symm) F

end

/-! ## The query -/

/-- With the values of the dynamic program for the boxes, the numbers that a query adds up have the
sum of the query of the proof of Theorem 30. -/
theorem sum_queryTerms_storedD {L m t : ℕ} (ht : t ≤ m) (encA encB : Leaf L → ℤ) {η : OutStr L}
    (hη : (innerSetO η).card = m) :
    (queryTerms m t (arrT encA) (arrT encB) (storedD (arrT encA) (arrT encB)) (digitsO η)).sum
      = queryValue m t encA encB η := by
  rw [queryTerms, List.sum_append, queryValue, sum_lowList ht hη, sum_boxesOf ht hη,
    Finset.sum_biUnion (BV_pairwiseDisjoint η _)]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun τ _ => leafProduct_digitsT encA encB τ)
    (Finset.sum_congr rfl fun V hV => Finset.sum_congr rfl fun π hπ => ?_)
  rw [storedD, dpValueD_digitsC, card_starLevels]

end ThreeSumApsp.Spec

end
end

section

/-!
# The boxes with e stars, as a list (proof of Lemma 29)

"A box in which f of the symbols are P₀ or stars is obtained from a leaf of order m - f (namely the
leaf we get by replacing its stars with P₀) by turning the e lowest symbols P₀ of that leaf into
stars, for some e ≤ f."  So the boxes with exactly e stars are the leaves with between e and m - t
symbols P₀, with the first e digits 9 turned into 10: this is `starBoxes`.

The list contains exactly the boxes with e stars (`mem_starBoxes`, `exists_of_mem_starBoxes`), each
of them once (`starBoxes_nodup`), so it has as many members as there are such boxes
(`length_starBoxes`), and all lists together have as many members as there are boxes
(`sum_length_starBoxes`).

The lists are the order of work of Lemma 29: "We compute the values of the boxes in increasing order
of their number of stars", "Generating the boxes with e stars and inserting them into the trie".
All of them go into the trie of the tile.  The number of stars can be read off a box
(`starCount_of_mem_starBoxes`), so boxes from different lists are different strings, and a string
is a box exactly if it is in the list for its number of stars (`isBoxDigits_digitsC`).  There are
boxes with e stars only for e ≤ m - t (`le_of_mem_starBoxes`).  Replacing the highest star of a box
with e + 1 stars by a term gives a box with e stars (`exists_lastStar_of_mem_starBoxes`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-- The boxes with e stars, as lists of digits. -/
def starBoxes (L m t e : ℕ) : List (List ℕ) := (nineStrs L e (m - t)).map (starFirst e)

theorem length_starBoxes_eq_length_nineStrs (L m t e : ℕ) :
    (starBoxes L m t e).length = (nineStrs L e (m - t)).length :=
  List.length_map _

/-- Box number i comes from leaf number i. -/
theorem starFirst_mem_starBoxes {L m t e i : ℕ} (hi : i < (nineStrs L e (m - t)).length) :
    starFirst e (nineStrs L e (m - t))[i] ∈ starBoxes L m t e :=
  List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩

/-- A member of the list comes from a leaf with between e and m - t symbols P₀. -/
private theorem exists_leaf_of_mem_starBoxes {L m t e : ℕ} {l : List ℕ}
    (h : l ∈ starBoxes L m t e) :
    ∃ τ : Leaf L, e ≤ (P0Levels τ).card ∧ (P0Levels τ).card ≤ m - t ∧
      digitsC (starLowest e τ) = l := by
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 h
  obtain ⟨hlen, hdig, hlo, hhi⟩ := (mem_nineStrs l').1 hl'
  obtain ⟨τ, rfl⟩ := exists_digitsT (L := L) l' hlen hdig
  exact ⟨τ, by rwa [card_P0Levels], by rwa [card_P0Levels], digitsC_starLowest e τ⟩

/-- The list contains exactly the boxes with e stars. -/
theorem mem_starBoxes {L : ℕ} (m t e : ℕ) (π : Cube L) :
    digitsC π ∈ starBoxes L m t e ↔ π ∈ boxesWithStars L m t e := by
  rw [mem_boxesWithStars]
  constructor
  · intro h
    obtain ⟨τ, hlo, hhi, hτ⟩ := exists_leaf_of_mem_starBoxes h
    obtain rfl : π = starLowest e τ := digitsC_injective L hτ.symm
    refine ⟨isBox_starLowest m t e τ hhi, ?_⟩
    rw [starLevels_starLowest, card_lowest]
    omega
  · rintro ⟨hbox, he⟩
    have hπ := eq_starLowest_starsToP0 π hbox.2
    have hcard := card_P0Levels_starsToP0 π
    rw [he] at hπ
    refine List.mem_map.2 ⟨digitsT (Cube.starsToP0 π),
      (mem_nineStrs _).2 ⟨length_digitsT _, digitsT_lt _, ?_, ?_⟩, ?_⟩
    · rw [← card_P0Levels]
      omega
    · rw [← card_P0Levels, hcard]
      exact hbox.1
    · rw [← digitsC_starLowest, ← hπ]

/-- Every member of the list is a cube. -/
theorem exists_of_mem_starBoxes {L m t e : ℕ} (l : List ℕ) (h : l ∈ starBoxes L m t e) :
    ∃ π : Cube L, digitsC π = l := by
  obtain ⟨τ, -, -, hτ⟩ := exists_leaf_of_mem_starBoxes h
  exact ⟨_, hτ⟩

/-- The number of stars can be read off a member of the list: the star is a symbol of its own, the
digit 10.  So boxes with different numbers of stars are different strings. -/
theorem starCount_of_mem_starBoxes {L m t e : ℕ} {l : List ℕ} (h : l ∈ starBoxes L m t e) :
    starCount l = e := by
  obtain ⟨π, rfl⟩ := exists_of_mem_starBoxes l h
  rw [← card_starLevels]
  exact (mem_boxesWithStars.1 ((mem_starBoxes m t e π).1 h)).2

/-- The string l is a box: it is in the list of the boxes with its number of stars. -/
abbrev IsBoxDigits (L m t : ℕ) (l : List ℕ) : Prop := l ∈ starBoxes L m t (starCount l)

theorem isBoxDigits_of_mem_starBoxes {L m t e : ℕ} {l : List ℕ} (h : l ∈ starBoxes L m t e) :
    IsBoxDigits L m t l := by
  rwa [IsBoxDigits, starCount_of_mem_starBoxes h]

/-- A string of symbols is in the list of the boxes with its number of stars exactly if it is a
box. -/
theorem isBoxDigits_digitsC {L : ℕ} (m t : ℕ) (π : Cube L) :
    IsBoxDigits L m t (digitsC π) ↔ π ∈ boxes L m t := by
  rw [IsBoxDigits, ← card_starLevels, mem_starBoxes, mem_boxesWithStars, mem_boxes]
  exact and_iff_left rfl

/-- There are boxes with e stars only for e ≤ m - t. -/
theorem le_of_mem_starBoxes {L m t e : ℕ} {l : List ℕ} (h : l ∈ starBoxes L m t e) : e ≤ m - t := by
  obtain ⟨τ, hlo, hhi, -⟩ := exists_leaf_of_mem_starBoxes h
  exact hlo.trans hhi

/-- The members of the lists are strings of L digits below 11. -/
theorem starBoxes_digits {L m t e : ℕ} {l : List ℕ} (h : l ∈ starBoxes L m t e) :
    l.length = L ∧ ∀ d ∈ l, d < 11 := by
  obtain ⟨π, rfl⟩ := exists_of_mem_starBoxes l h
  exact ⟨length_digitsC π, digitsC_lt π⟩

/-- Replacing the highest star of a box with e + 1 stars by a term gives a box with e stars (proof
of Lemma 29). -/
theorem exists_lastStar_of_mem_starBoxes {L m t e : ℕ} {l : List ℕ}
    (h : l ∈ starBoxes L m t (e + 1)) :
    ∃ p, lastStar l = some p ∧ ∀ d < 10, l.set p d ∈ starBoxes L m t e := by
  obtain ⟨π, rfl⟩ := exists_of_mem_starBoxes l h
  have hπ : π ∈ boxesWithStars L m t (e + 1) := (mem_starBoxes m t (e + 1) π).mp h
  have hcard : (Cube.starLevels π).card = e + 1 := (Finset.mem_filter.mp hπ).2
  have hne : (Cube.starLevels π).Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨_, lastStar_digitsC π hne, fun d hd => ?_⟩
  have hsplit := lemma_29_split hπ hne (termEquiv.symm ⟨d, hd⟩)
  rw [← mem_starBoxes, digitsC_replace] at hsplit
  have hidx : ((termIdx (termEquiv.symm ⟨d, hd⟩) : Fin 10) : ℕ) = d :=
    congrArg Fin.val (termEquiv.apply_symm_apply ⟨d, hd⟩)
  rwa [hidx] at hsplit

/-- No box occurs twice in the list: turning the stars back into nines gives the leaf. -/
theorem starBoxes_nodup (L m t e : ℕ) : (starBoxes L m t e).Nodup := by
  refine (nineStrs_nodup _ _ _).map_on fun x hx y hy h => ?_
  rw [← starsToNines_starFirst e (ten_notMem_of_mem_nineStrs hx), h,
    starsToNines_starFirst e (ten_notMem_of_mem_nineStrs hy)]

/-- The list has as many members as there are boxes with e stars. -/
theorem length_starBoxes (L m t e : ℕ) :
    (starBoxes L m t e).length = (boxesWithStars L m t e).card := by
  classical
  have himage : (boxesWithStars L m t e).image digitsC = (starBoxes L m t e).toFinset := by
    ext l
    rw [Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨π, hπ, rfl⟩
      exact (mem_starBoxes m t e π).2 hπ
    · intro hl
      obtain ⟨π, rfl⟩ := exists_of_mem_starBoxes l hl
      exact ⟨π, (mem_starBoxes m t e π).1 hl, rfl⟩
  rw [← List.toFinset_card_of_nodup (starBoxes_nodup L m t e), ← himage,
    Finset.card_image_of_injective _ (digitsC_injective L)]

/-- All lists together have as many members as there are boxes (Lemma 29). -/
theorem sum_length_starBoxes (L m t : ℕ) :
    ((List.range (m - t + 1)).map fun e => (starBoxes L m t e).length).sum
      = (boxes L m t).card := by
  have hfibres : (boxes L m t).card = ∑ e ∈ Finset.range (m - t + 1),
      ((boxes L m t).filter fun π => (Cube.starLevels π).card = e).card := by
    refine Finset.card_eq_sum_card_fiberwise fun π hπ => ?_
    have := (mem_boxes.1 (Finset.mem_coe.1 hπ)).1
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  rw [List.sum_map_range, hfibres]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [length_starBoxes]
  refine congrArg Finset.card (Finset.ext fun π => ?_)
  rw [mem_boxesWithStars, Finset.mem_filter, mem_boxes]

end ThreeSumApsp.Spec

end
end

section

/-!
# Tries in one array (Section 4.3)

"for each tile we store its boxes, with their values, in a standard trie on their strings of L
symbols.  Thus […] looking up or inserting a box, takes O(L) operations."  Here a string is a list
of L digits below 11, for the ten terms and the star.

All tries live in one array of integers and are numbered; the number of a trie is the number of its
tile.  A vertex is a block of eleven consecutive cells, one for each symbol, holding the address of
the child, or 0 if there is none; a vertex at depth L holds the value of its box in its first cell.
A box is stored if the pointers for its L symbols lead from the root of the trie to such a vertex
(`trieWalk`).  A new vertex is appended at the end of the array (`trieNew`).  The two operations
are `trieInsert` and `trieLookup`.

The interface is `TrieRep`: "the array holds tries with these roots and these stored values".  It
holds for an array without tries (`TrieRep.empty`), it is kept by a new trie (`TrieRep.new`) and by
an insertion (`TrieRep.insert`), and it says what a lookup returns (`TrieRep.lookup`).  `WalkOK` and
`InsertOK` say in addition that every address met on the way lies inside the array
(`TrieRep.walkOK`, `TrieRep.insertOK`).

The proof.  The pair (i, w) names the vertex of trie number i to which the prefix w leads.  The
invariant `TrieInv` gives every vertex its address nd (i, w), 0 if there is none.  `TrieRep` says
that such an nd exists, with nd (i, []) = roots i and the value v in the cell nd x for every entry
f x = some v.
1. Three steps keep the invariant: a new root, a new child, a value written at depth L
   (`TrieInv.newRoot`, `TrieInv.newChild`, `TrieInv.setVal`).  The first gives `TrieRep.new`.
2. An insertion is a sequence of new children and then one write.  Each step extends the tries
   (`TrieExt`): no vertex moves, no root appears, no value of another string changes.  `Inserted`
   collects what holds at the end, and `trieInsert_spec` proves it by induction on the rest of the
   string.  This gives `TrieRep.insert` and `TrieRep.insertOK`.
3. A lookup goes from the vertex of a prefix to the vertex of the next prefix (`trieWalk_spec`).
   This gives `TrieRep.lookup` and `TrieRep.walkOK`.
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## The operations -/

/-- The vertex reached from the vertex p by following the symbols of a string. -/
def trieWalk (T : List ℤ) (p : ℕ) : List ℕ → ℕ
  | [] => p
  | d :: l => trieWalk T (T.getD (p + d) 0).toNat l

/-- The value stored for a string in the trie with the given root (for a string that is stored; see
`TrieRep.lookup`). -/
def trieLookup (T : List ℤ) (root : ℕ) (key : List ℕ) : ℤ := T.getD (trieWalk T root key) 0

/-- The array with a new vertex (without children) at its end; its address is the old length. -/
def trieNew (T : List ℤ) : List ℤ := T ++ List.replicate 11 0

/-- The array after storing the value v for a string, starting from the vertex p. -/
def trieInsert (T : List ℤ) (p : ℕ) : List ℕ → ℤ → List ℤ
  | [], v => T.set p v
  | d :: l, v =>
    if T.getD (p + d) 0 = 0 then trieInsert (trieNew (T.set (p + d) T.length)) T.length l v
    else trieInsert T (T.getD (p + d) 0).toNat l v

/-- Following a string from the vertex p, every vertex met is inside the array and every pointer
read is positive. -/
def WalkOK (T : List ℤ) (p : ℕ) : List ℕ → Prop
  | [] => 0 < p ∧ p + 11 ≤ T.length
  | d :: l => 0 < p ∧ p + 11 ≤ T.length ∧ 0 < T.getD (p + d) 0 ∧ WalkOK T (T.getD (p + d) 0).toNat l

/-- An insertion of a string from the vertex p follows the array as it changes: every vertex met is
inside the array, and every pointer read is 0 or positive. -/
def InsertOK (T : List ℤ) (p : ℕ) : List ℕ → Prop
  | [] => 0 < p ∧ p + 11 ≤ T.length
  | d :: l => 0 < p ∧ p + 11 ≤ T.length ∧
      if T.getD (p + d) 0 = 0 then InsertOK (trieNew (T.set (p + d) T.length)) T.length l
      else 0 < T.getD (p + d) 0 ∧ InsertOK T (T.getD (p + d) 0).toNat l

/-- A vertex has eleven cells. -/
theorem length_trieNew (T : List ℤ) : (trieNew T).length = T.length + 11 := by
  simp [trieNew]

/-- An insertion adds at most one vertex for each symbol (proof of Lemma 29: "adds at most L
vertices per box"). -/
theorem length_trieInsert_le (T : List ℤ) (p : ℕ) (key : List ℕ) (v : ℤ) :
    (trieInsert T p key v).length ≤ T.length + 11 * key.length := by
  induction key generalizing T p with
  | nil => simp [trieInsert]
  | cons d l ih =>
    rw [trieInsert, List.length_cons]
    split_ifs
    · have := ih (trieNew (T.set (p + d) T.length)) T.length
      rw [length_trieNew, List.length_set] at this
      omega
    · have := ih T (T.getD (p + d) 0).toNat
      omega

end ThreeSumApsp.Spec

end

namespace ThreeSumApsp.Spec

/-! ## Arrays as functions -/

/-- The cells of an array, as a function; beyond the end of the array it is 0. -/
def cells (T : List ℤ) : ℕ → ℤ := fun a => T.getD a 0

private theorem cells_set (T : List ℤ) (a : ℕ) (z : ℤ) (ha : a < T.length) :
    cells (T.set a z) = Function.update (cells T) a z := by
  funext x
  by_cases hx : x = a
  · subst hx
    simp [cells, ha]
  · rw [Function.update_of_ne hx]
    simp only [cells, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hx)]

private theorem cells_trieNew (T : List ℤ) : cells (trieNew T) = cells T := by
  funext x
  simp only [cells, trieNew, List.getD_eq_getElem?_getD]
  by_cases hx : x < T.length
  · rw [List.getElem?_append_left hx]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by omega : T.length ≤ x),
      List.getElem?_replicate]
    split_ifs <;> rfl

private theorem cells_of_le (T : List ℤ) (a : ℕ) (ha : T.length ≤ a) : cells T a = 0 := by
  simp [cells, List.getD_eq_getElem?_getD, List.getElem?_eq_none ha]

/-! ## The invariant -/

/-- The cells μ hold tries for strings of length L.  The pair (i, w) names the vertex of trie number
i for the prefix w, and nd (i, w) is its address, or 0 if there is no such vertex.  The vertices are
blocks of eleven cells in the region from lo to fr, the first free cell. -/
structure TrieInv (L lo : ℕ) (μ : ℕ → ℤ) (nd : ℕ × List ℕ → ℕ) (fr : ℕ) : Prop where
  /-- The cell number a of a vertex above depth L points to the child for the symbol a. -/
  child : ∀ i w a, w.length < L → a < 11 → nd (i, w) ≠ 0 → μ (nd (i, w) + a) = nd (i, w ++ [a])
  /-- The vertices are aligned blocks between lo and fr. -/
  range : ∀ x, nd x ≠ 0 → lo ≤ nd x ∧ nd x + 11 ≤ fr ∧ 11 ∣ (nd x - lo)
  /-- Different prefixes have different vertices. -/
  inj : ∀ x y, nd x ≠ 0 → nd x = nd y → x = y
  /-- The parent of a vertex is a vertex. -/
  closed : ∀ i w a, nd (i, w ++ [a]) ≠ 0 → nd (i, w) ≠ 0
  /-- The cells from fr on are free. -/
  fresh : ∀ a, fr ≤ a → μ a = 0
  /-- The address 0 means: no vertex. -/
  lo_pos : 0 < lo
  /-- The free region starts at a block boundary. -/
  fr_aligned : lo ≤ fr ∧ 11 ∣ (fr - lo)

namespace TrieInv

variable {L lo fr : ℕ} {μ : ℕ → ℤ} {nd : ℕ × List ℕ → ℕ}

/-- A vertex lies below the first free cell, and its address is not 0. -/
private theorem inside (h : TrieInv L lo μ nd fr) {x : ℕ × List ℕ} (hx : nd x ≠ 0) :
    0 < nd x ∧ nd x + 11 ≤ fr :=
  ⟨Nat.pos_of_ne_zero hx, (h.range x hx).2.1⟩

/-- The blocks of different vertices are disjoint. -/
private theorem cell_inj (h : TrieInv L lo μ nd fr) {x y : ℕ × List ℕ} {a b : ℕ} (hx : nd x ≠ 0)
    (hy : nd y ≠ 0) (ha : a < 11) (hb : b < 11) (hcell : nd x + b = nd y + a) :
    x = y ∧ b = a := by
  have hrx := h.range x hx
  have hry := h.range y hy
  -- both addresses are lo plus a multiple of 11, and a, b < 11
  exact ⟨h.inj x y hx (by omega), by omega⟩

/-- The prefixes of a prefix that has a vertex have vertices. -/
private theorem prefix_ne (h : TrieInv L lo μ nd fr) {i : ℕ} {w : List ℕ} (l : List ℕ)
    (hw : nd (i, w ++ l) ≠ 0) : nd (i, w) ≠ 0 := by
  induction l using List.reverseRecOn with
  | nil => simpa using hw
  | append_singleton l a ih =>
    rw [← List.append_assoc] at hw
    exact ih (h.closed _ _ _ hw)

/-- A new vertex x at the address fr; its parent, if x is not a root, is a vertex already.  The
cells may change, as long as those from fr on stay free and the cells of the old vertices point to
the children, x among them. -/
private theorem addVertex (h : TrieInv L lo μ nd fr) {x : ℕ × List ℕ} {μ' : ℕ → ℤ} (hx : nd x = 0)
    (hparent : ∀ i w a, (i, w ++ [a]) = x → nd (i, w) ≠ 0) (hfresh : ∀ c, fr ≤ c → μ' c = 0)
    (hchild : ∀ i w a, w.length < L → a < 11 → nd (i, w) ≠ 0 →
      μ' (nd (i, w) + a) = Function.update nd x fr (i, w ++ [a])) :
    TrieInv L lo μ' (Function.update nd x fr) (fr + 11) := by
  have hlo := h.lo_pos
  have hfr := h.fr_aligned
  refine { child := fun i w a hw ha hnd => ?_, range := fun y hnd => ?_,
           inj := fun y y' hnd heq => ?_, closed := fun i w a hnd => ?_,
           fresh := fun c hc => hfresh c (by omega), lo_pos := hlo,
           fr_aligned := ⟨by omega, by omega⟩ }
  · -- child
    by_cases hwx : (i, w) = x
    · -- the new vertex has no children
      have hne : (i, w ++ [a]) ≠ x := fun happ => by simp [← hwx] at happ
      have hnone : nd (i, w ++ [a]) = 0 := by
        by_contra hc
        exact h.closed _ _ _ hc (by rw [hwx, hx])
      rw [hwx, Function.update_self, Function.update_of_ne hne, hfresh _ (by omega), hnone]
      rfl
    · rw [Function.update_of_ne hwx] at hnd ⊢
      exact hchild i w a hw ha hnd
  · -- range
    rw [Function.update_apply] at hnd ⊢
    split_ifs at hnd ⊢
    · omega
    · have := h.range y hnd
      omega
  · -- inj: the new address is above all the old ones
    rw [Function.update_apply] at hnd
    rw [Function.update_apply, Function.update_apply] at heq
    split_ifs at hnd heq with hyx hyx'
    · rw [hyx, hyx']
    · have := h.range y' (by omega)
      omega
    · have := h.range y hnd
      omega
    · exact h.inj y y' hnd heq
  · -- closed
    by_cases hwx : (i, w) = x
    · rw [hwx, Function.update_self]
      omega
    · rw [Function.update_of_ne hwx]
      by_cases happ : (i, w ++ [a]) = x
      · exact hparent i w a happ
      · exact h.closed i w a (by rwa [Function.update_of_ne happ] at hnd)

/-- A new trie number i: its root is a new vertex at the address fr. -/
private theorem newRoot (h : TrieInv L lo μ nd fr) (i : ℕ) (hi : nd (i, []) = 0) :
    TrieInv L lo μ (Function.update nd (i, []) fr) (fr + 11) := by
  have hne : ∀ (j : ℕ) (w : List ℕ) (a : ℕ), (j, w ++ [a]) ≠ (i, []) := fun j w a happ => by
    simp at happ
  refine h.addVertex hi (fun j w a happ => absurd happ (hne j w a)) h.fresh
    fun j w a hw ha hnd => ?_
  rw [Function.update_of_ne (hne j w a), h.child j w a hw ha hnd]

/-- A new vertex for the prefix w ++ [a], at the address fr, with the pointer to it in the vertex
of w. -/
private theorem newChild (h : TrieInv L lo μ nd fr) {i : ℕ} {w : List ℕ} {a : ℕ} (ha : a < 11)
    (hw : nd (i, w) ≠ 0) (hwa : nd (i, w ++ [a]) = 0) :
    TrieInv L lo (Function.update μ (nd (i, w) + a) fr) (Function.update nd (i, w ++ [a]) fr)
      (fr + 11) := by
  have hin := h.inside hw
  refine h.addVertex hwa (fun j u b happ => ?_) (fun c hc => ?_) fun j u b hu hb hnd => ?_
  · obtain ⟨rfl, happ'⟩ := Prod.mk.inj happ
    rwa [(List.append_inj' happ' rfl).1]
  · rw [Function.update_of_ne (by omega), h.fresh c hc]
  · by_cases hcell : nd (j, u) + b = nd (i, w) + a
    · obtain ⟨hju, rfl⟩ := h.cell_inj hnd hw ha hb hcell
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hju
      rw [Function.update_self, Function.update_self]
    · have hne : (j, u ++ [b]) ≠ (i, w ++ [a]) := fun happ => by
        obtain ⟨rfl, happ'⟩ := Prod.mk.inj happ
        obtain ⟨rfl, hba⟩ := List.append_inj' happ' rfl
        exact hcell (by rw [List.singleton_inj.mp hba])
      rw [Function.update_of_ne hcell, Function.update_of_ne hne, h.child j u b hu hb hnd]

/-- Writing a value into the vertex of a string of full length. -/
private theorem setVal (h : TrieInv L lo μ nd fr) {i : ℕ} {w : List ℕ} (hL : w.length = L)
    (hw : nd (i, w) ≠ 0) (z : ℤ) : TrieInv L lo (Function.update μ (nd (i, w)) z) nd fr := by
  have hin := h.inside hw
  refine { h with child := fun j u b hu hb hnd => ?_, fresh := fun c hc => ?_ }
  · rw [Function.update_of_ne, h.child j u b hu hb hnd]
    intro hcell
    obtain ⟨hju, -⟩ := h.cell_inj (a := 0) hnd hw (by omega) hb hcell
    obtain ⟨-, rfl⟩ := Prod.mk.inj hju
    -- a vertex at depth L is not above depth L
    omega
  · rw [Function.update_of_ne (by omega), h.fresh c hc]

end TrieInv

/-! ## Insertion -/

/-- The tries (μ', nd') extend the tries (μ, nd): no vertex moves, there is no new root, and the
value of every string other than x is kept. -/
private structure TrieExt (L : ℕ) (x : ℕ × List ℕ) (μ : ℕ → ℤ) (nd : ℕ × List ℕ → ℕ) (μ' : ℕ → ℤ)
    (nd' : ℕ × List ℕ → ℕ) : Prop where
  old_vertex : ∀ y, nd y ≠ 0 → nd' y = nd y
  old_root : ∀ i, nd' (i, []) ≠ 0 → nd (i, []) ≠ 0
  old_value : ∀ i w, w.length = L → nd (i, w) ≠ 0 → (i, w) ≠ x → μ' (nd (i, w)) = μ (nd (i, w))

private theorem TrieExt.trans {L : ℕ} {x : ℕ × List ℕ} {μ μ₁ μ₂ : ℕ → ℤ}
    {nd nd₁ nd₂ : ℕ × List ℕ → ℕ} (h : TrieExt L x μ nd μ₁ nd₁) (h' : TrieExt L x μ₁ nd₁ μ₂ nd₂) :
    TrieExt L x μ nd μ₂ nd₂ := by
  have hne : ∀ y, nd y ≠ 0 → nd₁ y ≠ 0 := fun y hy => by rwa [h.old_vertex y hy]
  refine { old_vertex := fun y hy => ?_, old_root := fun i hi => h.old_root i (h'.old_root i hi),
           old_value := fun i w hL hw hx => ?_ }
  · rw [h'.old_vertex y (hne y hy), h.old_vertex y hy]
  · rw [← h.old_value i w hL hw hx, ← h.old_vertex _ hw, h'.old_value i w hL (hne _ hw) hx]

/-- T' with the vertices nd' is T with the vertices nd after the value v was stored for the string
x: the invariant holds, x has a vertex, the vertex holds v, and the tries have been extended. -/
private structure Inserted (L lo : ℕ) (x : ℕ × List ℕ) (v : ℤ) (T : List ℤ) (nd : ℕ × List ℕ → ℕ)
    (T' : List ℤ) (nd' : ℕ × List ℕ → ℕ) : Prop where
  inv : TrieInv L lo (cells T') nd' T'.length
  vertex : nd' x ≠ 0
  value : cells T' (nd' x) = v
  ext : TrieExt L x (cells T) nd (cells T') nd'

/-- An insertion after a step that extends the tries. -/
private theorem Inserted.of_step {L lo : ℕ} {x : ℕ × List ℕ} {v : ℤ} {T T₁ T₂ : List ℤ}
    {nd nd₁ nd₂ : ℕ × List ℕ → ℕ} (h : Inserted L lo x v T₁ nd₁ T₂ nd₂)
    (hstep : TrieExt L x (cells T) nd (cells T₁) nd₁) : Inserted L lo x v T nd T₂ nd₂ :=
  { h with ext := hstep.trans h.ext }

section

variable {L lo i : ℕ} {T : List ℤ} {nd : ℕ × List ℕ → ℕ} {w : List ℕ}

/-- The end of an insertion: the value is written into the vertex of the string. -/
private theorem TrieInv.inserted_set (h : TrieInv L lo (cells T) nd T.length) (hL : w.length = L)
    (hw : nd (i, w) ≠ 0) (v : ℤ) : Inserted L lo (i, w) v T nd (T.set (nd (i, w)) v) nd := by
  have hin := h.inside hw
  have hcells : cells (T.set (nd (i, w)) v) = Function.update (cells T) (nd (i, w)) v :=
    cells_set T _ _ (by omega)
  refine { inv := ?_, vertex := hw, value := ?_,
           ext := { old_vertex := fun _ _ => rfl, old_root := fun _ hi => hi,
                    old_value := fun j u _ hu hne => ?_ } }
  · rw [hcells, List.length_set]
    exact h.setVal hL hw v
  · rw [hcells, Function.update_self]
  · rw [hcells, Function.update_of_ne fun hnd => hne (h.inj _ _ hu hnd)]

/-- A step of an insertion where there is no child: a new vertex at the end of the array keeps the
invariant and extends the tries. -/
private theorem TrieInv.step_newChild (h : TrieInv L lo (cells T) nd T.length) {d : ℕ}
    (hd : d < 11) (hw : nd (i, w) ≠ 0) (hlen : w.length < L) (hnone : nd (i, w ++ [d]) = 0)
    (x : ℕ × List ℕ) :
    TrieInv L lo (cells (trieNew (T.set (nd (i, w) + d) T.length)))
        (Function.update nd (i, w ++ [d]) T.length)
        (trieNew (T.set (nd (i, w) + d) T.length)).length ∧
      TrieExt L x (cells T) nd (cells (trieNew (T.set (nd (i, w) + d) T.length)))
        (Function.update nd (i, w ++ [d]) T.length) := by
  have hin := h.inside hw
  rw [cells_trieNew, cells_set T _ _ (by omega), length_trieNew, List.length_set]
  refine ⟨h.newChild hd hw hnone,
    { old_vertex := fun y hy => ?_, old_root := fun j hj => ?_,
      old_value := fun j u hL hu _ => ?_ }⟩
  · exact Function.update_of_ne (fun hyw => hy (by rw [hyw, hnone])) _ _
  · rwa [Function.update_of_ne (by simp)] at hj
  · refine Function.update_of_ne (fun hcell => ?_) _ _
    obtain ⟨hju, -⟩ := h.cell_inj (b := 0) hu hw hd (by omega) hcell
    obtain ⟨-, rfl⟩ := Prod.mk.inj hju
    -- a vertex at depth L is not above depth L
    omega

/-- **Insertion.**  Below the vertex of the prefix w, the insertion of the rest of a string meets
only addresses inside the array, and it achieves what `Inserted` says. -/
private theorem trieInsert_spec (v : ℤ) (key : List ℕ) (hinv : TrieInv L lo (cells T) nd T.length)
    (hw : nd (i, w) ≠ 0) (hlen : w.length + key.length = L) (hkey : ∀ d ∈ key, d < 11) :
    InsertOK T (nd (i, w)) key ∧
      ∃ nd', Inserted L lo (i, w ++ key) v T nd (trieInsert T (nd (i, w)) key v) nd' := by
  induction key generalizing T nd w with
  | nil =>
    rw [List.append_nil]
    exact ⟨hinv.inside hw, nd, hinv.inserted_set hlen hw v⟩
  | cons d l ih =>
    obtain ⟨hpos, hin⟩ := hinv.inside hw
    have hd : d < 11 := hkey d (by simp)
    have hl : ∀ x ∈ l, x < 11 := fun x hx => hkey x (by simp [hx])
    rw [List.length_cons] at hlen
    have hchild : T.getD (nd (i, w) + d) 0 = nd (i, w ++ [d]) := hinv.child i w d (by omega) hd hw
    have hlen' : (w ++ [d]).length + l.length = L := by
      rw [List.length_append, List.length_singleton]
      omega
    rw [List.append_cons, trieInsert, InsertOK, hchild]
    by_cases hz : nd (i, w ++ [d]) = 0
    · -- there is no child: a new vertex at the end of the array
      obtain ⟨hinv₁, hstep⟩ := hinv.step_newChild hd hw (by omega) hz (i, w ++ [d] ++ l)
      obtain ⟨hok, nd', hins⟩ :=
        ih hinv₁ (w := w ++ [d]) (by rw [Function.update_self]; omega) hlen' hl
      rw [Function.update_self] at hok hins
      rw [hz, Int.natCast_zero, if_pos rfl, if_pos rfl]
      exact ⟨⟨hpos, hin, hok⟩, nd', hins.of_step hstep⟩
    · -- the child exists
      obtain ⟨hok, nd', hins⟩ := ih hinv (w := w ++ [d]) hz hlen' hl
      have hz' : (nd (i, w ++ [d]) : ℤ) ≠ 0 := by exact_mod_cast hz
      rw [if_neg hz', if_neg hz', Int.toNat_natCast]
      exact ⟨⟨hpos, hin, by omega, hok⟩, nd', hins⟩

/-! ## Lookup -/

/-- **Lookup.**  Following the symbols of a string whose vertex exists leads to that vertex, through
addresses inside the array. -/
private theorem trieWalk_spec (hinv : TrieInv L lo (cells T) nd T.length) (key : List ℕ)
    (hlen : w.length + key.length ≤ L) (hkey : ∀ d ∈ key, d < 11) (hne : nd (i, w ++ key) ≠ 0) :
    WalkOK T (nd (i, w)) key ∧ trieWalk T (nd (i, w)) key = nd (i, w ++ key) := by
  induction key generalizing w with
  | nil =>
    rw [List.append_nil] at hne ⊢
    exact ⟨hinv.inside hne, rfl⟩
  | cons d l ih =>
    rw [List.length_cons] at hlen
    rw [List.append_cons] at hne ⊢
    have hwd : nd (i, w ++ [d]) ≠ 0 := hinv.prefix_ne l hne
    have hw : nd (i, w) ≠ 0 := hinv.prefix_ne [d] hwd
    have hchild : T.getD (nd (i, w) + d) 0 = nd (i, w ++ [d]) :=
      hinv.child i w d (by omega) (hkey d (by simp)) hw
    obtain ⟨hpos, hin⟩ := hinv.inside hw
    obtain ⟨hok, hwalk⟩ := ih (w := w ++ [d])
      (by rw [List.length_append, List.length_singleton]; omega)
      (fun x hx => hkey x (by simp [hx])) hne
    rw [WalkOK, trieWalk, hchild, Int.toNat_natCast]
    exact ⟨⟨hpos, hin, by omega, hok⟩, hwalk⟩

end

/-! ## The interface -/

public section

/-- The array T holds, from the address lo on, tries number 0, 1, … for strings of L symbols.  The
root of trie number i is at the address roots i (0 if the trie does not exist yet), and every entry
f (i, key) = some v is stored: the string key has the value v in trie number i.  The array may hold
more than f lists. -/
def TrieRep (L lo : ℕ) (T : List ℤ) (roots : ℕ → ℕ) (f : ℕ × List ℕ → Option ℤ) : Prop :=
  ∃ nd, TrieInv L lo (cells T) nd T.length ∧ (∀ i, nd (i, []) = roots i) ∧
    ∀ i key v, f (i, key) = some v → key.length = L ∧ nd (i, key) ≠ 0 ∧ cells T (nd (i, key)) = v

namespace TrieRep

/-- An array without tries: any array of positive length.  The tries will be built behind it: lo is
its length. -/
theorem empty (L : ℕ) (T : List ℤ) (hT : 0 < T.length) :
    TrieRep L T.length T (fun _ => 0) fun _ => none :=
  -- no prefix has a vertex, so the fields on vertices hold vacuously
  ⟨fun _ => 0,
    { child := fun _ _ _ _ _ h => absurd rfl h, range := fun _ h => absurd rfl h,
      inj := fun _ _ h => absurd rfl h, closed := fun _ _ _ h => absurd rfl h,
      fresh := fun a ha => cells_of_le T a ha, lo_pos := hT,
      fr_aligned := ⟨Nat.le_refl _, by simp⟩ },
    fun _ => rfl, fun _ _ _ h => by simp at h⟩

variable {L lo : ℕ} {T : List ℤ} {roots : ℕ → ℕ} {f : ℕ × List ℕ → Option ℤ}

/-- The array is not empty: the address 0 means that there is no vertex. -/
theorem length_pos (h : TrieRep L lo T roots f) : 0 < T.length := by
  obtain ⟨nd, hinv, -, -⟩ := h
  exact Nat.lt_of_lt_of_le hinv.lo_pos hinv.fr_aligned.1

/-- Fewer stored values are a weaker claim. -/
theorem mono {g : ℕ × List ℕ → Option ℤ} (h : TrieRep L lo T roots f)
    (hg : ∀ x v, g x = some v → f x = some v) : TrieRep L lo T roots g := by
  obtain ⟨nd, hinv, hroots, hval⟩ := h
  exact ⟨nd, hinv, hroots, fun i key v hx => hval i key v (hg _ v hx)⟩

/-- A new, empty trie number i. -/
theorem new (h : TrieRep L lo T roots f) (i : ℕ) (hi : roots i = 0) :
    TrieRep L lo (trieNew T) (Function.update roots i T.length) f := by
  obtain ⟨nd, hinv, hroots, hval⟩ := h
  refine ⟨Function.update nd (i, []) T.length, ?_, fun j => ?_, fun j key v hf => ?_⟩
  · rw [cells_trieNew, length_trieNew]
    exact hinv.newRoot i (by rw [hroots, hi])
  · by_cases hsame : j = i
    · rw [hsame, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hsame, Function.update_of_ne (by simpa using hsame), hroots]
  · obtain ⟨hlen, hne, hv⟩ := hval j key v hf
    rw [Function.update_of_ne fun hkey => hne (by rw [hkey, hroots, hi]), cells_trieNew]
    exact ⟨hlen, hne, hv⟩

/-- What `trieInsert_spec` says about an insertion from the root of trie number i. -/
private theorem insert_spec (nd : ℕ × List ℕ → ℕ) (hinv : TrieInv L lo (cells T) nd T.length)
    (hroots : ∀ i, nd (i, []) = roots i) (i : ℕ) (hi : roots i ≠ 0) (key : List ℕ)
    (hk : key.length = L) (hd : ∀ d ∈ key, d < 11) (v : ℤ) :
    InsertOK T (roots i) key ∧
      ∃ nd', Inserted L lo (i, key) v T nd (trieInsert T (roots i) key v) nd' := by
  have h := trieInsert_spec (i := i) (w := []) v key hinv (by rwa [hroots]) (by simpa using hk) hd
  rwa [hroots] at h

/-- Storing a value. -/
theorem insert (h : TrieRep L lo T roots f) (i : ℕ) (hi : roots i ≠ 0) (key : List ℕ)
    (hk : key.length = L) (hd : ∀ d ∈ key, d < 11) (v : ℤ) :
    TrieRep L lo (trieInsert T (roots i) key v) roots (Function.update f (i, key) (some v)) := by
  obtain ⟨nd, hinv, hroots, hval⟩ := h
  obtain ⟨-, nd', hins⟩ := insert_spec nd hinv hroots i hi key hk hd v
  refine ⟨nd', hins.inv, fun j => ?_, fun j key' v' hf => ?_⟩
  · by_cases hz : roots j = 0
    · -- a trie that does not exist still does not exist
      by_contra hc
      exact hins.ext.old_root j (fun hnd => hc (by rw [hnd, hz])) (by rw [hroots, hz])
    · rw [hins.ext.old_vertex (j, []) (by rwa [hroots]), hroots]
  · by_cases hkey : (j, key') = (i, key)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkey
      rw [Function.update_self] at hf
      obtain rfl := Option.some.inj hf
      exact ⟨hk, hins.vertex, hins.value⟩
    · rw [Function.update_of_ne hkey] at hf
      obtain ⟨hlen, hne, hv⟩ := hval j key' v' hf
      rw [hins.ext.old_vertex _ hne]
      exact ⟨hlen, hne, (hins.ext.old_value j key' hlen hne hkey).trans hv⟩

/-- During an insertion, every cell read holds 0 or the address of a vertex inside the array. -/
theorem insertOK (h : TrieRep L lo T roots f) (i : ℕ) (hi : roots i ≠ 0) (key : List ℕ)
    (hk : key.length = L) (hd : ∀ d ∈ key, d < 11) : InsertOK T (roots i) key := by
  obtain ⟨nd, hinv, hroots, -⟩ := h
  exact (insert_spec nd hinv hroots i hi key hk hd 0).1

/-- What `trieWalk_spec` says about the way from the root of trie number i down a stored string. -/
private theorem walk_spec (h : TrieRep L lo T roots f) (i : ℕ) (key : List ℕ)
    (hd : ∀ d ∈ key, d < 11) (v : ℤ) (hf : f (i, key) = some v) :
    WalkOK T (roots i) key ∧ T.getD (trieWalk T (roots i) key) 0 = v := by
  obtain ⟨nd, hinv, hroots, hval⟩ := h
  obtain ⟨hlen, hne, hv⟩ := hval i key v hf
  obtain ⟨hok, hwalk⟩ := trieWalk_spec (i := i) (w := []) hinv key (by simp [hlen]) hd hne
  rw [hroots] at hok hwalk
  exact ⟨hok, by rw [hwalk]; exact hv⟩

/-- Looking up a stored value. -/
theorem lookup (h : TrieRep L lo T roots f) (i : ℕ) (key : List ℕ) (hd : ∀ d ∈ key, d < 11) (v : ℤ)
    (hf : f (i, key) = some v) : trieLookup T (roots i) key = v :=
  (h.walk_spec i key hd v hf).2

/-- On the way down a stored string, every cell read holds the address of a vertex inside the
array. -/
theorem walkOK (h : TrieRep L lo T roots f) (i : ℕ) (key : List ℕ) (hd : ∀ d ∈ key, d < 11) (v : ℤ)
    (hf : f (i, key) = some v) : WalkOK T (roots i) key :=
  (h.walk_spec i key hd v hf).1

end TrieRep

end

end ThreeSumApsp.Spec

end

section

/-!
# The trie of a tile, and the tries of all tiles (Lemma 29)

"Given the two encodings of a tile, we can compute the values of all these boxes, and store them in
the trie for that tile, in O(L) time and space per box."  `tileTrie` builds this trie.

"We compute the values of the boxes in increasing order of their number of stars": `fillUpTo` goes
through the boxes with 0, 1, … stars (`starBoxes`), and `fillTrie` inserts the boxes with e stars
with their values (`boxValue`): the value of a box without stars is "the product of its two numbers
in the encodings", the value of a box with stars is computed "with ten lookups in the trie" of the
tile.  `allTries` does this for all tiles, in one array; the number of a trie is the number of its
tile.  The array and the list of the roots form a record `TrieStore`.

What the array holds at a moment is a function from pairs (the number of a trie, a box) to values:
`storedUpTo` in the middle of a tile, `storedAll` between two tiles.
1. One more box is one more entry, the state after all boxes with k stars is the state before the
   first box with k + 1 stars, and a complete tile adds its boxes to `storedAll`
   (`storedUpTo_snoc`, `storedUpTo_succ`, `storedAll_snoc`).
2. Replacing the highest star of a box with e + 1 stars by a term gives a box with e stars
   (`exists_lastStar_of_mem_starBoxes`); so, once the boxes with e stars are stored, the value
   computed for the box is that of the dynamic program (`boxValue_eq`).
3. So the array represents these functions, in the sense of `TrieRep`, after some boxes with e stars
   (`fillTrie_rep`), after all boxes with fewer than k stars (`fillUpTo_rep`) and after some tiles
   (`allTries_rep`).
4. Hence a lookup returns the value of the dynamic program of Lemma 29 (`lookup_allTries`), which is
   the value of the box: the array holds "for every tile, the values of all its boxes"
   (`lookup_allTries_eq_val`).  Every box that a query reads is there (`boxesOf_mem_starBoxes`).
5. Space: "O(L) […] space per box" (`length_tileTrie_le`, `length_allTries_le`).
6. The bottom line, for any list of tiles: the query that reads the values of its boxes from the
   trie of its tile (`trieQuery`) returns `queryValue` (`trieQuery_allTries`), and all its walks
   down the trie are safe (`walkOK_allTries`).  The tiles of the product are `tileList`, and
   `tilesBefore` is its part before a tile.

Two ladders lead from the arrays to the paper.
* A query: `trieQuery` adds up `queryTerms` with the values read from the trie; these are the values
  of the dynamic program (`queryTerms_allTries`), with which the sum is `queryValue` on cubes
  (`sum_queryTerms_storedD`), which is `querySum`, the sum of Lemma 28 (`lemma_29_values`, inside
  `Theorem30.correct`), which is the entry `(X * Y) I J` (`Theorem30.query`).
* The value of a box: `boxValue` reads from the trie; it is `dpValueD` on lists of digits
  (`boxValue_eq`), which is `dpValue` on cubes (`dpValueD_digitsC`), which is `Cube.val`
  (`lemma_29_values`).  `lookup_allTries_eq_val` is the whole ladder; no other proof rests on it.
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## Building the tries -/

/-- A tile, given by the arrays of its two encodings. -/
structure TileEnc where
  encA : List ℤ
  encB : List ℤ

/-- The tries of some tiles in one array: the array, and the addresses of the roots.  The trie of
tile number i has the root number i. -/
structure TrieStore where
  cells : List ℤ
  roots : List ℕ

namespace TrieStore

/-- The address of the root of trie number i, or 0 if there is no such trie. -/
def root (s : TrieStore) (i : ℕ) : ℕ := s.roots.getD i 0

/-- The value stored for the string l in trie number i. -/
def lookup (s : TrieStore) (i : ℕ) (l : List ℕ) : ℤ := trieLookup s.cells (s.root i) l

/-- The tries hold the entries of f, in the sense of `TrieRep`. -/
def Holds (L lo : ℕ) (s : TrieStore) (f : ℕ × List ℕ → Option ℤ) : Prop :=
  TrieRep L lo s.cells s.root f

/-- A new, empty trie behind the others. -/
def new (s : TrieStore) : TrieStore := ⟨trieNew s.cells, s.roots ++ [s.cells.length]⟩

/-- The new trie has the next number, and its root is at the old end of the array. -/
theorem root_new (s : TrieStore) : s.new.root s.roots.length = s.cells.length := by
  simp [root, new]

/-- A new, empty trie changes no entry. -/
theorem Holds.new {L lo : ℕ} {s : TrieStore} {f : ℕ × List ℕ → Option ℤ} (h : s.Holds L lo f) :
    s.new.Holds L lo f := by
  have hroot : s.new.root = Function.update s.root s.roots.length s.cells.length :=
    List.getD_append_singleton _ _ _
  rw [Holds, hroot]
  exact TrieRep.new h _ (List.getD_eq_default _ _ le_rfl)

end TrieStore

/-- The value of a box l (the paper's π) with e stars, computed from the array T: for e = 0 "the
product of its two numbers in the encodings"; for e ≥ 1 the sum val(π) = ∑_λ val(π[ℓ ← λ]), where ℓ
is "the highest level at which π has a star", computed "with ten lookups in the trie" of the tile,
which has the given root.  The function looks only at whether e = 0. -/
def boxValue (encA encB T : List ℤ) (root : ℕ) : ℕ → List ℕ → ℤ
  | 0, l => leafProduct encA encB (starsToNines l)
  | _ + 1, l => sumAtLastStar (trieLookup T root) l

/-- The value of a box without stars is the product at the leaf with its digits. -/
theorem boxValue_zero (encA encB T : List ℤ) (root : ℕ) {l : List ℕ} (hl : ∀ d ∈ l, d < 10) :
    boxValue encA encB T root 0 l = leafProduct encA encB l := by
  rw [boxValue, starsToNines_of_notMem fun h => absurd (hl 10 h) (lt_irrefl 10)]

/-- "Generating the boxes with e stars and inserting them into the trie": the array after some boxes
with e stars have been inserted into the trie of the tile, which has the given root, each with its
value, computed from the array as it is before the box is inserted. -/
def fillTrie (encA encB : List ℤ) (root e : ℕ) (boxes : List (List ℕ)) (T : List ℤ) : List ℤ :=
  boxes.foldl (fun T l => trieInsert T root l (boxValue encA encB T root e l)) T

/-- "We compute the values of the boxes in increasing order of their number of stars": the array
after the boxes with 0, …, k - 1 stars have been inserted, in this order, into the trie with the
given root. -/
def fillUpTo (encA encB : List ℤ) (L m t root : ℕ) : ℕ → List ℤ → List ℤ
  | 0, T => T
  | k + 1, T => fillTrie encA encB root k (starBoxes L m t k) (fillUpTo encA encB L m t root k T)

/-- The tries s with a new trie that holds the boxes with fewer than k stars. -/
def tileTrieUpTo (encA encB : List ℤ) (L m t : ℕ) (s : TrieStore) (k : ℕ) : TrieStore :=
  { s.new with cells := fillUpTo encA encB L m t s.cells.length k s.new.cells }

/-- Lemma 29: "Given the two encodings of a tile, we can compute the values of all these boxes, and
store them in the trie for that tile".  The trie is added to an array that may hold the tries of
other tiles already: a new root, and then all the boxes, which have at most m - t stars. -/
def tileTrie (encA encB : List ℤ) (L m t : ℕ) (s : TrieStore) : TrieStore :=
  tileTrieUpTo encA encB L m t s (m - t + 1)

/-- The tries of all tiles in one array: the trie of tile number i has the number i.  Cell 0 is left
unused, since the address 0 means: no vertex. -/
def allTries (L m t : ℕ) (tiles : List TileEnc) : TrieStore :=
  tiles.foldl (fun s ab => tileTrie ab.encA ab.encB L m t s) ⟨[0], []⟩

/-- The query of Theorem 30.  For every box of the output string "we look up its value in the trie
of the tile", which has the given root. -/
def trieQuery (m t : ℕ) (encA encB T : List ℤ) (root : ℕ) (w : List ℕ) : ℤ :=
  (queryTerms m t encA encB (trieLookup T root) w).sum

private theorem fillTrie_cons (encA encB : List ℤ) (root e : ℕ) (l : List ℕ)
    (boxes : List (List ℕ)) (T : List ℤ) :
    fillTrie encA encB root e (l :: boxes) T
      = fillTrie encA encB root e boxes (trieInsert T root l (boxValue encA encB T root e l)) := rfl

/-- The trie of one more tile is built on top of the tries of the tiles before it. -/
theorem allTries_snoc (L m t : ℕ) (tiles : List TileEnc) (ab : TileEnc) :
    allTries L m t (tiles ++ [ab]) = tileTrie ab.encA ab.encB L m t (allTries L m t tiles) := by
  simp [allTries, List.foldl_append]

/-- Every box that a query reads is a box of the tile. -/
private theorem boxesOf_mem_starBoxes {L : ℕ} (m t : ℕ) (ht : t ≤ m) (η : OutStr L)
    (hη : (innerSetO η).card = m) (l : List ℕ) (hl : l ∈ boxesOf m t (digitsO η)) :
    IsBoxDigits L m t l := by
  obtain ⟨π, hπ, rfl⟩ := exists_of_mem_boxesOf ht hη l hl
  obtain ⟨V, hV, hπ⟩ := Finset.mem_biUnion.mp hπ
  exact (isBoxDigits_digitsC m t π).mpr (Theorem30.lookup hV hπ)

/-! ## What the tries hold -/

/-- What the tries hold in the middle of tile number i: on top of the entries old, trie number i
holds the boxes with fewer than k stars and the boxes in pre (some boxes with k stars).  The entry
for the key (i, l) is the value `storedD encA encB l` of the dynamic program. -/
def storedUpTo (old : ℕ × List ℕ → Option ℤ) (i : ℕ) (encA encB : List ℤ) (L m t k : ℕ)
    (pre : List (List ℕ)) : ℕ × List ℕ → Option ℤ
  | (n, l) =>
    if n = i ∧ ((starCount l < k ∧ IsBoxDigits L m t l) ∨ l ∈ pre) then
      some (storedD encA encB l)
    else old (n, l)

/-- What the tries of all tiles hold, the third component of the data structure: "for every tile,
the values of all its boxes (the boxes are the same strings in every tile, but their values depend
on the input arrays of the tile)".  Trie number i holds the values of all boxes for tile number i.
The array holds at least these entries (`allTries_rep`, in the sense of `TrieRep`). -/
def storedAll (L m t : ℕ) (tiles : List TileEnc) : ℕ × List ℕ → Option ℤ
  | (n, l) =>
    if IsBoxDigits L m t l then tiles[n]?.map fun ab => storedD ab.encA ab.encB l else none

section

variable {old : ℕ × List ℕ → Option ℤ} {i : ℕ} {encA encB : List ℤ} {L m t : ℕ}

/-- The boxes with fewer than k stars are stored with the values of the dynamic program. -/
theorem storedUpTo_of_lt {k e : ℕ} (pre : List (List ℕ)) {l : List ℕ} (he : e < k)
    (hl : l ∈ starBoxes L m t e) :
    storedUpTo old i encA encB L m t k pre (i, l) = some (dpValueD encA encB e l) := by
  obtain rfl := starCount_of_mem_starBoxes hl
  simp [storedUpTo, storedD, he, hl]

/-- Before the first box, there are the old entries only. -/
private theorem storedUpTo_zero (x : ℕ × List ℕ) (v : ℤ)
    (h : storedUpTo old i encA encB L m t 0 [] x = some v) : old x = some v := by
  simpa [storedUpTo] using h

/-- One more box is one more entry. -/
private theorem storedUpTo_snoc {e : ℕ} (pre : List (List ℕ)) {l : List ℕ}
    (hl : l ∈ starBoxes L m t e) :
    storedUpTo old i encA encB L m t e (pre ++ [l]) =
      Function.update (storedUpTo old i encA encB L m t e pre) (i, l)
        (some (dpValueD encA encB e l)) := by
  funext ⟨n, l'⟩
  by_cases hx : (n, l') = (i, l)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
    simp [storedUpTo, storedD, starCount_of_mem_starBoxes hl]
  · rw [Function.update_of_ne hx]
    have hne : ¬ (n = i ∧ l' = l) := fun ⟨hn, hl'⟩ => hx (by rw [hn, hl'])
    simp only [storedUpTo, List.mem_append, List.mem_singleton]
    -- the two conditions differ only at the key (i, l)
    exact if_congr (by tauto) rfl rfl

/-- The state after all boxes with k stars is the state before the first box with k + 1 stars. -/
private theorem storedUpTo_succ (k : ℕ) :
    storedUpTo old i encA encB L m t (k + 1) [] =
      storedUpTo old i encA encB L m t k (starBoxes L m t k) := by
  funext ⟨n, l⟩
  simp only [storedUpTo, List.not_mem_nil, or_false]
  refine if_congr (and_congr_right fun _ => ?_) rfl rfl
  rw [Nat.lt_succ_iff_lt_or_eq, or_and_right]
  exact or_congr_right
    ⟨fun h => h.1 ▸ h.2, fun h => ⟨starCount_of_mem_starBoxes h, isBoxDigits_of_mem_starBoxes h⟩⟩

end

/-- The boxes of tile number i are stored with the values of its dynamic program. -/
private theorem storedAll_of_mem {L m t : ℕ} {tiles : List TileEnc} {i : ℕ} {ab : TileEnc}
    {l : List ℕ} (hi : tiles[i]? = some ab) (hl : IsBoxDigits L m t l) :
    storedAll L m t tiles (i, l) = some (storedD ab.encA ab.encB l) := by
  simp [storedAll, hl, hi]

/-- One more tile: what is stored then was stored before or belongs to the new tile. -/
private theorem storedAll_snoc {L m t : ℕ} (tiles : List TileEnc) (ab : TileEnc)
    (x : ℕ × List ℕ) (v : ℤ) (h : storedAll L m t (tiles ++ [ab]) x = some v) :
    storedUpTo (storedAll L m t tiles) tiles.length ab.encA ab.encB L m t (m - t + 1) [] x
      = some v := by
  obtain ⟨n, l⟩ := x
  simp only [storedAll] at h
  split_ifs at h with hl
  simp only [storedUpTo]
  rcases Nat.lt_trichotomy n tiles.length with hn | hn | hn
  · -- an older tile
    rw [if_neg (by omega), ← h, List.getElem?_append_left hn]
    exact if_pos hl
  · -- the new tile
    rw [if_pos ⟨hn, Or.inl ⟨Nat.lt_succ_of_le (le_of_mem_starBoxes hl), hl⟩⟩, ← h, hn]
    simp
  · -- there is no such tile
    rw [List.getElem?_eq_none (by simp; omega)] at h
    simp at h

/-! ## The array represents what it should hold -/

section

variable {old : ℕ × List ℕ → Option ℤ} {i : ℕ} {encA encB : List ℤ} {L lo m t e : ℕ}
  {roots : ℕ → ℕ}

/-- With the boxes with fewer stars stored, the value computed for a box is the value of the dynamic
program. -/
private theorem boxValue_eq {T : List ℤ} {pre : List (List ℕ)} {l : List ℕ}
    (h : TrieRep L lo T roots (storedUpTo old i encA encB L m t e pre))
    (hl : l ∈ starBoxes L m t e) : boxValue encA encB T (roots i) e l = dpValueD encA encB e l := by
  cases e with
  | zero => rfl
  | succ e =>
    obtain ⟨p, hp, hset⟩ := exists_lastStar_of_mem_starBoxes hl
    exact sumAtLastStar_congr hp fun d hd => h.lookup i _ (starBoxes_digits (hset d hd)).2 _
      (storedUpTo_of_lt pre (Nat.lt_succ_self e) (hset d hd))

/-- Inserting boxes with e stars into the trie of the tile: if the array represents the state after
the boxes of pre, then after inserting the boxes of rest it represents the state after
pre ++ rest. -/
theorem fillTrie_rep (hi : roots i ≠ 0) (rest pre : List (List ℕ)) (T : List ℤ)
    (hmem : ∀ l ∈ rest, l ∈ starBoxes L m t e)
    (hrep : TrieRep L lo T roots (storedUpTo old i encA encB L m t e pre)) :
    TrieRep L lo (fillTrie encA encB (roots i) e rest T) roots
      (storedUpTo old i encA encB L m t e (pre ++ rest)) := by
  induction rest generalizing pre T with
  | nil => rwa [List.append_nil]
  | cons l rest ih =>
    have hl : l ∈ starBoxes L m t e := hmem l (by simp)
    have hins := hrep.insert i hi l (starBoxes_digits hl).1 (starBoxes_digits hl).2
      (boxValue encA encB T (roots i) e l)
    rw [boxValue_eq hrep hl, ← storedUpTo_snoc pre hl] at hins
    rw [fillTrie_cons, List.append_cons, boxValue_eq hrep hl]
    exact ih (pre ++ [l]) _ (fun x hx => hmem x (by simp [hx])) hins

end

/-- After k rounds the trie of the tile holds the values of the dynamic program for the boxes with
fewer than k stars, and the older entries are kept. -/
theorem fillUpTo_rep {old : ℕ × List ℕ → Option ℤ} (encA encB : List ℤ) {L lo : ℕ} (m t : ℕ)
    (s : TrieStore) (hs : s.Holds L lo old) (k : ℕ) :
    (tileTrieUpTo encA encB L m t s k).Holds L lo
      (storedUpTo old s.roots.length encA encB L m t k []) := by
  induction k with
  | zero => exact hs.new.mono storedUpTo_zero
  | succ k ih =>
    have hfill := fillTrie_rep (roots := s.new.root) (by rw [s.root_new]; exact hs.length_pos.ne')
      (starBoxes L m t k) [] _ (fun _ hl => hl) ih
    rw [storedUpTo_succ]
    rwa [s.root_new] at hfill

section

variable (L m t : ℕ)

/-- There is one root for each tile. -/
theorem length_roots_allTries (tiles : List TileEnc) :
    (allTries L m t tiles).roots.length = tiles.length := by
  induction tiles using List.reverseRecOn with
  | nil => rfl
  | append_singleton tiles ab ih =>
    rw [allTries_snoc, List.length_append, List.length_singleton, ← ih]
    exact List.length_append

/-- The tries of all tiles hold the values of the dynamic programs of the tiles. -/
theorem allTries_rep (tiles : List TileEnc) :
    (allTries L m t tiles).Holds L 1 (storedAll L m t tiles) := by
  induction tiles using List.reverseRecOn with
  | nil => exact (TrieRep.empty L [0] (by simp)).mono fun x v hx => by simp [storedAll] at hx
  | append_singleton tiles ab ih =>
    have h := fillUpTo_rep ab.encA ab.encB m t _ ih (m - t + 1)
    rw [length_roots_allTries] at h
    rw [allTries_snoc]
    exact h.mono (storedAll_snoc tiles ab)

variable {L m t} {tiles : List TileEnc} {i : ℕ}

/-- Looking up a box of tile number i. -/
theorem lookup_allTries {ab : TileEnc} (hi : tiles[i]? = some ab) {l : List ℕ}
    (hl : IsBoxDigits L m t l) : (allTries L m t tiles).lookup i l = storedD ab.encA ab.encB l :=
  (allTries_rep L m t tiles).lookup i l (starBoxes_digits hl).2 _ (storedAll_of_mem hi hl)

/-- **Lemma 29**, and the third component of the data structure: "for every tile, the values of all
its boxes".  The trie of tile number i, which is given by the encodings of its two input arrays a
and b, holds for every box its value. -/
theorem lookup_allTries_eq_val (a : LeftStr L → ℤ) (b : RightStr L → ℤ)
    (hi : tiles[i]? = some ⟨arrT (encodingL a), arrT (encodingR b)⟩) {π : Cube L}
    (hπ : π ∈ boxes L m t) : (allTries L m t tiles).lookup i (digitsC π) = Cube.val a b π := by
  rw [lookup_allTries hi ((isBoxDigits_digitsC m t π).mpr hπ), storedD, dpValueD_digitsC,
    ← card_starLevels, dpValue_card_starLevels a b hπ]

end

/-! ## Space -/

section

variable (encA encB : List ℤ)

/-- Inserting boxes "adds at most L vertices per box". -/
theorem length_fillTrie_le (root e L : ℕ) (boxes : List (List ℕ))
    (hb : ∀ l ∈ boxes, l.length = L) (T : List ℤ) :
    (fillTrie encA encB root e boxes T).length ≤ T.length + 11 * L * boxes.length := by
  induction boxes generalizing T with
  | nil => exact le_rfl
  | cons l boxes ih =>
    have hrest := ih (fun x hx => hb x (by simp [hx]))
      (trieInsert T root l (boxValue encA encB T root e l))
    have hins := length_trieInsert_le T root l (boxValue encA encB T root e l)
    rw [hb l (by simp)] at hins
    rw [fillTrie_cons, List.length_cons, Nat.mul_add_one]
    omega

variable (L m t : ℕ)

/-- The boxes with fewer than k stars take at most 11 L n cells, where n is their number. -/
theorem length_fillUpTo_le_sum (root k : ℕ) (T : List ℤ) :
    (fillUpTo encA encB L m t root k T).length
      ≤ T.length + 11 * L * ((List.range k).map fun e => (starBoxes L m t e).length).sum := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [fillUpTo, List.sum_range_succ, Nat.mul_add (11 * L)]
    have hfill := length_fillTrie_le encA encB root k L (starBoxes L m t k)
      (fun l hl => (starBoxes_digits hl).1) (fillUpTo encA encB L m t root k T)
    omega

/-- Lemma 29, space: "O(L) […] space per box"; eleven cells more for the root. -/
theorem length_tileTrie_le (s : TrieStore) :
    (tileTrie encA encB L m t s).cells.length
      ≤ s.cells.length + 11 * (1 + L * (boxes L m t).card) := by
  have h := length_fillUpTo_le_sum encA encB L m t s.cells.length (m - t + 1) (trieNew s.cells)
  rw [sum_length_starBoxes, Nat.mul_assoc, length_trieNew] at h
  exact h.trans (by omega)

/-- All tiles together: cell 0, and for each tile the space of Lemma 29. -/
theorem length_allTries_le (tiles : List TileEnc) :
    (allTries L m t tiles).cells.length
      ≤ 1 + tiles.length * (11 * (1 + L * (boxes L m t).card)) := by
  induction tiles using List.reverseRecOn with
  | nil => simp [allTries]
  | append_singleton tiles ab ih =>
    rw [allTries_snoc]
    refine (length_tileTrie_le _ _ L m t _).trans ?_
    rw [List.length_append, List.length_singleton, Nat.add_mul, Nat.one_mul]
    omega

end

/-! ## The list of all tiles -/

section

variable {L : ℕ} (nB : ℕ) (encA encB : ℕ → Leaf L → ℤ)

/-- The tiles in row-major order, each given by the arrays of its two encodings: tile (β, β') has
the number β nB + β'. -/
def tileList : List TileEnc :=
  (List.range nB).flatMap fun β => (List.range nB).map fun β' => ⟨arrT (encA β), arrT (encB β')⟩

/-- There are nB² tiles. -/
theorem length_tileList : (tileList nB encA encB).length = nB * nB :=
  List.length_flatMap_range nB _ fun _ _ => by simp

/-- Tile (β, β') has the number β nB + β'. -/
theorem getElem?_tileList {β β' : ℕ} (hβ : β < nB) (hβ' : β' < nB) :
    (tileList nB encA encB)[β * nB + β']? = some ⟨arrT (encA β), arrT (encB β')⟩ := by
  have hlt : β * nB + β' < (tileList nB encA encB).length :=
    (Nat.mul_add_lt_mul hβ hβ').trans_eq (length_tileList nB encA encB).symm
  rw [List.getElem?_eq_getElem hlt, ← List.getD_eq_getElem _ ⟨[], []⟩ hlt, tileList,
    List.getD_flatMap_range _ (fun _ _ => by simp) hβ hβ', List.getD_map_range _ hβ']

/-- The tiles before the tile (β, β'), in row-major order. -/
def tilesBefore (β β' : ℕ) : List TileEnc :=
  ((List.range β).flatMap fun b => (List.range nB).map fun b' => ⟨arrT (encA b), arrT (encB b')⟩) ++
    (List.range β').map fun b' => ⟨arrT (encA β), arrT (encB b')⟩

/-- No tile stands before the first one. -/
theorem tilesBefore_zero : tilesBefore nB encA encB 0 0 = [] := by
  simp [tilesBefore]

/-- The tiles before the next tile of the row are the tiles before the tile, and the tile. -/
theorem tilesBefore_succ (β β' : ℕ) :
    tilesBefore nB encA encB β (β' + 1)
      = tilesBefore nB encA encB β β' ++ [⟨arrT (encA β), arrT (encB β')⟩] := by
  simp [tilesBefore, List.range_succ]

/-- The end of a row is the beginning of the next one. -/
theorem tilesBefore_row (β : ℕ) :
    tilesBefore nB encA encB β nB = tilesBefore nB encA encB (β + 1) 0 := by
  simp [tilesBefore, List.range_succ, List.flatMap_append]

/-- After the last row all tiles have been taken. -/
theorem tilesBefore_all : tilesBefore nB encA encB nB 0 = tileList nB encA encB := by
  simp [tilesBefore, tileList]

/-- β nB + β' tiles stand before the tile (β, β'). -/
theorem length_tilesBefore (β β' : ℕ) :
    (tilesBefore nB encA encB β β').length = β * nB + β' := by
  simp [tilesBefore, List.length_flatMap]

end

/-! ## What the tries of all tiles give to a query

The query for tile number i gets the root of the trie of this tile. -/

section Query

variable {L m t : ℕ} (ht : t ≤ m) {tiles : List TileEnc} {i : ℕ} {ab : TileEnc}
  (hi : tiles[i]? = some ab) {η : OutStr L} (hη : (innerSetO η).card = m)

include ht hi hη

/-- Every box of the query is stored: the walk down the trie is safe. -/
theorem walkOK_allTries {l : List ℕ} (hl : l ∈ boxesOf m t (digitsO η)) :
    WalkOK (allTries L m t tiles).cells ((allTries L m t tiles).root i) l := by
  have hbox := boxesOf_mem_starBoxes m t ht η hη l hl
  exact (allTries_rep L m t tiles).walkOK i l (starBoxes_digits hbox).2 _ (storedAll_of_mem hi hbox)

/-- The numbers that the query adds up, read from the trie, are those of the dynamic program. -/
theorem queryTerms_allTries :
    queryTerms m t ab.encA ab.encB ((allTries L m t tiles).lookup i) (digitsO η)
      = queryTerms m t ab.encA ab.encB (storedD ab.encA ab.encB) (digitsO η) :=
  congrArg _ (List.map_congr_left fun l hl =>
    lookup_allTries hi (boxesOf_mem_starBoxes m t ht η hη l hl))

end Query

/-- **The query on the tries of all tiles** returns the value of the query of the proof of
Theorem 30, which is the entry of the product (`Theorem30.correct`). -/
theorem trieQuery_allTries {L m t : ℕ} (ht : t ≤ m) {tiles : List TileEnc} {i : ℕ}
    (encA encB : Leaf L → ℤ) (hi : tiles[i]? = some ⟨arrT encA, arrT encB⟩) {η : OutStr L}
    (hη : (innerSetO η).card = m) :
    trieQuery m t (arrT encA) (arrT encB) (allTries L m t tiles).cells
        ((allTries L m t tiles).root i) (digitsO η)
      = queryValue m t encA encB η :=
  (congrArg List.sum (queryTerms_allTries ht hi hη)).trans
    (sum_queryTerms_storedD ht encA encB hη)

end ThreeSumApsp.Spec

end
end

section

/-!
# The retained leaves: what the data structure reads of the encodings

The data structure reads the two encodings of a tile only through `leafProduct`, and only at leaves
with at most m digits 9 (the retained leaves):

* the value of a box without stars (`boxValue` at e = 0) is read at a member of
  `starBoxes L m t 0`, a string with at most m - t nines (`retained_of_mem_starBoxes_zero`); the
  values of the boxes with stars are looked up in the trie;
* a query reads the products at the members of `lowList`, strings with at most m nines
  (`retained_of_mem_lowList`).

So two pairs of arrays that agree at the retained leaves (`RetAgree`) give the same tries
(`fillTrie_congr`, `fillUpTo_congr`, `tileTrie_congr`, `allTries_congr`,
`allTries_tileList_congr`) and the same queries (`queryTerms_congr`, `trieQuery_congr`).  An encoding with the other leaves set
to 0 (`clipT`) agrees with it at the retained leaves; bounds at the retained leaves are bounds of the
clipped encoding everywhere (`abs_clipT_le`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-- Two arrays on the leaves (indexed by the codes) agree at the leaves with at most r nines. -/
def RetAgree (L r : ℕ) (a a' : List ℤ) : Prop :=
  ∀ l : List ℕ, l.length = L → (∀ d ∈ l, d < 10) → l.count 9 ≤ r →
    a.getD (ofDigitList 10 l) 0 = a'.getD (ofDigitList 10 l) 0

/-- Encodings that agree at the leaves with at most r symbols P₀ have arrays that agree there. -/
theorem retAgree_arrT {L r : ℕ} {f g : Leaf L → ℤ}
    (h : ∀ τ, (digitsT τ).count 9 ≤ r → f τ = g τ) : RetAgree L r (arrT f) (arrT g) := by
  intro l hl hd hc
  obtain ⟨τ, rfl⟩ := exists_digitsT (L := L) l hl hd
  rw [ofDigitList_digitsT, getD_arrT, getD_arrT]
  exact h τ hc

/-! ## The strings that are read are retained -/

/-- A box without stars is a string of L digits with at most m - t nines. -/
theorem retained_of_mem_starBoxes_zero {L m t : ℕ} {l : List ℕ} (h : l ∈ starBoxes L m t 0) :
    l.length = L ∧ (∀ d ∈ l, d < 10) ∧ l.count 9 ≤ m := by
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 h
  obtain ⟨hlen, hdig, -, hhi⟩ := (mem_nineStrs l').1 hl'
  rw [starFirst_zero]
  exact ⟨hlen, hdig, hhi.trans (Nat.sub_le _ _)⟩

/-- A leaf of order below t contributing to η has at most m nines. -/
theorem retained_of_mem_lowList {L m t : ℕ} {η : OutStr L} (hη : (innerSetO η).card = m)
    {l : List ℕ} (h : l ∈ lowList m t (digitsO η)) :
    l.length = L ∧ (∀ d ∈ l, d < 10) ∧ l.count 9 ≤ m := by
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
  obtain ⟨hlen, hdig, -, hhi⟩ := (mem_nineStrs s).1 hs
  have hcount : (digitsO η).count 9 = m := by rw [← card_innerSetO, hη]
  refine ⟨by rw [length_scatter, length_digitsO], fun d hd => ?_, ?_⟩
  · exact (mem_of_mem_scatter hd).elim (digitsO_lt η d) (hdig d)
  · rw [count_nine_scatter _ _ (hlen.trans hcount.symm)]
    exact hhi

/-! ## Congruence -/

section

variable {L m : ℕ} {a a' b b' : List ℤ} (hA : RetAgree L m a a') (hB : RetAgree L m b b')

include hA hB

/-- The product at a retained leaf. -/
theorem leafProduct_congr {l : List ℕ} (hl : l.length = L) (hd : ∀ d ∈ l, d < 10)
    (hc : l.count 9 ≤ m) : leafProduct a b l = leafProduct a' b' l := by
  rw [leafProduct, leafProduct, hA l hl hd hc, hB l hl hd hc]

/-- The value of a box. -/
theorem boxValue_congr {t e : ℕ} (T : List ℤ) (root : ℕ) {l : List ℕ}
    (hl : l ∈ starBoxes L m t e) : boxValue a b T root e l = boxValue a' b' T root e l := by
  cases e with
  | zero =>
    obtain ⟨hlen, hd, hc⟩ := retained_of_mem_starBoxes_zero hl
    rw [boxValue_zero _ _ _ _ hd, boxValue_zero _ _ _ _ hd]
    exact leafProduct_congr hA hB hlen hd hc
  | succ e => rfl

/-- The dynamic program of Lemma 29, at a box. -/
theorem dpValueD_congr {t : ℕ} (e : ℕ) {l : List ℕ} (hl : l ∈ starBoxes L m t e) :
    dpValueD a b e l = dpValueD a' b' e l := by
  induction e generalizing l with
  | zero => exact boxValue_congr hA hB [] 0 hl
  | succ e ih =>
    obtain ⟨p, hp, hset⟩ := exists_lastStar_of_mem_starBoxes hl
    exact sumAtLastStar_congr hp fun d hd => ih (hset d hd)

/-- Inserting boxes with e stars. -/
theorem fillTrie_congr {t : ℕ} (root e : ℕ) (boxes : List (List ℕ))
    (hmem : ∀ l ∈ boxes, l ∈ starBoxes L m t e) (T : List ℤ) :
    fillTrie a b root e boxes T = fillTrie a' b' root e boxes T := by
  induction boxes generalizing T with
  | nil => rfl
  | cons l boxes ih =>
    simp only [fillTrie, List.foldl_cons]
    rw [boxValue_congr hA hB T root (hmem l (by simp))]
    exact ih (fun x hx => hmem x (by simp [hx])) _

/-- The boxes with fewer than k stars. -/
theorem fillUpTo_congr (t root k : ℕ) (T : List ℤ) :
    fillUpTo a b L m t root k T = fillUpTo a' b' L m t root k T := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fillUpTo, fillUpTo, ih]
    exact fillTrie_congr hA hB root k _ (fun _ h => h) _

/-- The trie of a tile. -/
theorem tileTrie_congr (t : ℕ) (s : TrieStore) : tileTrie a b L m t s = tileTrie a' b' L m t s := by
  unfold tileTrie tileTrieUpTo
  rw [fillUpTo_congr hA hB]

/-- The numbers that a query adds up. -/
theorem queryTerms_congr (t : ℕ) (stored : List ℕ → ℤ) {η : OutStr L}
    (hη : (innerSetO η).card = m) :
    queryTerms m t a b stored (digitsO η) = queryTerms m t a' b' stored (digitsO η) := by
  unfold queryTerms
  congr 1
  refine List.map_congr_left fun l hl => ?_
  obtain ⟨hlen, hd, hc⟩ := retained_of_mem_lowList hη hl
  exact leafProduct_congr hA hB hlen hd hc

/-- The query on the tries. -/
theorem trieQuery_congr (t : ℕ) (T : List ℤ) (root : ℕ) {η : OutStr L}
    (hη : (innerSetO η).card = m) :
    trieQuery m t a b T root (digitsO η) = trieQuery m t a' b' T root (digitsO η) := by
  unfold trieQuery
  rw [queryTerms_congr hA hB t _ hη]

end

/-- Two tiles whose arrays agree at the retained leaves. -/
def TileEnc.Agree (L m : ℕ) (x y : TileEnc) : Prop :=
  Spec.RetAgree L m x.encA y.encA ∧ Spec.RetAgree L m x.encB y.encB

/-- The tries of all tiles. -/
theorem allTries_congr {L m : ℕ} (t : ℕ) {tiles tiles' : List TileEnc}
    (h : List.Forall₂ (TileEnc.Agree L m) tiles tiles') :
    allTries L m t tiles = allTries L m t tiles' := by
  unfold allTries
  generalize (⟨[0], []⟩ : TrieStore) = s
  induction h generalizing s with
  | nil => rfl
  | cons hxy _ ih =>
    rw [List.foldl_cons, List.foldl_cons, tileTrie_congr hxy.1 hxy.2]
    exact ih _

/-- The tries of all tiles of the product, for encodings that agree at the retained leaves. -/
theorem allTries_tileList_congr {L m : ℕ} (t nB : ℕ) {encA encA' encB encB' : ℕ → Leaf L → ℤ}
    (hA : ∀ β < nB, ∀ τ, (digitsT τ).count 9 ≤ m → encA β τ = encA' β τ)
    (hB : ∀ β < nB, ∀ τ, (digitsT τ).count 9 ≤ m → encB β τ = encB' β τ) :
    allTries L m t (tileList nB encA encB) = allTries L m t (tileList nB encA' encB') := by
  refine allTries_congr t ?_
  unfold tileList
  have hrow : ∀ (is : List ℕ), (∀ β ∈ is, β < nB) →
      List.Forall₂ (TileEnc.Agree L m)
        (is.flatMap fun β => (List.range nB).map fun β' => ⟨arrT (encA β), arrT (encB β')⟩)
        (is.flatMap fun β => (List.range nB).map fun β' => ⟨arrT (encA' β), arrT (encB' β')⟩) := by
    intro is his
    induction is with
    | nil => exact List.Forall₂.nil
    | cons β is ih =>
      rw [List.flatMap_cons, List.flatMap_cons]
      refine List.rel_append ?_ (ih fun x hx => his x (by simp [hx]))
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro β' hβ'
      exact ⟨retAgree_arrT (hA β (his β (by simp))), retAgree_arrT (hB β' (List.mem_range.1 hβ'))⟩
  exact hrow _ fun β hβ => List.mem_range.1 hβ

/-! ## The clipped encoding -/

/-- The encoding with the leaves of more than r nines set to 0. -/
def clipT {L : ℕ} (r : ℕ) (f : Leaf L → ℤ) : Leaf L → ℤ :=
  fun τ => if (digitsT τ).count 9 ≤ r then f τ else 0

/-- The clipped encoding agrees with the encoding at the retained leaves. -/
theorem retAgree_clipT {L : ℕ} (r : ℕ) (f : Leaf L → ℤ) :
    RetAgree L r (arrT (clipT r f)) (arrT f) :=
  retAgree_arrT fun _ h => if_pos h

/-- A bound at the retained leaves bounds the clipped encoding everywhere. -/
theorem abs_clipT_le {L r : ℕ} {f : Leaf L → ℤ} {A : ℤ}
    (hA : ∀ τ, (digitsT τ).count 9 ≤ r → |f τ| ≤ A) (τ : Leaf L) : |clipT r f τ| ≤ A := by
  unfold clipT
  split_ifs with h
  · exact hA τ h
  · -- the leaf with all digits 0 is retained, so A ≥ 0
    obtain ⟨τ₀, h₀⟩ := exists_digitsT (L := L) (List.replicate L 0) (by simp) (by simp)
    rw [abs_zero]
    exact (abs_nonneg _).trans (hA τ₀ (by rw [h₀, List.count_replicate]; simp))

end ThreeSumApsp.Spec

end
end

section

/-!
# Theorem 30 in the light language: procedure numbers, time functions, specifications

This file contains no program, and its only proof is a short remark on the trie area when other
cells change. It states the specifications of the procedures 40 to 53 (`nineFirst` to `queryCore`).
The proof of a routine uses only the specifications of the routines that it calls.

* A routine takes its scalars and the base addresses of its arrays as arguments; no routine but
  `preCore` and `queryAt` knows the memory map. The routines for a tile assume the order in which
  their areas lie (`TileCtx.layout`).
* The specification of a routine is a proposition XSpec lim P: "procedure number Proc.x of the
  program P, started on these arguments in a memory that satisfies this, ends within tX steps with
  this result in a memory that satisfies that". The file of x proves XSpec for every program P that
  holds the body of x at the number Proc.x and meets the specifications of the routines that x
  calls. A caller assumes XSpec and feeds it to the rule for calls. XSpec holds at every depth d of
  calls that leaves the levels which x needs below itself.
* Conventions of the programs: the result of a procedure is what it leaves in its local 0; locals
  that are not arguments start at 0. In the proofs, lines such as "have hw := C.std.space_le" or
  "obtain ⟨⟩ := areas p t b0" state the facts on the limits and on the map that the later steps use.
* The larger routines have two records: XArgs holds the arguments and the data behind them, and
  XPre lim μ x says what the routine assumes about the limits and the memory.
* The pure models are those of the specifications of Section 4 (strings are lists of digits, level 1
  first: P_ij is 3(i - 1) + (j - 1), P₀ is 9, the star is 10).
* Time functions are definitions. The time function of a caller is written in terms of the time
  functions of its callees. Their constants are upper bounds, some with room to spare; only the
  shape matters. The lemmas `within8_tAllTiles` and `exists_tQueryCore_le` compare `tAllTiles` and
  `tQueryCore` with the expressions (8) and L ∑ α_d of the paper.
* Tries use addresses relative to the base tr of the trie area: the cell tr + a of the memory is the
  cell a of the trie array T. The area has cap cells, of which the first T.length are in use;
  nothing is assumed about the others (a new vertex clears its eleven cells); the number T.length
  is kept in the cell fp outside the area.

The routines, the pure functions that model them, and the lemmas that say what the models compute:

| number | routine | model | what is proved about the model |
|---|---|---|---|
| 40 | `nineFirst` | `nineFirst` | `head?_nineStrs`: it is the first string of `nineStrs` |
| 41 | `nineNext` | `nineNext` | `nineNext_getElem`: from string i of `nineStrs` to string i + 1 |
| 42 | `scatter` | `scatter`, `starRunIf` | `lowList` and `boxesOf` are built from them |
| 43 | `starFirst` | `starFirst`, `lastStar` | `starBoxes` is `nineStrs` mapped by `starFirst` |
| 44 | `horner` | `ofDigitList 10` | `ofDigitList_digitsT`: the code of a leaf |
| 45 | `lookup` | `trieLookup` | `TrieRep.lookup`, `TrieRep.walkOK` |
| 46 | `insert` | `trieInsert` | `TrieRep.insert`, `TrieRep.insertOK` |
| 47 | `newRoot` | `trieNew` | `TrieRep.new` |
| 48 | `sumTen` | sum of `tenValues` | `exists_lastStar_of_mem_starBoxes`, `abs_dp_partial_sum_le` |
| 49 | `fillList` | `fillTrie` | `fillTrie_rep`, `length_fillTrie_le` |
| 50 | `tile` | `tileTrie` | `fillUpTo_rep`, `length_tileTrie_le` |
| 51 | `allTiles` | `allTries` | `allTries_rep`, `length_allTries_le`, `lookup_allTries` |
| 52 | `outDigits` | `OutDigitsArgs.digits` | `digitsO_outStrOfPos`: the string of a position |
| 53 | `queryCore` | `trieQuery`, `queryTerms` | `trieQuery_allTries`, `abs_query_partial_sum_le` |

The last line of the table continues with `Theorem30.correct`. The model `boxValue` is computed by a
part of `fillList`, which calls `sumTen` for a box with stars.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec

/-! ## Vocabulary -/

/-- The trie area of cap cells from tr: its first cells hold the array T, and the cell fp holds the
length of T. Nothing is assumed about the rest of the area. -/
structure TrieMem (μ : ℕ → ℤ) (tr cap fp : ℕ) (T : List ℤ) : Prop where
  seg : Seg μ tr T
  free : μ fp = T.length
  le_cap : T.length ≤ cap
  fp_out : fp < tr ∨ tr + cap ≤ fp

/-- The trie area stays as it is if its cells and the cell fp do not change. -/
theorem TrieMem.keep {μ μ' : ℕ → ℤ} {tr cap fp : ℕ} {T : List ℤ} (h : TrieMem μ tr cap fp T)
    (hs : SameOn (fun b => Inside tr cap b ∨ b = fp) μ μ' := by light_keep) :
    TrieMem μ' tr cap fp T :=
  have hle := h.le_cap
  ⟨h.seg.keep, (hs fp (.inr rfl)).trans h.free, hle, h.fp_out⟩

/-- The memory μ' agrees with μ outside the trie area and the cell fp. -/
abbrev SameOutsideTrie (μ μ' : ℕ → ℤ) (tr cap fp : ℕ) : Prop :=
  SameOn (fun b => Outside tr cap b ∧ b ≠ fp) μ μ'

/-! ## Procedure numbers

The numbers 0 to 39 belong to Section 2, the numbers from 40 on to Section 4. This file fixes 40 to
53; the files of the other routines of Section 4 fix theirs. -/

namespace Proc
/-- The numbers of the fourteen routines, in the order in which they call each other. -/
abbrev nineFirst : ℕ := 40
@[inherit_doc nineFirst] abbrev nineNext : ℕ := 41
@[inherit_doc nineFirst] abbrev scatter : ℕ := 42
@[inherit_doc nineFirst] abbrev starFirst : ℕ := 43
@[inherit_doc nineFirst] abbrev horner : ℕ := 44
@[inherit_doc nineFirst] abbrev lookup : ℕ := 45
@[inherit_doc nineFirst] abbrev insert : ℕ := 46
@[inherit_doc nineFirst] abbrev newRoot : ℕ := 47
@[inherit_doc nineFirst] abbrev sumTen : ℕ := 48
@[inherit_doc nineFirst] abbrev fillList : ℕ := 49
@[inherit_doc nineFirst] abbrev tile : ℕ := 50
@[inherit_doc nineFirst] abbrev allTiles : ℕ := 51
@[inherit_doc nineFirst] abbrev outDigits : ℕ := 52
@[inherit_doc nineFirst] abbrev queryCore : ℕ := 53
end Proc

/-! ## Time functions -/

/-- The routines with one loop over a string of n or L digits: a constant number of steps for each
digit. -/
def tNineFirst (n : ℕ) : ℕ := 30 * n + 30
@[inherit_doc tNineFirst] def tNineNext (n : ℕ) : ℕ := 90 * n + 60
@[inherit_doc tNineFirst] def tScatter (L : ℕ) : ℕ := 60 * L + 30
@[inherit_doc tNineFirst] def tStarFirst (L : ℕ) : ℕ := 50 * L + 30
@[inherit_doc tNineFirst] def tHorner (L : ℕ) : ℕ := 20 * L + 10
@[inherit_doc tNineFirst] def tLookup (L : ℕ) : ℕ := 20 * L + 12
@[inherit_doc tNineFirst] def tInsert (L : ℕ) : ℕ := 220 * L + 20
/-- Eleven cells are cleared. -/
def tNewRoot : ℕ := 160
/-- Ten times: write a digit, look up, add. -/
def tSumTen (L : ℕ) : ℕ := 10 * (tLookup L + 40) + 30
/-- A round for one box: stars, value (both branches are paid for), insertion, next leaf. -/
def tFillRound (L : ℕ) : ℕ :=
  tStarFirst L + tHorner L + tSumTen L + tInsert L + tNineNext L + 116
/-- One box: the test of the loop and a round. -/
def tFillStep (L : ℕ) : ℕ := tFillRound L + 4
/-- The boxes with a given number of stars, cnt of them. -/
def tFillList (L cnt : ℕ) : ℕ := tNineFirst L + cnt * tFillStep L + 60
/-- The trie of a tile: its root, then the boxes with 0, …, m - t stars. -/
def tTile (L m t : ℕ) : ℕ :=
  tNewRoot + ((List.range (m - t + 1)).map fun e => tFillList L (starBoxes L m t e).length + 60).sum
    + 60
/-- All tiles. -/
def tAllTiles (L m t nB : ℕ) : ℕ := nB * (nB * (tTile L m t + 80) + 40) + 30
@[inherit_doc tNineFirst] def tOutDigits (L : ℕ) : ℕ := 70 * L + 40
/-- A query, once the digits of its output string are known. -/
def tQueryCore (L m t : ℕ) : ℕ :=
  2 * tNineFirst m + (lowList m t []).length * (tScatter L + tHorner L + tNineNext m + 90)
    + (boxesOf m t []).length * (tScatter L + tLookup L + tNineNext m + 90) + 120

/-! ## The enumeration of the strings with a bounded number of nines -/

/-- nineFirst(a, n, lo) writes the least string of n digits with lo nines. -/
def NineFirstSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (a n lo : ℕ) (μ : ℕ → ℤ), lo ≤ n → a + n < lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.nineFirst d [a, n, lo] μ (tNineFirst n) fun _ μ' =>
      SegN μ' a (nineFirst n lo) ∧ SameOutside μ μ' a n

/-- nineNext(a, n, lo, hi) replaces the string at a by the next one and returns 1, or leaves it and
returns 0 if it is the last one. -/
def NineNextSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (a n lo hi : ℕ) (l : List ℕ) (μ : ℕ → ℤ), SegN μ a l → l ∈ nineStrs n lo hi →
    a + n < lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.nineNext d [a, n, lo, hi] μ (tNineNext n) fun r μ' =>
      SegN μ' a ((nineNext lo hi l).getD l) ∧ r = (if (nineNext lo hi l).isSome then 1 else 0) ∧
        SameOutside μ μ' a n

/-! ## Strings -/

/-- scatter(w, s, out, L, star) writes at out the string at w with its nines replaced by the digits
of the string at s, whose leading nines are first turned into stars if star = 1. -/
def ScatterSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (w s out L : ℕ) (star : Bool) (wl sl : List ℕ) (μ : ℕ → ℤ), SegN μ w wl → SegN μ s sl →
    wl.length = L → sl.length = wl.count 9 → Apart out L w L → Apart out L s sl.length →
    w + L < lim.space → s + sl.length < lim.space → out + L < lim.space →
    ∀ d, d ≤ lim.depth →
    Meets lim P Proc.scatter d [w, s, out, L, if star then 1 else 0] μ (tScatter L) fun _ μ' =>
      SegN μ' out (scatter wl (starRunIf star sl)) ∧ SameOutside μ μ' out L

/-- starFirst(cur, box, L, e) writes at box the string at cur with its first e nines turned into
stars; it returns the position of the last star (0 if e = 0). -/
def StarFirstSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (cur box L e : ℕ) (l : List ℕ) (μ : ℕ → ℤ), SegN μ cur l → l.length = L → Apart box L cur L →
    cur + L < lim.space → box + L < lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.starFirst d [cur, box, L, e] μ (tStarFirst L) fun r μ' =>
      SegN μ' box (starFirst e l) ∧ r = ((lastStar (starFirst e l)).getD 0 : ℕ) ∧
        SameOutside μ μ' box L

/-- horner(a, L) returns the number with the L decimal digits at a, most significant first. -/
def HornerSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (a L : ℕ) (l : List ℕ) (μ : ℕ → ℤ), SegN μ a l → l.length = L → (∀ d ∈ l, d < 10) →
    a + L < lim.space →
    (10 : ℤ) ^ L ≤ lim.word →
    ∀ d, d ≤ lim.depth →
    Meets lim P Proc.horner d [a, L] μ (tHorner L) fun r μ' => r = (ofDigitList 10 l : ℕ) ∧
      μ' = μ

/-! ## Tries -/

/-- lookup(tr, root, key, L) returns the value stored for the string at key in the trie with the
given root. -/
def LookupSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (tr root key L : ℕ) (T : List ℤ) (kl : List ℕ) (μ : ℕ → ℤ), Seg μ tr T → SegN μ key kl →
    kl.length = L →
    (∀ d ∈ kl, d < 11) → WalkOK T root kl → tr + T.length < lim.space → key + L < lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.lookup d [tr, root, key, L] μ (tLookup L) fun r μ' =>
      r = trieLookup T root kl ∧ μ' = μ

/-- The arguments of insert(tr, root, key, L, val, fp), and the data behind them: the trie area of
cap cells at tr holds the array T, the cell fp holds its length, and the string kl is at key. -/
structure InsertArgs where
  (tr root key L : ℕ) (val : ℤ) (fp : ℕ)
  (cap : ℕ) (T : List ℤ) (kl : List ℕ)

/-- The values of the arguments of `insert`. -/
abbrev InsertArgs.vals (x : InsertArgs) : List ℤ := [x.tr, x.root, x.key, x.L, x.val, x.fp]

/-- What `insert` assumes: the tries and the string are in the memory, the walk down the string is
safe, there is room for one new vertex at each level, the string lies apart from the trie area and
from the free pointer, and everything lies within the memory. -/
structure InsertPre (lim : Limits) (μ : ℕ → ℤ) (x : InsertArgs) : Prop where
  trie : TrieMem μ x.tr x.cap x.fp x.T
  seg : SegN μ x.key x.kl
  len : x.kl.length = x.L
  digits : ∀ d ∈ x.kl, d < 11
  walk : InsertOK x.T x.root x.kl
  room : x.T.length + 11 * x.kl.length ≤ x.cap
  apart : Apart x.key x.kl.length x.tr x.cap := by light_arith
  free_out : Outside x.key x.kl.length x.fp := by light_arith
  area_in : x.tr + x.cap < lim.space := by light_arith
  key_in : x.key + x.kl.length < lim.space := by light_arith
  free_in : x.fp < lim.space := by light_arith

/-- insert(tr, root, key, L, val, fp) stores val for the string at key in the trie with the given
root. A new vertex is taken from the free part of the trie area, and its eleven cells are
cleared. -/
def InsertSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (x : InsertArgs) (μ : ℕ → ℤ), InsertPre lim μ x →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.insert d x.vals μ (tInsert x.L) fun _ μ' =>
      TrieMem μ' x.tr x.cap x.fp (trieInsert x.T x.root x.kl x.val) ∧
        SameOutsideTrie μ μ' x.tr x.cap x.fp

/-- newRoot(tr, fp) takes a new vertex from the free part of the trie area, clears its eleven cells,
and returns its address. -/
def NewRootSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (tr cap fp : ℕ) (T : List ℤ) (μ : ℕ → ℤ), TrieMem μ tr cap fp T → T.length + 11 ≤ cap →
    tr + cap < lim.space →
    fp < lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.newRoot d [tr, fp] μ tNewRoot fun r μ' =>
      r = T.length ∧ TrieMem μ' tr cap fp (trieNew T) ∧ SameOutsideTrie μ μ' tr cap fp

/-! ## The dynamic program of Lemma 29 -/

/-- The arguments of sumTen(tr, root, box, L, p), and the data behind them: the array T of the tries
is at tr, and the string l, which has a star at the position p, is at box. -/
structure SumTenArgs where
  (tr root box L p : ℕ)
  (T : List ℤ) (l : List ℕ)

/-- The values of the arguments of `sumTen`. -/
abbrev SumTenArgs.vals (x : SumTenArgs) : List ℤ := [x.tr, x.root, x.box, x.L, x.p]

/-- The ten values that `sumTen` adds up. -/
abbrev SumTenArgs.values (x : SumTenArgs) : List ℤ := tenValues (trieLookup x.T x.root) x.l x.p

/-- What `sumTen` assumes: the array of the tries and the box, which do not meet and lie within the
memory, the position of the star, that the ten strings are stored, and that the partial sums of
their values fit in a word. -/
structure SumTenPre (lim : Limits) (μ : ℕ → ℤ) (x : SumTenArgs) : Prop where
  area : Seg μ x.tr x.T
  seg : SegN μ x.box x.l
  len : x.l.length = x.L
  star : x.p < x.l.length
  digits : ∀ d ∈ x.l, d < 11
  walk : ∀ d < 10, WalkOK x.T x.root (x.l.set x.p d)
  sums : ∀ j ≤ 10, |(x.values.take j).sum| ≤ lim.word
  apart : Apart x.box x.l.length x.tr x.T.length := by light_arith
  area_in : x.tr + x.T.length < lim.space := by light_arith
  box_in : x.box + x.l.length < lim.space := by light_arith

/-- sumTen(tr, root, box, L, p) returns the sum of the ten values, looked up in the trie with the
given root, of the strings obtained from the string at box by writing 0, …, 9 at the position p; it
leaves the memory as it was. -/
def SumTenSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (x : SumTenArgs) (μ : ℕ → ℤ), SumTenPre lim μ x →
    ∀ d, d + 1 ≤ lim.depth → Meets lim P Proc.sumTen d x.vals μ (tSumTen x.L) fun r μ' =>
      r = x.values.sum ∧ μ' = μ

/-- What the routines for a tile assume about their surroundings: the parameters, the two encodings
of the tile and where they are, the trie area, two scratch strings, and the limits. -/
structure TileCtx (lim : Limits) (L m t : ℕ) (encA encB : Leaf L → ℤ)
    (aA aB tr cap fp cur box : ℕ) : Prop where
  std : Std lim
  ht : t ≤ m
  hmL : m ≤ L
  /-- Every value and every partial sum fits in a word: A and B bound the encodings at the leaves
  with at most m symbols P₀, the only ones that are read. -/
  value_le : ∃ A B : ℤ, (∀ τ, (digitsT τ).count 9 ≤ m → |encA τ| ≤ A) ∧
    (∀ τ, (digitsT τ).count 9 ≤ m → |encB τ| ≤ B) ∧ 10 ^ m * (A * B) ≤ lim.word
  pow_le : (10 : ℤ) ^ L ≤ lim.word
  /-- The two encodings, the two scratch strings, the cell fp and the trie area lie in this order,
  and the last cell of the memory lies behind them. -/
  layout : InOrder (lim.space - 1)
    [(aA, 10 ^ L), (aB, 10 ^ L), (cur, L), (box, L), (fp, 1), (tr, cap)]

/-- The memory μ' agrees with μ outside the trie area, the cell fp, and the two scratch strings. -/
abbrev SameOutsideTile (μ μ' : ℕ → ℤ) (L tr cap fp cur box : ℕ) : Prop :=
  SameOn (fun b => Outside tr cap b ∧ b ≠ fp ∧ Outside cur L b ∧ Outside box L b) μ μ'

/-- The arguments of fillList(e, root, aA, aB, tr, fp, cur, box, L, mt), with mt = m - t, and the
data behind them: the encodings encA and encB of the tile are at aA and aB; the trie area of cap
cells at tr holds the array T, and fp holds its length; cur and box (L cells each) are scratch. The
array is described as in `fillTrie_rep`: tile is the number of the trie (the number of the tile),
roots tile its root, old what the other tries hold, and lo the address from which the tries stand
in the array. -/
structure FillListArgs where
  (L m t : ℕ)
  (encA encB : Leaf L → ℤ)
  (aA aB tr cap fp cur box e tile lo : ℕ)
  roots : ℕ → ℕ
  old : ℕ × List ℕ → Option ℤ
  T : List ℤ

namespace FillListArgs

variable (x : FillListArgs)

/-- The root of the trie of the tile. -/
abbrev root : ℕ := x.roots x.tile

/-- The values of the arguments of `fillList`. -/
abbrev vals : List ℤ :=
  [x.e, x.root, x.aA, x.aB, x.tr, x.fp, x.cur, x.box, x.L, (x.m - x.t : ℕ)]

/-- The boxes that `fillList` inserts. -/
abbrev boxes : List (List ℕ) := starBoxes x.L x.m x.t x.e

/-- What the tries hold when the boxes in pre have been inserted. -/
abbrev stored (pre : List (List ℕ)) : ℕ × List ℕ → Option ℤ :=
  storedUpTo x.old x.tile (arrT x.encA) (arrT x.encB) x.L x.m x.t x.e pre

end FillListArgs

/-- What `fillList` assumes: the surroundings of a tile, a trie that holds the boxes with fewer
stars, the tries and the two encodings in the memory, and room for L vertices for each box. -/
structure FillListPre (lim : Limits) (μ : ℕ → ℤ) (x : FillListArgs) : Prop where
  ctx : TileCtx lim x.L x.m x.t x.encA x.encB x.aA x.aB x.tr x.cap x.fp x.cur x.box
  stars_le : x.e ≤ x.m - x.t
  root_ne : x.root ≠ 0
  rep : TrieRep x.L x.lo x.T x.roots (x.stored [])
  trie : TrieMem μ x.tr x.cap x.fp x.T
  segA : Seg μ x.aA (arrT x.encA)
  segB : Seg μ x.aB (arrT x.encB)
  room : x.T.length + 11 * x.L * x.boxes.length ≤ x.cap

/-- fillList(e, root, aA, aB, tr, fp, cur, box, L, mt), with mt = m - t, inserts the boxes with e
stars, with their values, into the trie of the tile, which has the given root and holds the boxes
with fewer stars; for e ≥ 1 the values are sums of ten values looked up in it. -/
def FillListSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (x : FillListArgs) (μ : ℕ → ℤ), FillListPre lim μ x →
    ∀ d, d + 2 ≤ lim.depth →
    Meets lim P Proc.fillList d x.vals μ (tFillList x.L x.boxes.length) fun _ μ' =>
      TrieMem μ' x.tr x.cap x.fp (fillTrie (arrT x.encA) (arrT x.encB) x.root x.e x.boxes x.T) ∧
        SameOutsideTile μ μ' x.L x.tr x.cap x.fp x.cur x.box

/-- The arguments of tile(aA, aB, ra, tr, fp, cur, box, L, mt), with mt = m - t, and the data behind
them: the encodings encA and encB of the tile are at aA and aB; the trie area of cap cells at tr
holds the tries s.cells of the earlier tiles, in which the values old are stored, and fp holds their
length; their roots s.roots, one for each tile, are in the cells from aR, and ra is the address of
the cell behind them; cur and box (L cells each) are scratch; the tries stand in the trie array from
the address lo on. -/
structure TileArgs where
  (L m t : ℕ)
  (encA encB : Leaf L → ℤ)
  (aA aB tr cap fp cur box aR : ℕ)
  s : TrieStore
  old : ℕ × List ℕ → Option ℤ
  lo : ℕ

/-- The trie array and the roots after the trie of the tile has been built. -/
def TileArgs.tries (x : TileArgs) : TrieStore :=
  tileTrie (arrT x.encA) (arrT x.encB) x.L x.m x.t x.s

/-- The number of cells for the roots, the older ones and the new one. -/
def TileArgs.cells (x : TileArgs) : ℕ := x.s.roots.length + 1

/-- The cells that `tile` keeps: those outside the trie area, the cell fp, the two scratch strings
and the cell of the new root. -/
abbrev TileArgs.Kept (x : TileArgs) (b : ℕ) : Prop :=
  Outside x.tr x.cap b ∧ b ≠ x.fp ∧ Outside x.cur x.L b ∧ Outside x.box x.L b ∧
    b ≠ x.aR + x.s.roots.length

/-- What `tile` assumes: the surroundings of a tile, the older tries and roots and the two encodings
in the memory, room for the new trie, and the place of the cells of the roots. -/
structure TilePre (lim : Limits) (μ : ℕ → ℤ) (x : TileArgs) : Prop where
  ctx : TileCtx lim x.L x.m x.t x.encA x.encB x.aA x.aB x.tr x.cap x.fp x.cur x.box
  rep : x.s.Holds x.L x.lo x.old
  trie : TrieMem μ x.tr x.cap x.fp x.s.cells
  roots : SegN μ x.aR x.s.roots
  segA : Seg μ x.aA (arrT x.encA)
  segB : Seg μ x.aB (arrT x.encB)
  room : x.s.cells.length + 11 * (1 + x.L * (boxes x.L x.m x.t).card) ≤ x.cap
  /-- The cells of the roots lie between the cell fp and the trie area. -/
  rootsPlace : x.fp < x.aR ∧ x.aR + x.cells ≤ x.tr

/-- `tile` builds the trie of one tile, with the values of all its boxes, on top of the older tries,
and writes its root into the cell behind the older roots. It changes only the trie area, the cell
fp, the two scratch strings and this cell. -/
def TileSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (x : TileArgs) (μ : ℕ → ℤ), TilePre lim μ x →
    ∀ d, d + 3 ≤ lim.depth → Meets lim P Proc.tile d
      [x.aA, x.aB, (x.aR + x.s.roots.length : ℕ), x.tr, x.fp, x.cur, x.box, x.L, (x.m - x.t : ℕ)] μ
      (tTile x.L x.m x.t) fun _ μ' =>
        TrieMem μ' x.tr x.cap x.fp x.tries.cells ∧ SegN μ' x.aR x.tries.roots ∧ SameOn x.Kept μ μ'

/-- The arguments of allTiles(aENCA, aENCB, nB, T, aR, tr, fp, cur, box, L, mt), with T = 10^L and
mt = m - t, and the data behind them: the encodings of the nB row bands from aENCA and of the nB
column bands from aENCB (band β at the offset β 10^L), the cells of the roots from aR (one for each
tile), the trie area of cap cells from tr, the cell fp for its length, and two scratch strings cur
and box. -/
structure AllTilesArgs where
  (L m t nB : ℕ)
  (encA encB : ℕ → Leaf L → ℤ)
  (aENCA aENCB aR tr cap fp cur box : ℕ)

/-- The tries of all tiles, and their roots. -/
def AllTilesArgs.tries (x : AllTilesArgs) : TrieStore :=
  allTries x.L x.m x.t (tileList x.nB x.encA x.encB)

/-- The cells that `allTiles` keeps: those below cur and those behind the trie area. -/
abbrev AllTilesArgs.Kept (x : AllTilesArgs) (b : ℕ) : Prop := b < x.cur ∨ x.tr + x.cap ≤ b

/-- What `allTiles` assumes: the limits, room in the trie area for the tries of all tiles, the order
of the areas, the encodings in the memory, and the trie array [0]. -/
structure AllTilesPre (lim : Limits) (μ : ℕ → ℤ) (x : AllTilesArgs) : Prop where
  std : Std lim
  t_le : x.t ≤ x.m
  m_le : x.m ≤ x.L
  /-- Every value and every partial sum fits in a word: A and B bound the encodings of the bands at
  the leaves with at most m symbols P₀, the only ones that are read. -/
  value_le : ∃ A B : ℤ, (∀ β < x.nB, ∀ τ, (digitsT τ).count 9 ≤ x.m → |x.encA β τ| ≤ A) ∧
    (∀ β < x.nB, ∀ τ, (digitsT τ).count 9 ≤ x.m → |x.encB β τ| ≤ B) ∧
    10 ^ x.m * (A * B) ≤ lim.word
  pow_le : (10 : ℤ) ^ x.L ≤ lim.word
  cap_ge : 1 + x.nB * x.nB * (11 * (1 + x.L * (boxes x.L x.m x.t).card)) ≤ x.cap
  /-- The areas lie in this order, without overlap, below the end of the memory. -/
  order : x.aENCA + x.nB * 10 ^ x.L ≤ x.aENCB ∧ x.aENCB + x.nB * 10 ^ x.L ≤ x.cur ∧
    x.cur + x.L ≤ x.box ∧ x.box + x.L ≤ x.fp ∧ x.fp < x.aR ∧
    x.aR + x.nB * x.nB ≤ x.tr ∧ x.tr + x.cap < lim.space
  segA : ∀ β < x.nB, Seg μ (x.aENCA + β * 10 ^ x.L) (arrT (x.encA β))
  segB : ∀ β < x.nB, Seg μ (x.aENCB + β * 10 ^ x.L) (arrT (x.encB β))
  trie : TrieMem μ x.tr x.cap x.fp [0]

/-- `allTiles` builds the tries of all tiles, starting from the trie array [0], and changes nothing
below cur or behind the trie area. -/
def AllTilesSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (x : AllTilesArgs) (μ : ℕ → ℤ), AllTilesPre lim μ x →
    ∀ d, d + 4 ≤ lim.depth →
    Meets lim P Proc.allTiles d [x.aENCA, x.aENCB, x.nB, (10 ^ x.L : ℕ), x.aR, x.tr, x.fp,
      x.cur, x.box, x.L, (x.m - x.t : ℕ)] μ (tAllTiles x.L x.m x.t x.nB) fun _ μ' =>
        TrieMem μ' x.tr x.cap x.fp x.tries.cells ∧ SegN μ' x.aR x.tries.roots ∧ SameOn x.Kept μ μ'

/-! ## A query -/

/-- The arguments of outDigits(gI, gJ, dI, dJ, aMASK, K0, L, wd) and the data behind them: gI and gJ
are the numbers of the blocks of I and J within their bands, dI and dJ the addresses of the base-3
digits rI and rJ of their offsets, aMASK the address of the list of the subsets (a mask of L cells
for each), k0 the number of blocks of a band, L the number of levels, m of which belong to a subset,
and wd the address of the result. -/
structure OutDigitsArgs where
  (gI gJ dI dJ aMASK k0 L wd m : ℕ)
  (rI rJ : List ℕ)

namespace OutDigitsArgs

variable (x : OutDigitsArgs)

/-- The mask of the subset of the block product (gI, gJ). -/
def mask : List Bool := unrank x.L x.m (x.gI * x.k0 + x.gJ)

/-- The address of that mask in the list of the subsets. -/
def base : ℕ := x.aMASK + (x.gI * x.k0 + x.gJ) * x.L

/-- The digits of the output string: 9 at the levels of the subset, and elsewhere 3 a + b for the
next digits a of rI and b of rJ. -/
def digits : List ℕ := outDigits x.m x.mask x.rI x.rJ

end OutDigitsArgs

/-- What `outDigits` assumes: the mask of the subset and the digits of the two offsets stand in the
memory, and the L cells from wd are apart from all three. -/
structure OutDigitsPre (lim : Limits) (μ : ℕ → ℤ) (x : OutDigitsArgs) : Prop where
  std : Std lim
  m_le : x.m ≤ x.L
  gI_lt : x.gI < x.k0
  gJ_lt : x.gJ < x.k0
  index_lt : x.gI * x.k0 + x.gJ < x.L.choose x.m
  segMask : SegN μ x.base (x.mask.map fun b => if b then 1 else 0)
  segI : SegN μ x.dI x.rI
  segJ : SegN μ x.dJ x.rJ
  lenI : x.rI.length = x.L - x.m
  lenJ : x.rJ.length = x.L - x.m
  ltI : ∀ a ∈ x.rI, a < 3
  ltJ : ∀ a ∈ x.rJ, a < 3
  apartMask : Apart x.wd x.L x.base x.L
  apartI : Apart x.wd x.L x.dI (x.L - x.m)
  apartJ : Apart x.wd x.L x.dJ (x.L - x.m)
  spaceMasks : x.aMASK + x.k0 * x.k0 * x.L < lim.space
  spaceI : x.dI + x.L < lim.space
  spaceJ : x.dJ + x.L < lim.space
  spaceDest : x.wd + x.L < lim.space

/-- `outDigits` writes the digits of the output string at wd and changes nothing else. -/
def OutDigitsSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (x : OutDigitsArgs) (μ : ℕ → ℤ), OutDigitsPre lim μ x →
    ∀ d, d ≤ lim.depth →
    Meets lim P Proc.outDigits d [x.gI, x.gJ, x.dI, x.dJ, x.aMASK, x.k0, x.L, x.wd] μ
      (tOutDigits x.L) fun _ μ' => SegN μ' x.wd x.digits ∧ SameOutside μ μ' x.wd x.L

/-- The arguments of queryCore(aA, aB, tr, root, wd, ss, box, L, m, t) and the data behind them: the
encodings encA and encB of the tile are at aA and aB, the trie array T at tr, root is the root of
the trie of the tile, the digits of the output string η are at wd; ss (m cells) and box (L cells)
are scratch. -/
structure QueryCoreArgs where
  (L m t : ℕ)
  (encA encB : Leaf L → ℤ)
  η : OutStr L
  (aA aB tr root wd ss box : ℕ)
  T : List ℤ

/-- The numbers that the query adds up, in the order in which it adds them. -/
def QueryCoreArgs.terms (x : QueryCoreArgs) : List ℤ :=
  queryTerms x.m x.t (arrT x.encA) (arrT x.encB) (trieLookup x.T x.root) (digitsO x.η)

/-- What `queryCore` assumes: the data stand in the memory, every box of the query is found in the
trie of the tile, all partial sums fit in a word, and the two scratch strings are apart from each
other and from the data. -/
structure QueryCorePre (lim : Limits) (μ : ℕ → ℤ) (x : QueryCoreArgs) : Prop where
  std : Std lim
  t_le : x.t ≤ x.m
  card : (innerSetO x.η).card = x.m
  segA : Seg μ x.aA (arrT x.encA)
  segB : Seg μ x.aB (arrT x.encB)
  segT : Seg μ x.tr x.T
  segDigits : SegN μ x.wd (digitsO x.η)
  walk : ∀ l ∈ boxesOf x.m x.t (digitsO x.η), WalkOK x.T x.root l
  sums : ∀ j, |(x.terms.take j).sum| ≤ lim.word
  /-- The products at the leaves with at most m symbols P₀, the only ones that are read. -/
  prod : ∀ τ, (digitsT τ).count 9 ≤ x.m → |x.encA τ * x.encB τ| ≤ lim.word
  pow : (10 : ℤ) ^ x.L ≤ lim.word
  ss_wd : Apart x.ss x.m x.wd x.L
  box_wd : Apart x.box x.L x.wd x.L
  ss_box : Apart x.ss x.m x.box x.L
  ss_aA : Apart x.ss x.m x.aA (10 ^ x.L)
  ss_aB : Apart x.ss x.m x.aB (10 ^ x.L)
  box_aA : Apart x.box x.L x.aA (10 ^ x.L)
  box_aB : Apart x.box x.L x.aB (10 ^ x.L)
  ss_tr : Apart x.ss x.m x.tr x.T.length
  box_tr : Apart x.box x.L x.tr x.T.length
  aA_lt : x.aA + 10 ^ x.L < lim.space
  aB_lt : x.aB + 10 ^ x.L < lim.space
  tr_lt : x.tr + x.T.length < lim.space
  wd_lt : x.wd + x.L < lim.space
  ss_lt : x.ss + x.m < lim.space
  box_lt : x.box + x.L < lim.space

/-- `queryCore` returns the sum `trieQuery` for the output string whose digits are at wd: the
products at its leaves of order below t, read from the two encodings, and what the trie with the
given root holds for its boxes. This is the sum of Lemma 28 if the trie holds the values of the
boxes (`trieQuery_allTries`). The routine changes only the two scratch strings. -/
def QueryCoreSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (x : QueryCoreArgs) (μ : ℕ → ℤ), QueryCorePre lim μ x →
    ∀ d, d + 1 ≤ lim.depth →
    Meets lim P Proc.queryCore d [x.aA, x.aB, x.tr, x.root, x.wd, x.ss, x.box, x.L, x.m, x.t] μ
      (tQueryCore x.L x.m x.t) fun r μ' =>
        r = trieQuery x.m x.t (arrT x.encA) (arrT x.encB) x.T x.root (digitsO x.η) ∧
          SameOutside2 μ μ' x.ss x.m x.box x.L

end Light.Sec4

end
end

section

/-!
# Corollaries 26 and 31 in the light language: procedure numbers, time functions and interfaces

Proof of Corollary 26: "Setting up. Let m := ⌈log₄ D⌉, and pad the inner dimension to 4^m < 4D with
zero columns of X and zero rows of Y." Proof of Corollary 31: "We repeat the proof of Corollary 26
with L := ⌈cm⌉ and t := ⌈θm⌉"; "for smaller m the corollary again holds trivially". Here a query
then computes an inner product, which takes a bounded number of steps since D is bounded.

The routines are relocatable: they receive the addresses of X and Y and a free pointer fr. From fr
on they use

    flag (1) | b0 (1) | 4^m (1) | X' (N 4^m) | Y' (4^m N) | the block of Theorem 30 from b0 on

flag = 1 says that the data structure of Theorem 30 has been built for the padded matrices X', Y';
flag = 0 that m is below the threshold m₀ (a constant of the program text) and that queries compute
inner products. Nothing is assumed about the cells from fr on.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

namespace Proc
abbrev copy : ℕ := 58
abbrev fill : ℕ := 59
abbrev log4 : ℕ := 60
abbrev padX : ℕ := 62
abbrev ipAt : ℕ := 63
abbrev pre31 : ℕ := 64
abbrev query31 : ℕ := 65
abbrev preMain31 : ℕ := 66
abbrev queryMain31 : ℕ := 67
abbrev offline32 : ℕ := 68
abbrev offlineMain32 : ℕ := 69
abbrev allInstances26 : ℕ := 70
abbrev regimeTest26 : ℕ := 71
abbrev levels31 : ℕ := 72
abbrev switch31 : ℕ := 73
end Proc

/-! ## Time functions -/

def tCopy (n : ℕ) : ℕ := 16 * n + 6
def tFill (n : ℕ) : ℕ := 13 * n + 6
def tLog4 (m : ℕ) : ℕ := 20 * m + 20
/-- For each row: a copy, a fill, and the arithmetic of the addresses. -/
def tPadX (N D' : ℕ) : ℕ := N * (16 * D' + 80) + 10
def tIpAt (D : ℕ) : ℕ := 40 * D + 20

/-! ## The small routines -/

/-- copy(src, dst, n). -/
def CopySpec (lim : Limits) (P : Program) : Prop :=
  ∀ (src dst n : ℕ) (μ : ℕ → ℤ), src + n ≤ lim.space → dst + n ≤ lim.space → n < lim.space →
      (src + n ≤ dst ∨ dst + n ≤ src) →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.copy d [src, dst, n] μ (tCopy n) fun _ μ' =>
        (∀ i < n, μ' (dst + i) = μ (src + i)) ∧ SameOutside μ μ' dst n

/-- fill(dst, n, x). -/
def FillSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (dst n : ℕ) (x : ℤ) (μ : ℕ → ℤ), dst + n ≤ lim.space → n < lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.fill d [dst, n, x] μ (tFill n) fun _ μ' =>
        (∀ i < n, μ' (dst + i) = x) ∧ SameOutside μ μ' dst n

/-- log4(D, a) returns m = ⌈log₄ D⌉ and writes 4^m to the cell a. -/
def Log4Spec (lim : Limits) (P : Program) : Prop :=
  ∀ (D₀ a : ℕ) (μ : ℕ → ℤ), a < lim.space → ((4 ^ Nat.clog 4 D₀ : ℕ) : ℤ) ≤ lim.word →
      (Nat.clog 4 D₀ : ℤ) ≤ lim.word →
    ∀ d, d ≤ lim.depth → Meets lim P Proc.log4 d [D₀, a] μ (tLog4 (Nat.clog 4 D₀)) fun r μ' =>
      r = Nat.clog 4 D₀ ∧ μ' = Function.update μ a ((4 ^ Nat.clog 4 D₀ : ℕ) : ℤ)

/-- padX(N, D, D', aX, aX') writes X, padded with zero columns to D' columns, to aX'. -/
def PadXSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (N D₀ D' aX aX' : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (μ : ℕ → ℤ), D₀ ≤ D' → 1 ≤ D' →
      MatAt μ aX X → aX + N * D₀ ≤ aX' →
    aX' + N * D' < lim.space →
    ∀ d, d + 1 ≤ lim.depth → Meets lim P Proc.padX d [N, D₀, D', aX, aX'] μ (tPadX N D') fun _ μ' =>
      MatAt μ' aX' (padInnerCols D' X) ∧ SameOutside μ μ' aX' (N * D')

/-- ipAt(I, J, N, D, aX, aY) returns (XY)[I, J] as an inner product. -/
def IpAtSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (N D₀ aX aY : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (U : ℤ)
      (μ : ℕ → ℤ) (I J : Fin N),
    1 ≤ D₀ → MatAt μ aX X → MatAt μ aY Y → (∀ i j, |X i j| ≤ U) →
        (∀ i j, |Y i j| ≤ U) → aX + N * D₀ < lim.space →
    aY + D₀ * N < lim.space → (D₀ : ℤ) * (U * U) ≤ lim.word →
    ∀ d, d ≤ lim.depth →
    Meets lim P Proc.ipAt d [(I : ℕ), (J : ℕ), N, D₀, aX, aY] μ (tIpAt D₀) fun r μ' =>
        r = (X * Y) I J ∧ μ' = μ

/-! ### copy and fill are those of the library -/

theorem copy_ok {lim : Limits} {P : Program} (hP : P[Proc.copy]? = some copyBody)
    (hstd : Std lim) : CopySpec lim P := by
  intro src dst n μ h1 h2 _ h4 d _
  exact copy_meets hP hstd.space_le h1 h2 h4

theorem fill_ok {lim : Limits} {P : Program} (hP : P[Proc.fill]? = some fillBody)
    (hstd : Std lim) : FillSpec lim P := by
  intro dst n x μ h1 _ d _
  refine (fill_meets hP hstd.space_le h1).mono le_rfl fun _ μ' h => ⟨fun i hi => ?_, h.2⟩
  have := h.1 i (by simpa using hi)
  simpa using this

/-! ### ⌈log₄ D⌉ -/

namespace Log4

/-- The locals of log4: the argument D, which the result replaces; the address a; the power of 4;
and its exponent. -/
abbrev Dim : ℕ := 0
@[inherit_doc Dim] abbrev Cell : ℕ := 1
@[inherit_doc Dim] abbrev Power : ℕ := 2
@[inherit_doc Dim] abbrev Exp : ℕ := 3

end Log4

open Log4 in
/-- log4(D, a): multiply by 4 until D is reached; store the power at a and return the exponent. -/
def log4Body : Stmt :=
  .set Power (k 1) ;; .set Exp (k 0) ;;
  .while (v Power <' v Dim) (.set Power (v Power *' k 4) ;; .set Exp (v Exp +' k 1)) ;;
  .store (v Cell) (v Power) ;; .set Dim (v Exp)

theorem log4_meets {lim : Limits} {P : Program} (hP : P[Proc.log4]? = some log4Body)
    (hstd : Std lim) : Log4Spec lim P := by
  intro D₀ a μ ha hw hmw
  refine fun d _ => ⟨log4Body, hP, ?_⟩
  have h100 := hstd.const_le
  obtain ⟨F, hF⟩ : ∃ F, F = 4 ^ Nat.clog 4 D₀ := ⟨_, rfl⟩
  have hge : D₀ ≤ F := hF ▸ Nat.le_pow_clog (by norm_num) D₀
  rw [← hF] at hw ⊢
  unfold log4Body tLog4
  -- pow := 1 ; exp := 0
  light_set 1
  light_set 0
  -- while pow < D: pow := pow * 4 ; exp := exp + 1.  Before round i, pow = 4^i and exp = i.
  refine Ends.next _ (Ends.whileBlock (fun i σ => σ = ⟨frame [D₀, a, ((4 ^ i : ℕ) : ℤ), i], μ⟩)
    (Nat.clog 4 D₀) rfl ?round ?done (hT := le_rfl))
  case round =>
    rintro i _ hi rfl
    have hlt := (Nat.lt_clog_iff_pow_lt (by norm_num)).1 hi
    have hpow : 4 ^ i * 4 ≤ F := by
      rw [hF, ← pow_succ]
      exact Nat.pow_le_pow_right (by norm_num) hi
    rw [pow_succ]
    generalize 4 ^ i = p at hlt hpow ⊢
    exact ⟨by light_side, by simp; omega, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    rw [← hF]
    refine ⟨by light_side, by simp; omega, ?_⟩
    -- mem[a] := pow ; return exp
    light_store a F
    light_set (Nat.clog 4 D₀ : ℤ)
    exact ⟨rfl, rfl⟩

end Light.Sec4

end
end

section

/-!
# Pruned encodings: the contracts

The data structure of Section 4 reads the encoding of a band only at the leaves whose code has at
most m digits 9 (the boxes with no star and the strings of the low lists).  The pruned encoder
computes only these leaves: below the term number 9 (the term P₀) it recurses with one 9 fewer
allowed, and with none left it skips that term.  The other cells of the output keep what was there.

* `ninesIdx L i`: the number of digits 9 among the L decimal digits of i (most significant first).
* `retW L r`: the number of leaves with at most r nines, `∑_{j ≤ r} C(L, j) 9^{L-j}`, by its
  recursion; the pruned encoder takes `O(retW L r)` steps.
* `RetSeg L r μ a l`: the cells from a hold l at the positions with at most r nines.
* `EncodePLSpec`, `EncodePRSpec`: the entries of the pruned encoder (procedure `pEncodeP`, arguments
  `[n, src, dst, scr, tab, p7, p10, r]`).
* `SharedReadyP`, `sharedShapeP`, `SharedSpecP`: the shared stage with pruned encodings (procedure
  `pSharedP`, the same arguments as `pShared`, budget `m`).
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-- The number of digits 9 among the `L` decimal digits of `i`, most significant first. -/
def ninesIdx : ℕ → ℕ → ℕ
  | 0, _ => 0
  | L + 1, i => (if i / 10 ^ L = 9 then 1 else 0) + ninesIdx L (i % 10 ^ L)

/-- The number of strings of `L` decimal digits with at most `r` nines. -/
def retW : ℕ → ℕ → ℕ
  | 0, _ => 1
  | L + 1, 0 => 9 * retW L 0
  | L + 1, r + 1 => 9 * retW L (r + 1) + retW L r

/-- The cells from `a` hold the list `l` at the positions whose `L` digits have at most `r`
nines. -/
def RetSeg (L r : ℕ) (μ : ℕ → ℤ) (a : ℕ) (l : List ℤ) : Prop :=
  ∀ i < l.length, ninesIdx L i ≤ r → μ (a + i) = l.getD i 0

/-! ## The numbers of the procedures (unused numbers of Section 2) -/

/-- The number of the pruned encoder. -/
def pEncodeP : ℕ := 29
/-- The number of the pruned encodeBands. -/
def pEncodeBandsP : ℕ := 30
/-- The number of the shared stage with pruned encodings. -/
def pSharedP : ℕ := 31

section Entries

variable (lim : Limits) (P : Program) (c : ℕ)

/-- encodeP(n, src, dst, scr, tab, p7, p10, r), with the coefficients φ: the encoding of the array a
at src, at the leaves with at most r nines, within c · retW n r steps. -/
def EncodePLSpec : Prop :=
  ∀ (n Lmax src dst scr tab p7 p10 r : ℕ) (μ : ℕ → ℤ) (a : LeftStr n → ℤ) (V : ℤ),
    EncodePlaces lim n Lmax src dst scr tab p7 p10 μ →
    Seg μ tab Spec.phiFlat → Seg μ src (Spec.arrL a) → (∀ u, |a u| ≤ V) →
    7 ^ (n + 1) * V ≤ lim.word →
    ∀ d, d + (n + 1) ≤ lim.depth →
    Meets lim P pEncodeP d [n, src, dst, scr, tab, p7, p10, r] μ (c * retW n r) fun _ μ' =>
      RetSeg n r μ' dst (Spec.arrT (encodingL a)) ∧ SameOutside2 μ μ' dst (10 ^ n) scr (7 ^ n)

/-- The same procedure with the coefficients ψ. -/
def EncodePRSpec : Prop :=
  ∀ (n Lmax src dst scr tab p7 p10 r : ℕ) (μ : ℕ → ℤ) (b : RightStr n → ℤ) (V : ℤ),
    EncodePlaces lim n Lmax src dst scr tab p7 p10 μ →
    Seg μ tab Spec.psiFlat → Seg μ src (Spec.arrR b) → (∀ v, |b v| ≤ V) →
    7 ^ (n + 1) * V ≤ lim.word →
    ∀ d, d + (n + 1) ≤ lim.depth →
    Meets lim P pEncodeP d [n, src, dst, scr, tab, p7, p10, r] μ (c * retW n r) fun _ μ' =>
      RetSeg n r μ' dst (Spec.arrT (encodingR b)) ∧ SameOutside2 μ μ' dst (10 ^ n) scr (7 ^ n)

end Entries

/-! ## The shared stage with pruned encodings -/

/-- What the shared stage with pruned encodings leaves behind: the tables, the directory, and the
encodings of all bands at the leaves with at most m nines. -/
structure SharedReadyP (p : Par) (hmL : p.m ≤ p.L) (aX aY b0 : ℕ)
    (X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ)
    (Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ) (μ : ℕ → ℤ) : Prop
  extends SharedTables p b0 μ where
  dir : SegN μ (p.aDIR b0) (dirList p aX aY b0)
  encA : ∀ β < p.nB, RetSeg p.L p.m μ (p.aENCA b0 + β * p.T)
    (Spec.arrT (encodingL (bandArrayL (Spec.stdLayout hmL) X β)))
  encB : ∀ β < p.nB, RetSeg p.L p.m μ (p.aENCB b0 + β * p.T)
    (Spec.arrT (encodingR (bandArrayR (Spec.stdLayout hmL) Y β)))

/-- The shape of the running time of the shared stage with pruned encodings. -/
def sharedShapeP (p : Par) : ℕ :=
  (p.L + 1) ^ 2 + (Nat.sqrt p.K + 1) + (p.KK + 1) * (p.L + 1) + (p.N + 1) * (p.Lo + 1)
    + (p.D + 1) * (p.m + 1)
    + p.nB * (retW p.L p.m + bandArrayShape p)

variable (lim : Limits) (P : Program) (c : ℕ) in
/-- sharedP(L, m, N, D, aX, aY, b0): fills the shared block, with pruned encodings. -/
def SharedSpecP : Prop :=
  ∀ (p : Par) (hmL : p.m ≤ p.L) (aX aY b0 : ℕ) (μ : ℕ → ℤ)
    (X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ)
    (Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ) (V : ℤ),
    SharedPre lim p aX aY b0 X Y V μ →
    ∀ d, d + (p.L + 3) ≤ lim.depth →
    Meets lim P pSharedP d [p.L, p.m, p.N, p.D, aX, aY, b0] μ (c * sharedShapeP p) fun _ μ' =>
      SharedReadyP p hmL aX aY b0 X Y μ' ∧ SameOutside μ μ' b0 (p.sharedEnd b0 - b0)

/-! ## Basic facts -/

/-- A full segment is a pruned one. -/
theorem Seg.retSeg {L r : ℕ} {μ : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : Seg μ a l) :
    RetSeg L r μ a l := fun _ hi _ => h.getD hi 0

/-- With a budget of at least `L` nines nothing is pruned. -/
theorem ninesIdx_le (L i : ℕ) : ninesIdx L i ≤ L := by
  induction L generalizing i with
  | zero => simp [ninesIdx]
  | succ L ih =>
    have := ih (i % 10 ^ L)
    simp only [ninesIdx]
    split_ifs <;> omega

/-- `9^L ≤ retW L r`. -/
theorem nine_pow_le_retW (L r : ℕ) : 9 ^ L ≤ retW L r := by
  induction L generalizing r with
  | zero => simp [retW]
  | succ L ih =>
    cases r with
    | zero => simp only [retW, pow_succ]; have := ih 0; omega
    | succ r => simp only [retW, pow_succ]; have := ih (r + 1); omega

/-- `retW L r ≤ 10^L`. -/
theorem retW_le (L r : ℕ) : retW L r ≤ 10 ^ L := by
  induction L generalizing r with
  | zero => simp [retW]
  | succ L ih =>
    cases r with
    | zero => simp only [retW, pow_succ]; have := ih 0; omega
    | succ r => simp only [retW, pow_succ]; have := ih (r + 1); have := ih r; omega

end Light.Sec2

end
end

section

/-!
# The memory map of Theorem 5: what depends on which cells

SharedReady.dirs lists the cells of the directory that the solver reads. SharedTables are the tables
of the shared block without the directory and the encodings; they depend only on the cells between
these two (SharedTables.congr), and all that the shared stage leaves behind depends only on the
cells of the shared block, without the last of the 32 cells of the directory, which the shared stage
does not use (SharedReady.congr, SharedReady.of_agree).
-/

public section

namespace Light.Sec2

open ThreeSumApsp

/-! ## The directory -/

variable {p : Par} {hmL : p.m ≤ p.L} {aX aY b0 : ℕ}
  {X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ}
  {Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ} {μ μ' : ℕ → ℤ}

/-- Cell j of the directory, with the address in the form in which the evaluation of mem[b0 + j]
meets it. -/
theorem SharedReady.dir_read (h : SharedReady p hmL aX aY b0 X Y μ) {j : ℕ} (hj : j < 31) :
    μ ((b0 : ℤ) + j).toNat = ((dirList p aX aY b0).getD j 0 : ℕ) := by
  rw [toNat_natCast_add_natCast]
  exact h.dir.read (by simpa [dirList] using hj)

/-- The cells of the directory that the solver reads, one equation for each. -/
theorem SharedReady.dirs (h : SharedReady p hmL aX aY b0 X Y μ) :
    μ ((b0 : ℤ) + 4).toNat = (p.Lo : ℕ) ∧ μ ((b0 : ℤ) + 7).toNat = (p.K0 : ℕ)
      ∧ μ ((b0 : ℤ) + 9).toNat = (p.nB : ℕ) ∧ μ ((b0 : ℤ) + 10).toNat = (p.T : ℕ)
      ∧ μ ((b0 : ℤ) + 17).toNat = (p.aP10 b0 : ℕ) ∧ μ ((b0 : ℤ) + 21).toNat = (p.aMASK b0 : ℕ)
      ∧ μ ((b0 : ℤ) + 22).toNat = (p.aBAND b0 : ℕ) ∧ μ ((b0 : ℤ) + 24).toNat = (p.aDIG3 b0 : ℕ)
      ∧ μ ((b0 : ℤ) + 26).toNat = (p.aENCA b0 : ℕ) ∧ μ ((b0 : ℤ) + 27).toNat = (p.aENCB b0 : ℕ)
      ∧ μ ((b0 : ℤ) + 30).toNat = (p.sharedEnd b0 : ℕ) :=
  ⟨h.dir_read (j := 4) (by omega), h.dir_read (j := 7) (by omega),
    h.dir_read (j := 9) (by omega), h.dir_read (j := 10) (by omega),
    h.dir_read (j := 17) (by omega), h.dir_read (j := 21) (by omega),
    h.dir_read (j := 22) (by omega), h.dir_read (j := 24) (by omega),
    h.dir_read (j := 26) (by omega), h.dir_read (j := 27) (by omega),
    h.dir_read (j := 30) (by omega)⟩

/-! ## Only the shared block matters -/

/-- The tables lie between the directory and the encodings: they are still there in a memory that
agrees on these cells. -/
theorem SharedTables.congr {p : Par} {b0 : ℕ} {μ μ' : ℕ → ℤ} (h : SharedTables p b0 μ)
    (he : ∀ x, p.aP3 b0 ≤ x → x < p.aENCA b0 → μ' x = μ x) : SharedTables p b0 μ' := by
  have hplaces := p.places b0
  have lp : ∀ b, (powList b (p.L + 1)).length = p.L + 1 := fun b => length_powList b _
  have lphi := Spec.length_phiFlat
  have lpsi := Spec.length_psiFlat
  refine
    { p3 := h.p3.congr fun i hi => he _ (by omega) (by rw [lp] at hi; omega)
      p4 := h.p4.congr fun i hi => he _ (by omega) (by rw [lp] at hi; omega)
      p7 := h.p7.congr fun i hi => he _ (by omega) (by rw [lp] at hi; omega)
      p10 := h.p10.congr fun i hi => he _ (by omega) (by rw [lp] at hi; omega)
      phi := h.phi.congr fun i hi => he _ (by omega) (by omega)
      psi := h.psi.congr fun i hi => he _ (by omega) (by omega)
      mask := fun s hs => (h.mask s hs).congr fun i hi => he _ (by omega) ?_
      band := fun I hI => (he _ (by omega) (by omega)).trans (h.band I hI)
      block := fun I hI => (he _ (by omega) (by omega)).trans (h.block I hI)
      dig3 := fun I hI => (h.dig3 I hI).congr fun i hi => he _ (by omega) ?_
      dig4 := fun x hx => (h.dig4 x hx).congr fun i hi => he _ (by omega) ?_ }
  · rw [List.length_map, Spec.length_unrank] at hi
    have := Nat.mul_add_lt_mul hs hi
    omega
  · have := Nat.mul_add_lt_mul hI (show i < p.Lo by simpa [ThreeSumApsp.digitList] using hi)
    omega
  · have := Nat.mul_add_lt_mul hx (show i < p.m by simpa [ThreeSumApsp.digitList] using hi)
    omega

/-- What the shared stage leaves behind is kept by a memory that agrees on the cells of the shared
block, but for cell 31 of the directory, which the shared stage does not use. -/
theorem SharedReady.congr (h : SharedReady p hmL aX aY b0 X Y μ)
    (hag : ∀ a, b0 ≤ a → a < p.sharedEnd b0 → a ≠ b0 + 31 → μ' a = μ a) :
    SharedReady p hmL aX aY b0 X Y μ' := by
  have hplaces := p.places b0
  have tb : SharedTables p b0 μ' :=
    h.toSharedTables.congr fun x hlo hx => hag x (by omega) (by omega) (by omega)
  have henc : ∀ {a β i : ℕ}, p.aENCA b0 ≤ a → a + p.nB * p.T ≤ p.sharedEnd b0 → β < p.nB →
      i < p.T → μ' (a + β * p.T + i) = μ (a + β * p.T + i) := fun ha hend hβ hi => by
    have := Nat.mul_add_lt_mul hβ hi
    exact hag _ (by omega) (by omega) (by omega)
  refine
    { tb with
      dir := h.dir.congr fun i hi => ?_
      encA := fun β hβ => (h.encA β hβ).congr fun i hi =>
        henc le_rfl (by omega) hβ (by rwa [Spec.length_arrT] at hi)
      encB := fun β hβ => (h.encB β hβ).congr fun i hi =>
        henc (by omega) (by omega) hβ (by rwa [Spec.length_arrT] at hi) }
  simp only [dirList, List.length_map, List.length_cons, List.length_nil] at hi
  simp only [Par.aDIR]
  exact hag _ (by omega) (by omega) (by omega)

/-- What the shared stage leaves behind is kept by a memory that agrees on all cells below the end
of the shared block, but for cell 31 of the directory. -/
theorem SharedReady.of_agree (h : SharedReady p hmL aX aY b0 X Y μ)
    (hag : ∀ a, a < p.sharedEnd b0 → a ≠ b0 + 31 → μ' a = μ a) :
    SharedReady p hmL aX aY b0 X Y μ' :=
  h.congr fun a _ => hag a

end Light.Sec2

end
end

section

/-!
# An entry of the product as an inner product

Proof of Corollary 26: "(For m < 60, D is bounded by a constant, and the corollary holds
trivially.)"; proof of Corollary 31: "for smaller m the corollary again holds trivially". In the
programs a query then computes an inner product, of a bounded number D of summands. The routine adds
the D products X[I, s] Y[s, J]. `ipPart` is the sum of the first s of them, with its recursion
(`ipPart_succ`), its bound (`abs_ipPart_le`) and its last value (`ipPart_full`); `ipAt_meets` is the
specification.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec Finset

namespace IpAt

/-- The locals of ipAt. The first six are its arguments I, J, N, D, aX, aY; the answer replaces I.
Then come the index s of the summand, the sum, the address of row I of X, and the address of Y[0,
J]. -/
abbrev Row : ℕ := 0
@[inherit_doc Row] abbrev Col : ℕ := 1
@[inherit_doc Row] abbrev Size : ℕ := 2
@[inherit_doc Row] abbrev Dim : ℕ := 3
@[inherit_doc Row] abbrev MatX : ℕ := 4
@[inherit_doc Row] abbrev MatY : ℕ := 5
@[inherit_doc Row] abbrev Pos : ℕ := 6
@[inherit_doc Row] abbrev Sum : ℕ := 7
@[inherit_doc Row] abbrev RowAt : ℕ := 8
@[inherit_doc Row] abbrev ColAt : ℕ := 9

end IpAt

open IpAt in
/-- ipAt(I, J, N, D, aX, aY): the inner product of row I of X and column J of Y. -/
def ipAtBody : Stmt :=
  .set Pos (k 0) ;; .set Sum (k 0) ;;
  .set RowAt (v MatX +' v Row *' v Dim) ;; .set ColAt (v MatY +' v Col) ;;
  .while (v Pos <' v Dim)
    (.set Sum (v Sum +' M (v RowAt +' v Pos) *' M (v ColAt +' v Pos *' v Size)) ;;
      .set Pos (v Pos +' k 1)) ;;
  .set Row (v Sum)

section
variable {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (I J : Fin N)

/-- The first s summands of the inner product. -/
def ipPart (s : ℕ) : ℤ := ∑ i ∈ range s, if h : i < D₀ then X I ⟨i, h⟩ * Y ⟨i, h⟩ J else 0

theorem ipPart_full : ipPart X Y I J D₀ = (X * Y) I J := by
  rw [Matrix.mul_apply, ipPart, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => by simp

theorem ipPart_succ {s : ℕ} (hs : s < D₀) :
    ipPart X Y I J (s + 1) = ipPart X Y I J s + X I ⟨s, hs⟩ * Y ⟨s, hs⟩ J := by
  rw [ipPart, Finset.sum_range_succ, dif_pos hs]
  rfl

variable {X Y}

theorem abs_mul_entry_le {U : ℤ} (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U) (s : Fin D₀) :
    |X I s * Y s J| ≤ U * U := by
  rw [abs_mul]
  exact mul_le_mul (hX _ _) (hY _ _) (abs_nonneg _) (le_trans (abs_nonneg _) (hX I s))

theorem abs_ipPart_le {U : ℤ} (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U) :
    ∀ s ≤ D₀, |ipPart X Y I J s| ≤ s * (U * U)
  | 0, _ => by simp [ipPart]
  | s + 1, hs => by
    rw [ipPart_succ X Y I J hs]
    refine (abs_add_le _ _).trans ?_
    have := abs_ipPart_le hX hY s (by omega)
    have := abs_mul_entry_le I J hX hY ⟨s, hs⟩
    push_cast
    linarith

end

theorem ipAt_meets {lim : Limits} {P : Program} (hP : P[Proc.ipAt]? = some ipAtBody)
    (hstd : Std lim) : IpAtSpec lim P := by
  intro N D₀ aX aY X Y U μ I J hD hmX hmY hX hY sX sY hU
  refine fun d _ => ⟨ipAtBody, hP, ?_⟩
  have hw := hstd.space_le
  have h100 := hstd.const_le
  have hrow : (I : ℕ) * D₀ + D₀ ≤ N * D₀ := Nat.mul_add_le_mul I.isLt le_rfl
  have hcol : (J : ℕ) < N := J.isLt
  have hN : N ≤ D₀ * N := Nat.le_mul_of_pos_left _ hD
  -- every partial sum and every product fits in a word
  have hfits : ∀ s ≤ D₀, |ipPart X Y I J s| ≤ lim.word := fun s hs =>
    (abs_ipPart_le I J hX hY s hs).trans (le_trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
        (le_trans (abs_nonneg _) (abs_mul_entry_le I J hX hY ⟨0, hD⟩))) hU)
  have hprod : ∀ s : Fin D₀, |X I s * Y s J| ≤ lim.word := fun s =>
    (abs_mul_entry_le I J hX hY s).trans (le_trans (le_mul_of_one_le_left
      (le_trans (abs_nonneg _) (abs_mul_entry_le I J hX hY s)) (by exact_mod_cast hD)) hU)
  unfold ipAtBody tIpAt
  -- s := 0 ; sum := 0 ; row := aX + I * D ; col := aY + J
  light_set 0
  light_set 0
  light_set (aX + (I : ℕ) * D₀ : ℕ)
  light_set (aY + (J : ℕ) : ℕ)
  -- while s < D: sum := sum + mem[row + s] * mem[col + s * N] ; s := s + 1
  refine Ends.next _ (Ends.whileBlock (fun s σ => σ = ⟨frame [(I : ℕ), (J : ℕ), N, D₀, aX, aY, s,
      ipPart X Y I J s, ((aX + (I : ℕ) * D₀ : ℕ) : ℤ), ((aY + (J : ℕ) : ℕ) : ℤ)], μ⟩) D₀
    (by simp [ipPart]) ?round ?done (hT := le_rfl))
  case round =>
    rintro s _ hs rfl
    have hcell : s * N + N ≤ D₀ * N := Nat.mul_add_le_mul hs le_rfl
    have hx : μ (aX + (I : ℕ) * D₀ + s) = X I ⟨s, hs⟩ := hmX I ⟨s, hs⟩
    have hy : μ (aY + (J : ℕ) + s * N) = Y ⟨s, hs⟩ J := by
      rw [← hmY ⟨s, hs⟩ J]
      congr 1
      change aY + (J : ℕ) + s * N = aY + s * N + (J : ℕ)
      omega
    have haddrX : ((aX : ℤ) + (I : ℕ) * D₀ + s).toNat = aX + (I : ℕ) * D₀ + s := by
      rw [← Int.toNat_natCast (aX + (I : ℕ) * D₀ + s)]; push_cast; rfl
    have haddrY : ((aY : ℤ) + (J : ℕ) + s * N).toNat = aY + (J : ℕ) + s * N := by
      rw [← Int.toNat_natCast (aY + (J : ℕ) + s * N)]; push_cast; rfl
    have hsum := abs_le.1 (hfits (s + 1) hs)
    have hxy := abs_le.1 (hprod ⟨s, hs⟩)
    rw [ipPart_succ X Y I J hs] at hsum ⊢
    generalize ipPart X Y I J s = S at hsum ⊢
    generalize X I ⟨s, hs⟩ = x at hx hsum hxy ⊢
    generalize Y ⟨s, hs⟩ J = y at hy hsum hxy ⊢
    exact ⟨by light_side, by simp; omega, by light_side [haddrX, haddrY, hx, hy],
      by simp [update_frame_setLocal, haddrX, haddrY, hx, hy]⟩
  case done =>
    rintro _ rfl
    -- return sum
    exact ⟨by light_side, by simp, Ends.setTo (ipPart X Y I J D₀) ⟨ipPart_full X Y I J, rfl⟩⟩

end Light.Sec4

end
end

section

/-!
# The notions of solving are monotone

That the program `P` with slope `b` solves the problem on the instances in `dom` within time `T`, at
every admissible word size, stays true for a larger slope, a smaller set of instances and a larger
time bound (`Solves.mono`).  The same holds for a two-stage data structure (`IsDataStructure.mono`).

* The item statements on the problems of the end statement use `SolvesWithin`.  It is `Solves` for
  the problem `ofEnd Q`, whose instances carry their size and a bound on their numbers
  (`solvesWithin_iff`, `solvedInTimeAt_iff`).

* A statement "there are a program and a constant `C` such that the time is at most `C f(x)`" stays
  true for every bound `g` with `f = O(g)`: `exists_solves_of_dominated`, and
  `exists_isDataStructure_of_dominated` for a data structure.
* For the bounds `O(n^a (log n)^e)` in one size: a larger exponent (`SolvedInTime.mono_exponent`),
  and a larger exponent that absorbs the logarithms (`SolvedInPolylogTime.solvedInTime`).
-/

public section

namespace ThreeSumApsp.WordRam

open EndStatement (Instr)
open Filter

/-! ## The problems of the end statement as problems in the sense of `Problem` -/

/-- An instance of a problem of the end statement, with its size `n` and a bound `U` on its
numbers. -/
structure Bounded (Q : EndStatement.Problem) where
  /-- The size. -/
  n : ℕ
  /-- The bound on the absolute values of the numbers of the input. -/
  U : ℕ
  /-- The instance. -/
  x : Q.Instance n
  /-- The numbers are bounded. -/
  bounded : ∀ a ∈ Q.input x, a.natAbs ≤ U

/-- The numbers of the input of a bounded instance are within the bound. -/
theorem Bounded.abs_le {Q : EndStatement.Problem} {x : Bounded Q} {a : ℤ} (ha : a ∈ Q.input x.x) :
    |a| ≤ (x.U : ℤ) := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast x.bounded a ha

/-- A problem of the end statement as a `Problem`, read as `EndStatement.Problem.SolvedBy` reads it:
the size is the one parameter of the word size, it stands in cell 0 in front of the input, the
verdict has to be `accept` exactly if the answer is yes, and the output has to be right. -/
abbrev ofEnd (Q : EndStatement.Problem) : Problem where
  Inst := Bounded Q
  params x := [x.n]
  input x := (x.n : ℤ) :: Q.input x.x
  IsAnswer x verdict out := (verdict = true ↔ Q.yes x.x) ∧ Q.output x.x out

/-- `EndStatement.Problem.SolvedBy` counts the output cells as `1 + len + i`, and `output` counts
them as `(len + 1) + i`. -/
theorem output_cons {W : ℕ} (c : ℤ → BitVec W) (n : ℤ) (l : List ℤ) :
    (fun i : ℕ => (c ((1 + l.length + i : ℕ) : ℤ)).toInt) = output c (n :: l).length := by
  funext i
  simp only [output, List.length_cons, Nat.add_comm 1]
  rfl

/-- `SolvesWithin` is `Solves` for the problem `ofEnd Q`, on the instances with `U = n^κ`. -/
theorem solvesWithin_iff {Q : EndStatement.Problem} {κ : ℕ} {P : List Instr} {b : ℕ} {T : ℕ → ℝ} :
    SolvesWithin Q κ P b T ↔ Solves (ofEnd Q) P b (fun x => x.U = x.n ^ κ) fun x => T x.n := by
  constructor
  · intro h x hx bits hbits
    obtain ⟨t, ht, verdict, m, hexec, hyes, hout⟩ :=
      h x.n x.x (hx ▸ x.bounded) bits (by simpa [Admissible] using hbits)
    exact ⟨t, verdict, m, ht, hexec, hyes, output_cons m x.n (Q.input x.x) ▸ hout⟩
  · intro h n x hx W hW
    obtain ⟨t, verdict, c, ht, hrun, hyes, hout⟩ :=
      h ⟨n, n ^ κ, x, hx⟩ rfl W (by simpa [Admissible] using hW)
    exact ⟨t, ht, verdict, c, hrun, hyes, (output_cons c n (Q.input x)).symm ▸ hout⟩

/-- `SolvedInTimeAt` in terms of `Solves`. -/
theorem solvedInTimeAt_iff {Q : EndStatement.Problem} {κ : ℕ} {a : ℝ} {e : ℕ} :
    SolvedInTimeAt Q κ a e ↔ ∃ (P : List Instr) (b : ℕ) (C : ℝ),
      Solves (ofEnd Q) P b (fun x => x.U = x.n ^ κ)
        fun x => C * ((x.n : ℝ) ^ a * Real.log x.n ^ e + 1) := by
  simp only [SolvedInTimeAt, solvesWithin_iff]

/-! ## Monotonicity -/

/-- `Solves` stays true for a larger slope, a smaller set of instances and a larger time bound. -/
theorem Solves.mono {prob : Problem} {P : List Instr} {b b' : ℕ} {dom dom' : prob.Inst → Prop}
    {T T' : prob.Inst → ℝ} (h : Solves prob P b dom T) (hb : b ≤ b') (hdom : ∀ x, dom' x → dom x)
    (hT : ∀ x, dom' x → T x ≤ T' x) : Solves prob P b' dom' T' := by
  intro x hx bits hadm
  obtain ⟨t, verdict, c, ht, he, ha⟩ :=
    h x (hdom x hx) bits (le_trans (Nat.mul_le_mul_right _ hb) hadm)
  exact ⟨t, verdict, c, ht.trans (hT x hx), he, ha⟩

/-- `IsDataStructure` stays true for a larger slope, a smaller set of instances and larger
bounds. -/
theorem IsDataStructure.mono {P Q : List Instr} {qI qJ qOut : ℤ} {b b' : ℕ} {extra : List ℤ}
    {dom dom' : ThinPair → Prop} {Tp Sp Tq Tp' Sp' Tq' : ThinPair → ℝ}
    (h : IsDataStructure P Q qI qJ qOut b extra dom Tp Sp Tq) (hb : b ≤ b')
    (hdom : ∀ x, dom' x → dom x) (hTp : ∀ x, dom' x → Tp x ≤ Tp' x)
    (hSp : ∀ x, dom' x → Sp x ≤ Sp' x) (hTq : ∀ x, dom' x → Tq x ≤ Tq' x) :
    IsDataStructure P Q qI qJ qOut b' extra dom' Tp' Sp' Tq' := by
  intro x hx bits hadm
  obtain ⟨tp, tq, c, htp, htq, hrun, hspace, hserves⟩ :=
    h x (hdom x hx) bits (le_trans (Nat.mul_le_mul_right _ hb) hadm)
  refine ⟨tp, tq, c, htp.trans (hTp x hx), htq.trans (hTq x hx), hrun, fun a ha => hspace a ?_,
    hserves⟩
  have := hSp x hx
  rcases ha with ha | ha
  · left; linarith
  · right; linarith

/-! ## Bounds up to a constant -/

/-- A program that solves a problem in time `O(f)` solves it in time `O(f')` if `f = O(f')`. -/
theorem exists_solves_of_dominated {prob : Problem} {dom dom' : prob.Inst → Prop}
    {f f' : prob.Inst → ℝ}
    (h : ∃ (P : List Instr) (b : ℕ) (C : ℝ), Solves prob P b dom fun x => C * f x)
    (hdom : ∀ x, dom' x → dom x) (hf : Dominated dom' f f')
    (hf0 : ∀ x, dom' x → 0 ≤ f x := by intro _ _; positivity) :
    ∃ (P : List Instr) (b : ℕ) (C : ℝ), Solves prob P b dom' fun x => C * f' x := by
  obtain ⟨P, b, C, h⟩ := h
  obtain ⟨K, -, hf⟩ := hf.const_mul_of_nonneg C hf0
  exact ⟨P, b, K, h.mono le_rfl hdom hf⟩

/-- A data structure with the bounds `O(f)`, `O(f)`, `O(g)` is one with the bounds `O(f')`, `O(f')`,
`O(g')` if `f = O(f')` and `g = O(g')`. -/
theorem exists_isDataStructure_of_dominated {dom dom' : ThinPair → Prop}
    {f f' g g' : ThinPair → ℝ}
    (h : ∃ (P Q : List Instr) (qI qJ qOut : ℤ) (b : ℕ) (C : ℝ), IsDataStructure P Q qI qJ qOut b []
      dom (fun x => C * f x) (fun x => C * f x) (fun x => C * g x))
    (hdom : ∀ x, dom' x → dom x) (hf : Dominated dom' f f') (hg : Dominated dom' g g')
    (hf0 : ∀ x, dom' x → 0 ≤ f x := by intro _ _; positivity)
    (hg0 : ∀ x, dom' x → 0 ≤ g x := by intro _ _; positivity)
    (hf'0 : ∀ x, dom' x → 0 ≤ f' x := by intro _ _; positivity)
    (hg'0 : ∀ x, dom' x → 0 ≤ g' x := by intro _ _; positivity) :
    ∃ (P Q : List Instr) (qI qJ qOut : ℤ) (b : ℕ) (C : ℝ), IsDataStructure P Q qI qJ qOut b []
      dom' (fun x => C * f' x) (fun x => C * f' x) (fun x => C * g' x) := by
  obtain ⟨P, Q, qI, qJ, qOut, b, C, h⟩ := h
  obtain ⟨K₁, hK₁, hf⟩ := hf.const_mul_of_nonneg C hf0
  obtain ⟨K₂, hK₂, hg⟩ := hg.const_mul_of_nonneg C hg0
  have hf' : ∀ x, dom' x → C * f x ≤ (K₁ + K₂) * f' x := fun x hx =>
    (hf x hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK₂) (hf'0 x hx))
  exact ⟨P, Q, qI, qJ, qOut, b, K₁ + K₂, h.mono le_rfl hdom hf' hf' fun x hx =>
    (hg x hx).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK₁) (hg'0 x hx))⟩

/-! ## Bounds in one size -/

/-- The bound `O(n^a (log n)^e)` may be replaced by a bound `O(n^a' (log n)^e')` that is at least as
large, up to a constant, for all large `n`. -/
theorem SolvedInTimeAt.of_eventually_le {Q : EndStatement.Problem} {κ : ℕ} {a a' C : ℝ} {e e' : ℕ}
    (h : SolvedInTimeAt Q κ a e)
    (hle : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ a * Real.log n ^ e ≤ C * ((n : ℝ) ^ a' * Real.log n ^ e')) :
    SolvedInTimeAt Q κ a' e' := by
  have hall : Dominated (fun _ : ℕ => True) (fun n => (n : ℝ) ^ a * Real.log n ^ e + 1)
      fun n => (n : ℝ) ^ a' * Real.log n ^ e' + 1 :=
    (Dominated.of_eventually_add_one hle fun n => by positivity).add
      (.of_le fun n _ => le_add_of_nonneg_left (by positivity))
  exact solvedInTimeAt_iff.2 (exists_solves_of_dominated (solvedInTimeAt_iff.1 h) (fun _ hx => hx)
    (hall.comp (fun x : Bounded Q => x.n) fun _ _ => trivial))

/-- A bound `O(n^a (log n)^e)` is a bound `O(n^a' (log n)^e)` for `a ≤ a'`. -/
theorem SolvedInTime.mono_exponent {Q : EndStatement.Problem} {a a' : ℝ} {e : ℕ}
    (h : SolvedInTime Q a e) (ha : a ≤ a') : SolvedInTime Q a' e := fun κ =>
  (h κ).of_eventually_le (C := 1) <| (eventually_ge_atTop 1).mono fun n hn =>
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 hn) ha)
      (by positivity)).trans_eq (one_mul _).symm

/-- A bound `O(n^a (log n)^e)` is a bound `O(n^a (log n)^{O(1)})`. -/
theorem SolvedInTime.solvedInPolylogTime {Q : EndStatement.Problem} {a : ℝ} {e : ℕ}
    (h : SolvedInTime Q a e) : SolvedInPolylogTime Q a :=
  fun κ => ⟨e, h κ⟩

/-- A bound `O(n^a (log n)^{O(1)})` is a bound `O(n^a')` for `a < a'`. -/
theorem SolvedInPolylogTime.solvedInTime {Q : EndStatement.Problem} {a a' : ℝ}
    (h : SolvedInPolylogTime Q a) (ha : a < a') : SolvedInTime Q a' 0 := fun κ =>
  let ⟨e, he⟩ := h κ
  he.of_eventually_le (C := 1) <| by
    simpa only [one_mul, pow_zero, mul_one] using eventually_mul_rpow_mul_log_pow_le 1 ha e

end ThreeSumApsp.WordRam

end
end

section

/-!
# Padding X with zero columns

Proof of Corollary 26: "pad the inner dimension to 4^m < 4D with zero columns of X". Row by row: a
copy of the row and a fill with zeros. The invariant `PadX.Rows` says that the first i rows of the
padded matrix have been written; `PadX.Rows.succ` is what a round does to the memory, and
`padX_meets` the specification.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

namespace PadX

/-- The local variables of padX: the arguments N, D, D', aX, aX', the row, and a result that is not
used. -/
abbrev Height : ℕ := 0
@[inherit_doc Height] abbrev Width : ℕ := 1
@[inherit_doc Height] abbrev Padded : ℕ := 2
@[inherit_doc Height] abbrev Source : ℕ := 3
@[inherit_doc Height] abbrev Dest : ℕ := 4
@[inherit_doc Height] abbrev Row : ℕ := 5
@[inherit_doc Height] abbrev Unused : ℕ := 6

end PadX

open PadX in
/-- padX(N, D, D', aX, aX'): for each row i, copy its D entries from aX + i D to aX' + i D', and
fill the D' - D cells behind them with zeros. -/
def padXBody : Stmt :=
  .for Row (v Height) (
    .call Proc.copy [v Source +' v Row *' v Width, v Dest +' v Row *' v Padded, v Width] Unused ;;
    .call Proc.fill [v Dest +' v Row *' v Padded +' v Width, v Padded -' v Width, k 0] Unused)

namespace PadX

variable {N D₀ D' aX aX' i : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ} {μ μ' μ₁ μ₂ : ℕ → ℤ}

/-- The memory before row i: the first i rows of the padded matrix stand at aX', and no cell outside
them has changed. -/
def Rows (μ : ℕ → ℤ) (aX' D' : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (i : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ (r : Fin N) (j : Fin D'), (r : ℕ) < i → μ' (aX' + r * D' + j) = padInnerCols D' X r j) ∧
    SameOutside μ μ' aX' (i * D')

/-- A round: row i of X has been copied, and zeros have been written behind it. -/
theorem Rows.succ (h : Rows μ aX' D' X i μ') (hX : MatAt μ aX X) (hsep : aX + N * D₀ ≤ aX')
    (hi : i < N) (hcopy : ∀ j < D₀, μ₁ (aX' + i * D' + j) = μ' (aX + i * D₀ + j))
    (hout₁ : SameOutside μ' μ₁ (aX' + i * D') D₀)
    (hfill : ∀ j < D' - D₀, μ₂ (aX' + i * D' + D₀ + j) = 0)
    (hout₂ : SameOutside μ₁ μ₂ (aX' + i * D' + D₀) (D' - D₀)) (hDD : D₀ ≤ D') :
    Rows μ aX' D' X (i + 1) μ₂ := by
  have hrow : i * D₀ + D₀ ≤ N * D₀ := Nat.mul_add_le_mul hi le_rfl
  refine ⟨fun r j hr => ?_, fun b hb => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
    · -- an earlier row lies below the cells that the round has written
      have := Nat.mul_add_lt_mul hlt j.isLt
      rw [hout₂ _ (.inl (by omega)), hout₁ _ (.inl (by omega))]
      exact h.1 r j hlt
    · by_cases hj : (j : ℕ) < D₀
      · -- an entry of X, which is as at the start
        rw [heq, hout₂ _ (.inl (by omega)), hcopy _ hj, h.2 _ (.inl (by omega)), padInnerCols,
          dif_pos hj, ← heq]
        exact hX r ⟨j, hj⟩
      · -- a zero
        have hcell : aX' + (r : ℕ) * D' + (j : ℕ) = aX' + i * D' + D₀ + ((j : ℕ) - D₀) := by
          rw [heq]; omega
        rw [hcell, hfill _ (by have := j.isLt; omega), padInnerCols, dif_neg hj]
  · rw [Nat.succ_mul] at hb
    rw [hout₂ b (by omega), hout₁ b (by omega), h.2 b (by omega)]

end PadX

open PadX in
theorem padX_meets {lim : Limits} {P : Program} (hP : P[Proc.padX]? = some padXBody)
    (hcopy : CopySpec lim P) (hfill : FillSpec lim P) (hstd : Std lim) : PadXSpec lim P := by
  intro N D₀ D' aX aX' X μ hDD hD1 hX hsep hsp
  refine fun d hd => ⟨padXBody, hP, ?_⟩
  have hw := hstd.space_le
  have h100 := hstd.const_le
  have hN : N ≤ N * D' := Nat.le_mul_of_pos_right _ hD1
  have hsub : (D' : ℤ) - D₀ = ((D' - D₀ : ℕ) : ℤ) := (Nat.cast_sub hDD).symm
  unfold padXBody tPadX
  -- for i < N
  refine Ends.for (fun i σ => ∃ (r : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame [N, D₀, D', aX, aX', i, r], μ'⟩ ∧ Rows μ aX' D' X i μ') N (16 * D' + 60)
    ?start ?round ?done ?bound
  case start =>
    exact ⟨0, μ, by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl,
      fun r j hr => absurd hr (Nat.not_lt_zero _), fun _ _ => rfl⟩
  case bound =>
    rintro i _ - - ⟨r, μ', rfl, -⟩
    simp
  case done =>
    rintro _ - ⟨r, μ', rfl, hrows, hout⟩
    exact ⟨fun r j => hrows r j r.isLt, hout⟩
  case round =>
    rintro i _ hi - ⟨r, μ', rfl, hrows⟩
    -- row i of X and row i of the padded matrix lie within their arrays
    have hsrc : i * D₀ + D₀ ≤ N * D₀ := Nat.mul_add_le_mul hi le_rfl
    have hdst : i * D' + D' ≤ N * D' := Nat.mul_add_le_mul hi le_rfl
    -- copy(aX + i D, aX' + i D', D)
    refine Ends.callToThen (hcopy (aX + i * D₀) (aX' + i * D') D₀ μ' (by omega) (by omega)
      (by omega) (.inl (by omega)) _ (by omega)) ?_ (hT := by simp [tCopy]; omega)
    rintro - μ₁ ⟨hc, hout₁⟩
    -- fill(aX' + i D' + D, D' - D, 0)
    refine Ends.callTo (hfill (aX' + i * D' + D₀) (D' - D₀) 0 μ₁ (by omega) (by omega) _
      (by omega)) ?_ (by light_side [hsub]) (hT := by simp [tCopy, tFill]; omega)
    rintro r' μ₂ ⟨hf, hout₂⟩
    exact ⟨by simp, r', μ₂, by rw [update_frame_setLocal]; rfl,
      hrows.succ hX hsep hi hc hout₁ hf hout₂ hDD⟩

end Light.Sec4

end
end

section

/-!
# Theorem 5 as a program: the report

Section 2.4.4: "and report, for each (I, J) ∈ W, the value at its output string."

The pruned recursions leave the values in the sorted order of the wanted positions.  report puts
them back in the order in which the positions were given: OUT[PERM[i]] := SV[i].  It is the
counterpart of gather, which reads through the permutation.  `report_entry` is one loop with the
invariant `ReportInv`; the places PERM[i] are different, so no value is overwritten
(`ReportInv.write`).
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-- report(w, perm, sv, out): OUT[PERM[i]] := SV[i] for all i < w.  π is the list in PERM, a list of
w different indices below w; the output lies below PERM and SV. -/
def ReportSpec (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (w perm sv out : ℕ) (π : List ℕ) (vals : List ℤ) (μ : ℕ → ℤ),
    SegN μ perm π → Seg μ sv vals → π.length = w → vals.length = w → π.Nodup →
    (∀ i ∈ π, i < w) → out + w ≤ perm → out + w ≤ sv → perm + w ≤ lim.space →
    sv + w ≤ lim.space →
    ∀ d, d ≤ lim.depth → Meets lim P pReport d [w, perm, sv, out] μ (c * (w + 1)) fun _ μ' =>
      (∀ i < w, μ' (out + π.getD i 0) = vals.getD i 0) ∧ SameOutside μ μ' out w

namespace ReportLocal

/-- The number w of wanted positions. -/
abbrev LEN : ℕ := 0
/-- The permutation, sorted order to given order. -/
abbrev PERM : ℕ := 1
/-- The values, in sorted order. -/
abbrev VALS : ℕ := 2
/-- The output. -/
abbrev OUT : ℕ := 3
/-- The place i in the sorted order. -/
abbrev POS : ℕ := 4

end ReportLocal

open ReportLocal in
/-- report(w, perm, sv, out): OUT[PERM[i]] := VALS[i] for i < w, where VALS is the array at sv. -/
def reportBody : Stmt :=
  .for POS (v LEN) (.store (v OUT +' M (v PERM +' v POS)) (M (v VALS +' v POS)))

variable {lim : Limits} {P : Program} {c i : ℕ} {μ μ' : ℕ → ℤ}

/-! ## The report -/

/-- The first i values have been put in their places, and only the output has changed. -/
structure ReportInv (w out : ℕ) (π : List ℕ) (vals : List ℤ) (μ : ℕ → ℤ) (i : ℕ) (μ' : ℕ → ℤ) :
    Prop where
  done : ∀ j < i, μ' (out + π.getD j 0) = vals.getD j 0
  rest : SameOutside μ μ' out w

/-- One more value is put in its place; the places are different, so no earlier value is lost. -/
theorem ReportInv.write {w out : ℕ} {π : List ℕ} {vals : List ℤ}
    (inv : ReportInv w out π vals μ i μ') (hlen : π.length = w) (hnodup : π.Nodup)
    (hlt : ∀ x ∈ π, x < w) (hi : i < w) :
    ReportInv w out π vals μ (i + 1)
      (Function.update μ' (out + π.getD i 0) (vals.getD i 0)) := by
  have hplace : π.getD i 0 < w := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact hlt _ (List.getElem_mem _)
  refine ⟨fun j hj => ?_, inv.rest.update ⟨by omega, by omega⟩ _⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt' | rfl
  · have hne : π.getD j 0 ≠ π.getD i 0 := by
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact fun h => by have := (List.Nodup.getElem_inj_iff hnodup).1 h; omega
    rw [Function.update_of_ne (by omega)]
    exact inv.done j hlt'
  · exact Function.update_self _ _ _

/-- **report** does what `ReportSpec` says: OUT[π[i]] = SV[i] for i < w, and no cell outside the
output has changed, in at most 20 (w + 1) steps. -/
theorem report_entry (std : Std lim) (hP : P[pReport]? = some reportBody) (hc : 20 ≤ c) :
    ReportSpec lim P c := by
  intro w perm sv out π vals μ hπ hvals hlenπ hlenv hnodup hlt hperm hsv hpermle hsvle d _
  have hw := std.space_le
  have h100 := std.const_le
  refine .mono_const (.of_body hP ?_) hc
  -- for i < w
  refine Ends.forFrame (ReportInv w out π vals μ) w ?start ?round ?done
  case start => exact ⟨fun _ h => absurd h (by omega), .refl⟩
  case round =>
    intro i μ' hi inv
    have hplace : π.getD i 0 < w := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hlt _ (List.getElem_mem _)
    have hreadP : μ' (perm + i) = (π.getD i 0 : ℕ) := by
      rw [inv.rest _ (by omega), hπ i (by simpa [hlenπ] using hi), List.getElem_map,
        List.getD_eq_getElem _ _ (by omega)]
    have hreadV : μ' (sv + i) = vals.getD i 0 := by
      rw [inv.rest _ (by omega), hvals.getD (by omega) 0]
    simp only [List.getD_eq_getElem?_getD] at hplace hreadP
    -- mem[out + mem[perm + i]] := mem[sv + i]
    light_store (out + π.getD i 0) (vals.getD i 0) using hreadP, hreadV
    exact ⟨rfl, inv.write hlenπ hnodup hlt hi⟩
  case done => exact fun μ' inv => ⟨inv.done, inv.rest⟩

end Light.Sec2

end
end

section

/-!
# The input array of a band: what the loops compute

The input array of a band (Sections 2.3.3 and 2.3.4) holds entries of the matrix at the codes of
certain strings and 0 elsewhere.  The table of subsets lists subsets of size m of the L levels:
`Spec.unrank L m s` is the mask of subset number s, and the block product (g, h) of a tile uses
subset number g K₀ + h.  No program text occurs here.  `BandArgs` collects the arguments of
bandArray: the number of a row, the address of a mask and the code of a string are functions of
them.

* The code of a left or right string is computed level by level: `codeUpTo` is the code of the first
  l levels.  One more level appends the next outer digit, or 3 plus the next inner digit
  (`codeUpTo_succ`), and after all levels the code is `Spec.gluedCode` (`codeUpTo_unrank`).
* The numbers that occur are small (`BandArgs.rowNo_lt`, `subsetIndex_lt`, `BandArgs.code_lt`).
* The array is filled in the order of the tuples (g, h, r, k), not of the codes.  `OverwrittenWith`
  says of two memories that cells of the array were overwritten only with the entries of the target
  list, so that a cell that is right stays right.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec2

/-! ## The code of a string, level by level -/

section code
variable {bs : List Bool} {o i : List ℕ} {l : ℕ}

/-- The code of the first l levels: Horner's rule in base 7 on the outer digits o and 3 plus the
inner digits i, interleaved along the mask bs. -/
def codeUpTo (bs : List Bool) (o i : List ℕ) (l : ℕ) : ℕ :=
  ThreeSumApsp.ofDigitList 7 ((Spec.gluedDigits bs o i).take l)

/-- One more level. -/
theorem codeUpTo_succ (hl : l < bs.length) :
    codeUpTo bs o i (l + 1) = codeUpTo bs o i l * 7 +
      if bs.getD l false then (i.map (3 + ·)).getD ((bs.take l).count true) 0
      else o.getD ((bs.take l).count false) 0 := by
  rw [codeUpTo, ThreeSumApsp.ofDigitList_take_succ 7 _ (by rwa [Spec.length_gluedDigits]),
    Spec.gluedDigits, ThreeSumApsp.getD_weaveList, if_pos hl]
  rfl

/-- The code of l levels is below 7^l. -/
theorem codeUpTo_lt (ho : ∀ x ∈ o, x < 3) (hi : ∀ x ∈ i, x < 4) (hl : l ≤ bs.length) :
    codeUpTo bs o i l < 7 ^ l := by
  have hlt := ThreeSumApsp.ofDigitList_lt ((Spec.gluedDigits bs o i).take l) fun d hd =>
    Spec.lt_of_mem_gluedDigits ho hi d (List.mem_of_mem_take hd)
  rwa [List.length_take, Spec.length_gluedDigits, Nat.min_eq_left hl] at hlt

end code

/-- On the mask of a subset of the table and the digits of a row and a column, the code of all
levels is `Spec.gluedCode`. -/
theorem codeUpTo_unrank (L m s r k : ℕ) :
    codeUpTo (Spec.unrank L m s) (ThreeSumApsp.digitList 3 (L - m) r) (ThreeSumApsp.digitList 4 m k)
        L
      = Spec.gluedCode L m (Spec.unrank L m s) r k := by
  rw [codeUpTo, List.take_of_length_le (by simp [Spec.length_unrank]), Spec.gluedCode]

/-! ## Sizes -/

/-- A band has at most 7^L rows. -/
private theorem bandSize_le (L m : ℕ) : bandSize L m ≤ 7 ^ L := by
  have hK0 : ThreeSumApsp.K0 L m ≤ 2 ^ L := (Nat.sqrt_le_self _).trans (Nat.choose_le_two_pow _ _)
  have hN0 : ThreeSumApsp.N0 L m ≤ 3 ^ L := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
  calc bandSize L m ≤ 2 ^ L * 3 ^ L := Nat.mul_le_mul hK0 hN0
    _ = 6 ^ L := by rw [← Nat.mul_pow]
    _ ≤ 7 ^ L := Nat.pow_le_pow_left (by omega) _

/-- The arguments of bandArray. -/
structure BandArgs where
  /-- The parameters L, m, N. -/
  p : Par
  /-- The number of the band. -/
  β : ℕ
  /-- 0 for a row band of X, 1 for a column band of Y. -/
  side : ℕ
  /-- The address of the matrix. -/
  aA : ℕ
  /-- The step from a row (of X, or column of Y) to the next. -/
  sI : ℕ
  /-- The step from a column of X (or row of Y) to the next. -/
  sK : ℕ
  /-- The address of the table of subsets. -/
  mask : ℕ
  /-- The address of the table of digits in base 3. -/
  dig3 : ℕ
  /-- The address of the table of digits in base 4. -/
  dig4 : ℕ
  /-- The address of the array. -/
  arr : ℕ

namespace BandArgs
variable (A : BandArgs)

/-- The number of the block of rows of the matrix `X` (`side = 0`), or of columns of the matrix `Y`
(any other side), for the block product `(g, h)`. -/
def blockNo (g h : ℕ) : ℕ := A.β * A.p.K0 + if A.side = 0 then g else h

/-- The number of the row of `X` (or column of `Y`) for the block product `(g, h)` and the row `r`
of the block. -/
def rowNo (g h r : ℕ) : ℕ := A.blockNo g h * A.p.N0 + r

/-- The address of the mask of the subset of the block product `(g, h)`. -/
def maskRow (g h : ℕ) : ℕ := A.mask + (g * A.p.K0 + h) * A.p.L

/-- The code of the string for the block product `(g, h)`, the row `r` and the column `k`. -/
def code (g h r k : ℕ) : ℕ :=
  Spec.gluedCode A.p.L A.p.m (Spec.unrank A.p.L A.p.m (g * A.p.K0 + h)) r k

/-- A code is below `7^L`. -/
theorem code_lt (g h r k : ℕ) : A.code g h r k < A.p.S7 :=
  Spec.gluedCode_lt A.p.m (Spec.length_unrank ..) r k

variable {A}

/-- The numbers of the rows, and of the blocks, of the padded matrix stay small. -/
theorem rowNo_lt {g h r : ℕ} (hβ : A.β < A.p.nB) (hg : g < A.p.K0) (hh : h < A.p.K0)
    (hr : r < A.p.N0) :
    A.rowNo g h r < A.p.N + A.p.S7 ∧ A.blockNo g h * A.p.N0 < A.p.N + A.p.S7 ∧
      A.blockNo g h < A.p.N + A.p.S7 ∧ A.β * A.p.K0 < A.p.N + A.p.S7 := by
  -- row < nB K₀ N₀ ≤ N + K₀ N₀ - 1 < N + 7^L, and the other three numbers are at most the row.
  have hposition : (if A.side = 0 then g else h) < A.p.K0 := by split <;> assumption
  have hblock : A.β * A.p.K0 + A.p.K0 ≤ A.p.nB * A.p.K0 := Nat.mul_add_le_mul hβ le_rfl
  have hrow : A.blockNo g h * A.p.N0 + A.p.N0 ≤ A.p.nB * A.p.K0 * A.p.N0 :=
    Nat.mul_add_le_mul (show A.blockNo g h < A.p.nB * A.p.K0 by unfold blockNo; omega) le_rfl
  have hbands : A.p.nB * A.p.K0 * A.p.N0 = numBands A.p.L A.p.m A.p.N * bandSize A.p.L A.p.m := by
    rw [Nat.mul_assoc]
    rfl
  have hpad : numBands A.p.L A.p.m A.p.N * bandSize A.p.L A.p.m
      ≤ A.p.N + bandSize A.p.L A.p.m - 1 := Nat.div_mul_le_self _ _
  have hsize := bandSize_le A.p.L A.p.m
  have hsize_pos : 0 < bandSize A.p.L A.p.m :=
    Nat.mul_pos (by change 0 < A.p.K0; omega) (N0_pos _ _)
  have hle : A.blockNo g h ≤ A.blockNo g h * A.p.N0 := Nat.le_mul_of_pos_right _ (by omega)
  have hS7 : A.p.S7 = 7 ^ A.p.L := rfl
  have hfirst : A.β * A.p.K0 ≤ A.blockNo g h := Nat.le_add_right ..
  unfold rowNo
  omega

/-- The offset of a row in its block. -/
theorem rowNo_mod (g h : ℕ) {r : ℕ} (hr : r < A.p.N0) : A.rowNo g h r % A.p.N0 = r := by
  unfold rowNo
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]

end BandArgs

/-- g K₀ + h is the number of a subset of the table. -/
theorem subsetIndex_lt (p : Par) {g h : ℕ} (hg : g < p.K0) (hh : h < p.K0) :
    g * p.K0 + h < p.KK ∧ g * p.K0 + h < p.L.choose p.m :=
  ⟨Nat.mul_add_lt_mul hg hh, Spec.tableIndex_lt p.L p.m (⟨g, hg⟩, ⟨h, hh⟩)⟩

/-- `binom(L, m)`, `K₀`, `N₀` and `L` are at most `7^L`. -/
theorem Par.sizes_le_S7 (p : Par) :
    p.L.choose p.m ≤ p.S7 ∧ p.K0 ≤ p.S7 ∧ p.N0 ≤ p.S7 ∧ p.L < p.S7 := by
  have hchoose : p.L.choose p.m ≤ 2 ^ p.L := Nat.choose_le_two_pow _ _
  have hpow : 2 ^ p.L ≤ 7 ^ p.L := Nat.pow_le_pow_left (by omega) _
  have hK0 : p.K0 ≤ p.L.choose p.m := Nat.sqrt_le_self _
  have hN0 : p.N0 ≤ 7 ^ p.L :=
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)).trans (Nat.pow_le_pow_left (by omega) _)
  have hL : p.L < 7 ^ p.L := Nat.lt_pow_self (by omega)
  have hS7 : p.S7 = 7 ^ p.L := rfl
  omega

/-! ## Overwriting with the entries of a target list -/

section ext
variable {T : List ℤ} {arr n : ℕ} {μ μ' μ'' : ℕ → ℤ}

/-- The memory μ' agrees with μ outside the n cells from arr, and each of these cells holds what it
held in μ or the entry of the target T. -/
def OverwrittenWith (T : List ℤ) (arr n : ℕ) (μ μ' : ℕ → ℤ) : Prop :=
  SameOutside μ μ' arr n ∧ ∀ c < n, μ' (arr + c) = μ (arr + c) ∨ μ' (arr + c) = T.getD c 0

/-- Nothing has been written. -/
theorem OverwrittenWith.refl : OverwrittenWith T arr n μ μ := ⟨.refl, fun _ _ => Or.inl rfl⟩

/-- First some writes, then more. -/
theorem OverwrittenWith.trans (h₁ : OverwrittenWith T arr n μ μ')
    (h₂ : OverwrittenWith T arr n μ' μ'') : OverwrittenWith T arr n μ μ'' := by
  refine ⟨h₁.1.trans h₂.1, fun c hc => ?_⟩
  rcases h₂.2 c hc with h | h
  · exact (h₁.2 c hc).imp h.trans h.trans
  · exact Or.inr h

/-- One write of an entry of the target. -/
theorem OverwrittenWith.write {c : ℕ} (hc : c < n) :
    OverwrittenWith T arr n μ (Function.update μ (arr + c) (T.getD c 0)) := by
  refine ⟨SameOutside.refl.update ⟨by omega, by omega⟩ _, fun x _ => ?_⟩
  by_cases hx : x = c
  · exact Or.inr (hx ▸ Function.update_self ..)
  · exact Or.inl (Function.update_of_ne (by omega) _ _)

/-- A cell that is right stays right. -/
theorem OverwrittenWith.keep (h : OverwrittenWith T arr n μ μ') {c : ℕ} (hc : c < n)
    (hr : μ (arr + c) = T.getD c 0) :
    μ' (arr + c) = T.getD c 0 :=
  (h.2 c hc).elim (·.trans hr) id

end ext

end Light.Sec2

end
end

section

/-!
# What encode computes, in the paper's terms

The result of encode is described by a recursion on positions in arrays (`encIdx`).  Here this is
linked with the definitions of the paper (Section 2.4.1) through arrays on strings as lists: if the
source holds an array on strings and the table holds the coefficients of the linear forms, then the
output holds the encoding of the array.

Both sides are treated at once, for an alphabet of seven variables with any coefficients:
`computeEncoding` is the procedure of Section 2.4.1 for such an alphabet,
`encIdx_eq_computeEncoding` says that the recursion on positions computes it, and `encode_str` is
the specification of encode in these terms. For the two alphabets of the paper the procedure gives
the two encodings (`computeEncoding_phi`, `computeEncoding_psi`).
-/

public section

open ThreeSumApsp

namespace Light.Sec2

open Finset ThreeSumApsp.Spec

/-! ## From positions to strings -/

section
variable {α : Type} [Fintype α] (e : α ≃ Fin 7) (coef : Term → α → ℤ)

/-- The recursion on positions computes the procedure of Section 2.4.1, if the array and the table
of coefficients are stored by digits. -/
private theorem encIdx_eq_computeEncoding {c : ℕ → ℤ}
    (hc : ∀ lam s, c (7 * (termIdx lam : ℕ) + (e s : ℕ)) = coef lam s) (L : ℕ)
    (A : (Fin L → α) → ℤ) {arr : ℕ → ℤ}
    (harr : ∀ j < 7 ^ L, arr j = A (decodeStr e L j)) {i : ℕ} (hi : i < 10 ^ L) :
    encIdx c L arr i = computeEncoding coef L A (decodeT L i) := by
  induction L generalizing arr i with
  | zero =>
    rw [encIdx, computeEncoding, harr 0 (by norm_num)]
    exact congrArg A (Subsingleton.elim _ _)
  | succ L ih =>
    -- The first digit of i is the digit of a term λ, and the rest of i is the code of a leaf below.
    have hpos : 0 < 10 ^ L := by positivity
    have hdigit : i / 10 ^ L < 10 := by rwa [Nat.div_lt_iff_lt_mul hpos, ← pow_succ']
    have hrest : i % 10 ^ L < 10 ^ L := Nat.mod_lt _ hpos
    obtain ⟨lam, hidx⟩ : ∃ lam : Term, ((termEquiv lam : Fin 10) : ℕ) = i / 10 ^ L :=
      ⟨termOfNat _, termIdx_termOfNat hdigit⟩
    have hleaf : decodeT (L + 1) i = Fin.cons lam (decodeT L (i % 10 ^ L)) := by
      have hcons := decodeStr_cons termEquiv lam hrest
      rwa [hidx, Nat.div_add_mod'] at hcons
    rw [encIdx, hleaf, computeEncoding, Fin.cons_zero, Fin.tail_cons]
    unfold encSlice
    -- Step (2) of the procedure of Section 2.4.1: the sum over the digits is the sum over the
    -- variables.
    refine ih _ (fun j hj => ?_) hrest
    rw [← Fin.sum_univ_eq_sum_range (fun s => c (7 * (i / 10 ^ L) + s) * arr (s * 7 ^ L + j)) 7,
      ← e.sum_comp fun s : Fin 7 => c (7 * (i / 10 ^ L) + (s : ℕ)) * arr ((s : ℕ) * 7 ^ L + j)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sliceAt, ← hidx, show ((termEquiv lam : Fin 10) : ℕ) = termIdx lam from rfl, hc,
      harr _ (by rw [pow_succ']; exact Nat.mul_add_lt_mul (e s).isLt hj), decodeStr_cons e s hj]

end

/-! ## The specification of encode, on lists -/

variable {lim : Limits} {P : Program} {d : ℕ} {μ : ℕ → ℤ} {src out scr tab p7 p10 L : ℕ} {V : ℤ}

/-- The hypotheses of encode hold if the source, the table of coefficients and the two tables of
powers are in their places and the numbers obey the bounds. -/
private theorem EncodePre.of_seg {l T : List ℤ} (lay : EncodeLayout lim src out scr tab p7 p10 L)
    (hl : l.length = 7 ^ L) (hsrc : Seg μ src l) (hV : ∀ x ∈ l, -V ≤ x ∧ x ≤ V)
    (hT : T.length = 70) (htab : Seg μ tab T) (hc : ∀ x ∈ T, -1 ≤ x ∧ x ≤ 1)
    (h7 : ∀ i < L, μ (p7 + i) = ((7 ^ i : ℕ) : ℤ)) (h10 : ∀ i < L, μ (p10 + i) = ((10 ^ i : ℕ) : ℤ))
    (hVB : ((7 ^ L : ℕ) : ℤ) * V ≤ lim.word) :
    EncodePre lim μ src out scr tab p7 p10 V L (fun j => l.getD j 0) (fun i => T.getD i 0) :=
  { lay := lay
    srcV := fun j hj => hsrc.getD (by omega) 0
    src_bound := fun j hj => by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hV _ (List.getElem_mem _)
    tabV := fun i hi => htab.getD (by omega) 0
    coef_bound := fun i hi => by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact hc _ (List.getElem_mem _)
    p7V := h7, p10V := h10, word_bound := hVB }

/-- **The encoding of an array on strings** (Section 2.4.1), for both alphabets at once.  If the
source holds the array A on the strings of length L, the table holds the coefficients, the tables of
powers are in their places and the numbers obey the bounds, then encode ends within `cEncode · 10^L`
steps, the output holds what the procedure of Section 2.4.1 computes, and only the output and the
scratch area have changed. -/
theorem encode_str {α : Type} [Fintype α] (e : α ≃ Fin 7) (coef : Term → α → ℤ) {T : List ℤ}
    (hT : T.length = 70) (hc : ∀ x ∈ T, -1 ≤ x ∧ x ≤ 1)
    (hcoef : ∀ lam s, T.getD (7 * (termIdx lam : ℕ) + (e s : ℕ)) 0 = coef lam s) {pS pE : ℕ}
    (hS : P[pS]? = some encStepBody) (hE : P[pE]? = some (encodeBody pS pE))
    (lay : EncodeLayout lim src out scr tab p7 p10 L) (A : (Fin L → α) → ℤ)
    (hsrc : Seg μ src (arrStr e A)) (hV : ∀ u, |A u| ≤ V) (htab : Seg μ tab T)
    (h7 : ∀ i < L, μ (p7 + i) = ((7 ^ i : ℕ) : ℤ)) (h10 : ∀ i < L, μ (p10 + i) = ((10 ^ i : ℕ) : ℤ))
    (hVB : ((7 ^ L : ℕ) : ℤ) * V ≤ lim.word) (hd : d + L ≤ lim.depth) :
    Ends lim P d (encodeBody pS pE) ⟨frame [L, src, out, scr, tab, p7, p10], μ⟩ (cEncode * 10 ^ L)
      fun σ' => Seg σ'.mem out (arrT (computeEncoding coef L A)) ∧
        SameOutside2 μ σ'.mem out (10 ^ L) scr (scrSize L) := by
  have hbound : ∀ x ∈ arrStr e A, -V ≤ x ∧ x ≤ V := fun x hx => by
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    exact abs_le.1 (hV _)
  have pre := EncodePre.of_seg lay (length_arrStr e A) hsrc hbound hT htab hc h7 h10 hVB
  refine (encode_spec hS hE hd pre).mono (by have := encTime_le L; omega) fun σ' h => ⟨?_, h.2⟩
  intro i hi
  rw [length_arrT] at hi
  rw [h.1 i hi,
    encIdx_eq_computeEncoding e coef hcoef L A (fun j hj => getD_arrStr_of_lt e A hj) hi,
    ← List.getD_eq_getElem _ 0, arrT, getD_arrStr_of_lt termEquiv _ hi]
  rfl

end Light.Sec2

end
end
