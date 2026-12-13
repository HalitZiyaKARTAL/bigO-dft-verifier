module

public import Submission.M32
public import Submission.M33
public import Submission.M35
public import Submission.M46

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# The shared stage with pruned encodings, as Section 4 uses it

The shared stage of Section 4 (`Sec2.SharedReadyP`) writes the encodings only at the leaves with at
most m nines, the retained leaves; the other cells of the encoding areas hold whatever was there.
The routines of Section 4 are handed what the memory holds (`memEnc`, which is a segment of the
memory by definition, `seg_memEnc`), and this agrees with the true encodings at the retained leaves
(`memEnc_eq`), which are the only ones that the data structure reads (`Spec.RetAgree`).

* The number of nines of the code of a leaf is the number of its digits 9 (`ninesIdx_ofDigitList`).
* `SharedReadyP` depends only on the cells of the shared block, without cell 31 of the directory
  (`SharedReadyP.congr`, `SharedReadyP.of_agree`), as `SharedReady` does.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## Nines of a code -/

/-- A first digit d in front of the list l. -/
theorem ofDigitList_ten_cons (d : ℕ) (l : List ℕ) :
    ofDigitList 10 (d :: l) = d * 10 ^ l.length + ofDigitList 10 l := by
  induction l using List.reverseRecOn with
  | nil => simp [ofDigitList]
  | append_singleton l x ih =>
    rw [← List.cons_append, ofDigitList_append_singleton, ofDigitList_append_singleton, ih,
      List.length_append, List.length_singleton, pow_succ]
    ring

/-- The number of nines among the L digits of the code of a list of L digits is the number of its
digits 9. -/
theorem ninesIdx_ofDigitList (l : List ℕ) (hd : ∀ d ∈ l, d < 10) :
    ninesIdx l.length (ofDigitList 10 l) = l.count 9 := by
  induction l with
  | nil => simp [ninesIdx]
  | cons d l ih =>
    have hd' := hd d (by simp)
    have hlt := ofDigitList_lt l fun x hx => hd x (by simp [hx])
    have hpos : 0 < 10 ^ l.length := Nat.pos_of_ne_zero (by positivity)
    have hdiv : (d * 10 ^ l.length + ofDigitList 10 l) / 10 ^ l.length = d := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, Nat.zero_add]
    have hmod : (d * 10 ^ l.length + ofDigitList 10 l) % 10 ^ l.length = ofDigitList 10 l := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [List.length_cons, ninesIdx, ofDigitList_ten_cons, hdiv, hmod,
      ih fun x hx => hd x (by simp [hx]), List.count_cons]
    by_cases h9 : d = 9 <;> simp [h9, Nat.add_comm]

/-- The number of nines of the code of a leaf. -/
theorem ninesIdx_codeT {L : ℕ} (τ : Leaf L) : ninesIdx L (codeT τ) = (digitsT τ).count 9 := by
  have h := ninesIdx_ofDigitList (digitsT τ) (digitsT_lt τ)
  rwa [length_digitsT, ofDigitList_digitsT] at h

/-! ## Pruned segments -/

/-- A pruned segment stays where it is if its cells do not change. -/
theorem RetSeg.congr {L r : ℕ} {μ μ' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : RetSeg L r μ a l)
    (he : ∀ i < l.length, μ' (a + i) = μ (a + i)) : RetSeg L r μ' a l :=
  fun i hi h9 => (he i hi).trans (h i hi h9)

/-- A pruned segment of an encoding holds its number at a leaf with at most r symbols P₀. -/
theorem RetSeg.read {L r : ℕ} {μ : ℕ → ℤ} {a : ℕ} {enc : Leaf L → ℤ}
    (h : RetSeg L r μ a (arrT enc)) (τ : Leaf L) (hτ : (digitsT τ).count 9 ≤ r) :
    μ (a + codeT τ) = enc τ := by
  rw [h (codeT τ) (by rw [length_arrT]; exact codeT_lt τ) (by rwa [ninesIdx_codeT]), getD_arrT]

/-! ## What the shared stage leaves behind -/

variable {p : Par} {hmL : p.m ≤ p.L} {aX aY b0 : ℕ}
  {X : Matrix (Fin p.N) (Fin (ThreeSumApsp.D p.m)) ℤ}
  {Y : Matrix (Fin (ThreeSumApsp.D p.m)) (Fin p.N) ℤ} {μ μ' : ℕ → ℤ}

/-- Cell j of the directory, with the address in the form in which the evaluation of mem[b0 + j]
meets it. -/
theorem SharedReadyP.dir_read (h : SharedReadyP p hmL aX aY b0 X Y μ) {j : ℕ} (hj : j < 31) :
    μ ((b0 : ℤ) + j).toNat = ((dirList p aX aY b0).getD j 0 : ℕ) := by
  rw [toNat_natCast_add_natCast]
  exact h.dir.read (by simpa [dirList] using hj)

/-- What the shared stage leaves behind is kept by a memory that agrees on the cells of the shared
block, but for cell 31 of the directory, which the shared stage does not use. -/
theorem SharedReadyP.congr (h : SharedReadyP p hmL aX aY b0 X Y μ)
    (hag : ∀ a, b0 ≤ a → a < p.sharedEnd b0 → a ≠ b0 + 31 → μ' a = μ a) :
    SharedReadyP p hmL aX aY b0 X Y μ' := by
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
theorem SharedReadyP.of_agree (h : SharedReadyP p hmL aX aY b0 X Y μ)
    (hag : ∀ a, a < p.sharedEnd b0 → a ≠ b0 + 31 → μ' a = μ a) :
    SharedReadyP p hmL aX aY b0 X Y μ' :=
  h.congr fun a _ => hag a

end Light.Sec2

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The encodings that the routines are handed -/

/-- The cells from a, read as an array on the leaves of depth L: what the memory holds where an
encoding should be. -/
def memEnc (μ : ℕ → ℤ) (a L : ℕ) : Leaf L → ℤ := fun τ => μ (a + codeT τ)

/-- The memory holds this array. -/
theorem seg_memEnc (μ : ℕ → ℤ) (a L : ℕ) : Seg μ a (arrT (memEnc μ a L)) := by
  intro i hi
  have hi' : i < 10 ^ L := by rwa [length_arrT] at hi
  rw [← List.getD_eq_getElem _ 0 hi, arrT, getD_arrStr_of_lt termEquiv _ hi', memEnc]
  exact congrArg (fun j => μ (a + j)) (codeStr_decodeStr termEquiv hi').symm

/-- If the memory holds a pruned segment of an encoding, the array agrees with the encoding at the
leaves with at most r symbols P₀. -/
theorem memEnc_eq {L r : ℕ} {μ : ℕ → ℤ} {a : ℕ} {enc : Leaf L → ℤ}
    (h : Sec2.RetSeg L r μ a (arrT enc)) (τ : Leaf L) (hτ : (digitsT τ).count 9 ≤ r) :
    memEnc μ a L τ = enc τ :=
  h.read τ hτ

end Light.Sec4

end
end

section

/-!
# Theorem 30 in the light language: the memory map and the invariant of the data structure

The data structure occupies one block of the memory, from a base address b0 on. First comes the
shared block of Section 2 (directory, tables, the encodings of all bands, written by the pruned
shared stage only at the leaves with at most m nines), and behind it the areas of Section 4:

    WD (L) | CUR (L) | BOX (L) | SS (m) | FP (1) | ROOTS (nB²) | TR (cap)

WD holds the digits of the output string of a query; CUR, BOX and SS are scratch strings; FP holds
the length of the trie array; ROOTS holds the roots of the tries, that of tile (β, β') in the cell
β nB + β'; TR is the trie area. Cell 31 of the directory holds t. `Areas` says where the tables that
the routines of Section 4 read and the areas of Section 4 lie, and `areas` proves it.

Two routines know this map: preCore(L, m, t, N, D, aX, aY, b0) builds the block from the matrices at
aX and aY, which lie below b0, and queryAt(I, J, b0) answers a query from it. They are relocatable,
so that Theorem 30, its offline form and Corollary 26 use the same two routines. The main procedures
of Theorem 30's programs only read the sizes from the input and compute the addresses. For Corollary
26 a routine of its own stands in between: it finds m and, from the threshold of the proof on, L and
t, writes padded copies of the matrices, and runs `preCore` on them.

Section 4.3: "Our data structure consists of three components: the list of the K₀² subsets Q
assigned to the block products of a tile […], the encodings of all row bands and all column bands,
and for every tile, the values of all its boxes". In the invariant DSReady the field shared holds
the first two, and the fields roots and trie hold the third: "for each tile we store its boxes, with
their values, in a standard trie on their strings of L symbols". The tries of all tiles lie in one
array (trie), and the table roots has the root of the trie of each tile. The invariant depends only
on the cells from b0 on, without the scratch strings (`DSReady.congr`).

The routines are handed the encodings as the memory holds them (`memRow`, `memCol`). These agree
with the true encodings at the leaves with at most m nines (`memRow_eq`, `memCol_eq`), the only
ones that the data structure reads, so they give the same tries (`allTries_mem_eq`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The map -/

/-- The digits of the output string of a query: L cells. -/
def aWD (p : Sec2.Par) (b0 : ℕ) : ℕ := p.sharedEnd b0
/-- Scratch of the preprocessing, the current leaf: L cells. -/
def aCUR (p : Sec2.Par) (b0 : ℕ) : ℕ := aWD p b0 + p.L
/-- Scratch, the current box: L cells. -/
def aBOX (p : Sec2.Par) (b0 : ℕ) : ℕ := aCUR p b0 + p.L
/-- Scratch of a query, the current string on the levels of Q: m cells. -/
def aSS (p : Sec2.Par) (b0 : ℕ) : ℕ := aBOX p b0 + p.L
/-- The cell that holds the length of the trie array. -/
def aFP (p : Sec2.Par) (b0 : ℕ) : ℕ := aSS p b0 + p.m
/-- The roots of the tries: one cell for each tile. -/
def aROOTS (p : Sec2.Par) (b0 : ℕ) : ℕ := aFP p b0 + 1
/-- The trie area. -/
def aTR (p : Sec2.Par) (b0 : ℕ) : ℕ := aROOTS p b0 + p.nB * p.nB
/-- The capacity of the trie area (`Spec.length_allTries_le`). -/
def trieCap (p : Sec2.Par) (t : ℕ) : ℕ :=
  1 + p.nB * p.nB * (11 * (1 + p.L * (boxes p.L p.m t).card))
/-- The first address behind the block (one cell is left unused, so that every address of the block
is strictly below it). -/
def top (p : Sec2.Par) (t b0 : ℕ) : ℕ := aTR p b0 + trieCap p t + 1

/-! ## Where the areas lie -/

/-- What the routines of Section 4 need of the map: the tables that they read lie one behind the
other between the directory and WD, and the areas of Section 4 behind WD. -/
structure Areas (p : Sec2.Par) (t b0 : ℕ) : Prop where
  dir : b0 + 32 ≤ p.aMASK b0
  mask : p.aMASK b0 + p.KK * p.L = p.aBAND b0
  band : p.aBAND b0 + p.N = p.aBLOCK b0
  block : p.aBLOCK b0 + p.N = p.aDIG3 b0
  dig3 : p.aDIG3 b0 + p.N * p.Lo ≤ p.aENCA b0
  enca : p.aENCA b0 + p.nB * p.T = p.aENCB b0
  encb : p.aENCB b0 + p.nB * p.T ≤ aWD p b0
  cur : aCUR p b0 = aWD p b0 + p.L
  box : aBOX p b0 = aWD p b0 + 2 * p.L
  ss : aSS p b0 = aWD p b0 + 3 * p.L
  fp : aFP p b0 = aWD p b0 + 3 * p.L + p.m
  roots : aROOTS p b0 = aWD p b0 + 3 * p.L + p.m + 1
  tr : aTR p b0 = aROOTS p b0 + p.nB * p.nB
  top : top p t b0 = aTR p b0 + trieCap p t + 1

/-- The tables and the areas lie as Areas says. -/
theorem areas (p : Sec2.Par) (t b0 : ℕ) : Areas p t b0 := by
  have hplaces := p.places b0
  have hWD : aWD p b0 = p.sharedEnd b0 := rfl
  have hCUR : aCUR p b0 = aWD p b0 + p.L := rfl
  have hBOX : aBOX p b0 = aCUR p b0 + p.L := rfl
  have hSS : aSS p b0 = aBOX p b0 + p.L := rfl
  have hFP : aFP p b0 = aSS p b0 + p.m := rfl
  have hROOTS : aROOTS p b0 = aFP p b0 + 1 := rfl
  have hTR : aTR p b0 = aROOTS p b0 + p.nB * p.nB := rfl
  have hTOP : top p t b0 = aTR p b0 + trieCap p t + 1 := rfl
  constructor <;> omega

/-- The directory lies before the areas of Section 4. -/
theorem wd_ge (p : Sec2.Par) (b0 : ℕ) : b0 + 32 ≤ aWD p b0 := by
  obtain ⟨⟩ := areas p 0 b0
  omega

/-- The shared block ends behind its base address. -/
theorem base_le_sharedEnd (p : Sec2.Par) (b0 : ℕ) : b0 ≤ p.sharedEnd b0 :=
  (Nat.le_add_right b0 32).trans (wd_ge p b0)

/-- The block holds more than its directory. -/
theorem base_add_lt_top (p : Sec2.Par) (t b0 : ℕ) : b0 + 32 < top p t b0 := by
  obtain ⟨⟩ := areas p t b0
  omega

/-- The block is not empty. -/
theorem base_lt_top (p : Sec2.Par) (t b0 : ℕ) : b0 < top p t b0 :=
  (Nat.le_add_right b0 32).trans_lt (base_add_lt_top p t b0)

/-- The block ends behind its base address. -/
theorem base_le_top (p : Sec2.Par) (t b0 : ℕ) : b0 ≤ top p t b0 := (base_lt_top p t b0).le

/-- The scratch strings of a query lie in the block. -/
theorem scratch_in_block (p : Sec2.Par) (t b0 : ℕ) :
    b0 ≤ aWD p b0 ∧ aWD p b0 + (3 * p.L + p.m) ≤ top p t b0 := by
  obtain ⟨⟩ := areas p t b0
  omega

/-! ## The directory -/

namespace Dir

/-- The cells of the directory, the first 32 cells of the block, that the routines of Section 4 use.
They hold L, m, L - m, K₀, nB, 10^L, the addresses of the tables MASK, BAND, BLOCK, DIG3 and of the
encodings ENCA, ENCB, the end of the shared block (which is the address of WD), and t. All but the
last are written by the shared stage. -/
abbrev levels : ℕ := 0
@[inherit_doc levels] abbrev inner : ℕ := 1
@[inherit_doc levels] abbrev outer : ℕ := 4
@[inherit_doc levels] abbrev blocks : ℕ := 7
@[inherit_doc levels] abbrev bands : ℕ := 9
@[inherit_doc levels] abbrev leaves : ℕ := 10
@[inherit_doc levels] abbrev mask : ℕ := 21
@[inherit_doc levels] abbrev band : ℕ := 22
@[inherit_doc levels] abbrev block : ℕ := 23
@[inherit_doc levels] abbrev digits : ℕ := 24
@[inherit_doc levels] abbrev encA : ℕ := 26
@[inherit_doc levels] abbrev encB : ℕ := 27
@[inherit_doc levels] abbrev sharedEnd : ℕ := 30
@[inherit_doc levels] abbrev switch : ℕ := 31

end Dir

/-! ## The invariant -/

/-- The encoding of the row band β. -/
def encRow (p : Sec2.Par) (hmL : p.m ≤ p.L) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (β : ℕ) : Leaf p.L → ℤ :=
  encodingL (bandArrayL (stdLayout hmL) X β)

/-- The encoding of the column band β. -/
def encCol (p : Sec2.Par) (hmL : p.m ≤ p.L) (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ)
    (β : ℕ) : Leaf p.L → ℤ :=
  encodingR (bandArrayR (stdLayout hmL) Y β)

/-- The tries of all tiles, and their roots. -/
def dsTries (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) :
    TrieStore :=
  allTries p.L p.m t (tileList p.nB (encRow p hmL X) (encCol p hmL Y))

/-- **The block from b0 on holds the data structure for X and Y.** The preprocessing establishes
this, and every query needs it and keeps it. -/
structure DSReady (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L) (aX aY b0 : ℕ)
    (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (μ : ℕ → ℤ) : Prop where
  shared : Sec2.SharedReadyP p hmL aX aY b0 X Y μ
  cellT : μ (b0 + 31) = t
  roots : SegN μ (aROOTS p b0) (dsTries p t hmL X Y).roots
  trie : Seg μ (aTR p b0) (dsTries p t hmL X Y).cells

/-- What the memory holds where the encoding of the row band β should be. -/
def memRow (p : Sec2.Par) (b0 : ℕ) (μ : ℕ → ℤ) (β : ℕ) : Leaf p.L → ℤ :=
  memEnc μ (p.aENCA b0 + β * p.T) p.L

/-- What the memory holds where the encoding of the column band β should be. -/
def memCol (p : Sec2.Par) (b0 : ℕ) (μ : ℕ → ℤ) (β : ℕ) : Leaf p.L → ℤ :=
  memEnc μ (p.aENCB b0 + β * p.T) p.L

section

variable {p : Sec2.Par} {t : ℕ} {hmL : p.m ≤ p.L} {aX aY b0 : ℕ}
  {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ} {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ} {μ μ' : ℕ → ℤ}

/-- After the shared stage the memory holds the encoding of a row band at the leaves with at most m
symbols P₀. -/
theorem memRow_eq (h : Sec2.SharedReadyP p hmL aX aY b0 X Y μ) {β : ℕ} (hβ : β < p.nB)
    (τ : Leaf p.L) (hτ : (digitsT τ).count 9 ≤ p.m) : memRow p b0 μ β τ = encRow p hmL X β τ :=
  memEnc_eq (h.encA β hβ) τ hτ

/-- The same for a column band. -/
theorem memCol_eq (h : Sec2.SharedReadyP p hmL aX aY b0 X Y μ) {β : ℕ} (hβ : β < p.nB)
    (τ : Leaf p.L) (hτ : (digitsT τ).count 9 ≤ p.m) : memCol p b0 μ β τ = encCol p hmL Y β τ :=
  memEnc_eq (h.encB β hβ) τ hτ

/-- The tries built from the encodings as the memory holds them are the tries of the data
structure. -/
theorem allTries_mem_eq (h : Sec2.SharedReadyP p hmL aX aY b0 X Y μ) :
    allTries p.L p.m t (tileList p.nB (memRow p b0 μ) (memCol p b0 μ)) = dsTries p t hmL X Y :=
  allTries_tileList_congr t p.nB (fun _ hβ τ hτ => memRow_eq h hβ τ hτ)
    (fun _ hβ τ hτ => memCol_eq h hβ τ hτ)

/-- The invariant depends only on the cells from b0 on, without the scratch strings WD, CUR, BOX,
SS. -/
theorem DSReady.congr (h : DSReady p t hmL aX aY b0 X Y μ)
    (he : ∀ a, b0 ≤ a → Outside (aWD p b0) (3 * p.L + p.m) a → μ' a = μ a) :
    DSReady p t hmL aX aY b0 X Y μ' := by
  have hend : p.sharedEnd b0 = aWD p b0 := rfl
  obtain ⟨⟩ := areas p t b0
  exact ⟨h.shared.congr fun a ha hlt _ => he a ha (by omega),
    by rw [he _ (by omega) (by omega)]; exact h.cellT,
    h.roots.congr fun i _ => he _ (by omega) (by omega),
    h.trie.congr fun i _ => he _ (by omega) (by omega)⟩

/-- A memory that differs from one that holds the data structure only on the scratch strings WD,
CUR, BOX, SS holds it too. -/
theorem DSReady.of_same (h : DSReady p t hmL aX aY b0 X Y μ)
    (hs : SameOutside μ μ' (aWD p b0) (3 * p.L + p.m)) : DSReady p t hmL aX aY b0 X Y μ' :=
  h.congr fun a _ ha => hs a ha

/-- The invariant of the data structure only depends on the cells from b0 on. -/
theorem dsReady_congr (h : DSReady p t hmL aX aY b0 X Y μ) (he : ∀ a, b0 ≤ a → μ' a = μ a) :
    DSReady p t hmL aX aY b0 X Y μ' :=
  h.congr fun a ha _ => he a ha

end

/-- The limits that the two routines need: U bounds the entries of X and Y. -/
structure Lim30 (lim : Limits) (p : Sec2.Par) (t b0 : ℕ) (U : ℤ) : Prop where
  std : Std lim
  space : top p t b0 ≤ lim.space
  /-- Every value and every partial sum fits in a word. -/
  value : 10 ^ p.m * ((7 ^ p.L * U) * (7 ^ p.L * U)) ≤ lim.word
  /-- The shared stage can compute the encodings. -/
  enc : 7 ^ (p.L + 1) * U ≤ lim.word
  /-- The shared stage can compute the table of the powers of 10. -/
  pow : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word

/-! ## The two routines that know the map -/

/-- The numbers of the two routines. -/
abbrev Proc.preCore : ℕ := 54
@[inherit_doc Proc.preCore] abbrev Proc.queryAt : ℕ := 55

/-- The time of `queryAt`. -/
def tQueryAt (L m t : ℕ) : ℕ := tOutDigits L + tQueryCore L m t + 400

/-- The time of `preCore`; c is the constant of the shared stage (`Sec2.SharedSpecP`). -/
def tPreCore (c : ℕ) (p : Sec2.Par) (t : ℕ) : ℕ :=
  c * Sec2.sharedShapeP p + tAllTiles p.L p.m t p.nB + 300

/-- queryAt(I, J, b0) returns (XY)[I, J] from the block at b0, of which it changes only cells of the
scratch strings WD to SS. -/
def QueryAtSpec (lim : Limits) (P : Program) : Prop :=
  ∀ (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L) (aX aY b0 : ℕ) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (U : ℤ) (μ : ℕ → ℤ) (I J : Fin p.N),
    t ≤ p.m → Lim30 lim p t b0 U → (∀ i j, |X i j| ≤ U) → (∀ i j, |Y i j| ≤ U) →
    DSReady p t hmL aX aY b0 X Y μ →
    ∀ d, d + 2 ≤ lim.depth →
    Meets lim P Proc.queryAt d [(I : ℕ), (J : ℕ), b0] μ (tQueryAt p.L p.m t) fun r μ' =>
      r = (X * Y) I J ∧ DSReady p t hmL aX aY b0 X Y μ' ∧
        SameOutside μ μ' (aWD p b0) (3 * p.L + p.m)

/-- preCore(L, m, t, N, D, aX, aY, b0) builds the data structure for the matrices at aX and aY in
the block from b0 on. Nothing is assumed about the content of the block. -/
def PreCoreSpec (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L) (aX aY b0 : ℕ) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (U : ℤ) (μ : ℕ → ℤ),
    t ≤ p.m → Lim30 lim p t b0 U → (∀ i j, |X i j| ≤ U) → (∀ i j, |Y i j| ≤ U) →
    MatAt μ aX X → MatAt μ aY Y → aX + p.N * p.D ≤ b0 → aY + p.D * p.N ≤ b0 →
    ∀ d, d + (p.L + 6) ≤ lim.depth →
    Meets lim P Proc.preCore d [p.L, p.m, t, p.N, p.D, aX, aY, b0] μ
      (tPreCore c p t) fun _ μ' =>
      DSReady p t hmL aX aY b0 X Y μ' ∧ SameOutside μ μ' b0 (top p t b0 - b0)

end Light.Sec4

end
end

section

/-!
# Theorem 30 in the light language: the tiles and a query against the expressions (8) and L ∑ α_d

Pure arithmetic. The routines of Section 4 have explicit time functions. This file and the next one
show that, under the hypotheses of Theorem 30 (`Hyp30`), time and space of the preprocessing are at
most a constant times the expression (8), and the time of a query is at most a constant times
L ∑_{d ≤ t} α_d.

`Within8 f` says that f is at most a constant times (8). Such bounds can be added, multiplied by a
number and passed to smaller functions. Four quantities are within (8) by the counts in the proof of
Theorem 30: the number 1, the number 10^L of leaves, the work 10^L + L 7^L for each band, and L for
each box of each tile (`within8_one` to `within8_boxes`); the next file adds a fifth, N (L + 1)
(`within8_N_mul`). Every other function is bounded by a multiple of a sum of these: here the time
for all tiles (`within8_tAllTiles`) and the space of their tries (`within8_trieSpace`). For a query
see `exists_tQueryCore_le`.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec Finset

/-! ## The hypotheses of Theorem 30, and what lies within (8) -/

/-- The hypotheses of Theorem 30 on the parameters. -/
structure Hyp30 (p : Sec2.Par) (t : ℕ) : Prop where
  m_pos : 1 ≤ p.m
  L_ge : 10 * p.m ≤ p.L
  t_le : t ≤ p.m
  N_ge : sqrtKN0 p.L p.m ≤ (p.N : ℝ)

theorem Hyp30.m_le {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) : p.m ≤ p.L := by
  have := h.L_ge
  omega

theorem Hyp30.L_pos {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) : 1 ≤ p.L := by
  have := h.L_ge
  have := h.m_pos
  omega

/-- `10^L` is within (8): it is at most the last term. -/
theorem ten_pow_le_cost8 {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) :
    (10 : ℝ) ^ p.L ≤ cost8 p.L p.m t p.N := by
  have hfirst := cost8_first_term_nonneg t p.N h.L_ge
  have hlast := Theorem30.subsets_absorbed h.L_ge h.N_ge
  rw [cost8_eq]
  linarith

/-- The expression (8) is at least 1. -/
theorem one_le_cost8 (L m t N : ℕ) (hL : 10 * m ≤ L)
    (hN : sqrtKN0 L m ≤ (N : ℝ)) : 1 ≤ cost8 L m t N := by
  have hfirst := cost8_first_term_nonneg t N hL
  have hlast := Theorem30.subsets_absorbed hL hN
  have hone : (1 : ℝ) ≤ (10 : ℝ) ^ L := one_le_pow₀ (by norm_num)
  rw [cost8_eq]
  linarith

/-- `f = O((8))`: at most a constant times the expression (8), for all parameters that satisfy the
hypotheses of Theorem 30. -/
def Within8 (f : Sec2.Par → ℕ → ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p t, Hyp30 p t → (f p t : ℝ) ≤ C * cost8 p.L p.m t p.N

namespace Within8

variable {f g : Sec2.Par → ℕ → ℕ}

/-- A smaller function. -/
theorem of_le (hg : Within8 g) (h : ∀ p t, Hyp30 p t → f p t ≤ g p t) : Within8 f :=
  let ⟨C, hC, hg⟩ := hg
  ⟨C, hC, fun p t hp => le_trans (by exact_mod_cast h p t hp) (hg p t hp)⟩

theorem add (hf : Within8 f) (hg : Within8 g) : Within8 fun p t => f p t + g p t := by
  obtain ⟨A, hA, hf⟩ := hf
  obtain ⟨B, hB, hg⟩ := hg
  refine ⟨A + B, add_nonneg hA hB, fun p t hp => ?_⟩
  rw [Nat.cast_add, add_mul]
  exact add_le_add (hf p t hp) (hg p t hp)

theorem const_mul (c : ℕ) (hf : Within8 f) : Within8 fun p t => c * f p t := by
  obtain ⟨A, hA, hf⟩ := hf
  refine ⟨c * A, by positivity, fun p t hp => ?_⟩
  rw [Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf p t hp) (Nat.cast_nonneg c)

end Within8

theorem within8_one : Within8 fun _ _ => 1 :=
  ⟨1, zero_le_one, fun p t h => by simpa using one_le_cost8 p.L p.m t p.N h.L_ge h.N_ge⟩

theorem within8_ten_pow : Within8 fun p _ => 10 ^ p.L :=
  ⟨1, zero_le_one, fun p t h => by simpa using ten_pow_le_cost8 h⟩

/-- The work for the bands: `10^L + L 7^L` for each band. -/
theorem within8_bands : Within8 fun p _ => p.nB * (10 ^ p.L + p.L * 7 ^ p.L) := by
  refine ⟨13 / 2, by norm_num, fun p t h => ?_⟩
  have hsum := Theorem30.cost8_assembly h.m_pos h.L_ge h.t_le h.N_ge
  have hboxes :
      0 ≤ (p.L : ℝ) * ((numBands p.L p.m p.N : ℝ) ^ 2 * ((boxes p.L p.m t).card : ℝ)) := by
    positivity
  have htable : 0 ≤ (K p.L p.m : ℝ) * (p.L : ℝ) := by positivity
  push_cast
  change (numBands p.L p.m p.N : ℝ) * _ ≤ _
  linarith

/-- The work for the boxes: `L` for each box of each tile. -/
theorem within8_boxes : Within8 fun p t => p.L * (p.nB ^ 2 * (boxes p.L p.m t).card) := by
  refine ⟨13, by norm_num, fun p t h => ?_⟩
  have hsum := Theorem30.cost8_assembly h.m_pos h.L_ge h.t_le h.N_ge
  have hbands :
      0 ≤ 2 * (numBands p.L p.m p.N : ℝ) * ((10 : ℝ) ^ p.L + (p.L : ℝ) * (7 : ℝ) ^ p.L) := by
    positivity
  have htable : 0 ≤ (K p.L p.m : ℝ) * (p.L : ℝ) := by positivity
  push_cast
  change (p.L : ℝ) * ((numBands p.L p.m p.N : ℝ) ^ 2 * _) ≤ _
  linarith

/-! ## The tiles -/

/-- For every e ≤ m - t with e ≤ L there is a box with e stars. -/
theorem one_le_length_starBoxes {L m t e : ℕ} (he : e ≤ m - t) (hL : e ≤ L) :
    1 ≤ (starBoxes L m t e).length := by
  have hhead := head?_nineStrs (n := L) (lo := e) (hi := m - t) hL he
  rw [starBoxes, List.length_map]
  cases hl : nineStrs L e (m - t) with
  | nil => rw [hl] at hhead; simp at hhead
  | cons a l => simp

/-- There are at least m - t + 1 boxes: one for each number of stars. -/
theorem succ_le_card_boxes {L m t : ℕ} (hL : m ≤ L) : m - t + 1 ≤ (boxes L m t).card := by
  have hsum := List.length_le_sum_of_one_le
    ((List.range (m - t + 1)).map fun e => (starBoxes L m t e).length) fun n hn => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hn
      have := List.mem_range.1 he
      exact one_le_length_starBoxes (by omega) (by omega)
  rwa [sum_length_starBoxes, List.length_map, List.length_range] at hsum

/-- The time for a tile, in closed form. -/
theorem tTile_eq (L m t : ℕ) : tTile L m t
    = tNewRoot + (m - t + 1) * (tNineFirst L + 120) + (boxes L m t).card * tFillStep L + 60 := by
  have hrounds : ∀ k, ((List.range k).map fun e => tFillList L (starBoxes L m t e).length + 60).sum
      = k * (tNineFirst L + 120)
        + ((List.range k).map fun e => (starBoxes L m t e).length).sum * tFillStep L := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tFillList]
      ring
  rw [tTile, hrounds, sum_length_starBoxes]
  ring

/-- The time for a tile, and what the loop over the tiles adds to it, is O(L) for each box (Lemma
29). The enumeration of the boxes with e stars is started once for each e ≤ m - t, in O(L) steps
each time; these m - t + 1 starts are paid for by the boxes, of which there are at least m - t + 1
(succ_le_card_boxes). -/
private theorem exists_tTile_le : ∃ c : ℕ, ∀ L m t : ℕ, 1 ≤ L → m ≤ L →
    tTile L m t + 120 ≤ c * (L * (boxes L m t).card) := by
  refine ⟨2000, fun L m t hL1 hmL => ?_⟩
  have hcard := succ_le_card_boxes (t := t) hmL
  have hstarts : (m - t + 1) * (tNineFirst L + 120) ≤ (boxes L m t).card * (tNineFirst L + 120) :=
    Nat.mul_le_mul_right _ hcard
  rw [tTile_eq]
  simp only [tFillStep, tFillRound, tStarFirst, tHorner, tSumTen, tLookup, tInsert, tNineNext,
    tNewRoot, tNineFirst] at hstarts ⊢
  generalize (boxes L m t).card = b at *
  have hb : b ≤ L * b := Nat.le_mul_of_pos_left _ hL1
  rw [show b * (30 * L + 30 + 120) = 30 * (L * b) + 150 * b by ring] at hstarts
  rw [show b * (50 * L + 30 + (20 * L + 10) + (10 * (20 * L + 12 + 40) + 30) + (220 * L + 20)
    + (90 * L + 60) + 120) = 580 * (L * b) + 790 * b by ring]
  omega

/-- **The tries of all tiles** are built within (8). -/
theorem within8_tAllTiles : Within8 fun p t => tAllTiles p.L p.m t p.nB := by
  obtain ⟨c, hc⟩ := exists_tTile_le
  refine ((within8_boxes.const_mul c).add (within8_one.const_mul 30)).of_le fun p t h => ?_
  have htile := hc p.L p.m t h.L_pos h.m_le
  have hn : p.nB ≤ p.nB ^ 2 := Nat.le_self_pow (by norm_num) _
  calc tAllTiles p.L p.m t p.nB
      = p.nB ^ 2 * (tTile p.L p.m t + 80) + p.nB * 40 + 30 := by simp only [tAllTiles]; ring
    _ ≤ p.nB ^ 2 * (tTile p.L p.m t + 80) + p.nB ^ 2 * 40 + 30 := by gcongr
    _ = p.nB ^ 2 * (tTile p.L p.m t + 120) + 30 := by ring
    _ ≤ p.nB ^ 2 * (c * (p.L * (boxes p.L p.m t).card)) + 30 := by gcongr
    _ = c * (p.L * (p.nB ^ 2 * (boxes p.L p.m t).card)) + 30 * 1 := by ring

/-- **The space of the tries and of their roots** is within (8). -/
theorem within8_trieSpace : Within8 fun p t =>
    1 + p.nB * p.nB * (11 * (1 + p.L * (boxes p.L p.m t).card)) + p.nB * p.nB := by
  refine ((within8_boxes.const_mul 23).add within8_one).of_le fun p t h => ?_
  have hcard := succ_le_card_boxes (t := t) h.m_le
  generalize (boxes p.L p.m t).card = b at *
  have hb : b ≤ p.L * b := Nat.le_mul_of_pos_left _ h.L_pos
  have htries : p.nB * p.nB * (11 * (1 + p.L * b)) ≤ p.nB * p.nB * (22 * (p.L * b)) :=
    Nat.mul_le_mul_left _ (by omega)
  have hroots : p.nB * p.nB ≤ p.nB * p.nB * (p.L * b) := Nat.le_mul_of_pos_right _ (by omega)
  rw [show 23 * (p.L * (p.nB ^ 2 * b))
    = p.nB * p.nB * (22 * (p.L * b)) + p.nB * p.nB * (p.L * b) by ring]
  omega

/-! ## A query -/

/-- The query cost of Theorem 30 is at least L. -/
theorem cast_L_le_costQuery (L m t : ℕ) : (L : ℝ) ≤ costQuery L m t := by
  have hsum : (1 : ℝ) ≤ ∑ d ∈ range (t + 1), (alpha m d : ℝ) := by
    rw [show (1 : ℝ) = (alpha m 0 : ℝ) by simp [alpha]]
    exact single_le_sum (f := fun d => (alpha m d : ℝ)) (fun _ _ => by positivity) (by simp)
  exact le_mul_of_one_le_right (Nat.cast_nonneg L) hsum

/-- The query cost of Theorem 30 is at least 1. -/
theorem one_le_costQuery {L m t : ℕ} (hm : 1 ≤ m) (hL : 10 * m ≤ L) : 1 ≤ costQuery L m t := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
  exact hL1.trans (cast_L_le_costQuery L m t)

/-- **A query**, once the digits of its output string are known, takes O(L) steps for each number
that it reads. -/
theorem exists_tQueryCore_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ L m t : ℕ, 1 ≤ L → m ≤ L → t ≤ m →
    (tQueryCore L m t : ℝ) ≤ C * costQuery L m t := by
  refine ⟨900, by norm_num, fun L m t hL1 hmL ht => ?_⟩
  have hnat : tQueryCore L m t ≤ 900 * (L * ∑ d ∈ range (t + 1), alpha m d) := by
    have hpos : 1 ≤ alpha m t := Nat.mul_pos (Nat.choose_pos ht) (by positivity)
    rw [tQueryCore, length_lowList ht [], length_boxesOf ht [], sum_range_succ]
    simp only [tScatter, tHorner, tLookup, tNineNext, tNineFirst]
    generalize ∑ d ∈ range t, alpha m d = low
    generalize alpha m t = a at *
    have hlow : low * (60 * L + 30 + (20 * L + 10) + (90 * m + 60) + 90) ≤ low * (360 * L) :=
      Nat.mul_le_mul_left _ (by omega)
    have hboxes : a * (60 * L + 30 + (20 * L + 12) + (90 * m + 60) + 90) ≤ a * (362 * L) :=
      Nat.mul_le_mul_left _ (by omega)
    have hL : L ≤ a * L := Nat.le_mul_of_pos_left _ hpos
    rw [show 900 * (L * (low + a))
      = low * (360 * L) + a * (362 * L) + 540 * (low * L) + 538 * (a * L) by ring]
    omega
  unfold costQuery
  exact_mod_cast hnat

end Light.Sec4

end
end

section

/-!
# Theorem 30 in the light language: the two routines against the expressions (8) and L ∑ α_d

Pure arithmetic, continued. Every summand of the time of the shared stage and of the length of the
shared block is at most a constant times `10^L`, or `N (L + 1)`, or the work for the bands
(`sharedShape_le`, `sharedEnd_sub_le`), and these three are within (8). The pruned shared stage of
Section 4 takes no longer (`sharedShapeP_le_sharedShape`); without `10^L`, its time is at most a
constant times `retW L m`, `N (L + 1)`, and the work for the bands (`sharedShapeP_le_ret`). With
the tiles of the previous file this gives the three bounds that leave these two files: the
preprocessing takes `O((8))` steps (`exists_tPreCore_le`), the block has `O((8))` cells (`exists_top_sub_le`), and a
query takes `O(L ∑_{d ≤ t} α_d)` steps (`exists_tQueryAt_le`).  The offline form uses them
elsewhere: its expression (9) is (8) plus |W| times the cost of a query (`Theorem30.cost9_eq`, with
the mathematics of Theorem 30), and `exists_tWantedCore_le`, beside the offline statement, puts the
two bounds together.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec Finset

/-! ## The shared stage, in natural numbers -/

/-- `(L + 1)² ≤ 10^L`. -/
theorem succ_sq_le_ten_pow (L : ℕ) : (L + 1) ^ 2 ≤ 10 ^ L := by
  have hfour : (L + 1) ^ 2 ≤ 4 ^ L := by
    induction L with
    | zero => simp
    | succ L ih =>
      calc (L + 1 + 1) ^ 2 ≤ 4 * (L + 1) ^ 2 := by
            rw [show (L + 1 + 1) ^ 2 = L * L + 4 * L + 4 by ring,
              show 4 * (L + 1) ^ 2 = 4 * (L * L) + 8 * L + 4 by ring]
            omega
        _ ≤ 4 * 4 ^ L := Nat.mul_le_mul_left _ ih
        _ = 4 ^ (L + 1) := by ring
  exact hfour.trans (Nat.pow_le_pow_left (by norm_num) L)

/-- The facts about the sizes that the two estimates below use; T is `10^L` and S7 is `7^L`. -/
private structure SizeFacts (L m K KK N0 D S7 T : ℕ) : Prop where
  sq : (L + 1) ^ 2 ≤ T
  KL : K * L ≤ T
  KND : K * N0 * D ≤ S7
  LS : L * S7 ≤ 2 * T
  ST : S7 ≤ T
  KK_le : KK ≤ K
  K_pos : 1 ≤ K
  N0_pos : 1 ≤ N0
  D_pos : 1 ≤ D
  L_pos : 1 ≤ L
  mL : m ≤ L

private theorem sizeFacts (p : Sec2.Par) (hL1 : 1 ≤ p.L) (hmL : p.m ≤ p.L) :
    SizeFacts p.L p.m p.K p.KK p.N0 p.D p.S7 p.T :=
  ⟨succ_sq_le_ten_pow p.L, Theorem30.subsets p.L p.m, Theorem30.K_mul_N0_mul_D_le p.L p.m,
    Theorem30.form_array p.L, Nat.pow_le_pow_left (by norm_num) p.L, Nat.sqrt_le _,
    Nat.choose_pos hmL, Nat.one_le_pow _ _ (by norm_num), Nat.one_le_pow _ _ (by norm_num), hL1,
    hmL⟩

/-- The time of the shared stage: a part of order `10^L`, a part of order `N L`, and a part for each
band. -/
theorem sharedShape_le (p : Sec2.Par) (hL1 : 1 ≤ p.L) (hmL : p.m ≤ p.L) : Sec2.sharedShape p
    ≤ 11 * 10 ^ p.L + (p.N + 1) * (p.L + 1) + p.nB * (3 * (10 ^ p.L + p.L * 7 ^ p.L)) := by
  obtain ⟨sq, KL, KND, LS, ST, KKle, K1, N1, D1, L1, mL⟩ := sizeFacts p hL1 hmL
  have hsqrt : Nat.sqrt p.K ≤ p.K := Nat.sqrt_le_self _
  have hLo : p.Lo ≤ p.L := Nat.sub_le _ _
  unfold Sec2.sharedShape Sec2.bandArrayShape
  change _ ≤ 11 * p.T + (p.N + 1) * (p.L + 1) + p.nB * (3 * (p.T + p.L * p.S7))
  generalize p.T = T at *
  generalize p.S7 = S7 at *
  generalize p.K = K at *
  generalize p.KK = KK at *
  generalize p.N0 = N0 at *
  generalize p.D = D at *
  generalize p.nB = nB at *
  generalize p.Lo = Lo at *
  generalize p.N = N at *
  generalize p.L = L at *
  generalize p.m = m at *
  have hLT : L + 1 ≤ T := (Nat.le_self_pow (by norm_num) _).trans sq
  have hKT : K ≤ T := le_trans (Nat.le_mul_of_pos_right _ L1) KL
  have hDS : D ≤ S7 := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos K1 N1)) KND
  have hentries : KK * N0 * D ≤ S7 :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ KKle)) KND
  have hSL : S7 ≤ L * S7 := Nat.le_mul_of_pos_left _ L1
  -- the summands, one after the other
  have htable : (KK + 1) * (L + 1) ≤ K * L + K + L + 1 :=
    (Nat.mul_le_mul_right _ (by omega) : _ ≤ (K + 1) * (L + 1)).trans (le_of_eq (by ring))
  have hdig4 : (D + 1) * (m + 1) ≤ L * S7 + S7 + L + 1 :=
    (Nat.mul_le_mul (by omega) (by omega) : _ ≤ (S7 + 1) * (L + 1)).trans (le_of_eq (by ring))
  have harray : (KK * N0 * D + 1) * (L + 1) ≤ L * S7 + S7 + L + 1 :=
    (Nat.mul_le_mul_right _ (by omega) : _ ≤ (S7 + 1) * (L + 1)).trans (le_of_eq (by ring))
  have hdig3 : (N + 1) * (Lo + 1) ≤ (N + 1) * (L + 1) := Nat.mul_le_mul_left _ (by omega)
  have hbands : nB * (T + (S7 + (KK * N0 * D + 1) * (L + 1))) ≤ nB * (3 * (T + L * S7)) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- The pruned shared stage writes fewer cells than the full one. -/
theorem sharedShapeP_le_sharedShape (p : Sec2.Par) : Sec2.sharedShapeP p ≤ Sec2.sharedShape p := by
  have hret : Sec2.retW p.L p.m ≤ p.T := Sec2.retW_le p.L p.m
  unfold Sec2.sharedShapeP Sec2.sharedShape
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hret _)) _

/-- `(L + 1) 4^L ≤ 9^L`. -/
theorem succ_mul_four_pow_le_nine_pow (L : ℕ) : (L + 1) * 4 ^ L ≤ 9 ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
    calc (L + 1 + 1) * 4 ^ (L + 1) = 4 * ((L + 2) * 4 ^ L) := by ring
      _ ≤ 4 * ((2 * (L + 1)) * 4 ^ L) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = 8 * ((L + 1) * 4 ^ L) := by ring
      _ ≤ 9 * 9 ^ L := Nat.mul_le_mul (by norm_num) ih
      _ = 9 ^ (L + 1) := by ring

/-- The time of the shared stage with pruned encodings, without `10^L`: a part of order
`retW L m` (the number of leaves with at most m nines, at least `9^L`), a part of order `N L`, and a
part for each band. -/
theorem sharedShapeP_le_ret (p : Sec2.Par) (hmL : p.m ≤ p.L) : Sec2.sharedShapeP p
    ≤ 7 * (Sec2.retW p.L p.m + (p.N + 1) * (p.L + 1)
      + p.nB * (Sec2.retW p.L p.m + p.L * 7 ^ p.L)) := by
  have hR := Sec2.nine_pow_le_retW p.L p.m
  have hQ := succ_mul_four_pow_le_nine_pow p.L
  have hK : p.K ≤ 4 ^ p.L :=
    (Nat.choose_le_two_pow p.L p.m).trans (Nat.pow_le_pow_left (by norm_num) _)
  have hD : p.D ≤ 4 ^ p.L := by
    change 4 ^ p.m ≤ 4 ^ p.L
    exact Nat.pow_le_pow_right (by norm_num) hmL
  have hL4 : p.L + 1 ≤ 4 ^ p.L :=
    Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by norm_num) _)
  have hKK : p.KK ≤ p.K := Nat.sqrt_le _
  have hKND : p.K * p.N0 * p.D ≤ p.S7 := Theorem30.K_mul_N0_mul_D_le p.L p.m
  have hS7 : p.S7 ≤ 9 ^ p.L := Nat.pow_le_pow_left (by norm_num) _
  have hsqrt : Nat.sqrt p.K ≤ p.K := Nat.sqrt_le_self _
  have hLo : p.Lo ≤ p.L := Nat.sub_le _ _
  have hentries : p.KK * p.N0 * p.D ≤ p.S7 :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hKK)) hKND
  unfold Sec2.sharedShapeP Sec2.bandArrayShape
  change _ ≤ 7 * (Sec2.retW p.L p.m + (p.N + 1) * (p.L + 1)
    + p.nB * (Sec2.retW p.L p.m + p.L * p.S7))
  generalize Sec2.retW p.L p.m = R at *
  generalize 4 ^ p.L = F at *
  generalize 9 ^ p.L = G at *
  generalize p.S7 = S7 at *
  generalize p.K = K at *
  generalize p.KK * p.N0 * p.D = E at *
  generalize p.KK = KK at *
  generalize p.D = D at *
  generalize p.nB = nB at *
  generalize p.Lo = Lo at *
  generalize p.N = N at *
  generalize p.L = L at *
  generalize p.m = m at *
  have hFQ : F ≤ (L + 1) * F := Nat.le_mul_of_pos_left _ (Nat.succ_pos L)
  -- the summands, one after the other
  have hsq : (L + 1) ^ 2 ≤ (L + 1) * F := by
    rw [sq]
    exact Nat.mul_le_mul_left _ hL4
  have htable : (KK + 1) * (L + 1) ≤ (L + 1) * F + L + 1 :=
    (Nat.mul_le_mul_right _ (by omega : KK + 1 ≤ F + 1)).trans (le_of_eq (by ring))
  have hdig4 : (D + 1) * (m + 1) ≤ (L + 1) * F + L + 1 :=
    (Nat.mul_le_mul (by omega : D + 1 ≤ F + 1) (by omega : m + 1 ≤ L + 1)).trans
      (le_of_eq (by ring))
  have harray : (E + 1) * (L + 1) ≤ L * S7 + S7 + L + 1 :=
    (Nat.mul_le_mul_right _ (by omega) : _ ≤ (S7 + 1) * (L + 1)).trans (le_of_eq (by ring))
  have hdig3 : (N + 1) * (Lo + 1) ≤ (N + 1) * (L + 1) := Nat.mul_le_mul_left _ (by omega)
  have hbands : nB * (R + (S7 + (E + 1) * (L + 1))) ≤ 4 * (nB * (R + L * S7)) :=
    (Nat.mul_le_mul_left _ (by omega : _ ≤ 4 * (R + L * S7))).trans (le_of_eq (by ring))
  omega

/-- The length of the shared block. -/
theorem sharedEnd_sub_le (p : Sec2.Par) (b0 : ℕ) (hL1 : 1 ≤ p.L) (hmL : p.m ≤ p.L) :
    p.sharedEnd b0 - b0 ≤ 190 * 10 ^ p.L + 2 * (p.N * (p.L + 1)) + 2 * (p.nB * 10 ^ p.L) := by
  obtain ⟨sq, KL, KND, LS, ST, KKle, K1, N1, D1, L1, mL⟩ := sizeFacts p hL1 hmL
  have hLo : p.Lo ≤ p.L := Nat.sub_le _ _
  simp only [Sec2.Par.sharedEnd, Sec2.Par.aZS, Sec2.Par.aARR, Sec2.Par.aENCB, Sec2.Par.aENCA,
    Sec2.Par.aDIG4, Sec2.Par.aDIG3, Sec2.Par.aBLOCK, Sec2.Par.aBAND, Sec2.Par.aMASK, Sec2.Par.aPSI,
    Sec2.Par.aPHI, Sec2.Par.aPAS, Sec2.Par.aP10, Sec2.Par.aP7, Sec2.Par.aP4, Sec2.Par.aP3]
  change _ ≤ 190 * p.T + 2 * (p.N * (p.L + 1)) + 2 * (p.nB * p.T)
  generalize p.T = T at *
  generalize p.S7 = S7 at *
  generalize p.K = K at *
  generalize p.KK = KK at *
  generalize p.N0 = N0 at *
  generalize p.D = D at *
  generalize p.nB = nB at *
  generalize p.Lo = Lo at *
  generalize p.N = N at *
  generalize p.L = L at *
  generalize p.m = m at *
  have hLT : L + 1 ≤ T := (Nat.le_self_pow (by norm_num) _).trans sq
  have hDS : D ≤ S7 := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos K1 N1)) KND
  have hmask : KK * L ≤ K * L := Nat.mul_le_mul_right _ KKle
  have hdig3 : N * Lo ≤ N * L := Nat.mul_le_mul_left _ hLo
  have hdig4 : D * m ≤ L * S7 := (Nat.mul_le_mul hDS mL).trans (le_of_eq (Nat.mul_comm _ _))
  rw [Nat.mul_add_one N L]
  omega

/-! ## Within (8) -/

/-- `N (L + 1)` is within three times (8), because `√K N₀ ≤ 7^L` and `(L + 1) 7^L ≤ 3 · 10^L`. -/
theorem N_mul_le_cost8 {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) :
    (p.N : ℝ) * ((p.L : ℝ) + 1) ≤ 3 * cost8 p.L p.m t p.N := by
  have hpos := sqrtKN0_pos h.m_le
  have hfirst := cost8_first_term_nonneg t p.N h.L_ge
  have hKN : (K p.L p.m : ℝ) * (N0 p.L p.m : ℝ) ≤ (7 : ℝ) ^ p.L := by
    exact_mod_cast le_trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by norm_num)))
      (Theorem30.K_mul_N0_mul_D_le p.L p.m)
  have htile : sqrtKN0 p.L p.m ≤ (7 : ℝ) ^ p.L := (sqrtKN0_le h.m_le).trans hKN
  have hseven : ((p.L : ℝ) + 1) * (7 : ℝ) ^ p.L ≤ 3 * (10 : ℝ) ^ p.L := by
    have harray := Theorem30.form_array p.L
    have hpow : 7 ^ p.L ≤ 10 ^ p.L := Nat.pow_le_pow_left (by norm_num) p.L
    exact_mod_cast (by rw [Nat.add_one_mul]; omega : (p.L + 1) * 7 ^ p.L ≤ 3 * 10 ^ p.L)
  -- N (L + 1) √K N₀ ≤ N (L + 1) 7^L ≤ 3 N 10^L, which is 3 √K N₀ times the last term of (8)
  have hlast : (p.N : ℝ) * ((p.L : ℝ) + 1)
      ≤ 3 * ((p.N : ℝ) * (10 : ℝ) ^ p.L / sqrtKN0 p.L p.m) := by
    rw [← mul_div_assoc, le_div_iff₀ hpos]
    calc (p.N : ℝ) * ((p.L : ℝ) + 1) * sqrtKN0 p.L p.m
        ≤ (p.N : ℝ) * ((p.L : ℝ) + 1) * (7 : ℝ) ^ p.L :=
          mul_le_mul_of_nonneg_left htile (by positivity)
      _ = (p.N : ℝ) * (((p.L : ℝ) + 1) * (7 : ℝ) ^ p.L) := by ring
      _ ≤ (p.N : ℝ) * (3 * (10 : ℝ) ^ p.L) := mul_le_mul_of_nonneg_left hseven (Nat.cast_nonneg _)
      _ = 3 * ((p.N : ℝ) * (10 : ℝ) ^ p.L) := by ring
  rw [cost8_eq]
  linarith

/-- `N 4^m` is within (8): it is at most the last term, because `√K N₀ 4^m ≤ K N₀ 4^m ≤ 7^L ≤ 10^L`.
-/
theorem N_mul_pow_le_cost8 {p : Sec2.Par} {t : ℕ} (h : Hyp30 p t) :
    (p.N : ℝ) * (4 : ℝ) ^ p.m ≤ cost8 p.L p.m t p.N := by
  have hfirst := cost8_first_term_nonneg t p.N h.L_ge
  have hKND : K p.L p.m * N0 p.L p.m * 4 ^ p.m ≤ 10 ^ p.L :=
    (Theorem30.K_mul_N0_mul_D_le p.L p.m).trans (Nat.pow_le_pow_left (by norm_num) _)
  have hlast : (p.N : ℝ) * (4 : ℝ) ^ p.m ≤ (p.N : ℝ) * (10 : ℝ) ^ p.L / sqrtKN0 p.L p.m := by
    rw [le_div_iff₀ (sqrtKN0_pos h.m_le), mul_assoc]
    gcongr
    calc (4 : ℝ) ^ p.m * sqrtKN0 p.L p.m
        ≤ (4 : ℝ) ^ p.m * ((K p.L p.m : ℝ) * (N0 p.L p.m : ℝ)) := by
          gcongr
          exact sqrtKN0_le h.m_le
      _ = ((K p.L p.m * N0 p.L p.m * 4 ^ p.m : ℕ) : ℝ) := by
          push_cast
          ring
      _ ≤ (10 : ℝ) ^ p.L := by exact_mod_cast hKND
  rw [cost8_eq]
  linarith

theorem within8_N_mul : Within8 fun p _ => p.N * (p.L + 1) :=
  ⟨3, by norm_num, fun p t h => by
    push_cast
    exact N_mul_le_cost8 h⟩

/-- The three quantities that bound the shared stage, together. -/
private theorem within8_shared :
    Within8 fun p _ => 10 ^ p.L + p.N * (p.L + 1) + p.nB * (10 ^ p.L + p.L * 7 ^ p.L) :=
  (within8_ten_pow.add within8_N_mul).add within8_bands

/-- **The shared stage** runs within (8). -/
theorem within8_sharedShape : Within8 fun p _ => Sec2.sharedShape p := by
  refine (within8_shared.const_mul 12).of_le fun p t h => ?_
  have hshape := sharedShape_le p h.L_pos h.m_le
  have hLT : p.L + 1 ≤ 10 ^ p.L :=
    (Nat.le_self_pow (by norm_num) _).trans (succ_sq_le_ten_pow p.L)
  rw [Nat.add_one_mul p.N, ← Nat.mul_assoc, Nat.mul_comm p.nB 3, Nat.mul_assoc] at hshape
  omega

/-- **The shared stage with pruned encodings** runs within (8). -/
theorem within8_sharedShapeP : Within8 fun p _ => Sec2.sharedShapeP p :=
  within8_sharedShape.of_le fun p _ _ => sharedShapeP_le_sharedShape p

/-- **The preprocessing** takes `O((8))` steps.  c is the constant of the shared stage. -/
theorem exists_tPreCore_le (c : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Sec2.Par) (t : ℕ), Hyp30 p t →
    (tPreCore c p t : ℝ) ≤ C * cost8 p.L p.m t p.N :=
  (((within8_sharedShapeP.const_mul c).add within8_tAllTiles).add (within8_one.const_mul 300)).of_le
    fun _ _ _ => le_of_eq (by simp [tPreCore])

/-- The length of the block, split into the shared block, the scratch strings, and the tries with
their roots. -/
theorem top_sub_eq (p : Sec2.Par) (t b0 : ℕ) :
    top p t b0 - b0 = (p.sharedEnd b0 - b0) + (3 * p.L + p.m + 2)
      + (1 + p.nB * p.nB * (11 * (1 + p.L * (boxes p.L p.m t).card)) + p.nB * p.nB) := by
  have := base_le_sharedEnd p b0
  simp only [top, aTR, aROOTS, aFP, aSS, aBOX, aCUR, aWD, trieCap]
  omega

/-- **The block** has `O((8))` cells. -/
theorem exists_top_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Sec2.Par) (t b0 : ℕ), Hyp30 p t →
    ((top p t b0 - b0 : ℕ) : ℝ) ≤ C * cost8 p.L p.m t p.N := by
  obtain ⟨C, hC, hbound⟩ := (within8_shared.const_mul 194).add within8_trieSpace
  refine ⟨C, hC, fun p t b0 h => le_trans ?_ (hbound p t h)⟩
  have hshared := sharedEnd_sub_le p b0 h.L_pos h.m_le
  have hLT : p.L + 1 ≤ 10 ^ p.L :=
    (Nat.le_self_pow (by norm_num) _).trans (succ_sq_le_ten_pow p.L)
  have hm := h.m_le
  rw [top_sub_eq]
  refine Nat.cast_le.2 (Nat.add_le_add_right ?_ _)
  rw [Nat.mul_add p.nB]
  omega

/-- **A query** takes `O(L ∑_{d ≤ t} α_d)` steps. -/
theorem exists_tQueryAt_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : Sec2.Par) (t : ℕ), Hyp30 p t →
    (tQueryAt p.L p.m t : ℝ) ≤ C * costQuery p.L p.m t := by
  obtain ⟨C, hC, hcore⟩ := exists_tQueryCore_le
  refine ⟨C + 510, by positivity, fun p t h => ?_⟩
  have hcore := hcore p.L p.m t h.L_pos h.m_le h.t_le
  have hL := cast_L_le_costQuery p.L p.m t
  have hL1 : (1 : ℝ) ≤ p.L := by exact_mod_cast h.L_pos
  -- tQueryAt = 70 L + 440 + tQueryCore
  unfold tQueryAt tOutDigits
  push_cast
  linarith

end Light.Sec4

end
end

section

/-!
# Theorem 30, the offline form (9): preprocess, then one query for each wanted position

Theorem 30: "In particular, for every set W of positions of an N × N matrix, the entries (XY)[I, J],
(I, J) ∈ W, can be computed deterministically in time
O(L |W| ∑_{d=0}^{t} α_d + L m ρ^t/(1 - ρ) N² + N · 10^L/(√K N₀))."

wantedCore is relocatable: it receives the addresses of the matrices, of the two lists of indices,
of the output and of the free block. It meets its specification `WantedCoreSpec` in every program
that meets those of preCore and queryAt (`wantedCore_spec`): one call of preCore, then a loop whose
round asks one query and stores the answer (`wantedAsk_ends`), with the invariant `Answered`.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## One query for each wanted position: the invariant -/

section
variable {Ready : (ℕ → ℤ) → Prop} {Kept Quiet : ℕ → Prop} {out i : ℕ} {ans : List ℤ}
  {μ μ' μ'' : ℕ → ℤ}

/-- The invariant of a loop that asks one query after the other and stores the answers ans from the
address out on, before query i.  The memory is Ready for a query, the first i answers are in place,
and the cells in Kept outside these i cells are as in the memory μ at the start. -/
structure Answered (Ready : (ℕ → ℤ) → Prop) (Kept : ℕ → Prop) (out : ℕ) (ans : List ℤ) (μ : ℕ → ℤ)
    (i : ℕ) (μ' : ℕ → ℤ) : Prop where
  ready : Ready μ'
  answers : Seg μ' out (ans.take i)
  same : SameOn (fun a => Outside out i a ∧ Kept a) μ μ'

/-- One round: a query that leaves the cells in Quiet alone, among them the output and the cells in
Kept, and the store of its answer behind the answers that are there. -/
theorem Answered.step (h : Answered Ready Kept out ans μ i μ') (hi : i < ans.length)
    (hquery : SameOn Quiet μ' μ'') (hout : ∀ j < i, Quiet (out + j)) (hkept : ∀ a, Kept a → Quiet a)
    (hready : Ready (Function.update μ'' (out + i) ans[i])) :
    Answered Ready Kept out ans μ (i + 1) (Function.update μ'' (out + i) ans[i]) := by
  have hlen : (ans.take i).length = i := by rw [List.length_take, Nat.min_eq_left hi.le]
  refine ⟨hready, ?_, ?_⟩
  · have hsnoc := (h.answers.of_sameOn hquery fun j hj => hout j (hlen ▸ hj)).snoc ans[i]
    rw [hlen] at hsnoc
    rwa [List.take_add_one, List.getElem?_eq_getElem hi]
  · exact ((h.same.mono fun a ha => ⟨by have := ha.1; omega, ha.2⟩).then hquery
      fun a ha => ⟨ha, hkept a ha.2⟩).write (by omega) _

/-- A cell of a list that stood in the memory at the start, away from the answers and in Kept, still
holds its entry. -/
theorem Answered.read (h : Answered Ready Kept out ans μ i μ') {a j : ℕ} {l : List ℤ}
    (hl : Seg μ a l) (hj : j < l.length) (hoff : Outside out i (a + j)) (hkept : Kept (a + j)) :
    μ' (a + j) = l[j] :=
  (h.same _ ⟨hoff, hkept⟩).trans (hl.get hj)

/-- After the last round all answers are in place. -/
theorem Answered.all (h : Answered Ready Kept out ans μ ans.length μ') : Seg μ' out ans := by
  simpa using h.answers

end

/-! ## The routine -/

abbrev Proc.wantedCore : ℕ := 56

namespace WantedCore

/-- The locals of wantedCore. The first twelve are its arguments: L, m, t, N, D, the addresses of X,
of Y, of the rows and of the columns of the wanted positions, the number of positions, and the
addresses of the output and of the free block. Then come the number of the current position and the
result of a call. -/
abbrev Levels : ℕ := 0
@[inherit_doc Levels] abbrev Inner : ℕ := 1
@[inherit_doc Levels] abbrev Switch : ℕ := 2
@[inherit_doc Levels] abbrev Size : ℕ := 3
@[inherit_doc Levels] abbrev Dim : ℕ := 4
@[inherit_doc Levels] abbrev MatX : ℕ := 5
@[inherit_doc Levels] abbrev MatY : ℕ := 6
@[inherit_doc Levels] abbrev Rows : ℕ := 7
@[inherit_doc Levels] abbrev Cols : ℕ := 8
@[inherit_doc Levels] abbrev Count : ℕ := 9
@[inherit_doc Levels] abbrev Out : ℕ := 10
@[inherit_doc Levels] abbrev Block : ℕ := 11
@[inherit_doc Levels] abbrev Pos : ℕ := 12
@[inherit_doc Levels] abbrev Res : ℕ := 13

end WantedCore

open WantedCore in
/-- One round of wantedCore: ask the query for the current position and store its answer. -/
def wantedAsk : Stmt :=
  .call Proc.queryAt [M (v Rows +' v Pos), M (v Cols +' v Pos), v Block] Res ;;
  .store (v Out +' v Pos) (v Res)

open WantedCore in
/-- wantedCore(L, m, t, N, D, aX, aY, aI, aJ, w, out, b0): preprocess, then ask one query for each
wanted position and store its answer. -/
def wantedCoreBody : Stmt :=
  .call Proc.preCore [v Levels, v Inner, v Switch, v Size, v Dim, v MatX, v MatY, v Block] Res ;;
  .for Pos (v Count) wantedAsk

/-- The time of wantedCore. -/
def tWantedCore (c : ℕ) (p : Sec2.Par) (t w : ℕ) : ℕ :=
  tPreCore c p t + w * (tQueryAt p.L p.m t + 24) + 16

section
variable {p : Sec2.Par} {t : ℕ} {hmL : p.m ≤ p.L} {aX aY aI aJ out b0 : ℕ}
  {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ} {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ}
  {W : List (Fin p.N × Fin p.N)} {μ μ' μ'' : ℕ → ℤ}

/-- Where the input of wantedCore stands: the two matrices, the rows and the columns of the wanted
positions and the output all lie below the free block, and the output does not meet the two lists.
-/
structure WantedInput (p : Sec2.Par) (aX aY aI aJ out b0 : ℕ) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (W : List (Fin p.N × Fin p.N)) (μ : ℕ → ℤ) : Prop where
  matX : MatAt μ aX X
  matY : MatAt μ aY Y
  rows : Seg μ aI (W.map fun q => ((q.1 : ℕ) : ℤ))
  cols : Seg μ aJ (W.map fun q => ((q.2 : ℕ) : ℤ))
  matX_le : aX + p.N * p.D ≤ b0
  matY_le : aY + p.D * p.N ≤ b0
  rows_le : aI + W.length ≤ b0
  cols_le : aJ + W.length ≤ b0
  out_le : out + W.length ≤ b0
  out_rows : Apart out W.length aI W.length
  out_cols : Apart out W.length aJ W.length

end

/-- wantedCore writes the wanted entries of XY to out.  It changes only the output and the block
from b0 on, about whose content nothing is assumed. -/
def WantedCoreSpec (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (p : Sec2.Par) (t : ℕ) (_hmL : p.m ≤ p.L) (aX aY aI aJ out b0 : ℕ)
    (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ) (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (U : ℤ)
    (μ : ℕ → ℤ) (W : List (Fin p.N × Fin p.N)), t ≤ p.m → Lim30 lim p t b0 U →
    (∀ i j, |X i j| ≤ U) → (∀ i j, |Y i j| ≤ U) → WantedInput p aX aY aI aJ out b0 X Y W μ →
    ∀ d, d + (p.L + 7) ≤ lim.depth → Meets lim P Proc.wantedCore d
      [p.L, p.m, t, p.N, p.D, aX, aY, aI, aJ, W.length, out, b0] μ (tWantedCore c p t W.length)
      fun _ μ' => Seg μ' out (W.map fun q => (X * Y) q.1 q.2) ∧
        SameOn (fun a => Outside out W.length a ∧ Outside b0 (top p t b0 - b0) a) μ μ'

/-- **One round**: the answer for position i joins the answers that are there. -/
theorem wantedAsk_ends {lim : Limits} {P : Program} (hq : QueryAtSpec lim P) {p : Sec2.Par}
    {t d : ℕ} {hmL : p.m ≤ p.L} {aX aY aI aJ out b0 : ℕ} {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ}
    {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ} {U : ℤ} {μ μ' : ℕ → ℤ} {W : List (Fin p.N × Fin p.N)}
    (ht : t ≤ p.m) (hlim : Lim30 lim p t b0 U) (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U)
    (hin : WantedInput p aX aY aI aJ out b0 X Y W μ) (hd : d + 3 ≤ lim.depth) {i : ℕ}
    (hi : i < W.length) (r : ℤ)
    (hinv : Answered (DSReady p t hmL aX aY b0 X Y) (Outside b0 (top p t b0 - b0)) out
      (W.map fun q => (X * Y) q.1 q.2) μ i μ') :
    Ends lim P d wantedAsk
      ⟨frame [p.L, p.m, t, p.N, p.D, aX, aY, aI, aJ, W.length, out, b0, i, r], μ'⟩
      (tQueryAt p.L p.m t + 16) fun σ' => ∃ (r' : ℤ) (μ'' : ℕ → ℤ),
        σ' = ⟨frame [p.L, p.m, t, p.N, p.D, aX, aY, aI, aJ, W.length, out, b0, i, r'], μ''⟩ ∧
        Answered (DSReady p t hmL aX aY b0 X Y) (Outside b0 (top p t b0 - b0)) out
          (W.map fun q => (X * Y) q.1 q.2) μ (i + 1) μ'' := by
  light_facts hlim hlim.std
  have htop := base_le_top p t b0
  have hscratch := scratch_in_block p t b0
  light_facts hin
  -- the two indices are still in place
  have hrow : μ' (aI + i) = ((W[i].1 : ℕ) : ℤ) :=
    (hinv.read hin.rows (j := i) (by simpa using hi)
      (by rcases hin.out_rows with h | h <;> omega) (by omega)).trans (List.getElem_map _)
  have hcol : μ' (aJ + i) = ((W[i].2 : ℕ) : ℤ) :=
    (hinv.read hin.cols (j := i) (by simpa using hi)
      (by rcases hin.out_cols with h | h <;> omega) (by omega)).trans (List.getElem_map _)
  -- Res := queryAt(mem[Rows + Pos], mem[Cols + Pos], b0)
  refine Ends.callToThen (hq p t hmL aX aY b0 X Y U μ' W[i].1 W[i].2 ht hlim hX hY
    hinv.ready _ (by omega)) ?_ (ha := by light_side [hrow, hcol])
  rintro _ μ₂ ⟨rfl, hready, hquery⟩
  -- mem[Out + Pos] := Res
  light_store (out + i) ((X * Y) W[i].1 W[i].2)
  have hstep := hinv.step (by simpa using hi) hquery (fun j hj => Or.inl (by omega))
    (fun a ha => by omega) (dsReady_congr hready fun a ha => Function.update_of_ne (by omega) _ _)
  rw [List.getElem_map] at hstep
  exact ⟨_, _, rfl, hstep⟩

/-- **wantedCore** meets its specification. -/
theorem wantedCore_spec {lim : Limits} {P : Program} {c : ℕ}
    (hP : P[Proc.wantedCore]? = some wantedCoreBody) (hpre : PreCoreSpec lim P c)
    (hq : QueryAtSpec lim P) : WantedCoreSpec lim P c := by
  intro p t hmL aX aY aI aJ out b0 X Y U μ W ht hlim hX hY hin
  refine fun d hd => ⟨wantedCoreBody, hP, ?_⟩
  light_facts hlim hlim.std
  have htop := base_le_top p t b0
  have hout := hin.out_le
  -- Res := preCore(L, m, t, N, D, aX, aY, b0)
  refine Ends.callToThen (hpre p t hmL aX aY b0 X Y U μ ht hlim hX hY hin.matX hin.matY
    hin.matX_le hin.matY_le _ (by omega)) ?_ (hT := by simp [tWantedCore]; omega)
  rintro r μ₁ ⟨hready, hblock⟩
  -- for Pos < Count: wantedAsk
  refine Ends.for (fun i σ => ∃ (r : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame [p.L, p.m, t, p.N, p.D, aX, aY, aI, aJ, W.length, out, b0, i, r], μ'⟩ ∧
      Answered (DSReady p t hmL aX aY b0 X Y) (Outside b0 (top p t b0 - b0)) out
        (W.map fun q => (X * Y) q.1 q.2) μ i μ')
    W.length (tQueryAt p.L p.m t + 16) ?start ?round ?done ?bound
    (hT := by simp [tWantedCore]; ring_nf; omega)
  case start =>
    exact ⟨r, μ₁, by rw [update_frame_setLocal]; rfl, hready, Seg.nil,
      SameOn.mono hblock fun a ha => ha.2⟩
  case bound =>
    rintro i _ - - ⟨r, μ', rfl, -⟩
    simp
  case done =>
    rintro _ - ⟨r, μ', rfl, hinv⟩
    rw [← List.length_map (as := W) fun q => (X * Y) q.1 q.2] at hinv
    exact ⟨hinv.all, by simpa using hinv.same⟩
  case round =>
    rintro i _ hi - ⟨r, μ', rfl, hinv⟩
    refine (wantedAsk_ends hq ht hlim hX hY hin (by omega) hi r hinv).mono le_rfl ?_
    rintro _ ⟨r', μ'', rfl, hinv'⟩
    exact ⟨by simp, r', μ'', by rw [update_frame_setLocal]; rfl, hinv'⟩

end Light.Sec4

end
end

section

/-!
# Theorem 30, the offline form: the main procedure for the trusted layout

The input is N, D, |W|, m, L, t, X, Y, the rows of the wanted positions, their columns (the problem
thinProduct [m, L, t]); the output follows the input, and the block of the data structure follows
the output.  The main procedure wantedMain reads the sizes, computes the six addresses and calls
wantedCore (`wantedMain_meets`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ThreeSumApsp.WordRam

abbrev Proc.wantedMain : ℕ := 57

namespace WantedMain

/-- The locals of wantedMain: the answer (the two arguments are not used), then N, D, |W|, the
product N D, the addresses of Y, of the rows, of the columns, of the output and of the block, and
the result of the call. -/
abbrev Ans : ℕ := 0
@[inherit_doc Ans] abbrev Size : ℕ := 2
@[inherit_doc Ans] abbrev Dim : ℕ := 3
@[inherit_doc Ans] abbrev Count : ℕ := 4
@[inherit_doc Ans] abbrev Area : ℕ := 5
@[inherit_doc Ans] abbrev MatY : ℕ := 6
@[inherit_doc Ans] abbrev Rows : ℕ := 7
@[inherit_doc Ans] abbrev Cols : ℕ := 8
@[inherit_doc Ans] abbrev Out : ℕ := 9
@[inherit_doc Ans] abbrev Block : ℕ := 10
@[inherit_doc Ans] abbrev Res : ℕ := 11

end WantedMain

open WantedMain in
/-- wantedMain: read the sizes, compute the addresses, call wantedCore, answer 1. -/
def wantedMainBody : Stmt :=
  .set Size (M (k 0)) ;; .set Dim (M (k 1)) ;; .set Count (M (k 2)) ;;
  .set Area (v Size *' v Dim) ;; .set MatY (k 6 +' v Area) ;; .set Rows (v MatY +' v Area) ;;
  .set Cols (v Rows +' v Count) ;; .set Out (v Cols +' v Count) ;; .set Block (v Out +' v Count) ;;
  .call Proc.wantedCore [M (k 4), M (k 3), M (k 5), v Size, v Dim, k 6, v MatY, v Rows, v Cols,
    v Count, v Out, v Block] Res ;;
  .set Ans (k 1)

/-- The memory holds the input of the offline form of Theorem 30, with D = 4^m, from cell 0 on. -/
structure WantedLayout {N : ℕ} (m L t : ℕ) (X : Matrix (Fin N) (Fin (D m)) ℤ)
    (Y : Matrix (Fin (D m)) (Fin N) ℤ) (W : List (Fin N × Fin N)) (μ : ℕ → ℤ) : Prop where
  cellN : μ 0 = N
  cellD : μ 1 = D m
  cellW : μ 2 = W.length
  cellm : μ 3 = m
  cellL : μ 4 = L
  cellt : μ 5 = t
  matX : MatAt μ 6 X
  matY : MatAt μ (6 + N * D m) Y
  rows : Seg μ (6 + N * D m + N * D m) (W.map fun q => ((q.1 : ℕ) : ℤ))
  cols : Seg μ (6 + N * D m + N * D m + W.length) (W.map fun q => ((q.2 : ℕ) : ℤ))

/-- The address of the output: the length of the input. -/
def wantedOut (N m w : ℕ) : ℕ := 6 + N * D m + N * D m + w + w

/-- The base address of the block of the data structure. -/
def wantedB0 (N m w : ℕ) : ℕ := wantedOut N m w + w

/-- **The main procedure** leaves the wanted entries behind the input and returns 1. -/
theorem wantedMain_meets {lim : Limits} {P : Program} {c : ℕ}
    (hP : P[Proc.wantedMain]? = some wantedMainBody) (hcore : WantedCoreSpec lim P c) {N m L t : ℕ}
    (hmL : m ≤ L) (ht : t ≤ m) {X : Matrix (Fin N) (Fin (D m)) ℤ} {Y : Matrix (Fin (D m)) (Fin N) ℤ}
    {W : List (Fin N × Fin N)} {U : ℤ} (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U)
    (hlim : Lim30 lim ⟨L, m, N⟩ t (wantedB0 N m W.length) U) (hd : L + 9 ≤ lim.depth) {μ : ℕ → ℤ}
    (hμ : WantedLayout m L t X Y W μ) :
    Meets lim P Proc.wantedMain 1 [0, 0] μ (tWantedCore c ⟨L, m, N⟩ t W.length + 52) fun r μ' =>
      r = 1 ∧ Seg μ' (wantedOut N m W.length) (W.map fun q => (X * Y) q.1 q.2) := by
  refine Meets.of_body hP ?_
  light_facts hlim hlim.std
  have htop := base_le_top ⟨L, m, N⟩ t (wantedB0 N m W.length)
  -- a name for the product N D
  generalize harea : N * D m = area
  have hmul : (N : ℤ) * (D m : ℤ) = area := by rw [← harea]; push_cast; rfl
  have hb0 : wantedB0 N m W.length = 6 + area + area + W.length + W.length + W.length := by
    rw [← harea]; rfl
  -- Size := mem[0] ; Dim := mem[1] ; Count := mem[2]
  light_set N using hμ.cellN
  light_set (D m) using hμ.cellD
  light_set W.length using hμ.cellW
  -- Area := Size * Dim
  light_set area using hmul
  -- MatY := 6 + Area ; Rows := MatY + Area ; Cols := Rows + Count ; Out := Cols + Count
  light_set (6 + area : ℕ)
  light_set (6 + area + area : ℕ)
  light_set (6 + area + area + W.length : ℕ)
  light_set (6 + area + area + W.length + W.length : ℕ)
  -- Block := Out + Count
  light_set (wantedB0 N m W.length : ℕ) using hb0
  -- Res := wantedCore(mem[4], mem[3], mem[5], Size, Dim, 6, MatY, Rows, Cols, Count, Out, Block)
  have hin : WantedInput ⟨L, m, N⟩ 6 (6 + area) (6 + area + area) (6 + area + area + W.length)
      (6 + area + area + W.length + W.length) (wantedB0 N m W.length) X Y W μ := by
    subst harea
    exact ⟨hμ.matX, hμ.matY, hμ.rows, hμ.cols, by change 6 + N * D m ≤ _; omega,
      by change 6 + N * D m + D m * N ≤ _; rw [Nat.mul_comm (D m) N]; omega, by omega, by omega,
      by omega, Or.inr (by omega), Or.inr (by omega)⟩
  light_call (hcore ⟨L, m, N⟩ t hmL _ _ _ _ _ _ X Y U μ W ht hlim hX hY hin _
    (by change 2 + (L + 7) ≤ lim.depth; omega))
    using hμ.cellm, hμ.cellL, hμ.cellt, Sec2.Par.D with r μ' ⟨hanswers, -⟩
  -- Ans := 1
  light_set 1
  refine ⟨by simp, ?_⟩
  subst harea
  exact hanswers

end Light.Sec4

end
end

section

/-!
# The least string with a given number of nines

nineFirst(a, n, lo) writes n - lo zeros and then lo nines into the cells from a: the first string of
the enumeration `Spec.nineStrs n lo hi`.  The two loops that write zeros and then nines up to the
end of the string are also the end of nineNext, so they are a statement of their own, `fillTail`.

Each of the two loops writes one digit again and again while a test holds (`fillRun`,
`Ends.fillRun`).  Together they write the least string from the current position on
(`fillTail_spec`), and `nineFirst_spec` is the case of the position 0.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Nine

/-- The local variables that nineFirst and nineNext share: the address of the string, its length,
the least number of nines, the current position, and the number of nines that are still to be
written.  Local 0 also takes the result. -/
abbrev Str : ℕ := 0
@[inherit_doc Str] abbrev Result : ℕ := 0
@[inherit_doc Str] abbrev Len : ℕ := 1
@[inherit_doc Str] abbrev MinNines : ℕ := 2
@[inherit_doc Str] abbrev Pos : ℕ := 4
@[inherit_doc Str] abbrev Need : ℕ := 10

end Nine

open Nine

/-! ## One digit again and again -/

/-- While the test holds: mem[str + pos] := c; pos := pos + 1. -/
def fillRun (test : Cond) (c : ℕ) : Stmt :=
  .while test (
    .store (v Str +' v Pos) (k c) ;;
    .set Pos (v Pos +' k 1))

/-- The cells that have been written hold the digit. -/
private theorem segN_wrote_const (μ : ℕ → ℤ) (dst c n : ℕ) :
    SegN (wrote μ dst (fun _ => (c : ℤ)) n) dst (List.replicate n c) := fun i hi => by
  rw [wrote_done (by simpa using hi)]
  simp

/-- **The rule for fillRun.**  The test is safe and holds in the first cnt rounds and no longer; it
may depend on the position, not on the memory.  Then the digit c is written into cnt cells.  (A
constant up to 100 fits in a word.) -/
theorem Ends.fillRun (hs : Std lim) {test : Cond} {c a i₀ cnt T : ℕ} {loc μ : ℕ → ℤ}
    {Q : State → Prop} (hc : c ≤ 100) (ha : a + (i₀ + cnt) < lim.space) (hstr : loc Str = a)
    (hpos : loc Pos = i₀)
    (htest : ∀ j ≤ cnt, ∀ μ', test.Safe lim ⟨Function.update loc Pos ((i₀ + j : ℕ) : ℤ), μ'⟩ ∧
      (test.Holds ⟨Function.update loc Pos ((i₀ + j : ℕ) : ℤ), μ'⟩ ↔ j < cnt))
    (done : Q ⟨Function.update loc Pos ((i₀ + cnt : ℕ) : ℤ),
      wrote μ (a + i₀) (fun _ => (c : ℤ)) cnt⟩)
    (hT : cnt * (test.cost + 1 + 9) + (test.cost + 1) ≤ T := by light_time) :
    Ends lim P d (fillRun test c) ⟨loc, μ⟩ T Q := by
  light_facts hs
  refine Ends.whileBlock (fun j σ => σ = ⟨Function.update loc Pos ((i₀ + j : ℕ) : ℤ),
    wrote μ (a + i₀) (fun _ => (c : ℤ)) j⟩) cnt ?start ?round ?done hT
  case start => rw [wrote_zero, Nat.add_zero, ← hpos, Function.update_eq_self]
  case round =>
    rintro j _ hj rfl
    have haddr : ((a : ℤ) + ((i₀ : ℤ) + j)).toNat = a + i₀ + j := by omega
    refine ⟨(htest j hj.le _).1, (htest j hj.le _).2.mpr hj,
      by light_side [hstr], ?_⟩
    rw [← wrote_succ]
    simp [hstr, haddr, add_assoc]
  case done =>
    rintro _ rfl
    exact ⟨(htest cnt le_rfl _).1, fun h => absurd ((htest cnt le_rfl _).2.mp h) (lt_irrefl _),
      done⟩

/-! ## Zeros and then nines up to the end of the string -/

/-- Writes zeros from the current position on as long as more than need cells remain, and nines into
the remaining cells. -/
def fillTail : Stmt :=
  fillRun (v Pos +' v Need <' v Len) 0 ;;
  fillRun (v Pos <' v Len) 9

/-- fillTail writes the least string with need nines into the cells from the position i₀ on. -/
theorem fillTail_spec (hs : Std lim) {μ : ℕ → ℤ} {a n i₀ need : ℕ} (ha : a + n < lim.space)
    (hfit : i₀ + need ≤ n) (loc : ℕ → ℤ) (hstr : loc Str = a) (hlen : loc Len = n)
    (hpos : loc Pos = i₀) (hneed : loc Need = need) :
    Ends lim P d fillTail ⟨loc, μ⟩ (15 * (n - i₀) + 10) fun σ' =>
      σ'.loc = Function.update loc Pos n ∧ SegN σ'.mem (a + i₀) (nineFirst (n - i₀) need) ∧
        SameOutside μ σ'.mem (a + i₀) (n - i₀) := by
  have hw := hs.space_le
  have hmid : i₀ + (n - i₀ - need) = n - need := by omega
  -- zeros while pos + need < len
  refine Ends.next _ (Ends.fillRun hs (a := a) (i₀ := i₀) (cnt := n - i₀ - need) (by norm_num)
    (by omega) hstr hpos
    (fun j hj μ' => by light_side [hlen, hneed]) ?_ (hT := le_rfl)) (by simp; omega)
  -- nines while pos < len
  refine Ends.fillRun hs (a := a) (i₀ := n - need) (cnt := need) (by norm_num) (by omega)
    (by simpa using hstr) (by simp [hmid]) (fun j hj μ' => by simp [hlen]; omega) ?_
    (by simp; omega)
  -- the zeros are kept by the second loop, and both loops stay within the n - i₀ cells
  have hzeros := segN_wrote_const μ (a + i₀) 0 (n - i₀ - need)
  have hsame₀ : SameOutside μ (wrote μ (a + i₀) (fun _ => ((0 : ℕ) : ℤ)) (n - i₀ - need)) (a + i₀)
      (n - i₀ - need) := sameOutside_wrote le_rfl
  generalize wrote μ (a + i₀) (fun _ => ((0 : ℕ) : ℤ)) (n - i₀ - need) = μ₀ at hzeros hsame₀ ⊢
  have hsame₉ : SameOutside μ₀ (wrote μ₀ (a + (n - need)) (fun _ => ((9 : ℕ) : ℤ)) need)
      (a + (n - need)) need := sameOutside_wrote le_rfl
  refine ⟨by simp [Nat.sub_add_cancel (show need ≤ n by omega)], ?_,
    (hsame₀.mono le_rfl (by omega)).trans (hsame₉.mono (by omega) (by omega))⟩
  have hdst : a + i₀ + (List.map (fun x : ℕ => (x : ℤ)) (List.replicate (n - i₀ - need) 0)).length
      = a + (n - need) := by simp; omega
  rw [nineFirst, SegN, List.map_append, seg_append, hdst]
  exact ⟨hzeros.keep, segN_wrote_const _ _ 9 _⟩

/-! ## The least string -/

/-- nineFirst(str, len, minNines): the least string from the position 0 on. -/
def nineFirstBody : Stmt :=
  .set Pos (k 0) ;;
  .set Need (v MinNines) ;;
  fillTail

/-- **nineFirst** writes the least string of n digits with lo nines. -/
theorem nineFirst_spec (hP : P[Proc.nineFirst]? = some nineFirstBody) (hs : Std lim) :
    NineFirstSpec lim P := by
  intro a n lo μ hlo ha
  refine fun d _ => ⟨nineFirstBody, hP, ?_⟩
  have hword := hs.const_le
  unfold tNineFirst
  -- pos := 0; need := minNines
  light_set (0 : ℕ)
  light_set lo
  -- fillTail
  refine (fillTail_spec hs (i₀ := 0) (need := lo) ha (by omega) _ rfl rfl rfl rfl).mono
    (by simp; omega) ?_
  rintro σ' ⟨-, hseg, hsame⟩
  exact ⟨hseg, hsame⟩

end Light.Sec4

end
end

section

/-!
# The next string of the enumeration

nineNext(a, n, lo, hi) replaces the string of n digits at a by the next string with between lo and
hi nines (`Spec.nineNext`), and returns 1; if the string is the last one, it leaves it and
returns 0.  This is the step of all three enumerations of Section 4 (proof of Lemma 29: "Generating
the boxes with e stars […] also takes O(L) operations per box"; proof of Theorem 30: "Enumerating
them also takes O(L) operations per number").

There are two passes, as in `Spec.nineNext_eq_scan`.
1. The first pass finds the last position that can be raised and the number of nines before it.  One
   round is `Spec.nineScanStep` (`scanRound_runs`), so after i rounds the locals hold
   `Spec.nineScan hi l i` (`ScanInv`).
2. The second pass computes how many nines are needed behind that position (`needStmt_runs`), raises
   the digit and writes the least admissible filling behind it (`fillTail_spec`).  What stands in
   the memory then is `Spec.raiseAt` (`segN_raiseAt`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Nine

/-- The further local variables of nineNext: the largest number of nines, the state of the scan
(whether a position that can be raised has been found, the last such position, the number of nines
before it, the number of nines seen so far), and a digit. -/
abbrev MaxNines : ℕ := 3
@[inherit_doc MaxNines] abbrev Found : ℕ := 5
@[inherit_doc MaxNines] abbrev Best : ℕ := 6
@[inherit_doc MaxNines] abbrev Before : ℕ := 7
@[inherit_doc MaxNines] abbrev Nines : ℕ := 8
@[inherit_doc MaxNines] abbrev Digit : ℕ := 9

end Nine

open Nine

/-! ## The first pass -/

/-- Remember the current position and the number of nines before it. -/
def markStmt : Stmt := .set Found (k 1) ;; .set Best (v Pos) ;; .set Before (v Nines)

/-- If the digit can be raised, remember its position. -/
def raiseTest : Stmt :=
  .ite (v Digit <' k 8) markStmt
    (.ite (v Digit =' k 8) (.ite (v Nines <' v MaxNines) markStmt .skip) .skip)

/-- One round of the scan: read the digit at the current position, remember the position if the
digit can be raised, count the digit if it is a nine, and go on. -/
def scanRound : Stmt :=
  .set Digit (M (v Str +' v Pos)) ;;
  raiseTest ;;
  .ite (v Digit =' k 9) (.set Nines (v Nines +' k 1)) .skip ;;
  .set Pos (v Pos +' k 1)

private theorem scanRound_cost : scanRound.blockCost = 35 := rfl

/-- The locals during the scan: the arguments, the position i, the state s of the scan, and the
digit read last. -/
def scanFrame (a n lo hi i : ℕ) (s : NineScan) (dg : ℕ) : ℕ → ℤ :=
  frame [a, n, lo, hi, i, s.found, s.pos, s.before, s.nines, dg]

/-- One round of the scan is `Spec.nineScanStep`. -/
private theorem scanRound_runs (hs : Std lim) {μ : ℕ → ℤ} {a n lo hi i dg dg' : ℕ} {s : NineScan}
    (ha : a + n < lim.space) (hi' : i < n) (hcell : μ (a + i) = dg) (hnines : s.nines ≤ i) :
    scanRound.Runs lim ⟨scanFrame a n lo hi i s dg', μ⟩
      (· = ⟨scanFrame a n lo hi (i + 1) (nineScanStep hi i dg s) dg, μ⟩) := by
  light_facts hs
  have hcast8 : ((dg : ℤ) = 8) = (dg = 8) := by norm_cast
  have hcast9 : ((dg : ℤ) = 9) = (dg = 9) := by norm_cast
  simp only [scanRound, raiseTest, markStmt, scanFrame, nineScanStep, canRaise]
  -- The tests of the program tell five cases apart: the digit is below 8; it is 8, and one more
  -- nine is allowed or not; it is 9; it is above 9.  In each case the block is run: the first goal
  -- says that every address is in range and every value fits in a word, the second that the last
  -- state is the one stated.
  have hcases : (dg < 8 ∧ dg ≠ 8 ∧ dg ≠ 9) ∨ (dg = 8 ∧ s.nines < hi) ∨ (dg = 8 ∧ ¬ s.nines < hi) ∨
      dg = 9 ∨ (¬ dg < 8 ∧ dg ≠ 8 ∧ dg ≠ 9) := by omega
  rcases hcases with ⟨h₁, h₂, h₃⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | rfl | ⟨h₁, h₂, h₃⟩ <;> constructor <;>
    simp [Limits.Addr, abs_le, update_frame_setLocal, *] <;>
    omega

/-- Before round i the locals hold the state of the scan after i cells.  The memory is not
changed. -/
def ScanInv (a lo hi : ℕ) (l : List ℕ) (μ : ℕ → ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ dg : ℕ, σ = ⟨scanFrame a l.length lo hi i (nineScan hi l i) dg, μ⟩

/-! ## The second pass -/

/-- The digit at the position found, and the number of nines that have to be written behind it:
lo - before, less one if the digit becomes a nine, and not below 0. -/
def needStmt : Stmt :=
  .set Digit (M (v Str +' v Best)) ;;
  .set Need (v MinNines -' v Before) ;;
  .ite (v Digit =' k 8) (.set Need (v Need -' k 1)) .skip ;;
  .ite (v Need <' k 0) (.set Need (k 0)) .skip

private theorem needStmt_cost : needStmt.blockCost = 23 := rfl

/-- needStmt computes the subtraction of natural numbers in `Spec.raiseAt`. -/
private theorem needStmt_runs (hs : Std lim) {μ : ℕ → ℤ} {a n lo hi i dg dg' : ℕ} {s : NineScan}
    (ha : a + n < lim.space) (hp : s.pos < n) (hcell : μ (a + s.pos) = dg) (hlo : lo ≤ n)
    (hbefore : s.before ≤ n) :
    needStmt.Runs lim ⟨scanFrame a n lo hi i s dg', μ⟩
      (· = ⟨frame [a, n, lo, hi, i, s.found, s.pos, s.before, s.nines, dg,
        ((lo - s.before - (if dg = 8 then 1 else 0) : ℕ) : ℤ)], μ⟩) := by
  light_facts hs
  have hcast8 : ((dg : ℤ) = 8) = (dg = 8) := by norm_cast
  have hzero₁ : (lo : ℤ) - s.before - 1 < 0 → lo - s.before - 1 = 0 := by omega
  have hcast₁ : ¬ (lo : ℤ) - s.before - 1 < 0 →
      ((lo - s.before - 1 : ℕ) : ℤ) = (lo : ℤ) - s.before - 1 := by omega
  have hzero₀ : (lo : ℤ) - s.before < 0 → lo - s.before = 0 := by omega
  have hcast₀ : ¬ (lo : ℤ) - s.before < 0 → ((lo - s.before : ℕ) : ℤ) = (lo : ℤ) - s.before := by
    omega
  simp only [needStmt, scanFrame]
  -- The tests of the program tell four cases apart: whether the digit is an 8, and whether the
  -- difference that is then formed is negative.  In each case the block is run (first goal:
  -- everything is in range; second goal: the last state is the one stated).
  have hcases : (dg = 8 ∧ (lo : ℤ) - s.before - 1 < 0) ∨ (dg = 8 ∧ ¬ (lo : ℤ) - s.before - 1 < 0) ∨
      (dg ≠ 8 ∧ (lo : ℤ) - s.before < 0) ∨ (dg ≠ 8 ∧ ¬ (lo : ℤ) - s.before < 0) := by omega
  rcases hcases with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨h₁, h⟩ | ⟨h₁, h⟩ <;> constructor <;>
    simp [Limits.Addr, abs_le, update_frame_setLocal, *] <;>
    omega

/-- The string with the digits before p kept, the digit at p raised and the least filling behind it
is `Spec.raiseAt`. -/
private theorem segN_raiseAt {μ μ' : ℕ → ℤ} {a lo p c : ℕ} {l : List ℕ} (hseg : SegN μ a l)
    (hp : p < l.length) (hkeep : ∀ b < a + p, μ' b = μ b)
    (hdigit : μ' (a + p) = (l.getD p 0 + 1 : ℕ))
    (htail : SegN μ' (a + (p + 1))
      (nineFirst (l.length - (p + 1)) (lo - c - if l.getD p 0 = 8 then 1 else 0))) :
    SegN μ' a (raiseAt lo p c l) := by
  have hlen : a + (List.map (fun x : ℕ => (x : ℤ)) (l.take p)).length = a + p := by
    rw [List.length_map, List.length_take, min_eq_left hp.le]
  rw [raiseAt, SegN, List.map_append, seg_append, List.map_cons, seg_cons, hlen, Nat.sub_sub,
    List.map_take]
  exact ⟨(hseg.take p).congr fun i hi => hkeep _ (by simp at hi; omega), hdigit, htail⟩

/-- The second pass: raise the digit at the position found, and write the least admissible filling
behind it. -/
def raiseStmt : Stmt :=
  needStmt ;;
  .store (v Str +' v Best) (v Digit +' k 1) ;;
  .set Pos (v Best +' k 1) ;;
  fillTail ;;
  .set Result (k 1)

/-- The second pass writes `Spec.raiseAt` for the position that the scan has found, and
returns 1. -/
private theorem raiseStmt_spec (hs : Std lim) {μ : ℕ → ℤ} {a lo hi dg' : ℕ} {l : List ℕ}
    (hseg : SegN μ a l) (ha : a + l.length < lim.space) (hlo : lo ≤ l.count 9)
    (hfound : (nineScan hi l l.length).found = 1) :
    Ends lim P d raiseStmt ⟨scanFrame a l.length lo hi l.length (nineScan hi l l.length) dg', μ⟩
      (15 * l.length + 46) fun σ' =>
        SegN σ'.mem a
          (raiseAt lo (nineScan hi l l.length).pos (nineScan hi l l.length).before l) ∧
        σ'.loc 0 = 1 ∧ SameOutside μ σ'.mem a l.length := by
  light_facts hs
  have hinv := nineScan_inv hi l le_rfl
  generalize nineScan hi l l.length = s at hinv hfound ⊢
  have hp := hinv.pos_lt hfound
  have hdigit_le := le_of_canRaise (hinv.canRaise hfound)
  have hfits := raise_fits hp hdigit_le hlo
  rw [← hinv.before hfound] at hfits
  have hbefore : s.before ≤ l.length := by
    rw [hinv.before hfound]
    exact List.count_le_length.trans (List.length_take_le' _ _)
  have hlon : lo ≤ l.length := hlo.trans List.count_le_length
  have hcost := needStmt_cost
  obtain ⟨dg, hdg⟩ : ∃ dg, l.getD s.pos 0 = dg := ⟨_, rfl⟩
  obtain ⟨need, hneed⟩ : ∃ need, lo - s.before - (if dg = 8 then 1 else 0) = need := ⟨_, rfl⟩
  have hneed_le : need ≤ lo - s.before := hneed ▸ Nat.sub_le _ _
  rw [hdg] at hdigit_le
  -- digit := mem[str + best]; need := max (lo - before - [digit = 8]) 0
  refine Ends.next _ (Ends.block
    ((needStmt_runs hs ha hp (hdg ▸ hseg.read hp) hlon hbefore).mono ?_) le_rfl)
  rintro _ rfl
  rw [hneed]
  -- mem[str + best] := digit + 1
  light_store (a + s.pos) (dg + 1 : ℕ)
  -- pos := best + 1
  light_set (s.pos + 1 : ℕ)
  -- fillTail
  light_piece (fillTail_spec hs (i₀ := s.pos + 1) (need := need) ha (by omega) _ rfl rfl rfl
    rfl) with ⟨_, μ'⟩ ⟨rfl, htail, hsame⟩
  -- return 1
  refine Ends.setLast ⟨segN_raiseAt hseg hp (fun b hb => ?_) ?_ (by rw [hdg, hneed]; exact htail),
    by simp, ?_⟩
  · rw [hsame b (Or.inl (by omega)), Function.update_of_ne (by omega)]
  · rw [hsame _ (Or.inl (by omega)), Function.update_self, hdg]
  · exact (SameOutside.refl.update ⟨by omega, by omega⟩ _).trans (hsame.mono (by omega) (by omega))

/-! ## The routine -/

/-- nineNext(str, len, minNines, maxNines): scan the string; if a position can be raised, write the
next string and return 1, and return 0 if not.  The locals of the scan start at 0. -/
def nineNextBody : Stmt :=
  .set Pos (k 0) ;;
  .while (v Pos <' v Len) scanRound ;;
  .ite (v Found =' k 1) raiseStmt (.set Result (k 0))

/-- **nineNext** replaces the string by the next one and returns 1, or leaves the last string and
returns 0. -/
theorem nineNext_spec (hP : P[Proc.nineNext]? = some nineNextBody) (hs : Std lim) :
    NineNextSpec lim P := by
  rintro a _ lo hi l μ hseg hmem ha
  obtain ⟨rfl, -, hlo, -⟩ := (mem_nineStrs l).1 hmem
  refine fun d _ => ⟨nineNextBody, hP, ?_⟩
  light_facts hs
  unfold tNineNext
  -- pos := 0
  light_set (0 : ℕ)
  -- while pos < len
  refine Ends.next _ (Ends.whileBlock (ScanInv a lo hi l μ) l.length ?start ?round ?done
    (hT := le_rfl)) (by simp [scanRound_cost]; omega)
  case start => exact ⟨0, congrArg (State.mk · μ) (frame_append_zeros _ 5).symm⟩
  case round =>
    rintro i _ hi' ⟨dg', rfl⟩
    have hnines : (nineScan hi l i).nines ≤ i := by
      rw [(nineScan_inv hi l hi'.le).nines]
      exact List.count_le_length.trans (List.length_take_le _ _)
    exact ⟨by simp, by simp [scanFrame]; omega,
      (scanRound_runs hs ha hi' (hseg.read hi') hnines).mono fun σ' hσ' =>
        ⟨l.getD i 0, by rw [hσ', nineScan_succ hi l hi']⟩⟩
  case done =>
    rintro _ ⟨dg', rfl⟩
    refine ⟨by simp, by simp [scanFrame], ?_⟩
    simp only [scanRound_cost]
    rw [nineNext_eq_scan]
    -- if found = 1
    refine Ends.iteLast (fun hfound => ?_) (fun hfound => ?_) (by simp; omega)
    · have hfound' : (nineScan hi l l.length).found = 1 := by
        simpa [scanFrame] using hfound
      simp only [if_pos hfound', Option.getD_some, Option.isSome_some, if_true]
      exact (raiseStmt_spec hs hseg ha hlo hfound').mono (by light_time) fun _ h => h
    · have hfound' : ¬ (nineScan hi l l.length).found = 1 := by
        simpa [scanFrame] using hfound
      simp only [if_neg hfound', Option.getD_none, Option.isSome_none]
      -- return 0
      exact Ends.setLast ⟨hseg, by simp, SameOutside.refl⟩

end Light.Sec4

end
end

section

/-!
# Paths of the end statement and walks with weights in `WithTop ℤ`

The end statement speaks of a directed graph as a function into `Option ℤ` and of
`EndStatement.Path`, an inductive predicate.
This
file shows that the two agree.

* A missing edge is the weight `⊤` (`toTop`).
* A path of weight `d` is a walk of weight `d`, and a walk of finite weight is a path
  (`exists_walk_of_path`, `path_of_walk`).
* So "no negative cycles" carries over (`noNegativeCycle_toTop`), and a distance matrix has `⊤`
  where there is no path and the least weight of a path elsewhere (`not_path_of_dist_eq_top`,
  `isLeast_path_of_dist_eq_coe`).
* `reachable_or_not` says this of two numbers that are written down for a pair of vertices, and
  `output_apsp` is the output condition of `EndStatement.APSP`.
-/

public section

namespace ThreeSumApsp

open EndStatement (Path)

variable {n : ℕ} {w : Fin n → Fin n → Option ℤ}

/-- An optional weight, as a weight or `⊤`. -/
@[expose] def toTop : Option ℤ → WithTop ℤ
  | some z => (z : WithTop ℤ)
  | none => ⊤

/-- A path of weight `d` is a walk of weight `d`. -/
theorem exists_walk_of_path {i j : Fin n} {d : ℤ} (h : Path w i j d) :
    ∃ rest : List (Fin n), walkEnd i rest = j ∧
      walkWeight (fun a b => toTop (w a b)) i rest = (d : WithTop ℤ) := by
  induction h with
  | nil i => exact ⟨[], rfl, rfl⟩
  | @cons i j k d e hd _ ih =>
    obtain ⟨rest, hend, hw⟩ := ih
    refine ⟨j :: rest, hend, ?_⟩
    rw [walkWeight, hw, hd]
    rfl

/-- A walk of finite weight `d` is a path of weight `d`. -/
theorem path_of_walk : ∀ (rest : List (Fin n)) (i : Fin n) (d : ℤ),
    walkWeight (fun a b => toTop (w a b)) i rest = (d : WithTop ℤ) → Path w i (walkEnd i rest) d
  | [], i, d, h => by
    obtain rfl : d = 0 := by
      rw [walkWeight] at h
      exact_mod_cast h.symm
    exact .nil i
  | k :: rest, i, d, h => by
    rw [walkWeight] at h
    cases hk : w i k with
    | none => simp [hk, toTop] at h
    | some a =>
      cases hr : walkWeight (fun a b => toTop (w a b)) k rest with
      | top => simp [hr] at h
      | coe b =>
        rw [hk, hr] at h
        obtain rfl : d = a + b := by
          have : ((a + b : ℤ) : WithTop ℤ) = (d : WithTop ℤ) := h
          exact_mod_cast this.symm
        exact .cons hk (path_of_walk rest k b hr)

/-- No closed path of negative weight: no closed walk of negative weight. -/
theorem noNegativeCycle_toTop (hneg : ∀ i d, Path w i i d → 0 ≤ d) :
    NoNegativeCycle fun i j => toTop (w i j) := by
  intro i rest hend
  cases hw : walkWeight (fun a b => toTop (w a b)) i rest with
  | top => exact le_top
  | coe z =>
    have hp := path_of_walk rest i z hw
    rw [hend] at hp
    exact_mod_cast hneg i z hp

variable {dist : Fin n → Fin n → WithTop ℤ}

/-- The distance is at most the weight of every path. -/
theorem dist_le_of_path (hdist : IsDistanceMatrix (fun i j => toTop (w i j)) dist)
    {i j : Fin n} {d : ℤ} (hp : Path w i j d) : dist i j ≤ (d : WithTop ℤ) :=
  (hdist i j).2 (exists_walk_of_path hp)

/-- Where the distance is `⊤` there is no path. -/
theorem not_path_of_dist_eq_top (hdist : IsDistanceMatrix (fun i j => toTop (w i j)) dist)
    {i j : Fin n} (htop : dist i j = ⊤) (d : ℤ) : ¬ Path w i j d := by
  intro hp
  have hle := dist_le_of_path hdist hp
  rw [htop] at hle
  exact absurd hle (by simp)

/-- A finite distance is the weight of a path, and no path is lighter. -/
theorem isLeast_path_of_dist_eq_coe (hdist : IsDistanceMatrix (fun i j => toTop (w i j)) dist)
    {i j : Fin n} {z : ℤ} (hz : dist i j = (z : WithTop ℤ)) :
    Path w i j z ∧ ∀ e, Path w i j e → z ≤ e := by
  obtain ⟨rest, hend, hw⟩ := (hdist i j).1
  rw [hz] at hw
  have hp := path_of_walk rest i z hw
  rw [hend] at hp
  refine ⟨hp, fun e he => ?_⟩
  have hle := dist_le_of_path hdist he
  rw [hz] at hle
  exact_mod_cast hle

/-- Two numbers written down for the pair `(i, j)` as APSP asks: 0 if the distance is `⊤`, and 1 and
the distance otherwise.  Then either the first is 1 and the second is the least weight of a path, or
the first is 0 and there is no path. -/
theorem reachable_or_not (hdist : IsDistanceMatrix (fun i j => toTop (w i j)) dist) {i j : Fin n}
    {flag d : ℤ} (htop : dist i j = ⊤ → flag = 0)
    (hfin : ∀ z : ℤ, dist i j = (z : WithTop ℤ) → flag = 1 ∧ d = z) :
    (flag = 1 ∧ Path w i j d ∧ ∀ e, Path w i j e → d ≤ e) ∨ (flag = 0 ∧ ∀ e, ¬ Path w i j e) := by
  cases hd : dist i j with
  | top => exact Or.inr ⟨htop hd, not_path_of_dist_eq_top hdist hd⟩
  | coe z =>
    obtain ⟨hflag, rfl⟩ := hfin z hd
    exact Or.inl ⟨hflag, isLeast_path_of_dist_eq_coe hdist hd⟩

/-- The output condition of `EndStatement.APSP` is the either-or of `reachable_or_not` for every
pair of vertices. -/
theorem output_apsp (x : EndStatement.APSP.Instance n) (out : ℕ → ℤ)
    (h : ∀ i j : Fin n,
      (out (2 * (i.val * n + j.val)) = 1 ∧ Path x.1 i j (out (2 * (i.val * n + j.val) + 1)) ∧
          ∀ e, Path x.1 i j e → out (2 * (i.val * n + j.val) + 1) ≤ e) ∨
        (out (2 * (i.val * n + j.val)) = 0 ∧ ∀ e, ¬ Path x.1 i j e)) :
    EndStatement.APSP.output x out := h

end ThreeSumApsp

end
end
