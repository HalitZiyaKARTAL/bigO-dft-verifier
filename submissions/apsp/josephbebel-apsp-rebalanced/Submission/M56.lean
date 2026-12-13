module

public import Submission.M32
public import Submission.M34
public import Submission.M35
public import Submission.M55

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# 3SUM from Convolution-3SUM: what the lists that the first routines produce stand for

Theorem 21(a), after [CH20, Theorem 5.1].  The routines that run before the
recursion trees produce lists: the table of binary digits (`bitTable`), the selections by digits
(`pickList`), the distinct values with their multiplicities, and the doubles of the repeated values
(`twiceList`). This file has no program.  It shows that these lists represent the sets from which
the reduction makes its three-set inputs.

* A selection by one digit is `ChanHe.splitA`, a selection by two digits is `ChanHe.splitB`
  (`pick_splitA`, `pick_splitB`).
* `Values n X D C` says that `D` lists the distinct values of the input `X` and `C` how often each
  occurs.  Then `twiceList D C` represents `ChanHe.twiceSet` (`Values.twice`), and the test of
  zeroThree decides whether 0 occurs at least three times (`Values.zeroThree`).
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

/-! ## The table of binary digits -/

/-- A binary digit of the label of a number, as an integer. -/
def bitOf (V β : ℕ) (x : ℤ) : ℤ := if (lab V x).testBit β then 1 else 0

/-- The `Λ` lowest binary digits of `z`. -/
def bitRow (Λ z : ℕ) : List ℤ := (List.range Λ).map fun β => if z.testBit β then 1 else 0

@[simp] theorem length_bitRow (Λ z : ℕ) : (bitRow Λ z).length = Λ := by simp [bitRow]

/-- The table begins with the digits of the first label. -/
theorem bitTable_cons (V Λ : ℕ) (x : ℤ) (L : List ℤ) :
    bitTable V Λ (x :: L) = bitRow Λ (lab V x) ++ bitTable V Λ L := by
  simp [bitTable, bitRow]

/-- The table ends with the digits of the last label. -/
theorem bitTable_append (V Λ : ℕ) (L : List ℤ) (x : ℤ) :
    bitTable V Λ (L ++ [x]) = bitTable V Λ L ++ bitRow Λ (lab V x) := by
  simp [bitTable, bitRow, List.flatMap_append]

/-- The table has `Λ` cells for each number. -/
theorem length_bitTable (V Λ : ℕ) (L : List ℤ) : (bitTable V Λ L).length = L.length * Λ := by
  induction L with
  | nil => simp [bitTable]
  | cons x L ih =>
    rw [bitTable_cons, List.length_append, ih, length_bitRow, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-- Cell `i Λ + β` of the table holds digit `β` of the label of the `i`-th number. -/
theorem getD_bitTable (V Λ : ℕ) (L : List ℤ) {i β : ℕ} (hi : i < L.length) (hβ : β < Λ) :
    (bitTable V Λ L).getD (i * Λ + β) 0 = bitOf V β (L.getD i 0) := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x L ih =>
    rw [bitTable_cons]
    cases i with
    | zero =>
      rw [List.getD_append _ _ _ _ (by simpa using hβ)]
      simp [bitRow, List.getD_eq_getElem?_getD, hβ, bitOf]
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by rw [length_bitRow, Nat.succ_mul]; omega),
        length_bitRow, show (i + 1) * Λ + β - Λ = i * Λ + β by rw [Nat.succ_mul]; omega,
        ih (by simpa using hi), List.getD_cons_succ]

/-! ## Selecting by binary digits -/

/-- A filter written with positions. -/
theorem filter_by_position (L : List ℤ) (q : ℤ → Bool) :
    ((List.range L.length).filter fun i => q (L.getD i 0)).map (fun i => L.getD i 0) =
      L.filter q := by
  have hL : L = (List.range L.length).map fun i => L.getD i 0 := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  conv_rhs => rw [hL, List.filter_map]
  rfl

/-- The selection by cells of the table of digits is a filter of the list. -/
theorem pickList_eq (V Λ : ℕ) {β β' : ℕ} (hβ : β < Λ) (hβ' : β' < Λ) (b b' two : ℤ) (L : List ℤ) :
    pickList Λ β β' b b' two L (bitTable V Λ L) =
      L.filter fun x => decide (bitOf V β x = b ∧ (two = 0 ∨ bitOf V β' x = b')) := by
  rw [← filter_by_position L]
  unfold pickList
  congr 1
  refine List.filter_congr fun i hi => ?_
  have hi' : i < L.length := List.mem_range.1 hi
  rw [getD_bitTable V Λ L hi' hβ, getD_bitTable V Λ L hi' hβ']

/-- The digit as an integer, against the digit as a Boolean. -/
theorem bitOf_eq_iff (V β : ℕ) (x : ℤ) (v : Bool) :
    bitOf V β x = (if v then 1 else 0) ↔ (lab V x).testBit β = v := by
  unfold bitOf
  cases v <;> cases (lab V x).testBit β <;> simp

/-- The selection by one digit gives the set `splitA`. -/
theorem pick_splitA (V Λ : ℕ) {β β' : ℕ} (hβ : β < Λ) (hβ' : β' < Λ) (v : Bool) (b' : ℤ)
    {L : List ℤ} (hL : L.Nodup) :
    (pickList Λ β β' (if v then 1 else 0) b' 0 L (bitTable V Λ L)).Nodup ∧
      (pickList Λ β β' (if v then 1 else 0) b' 0 L (bitTable V Λ L)).toFinset =
        splitA V β v L.toFinset := by
  rw [pickList_eq V Λ hβ hβ']
  refine ⟨hL.filter _, ?_⟩
  ext x
  simp [splitA, bitOf_eq_iff]

/-- The selection by two digits gives the set `splitB`. -/
theorem pick_splitB (V Λ : ℕ) {β β' : ℕ} (hβ : β < Λ) (hβ' : β' < Λ) (v w : Bool) {L : List ℤ}
    (hL : L.Nodup) :
    (pickList Λ β β' (if !v then 1 else 0) (if w then 1 else 0) 1 L (bitTable V Λ L)).Nodup ∧
      (pickList Λ β β' (if !v then 1 else 0) (if w then 1 else 0) 1 L (bitTable V Λ L)).toFinset =
        splitB V β β' v w L.toFinset := by
  rw [pickList_eq V Λ hβ hβ']
  refine ⟨hL.filter _, ?_⟩
  ext x
  simp only [List.toFinset_filter, Finset.mem_filter, List.mem_toFinset, decide_eq_true_eq,
    bitOf_eq_iff, splitB]
  simp

/-- A selection is not longer than the list. -/
theorem length_pickList_le (Λ β β' : ℕ) (b b' two : ℤ) (L BT : List ℤ) :
    (pickList Λ β β' b b' two L BT).length ≤ L.length := by
  unfold pickList
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp)

/-! ## The values of the input and how often they occur -/

/-- A list of `n` numbers is the list of the values of its vector. -/
theorem eq_ofFn_vecOf {n : ℕ} {X : List ℤ} (hX : X.length = n) : X = List.ofFn (vecOf n X) := by
  refine List.ext_getElem (by simp [hX]) fun i h1 h2 => ?_
  simp [vecOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

/-- The set of the members of a list of `n` numbers is the image of its vector. -/
theorem toFinset_eq_image {n : ℕ} {X : List ℤ} (hX : X.length = n) :
    X.toFinset = univ.image (vecOf n X) := by
  conv_lhs => rw [eq_ofFn_vecOf hX]
  ext a
  simp [List.mem_ofFn]

/-- How often a value occurs in a list of `n` numbers, in terms of its vector. -/
theorem count_eq_card {n : ℕ} {X : List ℤ} (hX : X.length = n) (a : ℤ) :
    X.count a = #{i : Fin n | vecOf n X i = a} := by
  conv_lhs => rw [eq_ofFn_vecOf hX]
  exact List.count_ofFn _ a

/-- `D` lists the distinct values of the input `X`, and `C` how often each occurs. -/
structure Values (n : ℕ) (X D C : List ℤ) : Prop where
  /-- No value stands twice. -/
  nodup : D.Nodup
  /-- The members of `D` are the values of the input. -/
  values : D.toFinset = univ.image (vecOf n X)
  /-- `C` says at how many positions each value stands. -/
  counts : C = D.map fun a => ((#{i : Fin n | vecOf n X i = a} : ℕ) : ℤ)

/-- The distinct values of a rearrangement of the input, with how often each occurs there. -/
theorem Values.of_perm {n : ℕ} {X Ls D : List ℤ} (hX : X.length = n) (hp : Ls.Perm X)
    (hD : D.Nodup) (hv : D.toFinset = Ls.toFinset) :
    Values n X D (D.map fun a => (Ls.count a : ℤ)) :=
  ⟨hD, by rw [hv, List.toFinset_eq_of_perm _ _ hp, toFinset_eq_image hX],
    List.map_congr_left fun a _ => by rw [hp.count_eq, count_eq_card hX]⟩

/-- There are at most `n` distinct values. -/
theorem Values.length_le {n : ℕ} {X D C : List ℤ} (h : Values n X D C) : D.length ≤ n := by
  rw [← List.toFinset_card_of_nodup h.nodup, h.values]
  exact card_image_univ_le _

/-- The pairs of a value and the number of its occurrences. -/
theorem Values.zip {n : ℕ} {X D C : List ℤ} (h : Values n X D C) :
    D.zip C = D.map fun a => (a, ((#{i : Fin n | vecOf n X i = a} : ℕ) : ℤ)) := by
  rw [h.counts]
  exact List.map_prod_left_eq_zip.symm

/-- The doubles of the repeated values. -/
theorem Values.twice {n : ℕ} {X D C : List ℤ} (h : Values n X D C) :
    (twiceList D C).Nodup ∧ (twiceList D C).toFinset = twiceSet (vecOf n X) := by
  have hfilter : twiceList D C =
      (D.filter fun a => decide (a ≠ 0 ∧ 2 ≤ #{i : Fin n | vecOf n X i = a})).map
        fun a => 2 * a := by
    unfold twiceList
    rw [h.zip, List.filter_map, List.map_map]
    congr 1
    refine List.filter_congr fun a _ => ?_
    simp only [Function.comp, decide_eq_decide]
    exact and_congr_right fun _ => by norm_cast
  rw [hfilter]
  refine ⟨(h.nodup.filter _).map fun a b hab => by simpa using hab, ?_⟩
  have hmem : ∀ a : ℤ, a ∈ D ↔ a ∈ univ.image (vecOf n X) := fun a => by
    rw [← h.values, List.mem_toFinset]
  ext y
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq, twiceSet,
    Finset.mem_image, Finset.mem_filter, hmem]

/-- There are at most as many doubles as values. -/
theorem length_twiceList_le (D C : List ℤ) : (twiceList D C).length ≤ D.length := by
  unfold twiceList
  rw [List.length_map]
  exact (List.length_filter_le _ _).trans (by simp [List.length_zip])

/-- Whether 0 occurs at least three times. -/
theorem Values.zeroThree {n : ℕ} {X D C : List ℤ} (h : Values n X D C) :
    (∃ q ∈ D.zip C, q.1 = 0 ∧ 3 ≤ q.2) ↔ 3 ≤ #{i : Fin n | vecOf n X i = 0} := by
  rw [h.zip]
  constructor
  · rintro ⟨q, hq, h0, h3⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hq
    simp only at h0 h3
    subst h0
    exact_mod_cast h3
  · intro h3
    have hne : (#{i : Fin n | vecOf n X i = 0}) ≠ 0 := by omega
    obtain ⟨i, hi⟩ := Finset.card_ne_zero.1 hne
    have hi' : vecOf n X i = 0 := (Finset.mem_filter.1 hi).2
    have h0 : (0 : ℤ) ∈ D := by
      rw [← List.mem_toFinset, h.values]
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi'⟩
    exact ⟨_, List.mem_map.2 ⟨0, h0, rfl⟩, rfl, Int.ofNat_le.2 h3⟩

end Light.Sec3.ChanHe

end
end

section

/-!
# The reduction from 3SUM to Convolution-3SUM: one splitting

round(β, β', b, nd, val, bt, Λ, A, n, f, cx, fr) handles the splitting `(β, β', v)` of the set of
the distinct values, where `b` is 1 for `v = true` and 0 for `v = false` (for Theorem 21(a), after
[CH20, Theorem 5.1]).  The first set of the splitting holds the values whose label x + V has the
binary digit β equal to v; the second and the third hold those whose digit β differs from v and
whose digit β' is 0 and 1 (`splitA`, `splitB`).  The routine selects the three sets by their binary
digits, writes them to `A`, `A + n` and `A + 2n` (`roundSets_ends`), and calls the recursive
procedure on them (`round_spec`).

What the memory holds while the splittings are run through (`FrontMem`) does not depend on the 3n
cells from `A` (`FrontMem.keptBut`).  So each of the three calls of pick finds what it needs
(`FrontMem.pick_meets`), and afterwards the three sets and the rest form the memory of a node
(`FrontMem.nodeMem`).  The time is `le_tRound`, with `ChRound.treeCalls_le_pow` for the number of
calls of the recursive procedure.
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

variable {lim : Limits} {P : Program} {d : ℕ}

namespace RoundLocals

/-- The local variables of round: the arguments β, β', b, nd, val, bt, Λ, A, n, f, cx, fr; then
1 - b, A + n, A + 2n, and the sizes of the three sets. -/
abbrev BETA : ℕ := 0
@[inherit_doc BETA] abbrev BETA' : ℕ := 1
@[inherit_doc BETA] abbrev BIT : ℕ := 2
@[inherit_doc BETA] abbrev NVALUES : ℕ := 3
@[inherit_doc BETA] abbrev VAL : ℕ := 4
@[inherit_doc BETA] abbrev BITS : ℕ := 5
@[inherit_doc BETA] abbrev LAM : ℕ := 6
@[inherit_doc BETA] abbrev OUT0 : ℕ := 7
@[inherit_doc BETA] abbrev NMAX : ℕ := 8
@[inherit_doc BETA] abbrev LEVELS : ℕ := 9
@[inherit_doc BETA] abbrev CTX : ℕ := 10
@[inherit_doc BETA] abbrev FREE : ℕ := 11
@[inherit_doc BETA] abbrev NBIT : ℕ := 12
@[inherit_doc BETA] abbrev OUT1 : ℕ := 13
@[inherit_doc BETA] abbrev OUT2 : ℕ := 14
@[inherit_doc BETA] abbrev SIZE0 : ℕ := 15
@[inherit_doc BETA] abbrev SIZE1 : ℕ := 16
@[inherit_doc BETA] abbrev SIZE2 : ℕ := 17

end RoundLocals

open RoundLocals in
/-- The three sets of the splitting are written to A, A + n and A + 2n. -/
def roundSets (pPick : ℕ) : Stmt :=
  .set NBIT (k 1 -' v BIT) ;;
  .set OUT1 (v OUT0 +' v NMAX) ;;
  .set OUT2 (v OUT1 +' v NMAX) ;;
  .call pPick [v NVALUES, v VAL, v BITS, v LAM, v BETA, v BIT, v BETA', k 0, k 0, v OUT0] SIZE0 ;;
  .call pPick [v NVALUES, v VAL, v BITS, v LAM, v BETA, v NBIT, v BETA', k 0, k 1, v OUT1] SIZE1 ;;
  .call pPick [v NVALUES, v VAL, v BITS, v LAM, v BETA, v NBIT, v BETA', k 1, k 1, v OUT2] SIZE2

open RoundLocals in
/-- round(β, β', b, nd, val, bt, Λ, A, n, f, cx, fr), over the procedures number pPick and pNodes:
the three sets are written, and the recursive procedure is called on them. -/
def roundBody (pPick pNodes : ℕ) : Stmt :=
  roundSets pPick ;;
  .call pNodes [v LEVELS, v OUT0, v SIZE0, v OUT1, v SIZE1, v OUT2, v SIZE2, v CTX, v FREE] 0

/-- The recursive procedure makes at most `2 · 3^f` calls. -/
theorem ChRound.treeCalls_le_pow (Q : Finset ℕ) (Λ f : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    treeCalls Q Λ f S₁ S₂ S₃ ≤ 2 * 3 ^ f := by
  have hcalls := treeCalls_le Q Λ f S₁ S₂ S₃
  have hnodes := length_nodes_le Q Λ f S₁ S₂ S₃
  omega

section front

variable {μ μ' : ℕ → ℤ} {a : FrontArgs}

/-- What the memory holds while the splittings are run through is kept if, below the free pointer,
only the 3n cells from A change. -/
theorem FrontMem.keptBut (h : FrontMem μ a)
    (hk : KeptBut μ μ' a.fr a.A (3 * a.n)) : FrontMem μ' a := by
  have keep : ∀ s len : ℕ, s + len ≤ a.fr → Apart a.A (3 * a.n) s len →
      ∀ i < len, μ' (s + i) = μ (s + i) := fun s len hb hap i hi =>
    hk _ ⟨by omega, by omega⟩
  exact { h with
    segVal := h.segVal.congr fun i hi => keep a.val a.nd h.belowVal h.apartVal i (h.lenD ▸ hi)
    segBt := h.segBt.congr fun i hi => keep a.bt (a.nd * a.Λ) h.belowBt h.apartBt i
      (by rw [← h.lenD, ← length_bitTable a.V]; exact hi)
    ctx := Seg.congr h.ctx fun i hi => keep a.cx 6 h.belowCx h.apartCx i (by simpa using hi)
    primes := ⟨h.primes.1, h.primes.2.congr fun i hi =>
      keep a.pr a.np h.belowPr h.apartPr i (by rw [h.primes.1]; simpa using hi)⟩
    zero := fun i hi => (keep a.cnt (a.m * a.m) h.belowCnt h.apartCnt i hi).trans (h.zero i hi) }

/-- The same if only the 3n cells from A change at all. -/
theorem FrontMem.of_sameOutside (h : FrontMem μ a)
    (hs : SameOutside μ μ' a.A (3 * a.n)) : FrontMem μ' a :=
  h.keptBut (SameOn.mono hs fun _ hb => hb.2)

/-- pick, called for the distinct values, with the output in one of the three parts of the 3n
cells from A. -/
theorem FrontMem.pick_meets (h : FrontMem μ a) {pPick : ℕ}
    (hPick : PickSpec lim P pPick) {β β' o : ℕ} (hβ : β < a.Λ) (hβ' : β' < a.Λ) (x x' two : ℤ)
    (ho : o + a.n ≤ 3 * a.n) (hfr : a.fr ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word)
    (hword : (8 : ℤ) ≤ lim.word) :
    Meets lim P pPick d [a.nd, a.val, a.bt, a.Λ, β, x, β', x', two, (a.A + o : ℕ)] μ (tPick a.nd)
      fun r μ' =>
      r = ((pickList a.Λ β β' x x' two a.D (bitTable a.V a.Λ a.D)).length : ℤ) ∧
        Seg μ' (a.A + o) (pickList a.Λ β β' x x' two a.D (bitTable a.V a.Λ a.D)) ∧
        SameOutside μ μ' (a.A + o) a.nd := by
  light_facts h
  have hrows : a.D.length * a.Λ = a.nd * a.Λ := by rw [h.lenD]
  rw [← h.lenD]
  exact hPick d a.val a.bt (a.A + o) a.Λ β β' x x' two a.D _ μ {
    lenTable := length_bitTable a.V a.Λ a.D
    posA := hβ
    posB := hβ'
    segSrc := h.segVal
    segTable := h.segBt
    apartSrc := by omega
    apartTable := by omega
    spaceSrc := by omega
    spaceTable := by omega
    spaceOut := by omega
    space_le := hw
    word := hword }

/-- Three subsets of the distinct values in the three parts of the 3n cells from A, with the rest of
the memory, are the memory of a node. -/
theorem FrontMem.nodeMem (h : FrontMem μ a)
    {k₁ k₂ k₃ : ℕ} {S₁ S₂ S₃ : Finset ℤ} (h₁ : SetAt μ a.A k₁ S₁) (h₂ : SetAt μ (a.A + a.n) k₂ S₂)
    (h₃ : SetAt μ (a.A + a.n + a.n) k₃ S₃) (hk₁ : k₁ ≤ a.n) (hk₂ : k₂ ≤ a.n) (hk₃ : k₃ ≤ a.n)
    (hS₁ : S₁ ⊆ a.D.toFinset) (hS₂ : S₂ ⊆ a.D.toFinset) (hS₃ : S₃ ⊆ a.D.toFinset) :
    NodeMem μ ⟨a.toEnv, ⟨a.A, k₁, S₁⟩, ⟨a.A + a.n, k₂, S₂⟩, ⟨a.A + a.n + a.n, k₃, S₃⟩⟩ := by
  light_facts h
  exact
    { envOk := ⟨h.primes, h.zero, h.belowPr, h.belowCnt, h.cntPr⟩
      set₁ := ⟨h₁, hk₁, h.bdd.mono hS₁, by dsimp only; omega, by dsimp only; omega⟩
      set₂ := ⟨h₂, hk₂, h.bdd.mono hS₂, by dsimp only; omega, by dsimp only; omega⟩
      set₃ := ⟨h₃, hk₃, h.bdd.mono hS₃, by dsimp only; omega, by dsimp only; omega⟩ }

/-- **The three sets of the splitting** are written, and with the rest of the memory they are the
memory of a node. -/
theorem roundSets_ends (hF : FrontMem μ a) {pPick : ℕ}
    (hPick : PickSpec lim P pPick) {β β' f : ℕ} (hβ : β < a.Λ) (hβ' : β' < a.Λ) (v : Bool)
    (hfr : a.fr ≤ lim.space) (hw : (lim.space : ℤ) ≤ lim.word) (hword : (8 : ℤ) ≤ lim.word)
    (hd : d < lim.depth) :
    Ends lim P d (roundSets pPick)
      ⟨frame [β, β', if v then 1 else 0, a.nd, a.val, a.bt, a.Λ, a.A, a.n, f, a.cx, a.fr], μ⟩
        (48 + 3 * tPick a.nd)
      fun σ' => ∃ (k₁ k₂ k₃ : ℕ) (μ' : ℕ → ℤ), SameOutside μ μ' a.A (3 * a.n) ∧
        NodeMem μ' ⟨a.toEnv, ⟨a.A, k₁, splitA a.V β v a.D.toFinset⟩,
          ⟨a.A + a.n, k₂, splitB a.V β β' v false a.D.toFinset⟩,
          ⟨a.A + a.n + a.n, k₃, splitB a.V β β' v true a.D.toFinset⟩⟩ ∧
        σ' = ⟨frame [β, β', if v then 1 else 0, a.nd, a.val, a.bt, a.Λ, a.A, a.n, f, a.cx, a.fr,
          if !v then 1 else 0, (a.A + a.n : ℕ), (a.A + a.n + a.n : ℕ), k₁, k₂, k₃], μ'⟩ := by
  have hA := hF.belowA
  have hndn := hF.nd_le
  have hlen : ∀ x x' two, (pickList a.Λ β β' x x' two a.D (bitTable a.V a.Λ a.D)).length ≤ a.n :=
    fun x x' two => (length_pickList_le a.Λ β β' x x' two a.D (bitTable a.V a.Λ a.D)).trans
      (hF.lenD ▸ hndn)
  -- b' := 1 - b; A₁ := A + n; A₂ := A₁ + n
  refine Ends.setToThen (if !v then 1 else 0) ?_ (by cases v <;> simp <;> omega)
  light_set (a.A + a.n : ℕ)
  light_set (a.A + a.n + a.n : ℕ)
  -- n₀ := pick(nd, val, bt, Λ, β, b, β', 0, 0, A)
  light_call (hF.pick_meets (o := 0) hPick hβ hβ' (if v then 1 else 0) 0 0
    (by omega) hfr hw hword) with _ μ₁ ⟨rfl, seg₁, same₁⟩
  have out₁ : SameOutside μ μ₁ a.A (3 * a.n) := same₁.mono (by omega) (by omega)
  have hF₁ := hF.of_sameOutside out₁
  -- n₁ := pick(nd, val, bt, Λ, β, b', β', 0, 1, A₁)
  light_call (hF₁.pick_meets (o := a.n) hPick hβ hβ' (if !v then 1 else 0) 0 1
    (by omega) hfr hw hword) with _ μ₂ ⟨rfl, seg₂, same₂⟩
  have out₂ : SameOutside μ₁ μ₂ a.A (3 * a.n) := same₂.mono (by omega) (by omega)
  have hF₂ := hF₁.of_sameOutside out₂
  -- n₂ := pick(nd, val, bt, Λ, β, b', β', 1, 1, A₂)
  light_call (hF₂.pick_meets (o := a.n + a.n) hPick hβ hβ' (if !v then 1 else 0) 1 1
    (by omega) hfr hw hword) with _ μ₃ ⟨rfl, seg₃, same₃⟩
  have out₃ : SameOutside μ₂ μ₃ a.A (3 * a.n) := same₃.mono (by omega) (by omega)
  -- The three lists are the three sets of the splitting.  (For the first set pick looks at one
  -- digit only, and the 0 stands for the value of the other digit, which it ignores.)
  obtain ⟨nodup₁, set₁⟩ := pick_splitA a.V a.Λ hβ hβ' v 0 hF.nodup
  obtain ⟨nodup₂, set₂⟩ := pick_splitB a.V a.Λ hβ hβ' v false hF.nodup
  obtain ⟨nodup₃, set₃⟩ := pick_splitB a.V a.Λ hβ hβ' v true hF.nodup
  have hlen₁ := hlen (if v then 1 else 0) 0 0
  have hlen₂ := hlen (if !v then 1 else 0) 0 1
  exact ⟨_, _, _, μ₃, out₁.trans (out₂.trans out₃),
    (hF₂.of_sameOutside out₃).nodeMem
      ⟨_, rfl, (seg₁.of_sameOutside same₂ (by omega)).of_sameOutside same₃ (by omega), nodup₁, set₁⟩
      ⟨_, rfl, seg₂.of_sameOutside same₃ (by omega), nodup₂, set₂⟩
      ⟨_, rfl, Nat.add_assoc a.A a.n a.n ▸ seg₃, nodup₃, set₃⟩ hlen₁ hlen₂ (hlen _ _ _)
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) (Finset.filter_subset _ _), rfl⟩

end front

/-- The time of round covers three calls of pick and the recursion tree: 48 steps and the three
calls for roundSets, 11 steps and the tree for the last call. -/
theorem le_tRound (T : ℕ → ℕ → ℕ) {n nd : ℕ} (hnd : nd ≤ n) (V m np Λ f : ℕ)
    (S₁ S₂ S₃ : Finset ℤ) :
    59 + 3 * tPick nd + tNodes T n V m np (treeCalls (Nat.primesLE m) Λ f S₁ S₂ S₃)
      ≤ tRound T n V m np f := by
  have hpick : tPick nd ≤ tPick n := by simp only [tPick]; omega
  have htree := Nat.mul_le_mul_right (tNode T n V m np + 60)
    (ChRound.treeCalls_le_pow (Nat.primesLE m) Λ f S₁ S₂ S₃)
  simp only [tRound, tTree, tNodes] at htree ⊢
  omega

/-- **round meets its specification**, in every program that holds its body and meets the
specifications of the two routines that it calls. -/
theorem round_spec {p pPick pNodes : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
    (hP : P[p]? = some (roundBody pPick pNodes)) (hPick : PickSpec lim P pPick)
    (hN : NodesSpec lim P pNodes T r) : RoundSpec lim P p T r := by
  intro a f β β' v μ hF hβ hβ' d H
  refine .of_body hP ?_
  have hw := H.ok.space
  have hcells := H.ok.cells
  have hword := H.ok.word
  have hdepth := H.ok.depth
  simp only [gridNeed] at hcells hword hdepth
  push_cast at hword
  have htime := le_tRound T hF.nd_le a.V a.m a.np a.Λ f (splitA a.V β v a.D.toFinset)
    (splitB a.V β β' v false a.D.toFinset) (splitB a.V β β' v true a.D.toFinset)
  -- the three sets
  light_piece (roundSets_ends hF hPick hβ hβ' v (by omega) hw (by omega)
    (by omega)) with _ ⟨k₁, k₂, k₃, μ₁, out, hmem, rfl⟩
  -- return nodes(f, A, n₀, A₁, n₁, A₂, n₂, cx, fr)
  light_call (hN f _ a.Λ a.cx μ₁ (d + 1)
    { mem := hmem
      ctx := (hF.of_sameOutside out).ctx
      belowCtx := hF.belowCx
      apartCtx := hF.cntCx
      V_pos := H.V_pos
      m_pos := H.m_pos
      lam := H.lam
      primes := H.primes
      ok := { word := by dsimp only; omega, cells := hcells, space := hw,
              depth := by dsimp only; omega } })
    using NodeArgs.calls with _ μ₂ ⟨rfl, kept⟩
  exact ⟨by simp [SplitYes, TreeYes], out.then kept fun b hb => ⟨hb.2, hb.1⟩⟩

end Light.Sec3.ChanHe

end
end

section

/-!
# The reduction from 3SUM to Convolution-3SUM: the loop over the splittings.  row and grid

A step added to the reduction of [CH20, Theorem 5.1], one of the reductions behind Theorem 21(a):
the reduction from 3SUM on one set to the version with three sets, by the first binary digit in
which two labels differ (the label of a value x is x + V).  Below, "round" is the routine of that
name, which handles one splitting; a round of a loop is called so only in the names rowRound and
gridRound and in their lemmas.

* row runs through the splittings `(β, β', v)` for a fixed `β` and adds up the answers of round
  (`row_spec`; a round of its loop is `rowRound_ends`, and what it does to the sum is
  `RowSum.succ`).
* grid runs through `β` and returns 1 if some row has a positive sum (`grid_spec`,
  `gridRound_ends`).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

variable {lim : Limits} {P : Program}

/-! ## The procedures -/

namespace Row

/-- The local variables of row: the arguments β, nd, val, bt, Λ, A, n, f, cx, fr; the sum; β'; and
the last answer.  Local 0 also takes the result. -/
abbrev Beta : ℕ := 0
@[inherit_doc Beta] abbrev Result : ℕ := 0
@[inherit_doc Beta] abbrev NumValues : ℕ := 1
@[inherit_doc Beta] abbrev Val : ℕ := 2
@[inherit_doc Beta] abbrev Table : ℕ := 3
@[inherit_doc Beta] abbrev Digits : ℕ := 4
@[inherit_doc Beta] abbrev Out0 : ℕ := 5
@[inherit_doc Beta] abbrev MaxLen : ℕ := 6
@[inherit_doc Beta] abbrev Levels : ℕ := 7
@[inherit_doc Beta] abbrev Params : ℕ := 8
@[inherit_doc Beta] abbrev Free : ℕ := 9
@[inherit_doc Beta] abbrev Total : ℕ := 10
@[inherit_doc Beta] abbrev Beta' : ℕ := 11
@[inherit_doc Beta] abbrev Ans : ℕ := 12

end Row

open Row in
/-- A round of row: the answers for (β, β', false) and (β, β', true) are added to the sum. -/
def rowRound (pRound : ℕ) : Stmt :=
  .call pRound
    [v Beta, v Beta', k 0,
      v NumValues, v Val, v Table, v Digits, v Out0, v MaxLen, v Levels, v Params, v Free] Ans ;;
  .set Total (v Total +' v Ans) ;;
  .call pRound
    [v Beta, v Beta', k 1,
      v NumValues, v Val, v Table, v Digits, v Out0, v MaxLen, v Levels, v Params, v Free] Ans ;;
  .set Total (v Total +' v Ans)

open Row in
/-- row(β, nd, val, bt, Λ, A, n, f, cx, fr): sum := 0; a round for each β' < Λ; return the sum. -/
def rowBody (pRound : ℕ) : Stmt :=
  .set Total (k 0) ;;
  .for Beta' (v Digits) (rowRound pRound) ;;
  .set Result (v Total)

namespace Grid

/-- The local variables of grid: the arguments nd, val, bt, Λ, A, n, f, cx, fr; the answer so far;
β; and the sum of the last row.  Local 0 also takes the result. -/
abbrev NumValues : ℕ := 0
@[inherit_doc NumValues] abbrev Result : ℕ := 0
@[inherit_doc NumValues] abbrev Val : ℕ := 1
@[inherit_doc NumValues] abbrev Table : ℕ := 2
@[inherit_doc NumValues] abbrev Digits : ℕ := 3
@[inherit_doc NumValues] abbrev Out0 : ℕ := 4
@[inherit_doc NumValues] abbrev MaxLen : ℕ := 5
@[inherit_doc NumValues] abbrev Levels : ℕ := 6
@[inherit_doc NumValues] abbrev Params : ℕ := 7
@[inherit_doc NumValues] abbrev Free : ℕ := 8
@[inherit_doc NumValues] abbrev Ans : ℕ := 9
@[inherit_doc NumValues] abbrev Beta : ℕ := 10
@[inherit_doc NumValues] abbrev Total : ℕ := 11

end Grid

open Grid in
/-- A round of grid: if the sum of row β is positive, the answer is 1. -/
def gridRound (pRow : ℕ) : Stmt :=
  .call pRow
    [v Beta, v NumValues, v Val, v Table, v Digits, v Out0, v MaxLen, v Levels, v Params, v Free]
    Total ;;
  .ite (k 0 <' v Total) (.set Ans (k 1)) .skip

open Grid in
/-- grid(nd, val, bt, Λ, A, n, f, cx, fr): answer := 0; a round for each β < Λ; return the
answer. -/
def gridBody (pRow : ℕ) : Stmt :=
  .set Ans (k 0) ;;
  .for Beta (v Digits) (gridRound pRow) ;;
  .set Result (v Ans)

/-! ## What the two routines share -/

/-- What row and grid assume provides a word for 2Λ + 16, one more level of calls, and what the
routine one level below assumes. -/
theorem GridPre.down {r : ℕ → ℕ → Need} {a : FrontArgs} {d f e : ℕ}
    (H : GridPre lim r a f (e + 1) d) :
    2 * (a.Λ : ℤ) + 16 ≤ lim.word ∧ d < lim.depth ∧ GridPre lim r a f e (d + 1) := by
  have hV := H.V_pos
  have hword := H.ok.word
  have hdepth := H.ok.depth
  have hlog := Nat.log_lt_self 2 (x := 2 * a.V) (by omega)
  simp only [gridNeed] at hword hdepth
  push_cast at hword
  have hlam : a.Λ ≤ 2 * a.V := by rw [H.lam, Lam]; omega
  exact ⟨by omega, by omega, H.V_pos, H.m_pos, H.lam, H.primes,
    H.ok.mono (by simp [gridNeed]) (by simp [gridNeed]) (by simp only [gridNeed]; omega)⟩

/-! ## row -/

/-- What is known about the sum after the splittings (β, β', v) with β' < i: it lies between 0 and
2i, and it is positive exactly if one of the answers was yes. -/
structure RowSum (S : ℕ → Bool → Prop) (i : ℕ) (acc : ℤ) : Prop where
  nonneg : 0 ≤ acc
  le : acc ≤ 2 * (i : ℤ)
  pos_iff : 0 < acc ↔ ∃ β' < i, ∃ v, S β' v

/-- Adding the answers for (i, false) and (i, true) takes `RowSum S i` to `RowSum S (i + 1)`. -/
theorem RowSum.succ {S : ℕ → Bool → Prop} {i : ℕ} {acc : ℤ} (h : RowSum S i acc) :
    RowSum S (i + 1) (acc + flag (S i false) + flag (S i true)) := by
  have hlow := h.nonneg
  have hhigh := h.le
  have hfalse := flag_mem (S i false)
  have htrue := flag_mem (S i true)
  have hsplit : (∃ β' < i + 1, ∃ v, S β' v) ↔ (∃ β' < i, ∃ v, S β' v) ∨ S i false ∨ S i true := by
    rw [Nat.exists_lt_succ_right, Bool.exists_bool]
  refine ⟨by omega, by push_cast; omega, ?_⟩
  rw [hsplit, ← h.pos_iff]
  by_cases hf : S i false <;> by_cases ht : S i true <;>
    simp [flag_of, flag_of_not, hf, ht] <;> omega

section row

variable {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need} {a : FrontArgs} {d f β pRound : ℕ} {μ : ℕ → ℤ}

/-- The state before round i of the loop of row: the locals are the arguments, the sum, i, and the
last answer; the sum is as `RowSum` says; and below the free pointer only the 3n cells from A have
changed. -/
def RowInv (μ : ℕ → ℤ) (a : FrontArgs) (f β i : ℕ) (σ : State) : Prop :=
  ∃ (acc x : ℤ) (μ' : ℕ → ℤ), RowSum (a.Yes f β) i acc ∧ KeptBut μ μ' a.fr a.A (3 * a.n) ∧
    σ = ⟨frame ((β : ℤ) :: a.vals f ++ [acc, (i : ℤ), x]), μ'⟩

/-- **A round of row** adds the answers for (β, β', false) and (β, β', true) to the sum. -/
theorem rowRound_ends (hRound : RoundSpec lim P pRound T r) (hmem : FrontMem μ a) (hβ : β < a.Λ)
    (H : GridPre lim r a f 1 d) {i : ℕ} (hi : i < a.Λ) {σ : State} (hσ : RowInv μ a f β i σ) :
    Ends lim P d (rowRound pRound) σ (2 * tRound T a.n a.V a.m a.np f + 36) fun σ' =>
      σ'.loc Row.Beta' = i ∧ RowInv μ a f β (i + 1)
        { σ' with loc := Function.update σ'.loc Row.Beta' ((i : ℤ) + 1) } := by
  obtain ⟨acc, x, μ', hsum, kept, rfl⟩ := hσ
  obtain ⟨hword, hd, H'⟩ := H.down
  have hfalse := flag_mem (a.Yes f β i false)
  have htrue := flag_mem (a.Yes f β i true)
  have hlow := hsum.nonneg
  have hhigh := hsum.le
  -- x := round(β, β', 0, nd, val, bt, Λ, A, n, f, cx, fr)
  light_call (hRound a f β i false μ' (hmem.keptBut kept) hβ hi (d + 1) H')
    with _ μ₁ ⟨rfl, kept₁⟩
  -- sum := sum + x
  light_set (acc + flag (a.Yes f β i false))
  -- x := round(β, β', 1, nd, val, bt, Λ, A, n, f, cx, fr)
  light_call (hRound a f β i true μ₁ (hmem.keptBut (kept.trans kept₁)) hβ hi (d + 1) H')
    with _ μ₂ ⟨rfl, kept₂⟩
  -- sum := sum + x
  light_set (acc + flag (a.Yes f β i false) + flag (a.Yes f β i true))
  exact ⟨by simp, _, _, μ₂, hsum.succ, kept.trans (kept₁.trans kept₂),
      by rw [update_frame_setLocal]; rfl⟩

/-- **row** meets its specification. -/
theorem row_spec {p : ℕ} (hP : P[p]? = some (rowBody pRound))
    (hRound : RoundSpec lim P pRound T r) : RowSpec lim P p T r := by
  intro a f β μ hmem hβ d H
  refine .of_body hP ?_
  have hword := H.down.1
  -- sum := 0
  refine Ends.setToThen 0 ?_ (hT := by simp [tRow])
  -- for β' < Λ
  refine Ends.next _ (Ends.for (RowInv μ a f β) a.Λ (2 * tRound T a.n a.V a.m a.np f + 36)
    ?start ?round ?done ?bound (hT := le_rfl)) (by simp [tRow]; ring_nf; omega)
  case start =>
    -- The last local has not been written yet and is 0.
    exact ⟨0, 0, μ, ⟨le_rfl, by simp, by simp⟩, .refl,
      by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl⟩
  case round => exact fun i σ hi _ hσ => rowRound_ends hRound hmem hβ H hi hσ
  case done =>
    rintro _ - ⟨acc, x, μ', hsum, kept, rfl⟩
    -- return the sum
    exact Ends.setTo acc
      ⟨by simpa using hsum.nonneg, by simpa using hsum.le, by simpa using hsum.pos_iff, kept⟩
      (hT := by simp [tRow]; ring_nf; omega)
  case bound =>
    rintro i _ - - ⟨acc, x, μ', -, -, rfl⟩
    simp

end row

/-! ## grid -/

section grid

variable {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need} {a : FrontArgs} {d f pRow : ℕ} {μ : ℕ → ℤ}

/-- Some splitting (β, β', v) of row β gives a yes-instance. -/
abbrev FrontArgs.RowYes (a : FrontArgs) (f β : ℕ) : Prop := ∃ β' < a.Λ, ∃ v, a.Yes f β β' v

/-- The state before round i of the loop of grid: the locals are the arguments, the answer so far,
i, and the sum of the last row; the answer tells whether one of the rows below i had a positive sum;
and below the free pointer only the 3n cells from A have changed. -/
def GridInv (μ : ℕ → ℤ) (a : FrontArgs) (f i : ℕ) (σ : State) : Prop :=
  ∃ (x : ℤ) (μ' : ℕ → ℤ), KeptBut μ μ' a.fr a.A (3 * a.n) ∧
    σ = ⟨frame (a.vals f ++ [flag (∃ β < i, a.RowYes f β), (i : ℤ), x]), μ'⟩

/-- **A round of grid** asks for the sum of row i and sets the answer to 1 if it is positive. -/
theorem gridRound_ends (hRow : RowSpec lim P pRow T r) (hmem : FrontMem μ a)
    (H : GridPre lim r a f 2 d) {i : ℕ} (hi : i < a.Λ) {σ : State} (hσ : GridInv μ a f i σ) :
    Ends lim P d (gridRound pRow) σ (tRow T a.n a.V a.m a.np f a.Λ + 18) fun σ' =>
      σ'.loc Grid.Beta = i ∧ GridInv μ a f (i + 1)
        { σ' with loc := Function.update σ'.loc Grid.Beta ((i : ℤ) + 1) } := by
  obtain ⟨x, μ', kept, rfl⟩ := hσ
  obtain ⟨hword, hd, H'⟩ := H.down
  -- sum := row(β, nd, val, bt, Λ, A, n, f, cx, fr)
  light_call (hRow a f i μ' (hmem.keptBut kept) hi (d + 1) H') with sum μ₁ ⟨-, -, hpos, kept₁⟩
  -- if 0 < sum then answer := 1
  refine Ends.iteLast (fun hyes => ?_) (fun hno => ?_)
  · have hrow := hpos.1 (by simpa using hyes)
    exact Ends.setTo 1 ⟨by simp, sum, μ₁, kept.trans kept₁, by
      rw [update_frame_setLocal, flag_of (Nat.exists_lt_succ_right.2 (Or.inr hrow))]; rfl⟩
  · have hrow : ¬ a.RowYes f i := fun h => hno (by simpa using hpos.2 h)
    refine Ends.skip ⟨by simp, sum, μ₁, kept.trans kept₁, ?_⟩
    rw [update_frame_setLocal, flag_congr (Nat.exists_lt_succ_right.trans (or_iff_left hrow))]
    rfl

/-- **grid** meets its specification. -/
theorem grid_spec {p : ℕ} (hP : P[p]? = some (gridBody pRow)) (hRow : RowSpec lim P pRow T r) :
    GridSpec lim P p T r := by
  intro a f μ hmem d H
  refine .of_body hP ?_
  have hword := H.down.1
  -- answer := 0
  refine Ends.setToThen 0 ?_ (hT := by simp [tGrid])
  -- for β < Λ
  refine Ends.next _ (Ends.for (GridInv μ a f) a.Λ (tRow T a.n a.V a.m a.np f a.Λ + 18)
    ?start ?round ?done ?bound (hT := le_rfl)) (by simp [tGrid]; ring_nf; omega)
  case start =>
    exact ⟨0, μ, .refl, by
      rw [update_frame_setLocal, ← frame_append_zeros _ 1, flag_of_not (by simp)]; rfl⟩
  case round => exact fun i σ hi _ hσ => gridRound_ends hRow hmem H hi hσ
  case done =>
    rintro _ - ⟨x, μ', kept, rfl⟩
    -- return the answer
    exact Ends.setTo (flag (∃ β < a.Λ, a.RowYes f β)) ⟨rfl, kept⟩
      (hT := by simp [tGrid]; ring_nf; omega)
  case bound =>
    rintro i _ - - ⟨x, μ', -, rfl⟩
    simp

end grid

end Light.Sec3.ChanHe

end
end

section

/-!
# 3SUM from Convolution-3SUM: the memory map of core; specifications of params, prep, core

Theorem 21(a), after [CH20, Theorem 5.1].  core decides 3SUM with a solver
of Convolution-3SUM.  It first calls params, which computes the three parameters of the reduction,
and prep, which fills the arrays that the rest of core works on.  The arrays stand one after the
other from a base address `b`.  This file fixes their layout (`Map`) and the specifications of
params, prep and core.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

/-! ## The memory map -/

/-- The addresses of the arrays of core, for the base address `b`, `n` numbers, `Λ` binary digits
and primes up to `m`. -/
structure Map : Type where
  /-- The base address. -/
  b : ℕ
  /-- The number of integers of the input. -/
  n : ℕ
  /-- The number of binary digits of a label. -/
  Λ : ℕ
  /-- The bound on the primes. -/
  m : ℕ

namespace Map
variable (a : Map)
/-- The block of parameters of the recursive procedure, 6 cells. -/
def cx : ℕ := a.b
/-- The primes, `m` cells. -/
def pr : ℕ := a.b + 6
/-- The count table, `m²` cells. -/
def cnt : ℕ := a.pr + a.m
/-- The sorted copy of the input, `n` cells. -/
def srt : ℕ := a.cnt + a.m * a.m
/-- The distinct values, `n` cells. -/
def val : ℕ := a.srt + a.n
/-- How often they occur, `n` cells. -/
def mul : ℕ := a.val + a.n
/-- The binary digits of the labels, `n Λ` cells. -/
def bt : ℕ := a.mul + a.n
/-- The three sets of a splitting, `3n` cells. -/
def A : ℕ := a.bt + a.n * a.Λ
/-- The doubles of the repeated values, `n` cells. -/
def tw : ℕ := a.A + 3 * a.n
/-- One cell that holds 0: the set {0}. -/
def one : ℕ := a.tw + a.n
/-- The free pointer behind the arrays. -/
def top : ℕ := a.one + 1

/-- The arrays stand one after the other: each address is the one before plus the length of the
array that stands there.  A proof begins with `have hmap := a.layout`, which states the whole
map. -/
theorem layout : a.cx = a.b ∧ a.pr = a.cx + 6 ∧ a.cnt = a.pr + a.m ∧ a.srt = a.cnt + a.m * a.m ∧
    a.val = a.srt + a.n ∧ a.mul = a.val + a.n ∧ a.bt = a.mul + a.n ∧ a.A = a.bt + a.n * a.Λ ∧
    a.tw = a.A + 3 * a.n ∧ a.one = a.tw + a.n ∧ a.top = a.one + 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Map

/-! ## params -/

/-- params(n, V, out) writes `Lam V`, `mPar n V` and `fuel n` to the three cells from `out`. -/
def ParamsSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d n V out : ℕ) (μ : ℕ → ℤ), out + 3 ≤ lim.space → (lim.space : ℤ) ≤ lim.word →
    ((8 * (mPar n V + 1) ^ 2 + 8 * V + 4 * n + 64 : ℕ) : ℤ) ≤ lim.word → d + 1 ≤ lim.depth →
    Meets lim P p d [n, V, out] μ (tParams n V) fun _ μ' =>
      Seg μ' out [(Lam V : ℤ), mPar n V, fuel n] ∧ SameOutside μ μ' out 3

/-! ## prep -/

/-- What prep needs: the size of a word, the number of cells behind the arrays (the sieve's table
and the scratch space of sorting stand there), and the depth of calls. -/
def prepNeed (n V Λ m : ℕ) : Need :=
  ⟨8 * (m + 1) ^ 2 + 8 * V + 4 * n + 64, m + n + Λ + 4, Nat.log 2 n + 3⟩

/-- What prep assumes about its arguments: the input `X` has `n` numbers of absolute value at most
`V` and stands below the base; `Λ` is the number of binary digits for `V`; and the limits allow for
what prep needs behind the arrays. -/
structure Prep.Ctx (lim : Limits) (d : ℕ) (a : Map) (V x : ℕ) (X : List ℤ) : Prop where
  /-- The input has `n` numbers. -/
  len : X.length = a.n
  /-- They have absolute value at most `V`. -/
  bounded : AbsLe X V
  /-- The input stands below the base. -/
  below : x + a.n ≤ a.b
  /-- `V` is not 0. -/
  bound_pos : 1 ≤ V
  /-- `Λ` is the number of binary digits for `V`. -/
  digits : a.Λ = Lam V
  /-- The limits allow for what prep needs. -/
  ok : (prepNeed a.n V a.Λ a.m).Ok lim a.top d

/-- What the routines that run through the splittings are given, for the arrays of a map and the
distinct values `D`. -/
@[simp] def Map.front (a : Map) (V : ℕ) (D : List ℤ) : FrontArgs where
  fr := a.top
  n := a.n
  V := V
  m := a.m
  np := #(Nat.primesLE a.m)
  pr := a.pr
  cnt := a.cnt
  Λ := a.Λ
  nd := D.length
  val := a.val
  bt := a.bt
  A := a.A
  cx := a.cx
  D := D

/-- prep(n, V, Λ, m, x, b): the input `X` stands at `x`.  Fills the arrays of the map `a` with base
`b`: the primes, zeros in the count table, the distinct values `D` and how often they occur, the
binary digits of their labels, the block of parameters, and 0 in the cell `one`.  Returns the number
of distinct values. -/
def PrepSpec (lim : Limits) (P : Program) (p : ℕ) : Prop :=
  ∀ (d : ℕ) (a : Map) (V x : ℕ) (X : List ℤ) (μ : ℕ → ℤ), Prep.Ctx lim d a V x X → Seg μ x X →
    Meets lim P p d [a.n, V, a.Λ, a.m, x, a.b] μ (tPrep a.n a.Λ a.m) fun res μ' =>
      (∃ D C : List ℤ, res = (D.length : ℤ) ∧ Values a.n X D C ∧ Seg μ' a.mul C ∧ μ' a.one = 0 ∧
        FrontMem μ' (a.front V D)) ∧
      Kept μ μ' a.b

/-! ## core -/

/-- core(n, V, x, b), with `V = 2U`: the input `X`, `n` numbers of absolute value at most `U`,
stands at `x`, below the free pointer `b`.  Returns 1 if three of the numbers, at different
positions, sum to 0, and 0 if not.  `T` and `r` are the time and the need of the Convolution-3SUM
solver. -/
def CoreSpec (lim : Limits) (P : Program) (p : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need) : Prop :=
  ∀ (d n U x b : ℕ) (X : List ℤ) (μ : ℕ → ℤ), X.length = n → AbsLe X U → Seg μ x X → x + n ≤ b →
    1 ≤ n → 1 ≤ U → (coreNeed r n (2 * U)).Ok lim b d →
    Meets lim P p d [n, ((2 * U : ℕ) : ℤ), x, b] μ (coreTime T n (2 * U)) fun res μ' =>
      res = flag (ThreeSum (vecOf n X)) ∧ Kept μ μ' b

end Light.Sec3.ChanHe

end
end

section

/-!
# The host of the reduction from 3SUM to Convolution-3SUM

Theorem 21(a), after [CH20, Theorem 5.1]: 3SUM on n numbers reduces to
instances of Convolution-3SUM.  This file holds the outermost procedure of the reduction.

s3(n, U, x, fr), with a parameter κ that is fixed with the program: the host replaces the bound U by
U' = max U (n^κ) and calls core(n, 2U', x, fr) (`CoreSpec`).  So on all inputs with U ≤ n^κ the
solver of Convolution-3SUM is asked for instances of one and the same length and bound (`chTime`).
The power n^κ is computed by κ multiplications; the text of the program has one assignment for each
of them (`hostPow_ends`).  `hostCall_ends` is the call of core, and `host_spec` the whole.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Host

/-- The number n of numbers, and at the end the answer. -/
abbrev Num : ℕ := 0
/-- The bound U. -/
abbrev Bound : ℕ := 1
/-- The address of the numbers. -/
abbrev Addr : ℕ := 2
/-- The free pointer. -/
abbrev Free : ℕ := 3
/-- n^κ, and then max U (n^κ). -/
abbrev Power : ℕ := 4

end Host

open Host

/-- κ multiplications of Power by n. -/
def hostPow : ℕ → Stmt
  | 0 => .skip
  | κ + 1 => .set Power (v Power *' v Num) ;; hostPow κ

/-- s3(n, U, x, fr): Power := max U (n^κ), and then the answer of the procedure number pCore (core)
on (n, 2 Power, x, fr). -/
def hostBody (κ pCore : ℕ) : Stmt :=
  .set Power (k 1) ;;
  hostPow κ ;;
  .ite (v Power <' v Bound) (.set Power (v Bound)) .skip ;;
  .call pCore [v Num, v Power +' v Power, v Addr, v Free] Num

/-- **The κ multiplications** take n^j to n^(j + κ), if all these powers fit in a word. -/
theorem hostPow_ends {n B : ℕ} {U a fr : ℤ} {μ : ℕ → ℤ} (hB : (B : ℤ) ≤ lim.word) (κ : ℕ) :
    ∀ j : ℕ, (∀ i ≤ j + κ, n ^ i ≤ B) →
      Ends lim P d (hostPow κ) ⟨frame [n, U, a, fr, (n ^ j : ℕ)], μ⟩ (4 * κ) fun σ' =>
        σ' = ⟨frame [n, U, a, fr, (n ^ (j + κ) : ℕ)], μ⟩ := by
  induction κ with
  | zero => exact fun j _ => Ends.skip rfl
  | succ κ ih =>
    intro j hb
    have hfits : (n : ℤ) ^ j * n ≤ lim.word :=
      le_trans (by exact_mod_cast hb (j + 1) (by omega)) hB
    have hpos : 0 ≤ (n : ℤ) ^ j * n := by positivity
    unfold hostPow
    -- Power := Power * Num
    light_set (n ^ (j + 1) : ℕ) using pow_succ
    rw [show j + (κ + 1) = j + 1 + κ by omega]
    exact (ih (j + 1) fun i hi => hb i (by omega)).mono (by simp; omega) fun _ h => h

/-- **The call of core**, with max U (n^κ) in Power. -/
theorem hostCall_ends {κ pCore : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
    (hC : CoreSpec lim P pCore T r) {x : VecInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr)
    (hok : (chNeed κ r x.N x.U).Ok lim fr d) :
    Ends lim P d (.call pCore [v Num, v Power +' v Power, v Addr, v Free] Num)
      ⟨frame [(x.N : ℤ), x.U, x.a, fr, (max x.U (x.N ^ κ) : ℕ)], μ⟩
      (8 + coreTime T x.N (2 * max x.U (x.N ^ κ))) fun σ' =>
        σ'.loc 0 = flag (ThreeSum (vecOf x.N x.X)) ∧ Kept μ σ'.mem fr := by
  have hword := hok.word
  have hdepth := hok.depth
  simp only [chNeed] at hword hdepth
  have hU := hpre.U_pos
  have hUle : x.U ≤ max x.U (x.N ^ κ) := le_max_left _ _
  have hle : max x.U (x.N ^ κ) ≤ x.N ^ κ + x.U := max_le (by omega) (by omega)
  have hcells : fr + (coreNeed r x.N (2 * max x.U (x.N ^ κ))).cells ≤ lim.space := hok.cells
  generalize max x.U (x.N ^ κ) = U' at *
  have hentries : AbsLe x.X U' := fun y hy => (hpre.le y hy).trans (by exact_mod_cast hUle)
  have hneed : (coreNeed r x.N (2 * U')).Ok lim fr (d + 1) :=
    { word := le_trans (by exact_mod_cast (by omega)) hword
      cells := hcells
      space := hok.space
      depth := by omega }
  -- Num := pCore(Num, Power + Power, Addr, Free)
  exact Ends.callTo (hC (d + 1) x.N U' x.a fr x.X μ hpre.len hentries hpre.seg hpre.below
    hpre.N_pos (hU.trans hUle) hneed) (fun res μ' h => h)

/-- **The host**: from the specification of core to what the task 3SUM asks. -/
theorem host_spec {κ pCore : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
    (hC : CoreSpec lim P pCore T r) {x : VecInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr)
    (hok : (chNeed κ r x.N x.U).Ok lim fr d) :
    Ends lim P d (hostBody κ pCore) ⟨frame [(x.N : ℤ), x.U, x.a, fr], μ⟩ (chTime κ T x.N x.U)
      fun σ' => σ'.loc 0 = flag (ThreeSum (vecOf x.N x.X)) ∧ Kept μ σ'.mem fr := by
  have hword := hok.word
  simp only [chNeed] at hword
  have hpow : 1 ≤ x.N ^ κ := Nat.one_le_pow _ _ hpre.N_pos
  have hB : ((x.N ^ κ : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega)) hword
  have hcall := hostCall_ends hC hpre hok
  unfold hostBody chTime
  -- Power := 1
  light_set (x.N ^ 0 : ℕ)
  -- the κ multiplications
  light_piece (hostPow_ends hB κ 0 fun i hi =>
    Nat.pow_le_pow_right hpre.N_pos (by omega)) with _ rfl
  rw [Nat.zero_add]
  -- if Power < Bound then Power := Bound
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_)
  · have hc' : x.N ^ κ < x.U := by exact_mod_cast (show ((x.N ^ κ : ℕ) : ℤ) < x.U from hc)
    rw [max_eq_left hc'.le] at hcall ⊢
    -- Power := Bound, and the call
    light_set x.U
    exact hcall.mono (by light_time) fun _ h => h
  · have hc' : ¬ x.N ^ κ < x.U := fun h => hc (show ((x.N ^ κ : ℕ) : ℤ) < x.U by exact_mod_cast h)
    rw [max_eq_right (not_lt.1 hc')] at hcall ⊢
    -- skip, and the call
    exact Ends.next _ (Ends.skip (T := 0) (hcall.mono (by light_time) fun _ h => h))

end Light.Sec3.ChanHe

end
end

section

/-!
# The parameters of the reduction from 3SUM to Convolution-3SUM

Theorem 21(a), after [CH20, Theorem 5.1].  params(n, V, out) computes the
three parameters of the reduction for n numbers of absolute value at most V: the number Λ =
⌊log₂(2V)⌋ + 1 of binary digits (`ChanHe.Lam`), the bound m on the primes (`ChanHe.mPar`), and the
number of levels of the recursion tree (`ChanHe.fuel`).  The program follows the definitions of the
three numbers line by line, so the proof (`params_spec`) only has to check that each intermediate
value fits in a word: each is at most a small multiple of V, of m or of n + 2 (first section).
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe Finset

variable {lim : Limits} {P : Program}

/-! ## The sizes of the intermediate values -/

private theorem five_mul_Lam_le_wPar (n V : ℕ) : 5 * Lam V ≤ wPar n V :=
  Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

private theorem wPar_succ_le_mPar (n V : ℕ) : wPar n V + 1 ≤ mPar n V :=
  Nat.le_mul_of_pos_right _ (by omega)

private theorem log_wPar_le_mPar (n V : ℕ) : 2 * Nat.log 2 (wPar n V + 1) + 4 ≤ mPar n V :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private theorem height_le (n : ℕ) : height n ≤ Nat.log 2 n + 2 :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-! ## The program -/

namespace Params

/-- The locals of params.  The arguments: the number n of integers, the bound V on their absolute
values, and the address of the three cells for the results.  Then, in the order in which they are
computed: ⌊log₂(2V)⌋; Λ; ⌊√n⌋; w + 1 with w = 5Λ(⌊√n⌋ + 1); ⌊log₂(w + 1)⌋; m; ⌊log₂ n⌋;
⌈log₂(⌊log₂ n⌋ + 2)⌉; the number of levels. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Bound : ℕ := 1
@[inherit_doc Len] abbrev Out : ℕ := 2
@[inherit_doc Len] abbrev LogBound : ℕ := 3
@[inherit_doc Len] abbrev Digits : ℕ := 4
@[inherit_doc Len] abbrev Root : ℕ := 5
@[inherit_doc Len] abbrev Want : ℕ := 6
@[inherit_doc Len] abbrev LogWant : ℕ := 7
@[inherit_doc Len] abbrev PrimeBound : ℕ := 8
@[inherit_doc Len] abbrev LogLen : ℕ := 9
@[inherit_doc Len] abbrev Height : ℕ := 10
@[inherit_doc Len] abbrev Levels : ℕ := 11

end Params

open Params in
/-- params(n, V, out), over the procedures pLog2, pClog2 (logarithms, rounded down and up) and pSqrt
(the integer square root): writes Λ, m and the number of levels to the three cells from out. -/
def paramsBody (pLog2 pClog2 pSqrt : ℕ) : Stmt :=
  .call pLog2 [v Bound +' v Bound] LogBound ;;
  .set Digits (v LogBound +' k 1) ;;
  .call pSqrt [v Len] Root ;;
  .set Want (k 5 *' v Digits *' (v Root +' k 1) +' k 1) ;;
  .call pLog2 [v Want] LogWant ;;
  .set PrimeBound (v Want *' (k 2 *' v LogWant +' k 4)) ;;
  .call pLog2 [v Len] LogLen ;;
  .call pClog2 [v LogLen +' k 2] Height ;;
  .set Levels (k 3 *' v Height -' k 2) ;;
  .store (v Out) (v Digits) ;;
  .store (v Out +' k 1) (v PrimeBound) ;;
  .store (v Out +' k 2) (v Levels)

/-- **params** meets its specification. -/
theorem params_spec {p pLog2 pClog2 pSqrt : ℕ} (hP : P[p]? = some (paramsBody pLog2 pClog2 pSqrt))
    (hL : Log2Spec lim P pLog2) (hC : Clog2Spec lim P pClog2) (hS : P[pSqrt]? = some sqrtBody) :
    ParamsSpec lim P p := by
  intro d n V out μ hout hw hword hdep
  refine Meets.of_body hP ?_
  -- the definitions of the three parameters, in the integers
  have eΛ : (Lam V : ℤ) = Nat.log 2 (2 * V) + 1 := by simp [Lam]
  have ew : 5 * (Lam V : ℤ) * ((Nat.sqrt n : ℤ) + 1) = wPar n V := by simp [wPar]
  have em : ((wPar n V : ℤ) + 1) * (2 * (Nat.log 2 (wPar n V + 1) : ℤ) + 4) = mPar n V := by
    simp [mPar]
  have eh : height n = Nat.clog 2 (Nat.log 2 n + 2) := rfl
  have ef : 3 * (height n : ℤ) - 2 = fuel n := by have := height_pos n; simp only [fuel]; omega
  -- each intermediate value is at most a small multiple of `V`, of `m` or of `n + 2`
  have := five_mul_Lam_le_wPar n V
  have := wPar_succ_le_mPar n V
  have := log_wPar_le_mPar n V
  have := height_le n
  have := Nat.sqrt_le_self n
  have := Nat.log_le_self 2 n
  have : mPar n V + 1 ≤ (mPar n V + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hword' : ((8 * (mPar n V + 1) + 8 * V + 4 * n + 64 : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast (by omega)) hword
  push_cast at hword'
  unfold tParams paramsBody
  -- LogBound := log2(Bound + Bound)
  light_call (hL (d + 1) (2 * V) μ (by push_cast; omega)) with _ μ ⟨rfl, rfl⟩
  -- Digits := LogBound + 1
  light_set (Lam V)
  -- Root := sqrt(Len)
  light_call (sqrt_meets (K := n) hS μ (by push_cast; omega)) with _ μ ⟨rfl, rfl⟩
  -- Want := 5 * Digits * (Root + 1) + 1
  light_set (wPar n V + 1 : ℕ) using ew
  -- LogWant := log2(Want)
  light_call (hL (d + 1) (wPar n V + 1) μ (by push_cast; omega)) with _ μ ⟨rfl, rfl⟩
  -- PrimeBound := Want * (2 * LogWant + 4)
  light_set (mPar n V) using em
  -- LogLen := log2(Len)
  light_call (hL (d + 1) n μ (by omega)) with _ μ ⟨rfl, rfl⟩
  -- Height := clog2(LogLen + 2)
  light_call (hC (d + 1) (Nat.log 2 n + 2) μ (by push_cast; omega)) with _ μ ⟨rfl, rfl⟩
  -- Levels := 3 * Height - 2
  light_set (fuel n)
  -- mem[Out] := Digits ; mem[Out + 1] := PrimeBound ; mem[Out + 2] := Levels
  light_store out (Lam V)
  light_store (out + 1) (mPar n V)
  light_store (out + 2) (fuel n)
  refine ⟨?_, ?_⟩
  · simp [seg_cons]
  · intro c hc
    simp [show c ≠ out by omega, show c ≠ out + 1 by omega, show c ≠ out + 2 by omega]

end Light.Sec3.ChanHe

end
end

section

/-!
# 3SUM from Convolution-3SUM: filling the arrays of the host

Theorem 21(a), after [CH20, Theorem 5.1].  prep(n, V, Λ, m, x, b) fills
those arrays of the memory map `Map` with base b that do not depend on a splitting; the cells for
the three sets and for the doubles are left as they are.  It has five parts.

* prepAddr computes the addresses of the arrays (`prepAddr_runs`).
* prepTables writes the primes up to m and zeros into the count table (`prepTables_ends`).
* prepSorted writes a sorted copy of the input (`prepSorted_ends`).
* prepValues writes the distinct values, how often each occurs, and the binary digits of the labels
  of the values (`prepValues_ends`).
* prepTail writes the block of parameters of the recursive procedure and the cell that holds 0, and
  returns the number of distinct values (`prepTail_ends`).

The sieve and sorting use cells behind the arrays as scratch space.  The arrays are filled in the
order of their addresses, and a part changes no cell below the first array that it fills, except
that prepTail writes the block of parameters at the base.  So what an earlier part has written is
still there at the end (`PrepValues.frontMem`), and the arrays lie as the loop over the splittings
wants them (`FrontMem.of_map`).  `prepBody_ends` puts the five parts together, and `prep_spec` is
the specification.
-/

@[expose] public section

namespace Light.Sec3.ChanHe

open ThreeSumApsp ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The program -/

namespace Prep

/-- The locals of prep.  The arguments: n, V, Λ, m, x and the base b.  Then the address of the
primes, the number m², the addresses of the count table, the sorted copy, the values, their
multiplicities, the table of digits, the three sets, the doubles and the cell that holds 0, and the
free pointer behind the arrays.  Then the number of primes, a local for results that are not read,
and the number of distinct values. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Bound : ℕ := 1
@[inherit_doc Len] abbrev Digits : ℕ := 2
@[inherit_doc Len] abbrev PrimeBound : ℕ := 3
@[inherit_doc Len] abbrev Src : ℕ := 4
@[inherit_doc Len] abbrev Base : ℕ := 5
@[inherit_doc Len] abbrev Primes : ℕ := 6
@[inherit_doc Len] abbrev Square : ℕ := 7
@[inherit_doc Len] abbrev Count : ℕ := 8
@[inherit_doc Len] abbrev Sorted : ℕ := 9
@[inherit_doc Len] abbrev Val : ℕ := 10
@[inherit_doc Len] abbrev Mul : ℕ := 11
@[inherit_doc Len] abbrev Table : ℕ := 12
@[inherit_doc Len] abbrev Sets : ℕ := 13
@[inherit_doc Len] abbrev Doubles : ℕ := 14
@[inherit_doc Len] abbrev Zero : ℕ := 15
@[inherit_doc Len] abbrev Top : ℕ := 16
@[inherit_doc Len] abbrev NumPrimes : ℕ := 17
@[inherit_doc Len] abbrev Unread : ℕ := 18
@[inherit_doc Len] abbrev NumValues : ℕ := 19

end Prep

open Prep in
/-- The addresses of the arrays. -/
def prepAddr : Stmt :=
  .set Primes (v Base +' k 6) ;;
  .set Square (v PrimeBound *' v PrimeBound) ;;
  .set Count (v Primes +' v PrimeBound) ;;
  .set Sorted (v Count +' v Square) ;;
  .set Val (v Sorted +' v Len) ;;
  .set Mul (v Val +' v Len) ;;
  .set Table (v Mul +' v Len) ;;
  .set Sets (v Table +' v Len *' v Digits) ;;
  .set Doubles (v Sets +' k 3 *' v Len) ;;
  .set Zero (v Doubles +' v Len) ;;
  .set Top (v Zero +' k 1)

open Prep in
/-- The primes, and zeros in the count table. -/
def prepTables (pPrimes pFill : ℕ) : Stmt :=
  .call pPrimes [v PrimeBound, v Primes, v Top] NumPrimes ;;
  .call pFill [v Count, v Square, k 0] Unread

open Prep in
/-- The sorted copy of the input. -/
def prepSorted (pCopy pSort : ℕ) : Stmt :=
  .call pCopy [v Src, v Sorted, v Len] Unread ;;
  .call pSort [v Len, v Sorted, v Top] Unread

open Prep in
/-- The distinct values with their multiplicities, and the binary digits of their labels. -/
def prepValues (pDistinct pBits : ℕ) : Stmt :=
  .call pDistinct [v Len, v Sorted, v Val, v Mul] NumValues ;;
  .call pBits [v NumValues, v Val, v Bound, v Digits, v Table, v Top] Unread

open Prep in
/-- The block of parameters, the cell that holds 0, and the result. -/
def prepTail : Stmt :=
  .store (v Base) (v Bound) ;;
  .store (v Base +' k 1) (v PrimeBound) ;;
  .store (v Base +' k 2) (v Digits) ;;
  .store (v Base +' k 3) (v NumPrimes) ;;
  .store (v Base +' k 4) (v Primes) ;;
  .store (v Base +' k 5) (v Count) ;;
  .store (v Zero) (k 0) ;;
  .set Len (v NumValues)

/-- prep(n, V, Λ, m, x, b), over the procedures pPrimes, pFill, pCopy, pSort, pDistinct, pBits. -/
def prepBody (pPrimes pFill pCopy pSort pDistinct pBits : ℕ) : Stmt :=
  prepAddr ;;
  prepTables pPrimes pFill ;;
  prepSorted pCopy pSort ;;
  prepValues pDistinct pBits ;;
  prepTail

/-- The arguments of prep and the addresses that prepAddr computes, as the list of the locals. -/
abbrev prepFrame (a : Map) (V x : ℕ) : List ℤ :=
  [a.n, V, a.Λ, a.m, x, a.b, a.pr, ((a.m * a.m : ℕ) : ℤ), a.cnt, a.srt, a.val, a.mul, a.bt, a.A,
    a.tw, a.one, a.top]

/-! ## The five parts -/

/-- prepAddr computes the addresses. -/
theorem prepAddr_runs (a : Map) (V x : ℕ) (μ : ℕ → ℤ) (htop : (a.top : ℤ) ≤ lim.word)
    (hword : (6 : ℤ) ≤ lim.word) :
    prepAddr.Runs lim ⟨frame [a.n, V, a.Λ, a.m, x, a.b], μ⟩ (· = ⟨frame (prepFrame a V x), μ⟩) := by
  have hmap := a.layout
  have : (0 : ℤ) ≤ (a.m : ℤ) * a.m := by positivity
  have : (0 : ℤ) ≤ (a.n : ℤ) * a.Λ := by positivity
  exact ⟨by light_side [prepAddr],
    by simp [prepAddr, update_frame_setLocal, prepFrame, Map.top, Map.one, Map.tw, Map.A, Map.bt,
      Map.mul, Map.val, Map.srt, Map.cnt, Map.pr]⟩

/-- What prep may use covers what the sieve needs. -/
private theorem ok_primes {n V Λ m fr : ℕ} (h : (prepNeed n V Λ m).Ok lim fr d) :
    (primesNeed m).Ok lim fr (d + 1) := by
  have : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  refine h.mono ?_ ?_ ?_ <;> simp only [primesNeed, prepNeed] <;> omega

/-- What prep may use covers what sorting needs. -/
private theorem ok_sort {n V Λ m fr : ℕ} (h : (prepNeed n V Λ m).Ok lim fr d) :
    (sortNeed n V).Ok lim fr (d + 1) := by
  refine h.mono ?_ ?_ ?_ <;> simp only [sortNeed, prepNeed] <;> omega

/-- prepTables writes the primes and the zeros, and changes no other cell below the free pointer
behind the arrays. -/
theorem prepTables_ends {pPrimes pFill : ℕ} (hPr : PrimesSpec lim P pPrimes)
    (hFi : P[pFill]? = some fillBody) (a : Map) {V x : ℕ} {μ : ℕ → ℤ}
    (hok : (prepNeed a.n V a.Λ a.m).Ok lim a.top d) :
    Ends lim P d (prepTables pPrimes pFill) ⟨frame (prepFrame a V x), μ⟩
      (10 + tPrimes a.m + (13 * (a.m * a.m) + 6)) fun σ' => ∃ (μ' : ℕ → ℤ) (r : ℤ),
        σ' = ⟨frame (prepFrame a V x ++ [(#(Nat.primesLE a.m) : ℤ), r]), μ'⟩ ∧
        PrimesAt μ' a.pr #(Nat.primesLE a.m) a.m ∧ ZeroAt μ' a.cnt (a.m * a.m) ∧
        SameOn (fun c => c < a.top ∧ Outside a.pr (a.m + a.m * a.m) c) μ μ' := by
  have hmap := a.layout
  have hw := hok.space
  have hcells := hok.cells
  have hword := hok.word
  have hdepth := hok.depth
  simp only [prepNeed] at hcells hword hdepth
  push_cast at hword
  have hnp := Nat.card_primesLE_le a.m
  unfold prepTables
  -- NumPrimes := primes(PrimeBound, Primes, Top)
  light_call (hPr (d + 1) a.top a.m a.pr μ (by omega) (ok_primes hok))
    with _ μ₁ ⟨rfl, hprimes, hkept₁⟩
  -- Unread := fill(Count, Square, 0)
  refine Ends.callTo
    (fill_meets (μ := μ₁) (dst := a.cnt) (n := a.m * a.m) (x := 0) hFi hw (by omega)) ?_
  rintro r μ₂ ⟨hzero, hkept₂⟩
  refine ⟨μ₂, r, rfl,
    ⟨rfl, hprimes.of_sameOutside hkept₂ (.inl (by rw [List.length_map, length_sort]; omega))⟩,
    fun i hi => ?_, hkept₁.then hkept₂ fun c hc => ⟨⟨hc.1, by omega⟩, by omega⟩⟩
  rw [hzero i (by simpa using hi)]
  simp

/-- prepSorted writes a sorted copy of the input, and changes no cell below it. -/
theorem prepSorted_ends {pCopy pSort : ℕ} (hCo : P[pCopy]? = some copyBody)
    (hSo : SortSpec lim P pSort) {a : Map} {V x : ℕ} {X : List ℤ} (C : Prep.Ctx lim d a V x X)
    {μ : ℕ → ℤ} (hseg : Seg μ x X) (np r : ℤ) :
    Ends lim P d (prepSorted pCopy pSort) ⟨frame (prepFrame a V x ++ [np, r]), μ⟩
      (10 + (16 * a.n + 6) + tSort a.n) fun σ' => ∃ (μ' : ℕ → ℤ) (r' : ℤ) (Ls : List ℤ),
        σ' = ⟨frame (prepFrame a V x ++ [np, r']), μ'⟩ ∧ Seg μ' a.srt Ls ∧ Ls.Perm X ∧
        Ls.Pairwise (· ≤ ·) ∧ SameOn (· < a.srt) μ μ' := by
  have hmap := a.layout
  have hlen := C.len
  have hbelow := C.below
  have hw := C.ok.space
  have hcells := C.ok.cells
  have hdepth := C.ok.depth
  simp only [prepNeed] at hcells hdepth
  have htime : tSort X.length = tSort a.n := by rw [hlen]
  unfold prepSorted
  -- Unread := copy(Src, Sorted, Len)
  have hroom : a.srt + X.length ≤ lim.space := by omega
  light_call (copy_meets (μ := μ) (src := x) (dst := a.srt) (n := X.length) hCo hw
    (by omega) hroom (.inl (by omega))) with _ μ₁ ⟨hcells₁, hkept₁⟩
  have hcopy : Seg μ₁ a.srt X := fun i hi => (hcells₁ i hi).trans (hseg i hi)
  -- Unread := sort(Len, Sorted, Top)
  light_call (hSo (d + 1) a.top a.srt V X μ₁ hcopy C.bounded (by omega) (hlen ▸ ok_sort C.ok))
    with r' μ₂ ⟨⟨Ls, hLs, hperm, hsorted⟩, hkept₂⟩
  exact ⟨μ₂, r', Ls, rfl, hLs, hperm, hsorted,
    hkept₁.then hkept₂ fun c hc => ⟨by omega, by omega, by omega⟩⟩

/-- The labels for V have `Lam V` binary digits. -/
private theorem two_mul_lt_two_pow_Lam (V : ℕ) : 2 * V < 2 ^ Lam V :=
  Nat.lt_pow_succ_log_self (by norm_num) _

/-- `2 ^ Lam V` is at most twice as large as it has to be. -/
private theorem two_pow_Lam_le {V : ℕ} (hV : 1 ≤ V) : 2 ^ Lam V ≤ 4 * V + 4 := by
  have := Nat.pow_log_le_self 2 (x := 2 * V) (by omega)
  rw [Lam, pow_succ]
  omega

/-- The time of bits grows with the number of elements. -/
private theorem tBits_mono {len len' : ℕ} (h : len ≤ len') (Λ : ℕ) : tBits len Λ ≤ tBits len' Λ :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _) _

/-- What distinct assumes holds when the three regions stand one after the other. -/
private theorem Distinct.Ctx.of_consecutive {μ : ℕ → ℤ} {s val mul : ℕ} {L : List ℤ}
    (hsorted : L.Pairwise (· ≤ ·)) (hseg : Seg μ s L) (hval : s + L.length ≤ val)
    (hmul : val + L.length ≤ mul) (hspace : mul + L.length ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (2 * L.length + 8 : ℤ) ≤ lim.word) :
    Distinct.Ctx lim μ s val mul L where
  sorted := hsorted
  seg := hseg
  apartVal := .inl hval
  apartMul := .inl (by omega)
  apart := .inl hmul
  spaceSrc := by omega
  spaceVal := by omega
  spaceMul := hspace
  space_le := hw
  word := hword

/-- What prepValues leaves in the memory: the distinct values D of the input X, how often each
occurs, and the binary digits of their labels. -/
structure PrepValues (μ : ℕ → ℤ) (a : Map) (V : ℕ) (X D C : List ℤ) : Prop where
  /-- D lists the distinct values, and C how often each occurs. -/
  values : Values a.n X D C
  /-- The values have absolute value at most V. -/
  bounded : AbsLe D V
  /-- The values stand at val. -/
  segVal : Seg μ a.val D
  /-- Their multiplicities stand at mul. -/
  segMul : Seg μ a.mul C
  /-- The binary digits of their labels stand at bt. -/
  segTable : Seg μ a.bt (bitTable V a.Λ D)

/-- prepValues writes the distinct values, their multiplicities and the binary digits, and changes
no cell below them. -/
theorem prepValues_ends {pDistinct pBits : ℕ} (hDi : DistinctSpec lim P pDistinct)
    (hBi : BitsSpec lim P pBits) {a : Map} {V x : ℕ} {X Ls : List ℤ} (C : Prep.Ctx lim d a V x X)
    {μ : ℕ → ℤ} (hLs : Seg μ a.srt Ls) (hperm : Ls.Perm X) (hsorted : Ls.Pairwise (· ≤ ·))
    (np r : ℤ) :
    Ends lim P d (prepValues pDistinct pBits) ⟨frame (prepFrame a V x ++ [np, r]), μ⟩
      (14 + tDistinct a.n + tBits a.n a.Λ) fun σ' => ∃ (μ' : ℕ → ℤ) (r' : ℤ) (D M : List ℤ),
        σ' = ⟨frame (prepFrame a V x ++ [np, r', D.length]), μ'⟩ ∧ PrepValues μ' a V X D M ∧
        SameOn (· < a.val) μ μ' := by
  have hmap := a.layout
  have hlen : Ls.length = a.n := hperm.length_eq.trans C.len
  have hLsV : AbsLe Ls V := fun e he => C.bounded e (hperm.mem_iff.1 he)
  have hw := C.ok.space
  have hcells := C.ok.cells
  have hword := C.ok.word
  have hdepth := C.ok.depth
  simp only [prepNeed] at hcells hword hdepth
  push_cast at hword
  have : (0 : ℤ) ≤ ((a.m : ℤ) + 1) ^ 2 := by positivity
  have htime : tDistinct Ls.length = tDistinct a.n := by rw [hlen]
  unfold prepValues
  -- NumValues := distinct(Len, Sorted, Val, Mul)
  have hctx : Distinct.Ctx lim μ a.srt a.val a.mul Ls :=
    .of_consecutive hsorted hLs (by omega) (by omega) (show a.mul + Ls.length ≤ _ by omega) hw
      (by omega)
  light_call (hDi (d + 1) a.srt a.val a.mul Ls μ hctx)
    with _ μ₁ ⟨⟨D, rfl, hDn, hDv, hsegD, hsegM⟩, hkept₁⟩
  have hvalues := Values.of_perm C.len hperm hDn hDv
  have hDle := hvalues.length_le
  have hrows := Nat.mul_le_mul_right a.Λ hDle
  have hDV : AbsLe D V := fun e he =>
    hLsV e (List.mem_toFinset.1 (hDv ▸ List.mem_toFinset.2 he))
  have htime' := tBits_mono hDle a.Λ
  -- Unread := bits(NumValues, Val, Bound, Digits, Table, Top)
  have hapart : Apart a.val D.length a.bt (D.length * a.Λ) := .inl (by omega)
  have hctx' : Bits.Ctx lim μ₁ a.val V a.Λ a.bt D :=
    ⟨hDV, C.digits ▸ two_mul_lt_two_pow_Lam V, C.digits ▸ two_pow_Lam_le C.bound_pos, hsegD,
      hapart, by omega, by omega, hw, by omega⟩
  light_call (hBi (d + 1) a.top a.val a.bt V a.Λ D μ₁ hctx') with r' μ₂ ⟨hsegB, hkept₂⟩
  exact ⟨μ₂, r', D, _, rfl, ⟨hvalues, hDV, hsegD.of_sameOutside hkept₂ (.inl (by omega)),
    hsegM.of_sameOutside hkept₂ (.inl (by simp; omega)), hsegB⟩,
    hkept₁.then hkept₂ fun c hc => ⟨⟨by omega, by omega⟩, by omega⟩⟩

/-- prepTail writes the block of parameters and the cell that holds 0, and returns the number of
distinct values. -/
theorem prepTail_ends (a : Map) {V x np nd : ℕ} {μ : ℕ → ℤ} (r : ℤ) (htop : a.top ≤ lim.space)
    (hw : (lim.space : ℤ) ≤ lim.word) (hword : (5 : ℤ) ≤ lim.word) :
    Ends lim P d prepTail ⟨frame (prepFrame a V x ++ [(np : ℤ), r, nd]), μ⟩ 33 fun σ' =>
      σ'.loc 0 = nd ∧ CtxAt σ'.mem a.cx V a.m a.Λ np a.pr a.cnt ∧ σ'.mem a.one = 0 ∧
      SameOn (fun c => Outside a.b 6 c ∧ c ≠ a.one) μ σ'.mem := by
  have hmap := a.layout
  unfold prepTail
  -- mem[Base], …, mem[Base + 5] := Bound, PrimeBound, Digits, NumPrimes, Primes, Count
  light_store a.b V
  light_store (a.b + 1) a.m
  light_store (a.b + 2) a.Λ
  light_store (a.b + 3) np
  light_store (a.b + 4) a.pr
  light_store (a.b + 5) a.cnt
  -- mem[Zero] := 0 ; Len := NumValues
  light_store a.one 0
  light_set nd
  refine ⟨rfl, ?_, by simp, ?_⟩
  · have hbase : a.b ≠ a.one := by omega
    have hone : ∀ i < 6, a.b + i ≠ a.one := fun i hi => by omega
    simp [CtxAt, seg_cons, Map.cx, Nat.add_assoc, hbase, hone]
  · rintro c ⟨hoff, hone⟩
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | omega

/-! ## The whole routine -/

/-- The arrays of the map lie as the loop over the splittings wants them. -/
theorem FrontMem.of_map (a : Map) {μ : ℕ → ℤ} {V : ℕ} {D : List ℤ} (hle : D.length ≤ a.n)
    (hnodup : D.Nodup) (hbdd : AbsLe D V) (hval : Seg μ a.val D)
    (htable : Seg μ a.bt (bitTable V a.Λ D))
    (hctx : CtxAt μ a.cx V a.m a.Λ #(Nat.primesLE a.m) a.pr a.cnt)
    (hprimes : PrimesAt μ a.pr #(Nat.primesLE a.m) a.m) (hzero : ZeroAt μ a.cnt (a.m * a.m)) :
    FrontMem μ (a.front V D) := by
  have hmap := a.layout
  have hnp := Nat.card_primesLE_le a.m
  have hrows := Nat.mul_le_mul_right a.Λ hle
  exact {
    lenD := rfl
    nd_le := hle
    nodup := hnodup
    bdd := fun e he => hbdd e (List.mem_toFinset.1 he)
    segVal := hval
    segBt := htable
    ctx := hctx
    primes := hprimes
    zero := hzero
    belowVal := by dsimp only [Map.front]; omega
    belowBt := by dsimp only [Map.front]; omega
    belowCx := by dsimp only [Map.front]; omega
    belowPr := by dsimp only [Map.front]; omega
    belowCnt := by dsimp only [Map.front]; omega
    belowA := by dsimp only [Map.front]; omega
    apartVal := .inr (by dsimp only [Map.front]; omega)
    apartBt := .inr (by dsimp only [Map.front]; omega)
    apartCx := .inr (by dsimp only [Map.front]; omega)
    apartPr := .inr (by dsimp only [Map.front]; omega)
    apartCnt := .inr (by dsimp only [Map.front]; omega)
    cntVal := .inr (by dsimp only [Map.front]; omega)
    cntCx := .inl (by dsimp only [Map.front]; omega)
    cntPr := .inl (by dsimp only [Map.front]; omega) }

/-- What the earlier parts have written is still there after prepTail. -/
theorem PrepValues.frontMem {a : Map} {V : ℕ} {X D M : List ℤ} {μ₁ μ₃ μ₄ : ℕ → ℤ}
    (h : PrepValues μ₃ a V X D M) (hprimes : PrimesAt μ₁ a.pr #(Nat.primesLE a.m) a.m)
    (hzero : ZeroAt μ₁ a.cnt (a.m * a.m)) (hlate : SameOn (· < a.srt) μ₁ μ₃)
    (hctx : CtxAt μ₄ a.cx V a.m a.Λ #(Nat.primesLE a.m) a.pr a.cnt)
    (htail : SameOn (fun c => Outside a.b 6 c ∧ c ≠ a.one) μ₃ μ₄) :
    Seg μ₄ a.mul M ∧ FrontMem μ₄ (a.front V D) := by
  have hmap := a.layout
  have hle := h.values.length_le
  have hrows := Nat.mul_le_mul_right a.Λ hle
  have hlenM : M.length = D.length := by rw [h.values.counts, List.length_map]
  have hlenT := length_bitTable V a.Λ D
  have hnp := Nat.card_primesLE_le a.m
  have htables : SameOn (fun c => a.pr ≤ c ∧ c < a.srt) μ₁ μ₄ :=
    hlate.then htail fun c hc => ⟨hc.2, by omega, by omega⟩
  refine ⟨h.segMul.of_sameOn htail fun i hi => ⟨by omega, by omega⟩,
    .of_map a hle h.values.nodup h.bounded
      (h.segVal.of_sameOn htail fun i hi => ⟨by omega, by omega⟩)
      (h.segTable.of_sameOn htail fun i hi => ⟨by omega, by omega⟩) hctx
      ⟨rfl, hprimes.2.of_sameOn htables fun i hi => ?_⟩
      fun i hi => (htables _ ⟨by omega, by omega⟩).trans (hzero i hi)⟩
  rw [List.length_map, length_sort] at hi
  exact ⟨by omega, by omega⟩

/-- The five parts one after the other. -/
theorem prepBody_ends {pPrimes pFill pCopy pSort pDistinct pBits : ℕ}
    (hPr : PrimesSpec lim P pPrimes) (hFi : P[pFill]? = some fillBody)
    (hCo : P[pCopy]? = some copyBody) (hSo : SortSpec lim P pSort)
    (hDi : DistinctSpec lim P pDistinct) (hBi : BitsSpec lim P pBits) {a : Map} {V x : ℕ}
    {X : List ℤ} (C : Prep.Ctx lim d a V x X) {μ : ℕ → ℤ} (hseg : Seg μ x X) :
    Ends lim P d (prepBody pPrimes pFill pCopy pSort pDistinct pBits)
      ⟨frame [a.n, V, a.Λ, a.m, x, a.b], μ⟩ (tPrep a.n a.Λ a.m) fun σ' =>
      (∃ D M : List ℤ, σ'.loc 0 = (D.length : ℤ) ∧ Values a.n X D M ∧ Seg σ'.mem a.mul M ∧
        σ'.mem a.one = 0 ∧ FrontMem σ'.mem (a.front V D)) ∧ Kept μ σ'.mem a.b := by
  have hmap := a.layout
  have hw := C.ok.space
  have hcells := C.ok.cells
  have hword := C.ok.word
  light_facts C
  simp only [prepNeed] at hcells hword
  push_cast at hword
  have : (0 : ℤ) ≤ ((a.m : ℤ) + 1) ^ 2 := by positivity
  unfold tPrep prepBody
  -- prepAddr
  refine Ends.next _ (Ends.block ((prepAddr_runs a V x μ (by omega) (by omega)).mono ?_) le_rfl)
    (by simp [prepAddr])
  rintro _ rfl
  -- prepTables
  refine Ends.next _ ((prepTables_ends hPr hFi a C.ok).mono le_rfl ?_) (by simp [prepAddr]; omega)
  rintro _ ⟨μ₁, r₁, rfl, hprimes, hzero, hkept₁⟩
  -- prepSorted
  refine Ends.next _ ((prepSorted_ends hCo hSo C
    (hseg.of_sameOn hkept₁ fun i hi => ⟨by omega, by omega⟩) _ r₁).mono le_rfl ?_)
    (by simp [prepAddr]; omega)
  rintro _ ⟨μ₂, r₂, Ls, rfl, hLs, hperm, hsorted, hkept₂⟩
  -- prepValues
  refine Ends.next _ ((prepValues_ends hDi hBi C hLs hperm hsorted _ r₂).mono le_rfl ?_)
    (by simp [prepAddr]; omega)
  rintro _ ⟨μ₃, r₃, D, M, rfl, hvals, hkept₃⟩
  -- prepTail
  refine (prepTail_ends a r₃ (by omega) hw (by omega)).mono (by simp [prepAddr]; omega) ?_
  rintro ⟨_, μ₄⟩ ⟨hres, hctx, hone, hkept₄⟩
  have hlate : SameOn (· < a.srt) μ₁ μ₃ := hkept₂.then hkept₃ fun c hc => ⟨hc, by omega⟩
  obtain ⟨hmul, hfront⟩ := hvals.frontMem hprimes hzero hlate hctx hkept₄
  exact ⟨⟨D, M, hres, hvals.values, hmul, hone, hfront⟩,
    (hkept₁.then hlate fun c hc => ⟨⟨by omega, by omega⟩, by omega⟩).then hkept₄
      fun c hc => ⟨hc, by omega, by omega⟩⟩

/-- **prep** meets its specification. -/
theorem prep_spec {p pPrimes pFill pCopy pSort pDistinct pBits : ℕ}
    (hP : P[p]? = some (prepBody pPrimes pFill pCopy pSort pDistinct pBits))
    (hPr : PrimesSpec lim P pPrimes) (hFi : P[pFill]? = some fillBody)
    (hCo : P[pCopy]? = some copyBody) (hSo : SortSpec lim P pSort)
    (hDi : DistinctSpec lim P pDistinct) (hBi : BitsSpec lim P pBits) : PrepSpec lim P p :=
  fun _ _ _ _ _ _ C hseg => Meets.of_body hP (prepBody_ends hPr hFi hCo hSo hDi hBi C hseg)

end Light.Sec3.ChanHe

end
end

section

/-!
# 3SUM from Convolution-3SUM: the core of the host

Theorem 21(a), after [CH20, Theorem 5.1].  core(n, V, x, b), with V = 2U,
decides 3SUM for the n numbers of absolute value at most U at x.  It has six parts.

* coreSetup computes the parameters and fills the arrays of the memory map (`coreSetup_ends`).
* coreAddr computes the addresses of the arrays that the rest uses (`coreAddr_runs`).
* coreSplit runs through the splittings (`coreSplit_ends`).
* coreDoubles and coreZero form and decide the two three-set inputs for the solutions that repeat a
  value (`coreDoubles_ends`, `coreZero_ends`).
* coreAnswer adds up the three answers (`coreAnswer_runs`).

That the three answers decide 3SUM is `threeSum_iff_trees`.  The routines that the three middle
parts call write only to the cells for the three sets of a splitting, to the cells for the doubles,
and behind the arrays; so the arrays that they read are still there at each call (`Core.Arrays`,
`Core.Arrays.of_sameOn`), and each three-set input lies in the memory as the recursive procedure
wants it (`Core.Placed`, `Core.Arrays.nodesPre`).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3.ChanHe

open ThreeSumApsp.ChanHe ThreeSumApsp.Spec Finset

/-! ## The three answers, and the time -/

/-- 3SUM, through the three kinds of three-set inputs. -/
theorem threeSum_iff_trees {n U : ℕ} (hn : 1 ≤ n) (x : Fin n → ℤ) (hx : ∀ i, |x i| ≤ (U : ℤ)) :
    ThreeSum x ↔
      (∃ β < Lam (2 * U), ∃ β' < Lam (2 * U), ∃ v,
        SplitYes (mPar n (2 * U)) (Lam (2 * U)) (fuel n) (2 * U) (univ.image x) β β' v) ∨
      TreeYes (mPar n (2 * U)) (Lam (2 * U)) (fuel n) (2 * U) (twiceSet x) {0} (univ.image x) ∨
      TreeYes (mPar n (2 * U)) (Lam (2 * U)) (fuel n) (2 * U) (zeroSet x) {0} {0} := by
  rw [instances_correct n U hn x hx]
  unfold instances allNodes SplitYes TreeYes reduction
  simp only [List.mem_map, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
    List.not_mem_nil, or_false]
  constructor
  · rintro ⟨y, ⟨ν, (⟨β, hβ, β', hβ', v, -, hν⟩ | hν | hν), rfl⟩, hc⟩
    · exact Or.inl ⟨β, hβ, β', hβ', v, ν, hν, hc⟩
    · exact Or.inr (Or.inl ⟨ν, hν, hc⟩)
    · exact Or.inr (Or.inr ⟨ν, hν, hc⟩)
  · rintro (⟨β, hβ, β', hβ', v, ν, hν, hc⟩ | ⟨ν, hν, hc⟩ | ⟨ν, hν, hc⟩)
    · exact ⟨_, ⟨ν, Or.inl ⟨β, hβ, β', hβ', v, by cases v <;> simp, hν⟩, rfl⟩, hc⟩
    · exact ⟨_, ⟨ν, Or.inr (Or.inl hν), rfl⟩, hc⟩
    · exact ⟨_, ⟨ν, Or.inr (Or.inr hν), rfl⟩, hc⟩

/-- A sum of three answers is positive if and only if one of them is yes. -/
theorem ChCore.flag_sum_pos (a b c : Prop) : 0 < flag a + flag b + flag c ↔ a ∨ b ∨ c := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    simp [flag_of, flag_of_not, ha, hb, hc]

/-- The steps of the routine are within the time of the host. -/
theorem ChCore.time_le (T : ℕ → ℕ → ℕ) (n V : ℕ) :
    tParams n V + tPrep n (Lam V) (mPar n V)
        + tGrid T n V (mPar n V) #(Nat.primesLE (mPar n V)) (fuel n) (Lam V) + tTwice n
        + tTree T n V (mPar n V) #(Nat.primesLE (mPar n V)) (fuel n) + tZeroThree n
        + tTree T n V (mPar n V) #(Nat.primesLE (mPar n V)) (fuel n) + 126 ≤ coreTime T n V := by
  set m := mPar n V
  set np := #(Nat.primesLE m)
  set Λ := Lam V
  set tt := tTree T n V m np (fuel n) with htt
  have htree : tt = callsB n * nodeOwn n V m np + callsB n * T (8 * m ^ 2) (60 * V + 40) := by
    rw [htt, tTree, tNodes_eq, callsB]
    ring
  have hgrid : tGrid T n V m np (fuel n) Λ
      = Λ ^ 2 * (6 * tPick n + 2 * tt + 320) + 80 * Λ + 40 := by
    simp only [tGrid, tRow, tRound, ← htt]
    ring
  have hcore : coreTime T n V = tParams n V + tPrep n Λ m
      + (Λ ^ 2 * (6 * tPick n + 2 * tt + 320) + 280 * Λ ^ 2 + 2 * tt + 6 * tPick n + 600)
      + tTwice n + tZeroThree n + 400 := by
    simp only [coreTime, coreOwn, coreCalls, inputsB, tSetup]
    rw [htree]
    ring
  have hsq : Λ ≤ Λ ^ 2 := Nat.le_self_pow two_ne_zero Λ
  rw [hgrid, hcore]
  omega

/-! ## The program -/

namespace Core

/-- The locals of core; each is assigned once.  The arguments: n, V, x and the free pointer b.  Then
a local for a result that is not read; the parameters Λ, m and f, which params has written to the
three cells from b; the base b + 3 of the arrays; the number of distinct values; the addresses of
the sorted copy, the values, their multiplicities, the table of digits, the three sets, the doubles
and the cell that holds 0, and the free pointer behind the arrays.  Then the answer for the
splittings, the number of doubles and the answer for them, and the length of the set for a triple
zero and the answer for it. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Bound : ℕ := 1
@[inherit_doc Len] abbrev Src : ℕ := 2
@[inherit_doc Len] abbrev Free : ℕ := 3
@[inherit_doc Len] abbrev Unread : ℕ := 4
@[inherit_doc Len] abbrev Digits : ℕ := 5
@[inherit_doc Len] abbrev PrimeBound : ℕ := 6
@[inherit_doc Len] abbrev Levels : ℕ := 7
@[inherit_doc Len] abbrev Base : ℕ := 8
@[inherit_doc Len] abbrev NumValues : ℕ := 9
@[inherit_doc Len] abbrev Sorted : ℕ := 10
@[inherit_doc Len] abbrev Val : ℕ := 11
@[inherit_doc Len] abbrev Mul : ℕ := 12
@[inherit_doc Len] abbrev Table : ℕ := 13
@[inherit_doc Len] abbrev Sets : ℕ := 14
@[inherit_doc Len] abbrev Doubles : ℕ := 15
@[inherit_doc Len] abbrev Zero : ℕ := 16
@[inherit_doc Len] abbrev Top : ℕ := 17
@[inherit_doc Len] abbrev AnsSplit : ℕ := 18
@[inherit_doc Len] abbrev NumDoubles : ℕ := 19
@[inherit_doc Len] abbrev AnsDoubles : ℕ := 20
@[inherit_doc Len] abbrev NumZero : ℕ := 21
@[inherit_doc Len] abbrev AnsZero : ℕ := 22

end Core

open Core in
/-- The parameters, and the arrays. -/
def coreSetup (pParams pPrep : ℕ) : Stmt :=
  .call pParams [v Len, v Bound, v Free] Unread ;;
  .set Digits (M (v Free)) ;;
  .set PrimeBound (M (v Free +' k 1)) ;;
  .set Levels (M (v Free +' k 2)) ;;
  .set Base (v Free +' k 3) ;;
  .call pPrep [v Len, v Bound, v Digits, v PrimeBound, v Src, v Base] NumValues

open Core in
/-- The addresses of the arrays from the sorted copy on. -/
def coreAddr : Stmt :=
  .set Sorted (v Base +' k 6 +' v PrimeBound +' v PrimeBound *' v PrimeBound) ;;
  .set Val (v Sorted +' v Len) ;;
  .set Mul (v Val +' v Len) ;;
  .set Table (v Mul +' v Len) ;;
  .set Sets (v Table +' v Len *' v Digits) ;;
  .set Doubles (v Sets +' k 3 *' v Len) ;;
  .set Zero (v Doubles +' v Len) ;;
  .set Top (v Zero +' k 1)

open Core in
/-- The loop over the splittings. -/
def coreSplit (pGrid : ℕ) : Stmt :=
  .call pGrid [v NumValues, v Val, v Table, v Digits, v Sets, v Len, v Levels, v Base, v Top]
    AnsSplit

open Core in
/-- The three-set input for the solutions a + a + c = 0 with a ≠ 0: the doubles of the repeated
values, {0}, and the values. -/
def coreDoubles (pTwice pNodes : ℕ) : Stmt :=
  .call pTwice [v NumValues, v Val, v Mul, v Doubles] NumDoubles ;;
  .call pNodes [v Levels, v Doubles, v NumDoubles, v Zero, k 1, v Val, v NumValues, v Base, v Top]
    AnsDoubles

open Core in
/-- The three-set input for the solution 0 + 0 + 0 = 0: {0} if 0 occurs three times and the empty
set if not, {0}, and {0}. -/
def coreZero (pZero pNodes : ℕ) : Stmt :=
  .call pZero [v NumValues, v Val, v Mul] NumZero ;;
  .call pNodes [v Levels, v Zero, v NumZero, v Zero, k 1, v Zero, k 1, v Base, v Top] AnsZero

open Core in
/-- The answer: 1 if one of the three answers is 1. -/
def coreAnswer : Stmt :=
  .ite (k 0 <' v AnsSplit +' v AnsDoubles +' v AnsZero) (.set Len (k 1)) (.set Len (k 0))

/-- core(n, V, x, b), over the procedures pParams, pPrep, pGrid, pTwice, pZero, pNodes. -/
def coreBody (pParams pPrep pGrid pTwice pZero pNodes : ℕ) : Stmt :=
  coreSetup pParams pPrep ;;
  coreAddr ;;
  coreSplit pGrid ;;
  coreDoubles pTwice pNodes ;;
  coreZero pZero pNodes ;;
  coreAnswer

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Core

/-- The locals after coreSetup: a is the memory map, f the number of levels, nd the number of
distinct values. -/
abbrev setupFrame (a : Map) (V f nd : ℕ) (x b unread : ℤ) : List ℤ :=
  [a.n, V, x, b, unread, a.Λ, a.m, f, a.b, nd]

/-- The locals after coreAddr. -/
abbrev addrFrame (a : Map) (V f nd : ℕ) (x b unread : ℤ) : List ℤ :=
  setupFrame a V f nd x b unread ++ [(a.srt : ℤ), a.val, a.mul, a.bt, a.A, a.tw, a.one, a.top]

end Core

open Core

/-! ## The addresses -/

/-- `coreAddr` takes 42 steps. -/
theorem coreAddr_cost : coreAddr.blockCost = 42 := rfl

/-- coreAddr computes the addresses. -/
theorem coreAddr_runs (a : Map) (V f nd : ℕ) (x b unread : ℤ) (μ : ℕ → ℤ)
    (htop : (a.top : ℤ) ≤ lim.word) (hword : (6 : ℤ) ≤ lim.word) :
    coreAddr.Runs lim ⟨frame (setupFrame a V f nd x b unread), μ⟩
      (· = ⟨frame (addrFrame a V f nd x b unread), μ⟩) := by
  have hmap := a.layout
  have : (0 : ℤ) ≤ (a.m : ℤ) * a.m := by positivity
  have : (0 : ℤ) ≤ (a.n : ℤ) * a.Λ := by positivity
  exact ⟨by light_side [coreAddr],
    by simp [coreAddr, update_frame_setLocal, Map.top, Map.one, Map.tw, Map.A, Map.bt, Map.mul,
      Map.val, Map.srt, Map.cnt, Map.pr, add_assoc]⟩

/-! ## The arrays, and a three-set input in the memory -/

namespace Core

/-- The parameters are those of the reduction. -/
structure Par (a : Map) (V f : ℕ) : Prop where
  len_pos : 1 ≤ a.n
  bound_pos : 1 ≤ V
  primeBound : a.m = mPar a.n V
  digits : a.Λ = Lam V
  levels : f = fuel a.n

/-- There is a prime up to m. -/
theorem Par.primes_nonempty {a : Map} {V f : ℕ} (h : Par a V f) : (Nat.primesLE a.m).Nonempty := by
  have hcard := wPar_le_card_primesLE a.n V
  rw [← h.primeBound] at hcard
  have hpos : 1 ≤ wPar a.n V :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _)) (Nat.succ_pos _)
  exact Finset.card_pos.1 (by omega)

/-- The bound on the primes is positive. -/
theorem Par.primeBound_pos {a : Map} {V f : ℕ} (h : Par a V f) : 1 ≤ a.m :=
  (Finset.card_pos.2 h.primes_nonempty).trans_le (Nat.card_primesLE_le a.m)

/-- The cells that no routine called after coreAddr writes: those below the three sets of a
splitting, and the cell that holds 0. -/
abbrev Fixed (a : Map) (q : ℕ) : Prop := q < a.A ∨ q = a.one

/-- The arrays that the parts after coreAddr read: the distinct values D, how often they occur, the
block of parameters, the primes, the zeros of the count table, and the cell that holds 0. -/
structure Arrays (a : Map) (V : ℕ) (D C : List ℤ) (ν : ℕ → ℤ) : Prop where
  val : Seg ν a.val D
  mul : Seg ν a.mul C
  ctx : CtxAt ν a.cx V a.m a.Λ #(Nat.primesLE a.m) a.pr a.cnt
  primes : PrimesAt ν a.pr #(Nat.primesLE a.m) a.m
  zero : ZeroAt ν a.cnt (a.m * a.m)
  one : ν a.one = 0
  val_le : D.length ≤ a.n
  mul_le : C.length ≤ a.n

section

variable {a : Map} {V : ℕ} {D C : List ℤ} {μ ν : ℕ → ℤ}

/-- The arrays are still there if the fixed cells have not changed. -/
theorem Arrays.of_sameOn (h : Arrays a V D C μ) (hs : SameOn (Fixed a) μ ν) :
    Arrays a V D C ν := by
  have hmap := a.layout
  have hval := h.val_le
  have hmul := h.mul_le
  have hcard := Nat.card_primesLE_le a.m
  exact
    { val := h.val.of_sameOn hs fun i hi => Or.inl (by omega)
      mul := h.mul.of_sameOn hs fun i hi => Or.inl (by omega)
      ctx := Seg.of_sameOn h.ctx hs fun i hi => Or.inl (by simp at hi; omega)
      primes := ⟨rfl, h.primes.2.of_sameOn hs fun i hi => Or.inl (by
        rw [List.length_map, Finset.length_sort] at hi
        omega)⟩
      zero := fun q hq => (hs _ (Or.inl (by omega))).trans (h.zero q hq)
      one := (hs _ (Or.inr rfl)).trans h.one
      val_le := hval, mul_le := hmul }

/-- A set of at most n numbers of absolute value at most V, in the l cells from s, which lie among
the arrays from the values on. -/
structure Placed (a : Map) (V : ℕ) (ν : ℕ → ℤ) (s l : ℕ) (S : Finset ℤ) : Prop where
  set : SetAt ν s l S
  le : l ≤ a.n
  bdd : Bdd V S
  from_val : a.val ≤ s
  below : s + l ≤ a.top

/-- The set of the distinct values. -/
theorem Arrays.placed_val (h : Arrays a V D C ν) (hD : D.Nodup) (hb : Bdd V D.toFinset) :
    Placed a V ν a.val D.length D.toFinset := by
  have hmap := a.layout
  have hval := h.val_le
  exact ⟨⟨D, rfl, h.val, hD, rfl⟩, hval, hb, le_rfl, by omega⟩

/-- The set {0}. -/
theorem Arrays.placed_zero (h : Arrays a V D C ν) (hn : 1 ≤ a.n) : Placed a V ν a.one 1 {0} := by
  have hmap := a.layout
  exact ⟨⟨[0], rfl, by simpa [seg_cons] using h.one, by simp, by simp⟩, hn, bdd_zero V, by omega,
    by omega⟩

/-- Three sets among the arrays are a three-set input as the recursive procedure wants it. -/
theorem Arrays.nodesPre {r : ℕ → ℕ → Need} {f s₁ l₁ s₂ l₂ s₃ l₃ : ℕ} {S₁ S₂ S₃ : Finset ℤ}
    (h : Arrays a V D C ν) (hpar : Par a V f) (p₁ : Placed a V ν s₁ l₁ S₁)
    (p₂ : Placed a V ν s₂ l₂ S₂) (p₃ : Placed a V ν s₃ l₃ S₃)
    (hok : (nodesNeed r a.n V a.m f).Ok lim a.top d) :
    NodesPre lim r ν ⟨⟨a.top, a.n, V, a.m, #(Nat.primesLE a.m), a.pr, a.cnt⟩, ⟨s₁, l₁, S₁⟩,
      ⟨s₂, l₂, S₂⟩, ⟨s₃, l₃, S₃⟩⟩ a.Λ a.cx f d := by
  have hmap := a.layout
  have hcard := Nat.card_primesLE_le a.m
  light_facts p₁ p₂ p₃
  exact
    { mem :=
        { envOk := ⟨h.primes, h.zero, by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega⟩
          set₁ := ⟨p₁.set, p₁.le, p₁.bdd, p₁.below, by dsimp only; omega⟩
          set₂ := ⟨p₂.set, p₂.le, p₂.bdd, p₂.below, by dsimp only; omega⟩
          set₃ := ⟨p₃.set, p₃.le, p₃.bdd, p₃.below, by dsimp only; omega⟩ }
      ctx := h.ctx, belowCtx := by dsimp only; omega, apartCtx := by dsimp only; omega
      V_pos := hpar.bound_pos, m_pos := hpar.primeBound_pos, lam := hpar.digits
      primes := hpar.primes_nonempty, ok := hok }

/-- The recursive procedure, called for three sets among the arrays. -/
theorem Arrays.nodes_meets {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need} {pNodes f s₁ l₁ s₂ l₂ s₃ l₃ : ℕ}
    {S₁ S₂ S₃ : Finset ℤ} (hNodes : NodesSpec lim P pNodes T r) (h : Arrays a V D C ν)
    (hpar : Par a V f) (p₁ : Placed a V ν s₁ l₁ S₁) (p₂ : Placed a V ν s₂ l₂ S₂)
    (p₃ : Placed a V ν s₃ l₃ S₃) (hok : (nodesNeed r a.n V a.m f).Ok lim a.top d) :
    Meets lim P pNodes d [(f : ℤ), s₁, l₁, s₂, l₂, s₃, l₃, a.cx, a.top] ν
      (tNodes T a.n V a.m #(Nat.primesLE a.m) (treeCalls (Nat.primesLE a.m) a.Λ f S₁ S₂ S₃))
      fun res μ' => res = flag (TreeYes a.m a.Λ f V S₁ S₂ S₃) ∧ Kept ν μ' a.top :=
  hNodes f _ a.Λ a.cx ν d (h.nodesPre hpar p₁ p₂ p₃ hok)

end

end Core

/-! ## The three answers -/

namespace Core

/-- What the parts after coreAddr assume: the parameters, the values of the input X, the arrays in
the memory μ, and what the limits must allow. -/
structure Ctx (lim : Limits) (r : ℕ → ℕ → Need) (d : ℕ) (a : Map) (V f : ℕ) (X D C : List ℤ)
    (μ : ℕ → ℤ) : Prop where
  par : Par a V f
  values : Values a.n X D C
  arrays : Arrays a V D C μ
  bddVal : Bdd V D.toFinset
  bddDoubles : Bdd V (twiceSet (vecOf a.n X))
  space : (lim.space : ℤ) ≤ lim.word
  cells : a.top + (nodesNeed r a.n V a.m f).cells ≤ lim.space
  word : ((nodesNeed r a.n V a.m f).word : ℤ) + 8 * V + 4 * a.n + 64 ≤ lim.word
  depth : d + (nodesNeed r a.n V a.m f).depth + 4 ≤ lim.depth

section

variable {r : ℕ → ℕ → Need} {a : Map} {V f : ℕ} {X D C : List ℤ} {μ ν : ℕ → ℤ}

/-- The limits allow for a call of nodes. -/
theorem Ctx.okNodes (K : Ctx lim r d a V f X D C μ) :
    (nodesNeed r a.n V a.m f).Ok lim a.top (d + 1) :=
  ⟨by have := K.word; omega, K.cells, K.space, by have := K.depth; omega⟩

/-- The limits allow for a call of grid. -/
theorem Ctx.okGrid (K : Ctx lim r d a V f X D C μ) :
    (gridNeed r a.n V a.m f 2).Ok lim a.top (d + 1) :=
  ⟨by have := K.word; simp only [gridNeed]; push_cast; omega, K.cells, K.space,
    by have := K.depth; simp only [gridNeed]; omega⟩

/-- The recursive procedure stays within the time for a tree with f levels. -/
theorem tNodes_le_tTree (T : ℕ → ℕ → ℕ) (n V m np Λ f : ℕ) (S₁ S₂ S₃ : Finset ℤ) :
    tNodes T n V m np (treeCalls (Nat.primesLE m) Λ f S₁ S₂ S₃) ≤ tTree T n V m np f :=
  Nat.mul_le_mul_right _ (ChRound.treeCalls_le_pow _ _ _ _ _ _)

/-- The set for a triple zero lies in the cell that holds 0; its length is the answer of
zeroThree. -/
theorem Ctx.placed_zeroSet (K : Ctx lim r d a V f X D C μ) (h : Arrays a V D C ν) :
    ∃ l : ℕ, flag (∃ q ∈ D.zip C, q.1 = 0 ∧ 3 ≤ q.2) = (l : ℤ) ∧
      Placed a V ν a.one l (zeroSet (vecOf a.n X)) := by
  have hmap := a.layout
  have hzero := h.placed_zero K.par.len_pos
  by_cases h3 : 3 ≤ #{i | vecOf a.n X i = 0}
  · refine ⟨1, by rw [flag_of (K.values.zeroThree.2 h3)]; rfl, ?_⟩
    rwa [zeroSet, if_pos h3]
  · refine ⟨0, by rw [flag_of_not (mt K.values.zeroThree.1 h3)]; rfl, ?_⟩
    rw [zeroSet, if_neg h3]
    exact ⟨⟨[], rfl, Seg.nil, by simp, by simp⟩, Nat.zero_le _, fun _ hx => absurd hx (by simp),
      by omega, by omega⟩

end

end Core

section parts

variable {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need} {a : Map} {V f : ℕ} {X D C : List ℤ} {μ ν : ℕ → ℤ}
  {x b unread : ℤ}

/-- grid, called for the arrays of a map. -/
theorem grid_meets_of_map {pGrid : ℕ} (hGrid : GridSpec lim P pGrid T r)
    (hF : FrontMem μ (a.front V D)) (H : GridPre lim r (a.front V D) f 2 d) :
    Meets lim P pGrid d [(D.length : ℤ), a.val, a.bt, a.Λ, a.A, a.n, f, a.cx, a.top] μ
      (tGrid T a.n V a.m #(Nat.primesLE a.m) f a.Λ) fun res μ' =>
      res = flag (∃ β < a.Λ, ∃ β' < a.Λ, ∃ v, SplitYes a.m a.Λ f V D.toFinset β β' v) ∧
        KeptBut μ μ' a.top a.A (3 * a.n) :=
  hGrid (a.front V D) f μ hF d H

/-- coreSplit decides whether some splitting gives a yes-instance. -/
theorem coreSplit_ends {pGrid : ℕ} (hGrid : GridSpec lim P pGrid T r)
    (K : Ctx lim r d a V f X D C μ)
    (hF : FrontMem μ (a.front V D)) :
    Ends lim P d (coreSplit pGrid) ⟨frame (addrFrame a V f D.length x b unread), μ⟩
      (tGrid T a.n V a.m #(Nat.primesLE a.m) f a.Λ + 11) fun σ' => ∃ μ' : ℕ → ℤ,
        σ' = ⟨frame (addrFrame a V f D.length x b unread ++
          [flag (∃ β < a.Λ, ∃ β' < a.Λ, ∃ v, SplitYes a.m a.Λ f V D.toFinset β β' v)]), μ'⟩ ∧
          SameOn (Fixed a) μ μ' := by
  have hmap := a.layout
  have hdepth := K.depth
  -- ansSplit := grid(numValues, val, table, digits, sets, len, levels, base, top)
  light_call (grid_meets_of_map hGrid hF ⟨K.par.bound_pos, K.par.primeBound_pos, K.par.digits,
    K.par.primes_nonempty, K.okGrid⟩) with _ μ' ⟨rfl, hkept⟩
  exact ⟨μ', rfl, hkept.mono fun q hq => by omega⟩

/-- coreDoubles decides the three-set input for the solutions that use a value other than 0
twice. -/
theorem coreDoubles_ends {pTwice pNodes : ℕ} (hTwice : TwiceSpec lim P pTwice)
    (hNodes : NodesSpec lim P pNodes T r) (K : Ctx lim r d a V f X D C μ)
    (hν : SameOn (Fixed a) μ ν) (ans : ℤ) :
    Ends lim P d (coreDoubles pTwice pNodes)
      ⟨frame (addrFrame a V f D.length x b unread ++ [ans]), ν⟩
      (tTwice a.n + tTree T a.n V a.m #(Nat.primesLE a.m) f + 17) fun σ' =>
        ∃ (len : ℤ) (μ' : ℕ → ℤ), σ' = ⟨frame (addrFrame a V f D.length x b unread ++ [ans, len,
          flag (TreeYes a.m a.Λ f V (twiceSet (vecOf a.n X)) {0} D.toFinset)]), μ'⟩ ∧
          SameOn (Fixed a) μ μ' := by
  have hmap := a.layout
  have hspace := K.space
  have hcells := K.cells
  have hval := K.arrays.val_le
  light_facts K
  have hlenC : C.length = D.length := by rw [K.values.counts, List.length_map]
  have harr := K.arrays.of_sameOn hν
  have htime : tTwice D.length ≤ tTwice a.n := by simp only [tTwice]; omega
  have htree := tNodes_le_tTree T a.n V a.m #(Nat.primesLE a.m) a.Λ f
    (twiceSet (vecOf a.n X)) {0} D.toFinset
  -- numDoubles := twice(numValues, val, mul, doubles)
  light_call (hTwice (d + 1) a.val a.mul a.tw V D C ν
    { len := hlenC, bounded := fun y hy => K.bddVal y (List.mem_toFinset.2 hy)
      segVal := harr.val, segMul := harr.mul, apartVal := by omega, apartMul := by omega
      spaceVal := by omega, spaceMul := by omega, spaceOut := by omega, space_le := hspace
      word := by omega }) with _ ν₁ ⟨rfl, hdoubles, hsame⟩
  have hν₁ : SameOn (Fixed a) μ ν₁ := hν.trans (SameOn.mono hsame fun q hq => by omega)
  have harr₁ := K.arrays.of_sameOn hν₁
  have hplaced : Placed a V ν₁ a.tw (twiceList D C).length (twiceSet (vecOf a.n X)) :=
    ⟨⟨_, rfl, hdoubles, K.values.twice.1, K.values.twice.2⟩,
      (length_twiceList_le D C).trans hval, K.bddDoubles, by omega,
      by have := length_twiceList_le D C; omega⟩
  -- ansDoubles := nodes(levels, doubles, numDoubles, zero, 1, val, numValues, base, top)
  light_call (harr₁.nodes_meets hNodes K.par hplaced (harr₁.placed_zero K.par.len_pos)
    (harr₁.placed_val K.values.nodup K.bddVal) K.okNodes) with _ μ' ⟨rfl, hkept⟩
  exact ⟨_, μ', rfl, hν₁.trans (hkept.mono fun q hq => by omega)⟩

/-- coreZero decides the three-set input for the solution that uses 0 three times. -/
theorem coreZero_ends {pZero pNodes : ℕ} (hZero : ZeroThreeSpec lim P pZero)
    (hNodes : NodesSpec lim P pNodes T r) (K : Ctx lim r d a V f X D C μ)
    (hν : SameOn (Fixed a) μ ν) (ans₁ len ans₂ : ℤ) :
    Ends lim P d (coreZero pZero pNodes)
      ⟨frame (addrFrame a V f D.length x b unread ++ [ans₁, len, ans₂]), ν⟩
      (tZeroThree a.n + tTree T a.n V a.m #(Nat.primesLE a.m) f + 16) fun σ' =>
        ∃ (len' : ℤ) (μ' : ℕ → ℤ), σ' = ⟨frame (addrFrame a V f D.length x b unread ++ [ans₁, len,
          ans₂, len', flag (TreeYes a.m a.Λ f V (zeroSet (vecOf a.n X)) {0} {0})]), μ'⟩ ∧
          SameOn (Fixed a) μ μ' := by
  have hmap := a.layout
  have hspace := K.space
  have hcells := K.cells
  light_facts K K.arrays
  have hlenC : C.length = D.length := by rw [K.values.counts, List.length_map]
  have harr := K.arrays.of_sameOn hν
  have htime : tZeroThree D.length ≤ tZeroThree a.n := by simp only [tZeroThree]; omega
  have htree := tNodes_le_tTree T a.n V a.m #(Nat.primesLE a.m) a.Λ f
    (zeroSet (vecOf a.n X)) {0} {0}
  obtain ⟨l, hflag, hplaced⟩ := K.placed_zeroSet harr
  have hzero := harr.placed_zero (V := V) K.par.len_pos
  -- numZero := zeroThree(numValues, val, mul)
  light_call (hZero (d + 1) a.val a.mul D C ν hlenC harr.val harr.mul (by omega)
    (by omega) hspace (by omega)) with _ ν₁ ⟨rfl, hν₁⟩
  rw [hν₁, hflag]
  -- ansZero := nodes(levels, zero, numZero, zero, 1, zero, 1, base, top)
  light_call (harr.nodes_meets hNodes K.par hplaced hzero hzero K.okNodes)
    with _ μ' ⟨rfl, hkept⟩
  exact ⟨_, μ', rfl, hν.trans (hkept.mono fun q hq => by omega)⟩

/-- `coreAnswer` takes 10 steps. -/
theorem coreAnswer_cost : coreAnswer.blockCost = 10 := rfl

/-- coreAnswer returns 1 if one of the three answers is yes, and 0 if not. -/
theorem coreAnswer_runs (G₁ G₂ G₃ : Prop) (nd : ℕ) (len₂ len₃ : ℤ) (hword : (6 : ℤ) ≤ lim.word) :
    coreAnswer.Runs lim
      ⟨frame (addrFrame a V f nd x b unread ++ [flag G₁, len₂, flag G₂, len₃, flag G₃]), μ⟩
      fun σ' => σ'.loc 0 = flag (G₁ ∨ G₂ ∨ G₃) ∧ σ'.mem = μ := by
  have h₁ := flag_mem G₁
  have h₂ := flag_mem G₂
  have h₃ := flag_mem G₃
  have hpos := ChCore.flag_sum_pos G₁ G₂ G₃
  by_cases h : G₁ ∨ G₂ ∨ G₃
  · have hsum := hpos.2 h
    exact ⟨by light_side [coreAnswer], by simp [coreAnswer, hsum, flag_of h]⟩
  · have hsum := mt hpos.1 h
    exact ⟨by light_side [coreAnswer], by simp [coreAnswer, hsum, flag_of_not h]⟩

end parts

/-! ## The parameters and the arrays -/

namespace Core

/-- What coreSetup leaves in the memory μ': the arrays for the values D of the input X, with how
often they occur; nothing below the free pointer b has changed. -/
structure Setup (a : Map) (V b : ℕ) (X D C : List ℤ) (μ μ' : ℕ → ℤ) : Prop where
  values : Values a.n X D C
  mul : Seg μ' a.mul C
  one : μ' a.one = 0
  front : FrontMem μ' (a.front V D)
  kept : Kept μ μ' b

end Core

/-- coreSetup computes the parameters and fills the arrays. -/
theorem coreSetup_ends {pParams pPrep : ℕ} (hParams : ParamsSpec lim P pParams)
    (hPrep : PrepSpec lim P pPrep) {r : ℕ → ℕ → Need} {a : Map} {V f x b : ℕ} {X : List ℤ}
    {μ : ℕ → ℤ} (hpar : Par a V f) (hb : a.b = b + 3) (hlen : X.length = a.n) (hX : AbsLe X V)
    (hseg : Seg μ x X) (hxb : x + a.n ≤ b) (hok : (coreNeed r a.n V).Ok lim b d) :
    Ends lim P d (coreSetup pParams pPrep) ⟨frame [a.n, V, x, b], μ⟩
      (tParams a.n V + tPrep a.n a.Λ a.m + 30) fun σ' =>
        ∃ (unread : ℤ) (D C : List ℤ) (μ' : ℕ → ℤ),
          σ' = ⟨frame (setupFrame a V f D.length x b unread), μ'⟩ ∧ Setup a V b X D C μ μ' := by
  have hmap := a.layout
  have hspace := hok.space
  have hcells := hok.cells
  have hword := hok.word
  have hdepth := hok.depth
  simp only [coreNeed, coreCells, ← hpar.primeBound, ← hpar.digits, ← hpar.levels]
    at hcells hword hdepth
  push_cast at hword
  have hsq : (0 : ℤ) ≤ 8 * ((a.m : ℤ) + 1) ^ 2 := by positivity
  -- unread := params(len, bound, free)
  light_call (hParams (d + 1) a.n V b μ (by omega) hspace
    (by rw [← hpar.primeBound]; push_cast; omega) (by omega)) with unread μ₁ ⟨hcellsP, hsame₁⟩
  rw [← hpar.primeBound, ← hpar.digits, ← hpar.levels] at hcellsP
  have hdigits : μ₁ b = a.Λ := by simpa using hcellsP 0 (by simp)
  have hprime : μ₁ (b + 1) = a.m := by simpa using hcellsP 1 (by simp)
  have hlevels : μ₁ (b + 2) = f := by simpa using hcellsP 2 (by simp)
  have haddr₁ : ((b : ℤ) + 1).toNat = b + 1 := by omega
  have haddr₂ : ((b : ℤ) + 2).toNat = b + 2 := by omega
  -- digits := mem[free]; primeBound := mem[free + 1]; levels := mem[free + 2]; base := free + 3
  light_set a.Λ using hdigits
  light_set a.m using haddr₁, hprime
  light_set f using haddr₂, hlevels
  light_set a.b using hb
  -- numValues := prep(len, bound, digits, primeBound, src, base)
  light_call (hPrep (d + 1) a V x X μ₁
    { len := hlen, bounded := hX, below := by omega, bound_pos := hpar.bound_pos
      digits := hpar.digits
      ok := ⟨by simp only [prepNeed]; push_cast; omega, by simp only [prepNeed]; omega, hspace,
        by simp only [prepNeed]; omega⟩ } (hseg.of_sameOutside hsame₁ (by omega)))
    with _ μ₂ ⟨⟨D, C, rfl, hvalues, hmul, hone, hfront⟩, hkept₂⟩
  exact ⟨unread, D, C, μ₂, rfl, hvalues, hmul, hone, hfront,
    fun q hq => (hkept₂ q (by omega)).trans (hsame₁ q (Or.inl hq))⟩

/-- After coreSetup the other parts find what they assume. -/
theorem Core.Setup.ctx {r : ℕ → ℕ → Need} {a : Map} {U b : ℕ} {X D C : List ℤ} {μ μ' : ℕ → ℤ}
    (S : Setup a (2 * U) b X D C μ μ') (hpar : Par a (2 * U) (fuel a.n)) (hb : a.b = b + 3)
    (hx : ∀ i, |vecOf a.n X i| ≤ (U : ℤ)) (hok : (coreNeed r a.n (2 * U)).Ok lim b d) :
    Ctx lim r d a (2 * U) (fuel a.n) X D C μ' := by
  have hmap := a.layout
  have hcells := hok.cells
  have hword := hok.word
  have hdepth := hok.depth
  simp only [coreNeed, coreCells, ← hpar.primeBound, ← hpar.digits] at hcells hword hdepth
  push_cast at hword
  have hsq : (0 : ℤ) ≤ 8 * ((a.m : ℤ) + 1) ^ 2 := by positivity
  exact
    { par := hpar, values := S.values
      arrays :=
        { val := S.front.segVal, mul := S.mul, ctx := S.front.ctx, primes := S.front.primes
          zero := S.front.zero, one := S.one, val_le := S.values.length_le
          mul_le := by rw [S.values.counts, List.length_map]; exact S.values.length_le }
      bddVal := S.front.bdd, bddDoubles := bdd_twiceSet hx, space := hok.space
      cells := by omega, word := by push_cast; omega, depth := by omega }

/-! ## The routine -/

/-- The six parts one after the other, for the memory map a with the base b + 3. -/
theorem coreBody_ends {pParams pPrep pGrid pTwice pZero pNodes : ℕ} {T : ℕ → ℕ → ℕ}
    {r : ℕ → ℕ → Need} (hParams : ParamsSpec lim P pParams) (hPrep : PrepSpec lim P pPrep)
    (hGrid : GridSpec lim P pGrid T r) (hTwice : TwiceSpec lim P pTwice)
    (hZero : ZeroThreeSpec lim P pZero) (hNodes : NodesSpec lim P pNodes T r) {a : Map}
    {U x b : ℕ} {X : List ℤ} {μ : ℕ → ℤ} (hpar : Par a (2 * U) (fuel a.n)) (hb : a.b = b + 3)
    (hlen : X.length = a.n) (hx : ∀ i, |vecOf a.n X i| ≤ (U : ℤ)) (hX : AbsLe X (2 * U : ℕ))
    (hseg : Seg μ x X) (hxb : x + a.n ≤ b) (hok : (coreNeed r a.n (2 * U)).Ok lim b d) :
    Ends lim P d (coreBody pParams pPrep pGrid pTwice pZero pNodes)
      ⟨frame [a.n, ((2 * U : ℕ) : ℤ), x, b], μ⟩ (coreTime T a.n (2 * U)) fun σ' =>
        σ'.loc 0 = flag (ThreeSum (vecOf a.n X)) ∧ Kept μ σ'.mem b := by
  have hmap := a.layout
  have hfinal := threeSum_iff_trees hpar.len_pos (vecOf a.n X) hx
  have htime := ChCore.time_le T a.n (2 * U)
  rw [← hpar.primeBound, ← hpar.digits] at hfinal htime
  have hcostAddr := coreAddr_cost
  have hcostAnswer := coreAnswer_cost
  refine Ends.mono ?_ htime fun _ h => h
  -- coreSetup
  light_piece (coreSetup_ends hParams hPrep hpar hb hlen hX hseg hxb hok)
    with _ ⟨unread, D, C, μ₁, rfl, S⟩
  rw [← S.values.values] at hfinal
  have K := S.ctx hpar hb hx hok
  have hcells := K.cells
  light_facts K
  -- coreAddr
  refine Ends.next _ (Ends.block ((coreAddr_runs a (2 * U) (fuel a.n) D.length x b unread μ₁
    (by omega) (by omega)).mono ?_) le_rfl)
  rintro _ rfl
  -- coreSplit
  light_piece (coreSplit_ends hGrid K S.front) with _ ⟨μ₂, rfl, hμ₂⟩
  -- coreDoubles
  light_piece (coreDoubles_ends hTwice hNodes K hμ₂ _) with _ ⟨len₂, μ₃, rfl, hμ₃⟩
  -- coreZero
  light_piece (coreZero_ends hZero hNodes K hμ₃ _ _ _) with _ ⟨len₃, μ₄, rfl, hμ₄⟩
  -- coreAnswer
  refine Ends.block ((coreAnswer_runs _ _ _ _ _ _ (by omega)).mono ?_)
  rintro σ' ⟨hres, hmem⟩
  exact ⟨by rw [hres, propext hfinal], fun q hq => by
    rw [hmem, hμ₄ q (Or.inl (by omega)), S.kept q hq]⟩

/-- **core meets its specification**, in every program that holds its body and meets the
specifications of the routines that it calls. -/
theorem core_spec {p pParams pPrep pGrid pTwice pZero pNodes : ℕ} {T : ℕ → ℕ → ℕ}
    {r : ℕ → ℕ → Need} (hP : P[p]? = some (coreBody pParams pPrep pGrid pTwice pZero pNodes))
    (hParams : ParamsSpec lim P pParams) (hPrep : PrepSpec lim P pPrep)
    (hGrid : GridSpec lim P pGrid T r) (hTwice : TwiceSpec lim P pTwice)
    (hZero : ZeroThreeSpec lim P pZero) (hNodes : NodesSpec lim P pNodes T r) :
    CoreSpec lim P p T r := by
  intro d n U x b X μ hlen hXU hseg hxb hn hU hok
  have hx : ∀ i, |vecOf n X i| ≤ (U : ℤ) := fun i => by
    have hi : i.val < X.length := by rw [hlen]; exact i.isLt
    simp only [vecOf, List.getD_eq_getElem _ _ hi]
    exact hXU.getElem hi
  exact ⟨_, hP, coreBody_ends hParams hPrep hGrid hTwice hZero hNodes
    (a := ⟨b + 3, n, Lam (2 * U), mPar n (2 * U)⟩) ⟨hn, by omega, rfl, rfl, rfl⟩ rfl hlen hx
    (fun y hy => (hXU y hy).trans (by push_cast; omega)) hseg hxb hok⟩

end Light.Sec3.ChanHe

end
end

section

/-!
# Convolution-3SUM from Exact Triangle: writing one instance

Theorem 21(a), after [VW13, Theorem 4.3].  convFill(t, N, s, F, x, ab, bc,
ac) writes the three weight matrices of instance number s of the reduction, each of t² cells, row
by row, to ab, bc, ac: w(a,b) = x[a t + b], w(b,c) = x[c t + s - b], w(a,c) = -x[(a + c) t + s], and
the filler F where the index is out of range.  One loop runs through the t² cells; it keeps the
number of the cell, its row and its column in three counters.

The proof follows the text.  pickStmt reads a cell of x or the filler (`pick_runs`); putStmt
computes an index, picks, and stores (`put_runs`); fillCells does this for the three matrices
(`cells_runs`); then the counters move on.  After q rounds the memory is `A.filled μ q`: the first q
cells of each matrix have been written (`filled_succ` is one round).  The result is
`convFill_meets`.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The program -/

namespace ConvFill

/-- The local variables of convFill: the arguments t (Side), N (Len), s (Inst), F (Filler), x
(Input), ab, bc, ac (MatAB, MatBC, MatAC); the row, the column and the number of the current cell
(Row, Col, Cell); an index into x and what is picked there (Index, Value); -F (NegFiller) and t²
(Area). -/
abbrev Side : ℕ := 0
@[inherit_doc Side] abbrev Len : ℕ := 1
@[inherit_doc Side] abbrev Inst : ℕ := 2
@[inherit_doc Side] abbrev Filler : ℕ := 3
@[inherit_doc Side] abbrev Input : ℕ := 4
@[inherit_doc Side] abbrev MatAB : ℕ := 5
@[inherit_doc Side] abbrev MatBC : ℕ := 6
@[inherit_doc Side] abbrev MatAC : ℕ := 7
@[inherit_doc Side] abbrev Row : ℕ := 8
@[inherit_doc Side] abbrev Col : ℕ := 9
@[inherit_doc Side] abbrev Cell : ℕ := 10
@[inherit_doc Side] abbrev Index : ℕ := 11
@[inherit_doc Side] abbrev Value : ℕ := 12
@[inherit_doc Side] abbrev NegFiller : ℕ := 13
@[inherit_doc Side] abbrev Area : ℕ := 14

end ConvFill

open ConvFill

/-- Value := x[Index] if 0 ≤ Index < N, and the content of local f, a filler, if not. -/
def pickStmt (f : ℕ) : Stmt :=
  .set Value (v f) ;;
  .ite (v Index <' k 0) .skip
    (.ite (v Index <' v Len) (.set Value (M (v Input +' v Index))) .skip)

/-- Computes the index ze, picks the cell there (or the filler in local f), and stores it, or minus
it if neg is set, into the current cell of the matrix whose address is in local dst. -/
def putStmt (ze : Expr) (f dst : ℕ) (neg : Bool) : Stmt :=
  .set Index ze ;; pickStmt f ;; .store (v dst +' v Cell) (if neg then k 0 -' v Value else v Value)

/-- The current cell of each of the three matrices. -/
def fillCells : Stmt :=
  putStmt (v Cell) Filler MatAB false ;;
  putStmt (v Col *' v Side +' v Inst -' v Row) Filler MatBC false ;;
  putStmt ((v Row +' v Col) *' v Side +' v Inst) NegFiller MatAC true

/-- One round: the current cell of each matrix, and on to the next cell. -/
def fillRound : Stmt :=
  fillCells ;; .set Cell (v Cell +' k 1) ;; nextPair Row Col Side

/-- convFill(t, N, s, F, x, ab, bc, ac). -/
def convFillBody : Stmt :=
  .set NegFiller (k 0 -' v Filler) ;;
  .set Area (v Side *' v Side) ;;
  .set Row (k 0) ;;
  .set Col (k 0) ;;
  .set Cell (k 0) ;;
  .while (v Cell <' v Area) fillRound

/-- The time of convFill. -/
def convFillTime (t : ℕ) : ℕ := 106 * (t * t) + 18

namespace ConvFill

/-! ## Picking and storing

The two lemmas of this section have the form of the rules for blocks: if R holds of the state in
which the part ends, then the part runs, within the limits, into R. -/

section parts

variable {μ : ℕ → ℤ} {R : State → Prop} {N x : ℕ} {F : ℤ} {X : List ℤ}

/-- The list X of N numbers stands at x, within the memory, and addresses fit in a word. -/
structure InputAt (lim : Limits) (μ : ℕ → ℤ) (x N : ℕ) (X : List ℤ) : Prop where
  seg : Seg μ x X
  len : X.length = N
  space : x + N ≤ lim.space
  addr : (lim.space : ℤ) ≤ lim.word

/-- pickStmt puts `cellOr N F X z` into Value and changes nothing else. -/
private theorem pick_runs {loc : ℕ → ℤ} {f : ℕ} (z : ℤ)
    (h : R ⟨Function.update loc Value (cellOr N F X z), μ⟩) (hX : InputAt lim μ x N X)
    (hz : loc Index = z) (hN : loc Len = N) (hx : loc Input = x) (hf : loc f = F) :
    (pickStmt f).Runs lim ⟨loc, μ⟩ R := by
  obtain ⟨hseg, hlen, hspace, haddr⟩ := hX
  unfold pickStmt
  -- Value := f
  refine .seq ⟨trivial, ?_⟩
  by_cases hneg : z < 0
  · -- if Index < 0
    rw [cellOr_of_not (by omega)] at h
    exact .ite_pos ⟨trivial, by simpa [hf] using h⟩ (by simpa [hz] using hneg) (by simp; omega)
  refine .ite_neg ?_ (by simpa [hz] using hneg) (by simp; omega)
  by_cases hlt : z < N
  · -- if Index < N: Value := x[Index]
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hneg)
    rw [cellOr_of_lt rfl (by omega), ← hseg.getD (by omega)] at h
    refine .ite_pos ⟨?_, by simpa [hz, hx] using h⟩ (by simpa [hz, hN] using hlt) (by simp)
    simp [hz, hx, Limits.Addr, abs_le]
    omega
  · rw [cellOr_of_not (by omega)] at h
    exact .ite_neg ⟨trivial, by simpa [hf] using h⟩ (by simpa [hz, hN] using hlt) (by simp)

/-- putStmt stores `cellOr N F X z`, or minus it, into cell q of the matrix at D.  Of the locals it
changes only Index and Value. -/
private theorem put_runs {l : List ℤ} {ze : Expr} {f dst : ℕ} {neg : Bool} (z : ℤ) (D q : ℕ)
    (h : R ⟨frame (setLocal (setLocal l Index z) Value (cellOr N F X z)),
      Function.update μ (D + q) (if neg then -cellOr N F X z else cellOr N F X z)⟩)
    (hX : InputAt lim μ x N X) (hD : D + q < lim.space) (hV : |cellOr N F X z| ≤ lim.word)
    (hze : ze.Gives lim ⟨frame l, μ⟩ z := by light_side)
    (hN : frame l Len = N := by rfl) (hx : frame l Input = x := by rfl)
    (hq : frame l Cell = q := by rfl) (hf : frame l f = F := by rfl)
    (hdst : frame l dst = D := by rfl)
    (hne : f ≠ Index ∧ dst ≠ Index ∧ dst ≠ Value := by decide) :
    (putStmt ze f dst neg).Runs lim ⟨frame l, μ⟩ R := by
  rw [← update_frame_setLocal, ← update_frame_setLocal] at h
  generalize frame l = loc at *
  obtain ⟨hfI, hdI, hdV⟩ := hne
  obtain ⟨hsafe, hval⟩ := hze
  have haddr := hX.addr
  unfold putStmt
  -- Index := ze
  refine .seq ⟨hsafe, ?_⟩
  -- Value := x[Index] or the filler
  refine .seq (pick_runs z ?_ hX (by simp [hval]) (by simpa using hN) (by simpa using hx)
    (by simpa [hfI] using hf))
  -- dst[Cell] := Value or -Value
  cases neg
  · refine ⟨?_, by simpa [hval, hdI, hdV, hdst, hq] using h⟩
    simp [hdI, hdV, hdst, hq, Limits.Addr, abs_le]
    omega
  · refine ⟨?_, by simpa [hval, hdI, hdV, hdst, hq] using h⟩
    rw [abs_le] at hV
    simp [hdI, hdV, hdst, hq, Limits.Addr, abs_le]
    omega

end parts

/-! ## The data and the memory -/

/-- The arguments of convFill, with the list X that stands at x. -/
structure Args : Type where
  t : ℕ
  N : ℕ
  s : ℕ
  F : ℤ
  x : ℕ
  ab : ℕ
  bc : ℕ
  ac : ℕ
  X : List ℤ

/-- What convFill assumes: there is at least one row; the input lies below the three matrices, which
follow each other within the memory; V bounds the input and the filler; words hold addresses, V and
the indices. -/
structure Ctx (lim : Limits) (μ : ℕ → ℤ) (A : Args) (V : ℕ) : Prop where
  side : 1 ≤ A.t
  addr : (lim.space : ℤ) ≤ lim.word
  input : Seg μ A.x A.X
  len : A.X.length = A.N
  belowAB : A.x + A.N ≤ A.ab
  belowBC : A.ab + A.t * A.t ≤ A.bc
  belowAC : A.bc + A.t * A.t ≤ A.ac
  space : A.ac + A.t * A.t ≤ lim.space
  inputLe : AbsLe A.X V
  fillerLe : |A.F| ≤ V
  valueLe : (V : ℤ) ≤ lim.word
  indexLe : ((2 * (A.t * A.t) + A.s + 1 : ℕ) : ℤ) ≤ lim.word

/-- What convFill achieves: the three matrices stand in the memory, and no cell before the first or
after the last of them has changed. -/
structure Post (A : Args) (μ μ' : ℕ → ℤ) : Prop where
  segAB : Seg μ' A.ab (convAB A.t A.N A.F A.X)
  segBC : Seg μ' A.bc (convBC A.t A.N A.s A.F A.X)
  segAC : Seg μ' A.ac (convAC A.t A.N A.s A.F A.X)
  same : SameOutside μ μ' A.ab (A.ac + A.t * A.t - A.ab)

/-- The index into x for cell q of the second matrix: c t + s - b for row b and column c. -/
def Args.idxBC (A : Args) (q : ℕ) : ℤ := ((q % A.t : ℕ) : ℤ) * A.t + A.s - ((q / A.t : ℕ) : ℤ)

/-- The index into x for cell q of the third matrix: (a + c) t + s for row a and column c. -/
def Args.idxAC (A : Args) (q : ℕ) : ℤ := (((q / A.t : ℕ) : ℤ) + ((q % A.t : ℕ) : ℤ)) * A.t + A.s

/-- The memory after q rounds: the first q cells of each matrix have been written. -/
def Args.filled (A : Args) (μ : ℕ → ℤ) (q : ℕ) : ℕ → ℤ :=
  wrote (wrote (wrote μ A.ab (fun i => cellOr A.N A.F A.X i) q)
    A.bc (fun i => cellOr A.N A.F A.X (A.idxBC i)) q)
    A.ac (fun i => -cellOr A.N (-A.F) A.X (A.idxAC i)) q

/-- The local variables before round q; z and w are what the last round has left in Index and
Value. -/
abbrev Args.locals (A : Args) (q : ℕ) (z w : ℤ) : List ℤ :=
  [A.t, A.N, A.s, A.F, A.x, A.ab, A.bc, A.ac, (q / A.t : ℕ), (q % A.t : ℕ), q, z, w, -A.F,
    (A.t * A.t : ℕ)]

section memory

variable {μ : ℕ → ℤ} {A : Args} {V q : ℕ}

/-- One round writes cell q of each matrix. -/
private theorem filled_succ (C : Ctx lim μ A V) (hq : q < A.t * A.t) :
    Function.update (Function.update (Function.update (A.filled μ q)
      (A.ab + q) (cellOr A.N A.F A.X q)) (A.bc + q) (cellOr A.N A.F A.X (A.idxBC q)))
      (A.ac + q) (-cellOr A.N (-A.F) A.X (A.idxAC q)) = A.filled μ (q + 1) := by
  obtain ⟨hBC, hAC⟩ := And.intro C.belowBC C.belowAC
  have offBC : A.ab + q < A.bc ∨ A.bc + q ≤ A.ab + q := by omega
  have offAC (y : ℕ) (hy : y ≤ A.bc + q) : y < A.ac ∨ A.ac + q ≤ y := by omega
  unfold Args.filled
  rw [update_wrote (offAC _ (by omega)), update_wrote offBC, wrote_succ,
    update_wrote (offAC _ le_rfl), wrote_succ, wrote_succ]

/-- No cell before the first matrix or after the last one changes. -/
private theorem sameOutside_filled (C : Ctx lim μ A V) (hq : q ≤ A.t * A.t) :
    SameOutside μ (A.filled μ q) A.ab (A.ac + A.t * A.t - A.ab) := fun b hb => by
  obtain ⟨hBC, hAC⟩ := And.intro C.belowBC C.belowAC
  have off (dst : ℕ) (h₁ : A.ab ≤ dst) (h₂ : dst ≤ A.ac) : b < dst ∨ dst + q ≤ b := by
    unfold Outside at hb
    omega
  rw [Args.filled, wrote_rest (off _ (by omega) le_rfl), wrote_rest (off _ (by omega) (by omega)),
    wrote_rest (off _ le_rfl (by omega))]

/-- At the end the three matrices stand in the memory. -/
private theorem post_filled (C : Ctx lim μ A V) : Post A μ (A.filled μ (A.t * A.t)) where
  segAB i hi := by
    obtain ⟨hBC, hAC⟩ := And.intro C.belowBC C.belowAC
    rw [length_convAB] at hi
    rw [Args.filled, wrote_rest (by omega), wrote_rest (by omega), wrote_done hi]
    simp [convAB]
  segBC i hi := by
    have hAC := C.belowAC
    rw [length_convBC] at hi
    rw [Args.filled, wrote_rest (by omega), wrote_done hi]
    simp [convBC, Args.idxBC]
  segAC i hi := by
    rw [length_convAC] at hi
    rw [Args.filled, wrote_done hi]
    simp [convAC, Args.idxAC]
  same := sameOutside_filled C le_rfl

/-- The input is still there after q rounds. -/
private theorem inputAt_filled (C : Ctx lim μ A V) (hq : q ≤ A.t * A.t) :
    InputAt lim (A.filled μ q) A.x A.N A.X where
  seg := C.input.keep (by light_keep [sameOutside_filled C hq, C.len, C.belowAB])
  len := C.len
  space := by
    have hAB := C.belowAB
    have hBC := C.belowBC
    have hAC := C.belowAC
    have hspace := C.space
    omega
  addr := C.addr

/-- A write to a cell of the matrices leaves the input alone. -/
private theorem InputAt.write {μ' : ℕ → ℤ} (hX : InputAt lim μ' A.x A.N A.X) (C : Ctx lim μ A V)
    {b : ℕ} (hb : A.ab ≤ b) (w : ℤ) : InputAt lim (Function.update μ' b w) A.x A.N A.X :=
  { hX with seg := hX.seg.update_out (Or.inr (by have := C.len; have := C.belowAB; omega)) w }

/-- What is picked fits in a word. -/
private theorem abs_cellOr_le_word (C : Ctx lim μ A V) (z : ℤ) :
    |cellOr A.N A.F A.X z| ≤ lim.word ∧ |cellOr A.N (-A.F) A.X z| ≤ lim.word :=
  ⟨(abs_cellOr_le C.inputLe C.fillerLe z).trans C.valueLe,
    (abs_cellOr_le C.inputLe (by rw [abs_neg]; exact C.fillerLe) z).trans C.valueLe⟩

end memory

/-! ## The loop -/

section loop

variable {μ : ℕ → ℤ} {A : Args} {V q : ℕ}

/-- The row and the column of a cell q < t² are below t, so the products that the two index
expressions form lie between 0 and 2t². -/
private structure IndexBounds (t q : ℕ) : Prop where
  row : 0 ≤ (q : ℤ) / t ∧ (q : ℤ) / t < t
  col : 0 ≤ (q : ℤ) % t ∧ (q : ℤ) % t < t
  colSide : 0 ≤ (q : ℤ) % t * t ∧ (q : ℤ) % t * t ≤ t * t
  sumSide : 0 ≤ ((q : ℤ) / t + (q : ℤ) % t) * t ∧ ((q : ℤ) / t + (q : ℤ) % t) * t ≤ 2 * (t * t)
  side : (t : ℤ) ≤ t * t

private theorem indexBounds {t : ℕ} (hq : q < t * t) : IndexBounds t q := by
  have hrow : q / t < t := Nat.div_lt_of_lt_mul hq
  have hcol : q % t < t := Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by simp [h] at hq)
  exact ⟨by exact_mod_cast And.intro (Nat.zero_le _) hrow,
    by exact_mod_cast And.intro (Nat.zero_le _) hcol,
    by exact_mod_cast And.intro (Nat.zero_le _) (Nat.mul_le_mul_right t hcol.le),
    by exact_mod_cast And.intro (Nat.zero_le _) ((Nat.mul_le_mul_right t
      (show q / t + q % t ≤ 2 * t by omega)).trans_eq (Nat.mul_assoc ..)),
    by exact_mod_cast Nat.le_mul_self t⟩

/-- fillCells writes cell q of each matrix. -/
private theorem cells_runs {R : State → Prop} (C : Ctx lim μ A V) (hq : q < A.t * A.t) (z w : ℤ)
    (h : R ⟨frame (A.locals q (A.idxAC q) (cellOr A.N (-A.F) A.X (A.idxAC q))),
      A.filled μ (q + 1)⟩) :
    fillCells.Runs lim ⟨frame (A.locals q z w), A.filled μ q⟩ R := by
  obtain ⟨hrow, hcol, hcolSide, hsumSide, hside⟩ := indexBounds hq
  obtain ⟨hBC, hAC, hspace⟩ := And.intro C.belowBC (And.intro C.belowAC C.space)
  have hidx := C.indexLe
  have hX := inputAt_filled C hq.le
  rw [← filled_succ C hq] at h
  unfold fillCells
  -- ab[q] := x[q] or F
  refine .seq (put_runs (q : ℤ) A.ab q ?_ hX (by omega) (abs_cellOr_le_word C _).1)
  -- bc[q] := x[c t + s - b] or F, for row b and column c
  refine .seq (put_runs (A.idxBC q) A.bc q ?_ (hX.write C (by omega) _) (by omega)
    (abs_cellOr_le_word C _).1 (by light_side [Args.idxBC]))
  -- ac[q] := -(x[(a + c) t + s] or -F), for row a and column c
  exact put_runs (A.idxAC q) A.ac q h ((hX.write C (by omega) _).write C (by omega) _) (by omega)
    (abs_cellOr_le_word C _).2 (by light_side [Args.idxAC])

/-- The invariant of the loop: before round q the counters stand at cell q, and the first q cells of
each matrix have been written. -/
def LoopInv (A : Args) (μ : ℕ → ℤ) (q : ℕ) (σ : State) : Prop :=
  ∃ z w : ℤ, σ = ⟨frame (A.locals q z w), A.filled μ q⟩

/-- Round q: cell q of each matrix is written, and the counters move on to cell q + 1. -/
private theorem round_spec (C : Ctx lim μ A V) (hq : q < A.t * A.t) (z w : ℤ) :
    Ends lim P d fillRound ⟨frame (A.locals q z w), A.filled μ q⟩ fillRound.blockCost
      (LoopInv A μ (q + 1)) := by
  have hidx := C.indexLe
  have hside : A.t ≤ A.t * A.t := Nat.le_mul_self _
  unfold fillRound
  -- the three cells
  refine Ends.next _ (Ends.block (cells_runs C hq z w ?_) le_rfl)
  -- Cell := Cell + 1
  refine Ends.setToThen ((q + 1 : ℕ) : ℤ) ?_ (by light_side) (by simp [nextPair])
  -- on to the next row and column
  exact Ends.nextPair ⟨_, _, rfl⟩ C.side (by omega) (by omega) rfl rfl rfl
    (hT := by simp [nextPair])

end loop

end ConvFill

/-- **convFill** writes the three matrices of instance number s, changes no cell before the first or
after the last of them, and takes O(t²) steps. -/
theorem convFill_meets {p : ℕ} (hp : P[p]? = some convFillBody) {μ : ℕ → ℤ} {A : Args} {V : ℕ}
    (C : Ctx lim μ A V) :
    Meets lim P p d [A.t, A.N, A.s, A.F, A.x, A.ab, A.bc, A.ac] μ (convFillTime A.t)
      fun _ μ' => Post A μ μ' := by
  have hidx := C.indexLe
  have hF := abs_le.1 (C.fillerLe.trans C.valueLe)
  refine .of_body hp ?_
  unfold convFillBody convFillTime
  -- NegFiller := 0 - Filler; Area := Side * Side
  light_set (-A.F)
  light_set (A.t * A.t : ℕ)
  -- Row := 0; Col := 0; Cell := 0
  light_set 0
  light_set 0
  light_set 0
  -- while Cell < Area
  refine Ends.whileConst (LoopInv A μ) (A.t * A.t) fillRound.blockCost ?start ?round ?done
    (by simp [fillRound, fillCells, putStmt, pickStmt, nextPair]; omega)
  case start => exact ⟨0, 0, by simp [Args.filled, wrote_zero, Args.locals]⟩
  case round =>
    rintro q _ hq ⟨z, w, rfl⟩
    exact ⟨by light_side, by light_side, round_spec C hq z w⟩
  case done =>
    rintro _ ⟨z, w, rfl⟩
    exact ⟨by light_side, by light_side, post_filled C⟩

end Light.Sec3

end
end

section

/-!
# Convolution-3SUM from Exact Triangle: the host

Theorem 21(a), after [VW13, Theorem 4.3]: whether an array of N integers is a yes-instance of
Convolution-3SUM is decided by asking O(√N) times whether there is a zero triangle, each time in an
instance with O(√N) vertices in each part whose weights are entries of the array, up to sign, or a
filler. c3(N, U, x, fr) computes t = ⌊√N⌋ + 1 and runs an arbitrary solver of Exact Triangle once
for each of the 2t instances, which have t vertices in each part and weights of absolute value at
most 2U + 1.  The three matrices of the current instance are written at the free pointer.  There is
no early exit.

One round writes instance s and asks the solver (`round_spec`); after s rounds the local Found says
whether one of the first s instances has a zero triangle.  By `convolution3SUM_vecOf_iff` the answer
after 2t rounds is the answer to Convolution-3SUM (`c3_spec`).  The need of the host is polynomially
bounded if the solver's is (`polyNeed_c3Need`).  The host with its time and its need is `isHost_c3`.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

/-! ## The program -/

namespace ConvHost

/-- The local variables of c3: the arguments N (Len; as local 0 it also takes the result), U
(Bound), x (Input), fr (Free); then t (Side), the number s of the instance (Inst), the answer so far
(Found), the result of a call (Answer), t² (Area) and the filler 2U + 1 (Filler). -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Bound : ℕ := 1
@[inherit_doc Len] abbrev Input : ℕ := 2
@[inherit_doc Len] abbrev Free : ℕ := 3
@[inherit_doc Len] abbrev Side : ℕ := 4
@[inherit_doc Len] abbrev Inst : ℕ := 5
@[inherit_doc Len] abbrev Found : ℕ := 6
@[inherit_doc Len] abbrev Answer : ℕ := 7
@[inherit_doc Len] abbrev Area : ℕ := 8
@[inherit_doc Len] abbrev Filler : ℕ := 9

end ConvHost

open ConvHost

/-- One round: writes instance number Inst at the free pointer and asks the solver. -/
def c3Round (pET pFill : ℕ) : Stmt :=
  .call pFill [v Side, v Len, v Inst, v Filler, v Input, v Free, v Free +' v Area,
    v Free +' k 2 *' v Area] Answer ;;
  .call pET [v Side, v Filler, v Free, v Free +' v Area, v Free +' k 2 *' v Area,
    v Free +' k 3 *' v Area] Answer ;;
  .ite (v Answer =' k 1) (.set Found (k 1)) .skip

/-- c3(N, U, x, fr), over the procedures pET (a solver of Exact Triangle), pSqrt (the integer square
root) and pFill (convFill).  The result is returned in local 0. -/
def c3Body (pET pSqrt pFill : ℕ) : Stmt :=
  .call pSqrt [v Len] Side ;;
  .set Side (v Side +' k 1) ;;
  .set Area (v Side *' v Side) ;;
  .set Filler (k 2 *' v Bound +' k 1) ;;
  .set Found (k 0) ;;
  .for Inst (k 2 *' v Side) (c3Round pET pFill) ;;
  .set Len (v Found)

/-- The time of one round: it writes 3t² cells and runs the solver on t vertices per part with the
bound 2U + 1. -/
def c3RoundTime (T : ℕ → ℕ → ℕ) (t U : ℕ) : ℕ := convFillTime t + 40 + T t (2 * U + 1)

/-- The time of the host: the square root, and 2t rounds with t = ⌊√N⌋ + 1. -/
def c3Time (T : ℕ → ℕ → ℕ) (N U : ℕ) : ℕ :=
  18 * Nat.sqrt N + 41 + 2 * (Nat.sqrt N + 1) * (c3RoundTime T (Nat.sqrt N + 1) U + 10)

/-- The need of the host: 3t² cells more than the solver, one level of calls more, and words for the
square root (3N + 4), the filler (2U + 1) and the indices (2t² + 2t). -/
def c3Need (r : ℕ → ℕ → Need) (N U : ℕ) : Need where
  word := (r (Nat.sqrt N + 1) (2 * U + 1)).word + 3 * N + 2 * U +
    2 * ((Nat.sqrt N + 1) * (Nat.sqrt N + 1)) + 2 * (Nat.sqrt N + 1) + 5
  cells := 3 * ((Nat.sqrt N + 1) * (Nat.sqrt N + 1)) + (r (Nat.sqrt N + 1) (2 * U + 1)).cells
  depth := (r (Nat.sqrt N + 1) (2 * U + 1)).depth + 1

namespace ConvHost

/-! ## One round -/

/-- What the host assumes about the program: it begins with the solver's program and holds the two
helpers. -/
structure Ctx (P R : Program) (pET pSqrt pFill : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need) : Prop where
  sol : Solves etTask P pET T r
  sqrt : (P ++ R)[pSqrt]? = some sqrtBody
  fill : (P ++ R)[pFill]? = some convFillBody

/-- What the rounds assume: the input lies below the free pointer, N < t², and the limits allow for
the need of the host, written with t. -/
structure Ready (lim : Limits) (r : ℕ → ℕ → Need) (d : ℕ) (x : VecInst) (μ : ℕ → ℤ) (fr t : ℕ) :
    Prop where
  pre : x.Pre μ fr
  lenLt : x.N < t * t
  word : ((r t (2 * x.U + 1)).word : ℤ) + 3 * x.N + 2 * x.U + 2 * (t * t) + 2 * t + 5 ≤ lim.word
  cells : fr + (3 * (t * t) + (r t (2 * x.U + 1)).cells) ≤ lim.space
  addr : (lim.space : ℤ) ≤ lim.word
  depth : d + ((r t (2 * x.U + 1)).depth + 1) ≤ lim.depth

/-- The arguments of convFill for instance number s: the three matrices follow each other at the
free pointer, and the filler is 2U + 1. -/
def fillArgs (x : VecInst) (fr t s : ℕ) : ConvFill.Args :=
  ⟨t, x.N, s, 2 * x.U + 1, x.a, fr, fr + t * t, fr + 2 * (t * t), x.X⟩

/-- Instance number s of the reduction, at the free pointer. -/
def inst (x : VecInst) (fr t s : ℕ) : TriInst :=
  ⟨t, 2 * x.U + 1, fr, fr + t * t, fr + 2 * (t * t), convAB t x.N (2 * x.U + 1) x.X,
    convBC t x.N s (2 * x.U + 1) x.X, convAC t x.N s (2 * x.U + 1) x.X⟩

/-- Instance number s has a zero triangle. -/
def Hit (x : VecInst) (t s : ℕ) : Prop :=
  (triOf t (inst x 0 t s).AB (inst x 0 t s).BC (inst x 0 t s).AC).HasZeroTriangle

/-- The local variables in round s. -/
abbrev locals (x : VecInst) (fr t s : ℕ) (found res : ℤ) : List ℤ :=
  [x.N, x.U, x.a, fr, t, s, found, res, (t * t : ℕ), 2 * x.U + 1]

variable {P R : Program} {pET pSqrt pFill : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need} {lim : Limits}
  {d : ℕ} {x : VecInst} {μ μ' : ℕ → ℤ} {fr t s : ℕ}

/-- There is at least one vertex per part. -/
private theorem Ready.one_le (H : Ready lim r d x μ fr t) : 1 ≤ t :=
  Nat.pos_of_ne_zero fun h => by simpa [h] using H.lenLt

/-- The numbers of the input are bounded by 2U + 1. -/
private theorem Ready.input_le (H : Ready lim r d x μ fr t) : AbsLe x.X ((2 * x.U + 1 : ℕ) : ℤ) :=
  fun e he => (H.pre.le e he).trans (by push_cast; omega)

/-- The filler is bounded by 2U + 1. -/
private theorem abs_filler_le (x : VecInst) : |2 * (x.U : ℤ) + 1| ≤ ((2 * x.U + 1 : ℕ) : ℤ) := by
  rw [abs_of_nonneg (by positivity)]
  push_cast
  exact le_rfl

/-- convFill can be called in every round. -/
private theorem fill_ctx (H : Ready lim r d x μ fr t) (hk : Kept μ μ' fr) (hs : s < 2 * t) :
    ConvFill.Ctx lim μ' (fillArgs x fr t s) (2 * x.U + 1) where
  side := H.one_le
  addr := H.addr
  input := H.pre.seg.of_sameOn hk fun i hi => by have := H.pre.below; have := H.pre.len; omega
  len := H.pre.len
  belowAB := H.pre.below
  belowBC := le_rfl
  belowAC := by simp only [fillArgs]; omega
  space := by have := H.cells; simp only [fillArgs]; omega
  inputLe := H.input_le
  fillerLe := abs_filler_le x
  valueLe := by have := H.word; have := mul_self_nonneg (t : ℤ); push_cast; omega
  indexLe := by have := H.word; simp only [fillArgs]; push_cast; omega

/-- After convFill the instance lies in the memory. -/
private theorem inst_pre {μ₁ : ℕ → ℤ} (H : Ready lim r d x μ fr t)
    (hpost : ConvFill.Post (fillArgs x fr t s) μ' μ₁) :
    (inst x fr t s).Pre μ₁ (fr + 3 * (t * t)) where
  n_pos := H.one_le
  U_pos := by simp [inst]
  lenAB := by simp [inst]
  lenBC := by simp [inst]
  lenAC := by simp [inst]
  segAB := hpost.segAB
  segBC := hpost.segBC
  segAC := hpost.segAC
  leAB := abs_convAB_le H.input_le (abs_filler_le x)
  leBC := abs_convBC_le H.input_le (abs_filler_le x)
  leAC := abs_convAC_le H.input_le (abs_filler_le x)
  belowAB := by simp only [inst]; omega
  belowBC := by simp only [inst]; omega
  belowAC := by simp only [inst]; omega

/-- The limits allow for the solver, after the three matrices and one level of calls down. -/
private theorem solver_ok (H : Ready lim r d x μ fr t) :
    (r t (2 * x.U + 1)).Ok lim (fr + 3 * (t * t)) (d + 1) where
  word := by have := H.word; have := mul_self_nonneg (t : ℤ); omega
  cells := by have := H.cells; omega
  space := H.addr
  depth := by have := H.depth; omega

/-- **One round**: if Found says whether one of the instances before s has a zero triangle, then
afterwards it says so of the instances up to s.  No cell below the free pointer changes. -/
private theorem round_spec (C : Ctx P R pET pSqrt pFill T r) (H : Ready lim r d x μ fr t)
    (hk : Kept μ μ' fr) (hs : s < 2 * t) (res : ℤ) :
    Ends lim (P ++ R) d (c3Round pET pFill)
      ⟨frame (locals x fr t s (flag (∃ s' < s, Hit x t s')) res), μ'⟩ (c3RoundTime T t x.U)
      fun σ' => ∃ (res' : ℤ) (μ'' : ℕ → ℤ),
        σ' = ⟨frame (locals x fr t s (flag (∃ s' < s + 1, Hit x t s')) res'), μ''⟩ ∧
          Kept μ μ'' fr := by
  obtain ⟨hword, hcells, haddr, hdepth⟩ := And.intro H.word (And.intro H.cells
    (And.intro H.addr H.depth))
  have harea := mul_self_nonneg (t : ℤ)
  unfold c3Round c3RoundTime
  -- Answer := convFill(t, N, s, 2U + 1, x, fr, fr + t², fr + 2t²)
  refine Ends.callToThen (T' := convFillTime t) (convFill_meets C.fill (fill_ctx H hk hs)) ?_
    (by light_side [fillArgs])
  rintro - μ₁ hpost
  -- Answer := et(t, 2U + 1, fr, fr + t², fr + 2t², fr + 3t²)
  refine Ends.callToThen (T' := T t (2 * x.U + 1)) (C.sol.meets R (inst x fr t s) (fr + 3 * (t * t))
    (inst_pre H hpost) (solver_ok H)) ?_ (by light_side [etTask, inst])
  rintro res' μ₂ ⟨hres, hk₂⟩
  replace hres : res' = flag (Hit x t s) := hres
  -- both calls write only from the free pointer on
  have hkept : Kept μ μ₂ fr := (hk.then hpost.same fun b hb => ⟨hb, Or.inl hb⟩).then hk₂
    fun b hb => ⟨hb, by omega⟩
  -- if Answer = 1
  refine Ends.iteLast (fun hyes => ?_) (fun hno => ?_)
  · -- Found := 1
    have hit : Hit x t s := flag_eq_one_iff.1 (by simpa [hres] using hyes)
    exact Ends.setTo 1
      ⟨res', μ₂, by rw [flag_of (Nat.exists_lt_succ_right.2 (Or.inr hit))]; rfl, hkept⟩
  · have miss : ¬ Hit x t s := fun hit => hno (by simp [hres, flag_of hit])
    exact Ends.skip
      ⟨res', μ₂, by rw [flag_congr (Nat.exists_lt_succ_right.trans (or_iff_left miss))]; rfl, hkept⟩

/-! ## The host -/

/-- The invariant of the loop: before round s, Found says whether one of the instances before s has
a zero triangle, and no cell below the free pointer has changed. -/
def LoopInv (x : VecInst) (μ : ℕ → ℤ) (fr t s : ℕ) (σ : State) : Prop :=
  ∃ (res : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (locals x fr t s (flag (∃ s' < s, Hit x t s')) res), μ'⟩ ∧ Kept μ μ' fr

/-- The need of the host allows for the rounds. -/
private theorem ready (hpre : x.Pre μ fr) (hok : (c3Need r x.N x.U).Ok lim fr d) :
    Ready lim r d x μ fr (Nat.sqrt x.N + 1) where
  pre := hpre
  lenLt := Nat.lt_succ_sqrt x.N
  word := by have := hok.word; simp only [c3Need] at this; push_cast at this ⊢; omega
  cells := hok.cells
  addr := hok.space
  depth := hok.depth

end ConvHost

open ConvHost in
/-- **The host is correct**, in every program that begins with the solver's and contains the two
helpers. -/
private theorem c3_spec {P R : Program} {pET pSqrt pFill : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
    (C : Ctx P R pET pSqrt pFill T r) {lim : Limits} {d : ℕ} {x : VecInst} {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : x.Pre μ fr) (hok : (c3Need r x.N x.U).Ok lim fr d) :
    Ends lim (P ++ R) d (c3Body pET pSqrt pFill) ⟨frame [(x.N : ℤ), x.U, x.a, fr], μ⟩
      (c3Time T x.N x.U) fun σ' =>
        σ'.loc 0 = flag (Convolution3SUM (vecOf x.N x.X)) ∧ Kept μ σ'.mem fr := by
  have H := ready hpre hok
  unfold c3Time
  have hroot : Nat.sqrt x.N ≤ x.N := Nat.sqrt_le_self _
  obtain ⟨t, ht⟩ : ∃ t, t = Nat.sqrt x.N + 1 := ⟨_, rfl⟩
  rw [← ht] at H ⊢
  obtain ⟨hword, hdepth⟩ := And.intro H.word H.depth
  have harea := mul_self_nonneg (t : ℤ)
  unfold c3Body
  -- Side := sqrt(N)
  light_call (sqrt_meets (K := x.N) C.sqrt μ (by push_cast; omega)) with _ μ₀ ⟨rfl, hμ⟩
  obtain rfl := hμ.symm
  -- Side := Side + 1; Area := Side * Side; Filler := 2 * Bound + 1; Found := 0
  light_set t
  light_set (t * t : ℕ)
  light_set (2 * (x.U : ℤ) + 1)
  light_set 0
  -- for Inst < 2 * Side
  refine Ends.next _ (Ends.for (LoopInv x μ fr t) (2 * t) (c3RoundTime T t x.U)
    ?start ?round ?done ?bound (hT := le_rfl))
  case start =>
    exact ⟨0, μ, by simp [update_frame_setLocal, locals, flag_of_not], SameOn.refl⟩
  case round =>
    rintro s _ hs - ⟨res, μ', rfl, hk⟩
    refine (round_spec C H hk hs res).mono le_rfl ?_
    rintro _ ⟨res', μ'', rfl, hk'⟩
    exact ⟨rfl, res', μ'', by simp [update_frame_setLocal, locals], hk'⟩
  case done =>
    rintro _ - ⟨res, μ', rfl, hk⟩
    -- Len := Found: the result
    exact Ends.setTo (flag (∃ s' < 2 * t, Hit x t s'))
      ⟨flag_congr (convolution3SUM_vecOf_iff hpre.N_pos H.lenLt (by positivity) hpre.le).symm, hk⟩
  case bound =>
    rintro s _ - - ⟨res, μ', rfl, -⟩
    exact ⟨by light_side, by simp⟩

/-! ## The need is polynomially bounded -/

/-- The need of the host is polynomially bounded if the need of the solver is. -/
private theorem polyNeed_c3Need {r : ℕ → ℕ → Need} (hr : PolyNeed r) : PolyNeed (c3Need r) := by
  unfold c3Need
  poly_need [hr.word, hr.cells, hr.depth]

/-- **Convolution-3SUM from Exact Triangle**: the host makes a solver of Convolution-3SUM from every
solver of Exact Triangle. -/
theorem isHost_c3 : IsHost etTask c3Task c3Time c3Need := by
  refine ⟨fun P p T r hsol => ?_, fun r hr => polyNeed_c3Need hr⟩
  refine ⟨[sqrtBody, convFillBody, c3Body p P.length (P.length + 1)], P.length + 2,
    c3Body p P.length (P.length + 1), by simp, ?_⟩
  intro R lim d x μ fr hpre hok
  rw [List.append_assoc]
  exact c3_spec ⟨hsol, by simp, by simp⟩ hpre hok

end Light.Sec3

end
end

section

/-!
# Convolution-3SUM from Exact Triangle: the claim

Theorem 21(a), after [VW13, Theorem 4.3].  The arithmetic that turns the
host `isHost_c3` into the transfer of running times: if Exact Triangle is solved in time T, then
Convolution-3SUM on N numbers of absolute value at most u is solved in time
O(N^{3/2}) (1 + log u) + 2 (⌊√N⌋ + 1) T(⌊√N⌋ + 1, 3u) (`c3_solvedIn_explicit`,
`claim_VW13_Theorem_4_3`).

The host's own work is a cubic polynomial in ⌊√N⌋ (`exists_c3Own_le`), and the instances have
⌊√N⌋ + 1 ≤ 2 √N vertices per part (`natSqrt_succ_le`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp

/-- `⌊√N⌋ + 1 ≤ 2 N^{1/2}` for `N ≥ 1`. -/
theorem natSqrt_succ_le {N : ℕ} (hN : 1 ≤ N) :
    ((Nat.sqrt N + 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  have hfloor : ((Nat.sqrt N : ℕ) : ℝ) ≤ Real.sqrt N := Real.nat_sqrt_le_real_sqrt
  have hone : (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast hN)
  push_cast
  linarith

/-- `⌊√N⌋ + 1 = O(N^{1/2})`. -/
private theorem isBigOPow_natSqrt_succ :
    IsBigOPow (fun N : ℕ => ((Nat.sqrt N + 1 : ℕ) : ℝ)) (1 / 2) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact natSqrt_succ_le hN

/-- The host's own work: its time over a solver that takes no time. -/
def c3Own (N : ℕ) : ℕ := c3Time (fun _ _ => 0) N 0

/-- The time of the host is its own work and 2 (⌊√N⌋ + 1) runs of the solver. -/
theorem c3Time_eq (T : ℕ → ℕ → ℕ) (N U : ℕ) :
    c3Time T N U = c3Own N + 2 * (Nat.sqrt N + 1) * T (Nat.sqrt N + 1) (2 * U + 1) := by
  unfold c3Own c3Time c3RoundTime
  ring

/-- The host's own work is a cubic polynomial in ⌊√N⌋, so it is O(N^{3/2}). -/
theorem exists_c3Own_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → (c3Own N : ℝ) ≤ C * (N : ℝ) ^ (3 / 2 : ℝ) := by
  -- powers of 2 √N
  let s : Scale ℕ (Fin 1) := .ofBases (1 ≤ ·) (fun _ N => 2 * (N : ℝ) ^ (1 / 2 : ℝ)) fun _ N hN =>
    le_trans (by exact_mod_cast Nat.le_add_left 1 (Nat.sqrt N)) (natSqrt_succ_le hN)
  have hside : s.SoftO (fun N => Nat.sqrt N + 1) _ := .of_le_base 0 fun _ hN => natSqrt_succ_le hN
  have hown : s.SoftO c3Own ![3] := by
    unfold c3Own c3Time c3RoundTime convFillTime
    growth [hside, hside.of_le fun N _ => Nat.le_succ (Nat.sqrt N)]
  obtain ⟨C, hC, hle⟩ := hown.dominated fun _ _ => rfl
  refine ⟨C * 8, by positivity, fun N hN => (hle N hN).trans_eq ?_⟩
  have hpow : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 3 = (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul N.cast_nonneg]
    norm_num
  simp only [Scale.mon, s, Scale.ofBases, Fin.prod_univ_one, Matrix.cons_val_zero, mul_pow, hpow]
  ring

/-- Convolution-3SUM from Exact Triangle, with the explicit bound, where C is the constant of the
host's own work.  The weights of the instances are bounded by 2U + 1 ≤ 3u, because 1 ≤ U ≤ u.  The
factor 1 + log u is not needed here; it is the form in which the claim is stated. -/
theorem c3_solvedIn_explicit {C : ℝ} (hC : 0 ≤ C)
    (hown : ∀ N : ℕ, 1 ≤ N → (c3Own N : ℝ) ≤ C * (N : ℝ) ^ (3 / 2 : ℝ)) {T : ℕ → ℝ → ℝ}
    (hT : SolvedIn etTask T) :
    SolvedIn c3Task fun N u => C * (N : ℝ) ^ (3 / 2 : ℝ) * (1 + logU u) +
      2 * ((Nat.sqrt N + 1 : ℕ) : ℝ) * T (Nat.sqrt N + 1) (3 * u) := by
  refine isHost_c3.solvedIn hT fun Tn hTn N U u hN hU hu => ?_
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hsolver : (Tn (Nat.sqrt N + 1) (2 * U + 1) : ℝ) ≤ T (Nat.sqrt N + 1) (3 * u) :=
    hTn _ _ _ (by omega) (by omega) (by push_cast; linarith)
  have hlog : 0 ≤ logU u := Real.log_nonneg (le_trans (by norm_num) (le_max_right u 2))
  rw [c3Time_eq]
  push_cast
  -- the host's own work, and 2 (⌊√N⌋ + 1) runs of the solver
  exact add_le_add ((hown N hN).trans (le_mul_of_one_le_right (by positivity) (by linarith)))
    (mul_le_mul_of_nonneg_left hsolver (by positivity))

/-- [VW13, Theorem 4.3] for programs of the light language: Convolution-3SUM from Exact Triangle. -/
theorem claim_VW13_Theorem_4_3 : Claim.VW13_Theorem_4_3 lightModel :=
  let ⟨C, hC, hown⟩ := exists_c3Own_le
  ⟨3, fun N => C * (N : ℝ) ^ (3 / 2 : ℝ), fun N => 2 * ((Nat.sqrt N + 1 : ℕ) : ℝ),
    fun N => Nat.sqrt N + 1, by norm_num,
    IsBigOPow.isPowLittleO (Asymptotics.isBigO_const_mul_self _ _ _),
    isBigOPow_natSqrt_succ.const_mul_left 2, isBigOPow_natSqrt_succ, fun N _ => Nat.le_add_left 1 _,
    fun _ hT => c3_solvedIn_explicit hC hown hT⟩

end Light.Sec3

end
end
