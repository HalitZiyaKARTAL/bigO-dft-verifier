module

public import Mathlib.Tactic.Linarith
public import Submission.M32
public import Submission.M34
public import Submission.M35
public import Submission.M39
public import Submission.M46
public import Submission.M47
public import Submission.M51
public import Submission.M7

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# The block of Theorem 30: the directory, sizes and limits

Facts about the memory map and the invariant DSReady that the preprocessing and the query (proof of
Theorem 30) share.

* `dir_cell` gives a cell of the directory.
* The roots fill their area and the tries fit into theirs (`length_dsTries_roots`,
  `length_dsTries_le`).
* The limits: 10^L fits in a word (`Lim30.pow_le`), and the encoded numbers are at most 7^L U
  (`abs_enc_le`).
-/

public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {p : Sec2.Par} {t : ℕ} {hmL : p.m ≤ p.L} {aX aY b0 : ℕ}
  {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ} {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ} {U : ℤ}
  {μ μ' : ℕ → ℤ}

/-! ## The directory -/

/-- A cell of the directory. -/
theorem dir_cell (h : Sec2.SharedReadyP p hmL aX aY b0 X Y μ) {j : ℕ} (hj : j < 31) :
    μ (b0 + j) = (((Sec2.dirList p aX aY b0).getD j 0 : ℕ) : ℤ) :=
  h.dir.read (by simpa [Sec2.dirList] using hj)

/-! ## Sizes and limits -/

/-- The number of roots: one for each tile. -/
theorem length_dsTries_roots (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L)
    (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ) (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) :
    (dsTries p t hmL X Y).roots.length = p.nB * p.nB := by
  unfold dsTries
  rw [length_roots_allTries, length_tileList]

/-- The trie array fits into the trie area. -/
theorem length_dsTries_le (p : Sec2.Par) (t : ℕ) (hmL : p.m ≤ p.L)
    (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ) (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) :
    (dsTries p t hmL X Y).cells.length ≤ trieCap p t := by
  unfold dsTries trieCap
  have hle := length_allTries_le p.L p.m t (tileList p.nB (encRow p hmL X) (encCol p hmL Y))
  rwa [length_tileList] at hle

/-- The number 10^L of leaves fits in a word. -/
theorem Lim30.pow_le (h : Lim30 lim p t b0 U) : (10 : ℤ) ^ p.L ≤ lim.word := by
  refine le_trans ?_ h.pow
  push_cast
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- Proof of Theorem 30, "Word size": the encoded numbers are at most 7^L U in absolute value. -/
theorem abs_enc_le (hmL : p.m ≤ p.L) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (U : ℤ) (hU : 0 ≤ U) (hX : ∀ i j, |X i j| ≤ U)
    (hY : ∀ i j, |Y i j| ≤ U) (β β' : ℕ) :
    (∀ τ, |encRow p hmL X β τ| ≤ 7 ^ p.L * U) ∧ ∀ τ, |encCol p hmL Y β' τ| ≤ 7 ^ p.L * U := by
  exact ⟨abs_encodingL_le (abs_bandArrayL_le (stdLayout hmL) hU hX β),
    abs_encodingR_le (abs_bandArrayR_le (stdLayout hmL) hU hY β')⟩

end Light.Sec4

end
end

section

/-!
# Section 4.4, the offline form: preprocess, then one query for each wanted position

Corollary 26: "Hence, for every set W of positions of an N × N matrix, the entries (XY)[I, J], (I,
J) ∈ W, can be computed deterministically in O(|W| D^{0.437} + N²/D^{0.063}) time". Its proof: "The
bound for a set W follows by asking |W| queries." Proof of Theorem 25: "ask one query for each
position of W"; for Corollary 32 the paper uses "the same argument", "With Corollary 31 in place of
Theorem 24".

offline32(N, D, w, U, x, y, wi, wj, out, fr) preprocesses the matrices at x and y (pre31, which uses
the cells from the free pointer fr on) and then asks one query for each of the w positions, whose
rows are at wi and whose columns are at wj; the answers go to out. The arguments are those of the
task `thinTask`. The text `offline32Body`, with the round `offlineAsk32` of its loop, serves all
rational parameters c and θ: they are in the body of the procedure pre31 (`pre31Body`).

A round adds one answer (`offlineAsk32_ends`), with the invariant `Answered` that the offline form
of Theorem 30 uses too, and the routine meets its specification `OfflineSpec32` for all parameters G
(`offline32_meets`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {G : RatParams} {N D₀ : ℕ} {X : Matrix (Fin N) (Fin D₀) ℤ}
  {Y : Matrix (Fin D₀) (Fin N) ℤ} {aX aY fr : ℕ} {U : ℤ} {μ μ' : ℕ → ℤ}

/-! ## The text -/

/-- The entry (XY)[I, J] for natural numbers I, J (0 outside the matrix). -/
def entryN {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ) (I J : ℕ) :
    ℤ :=
  if h : I < N ∧ J < N then (X * Y) ⟨I, h.1⟩ ⟨J, h.2⟩ else 0

namespace Offline32

/-- The locals of offline32. The first ten are its arguments: N, D, the number of positions, a bound
that is not used, the addresses of X, of Y, of the rows and of the columns of the wanted positions
and of the output, and the free pointer. Then come the number of the current position and the result
of a call. -/
abbrev Size : ℕ := 0
@[inherit_doc Size] abbrev Dim : ℕ := 1
@[inherit_doc Size] abbrev Count : ℕ := 2
@[inherit_doc Size] abbrev MatX : ℕ := 4
@[inherit_doc Size] abbrev MatY : ℕ := 5
@[inherit_doc Size] abbrev Rows : ℕ := 6
@[inherit_doc Size] abbrev Cols : ℕ := 7
@[inherit_doc Size] abbrev Out : ℕ := 8
@[inherit_doc Size] abbrev Free : ℕ := 9
@[inherit_doc Size] abbrev Pos : ℕ := 10
@[inherit_doc Size] abbrev Res : ℕ := 11

end Offline32

open Offline32 in
/-- One round of offline32: ask the query for the current position and store its answer. -/
def offlineAsk32 : Stmt :=
  .call Proc.query31 [M (v Rows +' v Pos), M (v Cols +' v Pos), v Size, v Dim, v MatX, v MatY,
    v Free] Res ;;
  .store (v Out +' v Pos) (v Res)

open Offline32 in
/-- offline32(N, D, w, U, x, y, wi, wj, out, fr): preprocess, then ask one query for each wanted
position and store its answer. -/
def offline32Body : Stmt :=
  .call Proc.pre31 [v Size, v Dim, v MatX, v MatY, v Free] Res ;;
  .for Pos (v Count) offlineAsk32

/-! ## What it does -/

/-- What a query needs depends only on the cells of X, of Y, and on the cells from fr on. -/
theorem ready31_congr (h : Ready31 G X Y aX aY fr μ)
    (hX : ∀ a, aX ≤ a → a < aX + N * D₀ → μ' a = μ a)
    (hY : ∀ a, aY ≤ a → a < aY + D₀ * N → μ' a = μ a) (hfr : ∀ a, fr ≤ a → μ' a = μ a) :
    Ready31 G X Y aX aY fr μ' := by
  refine ⟨fun i j => ?_, fun i j => ?_, fun hs => ?_, fun hl => ?_⟩
  · rw [hX _ (by omega) ?_]
    · exact h.matX i j
    · have := Nat.mul_add_le_mul i.isLt (le_refl D₀)
      have := j.isLt
      omega
  · rw [hY _ (by omega) ?_]
    · exact h.matY i j
    · have := Nat.mul_add_le_mul i.isLt (le_refl N)
      have := j.isLt
      omega
  · rw [hfr _ le_rfl]
    exact h.small hs
  · obtain ⟨h1, h2, h3⟩ := h.large hl
    refine ⟨by rw [hfr _ le_rfl]; exact h1, by rw [hfr _ (by omega)]; exact h2,
      dsReady_congr h3 fun a ha => hfr a ?_⟩
    unfold blockAt at ha
    omega

/-- The time of offline32: the preprocessing, and for each wanted position a query, the reading of
the position and the storing of the answer. -/
def tOffline32 (c : ℕ) (G : RatParams) (N D₀ w : ℕ) : ℕ :=
  tPre31 c G N D₀ + w * (tQuery31 G D₀ + 30) + 20

/-- **Where the input of offline32 stands**, beyond what `Input31` says: the matrices at aX and aY;
the two lists of indices, which are below N, and the output, all below the free pointer; and the
output meets neither the matrices nor the lists. -/
structure OfflineInput32 {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ)
    (aX aY aI aJ out fr : ℕ) (WI WJ : List ℕ) (μ : ℕ → ℤ) : Prop where
  matX : MatAt μ aX X
  matY : MatAt μ aY Y
  rows : SegN μ aI WI
  cols : SegN μ aJ WJ
  length_eq : WJ.length = WI.length
  rows_lt : ∀ I ∈ WI, I < N
  cols_lt : ∀ J ∈ WJ, J < N
  rows_le : aI + WI.length ≤ fr
  cols_le : aJ + WI.length ≤ fr
  out_le : out + WI.length ≤ fr
  out_matX : Apart out WI.length aX (N * D₀)
  out_matY : Apart out WI.length aY (D₀ * N)
  out_rows : Apart out WI.length aI WI.length
  out_cols : Apart out WI.length aJ WI.length

/-- offline32 writes the wanted entries of XY to out. Below fr it changes only the output; nothing
is assumed about the cells from fr on. -/
def OfflineSpec32 (lim : Limits) (P : Program) (c : ℕ) (G : RatParams) : Prop :=
  ∀ (N D₀ aX aY aI aJ out fr : ℕ) (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ)
    (U : ℤ) (u : ℤ) (μ : ℕ → ℤ) (WI WJ : List ℕ),
    Input31 lim G X Y aX aY fr U → OfflineInput32 X Y aX aY aI aJ out fr WI WJ μ →
    ∀ d, d + (G.L (logFour D₀) + 8) ≤ lim.depth → Meets lim P Proc.offline32 d
      [N, D₀, WI.length, u, aX, aY, aI, aJ, out, fr] μ (tOffline32 c G N D₀ WI.length)
      fun _ μ' => Seg μ' out ((WI.zip WJ).map fun q => entryN X Y q.1 q.2) ∧
        ∀ a < fr, (a < out ∨ out + WI.length ≤ a) → μ' a = μ a

/-- The specification holds for the program with more procedures appended. -/
theorem OfflineSpec32.append {c : ℕ} (h : OfflineSpec32 lim P c G) (R : Program) :
    OfflineSpec32 lim (P ++ R) c G :=
  fun N D₀ aX aY aI aJ out fr X Y U u μ WI WJ hg hin d hd =>
    (h N D₀ aX aY aI aJ out fr X Y U u μ WI WJ hg hin d hd).append R

/-- **One round**: the answer for position i joins the answers that are there. -/
theorem offlineAsk32_ends (hq : QuerySpec31 lim P G) {aI aJ out d : ℕ}
    {u : ℤ} {WI WJ : List ℕ} (hg : Input31 lim G X Y aX aY fr U)
    (hin : OfflineInput32 X Y aX aY aI aJ out fr WI WJ μ) (hd : d + 4 ≤ lim.depth) {i : ℕ}
    (hi : i < WI.length) (r : ℤ)
    (hinv : Answered (Ready31 G X Y aX aY fr) (· < fr) out
      ((WI.zip WJ).map fun q => entryN X Y q.1 q.2) μ i μ') :
    Ends lim P d offlineAsk32 ⟨frame [N, D₀, WI.length, u, aX, aY, aI, aJ, out, fr, i, r], μ'⟩
      (tQuery31 G D₀ + 20) fun σ' => ∃ (r' : ℤ) (μ'' : ℕ → ℤ),
        σ' = ⟨frame [N, D₀, WI.length, u, aX, aY, aI, aJ, out, fr, i, r'], μ''⟩ ∧
        Answered (Ready31 G X Y aX aY fr) (· < fr) out
          ((WI.zip WJ).map fun q => entryN X Y q.1 q.2) μ (i + 1) μ'' := by
  have hw := hg.lim.std.space_le
  have hspace := hg.lim.space
  have hfr3 := add_three_le_structEnd G N D₀ fr
  have hlen := hin.length_eq
  have hrows := hin.rows_le
  have hcols := hin.cols_le
  have hout := hin.out_le
  have hiJ : i < WJ.length := by omega
  have hIN : WI[i] < N := hin.rows_lt _ (List.getElem_mem hi)
  have hJN : WJ[i] < N := hin.cols_lt _ (List.getElem_mem hiJ)
  -- the two indices are still in place
  have hrow : μ' (aI + i) = ((WI[i] : ℕ) : ℤ) :=
    (hinv.read hin.rows (j := i) (by simpa using hi)
      (by rcases hin.out_rows with h | h <;> omega) (by omega)).trans (List.getElem_map _)
  have hcol : μ' (aJ + i) = ((WJ[i] : ℕ) : ℤ) :=
    (hinv.read hin.cols (j := i) (by simpa using hiJ)
      (by rcases hin.out_cols with h | h <;> omega) (by omega)).trans (List.getElem_map _)
  -- Res := query31(mem[Rows + Pos], mem[Cols + Pos], N, D, x, y, fr)
  refine Ends.callToThen (hq N D₀ aX aY fr X Y U μ' ⟨WI[i], hIN⟩ ⟨WJ[i], hJN⟩ hg hinv.ready _
    (by omega)) ?_
    (ha := by light_side [hrow, hcol])
  rintro _ μ₂ ⟨rfl, hready, hquery⟩
  -- mem[Out + Pos] := Res
  light_store (out + i) ((X * Y) ⟨WI[i], hIN⟩ ⟨WJ[i], hJN⟩)
  have hstep := hinv.step (by simpa [hlen] using hi) hquery (fun j hj => Or.inl (by omega))
    (fun a ha => Or.inl (by omega)) (ready31_congr hready
      (fun a h1 h2 => Function.update_of_ne (by rcases hin.out_matX with h | h <;> omega) _ _)
      (fun a h1 h2 => Function.update_of_ne (by rcases hin.out_matY with h | h <;> omega) _ _)
      fun a ha => Function.update_of_ne (by omega) _ _)
  rw [List.getElem_map, List.getElem_zip, entryN, dif_pos ⟨hIN, hJN⟩] at hstep
  exact ⟨_, _, rfl, hstep⟩

theorem offline32_meets {c : ℕ} (hP : P[Proc.offline32]? = some offline32Body)
    (hpre : PreSpec31 lim P c G) (hq : QuerySpec31 lim P G) : OfflineSpec32 lim P c G := by
  intro N D₀ aX aY aI aJ out fr X Y U u μ WI WJ hg hin
  refine fun d hd => ⟨offline32Body, hP, ?_⟩
  have hw := hg.lim.std.space_le
  have hspace := hg.lim.space
  have hfr3 := add_three_le_structEnd G N D₀ fr
  have hlen := hin.length_eq
  have hout := hin.out_le
  have hzip : (WI.zip WJ).length = WI.length := by simp [hlen]
  -- Res := pre31(N, D, x, y, fr)
  refine Ends.callToThen (hpre N D₀ aX aY fr X Y U μ hg hin.matX hin.matY _ (by omega)) ?_
    (hT := by simp [tOffline32]; omega)
  rintro r μ₁ ⟨hready, hblock⟩
  -- for Pos < Count: offlineAsk32
  refine Ends.for (fun i σ => ∃ (r : ℤ) (μ' : ℕ → ℤ),
      σ = ⟨frame [N, D₀, WI.length, u, aX, aY, aI, aJ, out, fr, i, r], μ'⟩ ∧
      Answered (Ready31 G X Y aX aY fr) (· < fr) out ((WI.zip WJ).map fun q => entryN X Y q.1 q.2) μ
        i μ')
    WI.length (tQuery31 G D₀ + 20) ?start ?round ?done ?bound
    (hT := by simp [tOffline32]; ring_nf; omega)
  case start =>
    exact ⟨r, μ₁, by rw [update_frame_setLocal]; rfl, hready, Seg.nil,
      SameOn.mono hblock fun a ha => Or.inl ha.2⟩
  case bound =>
    rintro i _ - - ⟨r, μ', rfl, -⟩
    simp
  case done =>
    rintro _ - ⟨r, μ', rfl, hinv⟩
    rw [← hzip, ← List.length_map (as := WI.zip WJ) fun q => entryN X Y q.1 q.2] at hinv
    refine ⟨hinv.all, fun a ha hoff => hinv.same a ⟨?_, ha⟩⟩
    simpa [hlen] using hoff
  case round =>
    rintro i _ hi - ⟨r, μ', rfl, hinv⟩
    refine (offlineAsk32_ends hq hg hin (by omega) hi r hinv).mono le_rfl ?_
    rintro _ ⟨r', μ'', rfl, hinv'⟩
    exact ⟨by simp, r', μ'', by rw [update_frame_setLocal]; rfl, hinv'⟩

end Light.Sec4

end
end

section

/-!
# Section 4.4, the offline form: the main procedure for the layout of the statements

The input is N, D, |W|, X, Y, the rows of the wanted positions, their columns (the problem
`thinProduct []`); the output follows the input, and the free pointer follows the output. The text
`offlineMain32Body` serves all rational parameters c and θ: it reads the sizes, computes the
addresses of Y, of the two lists of indices and of the output and the free pointer, and calls
offline32 (`offlineMain32_meets`). The input in the statements of the corollaries
(`ThinInstance.input`) is laid out as the procedure expects (`offlineLayout32_input`). offline32
enters through its specification `OfflineSpec32`.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec ThreeSumApsp.WordRam

/-! ## The text -/

namespace OfflineMain32

/-- The locals of offlineMain32: the answer (the two arguments are not used), then N, D, |W|, the
product N D, the addresses of Y, of the rows, of the columns and of the output, the free pointer,
and the result of the call. -/
abbrev Ans : ℕ := 0
@[inherit_doc Ans] abbrev Size : ℕ := 2
@[inherit_doc Ans] abbrev Dim : ℕ := 3
@[inherit_doc Ans] abbrev Count : ℕ := 4
@[inherit_doc Ans] abbrev Area : ℕ := 5
@[inherit_doc Ans] abbrev MatY : ℕ := 6
@[inherit_doc Ans] abbrev Rows : ℕ := 7
@[inherit_doc Ans] abbrev Cols : ℕ := 8
@[inherit_doc Ans] abbrev Out : ℕ := 9
@[inherit_doc Ans] abbrev Free : ℕ := 10
@[inherit_doc Ans] abbrev Res : ℕ := 11

end OfflineMain32

open OfflineMain32 in
/-- offlineMain32: read the sizes, compute the addresses, call offline32, answer 1. -/
def offlineMain32Body : Stmt :=
  .set Size (M (k 0)) ;; .set Dim (M (k 1)) ;; .set Count (M (k 2)) ;;
  .set Area (v Size *' v Dim) ;; .set MatY (k 3 +' v Area) ;; .set Rows (v MatY +' v Area) ;;
  .set Cols (v Rows +' v Count) ;; .set Out (v Cols +' v Count) ;; .set Free (v Out +' v Count) ;;
  .call Proc.offline32 [v Size, v Dim, v Count, k 0, k 3, v MatY, v Rows, v Cols, v Out, v Free]
    Res ;;
  .set Ans (k 1)

/-- The free pointer: behind the input and the output. -/
def offlineFree (N D₀ w : ℕ) : ℕ := 3 + 2 * (N * D₀) + 3 * w

/-- The answers of offline32 are the wanted entries. -/
theorem map_entryN {N D₀ : ℕ} (X : Matrix (Fin N) (Fin D₀) ℤ) (Y : Matrix (Fin D₀) (Fin N) ℤ)
    (W : List (Fin N × Fin N)) :
    (((W.map fun q => (q.1 : ℕ)).zip (W.map fun q => (q.2 : ℕ))).map fun q => entryN X Y q.1 q.2)
      = W.map fun q => (X * Y) q.1 q.2 := by
  rw [List.zip_map', List.map_map]
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp, entryN]
  rw [dif_pos ⟨q.1.isLt, q.2.isLt⟩]

/-! ## What it does -/

/-- The memory holds the input of the offline problem, without further parameters, from cell 0 on.
-/
structure OfflineLayout32 (x : ThinInstance) (μ : ℕ → ℤ) : Prop where
  cellN : μ 0 = x.N
  cellD : μ 1 = x.D
  cellW : μ 2 = x.W.length
  matX : MatAt μ 3 x.X
  matY : MatAt μ (3 + x.N * x.D) x.Y
  rows : Seg μ (3 + x.N * x.D + x.N * x.D) (x.W.map fun q => ((q.1 : ℕ) : ℤ))
  cols : Seg μ (3 + x.N * x.D + x.N * x.D + x.W.length) (x.W.map fun q => ((q.2 : ℕ) : ℤ))

/-- The input in the statements is laid out in this way. -/
theorem offlineLayout32_input (x : ThinInstance) : OfflineLayout32 x (memOf (x.input [])) :=
  ⟨rfl, rfl, rfl, thinInstance_matAt_X x [], thinInstance_matAt_Y x [], thinInstance_seg_rows x [],
    thinInstance_seg_cols x []⟩

/-- In this layout the input of offline32 stands as its specification asks, with the output behind
the input and the free pointer behind the output. -/
theorem OfflineLayout32.taskInput {x : ThinInstance} {μ : ℕ → ℤ} (h : OfflineLayout32 x μ) :
    OfflineInput32 x.X x.Y 3 (3 + x.N * x.D) (3 + x.N * x.D + x.N * x.D)
      (3 + x.N * x.D + x.N * x.D + x.W.length)
      (3 + x.N * x.D + x.N * x.D + x.W.length + x.W.length) (offlineFree x.N x.D x.W.length)
      (x.W.map fun q => (q.1 : ℕ)) (x.W.map fun q => (q.2 : ℕ)) μ := by
  have hlenI : (x.W.map fun q => (q.1 : ℕ)).length = x.W.length := List.length_map _
  have hDN : x.D * x.N = x.N * x.D := Nat.mul_comm _ _
  have hfr : offlineFree x.N x.D x.W.length = 3 + 2 * (x.N * x.D) + 3 * x.W.length := rfl
  exact
    { matX := h.matX, matY := h.matY
      rows := by simpa [SegN, List.map_map, Function.comp_def] using h.rows
      cols := by simpa [SegN, List.map_map, Function.comp_def] using h.cols
      length_eq := by simp
      rows_lt := fun I hI => by obtain ⟨q, -, rfl⟩ := List.mem_map.mp hI; exact q.1.isLt
      cols_lt := fun J hJ => by obtain ⟨q, -, rfl⟩ := List.mem_map.mp hJ; exact q.2.isLt
      rows_le := by omega, cols_le := by omega, out_le := by omega
      out_matX := Or.inr (by omega), out_matY := Or.inr (by omega)
      out_rows := Or.inr (by omega), out_cols := Or.inr (by omega) }

/-- **The main procedure** leaves the wanted entries behind the input and returns 1. -/
theorem offlineMain32_meets {lim : Limits} {P : Program} {c : ℕ} {G : RatParams}
    (hP : P[Proc.offlineMain32]? = some offlineMain32Body) (htask : OfflineSpec32 lim P c G)
    (x : ThinInstance) (hD : 1 ≤ x.D) (hN : 1 ≤ x.N) {U : ℤ} (hX : ∀ i j, |x.X i j| ≤ U)
    (hY : ∀ i j, |x.Y i j| ≤ U) (hlim : Lim31 lim G x.N x.D (offlineFree x.N x.D x.W.length) U)
    (hd : G.L (logFour x.D) + 10 ≤ lim.depth) {μ : ℕ → ℤ} (hμ : OfflineLayout32 x μ) :
    Meets lim P Proc.offlineMain32 1 [0, 0] μ (tOffline32 c G x.N x.D x.W.length + 52) fun r μ' =>
      r = 1 ∧ Seg μ' (3 + x.N * x.D + x.N * x.D + x.W.length + x.W.length)
        (x.W.map fun q => (x.X * x.Y) q.1 q.2) := by
  refine Meets.of_body hP ?_
  have hw := hlim.std.space_le
  have hconst := hlim.std.const_le
  have hspace := hlim.space
  have hfr3 := add_three_le_structEnd G x.N x.D (offlineFree x.N x.D x.W.length)
  have htaskInput := hμ.taskInput
  -- a name for the product N D
  obtain ⟨area, harea⟩ : ∃ area, area = x.N * x.D := ⟨_, rfl⟩
  rw [← harea] at htaskInput ⊢
  have hmul : (x.N : ℤ) * (x.D : ℤ) = area := by rw [harea]; push_cast; rfl
  have hfr : offlineFree x.N x.D x.W.length
      = 3 + area + area + x.W.length + x.W.length + x.W.length := by
    rw [harea]
    unfold offlineFree
    omega
  -- Size := mem[0] ; Dim := mem[1] ; Count := mem[2] ; Area := Size * Dim
  light_set x.N using hμ.cellN
  light_set x.D using hμ.cellD
  light_set x.W.length using hμ.cellW
  light_set area using hmul
  -- MatY := 3 + Area ; Rows := MatY + Area ; Cols := Rows + Count ; Out := Cols + Count
  light_set (3 + area : ℕ)
  light_set (3 + area + area : ℕ)
  light_set (3 + area + area + x.W.length : ℕ)
  light_set (3 + area + area + x.W.length + x.W.length : ℕ)
  -- Free := Out + Count
  light_set (offlineFree x.N x.D x.W.length : ℕ) using hfr
  -- Res := offline32(Size, Dim, Count, 0, 3, MatY, Rows, Cols, Out, Free)
  have hDN : x.D * x.N = area := by rw [harea, Nat.mul_comm]
  have hspec := htask x.N x.D 3 (3 + area) (3 + area + area) (3 + area + area + x.W.length)
    (3 + area + area + x.W.length + x.W.length) (offlineFree x.N x.D x.W.length) x.X x.Y U 0 μ
    (x.W.map fun q => (q.1 : ℕ)) (x.W.map fun q => (q.2 : ℕ))
    { one_le_D := hD, one_le_N := hN, lim := hlim, absX := hX, absY := hY
      belowX := by omega, belowY := by omega } htaskInput
  simp only [List.length_map, map_entryN] at hspec
  light_call (hspec _ (by omega)) with r μ' ⟨hanswers, -⟩
  -- Ans := 1
  light_set 1
  exact ⟨by simp, hanswers⟩

end Light.Sec4

end
end

section

/-!
# The pruned recursion: the pure side

What the program for Pruned (Section 2.4.2) needs to know about its model Spec.prunedList, which
works on increasing lists of codes.  A code is an output string read as a number with the digits 0
to 9: the digits 0 to 8 stand for the variables z_ij and the digit 9 for z₀.  The slice at the digit
z is sliceList n z l, the codes of l with first digit z, without that digit.

* The value that belongs to a code does not depend on the list in which the code is passed
  (`prunedValue`, `prunedList_eq_map`).
* The lists passed to the children are increasing lists of codes again, and the lengths add up
  (`segStart_ten`).
* Step (4): the result is made of the slices of the children's results (`prunedList_succ`).
* Step (2): the list of a child is the merge of the slice at the output variable of its term
  (`firstList`, empty for the term P₀) and the slice at z₀ (`childList_eq_mergeUnion`).
* The running time `prunedTime` follows the recursion of the program; it is built from the times of
  a round (`roundTime`) and of steps (3) and (4) (`childTime`).  It is at most a constant times
  prunedWork, one unit for each call and for each code passed to a call (`prunedTime_le`).  One
  round is `roundTime_le`, and the ten rounds are added up by `sum_helper_lengths`.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp ThreeSumApsp.Spec

/-- The value of Pruned at the output string with code c, at the vertex whose part of the encodings
begins at position base: the sum of the products at the leaves that contribute to the string. -/
def prunedValue (EA EB : List ℤ) (n base c : ℕ) : ℤ :=
  ∑ τ : Leaf n with Leaf.Contributes τ (decodeO n c),
    EA.getD (base + codeT τ) 0 * EB.getD (base + codeT τ) 0

/-- prunedList lists the values of the codes that are passed to it. -/
theorem prunedList_eq_map (EA EB : List ℤ) (n base : ℕ) {l : List ℕ} (hl : l.Pairwise (· < ·))
    (hlt : ∀ c ∈ l, c < 10 ^ n) :
    prunedList EA EB n base l = l.map (prunedValue EA EB n base) := by
  obtain ⟨S, rfl⟩ := exists_codesOf l hl hlt
  rw [prunedList_spec EA EB base (fun τ => EA.getD (base + codeT τ) 0)
    (fun τ => EB.getD (base + codeT τ) 0) (fun _ => rfl) (fun _ => rfl) S]
  refine List.map_congr_left fun c hc => ?_
  obtain ⟨w, hw, rfl⟩ := (mem_codesOf S _).mp hc
  rw [Pruned_eq_restrictTo_sum, restrictTo, decodeO_codeO, if_pos hw, prunedValue, decodeO_codeO]

/-- prunedList returns one value for each code. -/
theorem length_prunedList (EA EB : List ℤ) (n base : ℕ) {l : List ℕ} (hl : l.Pairwise (· < ·))
    (hlt : ∀ c ∈ l, c < 10 ^ n) :
    (prunedList EA EB n base l).length = l.length := by
  rw [prunedList_eq_map EA EB n base hl hlt, List.length_map]

/-- Section 2.4.4: "every value computed by Pruned is a sum of at most 10^L products of two encoded
numbers". -/
theorem abs_prunedValue_le {EA EB : List ℤ} {A B : ℤ} (hA : ∀ e ∈ EA, |e| ≤ A)
    (hB : ∀ e ∈ EB, |e| ≤ B) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (n base c : ℕ) :
    |prunedValue EA EB n base c| ≤ 10 ^ n * (A * B) := by
  have h := abs_Pruned_le (fun τ : Leaf n => EA.getD (base + codeT τ) 0)
    (fun τ => EB.getD (base + codeT τ) 0) A B (fun τ => AbsLe.abs_getD_le hA0 hA _)
    (fun τ => AbsLe.abs_getD_le hB0 hB _) {decodeO n c} (decodeO n c)
  rwa [Pruned_eq_restrictTo_sum, restrictTo, if_pos (Finset.mem_singleton_self _)] at h

section Children

variable {n : ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·))
include hl

/-- A code without its first digit has n digits. -/
theorem lt_of_mem_sliceList {z c : ℕ} (hc : c ∈ sliceList n z l) : c < 10 ^ n :=
  ((mem_sliceList hl).mp hc).1

/-- The list of a child increases. -/
theorem pairwise_childList (t : ℕ) : (childList n t l).Pairwise (· < ·) := by
  rw [childList]
  split_ifs
  · exact pairwise_sliceList hl
  · exact pairwise_mergeUnion (pairwise_sliceList hl) (pairwise_sliceList hl)

/-- The codes of the list of a child have n digits. -/
theorem lt_of_mem_childList (t : ℕ) : ∀ c ∈ childList n t l, c < 10 ^ n := by
  intro c hc
  rw [childList] at hc
  split_ifs at hc
  · exact lt_of_mem_sliceList hl hc
  · rcases mem_mergeUnion.mp hc with h | h <;> exact lt_of_mem_sliceList hl h

omit hl in
/-- The slice at the output variable of the term t is part of the list of the child t. -/
theorem sliceList_subset_childList (t : ℕ) : ∀ c ∈ sliceList n t l, c ∈ childList n t l := by
  intro c hc
  rw [childList]
  split_ifs with h
  · rwa [h] at hc
  · exact mem_mergeUnion.mpr (Or.inl hc)

omit hl in
/-- The slice at z₀ is part of the list of every child. -/
theorem sliceList_nine_subset_childList (t : ℕ) : ∀ c ∈ sliceList n 9 l, c ∈ childList n t l := by
  intro c hc
  rw [childList]
  split_ifs
  · exact hc
  · exact mem_mergeUnion.mpr (Or.inr hc)

end Children

/-! ## Positions of the segments -/

/-- The slice at z + 1 begins where the slice at z ends. -/
theorem segStart_succ (n : ℕ) (l : List ℕ) (z : ℕ) :
    segStart n l (z + 1) = segStart n l z + (sliceList n z l).length := by
  simp [segStart, List.range_succ]

/-- The ten slices make up the list. -/
theorem segStart_ten {n : ℕ} {l : List ℕ} (hl : l.Pairwise (· < ·))
    (hlt : ∀ c ∈ l, c < 10 ^ (n + 1)) : segStart n l 10 = l.length := by
  obtain ⟨S, rfl⟩ := exists_codesOf l hl hlt
  exact sum_length_sliceList S

/-- The slices stand in the order of their first digits. -/
theorem segStart_mono (n : ℕ) (l : List ℕ) {y z : ℕ} (h : y ≤ z) :
    segStart n l y ≤ segStart n l z :=
  List.sum_map_range_mono _ h

/-! ## The model, one level unfolded -/

/-- The sum of the values of the code c at the first k children. -/
def pvSum (EA EB : List ℤ) (n base k c : ℕ) : ℤ :=
  ((List.range k).map fun t => prunedValue EA EB n (base + t * 10 ^ n) c).sum

/-- One more child. -/
theorem pvSum_succ (EA EB : List ℤ) (n base k c : ℕ) :
    pvSum EA EB n base (k + 1) c = pvSum EA EB n base k c + prunedValue EA EB n (base + k * 10 ^ n)
        c := by
  simp [pvSum, List.range_succ]

/-- What the child t returns, also if it is not called. -/
theorem childValues_eq_map (EA EB : List ℤ) (n base t : ℕ) {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    (if childList n t l = [] then [] else prunedList EA EB n (base + t * 10 ^ n) (childList n t l))
      = (childList n t l).map (prunedValue EA EB n (base + t * 10 ^ n)) := by
  split_ifs with h
  · rw [h]
    rfl
  · exact prunedList_eq_map EA EB n _ (pairwise_childList hl t) (lt_of_mem_childList hl t)

/-- Step (4): the result is the nine slices at the variables z_ij, each with the values of its own
child, followed by the slice at z₀ with the sums over the ten children. -/
theorem prunedList_succ (EA EB : List ℤ) (n base : ℕ) {l : List ℕ} (hl : l.Pairwise (· < ·)) :
    prunedList EA EB (n + 1) base l
      = (List.range 9).flatMap
          (fun t => (sliceList n t l).map (prunedValue EA EB n (base + t * 10 ^ n)))
        ++ (sliceList n 9 l).map (pvSum EA EB n base 10) := by
  rw [prunedList, gather]
  simp only [childValues_eq_map EA EB n base _ hl]
  have hslice : ∀ t, restrictList (childList n t l)
        ((childList n t l).map (prunedValue EA EB n (base + t * 10 ^ n))) (sliceList n t l)
      = (sliceList n t l).map (prunedValue EA EB n (base + t * 10 ^ n)) := fun t =>
    restrictList_map _ (pairwise_childList hl t) (pairwise_sliceList hl)
      (sliceList_subset_childList t)
  have hlast : ∀ t, restrictList (childList n t l)
        ((childList n t l).map (prunedValue EA EB n (base + t * 10 ^ n))) (sliceList n 9 l)
      = (sliceList n 9 l).map (prunedValue EA EB n (base + t * 10 ^ n)) := fun t =>
    restrictList_map _ (pairwise_childList hl t) (pairwise_sliceList hl)
      (sliceList_nine_subset_childList t)
  simp only [hslice, hlast]
  rw [sumLists_map]
  rfl

/-- A concatenation lies in the memory if its pieces do, each at the sum of the lengths of the
earlier ones. -/
theorem Seg.flatMap_range {μ : ℕ → ℤ} {a : ℕ} (f : ℕ → List ℤ) (k : ℕ)
    (h : ∀ t < k, Seg μ (a + ((List.range t).map fun s => (f s).length).sum) (f t)) :
    Seg μ a ((List.range k).flatMap f) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, seg_append]
    refine ⟨ih fun t ht => h t (by omega), ?_⟩
    simpa [List.length_flatMap] using h k (by omega)

/-! ## The lists of a round -/

section

variable {n t : ℕ} {codes : List ℕ}

/-- The first of the two lists that are merged for the child t: the slice at the output variable of
the term t, and nothing for the term P₀, which is number 9. -/
def firstList (n t : ℕ) (codes : List ℕ) : List ℕ := if t < 9 then sliceList n t codes else []

/-- Step (2): "S_{P_ij} := S_{z_ij} ∪ S_{z₀} and S_{P₀} := S_{z₀}". -/
theorem childList_eq_mergeUnion (n : ℕ) (codes : List ℕ) (ht : t < 10) :
    childList n t codes = mergeUnion (firstList n t codes) (sliceList n 9 codes) := by
  by_cases h9 : t < 9
  · rw [childList, if_neg (by omega), firstList, if_pos h9]
  · obtain rfl : t = 9 := by omega
    rw [childList, if_pos rfl, firstList, if_neg h9, mergeUnion]

/-- The first list increases. -/
theorem pairwise_firstList (h : codes.Pairwise (· < ·)) :
    (firstList n t codes).Pairwise (· < ·) := by
  unfold firstList
  split_ifs
  · exact pairwise_sliceList h
  · exact List.Pairwise.nil

/-- The first list is part of the list of the child. -/
theorem firstList_subset_childList : ∀ x ∈ firstList n t codes, x ∈ childList n t codes := by
  unfold firstList
  split_ifs
  · exact sliceList_subset_childList t
  · simp

/-- The first list ends before the slice at z₀ begins. -/
theorem segStart_add_firstList_le (n : ℕ) (codes : List ℕ) (ht : t < 10) :
    segStart n codes t + (firstList n t codes).length ≤ segStart n codes 9 := by
  by_cases h9 : t < 9
  · rw [firstList, if_pos h9, ← segStart_succ]
    exact segStart_mono n codes (by omega)
  · obtain rfl : t = 9 := by omega
    simp [firstList]

/-- The list of a child is no longer than the two lists that are merged. -/
theorem length_childList_le (n : ℕ) (codes : List ℕ) (ht : t < 10) :
    (childList n t codes).length ≤ (firstList n t codes).length + (sliceList n 9 codes).length :=
  childList_eq_mergeUnion n codes ht ▸ length_mergeUnion_le _ _

end

/-! ## The running time -/

/-- The running time of steps (3) and (4) for the term t; T is the time of the recursive call as a
function of its list, and h is the constant of the helper procedures. -/
def childTime (h : ℕ) (T : List ℕ → ℕ) (n t : ℕ) (l : List ℕ) : ℕ :=
  46 + T (childList n t l) + h * ((firstList n t l).length + (childList n t l).length + 1)
    + h * ((sliceList n 9 l).length + (childList n t l).length + 1)

/-- The running time of round number t of the loop over the ten terms. -/
def roundTime (h : ℕ) (T : List ℕ → ℕ) (n t : ℕ) (l : List ℕ) : ℕ :=
  50 + h * ((firstList n t l).length + (sliceList n 9 l).length + 1)
    + (if childList n t l = [] then 0 else childTime h T n t l)

/-- The running time of the program, by the recursion of the program: before the loop segBounds and
fill are called, and each of the ten rounds begins with the test of the loop. -/
def prunedTime (h : ℕ) : ℕ → List ℕ → ℕ
  | 0, l => 20 + h * (l.length + 1)
  | n + 1, l =>
    70 + h * (l.length + 11) + h * ((sliceList n 9 l).length + 1)
      + ((List.range 10).map fun t => 4 + roundTime h (prunedTime h n) n t l).sum

/-- A sum of terms a + h f(t) + C w(t), taken apart. -/
theorem sum_map_add_mul_add_mul (ts : List ℕ) (a h C : ℕ) (f w : ℕ → ℕ) :
    (ts.map fun t => a + h * f t + C * w t).sum
      = ts.length * a + h * (ts.map f).sum + C * (ts.map w).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring

/-- The first lists of the ten rounds are the slices before the slice at z₀. -/
theorem sum_length_firstList (n : ℕ) (l : List ℕ) :
    ((List.range 10).map fun t => (firstList n t l).length).sum = segStart n l 9 := by
  have hfirst : (List.range 9).map (fun t => (firstList n t l).length)
      = (List.range 9).map fun t => (sliceList n t l).length :=
    List.map_congr_left fun t ht => by rw [firstList, if_pos (List.mem_range.mp ht)]
  rw [List.range_succ, List.map_append, List.sum_append, segStart, hfirst]
  simp [firstList]

/-- The time of round t with the test of the loop, if the recursive call stays within C times its
work: the helpers read and write lists whose lengths are at most the lengths of the two slices. -/
theorem roundTime_le (h C n t : ℕ) (l : List ℕ) (ht : t < 10)
    (hchild : prunedTime h n (childList n t l) ≤ C * prunedWork n (childList n t l)) :
    4 + roundTime h (prunedTime h n) n t l
      ≤ 100 + h * (4 * (firstList n t l).length + 4 * (sliceList n 9 l).length + 3)
        + C * (if childList n t l = [] then 0 else prunedWork n (childList n t l)) := by
  have hlen := length_childList_le n l ht
  unfold roundTime childTime
  split_ifs
  · have hhelpers : h * ((firstList n t l).length + (sliceList n 9 l).length + 1)
        ≤ h * (4 * (firstList n t l).length + 4 * (sliceList n 9 l).length + 3) :=
      Nat.mul_le_mul_left h (by omega)
    omega
  · have hhelpers : h * ((firstList n t l).length + (sliceList n 9 l).length + 1)
          + h * ((firstList n t l).length + (childList n t l).length + 1)
          + h * ((sliceList n 9 l).length + (childList n t l).length + 1)
        ≤ h * (4 * (firstList n t l).length + 4 * (sliceList n 9 l).length + 3) := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      exact Nat.mul_le_mul_left h (by omega)
    omega

/-- The lengths that the helpers handle in the ten rounds, added up. -/
theorem sum_helper_lengths (n : ℕ) (l : List ℕ) :
    ((List.range 10).map fun t =>
        4 * (firstList n t l).length + 4 * (sliceList n 9 l).length + 3).sum
      = 4 * segStart n l 9 + 40 * (sliceList n 9 l).length + 30 := by
  have hsum := sum_map_add_mul_add_mul (List.range 10) (4 * (sliceList n 9 l).length + 3) 4 0
    (fun t => (firstList n t l).length) (fun _ => 0)
  simp only [Nat.zero_mul, Nat.add_zero, List.length_range, sum_length_firstList] at hsum
  have hterms : ((List.range 10).map fun t =>
        4 * (firstList n t l).length + 4 * (sliceList n 9 l).length + 3)
      = (List.range 10).map fun t =>
        4 * (sliceList n 9 l).length + 3 + 4 * (firstList n t l).length :=
    List.map_congr_left fun t _ => by ring
  rw [hterms, hsum]
  ring

/-- The program takes at most 50 h + 2000 steps for each call and for each code passed to a
call. -/
theorem prunedTime_le (h n : ℕ) : ∀ {l : List ℕ}, l.Pairwise (· < ·) → (∀ c ∈ l, c < 10 ^ n) →
    prunedTime h n l ≤ (50 * h + 2000) * prunedWork n l := by
  induction n with
  | zero =>
    intro l _ _
    have hexpand : (50 * h + 2000) * (l.length + 1)
        = 50 * (h * (l.length + 1)) + 2000 * (l.length + 1) := by ring
    simp only [prunedTime, prunedWork, callSizes, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    omega
  | succ n ih =>
    intro l hl hlt
    -- The ten rounds, added up.
    have hrounds := List.sum_le_sum fun t (ht : t ∈ List.range 10) =>
      roundTime_le h (50 * h + 2000) n t l (List.mem_range.mp ht)
        (ih (pairwise_childList hl t) (lt_of_mem_childList hl t))
    rw [sum_map_add_mul_add_mul (List.range 10) 100 h (50 * h + 2000)
      (fun t => 4 * (firstList n t l).length + 4 * (sliceList n 9 l).length + 3),
      sum_helper_lengths, List.length_range] at hrounds
    have hnine : segStart n l 9 + (sliceList n 9 l).length = l.length := by
      rw [← segStart_succ]
      exact segStart_ten hl hlt
    rw [prunedTime, prunedWork_succ]
    generalize ((List.range 10).map fun t =>
      if childList n t l = [] then 0 else prunedWork n (childList n t l)).sum = W at hrounds ⊢
    -- All lengths are at most the length of the list.
    have hhelpers : h * (l.length + 11) + h * ((sliceList n 9 l).length + 1)
          + h * (4 * segStart n l 9 + 40 * (sliceList n 9 l).length + 30)
        ≤ h * (50 * (l.length + 1)) := by
      rw [← Nat.mul_add, ← Nat.mul_add]
      exact Nat.mul_le_mul_left h (by omega)
    have hexpand : (50 * h + 2000) * (l.length + 1 + W)
        = h * (50 * (l.length + 1)) + 2000 * (l.length + 1) + (50 * h + 2000) * W := by ring
    omega

end Light.Sec2

end
end

section

/-!
# Theorem 5 as a program: the pruned recursion on every tile

Section 2.4.4: "for each tile T with W_T ≠ ∅, we run Pruned(W_T)".

The wanted positions have been sorted by tile and, within a tile, by code.  The codes of the tile
number t = β nB + β' are the cells START[t], …, START[t+1] - 1 of SC.  runTiles walks over all
tiles; for each tile with START[t] < START[t+1] it calls the pruned recursion on the encodings of
the row band β and of the column band β', and the values land in the same cells of SV.

* The memory.  `TilesInv` says which tiles are done.  What the call for a tile assumes holds
  (`TilesPre.tile`), and the call finishes the tile (`TilesInv.of_call`); a tile without wanted
  positions is finished as it is (`TilesInv.of_empty`).
* The program.  `runTile_ends` treats one tile, `runTilesInner_ends` the tiles of a row band,
  `runBand_ends` a row band, and `runTiles_entry` all of them.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-! ## What the callers may assume

`RunTilesSpec` says what a call of procedure `pRunTiles` does, and in how many steps: a constant c
times a shape that depends on the sizes. -/

/-- The work of the pruned recursion on a tile: nothing if the tile has no wanted position. -/
def tileWork (L : ℕ) (codes : List ℕ) : ℕ := if codes = [] then 0 else Spec.prunedWork L codes

/-- The shape of the running time of runTiles. -/
def tilesShape (nB L : ℕ) (codes : ℕ → List ℕ) : ℕ :=
  nB * nB + nB + 1 + ∑ β ∈ Finset.range nB, ∑ β' ∈ Finset.range nB, tileWork L (codes (β * nB + β'))

/-- The arguments of runTiles, with the data behind them.  EA β and EB β' are the encodings of the
bands, which stand at enca and encb, one behind the other; s t = START[t]; codes t are the codes of
tile t; w is the number of wanted positions; A and B bound the numbers in the encodings. -/
structure TilesArgs : Type where
  (nB L enca encb start sc sv sp p10 : ℕ)
  (w : ℕ) (EA EB : ℕ → List ℤ) (s : ℕ → ℕ) (codes : ℕ → List ℕ) (A B : ℤ)

/-- The values of the arguments of runTiles. -/
abbrev TilesArgs.vals (x : TilesArgs) : List ℤ :=
  [x.nB, x.L, (10 ^ x.L : ℕ), x.enca, x.encb, x.start, x.sc, x.sv, x.sp, x.p10]

/-- What runTiles assumes.  Everything that is read lies below SV; then come the w cells of SV and,
from sp on, the stack of the pruned recursion. -/
structure TilesPre (lim : Limits) (μ : ℕ → ℤ) (x : TilesArgs) : Prop where
  hp10 : Seg μ x.p10 (powList 10 (x.L + 1))
  hea : ∀ β < x.nB, Seg μ (x.enca + β * 10 ^ x.L) (x.EA β)
  heb : ∀ β < x.nB, Seg μ (x.encb + β * 10 ^ x.L) (x.EB β)
  lea : ∀ β < x.nB, (x.EA β).length = 10 ^ x.L
  leb : ∀ β < x.nB, (x.EB β).length = 10 ^ x.L
  hstart : ∀ t ≤ x.nB * x.nB, μ (x.start + t) = x.s t
  mono : ∀ t < x.nB * x.nB, x.s t ≤ x.s (t + 1)
  s_le : x.s (x.nB * x.nB) ≤ x.w
  hcodes : ∀ t < x.nB * x.nB, SegN μ (x.sc + x.s t) (x.codes t)
  lcodes : ∀ t < x.nB * x.nB, (x.codes t).length = x.s (t + 1) - x.s t
  sorted : ∀ t < x.nB * x.nB, (x.codes t).Pairwise (· < ·)
  small : ∀ t < x.nB * x.nB, ∀ c ∈ x.codes t, c < 10 ^ x.L
  boundA : ∀ β < x.nB, AbsLe (x.EA β) x.A
  boundB : ∀ β < x.nB, AbsLe (x.EB β) x.B
  room : 10 ^ x.L * (x.A * x.B) ≤ lim.word
  ten : ((10 ^ (x.L + 1) : ℕ) : ℤ) ≤ lim.word
  p10_le : x.p10 + (x.L + 1) ≤ x.sc := by light_arith
  enca_le : x.enca + x.nB * 10 ^ x.L ≤ x.sc := by light_arith
  encb_le : x.encb + x.nB * 10 ^ x.L ≤ x.sc := by light_arith
  start_le : x.start + (x.nB * x.nB + 1) ≤ x.sc := by light_arith
  sc_le : x.sc + x.w ≤ x.sv := by light_arith
  sv_le : x.sv + x.w ≤ x.sp := by light_arith
  sp_le : x.sp + x.L * (3 * x.w + 11) ≤ lim.space := by light_arith

/-- runTiles(nB, L, T, enca, encb, start, sc, sv, sp, p10), with T = 10^L: for every tile (β, β')
the values of the pruned recursion at the codes of the tile, in the cells of SV that correspond to
the cells of SC with these codes.  Only the w cells of SV and the stack may have changed. -/
def RunTilesSpec (lim : Limits) (P : Program) (c : ℕ) : Prop :=
  ∀ (x : TilesArgs) (μ : ℕ → ℤ), TilesPre lim μ x →
    ∀ d, d + (x.L + 2) ≤ lim.depth →
    Meets lim P pRunTiles d x.vals μ (c * tilesShape x.nB x.L x.codes) fun _ μ' =>
      (∀ β < x.nB, ∀ β' < x.nB, Seg μ' (x.sv + x.s (β * x.nB + β'))
        (Spec.prunedList (x.EA β) (x.EB β') x.L 0 (x.codes (β * x.nB + β'))))
      ∧ SameOutside2 μ μ' x.sv x.w x.sp (x.L * (3 * x.w + 11))

/-! ## The program -/

namespace TilesLocal

/-- The number nB of bands. -/
abbrev NB : ℕ := 0
/-- The number L of levels. -/
abbrev LL : ℕ := 1
/-- T = 10^L, the length of an encoding. -/
abbrev TT : ℕ := 2
/-- The encoding of the row band β. -/
abbrev PEA : ℕ := 3
/-- The encodings of the column bands. -/
abbrev ENCB : ℕ := 4
/-- The address of START[t]. -/
abbrev PST : ℕ := 5
/-- The codes, sorted. -/
abbrev SC : ℕ := 6
/-- The values. -/
abbrev SV : ℕ := 7
/-- The stack of the pruned recursion. -/
abbrev SP : ℕ := 8
/-- The table of the powers of ten. -/
abbrev P10 : ℕ := 9
/-- The row band β. -/
abbrev CB : ℕ := 10
/-- The column band β'. -/
abbrev CC : ℕ := 11
/-- The encoding of the column band β'. -/
abbrev PEB : ℕ := 12
/-- START[t]. -/
abbrev S0 : ℕ := 13
/-- START[t + 1]. -/
abbrev S1 : ℕ := 14
/-- A result that is not used. -/
abbrev RES : ℕ := 15

end TilesLocal

open TilesLocal

/-- One tile: the pruned recursion is called if the tile has wanted positions; then the column band,
its encoding and the address of START[t] move on. -/
def runTile : Stmt :=
  .set S0 (M (v PST)) ;; .set S1 (M (v PST +' k 1)) ;;
  .ite (v S0 <' v S1)
    (.call pPruned [v LL, v PEA, v PEB, v SC +' v S0, v S1 -' v S0, v SV +' v S0, v SP, v P10] RES)
    .skip ;;
  .set CC (v CC +' k 1) ;; .set PEB (v PEB +' v TT) ;; .set PST (v PST +' k 1)

/-- The tiles of one row band. -/
def runTilesInner : Stmt :=
  .while (v CC <' v NB) runTile

/-- One row band. -/
def runBand : Stmt :=
  .set CC (k 0) ;; .set PEB (v ENCB) ;; runTilesInner ;; .set CB (v CB +' k 1) ;;
  .set PEA (v PEA +' v TT)

/-- runTiles(nB, L, T, enca, encb, start, sc, sv, sp, p10). -/
def runTilesBody : Stmt :=
  .set CB (k 0) ;;
  .while (v CB <' v NB) runBand

/-! ## The memory -/

variable {lim : Limits} {x : TilesArgs} {μ μ' : ℕ → ℤ} {β i : ℕ}

namespace TilesPre

/-- The table START increases. -/
theorem s_mono (pre : TilesPre lim μ x) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ x.nB * x.nB) :
    x.s a ≤ x.s b := by
  induction hab with
  | refl => exact le_rfl
  | step h ih => exact (ih (by omega)).trans (pre.mono _ (by omega))

/-- The entries of START are at most w. -/
theorem s_le_w (pre : TilesPre lim μ x) {a : ℕ} (ha : a ≤ x.nB * x.nB) : x.s a ≤ x.w :=
  (pre.s_mono ha le_rfl).trans pre.s_le

/-- What runTiles reads lies below SV. -/
theorem keep (pre : TilesPre lim μ x) (hs : Kept μ μ' x.sv := by light_keep) :
    TilesPre lim μ' x := by
  light_facts pre
  have band : ∀ β < x.nB, β * 10 ^ x.L + 10 ^ x.L ≤ x.nB * 10 ^ x.L := fun β hβ =>
    Nat.mul_add_le_mul hβ le_rfl
  exact
    { pre with
      hp10 := pre.hp10.keep
      hea := fun β hβ => by have := band β hβ; have := pre.lea β hβ; exact (pre.hea β hβ).keep
      heb := fun β hβ => by have := band β hβ; have := pre.leb β hβ; exact (pre.heb β hβ).keep
      hstart := fun t ht => (hs _ (by omega)).trans (pre.hstart t ht)
      hcodes := fun t ht => by
        have := pre.lcodes t ht
        have := pre.s_le_w (a := t + 1) (by omega)
        exact (pre.hcodes t ht).keep }

/-- The list of the values of a tile is as long as the list of its codes. -/
theorem lvals (pre : TilesPre lim μ x) {b b' : ℕ} (hb : b < x.nB) (hb' : b' < x.nB) :
    (Spec.prunedList (x.EA b) (x.EB b') x.L 0 (x.codes (b * x.nB + b'))).length
      = x.s (b * x.nB + b' + 1) - x.s (b * x.nB + b') := by
  rw [length_prunedList (x.EA b) (x.EB b') x.L 0 (pre.sorted _ (Nat.mul_add_lt_mul hb hb'))
    (pre.small _ (Nat.mul_add_lt_mul hb hb')), pre.lcodes _ (Nat.mul_add_lt_mul hb hb')]

/-- The window of a tile that comes before the tile (β, i) ends at or before the window of that
tile. -/
theorem window_le (pre : TilesPre lim μ x) (hβ : β < x.nB) (hi : i < x.nB) {b b' : ℕ}
    (hb' : b' < x.nB) (h : b < β ∨ (b = β ∧ b' < i)) :
    x.s (b * x.nB + b' + 1) ≤ x.s (β * x.nB + i) := by
  have ht := Nat.mul_add_lt_mul hβ hi
  refine pre.s_mono ?_ ht.le
  rcases h with h | ⟨rfl, h⟩
  · have := Nat.mul_add_lt_mul (n := x.nB) h hb'
    omega
  · omega

end TilesPre

/-- The memory when the tiles before (β, i) are done: only SV and the stack have changed, and the
windows of the tiles that are done hold their values. -/
structure TilesInv (x : TilesArgs) (μ : ℕ → ℤ) (β i : ℕ) (μ' : ℕ → ℤ) : Prop where
  frame : SameOutside2 μ μ' x.sv x.w x.sp (x.L * (3 * x.w + 11))
  done : ∀ b < x.nB, ∀ b' < x.nB, (b < β ∨ (b = β ∧ b' < i)) →
    Seg μ' (x.sv + x.s (b * x.nB + b'))
      (Spec.prunedList (x.EA b) (x.EB b') x.L 0 (x.codes (b * x.nB + b')))

/-- What is read has not changed. -/
theorem TilesPre.unchanged (pre : TilesPre lim μ x) (inv : TilesInv x μ β i μ') :
    TilesPre lim μ' x := by
  light_facts pre inv
  exact pre.keep

/-- The arguments of the call of pruned for the tile (β, i). -/
@[simp]
def TilesArgs.tile (x : TilesArgs) (β i : ℕ) : PrunedArgs where
  aEA := x.enca + β * 10 ^ x.L
  aEB := x.encb + i * 10 ^ x.L
  base := 0
  l := x.sc + x.s (β * x.nB + i)
  out := x.sv + x.s (β * x.nB + i)
  sp := x.sp
  p10 := x.p10
  Lmax := x.L
  EA := x.EA β
  EB := x.EB i
  codes := x.codes (β * x.nB + i)
  A := x.A
  B := x.B

/-- The arithmetic of the tile (β, i): its window lies within the w cells, its two encodings within
the encodings of all bands, and its stack within the stack for w codes. -/
structure TileSizes (x : TilesArgs) (β i : ℕ) : Prop where
  tile_lt : β * x.nB + i < x.nB * x.nB
  len : (x.codes (β * x.nB + i)).length = x.s (β * x.nB + i + 1) - x.s (β * x.nB + i)
  mono : x.s (β * x.nB + i) ≤ x.s (β * x.nB + i + 1)
  last : x.s (β * x.nB + i + 1) ≤ x.w
  lenA : (x.EA β).length = 10 ^ x.L
  lenB : (x.EB i).length = 10 ^ x.L
  bandA : β * 10 ^ x.L + 10 ^ x.L ≤ x.nB * 10 ^ x.L
  bandB : i * 10 ^ x.L + 10 ^ x.L ≤ x.nB * 10 ^ x.L
  stack : x.L * (3 * (x.codes (β * x.nB + i)).length + 11) ≤ x.L * (3 * x.w + 11)

/-- The inequalities of the tile (β, i) follow from what runTiles assumes. -/
theorem TilesPre.sizes (pre : TilesPre lim μ x) (hβ : β < x.nB) (hi : i < x.nB) :
    TileSizes x β i := by
  have ht := Nat.mul_add_lt_mul hβ hi
  have hlen := pre.lcodes _ ht
  have hlast := pre.s_le_w (a := β * x.nB + i + 1) (by omega)
  exact ⟨ht, hlen, pre.mono _ ht, hlast, pre.lea β hβ, pre.leb i hi, Nat.mul_add_le_mul hβ le_rfl,
    Nat.mul_add_le_mul hi le_rfl, Nat.mul_le_mul_left _ (by omega)⟩

section Tile

variable (pre : TilesPre lim μ x) (inv : TilesInv x μ β i μ') (hβ : β < x.nB) (hi : i < x.nB)
include pre inv hβ hi

/-- What the call for the tile (β, i) assumes holds. -/
theorem TilesPre.tile : PrunedPre lim μ' x.L (x.tile β i) := by
  have pre' := pre.unchanged inv
  light_facts pre (pre.sizes hβ hi)
  exact
    { powers := pre'.hp10
      encA := pre'.hea β hβ
      encB := pre'.heb i hi
      list := pre'.hcodes _ (Nat.mul_add_lt_mul hβ hi)
      sorted := pre.sorted _ (Nat.mul_add_lt_mul hβ hi)
      lt := pre.small _ (Nat.mul_add_lt_mul hβ hi)
      boundA := pre.boundA β hβ
      boundB := pre.boundB i hi
      word := pre.room
      pow := pre.ten }

/-- After the call the tile (β, i) is done. -/
theorem TilesInv.of_call {μ'' : ℕ → ℤ}
    (hvalues : Seg μ'' (x.sv + x.s (β * x.nB + i))
      (Spec.prunedList (x.EA β) (x.EB i) x.L 0 (x.codes (β * x.nB + i))))
    (hframe : SameOutside2 μ' μ'' (x.sv + x.s (β * x.nB + i)) (x.codes (β * x.nB + i)).length x.sp
      (x.L * (3 * (x.codes (β * x.nB + i)).length + 11))) :
    TilesInv x μ β (i + 1) μ'' := by
  light_facts pre (pre.sizes hβ hi) inv
  refine ⟨by light_keep, fun b hb b' hb' h => ?_⟩
  by_cases hnew : b = β ∧ b' = i
  · obtain ⟨rfl, rfl⟩ := hnew
    exact hvalues
  · have hold : b < β ∨ (b = β ∧ b' < i) := by omega
    have hwindow := pre.window_le hβ hi hb' hold
    have hlen := pre.lvals hb hb'
    exact (inv.done b hb b' hb' hold).keep

/-- A tile without wanted positions is done as it is. -/
theorem TilesInv.of_empty (hempty : x.s (β * x.nB + i + 1) = x.s (β * x.nB + i)) :
    TilesInv x μ β (i + 1) μ' := by
  refine ⟨inv.frame, fun b hb b' hb' h => ?_⟩
  by_cases hnew : b = β ∧ b' = i
  · obtain ⟨rfl, rfl⟩ := hnew
    intro j hj
    rw [pre.lvals hb hb'] at hj
    omega
  · exact inv.done b hb b' hb' (by omega)

end Tile

/-- When the tiles of the row band β are done, the next row band begins. -/
theorem TilesInv.next_band (inv : TilesInv x μ β x.nB μ') : TilesInv x μ (β + 1) 0 μ' :=
  ⟨inv.frame, fun b hb b' hb' _ => inv.done b hb b' hb' (by omega)⟩

/-! ## One tile -/

variable {P : Program} {c e : ℕ}

/-- The state of runTiles: pa, pt and pb are the addresses of the encoding of the row band, of
START[t] and of the encoding of the column band; s0, s1 and res are what the locals S0, S1 and RES
hold. -/
abbrev tilesState (x : TilesArgs) (pa pt β i pb : ℕ) (s0 s1 res : ℤ) (μ' : ℕ → ℤ) : State :=
  ⟨frame [x.nB, x.L, (10 ^ x.L : ℕ), pa, x.encb, pt, x.sc, x.sv, x.sp, x.p10, β, i, pb, s0, s1,
    res], μ'⟩

/-- The invariant of the loop over the tiles of the row band β, before the tile (β, i). -/
def TileLoop (x : TilesArgs) (μ : ℕ → ℤ) (β i : ℕ) (σ : State) : Prop :=
  ∃ (s0 s1 res : ℤ) (μ' : ℕ → ℤ),
    σ = tilesState x (x.enca + β * 10 ^ x.L) (x.start + (β * x.nB + i)) β i
      (x.encb + i * 10 ^ x.L) s0 s1 res μ' ∧
    TilesInv x μ β i μ'

/-- The end of a round: the column band, its encoding and the address of START[t] move on. -/
theorem runTileTail_ends (std : Std lim) (pre : TilesPre lim μ x) (hβ : β < x.nB) (hi : i < x.nB)
    (s0 s1 res : ℤ) (inv : TilesInv x μ β (i + 1) μ') :
    Ends lim P e (.set CC (v CC +' k 1) ;; .set PEB (v PEB +' v TT) ;; .set PST (v PST +' k 1))
      (tilesState x (x.enca + β * 10 ^ x.L) (x.start + (β * x.nB + i)) β i
        (x.encb + i * 10 ^ x.L) s0 s1 res μ') 12
      (TileLoop x μ β (i + 1)) := by
  light_facts std pre (pre.sizes hβ hi)
  have hnB : x.nB ≤ x.nB * x.nB := Nat.le_mul_self x.nB
  -- β' := β' + 1
  light_set (i + 1 : ℕ)
  -- peb := peb + T
  refine Ends.setToThen (x.encb + (i + 1) * 10 ^ x.L : ℕ) ?_
    (by rw [Nat.succ_mul]; generalize 10 ^ x.L = T at *; simp [abs_le]; omega)
  -- pst := pst + 1
  light_set (x.start + (β * x.nB + (i + 1)) : ℕ)
  exact ⟨s0, s1, res, μ', rfl, inv⟩

/-- **One tile.** -/
theorem runTile_ends (std : Std lim) (pruned : PrunedSpec lim P c) (he : e + x.L + 2 ≤ lim.depth)
    (pre : TilesPre lim μ x) (hβ : β < x.nB) (hi : i < x.nB) {σ : State}
    (hσ : TileLoop x μ β i σ) :
    Ends lim P e runTile σ (40 + c * tileWork x.L (x.codes (β * x.nB + i)))
      (TileLoop x μ β (i + 1)) := by
  obtain ⟨s0, s1, res, μ', rfl, inv⟩ := hσ
  light_facts std pre (pre.sizes hβ hi)
  have pre' := pre.unchanged inv
  have ht := Nat.mul_add_lt_mul hβ hi
  have hlen := pre.lcodes _ ht
  have hread₀ := pre'.hstart (β * x.nB + i) ht.le
  have hread₁ := pre'.hstart (β * x.nB + i + 1) ht
  have haddr₀ : ((x.start : ℤ) + (β * x.nB + i)).toNat = x.start + (β * x.nB + i) := by omega
  have haddr₁ : ((x.start : ℤ) + (β * x.nB + i) + 1).toNat = x.start + (β * x.nB + i + 1) := by
    omega
  unfold runTile
  -- s0 := mem[pst]; s1 := mem[pst + 1]
  light_set (x.s (β * x.nB + i) : ℕ) using haddr₀, hread₀
  light_set (x.s (β * x.nB + i + 1) : ℕ) using haddr₁, hread₁
  -- if s0 < s1
  refine Ends.iteThen (fun hlt => ?_) (fun hge => ?_)
  · replace hlt : x.s (β * x.nB + i) < x.s (β * x.nB + i + 1) := by simpa using hlt
    have hne : x.codes (β * x.nB + i) ≠ [] := fun h => by simp [h] at hlen; omega
    rw [tileWork, if_neg hne]
    -- res := pruned(L, pea, peb, sc + s0, s1 - s0, sv + s0, sp, p10)
    light_call (pruned x.L (x.tile β i) μ' (pre.tile inv hβ hi) _ (by omega)) using hlen
      with r μ'' ⟨hvalues, hframe⟩
    light_piece (runTileTail_ends std pre hβ hi _ _ r (inv.of_call pre hβ hi hvalues hframe))
  · replace hge : x.s (β * x.nB + i + 1) = x.s (β * x.nB + i) := by
      have : ¬ x.s (β * x.nB + i) < x.s (β * x.nB + i + 1) := by simpa using hge
      omega
    -- skip
    refine Ends.next 0 (Ends.skip ?_)
    light_piece (runTileTail_ends std pre hβ hi _ _ res (inv.of_empty pre hβ hi hge))

/-! ## The two loops -/

/-- The time of the tiles of one row band. -/
def innerTime (c nB L : ℕ) (codes : ℕ → List ℕ) (β : ℕ) : ℕ :=
  ∑ i ∈ Finset.range nB, (4 + (40 + c * tileWork L (codes (β * nB + i)))) + 4

/-- The tiles of one row band. -/
theorem runTilesInner_ends (std : Std lim) (pruned : PrunedSpec lim P c)
    (he : e + x.L + 2 ≤ lim.depth) (pre : TilesPre lim μ x) (hβ : β < x.nB) {σ : State}
    (hσ : TileLoop x μ β 0 σ) :
    Ends lim P e runTilesInner σ (innerTime c x.nB x.L x.codes β) (TileLoop x μ β x.nB) := by
  -- while β' < nB
  refine (Ends.while (TileLoop x μ β) x.nB
    (fun i => 40 + c * tileWork x.L (x.codes (β * x.nB + i))) hσ ?round ?done).mono
    (le_of_eq (by simp only [Cond.cost, Expr.cost, innerTime])) fun _ h => h
  case round =>
    intro i σ hi hσ
    obtain ⟨s0, s1, res, μ', rfl, -⟩ := id hσ
    exact ⟨⟨trivial, trivial⟩, by simpa using hi, runTile_ends std pruned he pre hβ hi hσ⟩
  case done =>
    intro σ hσ
    obtain ⟨s0, s1, res, μ', rfl, -⟩ := id hσ
    exact ⟨⟨trivial, trivial⟩, by simp, hσ⟩

/-- The invariant of the loop over the row bands, before the row band β. -/
def BandLoop (x : TilesArgs) (μ : ℕ → ℤ) (β : ℕ) (σ : State) : Prop :=
  ∃ (i pb : ℕ) (s0 s1 res : ℤ) (μ' : ℕ → ℤ),
    σ = tilesState x (x.enca + β * 10 ^ x.L) (x.start + β * x.nB) β i pb s0 s1 res μ' ∧
    TilesInv x μ β 0 μ'

/-- **One row band.** -/
theorem runBand_ends (std : Std lim) (pruned : PrunedSpec lim P c) (he : e + x.L + 2 ≤ lim.depth)
    (pre : TilesPre lim μ x) (hβ : β < x.nB) {σ : State} (hσ : BandLoop x μ β σ) :
    Ends lim P e runBand σ (12 + innerTime c x.nB x.L x.codes β) (BandLoop x μ (β + 1)) := by
  obtain ⟨i, pb, s0, s1, res, μ', rfl, inv⟩ := hσ
  light_facts std pre
  have hband : β * 10 ^ x.L + 10 ^ x.L ≤ x.nB * 10 ^ x.L := Nat.mul_add_le_mul hβ le_rfl
  have hnB : x.nB ≤ x.nB * x.nB := Nat.le_mul_self x.nB
  unfold runBand
  -- β' := 0; peb := encb
  light_set (0 : ℕ)
  light_set (x.encb + 0 * 10 ^ x.L : ℕ)
  -- the tiles of the row band
  light_piece (runTilesInner_ends std pruned he pre hβ
    ⟨s0, s1, res, μ', rfl, inv⟩) with _ ⟨s0', s1', res', μ'', rfl, inv'⟩
  -- β := β + 1
  light_set (β + 1 : ℕ)
  -- pea := pea + T
  refine Ends.setTo (x.enca + (β + 1) * 10 ^ x.L : ℕ) ?_
    (by rw [Nat.succ_mul]; generalize 10 ^ x.L = T at *; simp [abs_le]; omega)
  exact ⟨x.nB, x.encb + x.nB * 10 ^ x.L, s0', s1', res', μ'', by rw [Nat.succ_mul β x.nB]; rfl,
    inv'.next_band⟩

/-- The time of the loop over the row bands is within the shape. -/
theorem sum_innerTime_le (c nB L : ℕ) (codes : ℕ → List ℕ) :
    2 + (∑ β ∈ Finset.range nB, (4 + (12 + innerTime c nB L codes β)) + 4)
      ≤ (c + 60) * tilesShape nB L codes := by
  simp only [innerTime, tilesShape, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    smul_eq_mul, ← Finset.mul_sum]
  generalize ∑ β ∈ Finset.range nB, ∑ i ∈ Finset.range nB, tileWork L (codes (β * nB + i)) = S
  have hsplit : (c + 60) * (nB * nB + nB + 1 + S)
      = c * (nB * nB + nB + 1) + c * S + 60 * (nB * nB + nB + 1 + S) := by ring
  have hfour : nB * (nB * 4) = 4 * (nB * nB) := by ring
  have hforty : nB * (nB * 40) = 40 * (nB * nB) := by ring
  have hnonneg := Nat.zero_le (c * (nB * nB + nB + 1))
  omega

/-- **runTiles** does what `RunTilesSpec` says: for every tile the values of the pruned recursion
stand in SV, and only SV and the stack have changed.  The constant of the time is that of the pruned
recursion plus 60. -/
theorem runTiles_entry (std : Std lim) (hP : P[pRunTiles]? = some runTilesBody)
    (pruned : PrunedSpec lim P c) {c' : ℕ} (hc : c + 60 ≤ c') : RunTilesSpec lim P c' := by
  intro x μ pre d hd
  have h100 := std.const_le
  have hT := sum_innerTime_le c x.nB x.L x.codes
  refine .mono_const (.of_body hP ?_) hc
  unfold runTilesBody
  -- β := 0
  light_set (0 : ℕ)
  -- while β < nB
  refine (Ends.while (BandLoop x μ) x.nB (fun β => 12 + innerTime c x.nB x.L x.codes β) ?start
    ?round ?done).mono ?time fun _ h => h
  case start =>
    refine ⟨0, 0, 0, 0, 0, μ, ?_, .refl, fun _ _ _ _ h => by omega⟩
    rw [tilesState, Nat.zero_mul, Nat.zero_mul, Nat.add_zero, Nat.add_zero,
      ← frame_append_zeros _ 5]
    rfl
  case round =>
    intro β σ hβ hσ
    obtain ⟨i, pb, s0, s1, res, μ', rfl, -⟩ := id hσ
    exact ⟨⟨trivial, trivial⟩, by simpa using hβ,
      runBand_ends std pruned (e := d) (by omega) pre hβ hσ⟩
  case done =>
    rintro _ ⟨i, pb, s0, s1, res, μ', rfl, inv⟩
    exact ⟨⟨trivial, trivial⟩, by simp, fun b hb b' hb' => inv.done b hb b' hb' (Or.inl hb),
      inv.frame⟩
  case time =>
    simp only [Cond.cost, Expr.cost, Nat.reduceAdd]
    omega

end Light.Sec2

end
end

section

/-!
# Theorem 5: the solver, stage by stage

The text of the solver after the search for m ("The algorithm", Section 2.4.4), cut into six parts:
the shared stage; tiles, codes and digits of the wanted positions (the code of a position is its
output string, read as a number); the sort; the codes in sorted order; the pruned recursions; the
report. There is one lemma for each part together with everything that follows it (fromShared_ends
to reportCall_ends), so that each lemma ends with the lemma of the next part. The lemmas are stated
for arbitrary parameters p, matrices X, Y and positions (I i, J i) (WantedJob). The result is
fromShared_ends: from the state after the search for m the solver ends within timeFromShared steps,
with the entries of XY at the w wanted positions in the cells from out on, and nothing else below
the free pointer changed (Reported).

Every stage writes above everything that the stages before it have written, except the report, which
writes the output. So each lemma hands on what the earlier stages have left, in a memory that agrees
with the earlier one below the area just written.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec2

open ThreeSumApsp.Spec

/-! ## The local variables and the cells of the directory -/

namespace Solver

/-- Local 10 of the solver: m. -/
abbrev Expo : ℕ := 10
/-- Local 11 of the solver: a power of four. -/
abbrev Pow4 : ℕ := 11
/-- Local 12 of the solver: L = 19 m. -/
abbrev Levels : ℕ := 12
/-- Local 13 of the solver: takes the results of the calls. -/
abbrev Void : ℕ := 13
/-- Local 14 of the solver: the address of TID. -/
abbrev AdrTid : ℕ := 14
/-- Local 16 of the solver: the number of bands. -/
abbrev Bands : ℕ := 16
/-- Local 22 of the solver: the address of PERM. -/
abbrev AdrPerm : ℕ := 22
/-- Local 23 of the solver: the number of tiles. -/
abbrev Tiles : ℕ := 23
/-- Local 26 of the solver: the address of SC. -/
abbrev AdrSc : ℕ := 26

/-- Cell 4 of the directory: L - m. -/
abbrev DirOuter : ℕ := 4
/-- Cell 7 of the directory: K₀. -/
abbrev DirRoot : ℕ := 7
/-- Cell 9 of the directory: the number of bands. -/
abbrev DirBands : ℕ := 9
/-- Cell 10 of the directory: 10^L. -/
abbrev DirLeaves : ℕ := 10
/-- Cell 17 of the directory: the address of the powers of ten. -/
abbrev DirP10 : ℕ := 17
/-- Cell 21 of the directory: the address of the table of subsets. -/
abbrev DirMask : ℕ := 21
/-- Cell 22 of the directory: the address of the bands of the rows. -/
abbrev DirBand : ℕ := 22
/-- Cell 24 of the directory: the address of the base-3 digits. -/
abbrev DirDig3 : ℕ := 24
/-- Cell 26 of the directory: the address of the encodings of the row bands. -/
abbrev DirEncA : ℕ := 26
/-- Cell 27 of the directory: the address of the encodings of the column bands. -/
abbrev DirEncB : ℕ := 27
/-- Cell 30 of the directory: the end of the shared block. -/
abbrev DirEnd : ℕ := 30

end Solver

open ThinArg Solver

/-! ## The text -/

/-- The report. -/
def reportCall : Stmt :=
  .call pReport [v Wanted, v AdrPerm, v AdrSc +' v Wanted, v AdrOut] Void

/-- The pruned recursions, and what follows. -/
def fromTiles : Stmt :=
  .call pRunTiles [v Bands, v Levels, M (v Free +' k DirLeaves), M (v Free +' k DirEncA),
    M (v Free +' k DirEncB), v AdrPerm +' v Wanted +' v Wanted +' v Tiles +' k 11, v AdrSc,
    v AdrSc +' v Wanted, v AdrSc +' v Wanted +' v Wanted, M (v Free +' k DirP10)] Void ;;
  reportCall

/-- The codes in sorted order, and what follows. -/
def fromGather : Stmt :=
  .set AdrSc (v AdrPerm +' v Wanted +' v Wanted +' v Tiles +' k 11 +' v Tiles +' k 1) ;;
  .call pGather [v Wanted, v AdrPerm, v AdrTid +' v Wanted, v AdrSc] Void ;;
  fromTiles

/-- The sort, and what follows. -/
def fromSort : Stmt :=
  .set AdrPerm (v AdrTid +' v Wanted +' v Wanted +' v Wanted *' v Levels) ;;
  .set Tiles (v Bands *' v Bands) ;;
  .call pSortWanted [v Wanted, v Levels, v Tiles, v AdrTid, v AdrTid +' v Wanted +' v Wanted,
    v AdrPerm] Void ;;
  fromGather

/-- Tiles, codes and digits of the wanted positions, and what follows. -/
def fromWanted : Stmt :=
  .set AdrTid (M (v Free +' k DirEnd)) ;;
  .set Bands (M (v Free +' k DirBands)) ;;
  .call pWanted [v Wanted, v Levels, M (v Free +' k DirOuter), v Rows, M (v Free +' k DirRoot),
    v Bands, v AdrWI, v AdrWJ, M (v Free +' k DirBand), M (v Free +' k DirDig3),
    M (v Free +' k DirMask), v AdrTid] Void ;;
  fromSort

/-- The shared stage, and what follows. -/
def fromShared : Stmt :=
  .set Levels (k 19 *' v Expo) ;;
  .call pShared [v Levels, v Expo, v Rows, v Cols, v AdrX, v AdrY, v Free] Void ;;
  fromWanted

/-- The local variables after the search for m.  Local 1 is D, which only the shared stage reads;
locals 3 (the bound on the entries) and 11 (a power of four) are never read.  The last seven
arguments are the values of Levels, Void, AdrTid, Bands, AdrPerm, Tiles and AdrSc. -/
def solverLocals (p : Par) (w : ℕ) (u e1 e11 : ℤ) (ax ay wi wj out fr : ℕ)
    (levels₀ void₀ tid₀ bands₀ perm₀ tiles₀ sc₀ : ℤ) : List ℤ :=
  [(p.N : ℤ), e1, (w : ℤ), u, (ax : ℤ), (ay : ℤ), (wi : ℤ), (wj : ℤ), (out : ℤ), (fr : ℤ),
    (p.m : ℤ),
    e11, levels₀, void₀, tid₀, 0, bands₀, 0, 0, 0, 0, 0, perm₀, tiles₀, 0, 0, sc₀]

/-- The entries of the procedures that the solver calls, all with one constant. -/
structure MainCallees (lim : Limits) (P : Program) (c : ℕ) : Prop where
  shared : SharedSpec lim P c
  wanted : WantedSpec lim P c
  sort : SortWantedSpec lim P c
  gather : GatherSpec lim P c
  tiles : RunTilesSpec lim P c
  report : ReportSpec lim P c

/-- What the stages ask of the limits; A bounds the encoded numbers. -/
structure StageLimits (lim : Limits) (p : Par) (hmL : p.m ≤ p.L)
    (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (w fr d : ℕ) (A : ℤ) : Prop where
  depth : d + p.L + 5 ≤ lim.depth
  space : p.end5 fr w ≤ lim.space
  ten : ((10 ^ (p.L + 1) : ℕ) : ℤ) ≤ lim.word
  bands : (((p.nB + 1) * (p.nB + 1) : ℕ) : ℤ) ≤ lim.word
  encA : ∀ β, ∀ e ∈ arrT (encodingL (bandArrayL (stdLayout hmL) X β)), |e| ≤ A
  encB : ∀ β, ∀ e ∈ arrT (encodingR (bandArrayR (stdLayout hmL) Y β)), |e| ≤ A
  room : 10 ^ p.L * (A * A) ≤ lim.word

/-- What the proofs use of the limits. -/
theorem StageLimits.arith {lim : Limits} {p : Par} {hmL : p.m ≤ p.L}
    {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ} {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ} {w fr d : ℕ}
    {A : ℤ} (lims : StageLimits lim p hmL X Y w fr d A) (std : Std lim) :
    (lim.space : ℤ) ≤ lim.word ∧ 100 ≤ lim.word ∧ p.end5 fr w ≤ lim.space
      ∧ d + p.L + 5 ≤ lim.depth :=
  ⟨std.space_le, std.const_le, lims.space, lims.depth⟩

/-- The task of the stages: the w wanted positions (I i, J i) are positions of the product, no two
are equal, V i is the entry of XY at the i-th of them, and the output lies below the free pointer.
-/
structure WantedJob (p : Par) (X : Matrix (Fin p.N) (Fin (D p.m)) ℤ)
    (Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ) (w out fr : ℕ) (I J : ℕ → ℕ) (V : ℕ → ℤ) : Prop where
  hI : ∀ i < w, I i < p.N
  hJ : ∀ i < w, J i < p.N
  inj : ∀ i < w, ∀ j < w, I i = I j → J i = J j → i = j
  hV : ∀ i (hi : i < w), V i = (X * Y) ⟨I i, hI i hi⟩ ⟨J i, hJ i hi⟩
  hout : out + w ≤ fr

/-- What the solver has to reach: the values V are in the cells from out on, and nothing else below
the free pointer has changed since the memory μ of the call. -/
def Reported (μ : ℕ → ℤ) (fr out w : ℕ) (V : ℕ → ℤ) (σ' : State) : Prop :=
  (∀ j < w, σ'.mem (out + j) = V j) ∧ KeptBut μ σ'.mem fr out w

/-! ## The times: each stage with everything that follows it -/

/-- The report. -/
def timeReport (c w : ℕ) : ℕ := 8 + c * (w + 1)
/-- The pruned recursions, whose work is at most work, and what follows. -/
def timeFromTiles (c w work : ℕ) : ℕ := 38 + c * work + timeReport c w
/-- The codes in sorted order, and what follows. -/
def timeFromGather (c w work : ℕ) : ℕ := 22 + c * (w + 1) + timeFromTiles c w work
/-- The sort, and what follows. -/
def timeFromSort (c : ℕ) (p : Par) (w work : ℕ) : ℕ :=
  26 + c * ((p.L + 1) * (w + 10) + p.nB * p.nB + 1) + timeFromGather c w work
/-- Tiles, codes and digits of the wanted positions, and what follows. -/
def timeFromWanted (c : ℕ) (p : Par) (w work : ℕ) : ℕ :=
  39 + c * ((w + 1) * (p.L + 1)) + timeFromSort c p w work
/-- The shared stage, and what follows. -/
def timeFromShared (c : ℕ) (p : Par) (w work : ℕ) : ℕ :=
  13 + c * sharedShape p + timeFromWanted c p w work

variable {lim : Limits} {P : Program} {c d : ℕ} {p : Par} {hmL : p.m ≤ p.L}
  {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ} {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ} {w : ℕ}
  {u e1 e11 : ℤ} {ax ay wi wj out fr : ℕ} {A : ℤ} {I J : ℕ → ℕ} {V : ℕ → ℤ} {μ : ℕ → ℤ}

/-! ## The report -/

/-- **The report**: the values stand in sorted order in the cells from SV on, and π is the sorting
permutation. -/
theorem reportCall_ends (std : Std lim) (C : MainCallees lim P c) (hd : d + 1 ≤ lim.depth)
    {levels₀ void₀ tid₀ bands₀ tiles₀ : ℤ} {μ5 : ℕ → ℤ} {π : List ℕ} (hsp : p.end5 fr w ≤ lim.space)
    (hπ : SegN μ5 (p.aPERM fr w) π) (hperm : π.Perm (List.range w))
    (hval : ∀ i < w, μ5 (p.aSV fr w + i) = V (π.getD i 0)) (kept : ∀ a < fr, μ5 a = μ a)
    (hout : out + w ≤ fr) :
    Ends lim P d reportCall
      ⟨frame (solverLocals p w u e1 e11 ax ay wi wj out fr levels₀ void₀ tid₀ bands₀ (p.aPERM fr w)
        tiles₀ (p.aSC fr w)), μ5⟩ (timeReport c w) (Reported μ fr out w V) := by
  have hw := std.space_le
  have hplaces := p.places fr
  have hplaces5 := p.places5 fr w
  have hlen : π.length = w := by rw [hperm.length_eq, List.length_range]
  have hmem : ∀ i, i ∈ π ↔ i < w := fun i => by rw [hperm.mem_iff, List.mem_range]
  unfold reportCall solverLocals timeReport
  -- report(w, PERM, SV, out)
  light_call (C.report w (p.aPERM fr w) (p.aSV fr w) out π (readSeg μ5 (p.aSV fr w) w) μ5 hπ
    seg_readSeg hlen (by simp) (hperm.symm.nodup List.nodup_range) (fun i hi => (hmem i).mp hi)
    (by omega) (by omega) (by omega) (by omega)) with r μ6 ⟨hwritten, hfr⟩
  refine ⟨fun j hj => ?_, fun a ⟨ha, ho⟩ => (hfr a ho).trans (kept a ha)⟩
  -- position j is the i-th in sorted order for some i
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hmem j).mpr hj)
  have hcell := hwritten i (by omega)
  rw [List.getD_eq_getElem _ _ hi] at hcell
  change μ6 (out + π[i]) = _
  rw [hcell, ← List.getD_eq_getElem π 0 hi, ← hval i (by omega)]
  simp [readSeg, show i < w by omega]

/-! ## The pruned recursions -/

/-- What the pruned recursions ask for is there after the sort: the encodings and the powers of ten
from the shared stage, the first position of each tile, and the codes in sorted order. -/
theorem tilesPre (lims : StageLimits lim p hmL X Y w fr d A) {μ4 : ℕ → ℤ} {π : List ℕ}
    (h : SortedPre p w I J π) (shared : SharedReady p hmL ax ay fr X Y μ4)
    (hstart : ∀ t ≤ p.nB * p.nB, μ4 (p.aSTART fr w + t) = startNo p w I J t)
    (hsc : ∀ i (hi : i < π.length), μ4 (p.aSC fr w + i) = codeNo p I J π[i]) :
    TilesPre lim μ4
      { nB := p.nB, L := p.L, enca := p.aENCA fr, encb := p.aENCB fr, start := p.aSTART fr w
        sc := p.aSC fr w, sv := p.aSV fr w, sp := p.aSTK fr w, p10 := p.aP10 fr, w := w
        EA := fun β => arrT (encodingL (bandArrayL (stdLayout hmL) X β))
        EB := fun β => arrT (encodingR (bandArrayR (stdLayout hmL) Y β))
        s := startNo p w I J, codes := tileCodes p w I J π, A := A, B := A } := by
  have hsp := lims.space
  have hplaces := p.places fr
  have hplaces5 := p.places5 fr w
  simp only [Par.T] at hplaces
  exact
    { hp10 := shared.p10
      hea := shared.encA
      heb := shared.encB
      lea := fun β _ => length_arrT _
      leb := fun β _ => length_arrT _
      hstart := hstart
      mono := fun t _ => startNo_mono p w I J t
      s_le := h.startNo_last.le
      hcodes := fun t _ k hk => by
        obtain ⟨hlt, hcode, -⟩ := h.getElem_tileCodes t (show k < _ by simpa using hk)
        rw [Nat.add_assoc, hsc _ hlt, List.getElem_map, hcode]
      lcodes := fun t _ => h.length_tileCodes t
      sorted := fun t _ => h.tileCodes_sorted t
      small := fun t _ => h.tileCodes_lt t
      boundA := fun β _ => lims.encA β
      boundB := fun β _ => lims.encB β
      room := lims.room
      ten := lims.ten }

/-- After the pruned recursions the cells of SV hold the wanted entries in sorted order: the i-th
position in sorted order is the k-th of some tile, and there the pruned recursion returns the entry
of XY. -/
theorem sorted_values (job : WantedJob p X Y w out fr I J V) {μ5 : ℕ → ℤ} {π : List ℕ} {sv : ℕ}
    (h : SortedPre p w I J π)
    (hvals : ∀ β < p.nB, ∀ β' < p.nB, Seg μ5 (sv + startNo p w I J (β * p.nB + β'))
      (prunedList (arrT (encodingL (bandArrayL (stdLayout hmL) X β)))
        (arrT (encodingR (bandArrayR (stdLayout hmL) Y β'))) p.L 0
        (tileCodes p w I J π (β * p.nB + β')))) :
    ∀ i < w, μ5 (sv + i) = V (π.getD i 0) := by
  intro i hi
  have hlen := h.length_eq
  obtain ⟨β, hβ, β', hβ', k, hk, rfl⟩ := h.exists_place hi
  have hlt : startNo p w I J (β * p.nB + β') + k < π.length := by omega
  have hiw : π[startNo p w I J (β * p.nB + β') + k] < w := h.mem_iff.mp (List.getElem_mem hlt)
  have hkl : k < (prunedList (arrT (encodingL (bandArrayL (stdLayout hmL) X β)))
      (arrT (encodingR (bandArrayR (stdLayout hmL) Y β'))) p.L 0
      (tileCodes p w I J π (β * p.nB + β'))).length := by
    rw [h.length_prunedList _ _ hβ']
    exact hk
  have hval := h.tile_value X Y hβ' hk (List.getElem?_eq_getElem hlt) hiw
  rw [List.getD_eq_getElem _ _ hkl] at hval
  rw [List.getD_eq_getElem _ _ hlt, job.hV _ hiw, ← hval, ← hvals β hβ β' hβ' k hkl, Nat.add_assoc]

/-- **The pruned recursions**, and what follows. -/
theorem fromTiles_ends (std : Std lim) (C : MainCallees lim P c)
    (lims : StageLimits lim p hmL X Y w fr d A)
    (job : WantedJob p X Y w out fr I J V) {void₀ tid₀ : ℤ} {μ4 : ℕ → ℤ} {π : List ℕ}
    (h : SortedPre p w I J π) (shared : SharedReady p hmL ax ay fr X Y μ4)
    (kept : ∀ a < fr, μ4 a = μ a) (hπ : SegN μ4 (p.aPERM fr w) π)
    (hstart : ∀ t ≤ p.nB * p.nB, μ4 (p.aSTART fr w + t) = startNo p w I J t)
    (hsc : ∀ i (hi : i < π.length), μ4 (p.aSC fr w + i) = codeNo p I J π[i]) :
    Ends lim P d fromTiles
      ⟨frame (solverLocals p w u e1 e11 ax ay wi wj out fr p.L void₀ tid₀ p.nB (p.aPERM fr w)
        ((p.nB * p.nB : ℕ) : ℤ) (p.aSC fr w)), μ4⟩
      (timeFromTiles c w (tilesShape p.nB p.L (tileCodes p w I J π))) (Reported μ fr out w V) := by
  have hlim := lims.arith std
  have hplaces := p.places fr
  have hplaces5 := p.places5 fr w
  have hlen := h.length_eq
  unfold fromTiles solverLocals timeFromTiles
  -- runTiles(nB, L, 10^L, ENCA, ENCB, START, SC, SV, STK, P10)
  light_call (C.tiles _ μ4 (tilesPre lims h shared hstart hsc) _ (by light_arith))
    using shared.dirs, Par.T with r μ5 ⟨hvals, hfr⟩
  dsimp only at hvals hfr
  have low : ∀ a, a < p.aSV fr w → μ5 a = μ4 a := fun a ha => hfr a (by omega)
  exact (reportCall_ends std C (by omega) lims.space
    (hπ.congr fun i hi => low _ (by simp at hi; omega))
    h.perm (sorted_values job h hvals) (fun a ha => (low a (by omega)).trans (kept a ha))
    job.hout).mono (by light_time) fun _ hq => hq

/-! ## The codes in sorted order -/

/-- **The codes in sorted order**, and what follows. -/
theorem fromGather_ends (std : Std lim) (C : MainCallees lim P c)
    (lims : StageLimits lim p hmL X Y w fr d A)
    (job : WantedJob p X Y w out fr I J V) {void₀ sc₀ : ℤ} {μ3 : ℕ → ℤ} {π : List ℕ}
    (h : SortedPre p w I J π) (shared : SharedReady p hmL ax ay fr X Y μ3)
    (kept : ∀ a < fr, μ3 a = μ a) (hπ : SegN μ3 (p.aPERM fr w) π)
    (hstart : ∀ t ≤ p.nB * p.nB, μ3 (p.aSTART fr w + t) = startNo p w I J t)
    (hcode : ∀ i < w, μ3 (p.aCODE fr w + i) = codeNo p I J i) :
    Ends lim P d fromGather
      ⟨frame (solverLocals p w u e1 e11 ax ay wi wj out fr p.L void₀ (p.aTID fr w) p.nB
        (p.aPERM fr w) ((p.nB * p.nB : ℕ) : ℤ) sc₀), μ3⟩
      (timeFromGather c w (tilesShape p.nB p.L (tileCodes p w I J π))) (Reported μ fr out w V) := by
  have hlim := lims.arith std
  have hplaces := p.places fr
  have hplaces5 := p.places5 fr w
  have hlen := h.length_eq
  unfold fromGather solverLocals timeFromGather
  -- SC := PERM + w + w + nT + 11 + nT + 1
  light_set (p.aSC fr w : ℕ)
  -- gather(w, PERM, CODE, SC)
  light_call (C.gather w (p.aPERM fr w) (p.aCODE fr w) (p.aSC fr w) μ3 π (by omega) hlen
    hπ (fun i hi => h.mem_iff.mp hi) (by omega) (by omega)) with r μ4 ⟨hg, hfr⟩
  have low : ∀ a, a < p.aSC fr w → μ4 a = μ3 a := fun a ha => hfr a (Or.inl ha)
  light_piece (fromTiles_ends std C lims job h (shared.of_agree fun a ha _ => low a (by omega))
    (fun a ha => (low a (by omega)).trans (kept a ha))
    (hπ.congr fun i hi => low _ (by simp at hi; omega))
    (fun t ht => (low _ (by omega)).trans (hstart t ht))
    fun i hi => (hg i hi).trans (hcode _ (h.mem_iff.mp (List.getElem_mem hi))))

/-! ## The sort -/

/-- **The sort**, and what follows. -/
theorem fromSort_ends (std : Std lim) (C : MainCallees lim P c)
    (lims : StageLimits lim p hmL X Y w fr d A)
    (job : WantedJob p X Y w out fr I J V) {void₀ perm₀ tiles₀ sc₀ : ℤ} {μ2 : ℕ → ℤ} {work : ℕ}
    (hwork : ∀ π, SortedPre p w I J π → tilesShape p.nB p.L (tileCodes p w I J π) ≤ work)
    (shared : SharedReady p hmL ax ay fr X Y μ2) (kept : ∀ a < fr, μ2 a = μ a)
    (hrows : ∀ i < w, μ2 (p.aTID fr w + i) = tileNo p I J i
      ∧ μ2 (p.aTID fr w + w + i) = codeNo p I J i
      ∧ SegN μ2 (p.aTID fr w + 2 * w + i * p.L) (digitList 10 p.L (codeNo p I J i))) :
    Ends lim P d fromSort
      ⟨frame (solverLocals p w u e1 e11 ax ay wi wj out fr p.L void₀ (p.aTID fr w) p.nB perm₀ tiles₀
        sc₀), μ2⟩
      (timeFromSort c p w work) (Reported μ fr out w V) := by
  have hlim := lims.arith std
  have hplaces := p.places fr
  have hplaces5 := p.places5 fr w
  unfold fromSort solverLocals timeFromSort
  -- PERM := TID + w + w + w L, and the number nT = nB² of tiles
  light_set (p.aPERM fr w : ℕ)
  light_set (p.nB * p.nB : ℕ)
  -- sortWanted(w, L, nT, TID, DGT, PERM)
  light_call (C.sort
    { w := w, L := p.L, nT := p.nB * p.nB, tid := p.aTID fr w, dgt := p.aTID fr w + 2 * w
      perm := p.aPERM fr w } μ2 (tileNo p I J) (codeNo p I J)
    { space := by simp only [SortWanted.Args.room]; omega
      tidBefore := by light_arith
      dgtBefore := by light_arith
      tiles := fun i hi => (hrows i hi).1
      tileLt := fun i hi => tileNo_lt_nT hmL (job.hI i hi) (job.hJ i hi)
      codes := fun i hi => (hrows i hi).2.2
      codeLt := fun i _ => codeNo_lt_pow hmL i })
    with r μ3 ⟨⟨π, hperm, hπ, hsorted⟩, hst, hfr⟩
  dsimp only at hperm hπ hsorted hst
  have low : ∀ a, a < p.aPERM fr w → μ3 a = μ2 a := fun a ha => hfr a (Or.inl ha)
  have h : SortedPre p w I J π := ⟨hmL, job.hI, job.hJ, job.inj, hperm, hsorted⟩
  have hc := Nat.mul_le_mul_left c (hwork π h)
  refine (fromGather_ends std C lims job h (shared.of_agree fun a ha _ => low a (by omega))
    (fun a ha => (low a (by omega)).trans (kept a ha)) hπ (fun t ht => ?_)
    fun i hi => ?_).mono (by unfold timeFromGather timeFromTiles; light_time) fun _ hq => hq
  · rw [show p.aSTART fr w + t = p.aPERM fr w + 2 * w + (p.nB * p.nB + 11) + t by omega, hst t ht]
    rfl
  · exact (low _ (by omega)).trans (hrows i hi).2.1

/-! ## Tiles, codes and digits of the wanted positions -/

/-- **Tiles, codes and digits of the wanted positions**, and what follows. -/
theorem fromWanted_ends (std : Std lim) (C : MainCallees lim P c)
    (lims : StageLimits lim p hmL X Y w fr d A)
    (job : WantedJob p X Y w out fr I J V) {void₀ tid₀ bands₀ perm₀ tiles₀ sc₀ : ℤ} {μ1 : ℕ → ℤ}
    {work : ℕ}
    (hwork : ∀ π, SortedPre p w I J π → tilesShape p.nB p.L (tileCodes p w I J π) ≤ work)
    (shared : SharedReady p hmL ax ay fr X Y μ1) (kept : ∀ a < fr, μ1 a = μ a)
    (hWI : ∀ i < w, μ1 (wi + i) = I i) (hWJ : ∀ i < w, μ1 (wj + i) = J i) (hwi : wi + w ≤ fr)
    (hwj : wj + w ≤ fr) :
    Ends lim P d fromWanted
      ⟨frame (solverLocals p w u e1 e11 ax ay wi wj out fr p.L void₀ tid₀ bands₀ perm₀ tiles₀ sc₀),
        μ1⟩
      (timeFromWanted c p w work) (Reported μ fr out w V) := by
  have hlim := lims.arith std
  have hplaces := p.places fr
  have hplaces5 := p.places5 fr w
  have tab : WantedTables p μ1 (p.aBAND fr) (p.aDIG3 fr) (p.aMASK fr) (p.sharedEnd fr) :=
    { hband := shared.band
      hblock := shared.block
      hdig3 := shared.dig3
      hmask := shared.mask
      band_le := by omega
      dig3_le := by omega
      mask_le := by omega }
  unfold fromWanted solverLocals timeFromWanted
  -- TID and the number of bands, from the directory
  light_set (p.aTID fr w : ℕ) using shared.dirs
  light_set (p.nB : ℕ) using shared.dirs
  -- wanted(w, L, L - m, N, K₀, nB, WI, WJ, BAND, DIG3, MASK, TID)
  refine Ends.callToThen (C.wanted p w wi wj (p.aBAND fr) (p.aDIG3 fr) (p.aMASK fr) (p.sharedEnd fr)
    μ1 I J
    { hmL := hmL
      tab := tab
      hI := fun i hi => ⟨hWI i hi, job.hI i hi⟩
      hJ := fun i hi => ⟨hWJ i hi, job.hJ i hi⟩
      hpow := lims.ten
      hnB := lims.bands } _ (by omega)) ?_
    (by light_side [shared.dirs])
  rintro r μ2 ⟨hrows, hfr2⟩
  have low : ∀ a, a < p.sharedEnd fr → μ2 a = μ1 a := fun a ha => hfr2 a (Or.inl ha)
  light_piece (fromSort_ends std C lims job hwork (shared.of_agree fun a ha _ => low a ha)
    (fun a ha => (low a (by omega)).trans (kept a ha)) hrows)

/-! ## The shared stage -/

/-- **The shared stage**, and what follows: the whole solver after the search for m. -/
theorem fromShared_ends (std : Std lim) (C : MainCallees lim P c) (hL : p.L = 19 * p.m)
    (lims : StageLimits lim p hmL X Y w fr d A) (job : WantedJob p X Y w out fr I J V)
    {levels₀ void₀ tid₀ bands₀ perm₀ tiles₀ sc₀ U : ℤ} {work : ℕ}
    (hwork : ∀ π, SortedPre p w I J π → tilesShape p.nB p.L (tileCodes p w I J π) ≤ work)
    (pre : SharedPre lim p ax ay fr X Y U μ) (hWI : ∀ i < w, μ (wi + i) = I i)
    (hWJ : ∀ i < w, μ (wj + i) = J i) (hwi : wi + w ≤ fr) (hwj : wj + w ≤ fr) :
    Ends lim P d fromShared
      ⟨frame (solverLocals p w u p.D e11 ax ay wi wj out fr levels₀ void₀ tid₀ bands₀ perm₀ tiles₀
        sc₀), μ⟩
      (timeFromShared c p w work) (Reported μ fr out w V) := by
  have hlim := lims.arith std
  have hplaces := p.places fr
  have hplaces5 := p.places5 fr w
  unfold fromShared solverLocals timeFromShared
  -- L := 19 m
  light_set (p.L : ℕ)
  -- shared(L, m, N, D, x, y, fr)
  light_call (C.shared p hmL ax ay fr μ X Y U pre) with r μ1 ⟨shared, hfr⟩
  have low : ∀ a, a < fr → μ1 a = μ a := fun a ha => hfr a (Or.inl ha)
  exact (fromWanted_ends std C lims job hwork shared low
    (fun i hi => (low _ (by omega)).trans (hWI i hi))
    (fun i hi => (low _ (by omega)).trans (hWJ i hi)) hwi hwj).mono (by light_time) fun _ hq => hq

end Light.Sec2

end
end

section

/-!
# Theorem 5 in the light language: the running time, added up

Pure mathematics: no program occurs here.  thm5Shape p w work is the shape of the running time of
the program for Theorem 5.  For the parameters of Section 2.4.4, L = 19 m, and under the hypotheses
of Theorem 5, N ≥ D^18 and at most N²/√D wanted positions, it is at most a numeral times L
N² / D^{1/18} (thm5Shape_le), which is below the bound O(N² log² D / D^{1/18}) of the theorem
(thm5Shape_le_of_wanted).

The proof follows "The cost" in Section 2.4.4.  The shape is a polynomial in the sizes
(thm5Shape_eq), each term of which is a basic quantity times at most L + 1 (shapeOf_le).  The basic
quantities are at most a numeral times X = N² / D^{1/18}: the subsets, tiles and wanted positions
(minutiae_le), the encodings (encodings_le), the entries of the input arrays (bandArrays_le), the
leaves that the pruned recursions visit (work5_le), and N itself (le_rate).
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-- The work of the pruned recursions of all tiles, for a set W of wanted positions. -/
def work5 {m N : ℕ} (lay : Layout (19 * m) m) (W : Finset (Fin N × Fin N)) : ℕ :=
  ∑ β ∈ Finset.range (numBands (19 * m) m N), ∑ β' ∈ Finset.range (numBands (19 * m) m N),
    tileWork (19 * m) (Spec.codesOf (wantedStrings lay W β β'))

/-- D^{-1/18} N² is N² / D^{1/18}. -/
theorem rate_eq (m N : ℕ) (k : ℝ) :
    k * (D m : ℝ) ^ (-(1 / 18 : ℝ)) * (N : ℝ) ^ 2 = k * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) :=
      by
  rw [Real.rpow_neg (Nat.cast_nonneg _)]
  ring

/-- Section 2.4.4: the work of the pruned recursions is at most 66 (L + 1) N² / D^{1/18}: it is at
most 2 (L + 1) for each leaf that contributes to a wanted entry, and there are at most 33 N² /
D^{1/18} such leaves. -/
theorem work5_le {m N : ℕ} (lay : Layout (19 * m) m) (W : Finset (Fin N × Fin N))
    (hN : D m ^ 18 ≤ N)
    (hW : W.card * 2 ^ m ≤ N ^ 2) :
    (work5 lay W : ℝ) ≤ 66 * ((19 * (m : ℝ) + 1) * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ))) := by
  have hone : ∀ U : Finset (OutStr (19 * m)), tileWork (19 * m) (Spec.codesOf U) ≤ 2 *
    ((19 * m + 1) * (Leaves U).card) := by
    intro U
    unfold tileWork
    split_ifs with h
    · exact Nat.zero_le _
    · exact Spec.prunedWork_le U (Finset.nonempty_iff_ne_empty.2 fun he => h
        ((Spec.codesOf_eq_nil U).2 he))
  have hsum : work5 lay W
      ≤ 2 * ((19 * m + 1) * ∑ T ∈ tiles (19 * m) m N, (Leaves (wantedStrings lay W T.1 T.2)).card)
        := by
    unfold work5 tiles
    rw [Finset.sum_product, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun β' _ => hone _
  have hleaves := Theorem5.total_leaves lay W hN hW
  rw [rate_eq] at hleaves
  have hcast : (work5 lay W : ℝ)
      ≤ 2 * ((19 * (m : ℝ) + 1) * ((∑ T ∈ tiles (19 * m) m N,
        (Leaves (wantedStrings lay W T.1 T.2)).card : ℕ) : ℝ)) := by
    exact_mod_cast hsum
  have hm0 : (0 : ℝ) ≤ 19 * (m : ℝ) + 1 := by positivity
  have := mul_le_mul_of_nonneg_left hleaves hm0
  linarith

/-- The shape as a polynomial in the sizes: lo stands for L - m, d for D, n0 for N₀, k0 for
K₀ = ⌊√K⌋, and nB for the number of bands. -/
def shapeOf (L m lo N d n0 k0 nB w work : ℕ) : ℕ :=
  ((L + 1) ^ 2 + (k0 + 1) + (k0 * k0 + 1) * (L + 1) + (N + 1) * (lo + 1) + (d + 1) * (m + 1)
      + nB * (10 ^ L + (7 ^ L + (k0 * k0 * n0 * d + 1) * (L + 1))))
    + (w + 1) * (L + 1) + ((L + 1) * (w + 10) + nB * nB + 1) + (work + nB * nB + 1) + (w + 1)
    + (m + 1)

/-- The shape for the parameters of Theorem 5, as this polynomial. -/
theorem thm5Shape_eq (m N w work : ℕ) :
    thm5Shape (thm5Par m N) w work
      = shapeOf (19 * m) m (18 * m) N (D m) (N0 (19 * m) m) (K0 (19 * m) m) (numBands (19 * m) m N)
        w work := by
  have h : 19 * m - m = 18 * m := by omega
  simp only [thm5Shape, sharedShape, bandArrayShape, thm5Par, Par.Lo, Par.D, Par.N0, Par.K, Par.K0,
    Par.KK, Par.nB, Par.nT, Par.T,
    Par.S7, shapeOf, h]
  rfl

/-- Each basic quantity of the shape is at most a numeral times X, which stands for
N² / D^{1/18}; the work of the pruned recursions is at most a numeral times (L + 1) X. -/
structure ShapeBounds (m N d n0 k0 nB w work : ℕ) (X : ℝ) : Prop where
  one : 1 ≤ X
  levels : 19 * (m : ℝ) + 1 ≤ X
  subsets : (k0 : ℝ) * (k0 : ℝ) ≤ 18 * X
  root : (k0 : ℝ) ≤ 18 * X
  rows : (N : ℝ) ≤ X
  cols : (d : ℝ) ≤ X
  bands : (nB : ℝ) ≤ 18 * X
  tiles : (nB : ℝ) * (nB : ℝ) ≤ 18 * X
  arrays : (nB : ℝ) * (7 : ℝ) ^ (19 * m) ≤ 2 * X
  encodings : (nB : ℝ) * (10 : ℝ) ^ (19 * m) ≤ 2 * X
  entries : (nB : ℝ) * ((k0 : ℝ) * (k0 : ℝ) * (n0 : ℝ) * (d : ℝ)) ≤ 2 * X
  wanted : (w : ℝ) ≤ 18 * X
  recursions : (work : ℝ) ≤ 66 * ((19 * (m : ℝ) + 1) * X)

/-- The polynomial, bounded term by term: every term is one of the basic quantities, or one of them
times L + 1 = 19 m + 1, m + 1 or 18 m + 1. -/
theorem shapeOf_le {m N d n0 k0 nB w work : ℕ} {X : ℝ}
    (h : ShapeBounds m N d n0 k0 nB w work X) :
    (shapeOf (19 * m) m (18 * m) N d n0 k0 nB w work : ℝ) ≤ 300 * ((19 * (m : ℝ) + 1) * X) := by
  obtain ⟨hone, hlevels, hsubsets, hroot, hrows, hcols, hbands, htiles, harrays, hencodings,
    hentries, hwanted, hrecursions⟩ := h
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- the same bounds multiplied by m
  have mone := mul_le_mul_of_nonneg_left hone hm
  have mlevels := mul_le_mul_of_nonneg_left hlevels hm
  have msubsets := mul_le_mul_of_nonneg_left hsubsets hm
  have mrows := mul_le_mul_of_nonneg_left hrows hm
  have mcols := mul_le_mul_of_nonneg_left hcols hm
  have mbands := mul_le_mul_of_nonneg_left hbands hm
  have mentries := mul_le_mul_of_nonneg_left hentries hm
  have mwanted := mul_le_mul_of_nonneg_left hwanted hm
  have hmX : 0 ≤ (m : ℝ) * X := mul_nonneg hm (by linarith)
  unfold shapeOf
  push_cast
  generalize (7 : ℝ) ^ (19 * m) = s, (10 : ℝ) ^ (19 * m) = t, (m : ℝ) = M, (N : ℝ) = n,
    (d : ℝ) = d', (n0 : ℝ) = n0', (k0 : ℝ) = a, (nB : ℝ) = b, (w : ℝ) = ww, (work : ℝ) = wk at *
  linarith

/-- 19 m + 1 ≤ D^18. -/
theorem levels_le_pow (m : ℕ) : 19 * m + 1 ≤ D m ^ 18 := by
  have h1 : D m ^ 18 = 2 ^ (36 * m) := by
    unfold D
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]
    congr 1
    ring
  have h2 := Nat.lt_two_pow_self (n := 36 * m)
  rw [h1]
  omega

/-- 19 m + 1 ≤ 20 log D for m ≥ 1, since log D = m log 4 and log 4 ≥ 1. -/
theorem levels_le_log (m : ℕ) (hm : 1 ≤ m) : 19 * (m : ℝ) + 1 ≤ 20 * Real.log (D m) := by
  have h4 : 1 ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have hlog : Real.log (D m) = (m : ℝ) * Real.log 4 := by
    unfold D
    push_cast
    exact Real.log_pow 4 m
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  rw [hlog]
  linarith [mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ m by linarith)]

/-! ## The clauses of Section 2.4.4, in terms of X = N² / D^{1/18} -/

section clauses

variable {m N : ℕ}

/-- D ≥ 1. -/
private theorem one_le_D : (1 : ℝ) ≤ D m := by exact_mod_cast Nat.one_le_pow m 4 (by norm_num)

/-- D^{1/18} ≤ D. -/
private theorem D_rpow_le : (D m : ℝ) ^ (1 / 18 : ℝ) ≤ D m := by
  simpa using Real.rpow_le_rpow_of_exponent_le one_le_D (show (1 / 18 : ℝ) ≤ 1 by norm_num)

/-- N ≤ N² / D^{1/18}, because D^{1/18} ≤ D ≤ N. -/
theorem le_rate (hN : D m ^ 18 ≤ N) : (N : ℝ) ≤ (N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ) := by
  have hD1 : (1 : ℝ) ≤ D m := one_le_D
  have hDN : (D m : ℝ) ≤ N := by exact_mod_cast D_le_of_D_pow_le hN
  rw [le_div_iff₀ (by positivity), sq]
  exact mul_le_mul_of_nonneg_left (D_rpow_le.trans hDN) (Nat.cast_nonneg N)

/-- "O(L) operations per subset, per tile, and per position of W": there are at most
18 N² / D^{1/18} of these objects, for any number w ≤ N²/√D of wanted positions. -/
theorem minutiae_le {w : ℕ} (hN : D m ^ 18 ≤ N) (hw : w * 2 ^ m ≤ N ^ 2) :
    (K (19 * m) m : ℝ) + (numBands (19 * m) m N : ℝ) ^ 2 + w
      ≤ 18 * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) := by
  -- a set of w positions
  obtain ⟨W, -, hWc⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin N × Fin N))) (n := w) (by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      calc w ≤ w * 2 ^ m := Nat.le_mul_of_pos_right _ (by positivity)
        _ ≤ N ^ 2 := hw
        _ = N * N := sq N)
  have htiles : (tiles (19 * m) m N).card = numBands (19 * m) m N ^ 2 := by simp [tiles, sq]
  have hmin := minutiae_total_le m N W hN (by rw [hWc]; exact hw)
  rw [htiles, hWc, rate_eq] at hmin
  exact_mod_cast hmin

/-- "the encodings cost […] O(2^{-m/9} N²) operations": the encodings of all row bands have at most
2 N² / D^{1/18} entries. -/
theorem encodings_le (hN : D m ^ 18 ≤ N) :
    (numBands (19 * m) m N : ℝ) * (10 : ℝ) ^ (19 * m)
      ≤ 2 * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) := by
  have henc := encodings_total_le m N hN
  rw [rate_eq] at henc
  push_cast at henc
  linarith

/-- The entries written into the input arrays of all the bands together:
n_B K₀² N₀ D = (padded N) · K₀ D ≤ 2N · N / D^{1/18}, because K₀ D² ≤ K N₀ ≤ N. -/
theorem bandArrays_le (hN : D m ^ 18 ≤ N) :
    (numBands (19 * m) m N : ℝ)
        * ((K0 (19 * m) m : ℝ) * (K0 (19 * m) m : ℝ) * (N0 (19 * m) m : ℝ) * (D m : ℝ))
      ≤ 2 * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) := by
  have hD1 : (1 : ℝ) ≤ D m := one_le_D
  have hr0 : 0 < (D m : ℝ) ^ (1 / 18 : ℝ) := by positivity
  have hrD : (D m : ℝ) ^ (1 / 18 : ℝ) ≤ D m := D_rpow_le
  have hDD : D m ^ 2 ≤ N0 (19 * m) m := by
    unfold D N0
    rw [show 19 * m - m = 18 * m by omega]
    calc (4 ^ m) ^ 2 = 16 ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      _ ≤ (3 ^ 18) ^ m := Nat.pow_le_pow_left (by norm_num) m
      _ = 3 ^ (18 * m) := (pow_mul 3 18 m).symm
  have hpad : (numBands (19 * m) m N : ℝ) * ((K0 (19 * m) m : ℝ) * (N0 (19 * m) m : ℝ))
      ≤ 2 * N := by exact_mod_cast padN_le_two_mul_of_D_pow_le m N hN
  have hKD : (K0 (19 * m) m : ℝ) * (D m : ℝ) ^ 2 ≤ N := by
    exact_mod_cast (Nat.mul_le_mul (Nat.sqrt_le_self _) hDD).trans
        (K_mul_N0_le m N hN)
  generalize (D m : ℝ) ^ (1 / 18 : ℝ) = r, (numBands (19 * m) m N : ℝ) = b,
    (N0 (19 * m) m : ℝ) = n0 at *
  have hK0 : (0 : ℝ) ≤ K0 (19 * m) m := Nat.cast_nonneg _
  generalize (K0 (19 * m) m : ℝ) = a, (D m : ℝ) = d at *
  have hKDr : a * d ≤ (N : ℝ) / r := by
    rw [le_div_iff₀ hr0]
    calc a * d * r ≤ a * d * d := mul_le_mul_of_nonneg_left hrD (mul_nonneg hK0 (by linarith))
      _ = a * d ^ 2 := by ring
      _ ≤ N := hKD
  calc b * (a * a * n0 * d) = b * (a * n0) * (a * d) := by ring
    _ ≤ 2 * N * ((N : ℝ) / r) := mul_le_mul hpad hKDr (mul_nonneg hK0 (by linarith)) (by positivity)
    _ = 2 * ((N : ℝ) ^ 2 / r) := by ring

end clauses

/-- **The shape of the running time is O(L N² / D^{1/18})**, in terms of numbers: w ≤ N²/√D wanted
positions, and work within the bound of work5_le. -/
theorem thm5Shape_le (m N w work : ℕ) (hN : D m ^ 18 ≤ N) (hw : w * 2 ^ m ≤ N ^ 2)
    (hwork : (work : ℝ)
      ≤ 66 * ((19 * (m : ℝ) + 1) * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)))) :
    (thm5Shape (thm5Par m N) w work : ℝ)
      ≤ 300 * ((19 * (m : ℝ) + 1) * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ))) := by
  have hNX := le_rate hN
  have hmin := minutiae_le hN hw
  have henc := encodings_le hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast one_le_of_D_pow_le hN
  have hDN : (D m : ℝ) ≤ N := by exact_mod_cast D_le_of_D_pow_le hN
  have hLN : 19 * (m : ℝ) + 1 ≤ N := by exact_mod_cast (levels_le_pow m).trans hN
  have hKK : (K0 (19 * m) m : ℝ) * K0 (19 * m) m ≤ K (19 * m) m := by
    exact_mod_cast Nat.sqrt_le (K (19 * m) m)
  have hK0 : (K0 (19 * m) m : ℝ) ≤ K (19 * m) m := by
    exact_mod_cast Nat.sqrt_le_self (K (19 * m) m)
  have hB : (numBands (19 * m) m N : ℝ) ≤ (numBands (19 * m) m N : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by norm_num) _
  have harr : (numBands (19 * m) m N : ℝ) * (7 : ℝ) ^ (19 * m)
      ≤ 2 * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (Nat.cast_nonneg _)).trans henc
  have hK : (0 : ℝ) ≤ K (19 * m) m := Nat.cast_nonneg _
  have hw0 : (0 : ℝ) ≤ w := Nat.cast_nonneg _
  have hBB : (0 : ℝ) ≤ (numBands (19 * m) m N : ℝ) ^ 2 := by positivity
  rw [thm5Shape_eq]
  exact shapeOf_le
    { one := by linarith
      levels := by linarith
      subsets := by linarith
      root := by linarith
      rows := hNX
      cols := by linarith
      bands := by linarith
      tiles := by linarith [sq (numBands (19 * m) m N : ℝ)]
      arrays := harr
      encodings := henc
      entries := bandArrays_le hN
      wanted := by linarith
      recursions := hwork }

/-- **The shape of the running time is O(N² log D / D^{1/18})**, for a set W of wanted positions. -/
theorem thm5Shape_le_log {m N : ℕ} (lay : Layout (19 * m) m) (W : Finset (Fin N × Fin N))
    (hm : 1 ≤ m) (hN : D m ^ 18 ≤ N) (hW : W.card * 2 ^ m ≤ N ^ 2) :
    (thm5Shape (thm5Par m N) W.card (work5 lay W) : ℝ)
      ≤ 6000 * ((N : ℝ) ^ 2 * Real.log (D m) / (D m : ℝ) ^ (1 / 18 : ℝ)) := by
  have h := thm5Shape_le m N W.card (work5 lay W) hN hW (work5_le lay W hN hW)
  have hlog := levels_le_log m hm
  have hX0 : 0 ≤ (N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ) := by positivity
  have e1 : (N : ℝ) ^ 2 * Real.log (D m) / (D m : ℝ) ^ (1 / 18 : ℝ)
      = Real.log (D m) * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) := by ring
  rw [e1]
  generalize (N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ) = X at h hX0 ⊢
  have h1 : (19 * (m : ℝ) + 1) * X ≤ 20 * Real.log (D m) * X :=
    mul_le_mul_of_nonneg_right hlog hX0
  linarith

/-- **The shape of the running time is within the bound of Theorem 5**, for a set W of wanted
positions. -/
theorem thm5Shape_le_of_wanted {m N : ℕ} (lay : Layout (19 * m) m) (W : Finset (Fin N × Fin N))
    (hm : 1 ≤ m) (hN : D m ^ 18 ≤ N) (hW : W.card * 2 ^ m ≤ N ^ 2) :
    (thm5Shape (thm5Par m N) W.card (work5 lay W) : ℝ)
      ≤ 6000 * ((N : ℝ) ^ 2 * Real.log (D m) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) := by
  refine (thm5Shape_le_log lay W hm hN hW).trans ?_
  have hlog := levels_le_log m hm
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog1 : 1 ≤ Real.log (D m) := by linarith
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hlog1 (by norm_num)) (by positivity))
    (by positivity)) (by norm_num)

end Light.Sec2

end
end

section

/-!
# Theorem 5: the solver

thm5(N, D, w, U, x, y, wi, wj, out, fr) is the algorithm of Section 2.4.4: find m with D = 4^m; the
shared stage (tables, encodings of all row bands and column bands); the tile, the output string and
its digits for every wanted position; the sort by tile and string; the strings in sorted order; the
pruned recursion on every tile that has a wanted position; the report.  The work area begins at the
free pointer fr.

The result is thm5_spec: on an instance of the thin matrix product in the regime of Theorem 5, the
wanted entries of XY end up in the cells from out on, nothing else below fr changes, and the run
takes at most 2 c + 100 times thm5Shape steps, where c is the constant with which the called
procedures meet their entries.  findM_spec treats the search for m; everything after it is
fromShared_ends, which is stated for arbitrary parameters.  tilesShape_le gives the shape of the
time of the pruned recursions, whatever the sorting permutation, and thm5_time compares the sum of
the times with the shape.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

open ThinArg Solver

/-- The search for m with D = 4^m. -/
def findM : Stmt :=
  .while (v Pow4 <' v Cols) (
    .set Pow4 (v Pow4 *' k 4) ;;
    .set Expo (v Expo +' k 1))

/-- thm5(N, D, w, U, x, y, wi, wj, out, fr): the search for m, then the six stages.  Locals 0 to 9
are the arguments.  Everything that is not in a local is read from the directory, which the shared
stage leaves in the 32 cells from fr on. -/
def thm5Body : Stmt :=
  .set Pow4 (k 1) ;;
  findM ;;
  fromShared

/-- What the solver asks of the limits, when it is called at depth d with the free pointer fr: what
the stages ask, for the parameters and the matrices of the instance, and room for 7^{L+1} U. A
bounds the encoded numbers. -/
structure SolverLimits (lim : Limits) (x : ThinInst) (m fr d : ℕ) (A : ℤ) : Prop
  extends StageLimits lim (thm5Par m x.N) (show m ≤ 19 * m by omega) (ThinX x m) (ThinY x m) x.w fr
    d A where
  seven : 7 ^ (19 * m + 1) * (x.U : ℤ) ≤ lim.word

/-- The work of the pruned recursions on all the tiles, for the wanted positions of an instance. -/
def thinWork (x : ThinInst) (m : ℕ) : ℕ :=
  work5 (Spec.stdLayout (show m ≤ 19 * m by omega)) (ThinW x)

/-- The local variables after i rounds of the search for m. -/
def searchLocals (x : ThinInst) (fr : ℕ) (u : ℤ) (i : ℕ) : List ℤ :=
  [(x.N : ℤ), (x.D : ℤ), (x.w : ℤ), u, (x.x : ℤ), (x.y : ℤ), (x.wi : ℤ), (x.wj : ℤ), (x.out : ℤ),
    (fr : ℤ), (i : ℤ), ((4 ^ i : ℕ) : ℤ)]

variable {lim : Limits} {P : Program} {c d : ℕ}

/-- **The search for m**: after i rounds local 10 holds i and local 11 holds 4^i. -/
theorem findM_spec (std : Std lim) (x : ThinInst) (μ : ℕ → ℤ) (fr m : ℕ) (u : ℤ)
    (hD : x.D = 4 ^ m) (hsp : x.D ≤ lim.space) :
    Ends lim P d findM ⟨frame (searchLocals x fr u 0), μ⟩ (12 * m + 4) fun σ' =>
      σ' = ⟨frame (searchLocals x fr u m), μ⟩ := by
  have hw := std.space_le
  have h100 := std.const_le
  unfold findM
  refine Ends.whileBlock (fun i σ => σ = ⟨frame (searchLocals x fr u i), μ⟩) m rfl ?round ?done
  case round =>
    rintro i _ hi rfl
    have hpow : (4 : ℤ) ^ i * 4 ≤ x.D := by
      rw [hD, ← pow_succ]
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hi
    have hil : (i : ℤ) < 4 ^ i := by exact_mod_cast Nat.lt_pow_self (n := i) (by norm_num : 1 < 4)
    refine ⟨by simp, by simp [searchLocals]; omega, by light_side [searchLocals], ?_⟩
    simp [searchLocals, update_frame_setLocal, pow_succ]
  case done =>
    rintro _ rfl
    exact ⟨by simp, by simp [searchLocals, hD], rfl⟩

/-- The sum of the times of the statements is within the bound. -/
theorem thm5_time (c w : ℕ) (p : Par) (W : ℕ) :
    2 + (12 * p.m + 4 + timeFromShared c p w (p.nB * p.nB + p.nB + 1 + W))
      ≤ (2 * c + 100) * thm5Shape p w W := by
  unfold timeFromShared timeFromWanted timeFromSort timeFromGather timeFromTiles timeReport
    thm5Shape Par.nT
  have hnB : p.nB ≤ p.nB * p.nB + 1 := by
    rcases Nat.eq_zero_or_pos p.nB with h | h
    · omega
    · exact (Nat.le_mul_of_pos_left p.nB h).trans (Nat.le_succ _)
  have hc := Nat.mul_le_mul_left c hnB
  generalize sharedShape p = S, (w + 1) * (p.L + 1) = a, (p.L + 1) * (w + 10) = b,
    p.nB * p.nB = t at *
  have hsort : c * (b + t + 1) = c * b + c * t + c := by ring
  have htiles : c * (t + p.nB + 1 + W) = c * t + c * p.nB + c + c * W := by ring
  have hlist : c * (w + 1) = c * w + c := by ring
  have hc' : c * (t + 1) = c * t + c := by ring
  have hright : (2 * c + 100) * (S + a + (b + t + 1) + (W + t + 1) + (w + 1) + (p.m + 1))
      = 2 * (c * S) + 2 * (c * a) + 2 * (c * b) + 4 * (c * t) + 2 * (c * W) + 2 * (c * w)
        + 2 * (c * p.m) + 8 * c + 100 * (S + a + b + 2 * t + W + w + p.m + 4) := by ring
  omega

/-- The shape of the time of the pruned recursions is nB² + nB + 1 plus thinWork, whatever the
sorting permutation. -/
theorem tilesShape_le {x : ThinInst} {m fr : ℕ} {μ : ℕ → ℤ} (hpre : x.Pre μ fr) (π : List ℕ)
    (h : SortedPre (thm5Par m x.N) x.w (thinI x) (thinJ x) π) :
    tilesShape (thm5Par m x.N).nB (thm5Par m x.N).L
      (tileCodes (thm5Par m x.N) x.w (thinI x) (thinJ x) π)
      ≤ (thm5Par m x.N).nB * (thm5Par m x.N).nB + (thm5Par m x.N).nB + 1 + thinWork x m := by
  refine Nat.add_le_add_left (le_of_eq ?_) _
  refine Finset.sum_congr rfl fun β hβ => Finset.sum_congr rfl fun β' hβ' => ?_
  rw [h.tileCodes_eq_codesOf (Finset.mem_range.mp hβ'),
    thinW_eq_wantedSet hpre]
  rfl

/-- What the shared stage assumes holds for an instance in the regime of Theorem 5. -/
theorem SolverLimits.sharedPre {x : ThinInst} {m fr d : ℕ} {A : ℤ} {μ : ℕ → ℤ}
    (hl : SolverLimits lim x m fr d A) (hpre : x.Pre μ fr) (reg : Regime5 x m) :
    SharedPre lim (thm5Par m x.N) x.x x.y fr (ThinX x m) (ThinY x m) x.U μ := by
  have hpD : (thm5Par m x.N).D = x.D := by rw [reg.hD]; rfl
  exact
    { space := by
        have hsp := hl.space
        have hplaces5 := (thm5Par m x.N).places5 fr x.w
        omega
      matX := matAt_thinX reg.hD hpre
      matY := matAt_thinY reg.hD hpre
      belowX := by rw [hpD]; exact hpre.belowX
      belowY := by rw [hpD]; exact hpre.belowY
      absX := abs_thinX_le hpre
      absY := abs_thinY_le hpre
      seven := hl.seven
      ten := hl.ten }

/-- What the solver of Theorem 5 does in the program P: in the regime of the theorem it leaves the
wanted entries of the product in the cells from out on, changes nothing else below the free pointer,
and takes at most K · thm5Shape steps.  It does not read its fourth argument u (the bound on the
entries). -/
def Solver5 (P : Program) (K : ℕ) : Prop :=
  ∀ (lim : Limits), Std lim → ∀ (d m : ℕ) (x : ThinInst) (μ : ℕ → ℤ) (fr : ℕ) (A u : ℤ),
    x.Pre μ fr → Regime5 x m → SolverLimits lim x m fr d A →
    Ends lim P d thm5Body
      ⟨frame [(x.N : ℤ), (x.D : ℤ), (x.w : ℤ), u, (x.x : ℤ), (x.y : ℤ), (x.wi : ℤ), (x.wj : ℤ),
        (x.out : ℤ), (fr : ℤ)], μ⟩
      (K * thm5Shape (thm5Par m x.N) x.w (thinWork x m)) fun σ' =>
        thinTask.Post x μ fr (σ'.loc 0) σ'.mem

/-- **Theorem 5, the solver**, with the constant 2 c + 100, where c is the constant with which the
called procedures meet their entries. -/
theorem thm5_spec (C : ∀ lim, Std lim → MainCallees lim P c) : Solver5 P (2 * c + 100) := by
  intro lim std d m x μ fr A u hpre reg hl
  have C := C lim std
  have h100 := std.const_le
  have hmL : (thm5Par m x.N).m ≤ (thm5Par m x.N).L := show m ≤ 19 * m by omega
  have hpD : (thm5Par m x.N).D = x.D := by rw [reg.hD]; rfl
  have hpm : (thm5Par m x.N).m = m := rfl
  have hDsp : x.D ≤ lim.space := by
    have hbelow := hpre.belowX
    have hDle : x.D ≤ x.N * x.D := Nat.le_mul_of_pos_left _ hpre.N_pos
    have hsp := hl.space
    have hplaces := (thm5Par m x.N).places fr
    have hplaces5 := (thm5Par m x.N).places5 fr x.w
    omega
  have lims : StageLimits lim (thm5Par m x.N) hmL (ThinX x m) (ThinY x m) x.w fr d A :=
    hl.toStageLimits
  have job : WantedJob (thm5Par m x.N) (ThinX x m) (ThinY x m) x.w x.out fr (thinI x) (thinJ x)
      fun i => thinEntry x.N x.D x.X x.Y (thinI x i) (thinJ x i) :=
    ⟨fun i hi => thinI_lt hpre hi, fun i hi => thinJ_lt hpre hi, thin_inj hpre,
      fun i hi => thinEntry_eq_mul reg.hD ⟨thinI x i, thinI_lt hpre hi⟩
        ⟨thinJ x i, thinJ_lt hpre hi⟩,
      hpre.belowOut⟩
  unfold thm5Body
  refine Ends.mono ?_ (thm5_time c x.w (thm5Par m x.N) (thinWork x m)) fun _ h => h
  -- pow := 1, and the search for m
  light_set 1
  refine Ends.next (12 * m + 4) ((findM_spec std x μ fr m u reg.hD hDsp).mono le_rfl ?_)
  rintro _ rfl
  -- the six stages; the further locals are 0
  have hlocs : frame (searchLocals x fr u m) =
      frame (solverLocals (thm5Par m x.N) x.w u ((thm5Par m x.N).D : ℕ) ((4 ^ m : ℕ) : ℤ) x.x x.y
        x.wi x.wj x.out fr 0 0 0 0 0 0 0) := by
    rw [hpD]
    exact (frame_append_zeros _ 15).symm
  rw [hlocs]
  light_piece (fromShared_ends std C rfl lims job (tilesShape_le hpre) (hl.sharedPre hpre reg)
    (fun i hi => mem_thinI hpre hi) (fun i hi => mem_thinJ hpre hi) hpre.belowWI hpre.belowWJ)
    with σ' ⟨hout, hkept⟩
  refine ⟨fun j hj => ?_, hkept⟩
  have hjw : j < x.w := by rwa [length_thinOut hpre] at hj
  rw [hout j hjw]
  beta_reduce
  rw [← getD_thinOut hpre hjw, List.getD_eq_getElem _ _ hj]

end Light.Sec2

end
end

section

/-!
# The thin matrix product, on all instances

The task thinTask: given an N × D matrix X and a D × N matrix Y with entries of absolute value at
most U, and w positions (rows at wi, columns at wj), write the entries of XY at these positions to
the cells from out on. Theorem 5 is about instances with D ≥ 4 a power of four, N ≥ D^18
and at most N²/√D wanted positions. A solver that other procedures call has to be right on every
instance. thin(N, D, w, U, x, y, wi, wj, out, fr) tests the regime, calls the solver of Theorem 5 in
the regime and the brute force outside it.

The file proves that thin solves the task thinTask (thin_solves), within a need that is polynomial
in the parameters (thinNeed_poly) and covers what the solver of Theorem 5 asks of the limits
(thin_limits5, "Word size" in Section 2.4.4), and within the time of Theorem 5 in the regime
(thin_shape_le, thinTimeBound_le). Together these are the running-time claim "Theorem 5" for the
light model (thin_claim).
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-- Local 10 of thin: the result of the test of the regime. -/
abbrev Thin.Expo : ℕ := 10

open ThinArg Thin in
/-- thin(N, D, w, U, x, y, wi, wj, out, fr). -/
def thinBody : Stmt :=
  .call pRegime [v Rows, v Cols, v Wanted] Expo ;;
  .ite (k 0 <' v Expo)
    (.call pThm5
      [v Rows, v Cols, v Wanted, v Bound, v AdrX, v AdrY, v AdrWI, v AdrWJ, v AdrOut, v Free] 0)
    (.call pThinBrute
      [v Rows, v Cols, v Wanted, v Bound, v AdrX, v AdrY, v AdrWI, v AdrWJ, v AdrOut, v Free] 0)

/-- The largest number that thin forms. -/
def thinWord (N D w U : ℕ) : ℕ :=
  N ^ 6 * U ^ 2 + N ^ 3 * U + N ^ 4 + (4 * D + N * D + w * D + N * N + 100) + D * (U * U)

/-- What thin needs, for the parameters N, D, w, U: the largest number formed, the cells from the
free pointer on, the levels of calls. -/
def thinNeed : List ℕ → Need
  | [N, D, w, U] => ⟨thinWord N D w U, N ^ 4 + N + 1, 19 * D + 8⟩
  | _ => ⟨0, 0, 0⟩

/-- The bound of Theorem 5, without its constant. -/
noncomputable def bound5 (N D : ℕ) : ℝ := (N : ℝ) ^ 2 * Real.log D ^ 2 / (D : ℝ) ^ (1 / 18 : ℝ)

open Classical in
/-- The time of thin on sizes N, D, w, if the solver of Theorem 5 takes at most K · thm5Shape
steps. -/
noncomputable def thinSteps (K N D w : ℕ) : ℕ :=
  cRegime * (D + 1) + 30
    + (if InRegime N D w then ⌈(K : ℝ) * 6000 * bound5 N D⌉₊ else 40 * ((w + 1) * (D + 1)))

/-- The time of thin, for the parameters N, D, w, U. -/
noncomputable def thinTime (K : ℕ) : List ℕ → ℕ
  | [N, D, w, _] => thinSteps K N D w
  | _ => 0

open Classical in
/-- The time as a function of N, D and of upper bounds on w and U; it is monotone in the bound on
w. -/
noncomputable def thinTimeBound (K : ℕ) (N D w : ℕ) (_u : ℝ) : ℝ :=
  ((cRegime * (D + 1) + 30 : ℕ) : ℝ)
    + (if InRegime N D 0 then (K : ℝ) * 6000 * bound5 N D + 1 else 0)
    + (if InRegime N D w then 0 else ((40 * ((w + 1) * (D + 1)) : ℕ) : ℝ))

/-! ## The need -/

/-- Each factor of a product of four positive numbers is at most the product. -/
private theorem le_prod_four {a b c e : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) :
    a ≤ a * (b * (c * e)) ∧ b ≤ a * (b * (c * e)) ∧ c ≤ a * (b * (c * e))
      ∧ e ≤ a * (b * (c * e)) := by
  have hce : c * e ≤ b * (c * e) := Nat.le_mul_of_pos_left _ hb
  have hbce : b * (c * e) ≤ a * (b * (c * e)) := Nat.le_mul_of_pos_left _ ha
  exact ⟨Nat.le_mul_of_pos_right a (Nat.mul_pos hb (Nat.mul_pos hc he)),
    (Nat.le_mul_of_pos_right b (Nat.mul_pos hc he)).trans hbce,
    ((Nat.le_mul_of_pos_right c he).trans hce).trans hbce,
    ((Nat.le_mul_of_pos_left e hc).trans hce).trans hbce⟩

/-- The need is polynomial in the parameters: each of them is at most
Q = (N + 1) (D + 1) (w + 1) (U + 1), and the three numbers are polynomials of degree at most 8. -/
theorem thinNeed_poly : PolyNeedN thinNeed := by
  refine ⟨7, 8, fun ps => ?_⟩
  rcases ps with _ | ⟨N, _ | ⟨D, _ | ⟨w, _ | ⟨U, _ | ⟨z, t⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.nil =>
    have hbound : polyBound 7 8 [N, D, w, U]
        = 128 * ((N + 1) * ((D + 1) * ((w + 1) * (U + 1)))) ^ 8 := by
      simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one]
      norm_num
    rw [hbound]
    obtain ⟨kN, kD, kw, kU⟩ := le_prod_four (Nat.succ_pos N) (Nat.succ_pos D) (Nat.succ_pos w)
      (Nat.succ_pos U)
    generalize (N + 1) * ((D + 1) * ((w + 1) * (U + 1))) = Q at *
    have hN : N ≤ Q := by omega
    have hD : D ≤ Q := by omega
    have hw : w ≤ Q := by omega
    have hU : U ≤ Q := by omega
    have up : ∀ i, i ≤ 8 → Q ^ i ≤ Q ^ 8 := fun i hi => Nat.pow_le_pow_right (by omega) hi
    have hword : thinWord N D w U ≤ thinWord Q Q Q Q := by
      unfold thinWord
      gcongr
    have hQ : thinWord Q Q Q Q = Q ^ 8 + 2 * Q ^ 4 + Q ^ 3 + 3 * Q ^ 2 + 4 * Q + 100 := by
      unfold thinWord
      ring
    have hcells : N ^ 4 ≤ Q ^ 4 := Nat.pow_le_pow_left hN 4
    have h0 : 1 ≤ Q ^ 8 := Nat.one_le_pow _ _ (by omega)
    have h1 := up 1 (by norm_num)
    have h2 := up 2 (by norm_num)
    have h3 := up 3 (by norm_num)
    have h4 := up 4 (by norm_num)
    rw [pow_one] at h1
    refine ⟨?_, ?_, ?_⟩
    · change thinWord N D w U ≤ _
      omega
    · change N ^ 4 + N + 1 ≤ _
      omega
    · change 19 * D + 8 ≤ _
      omega
  all_goals exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

/-! ## The regime -/

/-- The regime is closed under taking fewer wanted positions. -/
theorem InRegime.mono {N D w w' : ℕ} (h : InRegime N D w') (hw : w ≤ w') : InRegime N D w := by
  obtain ⟨m, h⟩ := h
  exact ⟨m, { h with hw := (Nat.mul_le_mul_right _ hw).trans h.hw }⟩

/-- The bound of Theorem 5 is not negative. -/
theorem bound5_nonneg (N D : ℕ) : 0 ≤ bound5 N D := by
  unfold bound5
  positivity

/-- In the regime, D is at most the bound of Theorem 5: D ≤ N ≤ N² / D^{1/18}, and log D ≥ 1. -/
theorem le_bound5 {N m : ℕ} (hm : 1 ≤ m) (hN : (4 ^ m) ^ 18 ≤ N) :
    ((4 ^ m : ℕ) : ℝ) ≤ bound5 N (4 ^ m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : 1 ≤ Real.log (D m) := by linarith [levels_le_log m hm]
  have hDN : (D m : ℝ) ≤ N := by exact_mod_cast D_le_of_D_pow_le (m := m) hN
  calc ((4 ^ m : ℕ) : ℝ) ≤ 1 * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) := by
        rw [one_mul]
        exact hDN.trans (le_rate hN)
    _ ≤ Real.log (D m) ^ 2 * ((N : ℝ) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ)) :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ hlog) (by positivity)
    _ = bound5 N (4 ^ m) := by
        unfold bound5 D
        ring

/-! ## The time -/

open Classical in
/-- The time for w and U is at most the time for upper bounds on them. -/
theorem thinTime_le (K : ℕ) (N D w w' U : ℕ) (u : ℝ) (hw : w ≤ w') :
    (thinTime K [N, D, w, U] : ℝ) ≤ thinTimeBound K N D w' u := by
  have hB : 0 ≤ (K : ℝ) * 6000 * bound5 N D := by
    have := bound5_nonneg N D
    positivity
  change ((thinSteps K N D w : ℕ) : ℝ) ≤ _
  unfold thinSteps thinTimeBound
  by_cases h : InRegime N D w
  · have h0 : InRegime N D 0 := h.mono (Nat.zero_le _)
    rw [if_pos h, if_pos h0]
    have hc := (Nat.ceil_lt_add_one hB).le
    have h3 : (0 : ℝ) ≤ if InRegime N D w' then 0 else ((40 * ((w' + 1) * (D + 1)) : ℕ) : ℝ) := by
      split_ifs
      · exact le_rfl
      · positivity
    push_cast at hc h3 ⊢
    linarith
  · have h' : ¬ InRegime N D w' := fun hh => h (hh.mono hw)
    rw [if_neg h, if_neg h']
    have h2 : (0 : ℝ) ≤ if InRegime N D 0 then (K : ℝ) * 6000 * bound5 N D + 1 else 0 := by
      split_ifs
      · linarith
      · exact le_rfl
    have h3 : ((40 * ((w + 1) * (D + 1)) : ℕ) : ℝ) ≤ ((40 * ((w' + 1) * (D + 1)) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 40 (Nat.mul_le_mul_right _ (by omega))
    push_cast at h2 h3 ⊢
    linarith

/-- In the regime the time is within the bound of Theorem 5. -/
theorem thinTimeBound_le (K : ℕ) :
    ∃ C : ℝ, ∀ (N D w : ℕ) (u : ℝ), (∃ k : ℕ, D = 4 ^ k) → 4 ≤ D → D ^ 18 ≤ N →
      (w : ℝ) ≤ (N : ℝ) ^ 2 / Real.sqrt D → thinTimeBound K N D w u ≤ C * bound5 N D := by
  refine ⟨(K : ℝ) * 6000 + (2 * cRegime + 31 : ℕ), ?_⟩
  rintro N D w u ⟨m, rfl⟩ h4 hN hw
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num at h4
    · exact hm
  have hreg : InRegime N (4 ^ m) w := ⟨m, hm, rfl, hN, (le_sq_div_sqrt_D_iff m N w).1 hw⟩
  have h0 : InRegime N (4 ^ m) 0 := hreg.mono (Nat.zero_le _)
  have hD := le_bound5 hm hN
  have hD1 : (1 : ℝ) ≤ ((4 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by norm_num)
  unfold thinTimeBound
  rw [if_pos h0, if_pos hreg]
  generalize bound5 N (4 ^ m) = B at *
  have hc : (0 : ℝ) ≤ (cRegime : ℝ) := Nat.cast_nonneg _
  push_cast at hD hD1 ⊢
  generalize (4 : ℝ) ^ m = Dr at *
  nlinarith [mul_le_mul_of_nonneg_left hD hc, mul_le_mul_of_nonneg_left (hD1.trans hD) hc]

/-! ## The solver of Theorem 5 may be called -/

/-- The set ThinW x of the wanted positions has x.w elements. -/
theorem card_thinW_of_pre {x : ThinInst} {μ : ℕ → ℤ} {fr : ℕ} (hpre : x.Pre μ fr) :
    (ThinW x).card = x.w := by
  have hinj : Function.Injective (fun q : Fin x.N × Fin x.N => ((q.1 : ℕ), (q.2 : ℕ))) :=
    fun a b h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  have himg : (ThinW x).image (fun q : Fin x.N × Fin x.N => ((q.1 : ℕ), (q.2 : ℕ))) =
    (x.WI.zip x.WJ).toFinset := by
    ext ⟨i, j⟩
    simp only [Finset.mem_image, ThinW, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset]
    constructor
    · rintro ⟨q, hq, h⟩
      rw [← h]
      exact hq
    · intro h
      have hi := hpre.ltWI i (List.of_mem_zip h).1
      have hj := hpre.ltWJ j (List.of_mem_zip h).2
      exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), h, rfl⟩
  rw [← Finset.card_image_of_injective _ hinj, himg, List.toFinset_card_of_nodup hpre.nodup,
    List.length_zip, hpre.lenWI,
    hpre.lenWJ, min_self]

/-- **The limits that thin asks for are those that the solver of Theorem 5 asks for**, in the
regime; the encoded numbers are at most N² U. -/
theorem thin_limits5 {lim : Limits} {x : ThinInst} {m fr d : ℕ} {μ : ℕ → ℤ} (hpre : x.Pre μ fr)
    (reg : Regime5 x m)
    (hok : (thinNeed [x.N, x.D, x.w, x.U]).Ok lim fr d) : SolverLimits lim x m fr (d + 1)
      ((x.N ^ 2 * x.U : ℕ) : ℤ) := by
  have hm := reg.hm
  have hN := reg.pow_le
  have hW : ((thinWord x.N x.D x.w x.U : ℕ) : ℤ) ≤ lim.word := hok.word
  have hC : fr + (x.N ^ 4 + x.N + 1) ≤ lim.space := hok.cells
  have hDp : d + (19 * x.D + 8) ≤ lim.depth := hok.depth
  have le : ∀ n : ℕ, n ≤ thinWord x.N x.D x.w x.U → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hW
  have hmD : m < x.D := by
    rw [reg.hD]
    exact Nat.lt_pow_self (by norm_num)
  have h7 := seven_pow_levels_le_sq hN
  have hU0 : (0 : ℤ) ≤ (x.U : ℤ) := Nat.cast_nonneg _
  have henc : (7 : ℤ) ^ (19 * m) * (x.U : ℤ) ≤ ((x.N ^ 2 * x.U : ℕ) : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right x.U h7
  have hspace := cells_le_pow_four hm hN reg.hw
  have hseven := Nat.mul_le_mul_right x.U (pow_succ_le_cube hm hN (show 7 ≤ 10 by norm_num))
  have hten := ten_pow_succ_le_cube hm hN
  have hcube : x.N ^ 3 ≤ x.N ^ 4 := pow_le_pow_of_D_pow_le hN (by norm_num)
  have hbands : (numBands (19 * m) m x.N + 1) * (numBands (19 * m) m x.N + 1) ≤ x.N ^ 4 :=
    numBands_succ_sq_le hm hN
  have hroom : 10 ^ (19 * m) * (x.N ^ 2 * x.U * (x.N ^ 2 * x.U)) ≤ x.N ^ 6 * x.U ^ 2 :=
    (Nat.mul_le_mul_right _ (ten_pow_levels_le_sq hN)).trans_eq (by ring)
  exact
    { depth := show d + 1 + 19 * m + 5 ≤ lim.depth by omega
      space := by rw [end5_eq]; omega
      seven := by exact_mod_cast le _ (show 7 ^ (19 * m + 1) * x.U ≤ _ by unfold thinWord; omega)
      ten := le (10 ^ (19 * m + 1)) (by unfold thinWord; omega)
      bands := le _ (hbands.trans (by unfold thinWord; omega))
      encA := fun β e he => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
        exact (abs_encodingL_le (abs_bandArrayL_le _ hU0 (abs_thinX_le hpre) β) _).trans henc
      encB := fun β e he => by
        obtain ⟨k, -, rfl⟩ := List.mem_map.1 he
        exact (abs_encodingR_le (abs_bandArrayR_le _ hU0 (abs_thinY_le hpre) β) _).trans henc
      room := show (10 : ℤ) ^ (19 * m) * _ ≤ lim.word by
        exact_mod_cast le _ (hroom.trans (by unfold thinWord; omega)) }

/-- In the regime the time of the solver of Theorem 5 is within the bound of the theorem. -/
theorem thin_shape_le {x : ThinInst} {m fr : ℕ} {μ : ℕ → ℤ} (K : ℕ) (hpre : x.Pre μ fr)
    (reg : Regime5 x m) :
    K * thm5Shape (thm5Par m x.N) x.w (thinWork x m) ≤ ⌈(K : ℝ) * 6000 * bound5 x.N x.D⌉₊ := by
  have hcard := card_thinW_of_pre hpre
  have hs := thm5Shape_le_of_wanted (Spec.stdLayout (show m ≤ 19 * m by omega)) (ThinW x) reg.hm
    reg.pow_le (by rw [hcard]; exact reg.hw)
  rw [hcard] at hs
  have hs' : (thm5Shape (thm5Par m x.N) x.w (thinWork x m) : ℝ) ≤ 6000 * bound5 x.N x.D := by
    have e : bound5 x.N x.D = (x.N : ℝ) ^ 2 * Real.log (D m) ^ 2 / (D m : ℝ) ^ (1 / 18 : ℝ) := by
      unfold bound5
      rw [reg.hD]
      rfl
    rw [e]
    exact hs
  have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
  have h : ((K * thm5Shape (thm5Par m x.N) x.w (thinWork x m) : ℕ) : ℝ)
      ≤ (K : ℝ) * 6000 * bound5 x.N x.D := by
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hs' hK]
  exact_mod_cast h.trans (Nat.le_ceil _)

open Classical in
/-- **thin solves the task on all instances**, in the program P5 ++ [regime, thinBrute, thin], where
P5 is a program of 26 procedures whose number pThm5 is the solver of Theorem 5, which does its task
within K · thm5Shape steps also after more procedures are appended. -/
theorem thin_solves {P5 : Program} {K : ℕ} (hlen : P5.length = 26)
    (hthm5At : P5[pThm5]? = some thm5Body) (hsolver : ∀ R : Program, Solver5 (P5 ++ R) K) :
    SolvesN thinTask (P5 ++ [regimeBody, thinBruteBody, thinBody]) pThin (thinTime K) thinNeed := by
  have at26 : ∀ (i : ℕ) (body : Stmt), [regimeBody, thinBruteBody, thinBody][i]? = some body →
      (P5 ++ [regimeBody, thinBruteBody, thinBody])[26 + i]? = some body := fun i body h => by
    rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
    exact h
  refine ⟨thinBody, at26 2 _ rfl, fun R lim d (x : ThinInst) μ fr (hpre : x.Pre μ fr) hok => ?_⟩
  have hok' : (thinNeed [x.N, x.D, x.w, x.U]).Ok lim fr d := hok
  have hcells : fr + (x.N ^ 4 + x.N + 1) ≤ lim.space := hok'.cells
  have hdepth : d + (19 * x.D + 8) ≤ lim.depth := hok'.depth
  have le : ∀ n : ℕ, n ≤ thinWord x.N x.D x.w x.U → (n : ℤ) ≤ lim.word := fun n hn =>
    le_trans (by exact_mod_cast hn) hok'.word
  have std : Std lim := ⟨hok'.space, by exact_mod_cast le 100 (by unfold thinWord; omega)⟩
  have h100 := std.const_le
  have hregime : (P5 ++ [regimeBody, thinBruteBody, thinBody] ++ R)[pRegime]? = some regimeBody :=
    getElem?_append_of_eq_some (at26 0 _ rfl) R
  have hbrute : (P5 ++ [regimeBody, thinBruteBody, thinBody] ++ R)[pThinBrute]?
      = some thinBruteBody := getElem?_append_of_eq_some (at26 1 _ rfl) R
  have hthm5 : (P5 ++ [regimeBody, thinBruteBody, thinBody] ++ R)[pThm5]? = some thm5Body :=
    getElem?_append_of_eq_some (getElem?_append_of_eq_some hthm5At _) R
  have hsol : Solver5 (P5 ++ [regimeBody, thinBruteBody, thinBody] ++ R) K := by
    rw [List.append_assoc]
    exact hsolver _
  change Ends lim _ d thinBody ⟨frame [(x.N : ℤ), (x.D : ℤ), (x.w : ℤ), (x.U : ℤ), (x.x : ℤ),
    (x.y : ℤ), (x.wi : ℤ), (x.wj : ℤ), (x.out : ℤ), (fr : ℤ)], μ⟩ (thinSteps K x.N x.D x.w)
    fun σ' => thinTask.Post x μ fr (σ'.loc 0) σ'.mem
  generalize P5 ++ [regimeBody, thinBruteBody, thinBody] ++ R = P at *
  unfold thinBody thinSteps
  -- r := regime(N, D, w)
  light_call (regime_entry hregime x.N x.D x.w μ (le _ (by unfold thinWord; omega)))
    with r μ' ⟨rfl, hr⟩
  rcases hr with ⟨m, reg, rfl⟩ | ⟨rfl, hno⟩
  · -- in the regime: thm5(N, D, w, U, x, y, wi, wj, out, fr)
    have hm := reg.hm
    have htime := thin_shape_le K hpre reg
    rw [if_pos (show InRegime x.N x.D x.w from ⟨m, reg⟩)]
    refine Ends.iteLast (fun _ => ?_) (fun h => absurd (by simp; omega) h)
    exact Ends.callTo (Meets.of_body hthm5
      (hsol lim std (d + 1) m x μ' fr _ x.U hpre reg (thin_limits5 hpre reg hok')))
      fun r μ'' h => by simpa using h
  · -- outside the regime: thinBrute(N, D, w, U, x, y, wi, wj, out, fr)
    rw [if_neg hno]
    refine Ends.iteLast (fun h => absurd h (by simp)) (fun _ => ?_)
    exact Ends.callTo (Meets.of_body hbrute
      (thinBrute_spec std x μ' fr x.U hpre (by omega) (le _ (by unfold thinWord; omega))))
      fun r μ'' h => by simpa using h

/-- **The running-time claim "Theorem 5" for programs of the light language**, from a program as in
thin_solves. -/
theorem thin_claim {P5 : Program} {K : ℕ} (hlen : P5.length = 26)
    (hthm5At : P5[pThm5]? = some thm5Body) (hsolver : ∀ R : Program, Solver5 (P5 ++ R) K) :
    Claim.Theorem_5 lightModel := by
  intro _
  obtain ⟨C, hC⟩ := thinTimeBound_le K
  exact ⟨C, thinTimeBound K,
    ⟨_, pThin, thinTime K, thinNeed, thinNeed_poly, thin_solves hlen hthm5At hsolver,
      fun N D w w' U u _ _ _ hw _ => thinTime_le K N D w w' U u hw⟩,
    fun N D w u hpow h4 hN hw _ => hC N D w u hpow h4 hN hw⟩

end Light.Sec2

end
end

section

/-!
# The input array of a band (Section 2.3.4)

Section 2.3.3: "a[u] := X_Q[u], b[v] := Y_Q[v] for all the left strings u and the right strings v
whose inner set Q has exactly m elements, and a[u] := 0, b[v] := 0 at every other string"; in
Section 2.3.4, X_Q and Y_Q are the row block and the column block of the block product with subset
Q.  bandArray writes this input array for a row band of X or a column band of Y.  The array is
laid out by the codes of the left (right) strings and filled in the order of the tuples: the
procedure clears the array, and then, for every block product (g, h) of a tile, every row r of the
block and every column k, it computes the code of the string digit by digit and copies one entry of
the matrix.

The proof goes from the inside to the outside, one lemma for the body of each loop and one for the
loop: a level of the code (`bandLevel_spec`, `bandCodeLoop_spec`), an entry (`bandCell_spec`,
`bandColLoop_spec`), a row of a block (`bandRow_spec`, `bandRowLoop_spec`), a block product
(`bandRows_spec`, `bandBlock_spec`, `bandHLoop_spec`, `bandGLoop_spec`), and the whole procedure
(`bandArray_spec`, within the time `bandArray_time`).  The four outer loops keep the same fact about
the memory: cells of the array are overwritten only with entries of the target list
(`OverwrittenWith`), and the cells of the tuples handled so far are right (`Covered`).  So they are
four cases of one lemma, `coverLoop`.  `bandArrayL_entry` and `bandArrayR_entry`, the cases of X and
of Y, are the specifications that the callers of the procedure assume.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec2

/-! ## The program -/

namespace Band

/-- The local variables of bandArray.  The arguments: `Levels` = L, `Size` = m, `Rows` = N, `Cols` =
D, `NumBlocks` = K0, `Width` = N0, `Cells` = S7, `BandNo` = β, `Side` = side; `Source` is the
address of the matrix, `StepRow` and `StepCol` the steps from row to row and from column to column;
`MaskTable`, `Digits3`, `Digits4` and `Dest` are the addresses of the table of subsets, of the two
tables of digits and of the array.  Then, by the depth of the loop that uses them: `PosG` = g (also
the counter of the clearing loop); `PosH` = h, `BlockIdx` the number of the block, `MaskRow` the
address of the mask of the subset; `Offset` = r, `Row` the number of the row of the matrix; `Col` =
k, `CodeAcc` the code, `Outer` and `Inner` the addresses of the next outer and of the next inner
digit, `CurLevel` the level. -/
abbrev Levels : ℕ := 0
@[inherit_doc Levels] abbrev Size : ℕ := 1
@[inherit_doc Levels] abbrev Rows : ℕ := 2
@[inherit_doc Levels] abbrev Cols : ℕ := 3
@[inherit_doc Levels] abbrev NumBlocks : ℕ := 4
@[inherit_doc Levels] abbrev Width : ℕ := 5
@[inherit_doc Levels] abbrev Cells : ℕ := 6
@[inherit_doc Levels] abbrev BandNo : ℕ := 7
@[inherit_doc Levels] abbrev Side : ℕ := 8
@[inherit_doc Levels] abbrev Source : ℕ := 9
@[inherit_doc Levels] abbrev StepRow : ℕ := 10
@[inherit_doc Levels] abbrev StepCol : ℕ := 11
@[inherit_doc Levels] abbrev MaskTable : ℕ := 12
@[inherit_doc Levels] abbrev Digits3 : ℕ := 13
@[inherit_doc Levels] abbrev Digits4 : ℕ := 14
@[inherit_doc Levels] abbrev Dest : ℕ := 15
@[inherit_doc Levels] abbrev PosG : ℕ := 16
@[inherit_doc Levels] abbrev PosH : ℕ := 17
@[inherit_doc Levels] abbrev BlockIdx : ℕ := 18
@[inherit_doc Levels] abbrev MaskRow : ℕ := 19
@[inherit_doc Levels] abbrev Offset : ℕ := 20
@[inherit_doc Levels] abbrev Row : ℕ := 21
@[inherit_doc Levels] abbrev Col : ℕ := 22
@[inherit_doc Levels] abbrev CodeAcc : ℕ := 23
@[inherit_doc Levels] abbrev Outer : ℕ := 24
@[inherit_doc Levels] abbrev Inner : ℕ := 25
@[inherit_doc Levels] abbrev CurLevel : ℕ := 26

end Band

open Band

/-- One level: Horner's rule in base 7, with the next outer digit, or 3 plus the next inner
digit. -/
def bandLevel : Stmt :=
  .ite (M (v MaskRow +' v CurLevel) =' k 0)
    (.set CodeAcc (v CodeAcc *' k 7 +' M (v Outer)) ;; .set Outer (v Outer +' k 1))
    (.set CodeAcc (v CodeAcc *' k 7 +' k 3 +' M (v Inner)) ;; .set Inner (v Inner +' k 1))

/-- The loop over the levels. -/
def bandCodeLoop : Stmt := .for CurLevel (v Levels) bandLevel

/-- One entry: the code of the string, and the entry copied. -/
def bandCell : Stmt :=
  .set CodeAcc (k 0) ;;
  .set Outer (v Digits3 +' v Row *' (v Levels -' v Size)) ;;
  .set Inner (v Digits4 +' v Col *' v Size) ;;
  bandCodeLoop ;;
  .store (v Dest +' v CodeAcc) (M (v Source +' v Row *' v StepRow +' v Col *' v StepCol))

/-- The loop over the columns k. -/
def bandColLoop : Stmt := .for Col (v Cols) bandCell

/-- One row r of a block; rows beyond the matrix are skipped. -/
def bandRow : Stmt :=
  .set Row (v BlockIdx *' v Width +' v Offset) ;;
  .ite (v Row <' v Rows) bandColLoop .skip

/-- The loop over the rows r of a block. -/
def bandRowLoop : Stmt := .for Offset (v Width) bandRow

/-- The address of the mask of the subset of the block product (g, h), and the rows of the block. -/
def bandRows : Stmt :=
  .set MaskRow (v MaskTable +' (v PosG *' v NumBlocks +' v PosH) *' v Levels) ;; bandRowLoop

/-- One block product (g, h): the number of the block, which depends on the side, and the rest. -/
def bandBlock : Stmt :=
  .ite (v Side =' k 0) (.set BlockIdx (v BandNo *' v NumBlocks +' v PosG))
    (.set BlockIdx (v BandNo *' v NumBlocks +' v PosH)) ;;
  bandRows

/-- The loop over h. -/
def bandHLoop : Stmt := .for PosH (v NumBlocks) bandBlock

/-- The loop over g. -/
def bandGLoop : Stmt := .for PosG (v NumBlocks) bandHLoop

/-- The clearing loop. -/
def bandZeroLoop : Stmt := pass PosG (v Cells) (v Dest) (k 0)

/-- bandArray(L, m, N, D, K0, N0, S7, β, side, aA, sI, sK, mask, dig3, dig4, arr). -/
def bandArrayBody : Stmt := bandZeroLoop ;; bandGLoop

/-- The constant of the running time. -/
def cBandArray : ℕ := 120

/-! ## The local variables as a list -/

/-- The local variables of the loop over h. -/
structure BlockTmp where
  /-- h. -/
  h : ℤ
  /-- The number of the block. -/
  blk : ℤ
  /-- The address of the mask of the subset. -/
  mrow : ℤ

/-- The local variables of the loop over the rows of a block. -/
structure RowTmp where
  /-- r. -/
  r : ℤ
  /-- The number of the row of the matrix. -/
  row : ℤ

/-- The local variables of the loop over the columns. -/
structure CellTmp where
  /-- k. -/
  k : ℤ
  /-- The code. -/
  code : ℤ
  /-- The address of the next outer digit. -/
  outer : ℤ
  /-- The address of the next inner digit. -/
  inner : ℤ
  /-- The level. -/
  lev : ℤ

/-- The local variables of the three inner loops together. -/
structure InnerTmp where
  /-- Those of the loop over `h`. -/
  block : BlockTmp
  /-- Those of the loop over the rows of a block. -/
  row : RowTmp
  /-- Those of the loop over the columns. -/
  cell : CellTmp

/-- The list of the local variables. -/
abbrev Band.locals (A : BandArgs) (g : ℤ) (H : BlockTmp) (R : RowTmp) (c : CellTmp) : List ℤ :=
  [A.p.L, A.p.m, A.p.N, A.p.D, A.p.K0, A.p.N0, A.p.S7, A.β, A.side, A.aA, A.sI, A.sK, A.mask,
    A.dig3, A.dig4, A.arr, g, H.h, H.blk, H.mrow, R.r, R.row, c.k, c.code, c.outer, c.inner, c.lev]

/-- The local variables of the loop over `h` for the block product `(g, h)`. -/
abbrev Band.blockTmp (A : BandArgs) (g h : ℕ) : BlockTmp :=
  ⟨h, (A.blockNo g h : ℕ), (A.maskRow g h : ℕ)⟩

/-- The local variables of the loop over the rows for the row `r` of the block product `(g, h)`. -/
abbrev Band.rowTmp (A : BandArgs) (g h r : ℕ) : RowTmp := ⟨r, (A.rowNo g h r : ℕ)⟩

variable {lim : Limits} {P : Program} {d : ℕ} {A : BandArgs} {μ₀ μ : ℕ → ℤ} {T : List ℤ}

/-! ## The loop over the levels -/

/-- What the loop over the levels reads: the mask bs at mrow, the outer digits o at d3 and the inner
digits i at d4. -/
structure CodeCtx (lim : Limits) (μ : ℕ → ℤ) (L mrow d3 d4 : ℕ) (bs : List Bool) (o i : List ℕ) :
    Prop where
  std : Std lim
  length : bs.length = L
  outer : bs.count false = o.length
  inner : bs.count true = i.length
  outer_lt : ∀ x ∈ o, x < 3
  inner_lt : ∀ x ∈ i, x < 4
  segB : SegB μ mrow bs
  segO : SegN μ d3 o
  segI : SegN μ d4 i
  spaceB : mrow + L ≤ lim.space
  spaceO : d3 + o.length ≤ lim.space
  spaceI : d4 + i.length ≤ lim.space
  space7 : 7 ^ L ≤ lim.space

/-- The local variables of the loop over the columns after l levels. -/
abbrev Band.codeTmp (k : ℤ) (bs : List Bool) (o i : List ℕ) (d3 d4 l : ℕ) (lev : ℤ) : CellTmp :=
  ⟨k, (codeUpTo bs o i l : ℕ), (d3 + (bs.take l).count false : ℕ),
    (d4 + (bs.take l).count true : ℕ), lev⟩

section levels
variable {mrow d3 d4 : ℕ} {bs : List Bool} {o i : List ℕ} {g h blk k : ℤ} {R : RowTmp}

/-- **One level** leads from the state after `l` levels to the state after `l + 1` levels.  No cell
changes. -/
theorem bandLevel_spec (ctx : CodeCtx lim μ A.p.L mrow d3 d4 bs o i) {l : ℕ} (hl : l < A.p.L) :
    Ends lim P d bandLevel ⟨frame (locals A g ⟨h, blk, mrow⟩ R (codeTmp k bs o i d3 d4 l l)), μ⟩
      bandLevel.blockCost fun σ' =>
        σ' = ⟨frame (locals A g ⟨h, blk, mrow⟩ R (codeTmp k bs o i d3 d4 (l + 1) l)), μ⟩ := by
  light_facts ctx.std
  have hplaces := And.intro ctx.spaceB <| And.intro ctx.spaceO <| And.intro ctx.spaceI <|
    And.intro ctx.space7 <| And.intro ctx.outer ctx.inner
  have hlen : l < bs.length := ctx.length ▸ hl
  have hbit := ctx.segB.get hlen
  have hcode := codeUpTo_succ (o := o) (i := i) hlen
  have hlt := codeUpTo_lt ctx.outer_lt ctx.inner_lt (show l + 1 ≤ bs.length from hlen)
  have hpow : 7 ^ (l + 1) ≤ 7 ^ A.p.L := Nat.pow_le_pow_right (by omega) hl
  have hfalse := List.count_take_succ_getD bs false hlen false
  have htrue := List.count_take_succ_getD bs true hlen false
  unfold bandLevel
  cases hb : bs.getD l false
  · -- A level outside the set: the next outer digit.
    have hroom := List.count_take_lt hlen false hb
    have hcell := ctx.segO.read (ctx.outer ▸ hroom)
    rw [hb] at hbit hcode hfalse htrue
    simp only [Bool.false_eq_true, if_false, if_true] at hbit hcode hfalse htrue
    rw [hcode] at hlt
    generalize o.getD ((bs.take l).count false) 0 = digit at hcell hcode hlt
    refine Ends.iteLast (fun _ => ?_) (fun hc => absurd (by simp [hbit]) hc)
    -- CodeAcc := CodeAcc * 7 + mem[Outer]; Outer := Outer + 1
    light_set (codeUpTo bs o i (l + 1) : ℕ) using hcell, hcode
    light_set (d3 + (bs.take (l + 1)).count false : ℕ) using hfalse
    simp only [locals, setLocal, htrue, Nat.add_zero]
  · -- A level of the set: 3 plus the next inner digit.
    have hroom := List.count_take_lt hlen false hb
    have hcell := ctx.segI.read (ctx.inner ▸ hroom)
    rw [hb] at hbit hcode hfalse htrue
    simp only [if_true, reduceCtorEq, if_false,
      List.getD_map_of_lt (3 + ·) (ctx.inner ▸ hroom) 0 0] at hbit hcode hfalse htrue
    rw [hcode] at hlt
    generalize i.getD ((bs.take l).count true) 0 = digit at hcell hcode hlt
    refine Ends.iteLast (fun hc => absurd hc (by simp [hbit])) (fun _ => ?_)
    -- CodeAcc := CodeAcc * 7 + 3 + mem[Inner]; Inner := Inner + 1
    light_set (codeUpTo bs o i (l + 1) : ℕ) using hcell, hcode
    light_set (d4 + (bs.take (l + 1)).count true : ℕ) using htrue
    simp only [locals, setLocal, hfalse, Nat.add_zero]

/-- **The loop over the levels** leaves the code of the string in the local `CodeAcc` and changes no
cell. -/
theorem bandCodeLoop_spec (ctx : CodeCtx lim μ A.p.L mrow d3 d4 bs o i) {lev₀ : ℤ} {T' : ℕ}
    {Q : State → Prop}
    (done : ∀ c : CellTmp, c.k = k → c.code = (codeUpTo bs o i A.p.L : ℕ) →
      Q ⟨frame (locals A g ⟨h, blk, mrow⟩ R c), μ⟩)
    (hT : 28 * A.p.L + 6 ≤ T') :
    Ends lim P d bandCodeLoop ⟨frame (locals A g ⟨h, blk, mrow⟩ R ⟨k, 0, d3, d4, lev₀⟩), μ⟩ T'
      Q := by
  light_facts ctx ctx.std
  -- for CurLevel < L
  refine Ends.for (fun l σ =>
      σ = ⟨frame (locals A g ⟨h, blk, mrow⟩ R (codeTmp k bs o i d3 d4 l l)), μ⟩) A.p.L
    bandLevel.blockCost ?start ?round ?done ?bound (by omega) (by simp [bandLevel]; omega)
  case start => simp [update_frame_setLocal, locals, codeUpTo, ThreeSumApsp.ofDigitList]
  case done => exact fun _ _ hσ => hσ ▸ done _ rfl rfl
  case bound => exact fun l _ _ _ hσ => hσ ▸ by light_side
  case round =>
    rintro l _ hl - rfl
    refine (bandLevel_spec ctx hl).mono le_rfl ?_
    rintro _ rfl
    exact ⟨by simp, by simp [update_frame_setLocal, locals]⟩

end levels

/-! ## The surroundings -/

/-- Everything that the loops assume: the limits, the places of the tables and of the matrix in the
memory μ₀ at the start, and what is known about the list T that has to be produced. -/
structure BandCtx (lim : Limits) (A : BandArgs) (μ₀ : ℕ → ℤ) (T : List ℤ) : Prop where
  std : Std lim
  hmL : A.p.m ≤ A.p.L
  space : A.arr + A.p.S7 ≤ lim.space
  aA_le : A.aA + A.p.N * A.p.D ≤ A.arr
  tabs : BandTables A.p μ₀ A.mask A.dig3 A.dig4 A.arr
  β_lt : A.β < A.p.nB
  idx : ∀ row < A.p.N, ∀ k < A.p.D, row * A.sI + k * A.sK < A.p.N * A.p.D
  T_len : T.length = A.p.S7
  entry : ∀ g < A.p.K0, ∀ h < A.p.K0, ∀ r < A.p.N0, ∀ k < A.p.D, T.getD (A.code g h r k) 0
    = if A.rowNo g h r < A.p.N
      then μ₀ (A.aA + (A.rowNo g h r * A.sI + k * A.sK)) else 0
  zero : ∀ c : ℕ, (∀ g < A.p.K0, ∀ h < A.p.K0, ∀ r < A.p.N0, ∀ k < A.p.D,
    c ≠ A.code g h r k) → T.getD c 0 = 0

/-- The cell of the tuple (g, h, r, k) is right. -/
def Covered (A : BandArgs) (T : List ℤ) (μ : ℕ → ℤ) (g h r k : ℕ) : Prop :=
  μ (A.arr + A.code g h r k) = T.getD (A.code g h r k) 0

/-- A cell that is right stays right. -/
theorem Covered.keep {μ' : ℕ → ℤ} {g h r k : ℕ} (hc : Covered A T μ g h r k)
    (hext : OverwrittenWith T A.arr A.p.S7 μ μ') : Covered A T μ' g h r k :=
  hext.keep (BandArgs.code_lt ..) hc

namespace BandCtx

/-- Inequalities between the numbers: where the tables, the matrix and the array lie, and bounds on
the sizes. -/
theorem places (C : BandCtx lim A μ₀ T) :
    (lim.space : ℤ) ≤ lim.word ∧ 100 ≤ lim.word ∧ A.p.m ≤ A.p.L ∧ A.arr + A.p.S7 ≤ lim.space ∧
      A.aA + A.p.N * A.p.D ≤ A.arr ∧ A.mask + A.p.KK * A.p.L ≤ A.arr ∧
      A.dig3 + A.p.N * A.p.Lo ≤ A.arr ∧ A.dig4 + A.p.D * A.p.m ≤ A.arr ∧
      A.p.N ≤ A.p.N * A.p.D ∧ A.p.L.choose A.p.m ≤ A.p.S7 ∧ A.p.K0 ≤ A.p.S7 ∧ A.p.N0 ≤ A.p.S7 ∧
      A.p.L < A.p.S7 :=
  ⟨C.std.space_le, C.std.const_le, C.hmL, C.space, C.aA_le, C.tabs.mask_le, C.tabs.dig3_le,
    C.tabs.dig4_le, Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)), A.p.sizes_le_S7⟩

/-- What the loop over the levels reads for the tuple (g, h, r, k), in a memory in which only cells
of the array have changed. -/
private theorem codeCtx (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    {g h r k : ℕ} (hg : g < A.p.K0) (hh : h < A.p.K0) (hr : r < A.p.N0)
    (hrow : A.rowNo g h r < A.p.N) (hk : k < A.p.D) :
    CodeCtx lim μ A.p.L (A.maskRow g h)
      (A.dig3 + A.rowNo g h r * A.p.Lo) (A.dig4 + k * A.p.m)
      (Spec.unrank A.p.L A.p.m (g * A.p.K0 + h)) (ThreeSumApsp.digitList 3 (A.p.L - A.p.m) r)
      (ThreeSumApsp.digitList 4 A.p.m k) := by
  have hplaces := C.places
  obtain ⟨hKK, hchoose⟩ := subsetIndex_lt A.p hg hh
  have hmask := Nat.mul_add_le_mul hKK (le_refl A.p.L)
  have hdig3 := Nat.mul_add_le_mul hrow (le_refl A.p.Lo)
  have hdig4 := Nat.mul_add_le_mul hk (le_refl A.p.m)
  have hLo : A.p.Lo = A.p.L - A.p.m := rfl
  have hS7 : A.p.S7 = 7 ^ A.p.L := rfl
  have hmaskRow : A.maskRow g h = A.mask + (g * A.p.K0 + h) * A.p.L := rfl
  -- The table of digits in base 3 is indexed by the row of the matrix and holds the digits of the
  -- offset of the row in its block, which is r.
  have hdigits := C.tabs.hdig3 _ hrow
  rw [BandArgs.rowNo_mod g h hr] at hdigits
  exact
    { std := C.std
      length := Spec.length_unrank ..
      outer := by rw [Spec.count_false_unrank hchoose, ThreeSumApsp.length_digitList]
      inner := by rw [Spec.count_unrank hchoose, ThreeSumApsp.length_digitList]
      outer_lt := fun _ => ThreeSumApsp.lt_of_mem_digitList (by omega)
      inner_lt := fun _ => ThreeSumApsp.lt_of_mem_digitList (by omega)
      segB := (C.tabs.hmask _ hKK).keep
      segO := hdigits.keep
      segI := (C.tabs.hdig4 k hk).keep
      spaceB := by omega
      spaceO := by rw [ThreeSumApsp.length_digitList]; omega
      spaceI := by rw [ThreeSumApsp.length_digitList]; omega
      space7 := by omega }

end BandCtx

/-! ## A loop that fills cells -/

/-- **The four loops at once.**  shape z x is the list of the local variables, with z in the counter
and the local variables x of the loops inside.  If round j overwrites cells only with entries of the
target and establishes fact j, which such writes keep, then the loop establishes fact j for all
j < rounds. -/
theorem coverLoop {X : Type} {arr n rounds b cnt T' : ℕ} {hi : Expr} {body : Stmt}
    (shape : ℤ → X → List ℤ) (fact : ℕ → (ℕ → ℤ) → Prop)
    (keep : ∀ j μ' μ'', fact j μ' → OverwrittenWith T arr n μ' μ'' → fact j μ'')
    (round : ∀ j < rounds, ∀ x μ', OverwrittenWith T arr n μ μ' →
      Ends lim P d body ⟨frame (shape j x), μ'⟩ b fun σ' => ∃ x' μ'',
        σ' = ⟨frame (shape j x'), μ''⟩ ∧ OverwrittenWith T arr n μ' μ'' ∧ fact j μ'')
    (z₀ : ℤ) (x₀ : X)
    (hset : ∀ z x z', setLocal (shape z x) cnt z' = shape z' x := by intros; rfl)
    (hat : ∀ z x, frame (shape z x) cnt = z := by intros; rfl)
    (hbound : ∀ z x μ', hi.Gives lim ⟨frame (shape z x), μ'⟩ rounds := by intros; light_side)
    (hrounds : (rounds : ℤ) ≤ lim.word := by omega)
    (hT : rounds * (hi.cost + b + 7) + hi.cost + 5 ≤ T' := by light_time) :
    Ends lim P d (.for cnt hi body) ⟨frame (shape z₀ x₀), μ⟩ T' fun σ' => ∃ x μ',
      σ' = ⟨frame (shape rounds x), μ'⟩ ∧ OverwrittenWith T arr n μ μ' ∧
        ∀ j < rounds, fact j μ' := by
  refine Ends.forShape (fun j x μ' => ⟨frame (shape j x), μ'⟩)
    (fun j μ' => OverwrittenWith T arr n μ μ' ∧ ∀ j' < j, fact j' μ') rounds b x₀
    ⟨.refl, fun j' hj' => absurd hj' (by omega)⟩ ?round (fun x μ' h => ⟨x, μ', rfl, h⟩)
    (by simp only [update_frame_setLocal, hset, Nat.cast_zero]) (fun _ _ _ _ _ => hbound _ _ _)
    (fun _ _ _ => hat _ _)
    (fun _ _ _ => by simp only [update_frame_setLocal, hset, Nat.cast_add, Nat.cast_one]) hrounds hT
  rintro j x μ' hj ⟨hext, hcov⟩
  refine (round j hj x μ' hext).mono le_rfl ?_
  rintro _ ⟨x', μ'', rfl, hext', hnew⟩
  refine ⟨x', μ'', rfl, hext.trans hext', fun j' hj' => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hj' | rfl
  · exact keep j' _ _ (hcov j' hj') hext'
  · exact hnew

/-! ## The loop over the columns -/

/-- The time of one entry. -/
def tBandCell (p : Par) : ℕ := 28 * p.L + 36

section cell
variable {g h r k : ℕ}

/-- **One entry**: the code of the string is computed, and the entry of the matrix is copied to its
cell. -/
theorem bandCell_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    (hg : g < A.p.K0) (hh : h < A.p.K0) (hr : r < A.p.N0)
    (hrow : A.rowNo g h r < A.p.N) (hk : k < A.p.D) (c : CellTmp) :
    Ends lim P d bandCell
      ⟨frame (locals A g (blockTmp A g h) (rowTmp A g h r) { c with k := k }), μ⟩ (tBandCell A.p)
      fun σ' => ∃ c' : CellTmp, σ' =
        ⟨frame (locals A g (blockTmp A g h) (rowTmp A g h r) { c' with k := k }),
          Function.update μ (A.arr + A.code g h r k) (T.getD (A.code g h r k) 0)⟩ := by
  have hplaces := C.places
  have hdig3 := Nat.mul_add_le_mul hrow (le_refl A.p.Lo)
  have hdig4 := Nat.mul_add_le_mul hk (le_refl A.p.m)
  have hidx := C.idx _ hrow k hk
  have hcode := A.code_lt g h r k
  have hval : μ (A.aA + (A.rowNo g h r * A.sI + k * A.sK))
      = T.getD (A.code g h r k) 0 := by
    rw [C.entry g hg h hh r hr k hk, if_pos hrow]
    exact same _ (Or.inl (by omega))
  have ctx := C.codeCtx same hg hh hr hrow hk
  unfold rowTmp
  generalize A.rowNo g h r = row at *
  have houter : (row : ℤ) * ((A.p.L : ℤ) - A.p.m) = ((row * A.p.Lo : ℕ) : ℤ) := by
    rw [Nat.cast_mul, show A.p.Lo = A.p.L - A.p.m from rfl, Nat.cast_sub C.hmL]
  have haddr : ((A.aA : ℤ) + row * A.sI + k * A.sK).toNat = A.aA + (row * A.sI + k * A.sK) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast,
      Nat.add_assoc]
  unfold bandCell tBandCell
  -- CodeAcc := 0; Outer := dig3 + Row (L - m); Inner := dig4 + Col m
  light_set 0
  light_set (A.dig3 + row * A.p.Lo : ℕ) using houter
  light_set (A.dig4 + k * A.p.m : ℕ)
  -- The code.
  refine Ends.next _ (bandCodeLoop_spec ctx ?_ le_rfl)
  rintro ⟨_, _, outer, inner, lev⟩ rfl rfl
  rw [show codeUpTo _ _ _ A.p.L = A.code g h r k from codeUpTo_unrank ..]
  -- mem[arr + CodeAcc] := mem[aA + Row sI + Col sK]
  light_store (A.arr + A.code g h r k) (T.getD (A.code g h r k) 0) using haddr, hval
  exact ⟨⟨k, (A.code g h r k : ℕ), outer, inner, lev⟩, rfl⟩

/-- The time of the loop over the columns. -/
def tBandCol (p : Par) : ℕ := p.D * (tBandCell p + 8) + 6

/-- **The loop over the columns** fills the cells of the tuples (g, h, r, k), k < D. -/
theorem bandColLoop_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    (hg : g < A.p.K0) (hh : h < A.p.K0) (hr : r < A.p.N0)
    (hrow : A.rowNo g h r < A.p.N) (c : CellTmp) :
    Ends lim P d bandColLoop ⟨frame (locals A g (blockTmp A g h) (rowTmp A g h r) c), μ⟩
      (tBandCol A.p) fun σ' => ∃ (c' : CellTmp) (μ' : ℕ → ℤ),
        σ' = ⟨frame (locals A g (blockTmp A g h) (rowTmp A g h r) c'), μ'⟩ ∧
        OverwrittenWith T A.arr A.p.S7 μ μ' ∧ ∀ k < A.p.D, Covered A T μ' g h r k := by
  have hplaces := C.places
  have hD : A.p.D ≤ A.p.N * A.p.D := Nat.le_mul_of_pos_left _ (by omega)
  -- for Col < D
  refine (coverLoop (b := tBandCell A.p) (rounds := A.p.D)
    (shape := fun z (c : CellTmp) => locals A g (blockTmp A g h) (rowTmp A g h r) { c with k := z })
    (fact := fun k μ' => Covered A T μ' g h r k) (keep := fun _ _ _ hc => hc.keep) (round := ?_)
    c.k c (hT := by simp [tBandCol]; ring_nf; omega)).mono le_rfl
    fun σ' ⟨c', μ', hσ, hfacts⟩ => ⟨_, μ', hσ, hfacts⟩
  intro k hk c' μ' hext
  refine (bandCell_spec C (same.trans hext.1) hg hh hr hrow hk c').mono le_rfl ?_
  rintro _ ⟨c'', rfl⟩
  exact ⟨c'', _, rfl, .write (BandArgs.code_lt ..), Function.update_self ..⟩

end cell

/-! ## The loop over the rows of a block -/

/-- The cells of the row r of the block product (g, h) are right, if the row lies in the matrix. -/
def CoveredRow (A : BandArgs) (T : List ℤ) (μ : ℕ → ℤ) (g h r : ℕ) : Prop :=
  A.rowNo g h r < A.p.N → ∀ k < A.p.D, Covered A T μ g h r k

/-- The time of one row of a block. -/
def tBandRow (p : Par) : ℕ := tBandCol p + 10

/-- The time of the loop over the rows of a block. -/
def tBandRows (p : Par) : ℕ := p.N0 * (tBandRow p + 8) + 6

section rows
variable {g h r : ℕ}

/-- **One row of a block**: if the row lies in the matrix, the cells of the tuples `(g, h, r, k)`,
`k < D`, are filled. -/
theorem bandRow_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    (hg : g < A.p.K0) (hh : h < A.p.K0) (hr : r < A.p.N0) (R : RowTmp) (c : CellTmp) :
    Ends lim P d bandRow ⟨frame (locals A g (blockTmp A g h) { R with r := r } c), μ⟩
      (tBandRow A.p) fun σ' => ∃ (x : RowTmp × CellTmp) (μ' : ℕ → ℤ),
        σ' = ⟨frame (locals A g (blockTmp A g h) { x.1 with r := r } x.2), μ'⟩ ∧
        OverwrittenWith T A.arr A.p.S7 μ μ' ∧ CoveredRow A T μ' g h r := by
  have hplaces := C.places
  have hsmall := BandArgs.rowNo_lt C.β_lt hg hh hr
  have hrowNo : A.rowNo g h r = A.blockNo g h * A.p.N0 + r := rfl
  unfold bandRow tBandRow
  -- Row := BlockIdx N0 + Offset
  light_set (A.rowNo g h r : ℕ) using hrowNo
  -- if Row < N
  refine Ends.iteLast (fun hc => ?_) fun hc => Ends.skip ?_
  · have hrow : A.rowNo g h r < A.p.N := by simp at hc; omega
    refine (bandColLoop_spec C same hg hh hr hrow c).mono (by simp) ?_
    rintro _ ⟨c', μ', rfl, hext, hcov⟩
    exact ⟨(rowTmp A g h r, c'), μ', rfl, hext, fun _ => hcov⟩
  · exact ⟨(rowTmp A g h r, c), μ, rfl, .refl,
      fun hrow => absurd hrow (by simp at hc; omega)⟩

/-- **The loop over the rows of a block** fills the cells of the tuples `(g, h, r, k)`, `r < N₀`,
whose row lies in the matrix. -/
theorem bandRowLoop_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    (hg : g < A.p.K0) (hh : h < A.p.K0) (R : RowTmp) (c : CellTmp) :
    Ends lim P d bandRowLoop ⟨frame (locals A g (blockTmp A g h) R c), μ⟩ (tBandRows A.p)
      fun σ' => ∃ (x : RowTmp × CellTmp) (μ' : ℕ → ℤ),
        σ' = ⟨frame (locals A g (blockTmp A g h) x.1 x.2), μ'⟩ ∧
        OverwrittenWith T A.arr A.p.S7 μ μ' ∧ ∀ r < A.p.N0, CoveredRow A T μ' g h r := by
  have hplaces := C.places
  -- for Offset < N0
  exact (coverLoop (b := tBandRow A.p) (rounds := A.p.N0)
    (shape := fun z (x : RowTmp × CellTmp) =>
      locals A g (blockTmp A g h) { x.1 with r := z } x.2)
    (fact := fun r μ' => CoveredRow A T μ' g h r)
    (keep := fun _ _ _ hc hext hrow k hk => (hc hrow k hk).keep hext)
    (round := fun r hr x μ' hext => bandRow_spec C (same.trans hext.1) hg hh hr x.1 x.2)
    R.r (R, c) (hT := by simp [tBandRows]; ring_nf; omega)).mono le_rfl
    fun σ' ⟨x, μ', hσ, hfacts⟩ => ⟨(_, x.2), μ', hσ, hfacts⟩

end rows

/-! ## The loops over h and g -/

/-- The time of one block product. -/
def tBandBlock (p : Par) : ℕ := tBandRows p + 20

/-- The time of the loop over h. -/
def tBandH (p : Par) : ℕ := p.K0 * (tBandBlock p + 8) + 6

/-- The time of the loop over g. -/
def tBandG (p : Par) : ℕ := p.K0 * (tBandH p + 8) + 6

section blocks
variable {g h : ℕ}

/-- **The rows of the block product (g, h)**, once the number of the block is known. -/
theorem bandRows_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    (hg : g < A.p.K0) (hh : h < A.p.K0) (mrow : ℤ) (R : RowTmp) (c : CellTmp) {T' : ℕ}
    (hT : tBandRows A.p + 10 ≤ T') :
    Ends lim P d bandRows
      ⟨frame (locals A g ⟨h, (A.blockNo g h : ℕ), mrow⟩ R c), μ⟩ T'
      fun σ' => ∃ (x : InnerTmp) (μ' : ℕ → ℤ),
        σ' = ⟨frame (locals A g { x.block with h := h } x.row x.cell), μ'⟩ ∧
        OverwrittenWith T A.arr A.p.S7 μ μ' ∧ ∀ r < A.p.N0, CoveredRow A T μ' g h r := by
  have hplaces := C.places
  -- The address of the mask fits in a word.
  obtain ⟨hKK, hchoose⟩ := subsetIndex_lt A.p hg hh
  have hmask := Nat.mul_add_le_mul hKK (le_refl A.p.L)
  have hprod : (((g * A.p.K0 + h) * A.p.L : ℕ) : ℤ) = ((g : ℤ) * A.p.K0 + h) * A.p.L := by
    push_cast
    rfl
  -- MaskRow := mask + (g K0 + h) L
  light_set (A.maskRow g h : ℕ) using BandArgs.maskRow
  refine (bandRowLoop_spec C same hg hh R c).mono (by simp; omega) ?_
  rintro _ ⟨x, μ', rfl, hfacts⟩
  exact ⟨⟨blockTmp A g h, x.1, x.2⟩, μ', rfl, hfacts⟩

/-- **One block product**: the number of the block is formed, and the cells of the tuples
`(g, h, r, k)` whose row lies in the matrix are filled. -/
theorem bandBlock_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    (hg : g < A.p.K0) (hh : h < A.p.K0) (H : BlockTmp) (R : RowTmp) (c : CellTmp) :
    Ends lim P d bandBlock ⟨frame (locals A g { H with h := h } R c), μ⟩ (tBandBlock A.p)
      fun σ' => ∃ (x : InnerTmp) (μ' : ℕ → ℤ),
        σ' = ⟨frame (locals A g { x.block with h := h } x.row x.cell), μ'⟩ ∧
        OverwrittenWith T A.arr A.p.S7 μ μ' ∧ ∀ r < A.p.N0, CoveredRow A T μ' g h r := by
  have hplaces := C.places
  have hsmall := BandArgs.rowNo_lt C.β_lt hg hh (N0_pos A.p.L A.p.m)
  have hrows := fun T' hT' => bandRows_spec (P := P) (d := d) (T' := T') C same hg hh H.mrow R c hT'
  unfold bandBlock tBandBlock
  -- if side = 0 then BlockIdx := β K0 + g else BlockIdx := β K0 + h
  refine Ends.iteThen (fun hc => ?_) fun hc => ?_
  · have hside : A.side = 0 := by simpa using hc
    exact Ends.setToThen _ (hrows _ (by simp))
      (by simp [abs_le, BandArgs.blockNo, hside] at hsmall ⊢; omega)
  · have hside : ¬ A.side = 0 := by simpa using hc
    exact Ends.setToThen _ (hrows _ (by simp))
      (by simp [abs_le, BandArgs.blockNo, hside] at hsmall ⊢; omega)

/-- **The loop over `h`** fills the cells of the tuples `(g, h, r, k)`, `h < K₀`, whose row lies in
the matrix. -/
theorem bandHLoop_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7)
    (hg : g < A.p.K0) (x : InnerTmp) :
    Ends lim P d bandHLoop ⟨frame (locals A g x.block x.row x.cell), μ⟩ (tBandH A.p)
      fun σ' => ∃ (x' : InnerTmp) (μ' : ℕ → ℤ),
        σ' = ⟨frame (locals A g x'.block x'.row x'.cell), μ'⟩ ∧
        OverwrittenWith T A.arr A.p.S7 μ μ' ∧
        ∀ h < A.p.K0, ∀ r < A.p.N0, CoveredRow A T μ' g h r := by
  have hplaces := C.places
  -- for PosH < K0
  exact (coverLoop (b := tBandBlock A.p) (rounds := A.p.K0)
    (shape := fun z (x : InnerTmp) =>
      locals A g { x.block with h := z } x.row x.cell)
    (fact := fun h μ' => ∀ r < A.p.N0, CoveredRow A T μ' g h r)
    (keep := fun _ _ _ hc hext r hr hrow k hk => (hc r hr hrow k hk).keep hext)
    (round := fun h hh x μ' hext => bandBlock_spec C (same.trans hext.1) hg hh x.block x.row x.cell)
    x.block.h x (hT := by simp [tBandH]; ring_nf; omega)).mono le_rfl
    fun σ' ⟨x', μ', hσ, hfacts⟩ => ⟨⟨_, x'.row, x'.cell⟩, μ', hσ, hfacts⟩

/-- **The loop over `g`** fills the cells of all tuples `(g, h, r, k)` whose row lies in the
matrix. -/
theorem bandGLoop_spec (C : BandCtx lim A μ₀ T) (same : SameOutside μ₀ μ A.arr A.p.S7) (g₀ : ℤ)
    (x : InnerTmp) :
    Ends lim P d bandGLoop ⟨frame (locals A g₀ x.block x.row x.cell), μ⟩ (tBandG A.p)
      fun σ' => OverwrittenWith T A.arr A.p.S7 μ σ'.mem ∧
        ∀ g < A.p.K0, ∀ h < A.p.K0, ∀ r < A.p.N0, CoveredRow A T σ'.mem g h r := by
  have hplaces := C.places
  -- for PosG < K0
  refine (coverLoop (b := tBandH A.p) (rounds := A.p.K0)
    (shape := fun z (x : InnerTmp) => locals A z x.block x.row x.cell)
    (fact := fun g μ' => ∀ h < A.p.K0, ∀ r < A.p.N0, CoveredRow A T μ' g h r)
    (keep := fun _ _ _ hc hext h hh r hr hrow k hk => (hc h hh r hr hrow k hk).keep hext)
    (round := fun g hg x μ' hext => bandHLoop_spec C (same.trans hext.1) hg x)
    g₀ x (hT := by simp [tBandG]; ring_nf; omega)).mono le_rfl ?_
  rintro _ ⟨x', μ', rfl, hfacts⟩
  exact hfacts

end blocks

/-! ## The whole procedure -/

/-- The time of the whole procedure is within the bound that its callers assume. -/
private theorem bandArray_time (p : Par) :
    p.S7 * 13 + 6 + tBandG p ≤ cBandArray * bandArrayShape p := by
  have hD : 1 ≤ p.D := Nat.pow_pos (by omega)
  have hN0 : 1 ≤ p.N0 := N0_pos _ _
  have hK0 : p.K0 ≤ p.K0 * p.K0 := Nat.le_mul_self _
  have hKK : p.K0 * p.K0 ≤ p.K0 * p.K0 * p.N0 := Nat.le_mul_of_pos_right _ hN0
  have hrows : p.K0 * p.K0 * p.N0 ≤ p.K0 * p.K0 * p.N0 * p.D := Nat.le_mul_of_pos_right _ hD
  have htime : tBandG p = 28 * (p.K0 * p.K0 * p.N0 * p.D * p.L) + 44 * (p.K0 * p.K0 * p.N0 * p.D)
      + 24 * (p.K0 * p.K0 * p.N0) + 34 * (p.K0 * p.K0) + 14 * p.K0 + 6 := by
    unfold tBandG tBandH tBandBlock tBandRows tBandRow tBandCol tBandCell
    ring
  have hshape : cBandArray * bandArrayShape p = 120 * p.S7
      + 120 * (p.K0 * p.K0 * p.N0 * p.D * p.L) + 120 * (p.K0 * p.K0 * p.N0 * p.D) + 120 * p.L
      + 120 := by
    unfold cBandArray bandArrayShape Par.KK
    ring
  omega

/-- The arguments of bandArray as a list. -/
abbrev Band.args (A : BandArgs) : List ℤ :=
  [A.p.L, A.p.m, A.p.N, A.p.D, A.p.K0, A.p.N0, A.p.S7, A.β, A.side, A.aA, A.sI, A.sK, A.mask,
    A.dig3, A.dig4, A.arr]

/-- **bandArray** writes the list T to the array and changes nothing else. -/
theorem bandArray_spec (C : BandCtx lim A μ₀ T) :
    Ends lim P d bandArrayBody ⟨frame (args A), μ₀⟩ (cBandArray * bandArrayShape A.p) fun σ' =>
      Seg σ'.mem A.arr T ∧ SameOutside μ₀ σ'.mem A.arr A.p.S7 := by
  have hplaces := C.places
  have htime := bandArray_time A.p
  have hcleared : SameOutside μ₀ (wrote μ₀ A.arr (fun _ => 0) A.p.S7) A.arr A.p.S7 :=
    sameOutside_wrote le_rfl
  -- The array is cleared.
  refine Ends.next _ (Ends.pass (x := Cells) (y := Dest) (dst := A.arr) (n := A.p.S7) (fun _ => 0)
    (fun j _ => by light_side) ?_ C.std.space_le C.space rfl rfl (hT := le_rfl)) (by simp; omega)
  -- The loops over the tuples (g, h, r, k); the ten local variables of the inner loops start at 0.
  rw [update_frame_setLocal, ← frame_append_zeros _ 10]
  refine (bandGLoop_spec C hcleared A.p.S7 ⟨⟨0, 0, 0⟩, ⟨0, 0⟩, ⟨0, 0, 0, 0, 0⟩⟩).mono
    (by simp; omega) ?_
  rintro ⟨_, μ'⟩ ⟨hext, hcov⟩
  dsimp only at hext hcov ⊢
  refine ⟨fun c hc => ?_, hcleared.trans hext.1⟩
  have hc7 : c < A.p.S7 := C.T_len ▸ hc
  rw [← List.getD_eq_getElem T 0 hc]
  -- A cell whose entry is 0 is right, whether it has been overwritten or not.
  have hzero : T.getD c 0 = 0 → μ' (A.arr + c) = T.getD c 0 := fun h0 =>
    (hext.2 c hc7).elim (fun h => by rw [h, wrote_done hc7, h0]) id
  by_cases hx : ∃ g < A.p.K0, ∃ h < A.p.K0, ∃ r < A.p.N0, ∃ k < A.p.D, c = A.code g h r k
  · obtain ⟨g, hg, h, hh, r, hr, k, hk, rfl⟩ := hx
    by_cases hrow : A.rowNo g h r < A.p.N
    · exact hcov g hg h hh r hr hrow k hk
    · exact hzero (by rw [C.entry g hg h hh r hr k hk, if_neg hrow])
  · exact hzero (C.zero c fun g hg h hh r hr k hk hce => hx ⟨g, hg, h, hh, r, hr, k, hk, hce⟩)

/-! ## What the callers assume -/

/-- The arguments of `bandArray` for the row band `β` of `X`, which stands at `aX` row by row. -/
abbrev BandArgs.ofX (p : Par) (β aX mask dig3 dig4 arr : ℕ) : BandArgs :=
  { p := p, β := β, side := 0, aA := aX, sI := p.D, sK := 1, mask := mask, dig3 := dig3,
    dig4 := dig4, arr := arr }

/-- The arguments of `bandArray` for the column band `β` of `Y`, which stands at `aY` row by row. -/
abbrev BandArgs.ofY (p : Par) (β aY mask dig3 dig4 arr : ℕ) : BandArgs :=
  { p := p, β := β, side := 1, aA := aY, sI := 1, sK := p.N, mask := mask, dig3 := dig3,
    dig4 := dig4, arr := arr }

/-- **The specification that the callers of bandArray assume, for a row band of X.** -/
theorem bandArrayL_entry (std : Std lim) (hP : P[pBandArray]? = some bandArrayBody) :
    BandArrayLSpec lim P cBandArray := by
  intro p hmL β aX mask dig3 dig4 arr μ X hsp hX hXle htab hβ d _
  refine ⟨bandArrayBody, hP, bandArray_spec (A := .ofX p β aX mask dig3 dig4 arr)
    { std := std, hmL := hmL, space := hsp, aA_le := hXle, tabs := htab, β_lt := hβ
      T_len := Spec.length_arrL _
      idx := fun row hrow k hk => ?_
      entry := fun g hg h hh r hr k hk => ?_
      zero := fun c hc =>
        Spec.bandArrayL_eq_zero hmL X β c fun g h r k => hc g g.2 h h.2 r r.2 k k.2 }⟩
  · -- The entry (row, k) of X stands at row D + k.
    dsimp only at hrow hk ⊢
    have hroom := Nat.mul_add_le_mul hrow (le_refl p.D)
    omega
  · refine (Spec.bandArrayL_at hmL X β ⟨g, hg⟩ ⟨h, hh⟩ ⟨r, hr⟩ ⟨k, hk⟩).trans ?_
    change padRows X ((BandArgs.ofX p β aX mask dig3 dig4 arr).rowNo g h r) ⟨k, hk⟩ = _
    generalize (BandArgs.ofX p β aX mask dig3 dig4 arr).rowNo g h r = row
    unfold padRows
    by_cases hrow : row < p.N
    · rw [dif_pos hrow, if_pos hrow, ← hX ⟨_, hrow⟩ ⟨k, hk⟩]
      refine congrArg μ ?_
      change aX + row * p.D + k = aX + (row * p.D + k * 1)
      omega
    · rw [dif_neg hrow, if_neg hrow]

/-- **The specification that the callers of bandArray assume, for a column band of Y.** -/
theorem bandArrayR_entry (std : Std lim) (hP : P[pBandArray]? = some bandArrayBody) :
    BandArrayRSpec lim P cBandArray := by
  intro p hmL β aY mask dig3 dig4 arr μ Y hsp hY hYle htab hβ d _
  refine ⟨bandArrayBody, hP, bandArray_spec (A := .ofY p β aY mask dig3 dig4 arr)
    { std := std, hmL := hmL, space := hsp, aA_le := by rwa [Nat.mul_comm], tabs := htab
      β_lt := hβ, T_len := Spec.length_arrR _
      idx := fun row hrow k hk => ?_
      entry := fun g hg h hh r hr k hk => ?_
      zero := fun c hc =>
        Spec.bandArrayR_eq_zero hmL Y β c fun g h r k => hc g g.2 h h.2 r r.2 k k.2 }⟩
  · -- The entry (k, row) of Y stands at k N + row.
    dsimp only at hrow hk ⊢
    have hroom := Nat.mul_add_le_mul hk (le_refl p.N)
    rw [Nat.mul_comm p.N p.D]
    omega
  · refine (Spec.bandArrayR_at hmL Y β ⟨g, hg⟩ ⟨h, hh⟩ ⟨r, hr⟩ ⟨k, hk⟩).trans ?_
    change padCols Y ⟨k, hk⟩ ((BandArgs.ofY p β aY mask dig3 dig4 arr).rowNo g h r) = _
    generalize (BandArgs.ofY p β aY mask dig3 dig4 arr).rowNo g h r = row
    unfold padCols
    by_cases hrow : row < p.N
    · rw [dif_pos hrow, if_pos hrow, ← hY ⟨k, hk⟩ ⟨_, hrow⟩]
      refine congrArg μ ?_
      change aY + k * p.N + row = aY + (row * 1 + k * p.N)
      omega
    · rw [dif_neg hrow, if_neg hrow]

end Light.Sec2

end
end

section

/-!
# What the callers of encode assume

The callers of encode (Section 2.4.1) assume a specification of the procedure that does not name its
body: `EncodeLSpec` for the array a and the forms φ_λ, `EncodeRSpec` for b and ψ_λ.  Both hold for
every program that has encStep and encode at their numbers.  The places that the callers provide are
a layout for encode (`EncodePlaces.layout`), so the specification of encode on lists applies
(`encode_entry`, for any alphabet of seven variables); the two specifications are its cases for the
left variables with the forms φ_λ and for the right variables with the forms ψ_λ.
-/

public section

namespace Light.Sec2

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {n Lmax src dst scr tab p7 p10 : ℕ} {μ : ℕ → ℤ}

/-- The scratch area of encode has fewer than 7^L cells. -/
private theorem scrSize_le (L : ℕ) : scrSize L + 1 ≤ 7 ^ L := by
  induction L with
  | zero => simp [scrSize]
  | succ L ih =>
    rw [scrSize, pow_succ]
    omega

/-- The places that the callers provide are a layout for encode. -/
theorem EncodePlaces.layout (std : Std lim)
    (h : EncodePlaces lim n Lmax src dst scr tab p7 p10 μ) :
    EncodeLayout lim src dst scr tab p7 p10 n := by
  light_facts h
  have hscr := scrSize_le n
  exact ⟨std, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- A cell of a table of powers. -/
private theorem pow_of_seg {p b : ℕ} (h : Seg μ p (powList b (Lmax + 1))) (hn : n ≤ Lmax) :
    ∀ i < n, μ (p + i) = ((b ^ i : ℕ) : ℤ) := fun i hi => by
  rw [h.get (i := i) (by simp; omega), getElem_powList]

/-- **The specification that the callers of encode assume**, for any alphabet of seven variables.
The callers allow `7^n` cells of scratch area, more than the `scrSize n` that `encode` uses. -/
theorem encode_entry {α : Type} [Fintype α] (e : α ≃ Fin 7) (coef : Term → α → ℤ)
    {T : List ℤ} (hT : T.length = 70) (hc : ∀ x ∈ T, -1 ≤ x ∧ x ≤ 1)
    (hcoef : ∀ lam s, T.getD (7 * (termIdx lam : ℕ) + (e s : ℕ)) 0 = coef lam s) (std : Std lim)
    (hS : P[pEncStep]? = some encStepBody) (hE : P[pEncode]? = some (encodeBody pEncStep pEncode))
    {d : ℕ} (hd : d + (n + 1) ≤ lim.depth) (hpl : EncodePlaces lim n Lmax src dst scr tab p7 p10 μ)
    (htab : Seg μ tab T) (A : (Fin n → α) → ℤ) (hsrc : Seg μ src (arrStr e A)) {V : ℤ}
    (hV : ∀ u, |A u| ≤ V) (hVB : 7 ^ (n + 1) * V ≤ lim.word) :
    Meets lim P pEncode d [n, src, dst, scr, tab, p7, p10] μ (cEncode * 10 ^ n) fun _ μ' =>
      Seg μ' dst (arrT (computeEncoding coef n A)) ∧
        SameOutside2 μ μ' dst (10 ^ n) scr (7 ^ n) := by
  have hV0 : 0 ≤ V := (abs_nonneg _).trans (hV fun _ => e.symm 0)
  have hVB' : ((7 ^ n : ℕ) : ℤ) * V ≤ lim.word := by
    refine le_trans ?_ hVB
    push_cast
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) hV0
  have hscr := scrSize_le n
  refine .of_body hE ((encode_str e coef hT hc hcoef hS hE (hpl.layout std) A hsrc hV htab
    (pow_of_seg hpl.hp7 hpl.n_le) (pow_of_seg hpl.hp10 hpl.n_le) hVB' (by omega)).mono le_rfl
    fun σ' h => ⟨h.1, h.2.mono fun x hx => by omega⟩)

/-- **The specification that the callers of encode assume, for the array a.** -/
theorem encodeL_entry (std : Std lim) (hS : P[pEncStep]? = some encStepBody)
    (hE : P[pEncode]? = some (encodeBody pEncStep pEncode)) : EncodeLSpec lim P cEncode := by
  intro n Lmax src dst scr tab p7 p10 μ a V hpl htab hsrc hV hVB d hd
  exact computeEncoding_phi a ▸ encode_entry leftEquiv phi (by decide) (by decide) phiFlat_spec std
    hS hE hd hpl htab a hsrc hV hVB

/-- **The specification that the callers of encode assume, for the array b.** -/
theorem encodeR_entry (std : Std lim) (hS : P[pEncStep]? = some encStepBody)
    (hE : P[pEncode]? = some (encodeBody pEncStep pEncode)) : EncodeRSpec lim P cEncode := by
  intro n Lmax src dst scr tab p7 p10 μ b V hpl htab hsrc hV hVB d hd
  exact computeEncoding_psi b ▸ encode_entry rightEquiv psi (by decide) (by decide) psiFlat_spec std
    hS hE hd hpl htab b hsrc hV hVB

end Light.Sec2

end
end

section

/-!
# Three routines of the library, as their callers see them

The programs for Theorem 5 call their procedures by number, and a caller assumes a specification of
the procedure that does not name its body: PowSpec for the tables of powers, FillSpec for filling a
segment, SqrtSpec for the square root.  Each follows from the specification of the routine in the
library; pow first puts its arguments in the order of the library's routine.
-/

@[expose] public section

namespace Light.Sec2

variable {lim : Limits} {P : Program} {c : ℕ}

/-! ## The tables of powers -/

/-- pow(b, n, dst): the arguments are put in the order of powTable(dst, n + 1, b), whose body
follows.  Local 5 is a temporary. -/
def powBody : Stmt :=
  .set 5 (v 0) ;;
  .set 0 (v 2) ;;
  .set 2 (v 5) ;;
  .set 1 (v 1 +' k 1) ;;
  powTableBody

/-- **pow(b, n, dst)** writes the powers b^0, …, b^n to the cells from dst, within 35 (n + 1) steps.
-/
theorem pow_entry (std : Std lim) (hP : P[pPow]? = some powBody) (hc : 35 ≤ c) :
    PowSpec lim P c := by
  intro b n dst μ hdst1 hdst hb hpow d _
  have hw := std.space_le
  have h100 := std.const_le
  refine .mono_const (.of_body hP ?_) hc
  -- The arguments b, n, dst become dst, n + 1, b.
  light_set b
  light_set dst
  light_set b
  light_set (n + 1 : ℕ)
  refine (powTable_ends (dst := dst) (L := n + 1) (b := b) 0 0 [b] hw hdst fun j hj => ?_).mono
    (by simp [powTableTime]; omega) fun _ h => h
  exact le_trans (by exact_mod_cast Nat.pow_le_pow_right hb hj) hpow

/-! ## Filling a segment -/

/-- **fill(dst, n, x)** writes x to the n cells from dst, within 13 (n + 1) steps. -/
theorem fill_entry (std : Std lim) (hP : P[pFill]? = some fillBody) (hc : 13 ≤ c) :
    FillSpec lim P c :=
  fun _ _ _ _ hdst _ _ _ =>
    ((fill_meets hP std.space_le hdst).mono_time (by simp; omega)).mono_const hc

/-! ## The square root -/

/-- **sqrt(K)** returns ⌊√K⌋, within 18 (⌊√K⌋ + 1) steps. -/
theorem sqrt_entry (hP : P[pSqrt]? = some sqrtBody) (hc : 18 ≤ c) : SqrtSpec lim P c :=
  fun _ μ hw _ _ =>
    ((sqrt_meets hP μ (by push_cast at hw ⊢; omega)).mono_time (by simp; omega)).mono_const hc

end Light.Sec2

end
end

section

/-!
# The pruned recursion: what one round does to the memory (Section 2.4.2, steps (2) to (4))

A call of pruned with n + 1 ≥ 1 levels left runs ten rounds, one for each term λ of Schönhage's
identity.  This file has no program in it.  It says what the memory looks like before round t
(`PrunedInv`) and shows that after the four calls of a round `PrunedInv` holds for t + 1.

* Step (3).  If the list of the child is empty, the round is over (`PrunedInv.next_of_nil`).  If
  not, what the recursive call assumes holds (`PrunedPre.child`); its arguments are `x.child n t`.
* Step (4).  What the two calls of pick assume holds (`Returned.pickFirst`, `Restricted.pickLast`),
  and afterwards `PrunedInv` holds for t + 1 (`Restricted.next`).

The memories after the calls are μ₁ (`Merged`), μ₂ (`Returned`), μ₃ (`Restricted`) and μ₄.  Each of
these records says which cells its call may have changed, and `RoundSizes` holds the inequalities
between the places of a round; that a list is still where it was follows from these two.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {n t : ℕ} {x : PrunedArgs} {μ μ' : ℕ → ℤ}

/-- The memory before round number t of the loop: the bounds of the ten slices and the codes without
their first digits are in the frame; the slices of the result at the output variables of the terms
before t are written; the slice at z₀ holds the sum over the terms before t. -/
structure PrunedInv (n : ℕ) (x : PrunedArgs) (μ μ' : ℕ → ℤ) (t : ℕ) : Prop where
  bounds : ∀ z ≤ 10, μ' (x.sp + z) = segStart n x.codes z
  segs : ∀ z < 10, SegN μ' (x.sp + 11 + segStart n x.codes z) (sliceList n z x.codes)
  done : ∀ s < 9, s < t →
    Seg μ' (x.out + segStart n x.codes s)
      ((sliceList n s x.codes).map (prunedValue x.EA x.EB n (x.base + s * 10 ^ n)))
  acc : Seg μ' (x.out + segStart n x.codes 9)
    ((sliceList n 9 x.codes).map (pvSum x.EA x.EB n x.base t))
  frame : SameOutside2 μ μ' x.out x.codes.length x.sp ((n + 1) * (3 * x.codes.length + 11))

/-- The bound on the numbers of the first encoding is not negative, because there are such
numbers. -/
theorem PrunedPre.A_nonneg (pre : PrunedPre lim μ n x) : 0 ≤ x.A := by
  have hpos : 0 < 10 ^ n := by positivity
  have hbase : x.base < x.EA.length := by have := pre.partA; omega
  exact (abs_nonneg _).trans (pre.boundA _ (List.getElem_mem hbase))

/-- The bound on the numbers of the second encoding is not negative. -/
theorem PrunedPre.B_nonneg (pre : PrunedPre lim μ n x) : 0 ≤ x.B := by
  have hpos : 0 < 10 ^ n := by positivity
  have hbase : x.base < x.EB.length := by have := pre.partB; omega
  exact (abs_nonneg _).trans (pre.boundB _ (List.getElem_mem hbase))

/-- The product of two encoded numbers is at most A B. -/
theorem PrunedPre.abs_getD_mul_le (pre : PrunedPre lim μ n x) (i : ℕ) :
    |x.EA.getD i 0 * x.EB.getD i 0| ≤ x.A * x.B := by
  rw [abs_mul]
  exact mul_le_mul (AbsLe.abs_getD_le pre.A_nonneg pre.boundA i)
    (AbsLe.abs_getD_le pre.B_nonneg pre.boundB i)
    (abs_nonneg _) pre.A_nonneg

/-- If 10^(n+1) numbers of size X add up to at most W, then so do k 10^n of them for k ≤ 10. -/
theorem mul_ten_pow_mul_le (n : ℕ) {k : ℕ} (hk : k ≤ 10) {X W : ℤ} (hX : 0 ≤ X)
    (h : 10 ^ (n + 1) * X ≤ W) : k * (10 ^ n * X) ≤ W := by
  have hk' : (k : ℤ) * 10 ^ n ≤ 10 ^ (n + 1) := by
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)
  calc (k : ℤ) * (10 ^ n * X) = (k * 10 ^ n) * X := by ring
    _ ≤ 10 ^ (n + 1) * X := mul_le_mul_of_nonneg_right hk' hX
    _ ≤ W := h

/-- The first list lies in the frame. -/
theorem PrunedInv.first (inv : PrunedInv n x μ μ' t) (ht : t < 10) :
    SegN μ' (x.sp + 11 + segStart n x.codes t) (firstList n t x.codes) := by
  unfold firstList
  split_ifs
  · exact inv.segs t ht
  · simp [SegN]

/-! ## Sizes -/

/-- The arithmetic of a frame: where the slices begin and end. -/
structure PrunedSizes (n : ℕ) (codes : List ℕ) : Prop where
  start_le : ∀ z ≤ 10, segStart n codes z ≤ codes.length
  slice_le : ∀ z < 10, segStart n codes z + (sliceList n z codes).length ≤ codes.length

/-- The ten slices lie within the list, because together they make it up. -/
theorem PrunedPre.sizes (pre : PrunedPre lim μ (n + 1) x) : PrunedSizes n x.codes := by
  have hstart : ∀ z ≤ 10, segStart n x.codes z ≤ x.codes.length := fun z hz =>
    segStart_ten pre.sorted pre.lt ▸ segStart_mono n x.codes hz
  refine ⟨hstart, fun z hz => ?_⟩
  rw [← segStart_succ]
  exact hstart _ (by omega)

/-- The arithmetic of round t: the two lists that are merged lie one behind the other among the
codes, the list of the child is no longer than the two together, the stack of the child is no larger
than a stack for all codes, the frame and that stack fit in the memory, and the part of an encoding
below the child t lies within the part below the current vertex. -/
structure RoundSizes (lim : Limits) (n : ℕ) (x : PrunedArgs) (t : ℕ) : Prop where
  first : segStart n x.codes t + (firstList n t x.codes).length ≤ segStart n x.codes 9
  nine : segStart n x.codes 9 + (sliceList n 9 x.codes).length = x.codes.length
  child : (childList n t x.codes).length
    ≤ (firstList n t x.codes).length + (sliceList n 9 x.codes).length
  stack : n * (3 * (childList n t x.codes).length + 11) ≤ n * (3 * x.codes.length + 11)
  room : x.sp + (n * (3 * x.codes.length + 11) + (3 * x.codes.length + 11)) ≤ lim.space
  part : t * 10 ^ n + 10 ^ n ≤ 10 ^ (n + 1)

/-- The inequalities of round t follow from what the call assumes. -/
theorem PrunedPre.round (pre : PrunedPre lim μ (n + 1) x) (ht : t < 10) :
    RoundSizes lim n x t := by
  have first := segStart_add_firstList_le n x.codes ht
  have nine : segStart n x.codes 9 + (sliceList n 9 x.codes).length = x.codes.length := by
    rw [← segStart_succ, segStart_ten pre.sorted pre.lt]
  have child := length_childList_le n x.codes ht
  have room := pre.space
  rw [Nat.succ_mul] at room
  exact ⟨first, nine, child, Nat.mul_le_mul_left _ (by omega), room,
    pow_succ' 10 n ▸ Nat.mul_add_le_mul ht le_rfl⟩

/-! ## From one round to the next -/

/-- `PrunedInv` holds for t + 1 in a memory μ₄ if the frame, the earlier results and the cells that
do not belong to the call are as before round t, the slice at the output variable of the term t is
written, and the term t is added to the slice at z₀. -/
theorem PrunedInv.next (inv : PrunedInv n x μ μ' t) (sz : PrunedSizes n x.codes) {μ₄ : ℕ → ℤ}
    (hframe : SameOn (Inside x.sp (11 + x.codes.length)) μ' μ₄)
    (hdone : SameOn (Inside x.out (segStart n x.codes t)) μ' μ₄)
    (hrest : SameOutside2 μ' μ₄ x.out x.codes.length x.sp ((n + 1) * (3 * x.codes.length + 11)))
    (hnew : t < 9 →
      Seg μ₄ (x.out + segStart n x.codes t)
        ((sliceList n t x.codes).map (prunedValue x.EA x.EB n (x.base + t * 10 ^ n))))
    (hacc : Seg μ₄ (x.out + segStart n x.codes 9)
      ((sliceList n 9 x.codes).map (pvSum x.EA x.EB n x.base (t + 1)))) :
    PrunedInv n x μ μ₄ (t + 1) := by
  have hbefore := inv.frame
  refine ⟨fun z hz => (hframe _ ⟨by omega, by omega⟩).trans (inv.bounds z hz), fun z hz => ?_,
    fun s hs9 hst => ?_, hacc, by light_keep⟩
  · have := sz.slice_le z hz
    exact (inv.segs z hz).keep
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hst with hlt | rfl
    · have hmono := segStart_mono n x.codes (show s + 1 ≤ t by omega)
      rw [segStart_succ] at hmono
      exact (inv.done s hs9 hlt).keep
    · exact hnew hs9

/-- Before the first round: segBounds has filled the frame (memory μa), and the cells of the slice
at z₀ have been cleared (memory μb). -/
theorem PrunedInv.start (pre : PrunedPre lim μ (n + 1) x) {μa μb : ℕ → ℤ}
    (hbounds : ∀ z ≤ 10, μa (x.sp + z) = segStart n x.codes z)
    (hsegs : ∀ z < 10, SegN μa (x.sp + 11 + segStart n x.codes z) (sliceList n z x.codes))
    (hresta : SameOutside μ μa x.sp (11 + x.codes.length))
    (hzero : Seg μb (x.out + segStart n x.codes 9)
      (List.replicate (sliceList n 9 x.codes).length 0))
    (hrestb : SameOutside μa μb (x.out + segStart n x.codes 9) (sliceList n 9 x.codes).length) :
    PrunedInv n x μ μb 0 := by
  light_facts pre (pre.round (t := 0) (by omega))
  refine ⟨fun z hz => (hrestb _ (Or.inr (by omega))).trans (hbounds z hz),
    fun z hz => (hsegs z hz).keep, fun s _ hs => absurd hs (by omega), ?_, ?_⟩
  · have hsum : (sliceList n 9 x.codes).map (pvSum x.EA x.EB n x.base 0)
        = List.replicate (sliceList n 9 x.codes).length 0 := by
      simp [List.eq_replicate_iff, pvSum]
    rw [hsum]
    exact hzero
  · rw [Nat.succ_mul]
    light_keep

/-- After the last round the ten slices of the result stand one behind the other. -/
theorem PrunedInv.result (hsorted : x.codes.Pairwise (· < ·)) (inv : PrunedInv n x μ μ' 10) :
    Seg μ' x.out (prunedList x.EA x.EB (n + 1) x.base x.codes) := by
  rw [prunedList_succ x.EA x.EB n x.base hsorted, seg_append]
  refine ⟨Seg.flatMap_range _ 9 fun t ht => ?_, ?_⟩
  · have hpos : ((List.range t).map fun s =>
        ((sliceList n s x.codes).map (prunedValue x.EA x.EB n (x.base + s * 10 ^ n))).length).sum
          = segStart n x.codes t := by
      simp [segStart]
    rw [hpos]
    exact inv.done t ht (by omega)
  · have hpos : ((List.range 9).flatMap fun t =>
        (sliceList n t x.codes).map (prunedValue x.EA x.EB n (x.base + t * 10 ^ n))).length
          = segStart n x.codes 9 := by
      simp [segStart, List.length_flatMap]
    rw [hpos]
    exact inv.acc

/-! ## The four calls of a round -/

/-- The arguments of the recursive call for the term t.  Its list is the list of the child, which
stands behind the codes in the frame; its output are the cells behind that list; its stack is what
follows. -/
@[simp]
def PrunedArgs.child (x : PrunedArgs) (n t : ℕ) : PrunedArgs :=
  { x with
    base := x.base + t * 10 ^ n
    l := x.sp + 11 + x.codes.length
    out := x.sp + 11 + 2 * x.codes.length
    sp := x.sp + 11 + 3 * x.codes.length
    codes := childList n t x.codes }

/-- The values of the child t. -/
abbrev PrunedArgs.childValues (x : PrunedArgs) (n t : ℕ) : List ℤ :=
  (childList n t x.codes).map (prunedValue x.EA x.EB n (x.base + t * 10 ^ n))

/-- The arguments of a call of pick in round t: the values of the child t are restricted to the list
small, which stands at the position pos among the codes in the frame, and go to the same position of
the output. -/
@[simp]
def PrunedArgs.pick (x : PrunedArgs) (n t pos : ℕ) (small : List ℕ) : PickArgs where
  pSub := x.sp + 11 + pos
  pU := x.sp + 11 + x.codes.length
  pVal := x.sp + 11 + 2 * x.codes.length
  pDst := x.out + pos
  small := small
  big := childList n t x.codes
  values := x.childValues n t

/-- Step (2) is done: the list of the child t has been written behind the codes, and nothing else
has changed. -/
structure Merged (n : ℕ) (x : PrunedArgs) (t : ℕ) (μ' μ₁ : ℕ → ℤ) : Prop where
  child : SegN μ₁ (x.sp + 11 + x.codes.length) (childList n t x.codes)
  rest : SameOutside μ' μ₁ (x.sp + 11 + x.codes.length)
    ((firstList n t x.codes).length + (sliceList n 9 x.codes).length)

/-- Step (3) is done: the values of the child t have been written behind its list; only these cells
and the frames above have changed. -/
structure Returned (n : ℕ) (x : PrunedArgs) (t : ℕ) (μ₁ μ₂ : ℕ → ℤ) : Prop where
  values : Seg μ₂ (x.sp + 11 + 2 * x.codes.length) (x.childValues n t)
  rest : SameOutside μ₁ μ₂ (x.sp + 11 + 2 * x.codes.length)
    (x.codes.length + n * (3 * (childList n t x.codes).length + 11))

/-- The first half of step (4) is done: the slice of the result at the output variable of the term t
has been written. -/
structure Restricted (n : ℕ) (x : PrunedArgs) (t : ℕ) (μ₂ μ₃ : ℕ → ℤ) : Prop where
  values : Seg μ₃ (x.out + segStart n x.codes t)
    ((firstList n t x.codes).map (prunedValue x.EA x.EB n (x.base + t * 10 ^ n)))
  rest : SameOutside μ₂ μ₃ (x.out + segStart n x.codes t) (firstList n t x.codes).length

section Round

variable {μ₁ μ₂ μ₃ μ₄ : ℕ → ℤ} (pre : PrunedPre lim μ (n + 1) x) (inv : PrunedInv n x μ μ' t)
  (ht : t < 10) (m : Merged n x t μ' μ₁)
include pre inv ht m

/-- Step (3), for a term λ with S_λ = ∅: if the list of the child is empty, then so are the two
slices, and the round is over. -/
theorem PrunedInv.next_of_nil (hnil : childList n t x.codes = []) :
    PrunedInv n x μ μ₁ (t + 1) := by
  light_facts pre (pre.round ht) m
  have hfirst0 : firstList n t x.codes = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc => by
    simpa [hnil] using firstList_subset_childList c hc
  have hlast0 : sliceList n 9 x.codes = [] := List.eq_nil_iff_forall_not_mem.mpr fun c hc => by
    simpa [hnil] using sliceList_nine_subset_childList (n := n) (l := x.codes) t c hc
  refine inv.next pre.sizes (by light_keep) (by light_keep) (by rw [Nat.succ_mul]; light_keep)
    (fun h9 => ?_) (by rw [hlast0]; simp)
  rw [← if_pos h9 (t := sliceList n t x.codes) (e := []), ← firstList, hfirst0]
  simp

/-- Step (3): what the recursive call assumes holds. -/
theorem PrunedPre.child : PrunedPre lim μ₁ n (x.child n t) := by
  light_facts pre (pre.round ht) m inv
  have hAB : 0 ≤ x.A * x.B := mul_nonneg pre.A_nonneg pre.B_nonneg
  exact
    { powers := pre.powers.keep
      encA := pre.encA.keep
      encB := pre.encB.keep
      list := m.child
      sorted := pairwise_childList pre.sorted t
      lt := lt_of_mem_childList pre.sorted t
      boundA := pre.boundA
      boundB := pre.boundB
      word := by simpa using mul_ten_pow_mul_le n (k := 1) (by omega) hAB pre.word
      pow := le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) pre.pow }

variable (r : Returned n x t μ₁ μ₂)
include r

/-- Step (4), first half (c_{z_ij} is C_{P_ij} restricted to S_{z_ij}): what the first call of pick
assumes holds. -/
theorem Returned.pickFirst :
    PickPre lim μ₂ (x.pick n t (segStart n x.codes t) (firstList n t x.codes)) := by
  light_facts pre (pre.round ht) m r
  exact
    { small := (inv.first ht).keep
      big := m.child.keep
      values := r.values
      len := by simp
      big_sorted := pairwise_childList pre.sorted t
      small_sorted := pairwise_firstList pre.sorted
      sub := firstList_subset_childList }

variable (s : Restricted n x t μ₂ μ₃)
include s

/-- Step (4), second half (c_{z₀} is the sum of the C_λ restricted to S_{z₀}): what the second call
of pick assumes holds. -/
theorem Restricted.pickLast :
    PickPre lim μ₃ (x.pick n t (segStart n x.codes 9) (sliceList n 9 x.codes)) := by
  light_facts pre (pre.round ht) m r s
  exact
    { small := (inv.segs 9 (by omega)).keep
      big := m.child.keep
      values := r.values.keep
      len := by simp
      big_sorted := pairwise_childList pre.sorted t
      small_sorted := pairwise_sliceList pre.sorted
      sub := sliceList_nine_subset_childList t }

/-- The sum over the terms before t still stands in the slice at z₀. -/
theorem Restricted.acc :
    Seg μ₃ (x.out + segStart n x.codes 9)
      ((sliceList n 9 x.codes).map (pvSum x.EA x.EB n x.base t)) := by
  light_facts pre (pre.round ht) m r s
  exact inv.acc.keep

/-- Step (4) is done: after the second call of pick `PrunedInv` holds for t + 1. -/
theorem Restricted.next
    (hsum : Seg μ₄ (x.out + segStart n x.codes 9)
      ((sliceList n 9 x.codes).map (pvSum x.EA x.EB n x.base (t + 1))))
    (hrest : SameOutside μ₃ μ₄ (x.out + segStart n x.codes 9) (sliceList n 9 x.codes).length) :
    PrunedInv n x μ μ₄ (t + 1) := by
  light_facts pre (pre.round ht) m r s
  refine inv.next pre.sizes (by light_keep) (by light_keep) (by rw [Nat.succ_mul]; light_keep)
    (fun h9 => ?_) hsum
  have hvalues : Seg μ₄ _ _ := s.values.keep
  rwa [firstList, if_pos h9] at hvalues

end Round

/-! ## The values -/

/-- Adding the values of the child t to the sum over the terms before t. -/
theorem zipWith_add_pvSum (x : PrunedArgs) (n t : ℕ) (h : x.codes.Pairwise (· < ·)) :
    List.zipWith (· + ·) ((sliceList n 9 x.codes).map (pvSum x.EA x.EB n x.base t))
        (restrictList (childList n t x.codes) (x.childValues n t) (sliceList n 9 x.codes))
      = (sliceList n 9 x.codes).map (pvSum x.EA x.EB n x.base (t + 1)) := by
  rw [restrictList_map _ (pairwise_childList h t) (pairwise_sliceList h)
    (sliceList_nine_subset_childList t), List.zipWith_map, List.zipWith_self]
  exact List.map_congr_left fun c _ => (pvSum_succ x.EA x.EB n x.base t c).symm

/-- The sum of the values of a code at the first k children is at most k 10^n A B. -/
theorem abs_pvSum_le {EA EB : List ℤ} {A B : ℤ} (hA : AbsLe EA A) (hB : AbsLe EB B)
    (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (n base k c : ℕ) :
    |pvSum EA EB n base k c| ≤ k * (10 ^ n * (A * B)) := by
  induction k with
  | zero => simp [pvSum]
  | succ k ih =>
    rw [pvSum_succ]
    have hterm := abs_prunedValue_le hA hB hA0 hB0 n (base + k * 10 ^ n) c
    have hadd := abs_add_le (pvSum EA EB n base k c) (prunedValue EA EB n (base + k * 10 ^ n) c)
    push_cast
    linarith

/-- The sums that are formed in the slice at z₀ fit in a word. -/
theorem PrunedPre.abs_pvSum_le (pre : PrunedPre lim μ (n + 1) x) {k : ℕ} (hk : k ≤ 10) :
    ∀ y ∈ (sliceList n 9 x.codes).map (pvSum x.EA x.EB n x.base k), |y| ≤ lim.word := by
  intro y hy
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hy
  exact (Sec2.abs_pvSum_le pre.boundA pre.boundB pre.A_nonneg pre.B_nonneg n x.base k c).trans
    (mul_ten_pow_mul_le n hk (mul_nonneg pre.A_nonneg pre.B_nonneg) pre.word)

end Light.Sec2

end
end

section

/-!
# The pruned recursion (Section 2.4.2), recursive as printed

pruned(n, ea, eb, l, len, out, sp, p10).  The set S passed to the call is the increasing list of len
codes at l; ea and eb are the addresses at which the parts of the two encodings below the current
vertex begin; the array that is returned is written to the len cells from out, in the order of the
list.  The frame of a call with n ≥ 1 starts at sp: 11 cells for the bounds of the ten slices, len
cells for the codes without their first digits, len cells for the list of a child, len cells for the
values of a child.

(1) If n = 0: the product of the two numbers looked up, for each code of the list
    (`prunedBody_ends_zero`).
(2) The slices S_z are segments of the list (segBounds); S_λ is the merge of the slice at z_ij and
    the slice at z₀ (`prunedSlice_ends`, then union).
(3) For each term λ with S_λ ≠ ∅: the recursive call.
(4) The slice of the result at z_ij is C_{P_ij} restricted to S_{z_ij} (pick, writing); the slice at
    z₀ is the sum of the ten C_λ restricted to S_{z₀} (pick, adding, after the cells have been
    cleared).  Steps (3) and (4) for one term are `prunedChild_ends`.

One round of the loop over the ten terms is `prunedRound_ends`; the case n ≥ 1 is
`prunedSetup_ends` followed by the loop (`prunedBody_ends_succ`); `PrunedCtx.entry` is the induction
on n.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The program -/

namespace PrunedLocal

/-- The number n of levels that are left. -/
abbrev NN : ℕ := 0
/-- Where the part of the first encoding below the current vertex begins. -/
abbrev PA : ℕ := 1
/-- Where the part of the second encoding below the current vertex begins. -/
abbrev PB : ℕ := 2
/-- The list of the codes that are passed to the call. -/
abbrev PL : ℕ := 3
/-- The length of that list. -/
abbrev LEN : ℕ := 4
/-- Where the values are written. -/
abbrev OUT : ℕ := 5
/-- The frame of the call; it begins with the bounds of the ten slices. -/
abbrev SP : ℕ := 6
/-- The table of the powers of ten. -/
abbrev P10 : ℕ := 7
/-- 10^(n-1); for n = 0 the product of the two numbers looked up. -/
abbrev PW : ℕ := 8
/-- Results of calls that are not used. -/
abbrev RES : ℕ := 9
/-- The codes without their first digits. -/
abbrev COD : ℕ := 10
/-- The list of the child. -/
abbrev CH : ℕ := 11
/-- The values of the child. -/
abbrev VAL : ℕ := 12
/-- The frame of the child. -/
abbrev NXT : ℕ := 13
/-- The position of the slice at z₀. -/
abbrev Z0 : ℕ := 14
/-- The length of the slice at z₀. -/
abbrev NZ0 : ℕ := 15
/-- The term λ. -/
abbrev LAM : ℕ := 16
/-- The position of the slice at the output variable of λ. -/
abbrev POS : ℕ := 17
/-- The length of that slice (0 for λ = P₀). -/
abbrev NPOS : ℕ := 18
/-- The length of the list of the child. -/
abbrev NCH : ℕ := 19

end PrunedLocal

open PrunedLocal

/-- Step (2), first half: the position and the length of the slice at the output variable of λ. -/
def prunedSlice : Stmt :=
  .set POS (M (v SP +' v LAM)) ;;
  .ite (v LAM <' k 9) (.set NPOS (M (v SP +' v LAM +' k 1) -' v POS)) (.set NPOS (k 0))

/-- Steps (3) and (4) for a term λ with S_λ ≠ ∅. -/
def prunedChild : Stmt :=
  .call pPruned [v NN -' k 1, v PA +' v LAM *' v PW, v PB +' v LAM *' v PW, v CH, v NCH, v VAL,
    v NXT, v P10] RES ;;
  .call pPick [v COD +' v POS, v NPOS, v CH, v NCH, v VAL, v OUT +' v POS, k 0] RES ;;
  .call pPick [v COD +' v Z0, v NZ0, v CH, v NCH, v VAL, v OUT +' v Z0, k 1] RES

/-- One round of the loop over the ten terms. -/
def prunedRound : Stmt :=
  prunedSlice ;;
  .call pUnion [v COD +' v POS, v NPOS, v COD +' v Z0, v NZ0, v CH] NCH ;;
  .ite (k 0 <' v NCH) prunedChild .skip ;;
  .set LAM (v LAM +' k 1)

/-- What a call with n ≥ 1 does before the loop: the slices are found, the parts of the frame get
their addresses, and the cells of the slice at z₀ are cleared. -/
def prunedSetup : Stmt :=
  .set PW (M (v P10 +' (v NN -' k 1))) ;;
  .call pSegBounds [v PL, v LEN, v PW, v SP] RES ;;
  .set COD (v SP +' k 11) ;;
  .set CH (v COD +' v LEN) ;;
  .set VAL (v CH +' v LEN) ;;
  .set NXT (v VAL +' v LEN) ;;
  .set Z0 (M (v SP +' k 9)) ;;
  .set NZ0 (v LEN -' v Z0) ;;
  .call pFill [v OUT +' v Z0, v NZ0, k 0] RES ;;
  .set LAM (k 0)

/-- pruned(n, ea, eb, l, len, out, sp, p10). -/
def prunedBody : Stmt :=
  .ite (v NN =' k 0)
    (.set PW (M (v PA) *' M (v PB)) ;;
     .call pFill [v OUT, v LEN, v PW] RES)
    (prunedSetup ;;
     .while (v LAM <' k 10) prunedRound)

/-! ## What the proofs assume -/

/-- What the recursion assumes about its surroundings: the limits, its own place in the program, and
the entries of the four helpers, all with the constant h. -/
structure PrunedCtx (lim : Limits) (P : Program) (h : ℕ) : Prop where
  std : Std lim
  body : P[pPruned]? = some prunedBody
  fill : FillSpec lim P h
  segBounds : SegBoundsSpec lim P h
  union : UnionSpec lim P h
  pickSet : PickSetSpec lim P h
  pickAdd : PickAddSpec lim P h

/-- What a call of pruned achieves. -/
def PrunedPost (n : ℕ) (x : PrunedArgs) (μ : ℕ → ℤ) (_ : ℤ) (μ' : ℕ → ℤ) : Prop :=
  Seg μ' x.out (prunedList x.EA x.EB n x.base x.codes) ∧
    SameOutside2 μ μ' x.out x.codes.length x.sp (n * (3 * x.codes.length + 11))

/-- What the recursion may assume about the calls with n levels left: what `PrunedSpec` says, with
the running time of the program. -/
def PrunedIH (lim : Limits) (P : Program) (h n : ℕ) : Prop :=
  ∀ (x : PrunedArgs) (μ : ℕ → ℤ), PrunedPre lim μ n x →
    ∀ d, d + (n + 1) ≤ lim.depth →
    Meets lim P pPruned d (x.vals n) μ (prunedTime h n x.codes) (PrunedPost n x μ)

variable {lim : Limits} {P : Program} {h d n t : ℕ} {x : PrunedArgs} {μ μ' : ℕ → ℤ}

/-! ## Step (1) -/

/-- The case n = 0. -/
theorem prunedBody_ends_zero (C : PrunedCtx lim P h) (hd : d + 1 ≤ lim.depth)
    (pre : PrunedPre lim μ 0 x) :
    Ends lim P d prunedBody ⟨frame (x.vals 0), μ⟩ (prunedTime h 0 x.codes)
      fun σ' => PrunedPost 0 x μ (σ'.loc 0) σ'.mem := by
  have std := C.std
  light_facts std pre
  have hreadA : μ (x.aEA + x.base) = x.EA.getD x.base 0 := pre.encA.getD (by omega) 0
  have hreadB : μ (x.aEB + x.base) = x.EB.getD x.base 0 := pre.encB.getD (by omega) 0
  obtain ⟨hlow, hhigh⟩ := abs_le.mp ((pre.abs_getD_mul_le x.base).trans
    (by simpa using pre.word : x.A * x.B ≤ lim.word))
  simp only [List.getD_eq_getElem?_getD] at hlow hhigh
  unfold prunedBody prunedTime
  -- if n = 0
  refine Ends.iteLast (fun _ => ?_) (fun hne => absurd (by simp) hne)
  -- pw := mem[ea] * mem[eb]
  light_set (x.EA.getD x.base 0 * x.EB.getD x.base 0) using hreadA, hreadB
  -- fill(out, len, pw)
  light_call (C.fill x.out x.codes.length (x.EA.getD x.base 0 * x.EB.getD x.base 0) μ
    (by omega) (by omega) _ (by omega)) with r μ₁ ⟨hvalues, hrest⟩
  exact ⟨by simpa [prunedList] using hvalues, by light_keep⟩

/-! ## One round of the loop -/

/-- The state in the loop over the ten terms: t is the term; res, pos, npos and nch are what the
locals RES, POS, NPOS and NCH hold. -/
abbrev roundState (n : ℕ) (x : PrunedArgs) (t : ℕ) (res pos npos nch : ℤ) (μ' : ℕ → ℤ) : State :=
  ⟨frame (x.vals (n + 1) ++ [((10 ^ n : ℕ) : ℤ), res, (x.sp + 11 : ℕ),
    (x.sp + 11 + x.codes.length : ℕ), (x.sp + 11 + 2 * x.codes.length : ℕ),
    (x.sp + 11 + 3 * x.codes.length : ℕ), segStart n x.codes 9, (sliceList n 9 x.codes).length, t,
    pos, npos, nch]), μ'⟩

/-- The invariant of the loop, before round t. -/
def RoundInv (n : ℕ) (x : PrunedArgs) (μ : ℕ → ℤ) (t : ℕ) (σ : State) : Prop :=
  ∃ (res pos npos nch : ℤ) (μ' : ℕ → ℤ),
    σ = roundState n x t res pos npos nch μ' ∧ PrunedInv n x μ μ' t

/-- Step (2), first half: the slice at the output variable of the term t begins at
segStart n codes t and is the first list of the round. -/
theorem prunedSlice_ends (std : Std lim) (pre : PrunedPre lim μ (n + 1) x)
    (inv : PrunedInv n x μ μ' t) (ht : t < 10) (res pos npos nch : ℤ) :
    Ends lim P d prunedSlice (roundState n x t res pos npos nch μ') 18
      (· = roundState n x t res (segStart n x.codes t) (firstList n t x.codes).length nch
        μ') := by
  light_facts std (pre.round ht)
  have hstart := pre.sizes.start_le t (by omega)
  have hread := inv.bounds t (by omega)
  unfold prunedSlice
  -- pos := mem[sp + λ]
  light_set (segStart n x.codes t : ℕ) using hread
  -- if λ < 9
  refine Ends.iteLast (fun h9 => ?_) (fun h9 => ?_)
  · replace h9 : t < 9 := by simpa using h9
    have hnext := inv.bounds (t + 1) (by omega)
    have hlen := pre.sizes.slice_le t ht
    rw [segStart_succ] at hnext
    have haddr : ((x.sp : ℤ) + t + 1).toNat = x.sp + (t + 1) := by omega
    -- npos := mem[sp + λ + 1] - pos
    light_set ((firstList n t x.codes).length : ℕ) using haddr, hnext, firstList, h9
    rfl
  · replace h9 : ¬ t < 9 := by simpa using h9
    -- npos := 0
    light_set ((firstList n t x.codes).length : ℕ) using firstList, h9
    rfl

/-- Steps (3) and (4) for a term t whose list is not empty: the recursive call and the two calls of
pick lead to the invariant of the loop (`RoundInv`) before round t + 1. -/
theorem prunedChild_ends (C : PrunedCtx lim P h) (ih : PrunedIH lim P h n)
    (hd : d + (n + 1 + 1) ≤ lim.depth) (pre : PrunedPre lim μ (n + 1) x)
    (inv : PrunedInv n x μ μ' t) (ht : t < 10) {μ₁ : ℕ → ℤ} (m : Merged n x t μ' μ₁) (res : ℤ) :
    Ends lim P d prunedChild
      (roundState n x t res (segStart n x.codes t) (firstList n t x.codes).length
        (childList n t x.codes).length μ₁)
      (childTime h (prunedTime h n) n t x.codes)
      fun σ' => ∃ (res' : ℤ) (μ₄ : ℕ → ℤ),
        σ' = roundState n x t res' (segStart n x.codes t) (firstList n t x.codes).length
          (childList n t x.codes).length μ₄ ∧
        PrunedInv n x μ μ₄ (t + 1) := by
  have std := C.std
  light_facts std pre (pre.round ht)
  have hcast : (t : ℤ) * 10 ^ n = ((t * 10 ^ n : ℕ) : ℤ) := by push_cast; rfl
  have hsorted := pairwise_childList (n := n) pre.sorted t
  unfold prunedChild childTime
  -- res := pruned(n - 1, ea + λ * pw, eb + λ * pw, ch, nch, val, nxt, p10)
  light_call (ih (x.child n t) μ₁ (pre.child inv ht m) _ (by omega)) with r₂ μ₂ ⟨hvalues, hframe⟩
  rw [PrunedArgs.child, prunedList_eq_map x.EA x.EB n _ hsorted (lt_of_mem_childList pre.sorted t)]
    at hvalues
  dsimp only [PrunedArgs.child] at hframe
  have ret : Returned n x t μ₁ μ₂ := ⟨hvalues, by light_keep⟩
  -- res := pick(cod + pos, npos, ch, nch, val, out + pos, 0)
  light_call (C.pickSet _ μ₂ (ret.pickFirst pre inv ht m) _ (by omega))
    with r₃ μ₃ ⟨hvalues₃, hrest₃⟩
  dsimp only [PrunedArgs.pick] at hvalues₃ hrest₃
  rw [restrictList_map _ hsorted (pairwise_firstList pre.sorted) firstList_subset_childList]
    at hvalues₃
  have rst : Restricted n x t μ₂ μ₃ := ⟨hvalues₃, hrest₃⟩
  -- res := pick(cod + z0, nz0, ch, nch, val, out + z0, 1)
  refine Ends.callTo (C.pickAdd _ _ μ₃ (rst.pickLast pre inv ht m ret) (rst.acc pre inv ht m ret)
    (by simp) ?_ _ (by omega)) ?_
  · rw [PrunedArgs.pick, zipWith_add_pvSum x n t pre.sorted]
    exact pre.abs_pvSum_le (by omega)
  rintro r₄ μ₄ ⟨hvalues₄, hrest₄⟩
  rw [PrunedArgs.pick, zipWith_add_pvSum x n t pre.sorted] at hvalues₄
  exact ⟨r₄, μ₄, rfl, rst.next pre inv ht m ret hvalues₄ hrest₄⟩

/-- **One round of the loop**: steps (2), (3) and (4) for the term t. -/
theorem prunedRound_ends (C : PrunedCtx lim P h) (ih : PrunedIH lim P h n)
    (hd : d + (n + 1 + 1) ≤ lim.depth) (pre : PrunedPre lim μ (n + 1) x) (ht : t < 10)
    {σ : State} (hσ : RoundInv n x μ t σ) :
    Ends lim P d prunedRound σ (roundTime h (prunedTime h n) n t x.codes)
      (RoundInv n x μ (t + 1)) := by
  obtain ⟨res, pos, npos, nch, μ', rfl, inv⟩ := hσ
  have std := C.std
  light_facts std (pre.round ht)
  unfold prunedRound roundTime
  -- the slice at the output variable of λ
  light_piece (prunedSlice_ends C.std pre inv ht res pos npos nch) with _ rfl
  -- nch := union(cod + pos, npos, cod + z0, nz0, ch)
  light_call (C.union (x.sp + 11 + segStart n x.codes t)
    (x.sp + 11 + segStart n x.codes 9) (x.sp + 11 + x.codes.length) _ _ μ' (inv.first ht)
    (inv.segs 9 (by omega)) (by omega) (by omega) (by omega) _ (by omega))
    with _ μ₁ ⟨rfl, hchild, hrest⟩
  rw [← childList_eq_mergeUnion n x.codes ht] at hchild ⊢
  have m : Merged n x t μ' μ₁ := ⟨hchild, hrest⟩
  -- if 0 < nch
  refine Ends.iteThen (fun hpos => ?_) (fun hzero => ?_)
  · have hne : childList n t x.codes ≠ [] := by
      rintro hnil
      simp [hnil] at hpos
    rw [if_neg hne]
    -- steps (3) and (4)
    light_piece (prunedChild_ends C ih hd pre inv ht m res) with _ ⟨res', μ₄, rfl, inv'⟩
    -- λ := λ + 1
    light_set (t + 1 : ℕ)
    exact ⟨_, _, _, _, μ₄, rfl, inv'⟩
  · have hnil : childList n t x.codes = [] := by
      simpa using hzero
    -- skip; λ := λ + 1
    refine Ends.next 0 (Ends.skip ?_)
    light_set (t + 1 : ℕ)
    exact ⟨_, _, _, _, μ₁, rfl, inv.next_of_nil pre ht m hnil⟩

/-! ## The case n ≥ 1 -/

/-- The running time of the loop over the ten terms. -/
def loopTime (h n : ℕ) (codes : List ℕ) : ℕ :=
  ∑ t ∈ Finset.range 10, ((v LAM <' k 10).cost + 1 + roundTime h (prunedTime h n) n t codes)
    + ((v LAM <' k 10).cost + 1)

/-- The loop, segBounds, fill and 66 more steps are the time of the call. -/
theorem loopTime_add_le (h n : ℕ) (codes : List ℕ) :
    loopTime h n codes + 66 + h * (codes.length + 11) + h * ((sliceList n 9 codes).length + 1)
      ≤ prunedTime h (n + 1) codes := by
  rw [prunedTime, List.sum_map_range, loopTime]
  simp only [Cond.cost, Expr.cost, Nat.reduceAdd]
  omega

/-- Before the loop: afterwards the invariant of the loop (`RoundInv`) holds for t = 0. -/
theorem prunedSetup_ends (C : PrunedCtx lim P h) (hd : d + (n + 1 + 1) ≤ lim.depth)
    (pre : PrunedPre lim μ (n + 1) x) :
    Ends lim P d prunedSetup ⟨frame (x.vals (n + 1)), μ⟩
      (50 + h * (x.codes.length + 11) + h * ((sliceList n 9 x.codes).length + 1))
      (RoundInv n x μ 0) := by
  have std := C.std
  light_facts std pre (pre.round (t := 0) (by omega))
  have hread : μ (x.p10 + n) = (10 : ℤ) ^ n := by
    simpa [powList] using pre.powers n (by simp [powList]; omega)
  have hpw : (10 : ℤ) ^ n ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 10) (by omega : n ≤ n + 2))
      pre.pow
  have hpw0 : (0 : ℤ) ≤ 10 ^ n := by positivity
  have haddr : ((x.sp : ℤ) + 9).toNat = x.sp + 9 := by omega
  unfold prunedSetup
  -- pw := mem[p10 + (n - 1)]
  light_set (10 ^ n : ℕ) using hread
  -- res := segBounds(l, len, pw, sp)
  light_call (C.segBounds n x.l x.sp x.codes μ pre.list pre.sorted pre.lt (by omega)
    (by omega) pre.pow _ (by omega)) with r μa ⟨hbounds, hsegs, hresta⟩
  -- cod := sp + 11; ch := cod + len; val := ch + len; nxt := val + len
  light_set (x.sp + 11 : ℕ)
  light_set (x.sp + 11 + x.codes.length : ℕ)
  light_set (x.sp + 11 + 2 * x.codes.length : ℕ)
  light_set (x.sp + 11 + 3 * x.codes.length : ℕ)
  -- z0 := mem[sp + 9]; nz0 := len - z0
  light_set (segStart n x.codes 9 : ℕ) using haddr, hbounds 9 (by omega)
  light_set ((sliceList n 9 x.codes).length : ℕ)
  -- res := fill(out + z0, nz0, 0)
  light_call (C.fill (x.out + segStart n x.codes 9) (sliceList n 9 x.codes).length 0 μa
    (by omega) (by omega) _ (by omega)) with r' μb ⟨hzero, hrestb⟩
  -- λ := 0
  light_set (0 : ℕ)
  exact ⟨r', 0, 0, 0, μb, by rw [roundState, ← frame_append_zeros _ 3]; rfl,
    PrunedInv.start pre hbounds hsegs hresta hzero hrestb⟩

/-- **The case n + 1**: the frame is set up, and the loop runs through the ten terms. -/
theorem prunedBody_ends_succ (C : PrunedCtx lim P h) (ih : PrunedIH lim P h n)
    (hd : d + (n + 1 + 1) ≤ lim.depth) (pre : PrunedPre lim μ (n + 1) x) :
    Ends lim P d prunedBody ⟨frame (x.vals (n + 1)), μ⟩ (prunedTime h (n + 1) x.codes)
      fun σ' => PrunedPost (n + 1) x μ (σ'.loc 0) σ'.mem := by
  have h100 := C.std.const_le
  have hT := loopTime_add_le h n x.codes
  unfold prunedBody
  -- if n = 0
  refine Ends.iteLast (fun h0 => absurd h0 (by simp; omega)) (fun _ => ?_)
  -- the frame
  refine Ends.next _ ((prunedSetup_ends C hd pre).mono le_rfl fun σ hσ => ?_)
  -- while λ < 10
  refine (Ends.while (RoundInv n x μ) 10 (fun t => roundTime h (prunedTime h n) n t x.codes) hσ
    ?round ?done).mono ?time fun _ hq => hq
  case round =>
    intro t σ ht hσ
    obtain ⟨res, pos, npos, nch, μ', rfl, -⟩ := id hσ
    exact ⟨by light_side, by light_side, prunedRound_ends C ih hd pre ht hσ⟩
  case done =>
    rintro _ ⟨res, pos, npos, nch, μ', rfl, inv⟩
    exact ⟨by light_side, by light_side, inv.result pre.sorted, inv.frame⟩
  case time =>
    change loopTime h n x.codes ≤ _
    light_time

/-! ## The recursion -/

/-- **The pruned recursion meets its entry**, with the constant 50 h + 2000, where h is a common
constant of the four helpers. -/
theorem PrunedCtx.entry (C : PrunedCtx lim P h) : PrunedSpec lim P (50 * h + 2000) := by
  have key : ∀ n, PrunedIH lim P h n := by
    intro n
    induction n with
    | zero => exact fun x μ pre d hd => .of_body C.body (prunedBody_ends_zero C hd pre)
    | succ n ih => exact fun x μ pre d hd => .of_body C.body (prunedBody_ends_succ C ih hd pre)
  exact fun n x μ pre d hd => (key n x μ pre d hd).mono_time (prunedTime_le h n pre.sorted pre.lt)

end Light.Sec2

end
end

section

/-!
# Restricting an array on a set of codes to a subset (step (4) of Pruned, Section 2.4.2)

pick walks once through an increasing list of codes (big), which has a value for each of its codes,
and through an increasing list of some of these codes (small).  It writes the values of the codes of
the second list, or adds them to what is there.

* The lists.  `PickInv` says where the walk stands.  If the two heads agree, the value is taken and
  both lists advance (`PickInv.hit`); if not, the head of the large list is skipped
  (`PickInv.miss`).
* The memory.  `PickMem` says which cells of the destination are finished; `PickMem.write` finishes
  one more.
* The program.  `pickTake_ends` treats the round in which a value is taken, `pickBody_ends` the
  loop, for both modes.  `pickSet_entry` and `pickAdd_entry` are the results for the callers: a call
  of procedure `pPick` does what `PickSetSpec` (writing) or `PickAddSpec` (adding) says, in at most
  `cPick` steps for each entry of the two lists.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-! ## The program -/

namespace PickLocal

/-- The small list. -/
abbrev PSUB : ℕ := 0
/-- The length of the small list. -/
abbrev NSUB : ℕ := 1
/-- The large list. -/
abbrev PU : ℕ := 2
/-- The values of the codes of the large list. -/
abbrev PVAL : ℕ := 4
/-- The destination. -/
abbrev PDST : ℕ := 5
/-- The mode: 0 for writing, otherwise adding. -/
abbrev ADD : ℕ := 6
/-- The position i in the small list. -/
abbrev CI : ℕ := 7
/-- The position j in the large list. -/
abbrev CJ : ℕ := 8

end PickLocal

open PickLocal

/-- The two heads agree: the value is written or added, and both lists advance. -/
def pickTake : Stmt :=
  .ite (v ADD =' k 0)
    (.store (v PDST +' v CI) (M (v PVAL +' v CJ)))
    (.store (v PDST +' v CI) (M (v PDST +' v CI) +' M (v PVAL +' v CJ))) ;;
  .set CI (v CI +' k 1) ;;
  .set CJ (v CJ +' k 1)

/-- pick(pSub, nSub, pU, nU, pVal, pDst, add).  The length nU of the large list, local 3, is not
read: the large list cannot end before the small one. -/
def pickBody : Stmt :=
  .set CI (k 0) ;;
  .set CJ (k 0) ;;
  .while (v CI <' v NSUB) (
    .ite (M (v PU +' v CJ) =' M (v PSUB +' v CI)) pickTake (.set CJ (v CJ +' k 1)))

/-- The constant of the running time. -/
def cPick : ℕ := 40

/-! ## The lists -/

section Lists

variable {big small : List ℕ} {vals : List ℤ} {i j : ℕ}

/-- The state of the walk: position i in the small list, position j in the large one. -/
structure PickInv (big : List ℕ) (vals : List ℤ) (small : List ℕ) (i j : ℕ) : Prop where
  i_le : i ≤ small.length
  j_le : j ≤ big.length
  sub : ∀ x ∈ small.drop i, x ∈ big.drop j
  eq : Spec.restrictList (big.drop j) (vals.drop j) (small.drop i)
    = (Spec.restrictList big vals small).drop i

/-- Before the walk. -/
theorem PickInv.zero (h : ∀ x ∈ small, x ∈ big) : PickInv big vals small 0 0 :=
  ⟨Nat.zero_le _, Nat.zero_le _, by simpa using h, by simp⟩

/-- As long as the small list is not exhausted, neither is the large one. -/
theorem PickInv.lt (h : PickInv big vals small i j) (hi : i < small.length) : j < big.length := by
  have hmem := h.sub small[i] (by rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self)
  by_contra hj
  rw [List.drop_eq_nil_of_le (by omega)] at hmem
  simp at hmem

/-- The two heads agree: the value is taken. -/
theorem PickInv.hit (h : PickInv big vals small i j) (hlen : vals.length = big.length)
    (hs : small.Pairwise (· < ·)) (hi : i < small.length) (hj : j < big.length)
    (hb : big[j] = small[i]) :
    PickInv big vals small (i + 1) (j + 1) ∧ i < (Spec.restrictList big vals small).length ∧
      (Spec.restrictList big vals small).getD i 0 = vals.getD j 0 := by
  have hjv : j < vals.length := by omega
  have hsmall := List.drop_eq_getElem_cons hi
  have hbig := List.drop_eq_getElem_cons hj
  have heq := h.eq
  rw [hsmall, hbig, List.drop_eq_getElem_cons hjv, Spec.restrictList, if_pos hb] at heq
  have hip : i < (Spec.restrictList big vals small).length := by
    by_contra hc
    rw [List.drop_eq_nil_of_le (show (Spec.restrictList big vals small).length ≤ i by omega)]
      at heq
    simp at heq
  rw [List.drop_eq_getElem_cons hip] at heq
  obtain ⟨hhead, htail⟩ := List.cons.inj heq
  refine ⟨⟨hi, hj, fun x hx => ?_, htail⟩, hip, ?_⟩
  · -- A later number of the small list is larger than the common head.
    have hx' : x ∈ big.drop j := h.sub x (by rw [hsmall]; exact List.mem_cons_of_mem _ hx)
    have hsorted : (small.drop i).Pairwise (· < ·) := hs.sublist (List.drop_sublist _ _)
    rw [hsmall] at hsorted
    have hlt := (List.pairwise_cons.1 hsorted).1 x hx
    rw [hbig] at hx'
    exact (List.mem_cons.1 hx').resolve_left (by omega)
  · rw [List.getD_eq_getElem _ _ hip, List.getD_eq_getElem _ _ hjv, hhead]

/-- The two heads differ: the head of the large list is skipped. -/
theorem PickInv.miss (h : PickInv big vals small i j) (hlen : vals.length = big.length)
    (hbs : big.Pairwise (· < ·)) (hs : small.Pairwise (· < ·)) (hi : i < small.length)
    (hj : j < big.length) (hb : big[j] ≠ small[i]) : PickInv big vals small i (j + 1) := by
  have hjv : j < vals.length := by omega
  have hsmall := List.drop_eq_getElem_cons hi
  have hbig := List.drop_eq_getElem_cons hj
  have heq := h.eq
  rw [hsmall, hbig, List.drop_eq_getElem_cons hjv, Spec.restrictList, if_neg hb, ← hsmall] at heq
  have hbsorted : (big.drop j).Pairwise (· < ·) := hbs.sublist (List.drop_sublist _ _)
  have hssorted : (small.drop i).Pairwise (· < ·) := hs.sublist (List.drop_sublist _ _)
  rw [hbig] at hbsorted
  rw [hsmall] at hssorted
  -- The head of the small list comes later in the large list, so it is larger than the head there.
  have hhead : small[i] ∈ big.drop (j + 1) := by
    have hmem := h.sub small[i] (by rw [hsmall]; exact List.mem_cons_self)
    rw [hbig] at hmem
    exact (List.mem_cons.1 hmem).resolve_left fun hx => hb hx.symm
  have hlt : big[j] < small[i] := (List.pairwise_cons.1 hbsorted).1 _ hhead
  refine ⟨h.i_le, hj, fun x hx => ?_, heq⟩
  have hx' := h.sub x hx
  rw [hbig] at hx'
  refine (List.mem_cons.1 hx').resolve_left fun hxb => ?_
  rw [hsmall] at hx
  rcases List.mem_cons.1 hx with hxs | hxs
  · omega
  · have := (List.pairwise_cons.1 hssorted).1 x hxs
    omega

/-- pick gives at most one value for each number of the small list. -/
theorem length_restrictList_le : ∀ (big : List ℕ) (vals : List ℤ) (small : List ℕ),
    (Spec.restrictList big vals small).length ≤ small.length
  | [], _, _ => by simp [Spec.restrictList]
  | _ :: _, [], _ => by simp [Spec.restrictList]
  | _ :: _, _ :: _, [] => by simp [Spec.restrictList]
  | b :: bs, a :: as, s :: ss => by
    rw [Spec.restrictList]
    split_ifs
    · have := length_restrictList_le bs as ss
      simp only [List.length_cons]
      omega
    · exact length_restrictList_le bs as (s :: ss)

end Lists

/-! ## The memory -/

variable {lim : Limits} {P : Program} {d pDst add i j n : ℕ} {res : List ℤ} {μ μ' : ℕ → ℤ}
  {x : PickArgs}

/-- What cell i of the destination holds in the end: entry i of the list res, added to what the cell
held if add is not 0. -/
def pickTarget (add : ℕ) (μ : ℕ → ℤ) (pDst : ℕ) (res : List ℤ) (i : ℕ) : ℤ :=
  (if add = 0 then 0 else μ (pDst + i)) + res.getD i 0

/-- The first i of the n cells of the destination are finished, and nothing else has changed. -/
structure PickMem (add : ℕ) (μ μ' : ℕ → ℤ) (pDst n : ℕ) (res : List ℤ) (i : ℕ) : Prop where
  done : ∀ i' < i, μ' (pDst + i') = pickTarget add μ pDst res i'
  todo : ∀ i', i ≤ i' → μ' (pDst + i') = μ (pDst + i')
  rest : SameOutside μ μ' pDst n

/-- One more cell is finished. -/
theorem PickMem.write (h : PickMem add μ μ' pDst n res i) (hi : i < n) :
    PickMem add μ (Function.update μ' (pDst + i) (pickTarget add μ pDst res i)) pDst n res
      (i + 1) := by
  refine ⟨fun i' hi' => ?_, fun i' hi' => ?_, h.rest.update ⟨by omega, by omega⟩ _⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | rfl
    · rw [Function.update_of_ne (by omega)]
      exact h.done i' hlt
    · exact Function.update_self _ _ _
  · rw [Function.update_of_ne (by omega)]
    exact h.todo i' (by omega)

/-- The small list lies above the destination, so it can be read at any time. -/
theorem PickPre.readSub (pl : PickPre lim μ x)
    (mem : PickMem add μ μ' x.pDst x.small.length res i) (hi : i < x.small.length) :
    μ' (x.pSub + i) = (x.small[i] : ℕ) := by
  have := pl.dst_sub
  exact (mem.rest _ (Or.inr (by omega))).trans (pl.small.getElem hi)

/-- The large list lies above the destination, so it can be read at any time. -/
theorem PickPre.readBig (pl : PickPre lim μ x)
    (mem : PickMem add μ μ' x.pDst x.small.length res i) (hj : j < x.big.length) :
    μ' (x.pU + j) = (x.big[j] : ℕ) := by
  have := pl.dst_big
  exact (mem.rest _ (Or.inr (by omega))).trans (pl.big.getElem hj)

/-- The values lie above the destination, so they can be read at any time. -/
theorem PickPre.readVal (pl : PickPre lim μ x)
    (mem : PickMem add μ μ' x.pDst x.small.length res i) (hj : j < x.big.length) :
    μ' (x.pVal + j) = x.values.getD j 0 := by
  have := pl.dst_val
  have hjv : j < x.values.length := pl.len ▸ hj
  rw [mem.rest _ (Or.inr (by omega)), pl.values j hjv, List.getD_eq_getElem _ _ hjv]

/-! ## The walk -/

/-- The state of the loop. -/
abbrev pickState (x : PickArgs) (add i j : ℕ) (μ' : ℕ → ℤ) : State :=
  ⟨frame (x.vals add ++ [(i : ℤ), (j : ℤ)]), μ'⟩

/-- The invariant of the loop. -/
def PickLoop (x : PickArgs) (add : ℕ) (μ : ℕ → ℤ) (σ : State) : Prop :=
  ∃ (i j : ℕ) (μ' : ℕ → ℤ), σ = pickState x add i j μ' ∧
    PickInv x.big x.values x.small i j ∧
    PickMem add μ μ' x.pDst x.small.length (Spec.restrictList x.big x.values x.small) i

/-- What is left of the large list. -/
def pickRest (big : List ℕ) (σ : State) : ℕ := big.length - (σ.loc CJ).toNat

/-- What a round that starts in σ achieves: the invariant holds again, and less is left. -/
def PickNext (x : PickArgs) (add : ℕ) (μ : ℕ → ℤ) (σ σ' : State) : Prop :=
  PickLoop x add μ σ' ∧ pickRest x.big σ' < pickRest x.big σ

/-- The sums that are formed in the mode that adds fit in a word. -/
def PickFits (lim : Limits) (add : ℕ) (μ : ℕ → ℤ) (pDst : ℕ) (res : List ℤ) : Prop :=
  add ≠ 0 → ∀ i < res.length, |μ (pDst + i) + res.getD i 0| ≤ lim.word

/-- The round in which the two heads agree. -/
theorem pickTake_ends (std : Std lim) (pl : PickPre lim μ x)
    (hfits : PickFits lim add μ x.pDst (Spec.restrictList x.big x.values x.small))
    (inv : PickInv x.big x.values x.small i j)
    (mem : PickMem add μ μ' x.pDst x.small.length (Spec.restrictList x.big x.values x.small) i)
    (hi : i < x.small.length) (hb : x.big[j]'(inv.lt hi) = x.small[i]) :
    Ends lim P d pickTake (pickState x add i j μ') 25
      (PickNext x add μ
        (pickState x add i j μ')) := by
  light_facts std pl
  have hj := inv.lt hi
  have hreadV := pl.readVal mem hj
  have hreadD : μ' (x.pDst + i) = μ (x.pDst + i) := mem.todo i le_rfl
  obtain ⟨inv', hip, hval⟩ := inv.hit pl.len pl.small_sorted hi hj hb
  -- i := i + 1; j := j + 1
  have htail : Ends lim P d (.set CI (v CI +' k 1) ;; .set CJ (v CJ +' k 1))
      (pickState x add i j (Function.update μ' (x.pDst + i)
        (pickTarget add μ x.pDst (Spec.restrictList x.big x.values x.small) i))) 8
      (PickNext x add μ
        (pickState x add i j μ')) := by
    refine Ends.setToThen (i + 1 : ℕ) ?_
    refine Ends.setTo (j + 1 : ℕ) ?_
    exact ⟨⟨i + 1, j + 1, _, rfl, inv', mem.write hi⟩, by simp [pickRest]; omega⟩
  unfold pickTake
  -- if add = 0
  refine Ends.iteThen (fun h0 => ?_) (fun h0 => ?_)
  · replace h0 : add = 0 := by simpa using h0
    rw [pickTarget, if_pos h0, zero_add, hval] at htail
    -- dst[i] := val[j]
    light_store (x.pDst + i) (x.values.getD j 0) using hreadV
    exact htail.mono (by light_time) fun _ h => h
  · replace h0 : add ≠ 0 := by simpa using h0
    obtain ⟨hlow, hhigh⟩ := abs_le.mp (hfits h0 i hip)
    rw [pickTarget, if_neg h0, hval] at htail
    simp only [hval, List.getD_eq_getElem?_getD] at hlow hhigh
    -- dst[i] := dst[i] + val[j]
    light_store (x.pDst + i) (μ (x.pDst + i) + x.values.getD j 0) using hreadV, hreadD
    exact htail.mono (by light_time) fun _ h => h

/-- **The walk**, for both modes. -/
theorem pickBody_ends (std : Std lim) (pl : PickPre lim μ x)
    (add : ℕ) (hfits : PickFits lim add μ x.pDst (Spec.restrictList x.big x.values x.small)) :
    Ends lim P d pickBody ⟨frame (x.vals add), μ⟩
      (39 * x.big.length + 8) fun σ' =>
        (∀ i < x.small.length, σ'.mem (x.pDst + i)
          = pickTarget add μ x.pDst (Spec.restrictList x.big x.values x.small) i) ∧
        SameOutside μ σ'.mem x.pDst x.small.length := by
  light_facts std pl
  unfold pickBody
  -- i := 0; j := 0
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  -- while i < nSub
  refine Ends.whileVariant (PickLoop x add μ) (pickRest x.big) 35
    ?start (fun _ _ => ⟨trivial, trivial⟩) ?round ?done (by simp [pickRest]; omega)
  case start =>
    exact ⟨0, 0, μ, rfl, PickInv.zero pl.sub, fun _ h => absurd h (by omega), fun _ _ => rfl,
      .refl⟩
  case round =>
    rintro _ ⟨i, j, μ', rfl, inv, mem⟩ hi
    replace hi : i < x.small.length := by simpa using hi
    have hj := inv.lt hi
    have hreadS := pl.readSub mem hi
    have hreadU := pl.readBig mem hj
    -- if big[j] = small[i]
    refine Ends.iteLast (fun hb => ?_) (fun hb => ?_) (by light_side)
    · exact pickTake_ends std pl hfits inv mem hi (by simpa [hreadS, hreadU] using hb)
    · replace hb : x.big[j] ≠ x.small[i] := by simpa [hreadS, hreadU] using hb
      -- j := j + 1
      light_set (j + 1 : ℕ)
      exact ⟨⟨i, j + 1, μ', rfl,
        inv.miss pl.len pl.big_sorted pl.small_sorted hi hj hb, mem⟩, by simp [pickRest]; omega⟩
  case done =>
    rintro _ ⟨i, j, μ', rfl, inv, mem⟩ hi
    replace hi : ¬ i < x.small.length := by simpa using hi
    exact ⟨fun i' hi' => mem.done i' (by omega), mem.rest⟩

/-! ## The two results for the callers -/

/-- **pick, writing**: a call with add = 0 writes the values of the codes of the small list to pDst
and changes no other cell, in at most cPick (small.length + big.length + 1) steps. -/
theorem pickSet_entry (std : Std lim) (hP : P[pPick]? = some pickBody) {c : ℕ} (hc : cPick ≤ c) :
    PickSetSpec lim P c := by
  intro x μ pl d _
  refine .mono_const (.of_body hP
    ((pickBody_ends std pl 0 fun h => absurd rfl h).mono (by unfold cPick; omega) ?_)) hc
  rintro σ' ⟨hcells, hrest⟩
  refine ⟨fun i hi => ?_, hrest⟩
  rw [hcells i (lt_of_lt_of_le hi (length_restrictList_le _ _ _)), pickTarget, if_pos rfl, zero_add,
    List.getD_eq_getElem _ _ hi]

/-- **pick, adding**: a call with add = 1 adds the values of the codes of the small list to the
cells from pDst on and changes no other cell, in at most cPick (small.length + big.length + 1)
steps. -/
theorem pickAdd_entry (std : Std lim) (hP : P[pPick]? = some pickBody) {c : ℕ} (hc : cPick ≤ c) :
    PickAddSpec lim P c := by
  intro x acc μ pl hacc hlen hword d _
  have hle := length_restrictList_le x.big x.values x.small
  refine .mono_const (.of_body hP
    ((pickBody_ends std pl 1 fun _ i hi => ?_).mono (by unfold cPick; omega) ?_)) hc
  · have hia : i < acc.length := by omega
    have hsum := hword _ (List.getElem_mem (l := List.zipWith (· + ·) acc _) (n := i)
      (by simp; omega))
    rwa [List.getElem_zipWith, ← hacc i hia, ← List.getD_eq_getElem _ 0 hi] at hsum
  · rintro σ' ⟨hcells, hrest⟩
    refine ⟨fun i hi => ?_, hrest⟩
    have hi' : i < acc.length ∧ i < (Spec.restrictList x.big x.values x.small).length := by
      simpa using hi
    rw [hcells i (by omega), pickTarget, if_neg (by omega), List.getElem_zipWith, hacc i hi'.1,
      List.getD_eq_getElem _ _ hi'.2]

end Light.Sec2

end
end

section

/-!
# Cutting an increasing list of codes into its ten slices (step (2) of Pruned, Section 2.4.2)

segBounds goes once through an increasing list of codes of n + 1 digits.  The codes with first digit
z are consecutive; it notes where they start, and writes every code without its first digit.

* The list.  `SegInv` says where the pass stands: i codes are copied, z is the current first digit,
  and lo = z 10^n.  A code below lo + 10^n is copied (`SegInv.copy`); otherwise the pass goes on to
  the next first digit (`SegInv.advance`), and the position reached is the start of the next slice
  (`SegInv.segStart_succ`).
* The memory.  `SegMem` says what has been written, `SegMem.copy` and `SegMem.advance` what a round
  adds, and `SegMem.slices` that in the end the ten slices stand in the memory.
* The program.  `segCopy_ends` and `segAdvance_ends` treat the two kinds of rounds, and
  `segBounds_entry` the loop.  The result: a call takes at most `cSegBounds` steps for each code and
  each of the eleven bounds; afterwards the cells bnd to bnd + 10 hold the starts of the slices, the
  slice at z stands at bnd + 11 + segStart n codes z, and no other cell has changed.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-! ## The program -/

namespace SegLocal

/-- The list of the codes. -/
abbrev PL : ℕ := 0
/-- The length of the list. -/
abbrev LEN : ℕ := 1
/-- 10^n. -/
abbrev PW : ℕ := 2
/-- Where the bounds are written; the codes without first digits follow 11 cells later. -/
abbrev BND : ℕ := 3
/-- The position i in the list. -/
abbrev CI : ℕ := 4
/-- The first digit z. -/
abbrev CZ : ℕ := 5
/-- z 10^n. -/
abbrev LO : ℕ := 6
/-- (z + 1) 10^n. -/
abbrev HI : ℕ := 7

end SegLocal

open SegLocal

/-- The code at position i has first digit z: it is written without that digit. -/
def segCopy : Stmt :=
  .store (v BND +' k 11 +' v CI) (M (v PL +' v CI) -' v LO) ;; .set CI (v CI +' k 1)

/-- The next first digit: z := z + 1, the position reached is noted at bnd + z, and the two
thresholds move up. -/
def segAdvance : Stmt :=
  .set CZ (v CZ +' k 1) ;;
  .store (v BND +' v CZ) (v CI) ;;
  .set LO (v HI) ;;
  .set HI (v HI +' v PW)

/-- segBounds(l, len, pw, bnd). -/
def segBoundsBody : Stmt :=
  .set CI (k 0) ;;
  .set CZ (k 0) ;;
  .set LO (k 0) ;;
  .set HI (v PW) ;;
  .store (v BND) (k 0) ;;
  .while (v CZ <' k 10) (
    .ite (v CI <' v LEN)
      (.ite (M (v PL +' v CI) <' v HI) segCopy segAdvance)
      segAdvance)

/-- The constant of the running time: a call takes at most cSegBounds (codes.length + 11) steps. -/
def cSegBounds : ℕ := 32

/-! ## The list -/

/-- The number of codes below a, for a list in which the codes below a come first. -/
theorem length_takeWhile_lt_eq {l : List ℕ} {a i : ℕ} (hi : i ≤ l.length)
    (hbelow : ∀ i' < i, l.getD i' 0 < a) (habove : ∀ i', i ≤ i' → i' < l.length → a ≤ l.getD i' 0) :
    (l.takeWhile fun c => c < a).length = i := by
  have htake : ∀ x ∈ l.take i, (decide (x < a)) = true := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
    have ht' : t < i := by simp at ht; omega
    have hlt := hbelow t ht'
    rw [List.getD_eq_getElem _ _ (by omega)] at hlt
    simpa [List.getElem_take] using hlt
  have hdrop : (l.drop i).takeWhile (fun c => decide (c < a)) = [] := by
    rcases Nat.lt_or_ge i l.length with hlt | hge
    · have hle := habove i le_rfl hlt
      rw [List.getD_eq_getElem _ _ hlt] at hle
      rw [List.drop_eq_getElem_cons hlt, List.takeWhile_cons_of_neg (by simpa using hle)]
    · rw [List.drop_eq_nil_of_le hge]
      rfl
  rw [← List.take_append_drop i l, List.takeWhile_append_of_pos htake, hdrop, List.append_nil,
    List.length_take]
  omega

/-- The start of the slice at z is the number of codes below z 10^n. -/
theorem segStart_eq_length_takeWhile {n : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) (z : ℕ) :
    segStart n l z = (l.takeWhile fun c => c < z * 10 ^ n).length := by
  rw [← Spec.flatMap_sliceList_eq_takeWhile h z, List.length_flatMap, segStart]
  congr 1
  exact List.map_congr_left fun t _ => by simp

/-- The codes of the slice at z, in the list. -/
theorem getD_segStart_add {n : ℕ} {l : List ℕ} (h : l.Pairwise (· < ·)) (z t : ℕ)
    (ht : t < (Spec.sliceList n z l).length) :
    segStart n l z + t < l.length ∧
      l.getD (segStart n l z + t) 0 = z * 10 ^ n + (Spec.sliceList n z l).getD t 0 ∧
      (Spec.sliceList n z l).getD t 0 < 10 ^ n := by
  -- The codes below (z + 1) 10^n are those below z 10^n, followed by the slice at z.
  have hsplit := Spec.flatMap_sliceList_eq_takeWhile (n := n) h (z + 1)
  rw [List.range_succ, List.flatMap_append, Spec.flatMap_sliceList_eq_takeWhile h z] at hsplit
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hsplit
  have hstart := segStart_eq_length_takeWhile (n := n) h z
  have hprefix : (l.takeWhile fun c => c < (z + 1) * 10 ^ n) <+: l := List.takeWhile_prefix _
  have hpos : segStart n l z + t < (l.takeWhile fun c => c < (z + 1) * 10 ^ n).length := by
    rw [← hsplit, List.length_append, List.length_map, ← hstart]
    omega
  have hl : segStart n l z + t < l.length := hpos.trans_le hprefix.length_le
  have hmem : (Spec.sliceList n z l).getD t 0 ∈ Spec.sliceList n z l := by
    rw [List.getD_eq_getElem _ _ ht]
    exact List.getElem_mem ht
  refine ⟨hl, ?_, ((Spec.mem_sliceList h).1 hmem).1⟩
  rw [List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ ht, ← hprefix.getElem hpos]
  simp only [← hsplit]
  rw [List.getElem_append_right (by rw [← hstart]; omega)]
  simp [← hstart]

/-- A code between z pw and (z + 1) pw, without its first digit. -/
theorem mod_eq_sub_mul_of_lt {c z pw : ℕ} (hge : z * pw ≤ c) (hlt : c < (z + 1) * pw) :
    c % pw = c - z * pw := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hge
  rw [Nat.add_mul, Nat.one_mul] at hlt
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega), Nat.add_sub_cancel_left]

variable {n pw l bnd i z lo : ℕ} {codes : List ℕ} {μ μ' : ℕ → ℤ}

/-- Where the pass stands: the first i codes are below lo + pw, the others are at least
lo = z pw. -/
structure SegInv (pw : ℕ) (codes : List ℕ) (i z lo : ℕ) : Prop where
  i_le : i ≤ codes.length
  hz : z ≤ 10
  lo_eq : lo = z * pw
  below : ∀ i' < i, codes.getD i' 0 < lo + pw
  above : ∀ i', i ≤ i' → i' < codes.length → lo ≤ codes.getD i' 0

/-- The code at position i has first digit z. -/
theorem SegInv.copy (h : SegInv pw codes i z lo) (hi : i < codes.length)
    (hlt : codes.getD i 0 < lo + pw) : SegInv pw codes (i + 1) z lo := by
  refine ⟨hi, h.hz, h.lo_eq, fun i' hi' => ?_, fun i' h₁ h₂ => h.above i' (by omega) h₂⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt' | rfl
  · exact h.below i' hlt'
  · exact hlt

/-- No code that is left has first digit z. -/
theorem SegInv.advance (h : SegInv pw codes i z lo) (hz : z < 10)
    (hge : ∀ i', i ≤ i' → i' < codes.length → lo + pw ≤ codes.getD i' 0) :
    SegInv pw codes i (z + 1) (lo + pw) :=
  ⟨h.i_le, hz, by rw [h.lo_eq, Nat.succ_mul], fun i' hi' => by have := h.below i' hi'; omega, hge⟩

/-- Then the position reached is the start of the slice at z + 1. -/
theorem SegInv.segStart_succ (h : SegInv (10 ^ n) codes i z lo) (hsort : codes.Pairwise (· < ·))
    (hge : ∀ i', i ≤ i' → i' < codes.length → lo + 10 ^ n ≤ codes.getD i' 0) :
    segStart n codes (z + 1) = i := by
  rw [segStart_eq_length_takeWhile hsort, Nat.succ_mul, ← h.lo_eq]
  exact length_takeWhile_lt_eq h.i_le h.below hge

/-- The code at position i without its first digit. -/
theorem SegInv.mod_eq (h : SegInv pw codes i z lo) (hi : i < codes.length)
    (hlt : codes.getD i 0 < lo + pw) : codes.getD i 0 % pw + lo = codes.getD i 0 := by
  have hge := h.above i le_rfl hi
  rw [mod_eq_sub_mul_of_lt (z := z) (by rw [← h.lo_eq]; exact hge)
    (by rw [Nat.succ_mul, ← h.lo_eq]; exact hlt), ← h.lo_eq]
  omega

/-! ## The memory -/

/-- What has been written: the starts of the slices up to z, and the first i codes without their
first digits. -/
structure SegMem (n bnd : ℕ) (codes : List ℕ) (μ μ' : ℕ → ℤ) (i z : ℕ) : Prop where
  bounds : ∀ t ≤ z, μ' (bnd + t) = segStart n codes t
  copied : ∀ i' < i, μ' (bnd + 11 + i') = ((codes.getD i' 0 % 10 ^ n : ℕ) : ℤ)
  rest : SameOutside μ μ' bnd (11 + codes.length)

/-- One more code is copied. -/
theorem SegMem.copy (m : SegMem n bnd codes μ μ' i z) (hi : i < codes.length) (hz : z ≤ 10) :
    SegMem n bnd codes μ
      (Function.update μ' (bnd + 11 + i) ((codes.getD i 0 % 10 ^ n : ℕ) : ℤ)) (i + 1) z := by
  refine ⟨fun t ht => ?_, fun i' hi' => ?_, m.rest.update ⟨by omega, by omega⟩ _⟩
  · rw [Function.update_of_ne (by omega)]
    exact m.bounds t ht
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | rfl
    · rw [Function.update_of_ne (by omega)]
      exact m.copied i' hlt
    · exact Function.update_self _ _ _

/-- The start of the next slice is noted. -/
theorem SegMem.advance (m : SegMem n bnd codes μ μ' i z) (hz : z < 10)
    (hstart : segStart n codes (z + 1) = i) :
    SegMem n bnd codes μ (Function.update μ' (bnd + (z + 1)) (i : ℤ)) i (z + 1) := by
  refine ⟨fun t ht => ?_, fun i' hi' => ?_, m.rest.update ⟨by omega, by omega⟩ _⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le ht) with hlt | rfl
    · rw [Function.update_of_ne (by omega)]
      exact m.bounds t (by omega)
    · rw [Function.update_self, hstart]
  · rw [Function.update_of_ne (by omega)]
    exact m.copied i' hi'

/-- When all codes are copied, the slice at z stands at the start of that slice. -/
theorem SegMem.slices (m : SegMem n bnd codes μ μ' codes.length 10)
    (hsort : codes.Pairwise (· < ·)) (z : ℕ) :
    SegN μ' (bnd + 11 + segStart n codes z) (Spec.sliceList n z codes) := by
  intro t ht
  have ht' : t < (Spec.sliceList n z codes).length := by simpa using ht
  obtain ⟨hpos, hcode, hlt⟩ := getD_segStart_add hsort z t ht'
  have hcell := m.copied _ hpos
  rw [hcode, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt, ← Nat.add_assoc] at hcell
  rw [hcell, List.getElem_map, List.getD_eq_getElem _ _ ht']

/-! ## The pass -/

variable {lim : Limits} {P : Program} {d : ℕ}

/-- What segBounds assumes. -/
structure SegPre (lim : Limits) (n l bnd : ℕ) (codes : List ℕ) (μ : ℕ → ℤ) : Prop where
  list : SegN μ l codes
  sorted : codes.Pairwise (· < ·)
  lt : ∀ x ∈ codes, x < 10 ^ (n + 1)
  below : l + codes.length ≤ bnd
  room : bnd + (11 + codes.length) ≤ lim.space
  word : ((100 * 10 ^ n : ℕ) : ℤ) ≤ lim.word

/-- The state of the loop. -/
abbrev segState (n l bnd : ℕ) (codes : List ℕ) (i z lo : ℕ) (μ' : ℕ → ℤ) : State :=
  ⟨frame [l, codes.length, (10 ^ n : ℕ), bnd, i, z, lo, (lo + 10 ^ n : ℕ)], μ'⟩

/-- The invariant of the loop. -/
def SegLoop (n l bnd : ℕ) (codes : List ℕ) (μ : ℕ → ℤ) (σ : State) : Prop :=
  ∃ (i z lo : ℕ) (μ' : ℕ → ℤ), σ = segState n l bnd codes i z lo μ' ∧
    SegInv (10 ^ n) codes i z lo ∧ SegMem n bnd codes μ μ' i z

/-- The codes and the first digits that are left. -/
def segRest (codes : List ℕ) (σ : State) : ℕ :=
  (codes.length - (σ.loc CI).toNat) + (10 - (σ.loc CZ).toNat)

/-- What a round that starts in σ achieves: the invariant holds again, and less is left. -/
def SegNext (n l bnd : ℕ) (codes : List ℕ) (μ : ℕ → ℤ) (σ σ' : State) : Prop :=
  SegLoop n l bnd codes μ σ' ∧ segRest codes σ' < segRest codes σ

/-- The list lies below what is written, so it can be read at any time. -/
theorem SegPre.read (pre : SegPre lim n l bnd codes μ) (m : SegMem n bnd codes μ μ' i z)
    (hi : i < codes.length) : μ' (l + i) = (codes.getD i 0 : ℕ) := by
  have := pre.below
  exact (m.rest _ (Or.inl (by omega))).trans (pre.list.read hi)

/-- The list increases. -/
theorem SegPre.mono (pre : SegPre lim n l bnd codes μ) {i i' : ℕ} (h₁ : i ≤ i')
    (h₂ : i' < codes.length) : codes.getD i 0 ≤ codes.getD i' 0 := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ h₂]
  rcases Nat.eq_or_lt_of_le h₁ with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.1 pre.sorted i i' (by omega) h₂ hlt).le

/-- No code has first digit 10, so at z = 10 all codes are copied. -/
theorem SegPre.all_copied (pre : SegPre lim n l bnd codes μ)
    (inv : SegInv (10 ^ n) codes i 10 lo) : i = codes.length := by
  by_contra hne
  have hi : i < codes.length := lt_of_le_of_ne inv.i_le hne
  have hge := inv.above i le_rfl hi
  have hlt := pre.lt _ (List.getElem_mem hi)
  rw [List.getD_eq_getElem _ _ hi, inv.lo_eq] at hge
  rw [pow_succ'] at hlt
  omega

/-- lo = z 10^n is at most 10 · 10^n. -/
theorem SegInv.lo_le (h : SegInv pw codes i z lo) : lo ≤ 10 * pw :=
  h.lo_eq ▸ Nat.mul_le_mul_right _ h.hz

/-- The round in which a code is copied. -/
theorem segCopy_ends (std : Std lim) (pre : SegPre lim n l bnd codes μ)
    (inv : SegInv (10 ^ n) codes i z lo) (m : SegMem n bnd codes μ μ' i z) (hi : i < codes.length)
    (hlt : codes.getD i 0 < lo + 10 ^ n) :
    Ends lim P d segCopy (segState n l bnd codes i z lo μ') 16
      (SegNext n l bnd codes μ (segState n l bnd codes i z lo μ')) := by
  light_facts std pre
  have hread := pre.read m hi
  have hmod := inv.mod_eq hi hlt
  have hlo := inv.lo_le
  have hmodlt : codes.getD i 0 % 10 ^ n < 10 ^ n := Nat.mod_lt _ (by positivity)
  simp only [List.getD_eq_getElem?_getD] at hread hmod hmodlt
  unfold segCopy
  -- mem[bnd + 11 + i] := mem[l + i] - lo
  refine Ends.storeToThen (bnd + 11 + i) ((codes.getD i 0 % 10 ^ n : ℕ) : ℤ) ?_
    (by generalize 10 ^ n = pw at *; simp [Limits.Addr, abs_le, hread]; omega)
  -- i := i + 1
  light_set (i + 1 : ℕ)
  exact ⟨⟨i + 1, z, lo, _, rfl, inv.copy hi hlt, m.copy hi inv.hz⟩, by simp [segRest]; omega⟩

/-- The round in which the pass goes on to the next first digit. -/
theorem segAdvance_ends (std : Std lim) (pre : SegPre lim n l bnd codes μ)
    (inv : SegInv (10 ^ n) codes i z lo) (m : SegMem n bnd codes μ μ' i z) (hz : z < 10)
    (hge : ∀ i', i ≤ i' → i' < codes.length → lo + 10 ^ n ≤ codes.getD i' 0) :
    Ends lim P d segAdvance (segState n l bnd codes i z lo μ') 15
      (SegNext n l bnd codes μ (segState n l bnd codes i z lo μ')) := by
  light_facts std pre
  have hile := inv.i_le
  have hlo := inv.lo_le
  unfold segAdvance
  -- z := z + 1
  light_set (z + 1 : ℕ)
  -- mem[bnd + z] := i
  light_store (bnd + (z + 1)) i
  -- lo := hi
  light_set (lo + 10 ^ n : ℕ)
  -- hi := hi + pw
  refine Ends.setTo (lo + 10 ^ n + 10 ^ n : ℕ) ?_
    (by generalize 10 ^ n = pw at *; simp [abs_le]; omega)
  exact ⟨⟨i, z + 1, lo + 10 ^ n, _, rfl, inv.advance hz hge,
    m.advance hz (inv.segStart_succ pre.sorted hge)⟩, by simp [segRest]; omega⟩

/-- **segBounds**: a call takes at most cSegBounds (codes.length + 11) steps.  Afterwards the cells
bnd to bnd + 10 hold the starts of the ten slices and the end of the last one, the slice at z stands
at bnd + 11 + segStart n codes z, and no other cell has changed. -/
theorem segBounds_entry (std : Std lim) (hP : P[pSegBounds]? = some segBoundsBody) {c : ℕ}
    (hc : cSegBounds ≤ c) : SegBoundsSpec lim P c := by
  intro n l bnd codes μ hseg hsort hlt hlb hsp hword d _
  have pre : SegPre lim n l bnd codes μ :=
    ⟨hseg, hsort, hlt, hlb, hsp, by rwa [pow_add, mul_comm] at hword⟩
  light_facts std pre
  refine .mono_const (.of_body hP ?_) hc
  unfold segBoundsBody cSegBounds
  -- i := 0; z := 0; lo := 0; hi := pw
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  light_set (0 : ℕ)
  light_set (0 + 10 ^ n : ℕ)
  -- mem[bnd] := 0
  light_store bnd 0
  -- while z < 10
  refine Ends.whileVariant (SegLoop n l bnd codes μ) (segRest codes) 27 ?start
    (fun _ _ => ⟨trivial, by simp; omega⟩) ?round ?done (by simp [segRest]; omega)
  case start =>
    refine ⟨0, 0, 0, _, rfl, ⟨Nat.zero_le _, Nat.zero_le _, by simp, fun _ h => absurd h (by omega),
      fun _ _ _ => Nat.zero_le _⟩, fun t ht => ?_, fun _ h => absurd h (by omega),
      SameOutside.refl.update ⟨by omega, by omega⟩ _⟩
    obtain rfl : t = 0 := by omega
    simp [segStart]
  case round =>
    rintro _ ⟨i, z, lo, μ', rfl, inv, m⟩ hz
    replace hz : z < 10 := by simpa using hz
    -- if i < len
    refine Ends.iteLast (fun hmore => ?_) (fun hmore => ?_)
    · replace hmore : i < codes.length := by simpa using hmore
      have hread := pre.read m hmore
      -- if mem[l + i] < hi
      refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by light_side)
      · replace hc : ((codes.getD i 0 : ℕ) : ℤ) < (lo + 10 ^ n : ℕ) := by simpa [hread] using hc
        exact segCopy_ends std pre inv m hmore (by exact_mod_cast hc)
      · replace hc : ((lo + 10 ^ n : ℕ) : ℤ) ≤ (codes.getD i 0 : ℕ) := by simpa [hread] using hc
        replace hc : lo + 10 ^ n ≤ codes.getD i 0 := by exact_mod_cast hc
        exact (segAdvance_ends std pre inv m hz fun i' h₁ h₂ =>
          hc.trans (pre.mono h₁ h₂)).mono (by light_time) fun _ h => h
    · replace hmore : ¬ i < codes.length := by simpa using hmore
      exact (segAdvance_ends std pre inv m hz fun i' h₁ h₂ => absurd h₂ (by omega)).mono
        (by light_time) fun _ h => h
  case done =>
    rintro _ ⟨i, z, lo, μ', rfl, inv, m⟩ hz
    obtain rfl : z = 10 := le_antisymm inv.hz (by simpa using hz)
    obtain rfl : i = codes.length := pre.all_copied inv
    exact ⟨m.bounds, fun z _ => m.slices hsort z, m.rest⟩

end Light.Sec2

end
end

section

/-!
# The merge of two lists (Section 2.4.4: "a union of slices is a merge")

union(pa, na, pb, nb, pc) writes the merge of the list of na numbers at pa and the list of nb
numbers at pb to pc, a number that heads both lists being taken once, and returns its length.  The
program follows Spec.mergeUnion step by step.

union_entry shows that a call does this in at most 70 (na + nb + 1) steps and changes no cell
outside the output.  Both loops keep UnionInv.  What writing one number does to the data is
union_emit.  The three bodies are unionBoth_ends, unionLeft_ends and unionRight_ends, and
union_entry treats the two loops.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The program -/

namespace UnionLocal

/-- The first list, A in the comments of the proofs. -/
abbrev ListA : ℕ := 0
/-- The length na of the first list. -/
abbrev LenA : ℕ := 1
/-- The second list, B in the comments of the proofs. -/
abbrev ListB : ℕ := 2
/-- The length nb of the second list. -/
abbrev LenB : ℕ := 3
/-- Where the merge is written, C in the comments of the proofs. -/
abbrev Dest : ℕ := 4
/-- The number i of entries taken from the first list. -/
abbrev TakenA : ℕ := 5
/-- The number j of entries taken from the second list. -/
abbrev TakenB : ℕ := 6
/-- The number len of entries written. -/
abbrev Written : ℕ := 7
/-- The head a of what is left of the first list. -/
abbrev HeadA : ℕ := 8
/-- The head b of what is left of the second list. -/
abbrev HeadB : ℕ := 9

end UnionLocal

open UnionLocal

/-- Both lists have a head: the smaller one is written and its list advances; if they are equal, the
number is written once and both lists advance. -/
def unionBoth : Stmt :=
  .set HeadA (M (v ListA +' v TakenA)) ;;
  .set HeadB (M (v ListB +' v TakenB)) ;;
  .ite (v HeadA <' v HeadB) (
    .store (v Dest +' v Written) (v HeadA) ;; .set TakenA (v TakenA +' k 1) ;;
      .set Written (v Written +' k 1)) (
    .ite (v HeadB <' v HeadA) (
      .store (v Dest +' v Written) (v HeadB) ;; .set TakenB (v TakenB +' k 1) ;;
        .set Written (v Written +' k 1)) (
      .store (v Dest +' v Written) (v HeadA) ;; .set TakenA (v TakenA +' k 1) ;;
        .set TakenB (v TakenB +' k 1) ;; .set Written (v Written +' k 1)))

/-- The head of the first list is written. -/
def unionLeft : Stmt :=
  .store (v Dest +' v Written) (M (v ListA +' v TakenA)) ;; .set TakenA (v TakenA +' k 1) ;;
    .set Written (v Written +' k 1)

/-- The head of the second list is written. -/
def unionRight : Stmt :=
  .store (v Dest +' v Written) (M (v ListB +' v TakenB)) ;; .set TakenB (v TakenB +' k 1) ;;
    .set Written (v Written +' k 1)

/-- union(pa, na, pb, nb, pc); it returns len. -/
def unionBody : Stmt :=
  .while (v TakenA <' v LenA) (.ite (v TakenB <' v LenB) unionBoth unionLeft) ;;
  .while (v TakenB <' v LenB) unionRight ;;
  .set 0 (v Written)

/-! ## The invariant -/

/-- What union assumes: the two lists lie below the output, and the output fits in the memory. -/
structure UnionPre (lim : Limits) (μ : ℕ → ℤ) (pa pb pc : ℕ) (la lb : List ℕ) : Prop where
  listA : SegN μ pa la
  listB : SegN μ pb lb
  belowA : pa + la.length ≤ pc
  belowB : pb + lb.length ≤ pc
  room : pc + (la.length + lb.length) ≤ lim.space

/-- What both loops keep: i and j numbers of the two lists have been taken; the list done has been
written to pc; together with the merge of what is left it is the merge of the two lists; no cell
outside the output has changed. -/
structure UnionInv (μ μ' : ℕ → ℤ) (pc : ℕ) (la lb : List ℕ) (i j : ℕ) (done : List ℕ) : Prop where
  hi : i ≤ la.length
  hj : j ≤ lb.length
  len_le : done.length ≤ i + j
  merged : done ++ Spec.mergeUnion (la.drop i) (lb.drop j) = Spec.mergeUnion la lb
  written : SegN μ' pc done
  rest : SameOutside μ μ' pc (la.length + lb.length)

/-- The state of the two loops. -/
abbrev unionState (pa pb pc : ℕ) (la lb : List ℕ) (i j len : ℕ) (a b : ℤ) (μ' : ℕ → ℤ) : State :=
  ⟨frame [pa, la.length, pb, lb.length, pc, i, j, len, a, b], μ'⟩

/-- The invariant of both loops.  In the second loop the first list is used up: i₀ = la.length. -/
def UnionLoop (μ : ℕ → ℤ) (pa pb pc : ℕ) (la lb : List ℕ) (i₀ : ℕ) (σ : State) : Prop :=
  ∃ (i j : ℕ) (done : List ℕ) (a b : ℤ) (μ' : ℕ → ℤ), i₀ ≤ i ∧
    σ = unionState pa pb pc la lb i j done.length a b μ' ∧ UnionInv μ μ' pc la lb i j done

/-- What is still to be taken. -/
def unionRest (la lb : List ℕ) (σ : State) : ℕ :=
  (la.length - (σ.loc TakenA).toNat) + (lb.length - (σ.loc TakenB).toNat)

/-- What a round that starts in σ achieves: the invariant holds again, and less is left. -/
def UnionNext (μ : ℕ → ℤ) (pa pb pc : ℕ) (la lb : List ℕ) (i₀ : ℕ) (σ σ' : State) : Prop :=
  UnionLoop μ pa pb pc la lb i₀ σ' ∧ unionRest la lb σ' < unionRest la lb σ

variable {μ μ' : ℕ → ℤ} {pa pb pc : ℕ} {la lb : List ℕ} {i j : ℕ} {done : List ℕ}

/-- The merge with the empty list. -/
theorem mergeUnion_nil_right (l : List ℕ) : Spec.mergeUnion l [] = l := by
  cases l <;> simp [Spec.mergeUnion]

/-- The first list lies outside the output, so it can be read at any time. -/
theorem UnionPre.readA (pre : UnionPre lim μ pa pb pc la lb) (inv : UnionInv μ μ' pc la lb i j done)
    (h : i < la.length) : μ' (pa + i) = (la[i] : ℕ) := by
  have := pre.belowA
  exact (inv.rest _ (Or.inl (by omega))).trans (pre.listA.getElem h)

/-- The second list lies outside the output, so it can be read at any time. -/
theorem UnionPre.readB (pre : UnionPre lim μ pa pb pc la lb) (inv : UnionInv μ μ' pc la lb i j done)
    (h : j < lb.length) : μ' (pb + j) = (lb[j] : ℕ) := by
  have := pre.belowB
  exact (inv.rest _ (Or.inl (by omega))).trans (pre.listB.getElem h)

/-- **One number is written.**  If x heads the merge of what is left, and what is left afterwards
starts at i' and j', then after writing x the invariant holds again, and less is left. -/
theorem union_emit (inv : UnionInv μ μ' pc la lb i j done) (a b a' b' : ℤ) {i₀ i' j' x : ℕ}
    (h₀ : i₀ ≤ i') (hi' : i' ≤ la.length) (hj' : j' ≤ lb.length) (hsum : i + j < i' + j')
    (hu : Spec.mergeUnion (la.drop i) (lb.drop j)
      = x :: Spec.mergeUnion (la.drop i') (lb.drop j')) :
    UnionNext μ pa pb pc la lb i₀ (unionState pa pb pc la lb i j done.length a b μ')
      (unionState pa pb pc la lb i' j' (done ++ [x]).length a' b'
        (Function.update μ' (pc + done.length) x)) := by
  light_facts inv
  refine ⟨⟨i', j', done ++ [x], a', b', _, h₀, rfl, hi', hj', by simp; omega, ?_,
    inv.written.snoc x, inv.rest.update ⟨by omega, by omega⟩ _⟩, ?_⟩
  · rw [← inv.merged, hu]
    simp
  · simp [unionRest]
    omega

/-! ## The three bodies -/

/-- Both lists have a head. -/
theorem unionBoth_ends (std : Std lim) (pre : UnionPre lim μ pa pb pc la lb)
    (inv : UnionInv μ μ' pc la lb i j done) (hi : i < la.length) (hj : j < lb.length) (a b : ℤ) :
    Ends lim P d unionBoth (unionState pa pb pc la lb i j done.length a b μ') 36
      (UnionNext μ pa pb pc la lb 0 (unionState pa pb pc la lb i j done.length a b μ')) := by
  light_facts std pre inv
  have hA := pre.readA inv hi
  have hB := pre.readB inv hj
  have da := List.drop_eq_getElem_cons hi
  have db := List.drop_eq_getElem_cons hj
  -- a := A[i]; b := B[j]
  light_set (la[i] : ℕ) using hA
  light_set (lb[j] : ℕ) using hB
  -- if a < b
  refine Ends.iteLast (fun hab => ?_) (fun hab => ?_)
  · replace hab : la[i] < lb[j] := by simpa using hab
    -- C[len] := a; i := i + 1; len := len + 1
    light_store (pc + done.length) (la[i] : ℕ)
    light_set (i + 1 : ℕ)
    light_set ((done ++ [la[i]]).length : ℕ)
    exact union_emit inv _ _ _ _ (Nat.zero_le _) (by omega) hj.le (by omega)
      (by rw [da, db, Spec.mergeUnion, if_pos hab])
  replace hab : ¬ la[i] < lb[j] := by simpa using hab
  -- else if b < a
  refine Ends.iteLast (fun hba => ?_) (fun hba => ?_)
  · replace hba : lb[j] < la[i] := by simpa using hba
    -- C[len] := b; j := j + 1; len := len + 1
    light_store (pc + done.length) (lb[j] : ℕ)
    light_set (j + 1 : ℕ)
    light_set ((done ++ [lb[j]]).length : ℕ)
    exact union_emit inv _ _ _ _ (Nat.zero_le _) hi.le (by omega) (by omega)
      (by rw [db, da, Spec.mergeUnion, if_neg hab, if_pos hba, ← da])
  · replace hba : ¬ lb[j] < la[i] := by simpa using hba
    -- else C[len] := a; i := i + 1; j := j + 1; len := len + 1
    light_store (pc + done.length) (la[i] : ℕ)
    light_set (i + 1 : ℕ)
    light_set (j + 1 : ℕ)
    light_set ((done ++ [la[i]]).length : ℕ)
    exact union_emit inv _ _ _ _ (Nat.zero_le _) (by omega) (by omega) (by omega)
      (by rw [da, db, Spec.mergeUnion, if_neg hab, if_neg hba])

/-- The second list is used up. -/
theorem unionLeft_ends (std : Std lim) (pre : UnionPre lim μ pa pb pc la lb)
    (inv : UnionInv μ μ' pc la lb i lb.length done) (hi : i < la.length) (a b : ℤ) :
    Ends lim P d unionLeft (unionState pa pb pc la lb i lb.length done.length a b μ') 36
      (UnionNext μ pa pb pc la lb 0
        (unionState pa pb pc la lb i lb.length done.length a b μ')) := by
  light_facts std pre inv
  have hA := pre.readA inv hi
  -- C[len] := A[i]; i := i + 1; len := len + 1
  light_store (pc + done.length) (la[i] : ℕ) using hA
  light_set (i + 1 : ℕ)
  light_set ((done ++ [la[i]]).length : ℕ)
  exact union_emit inv _ _ _ _ (Nat.zero_le _) (by omega) le_rfl (by omega)
    (by rw [List.drop_length, mergeUnion_nil_right, mergeUnion_nil_right,
      List.drop_eq_getElem_cons hi])

/-- The first list is used up. -/
theorem unionRight_ends (std : Std lim) (pre : UnionPre lim μ pa pb pc la lb)
    (inv : UnionInv μ μ' pc la lb la.length j done) (hj : j < lb.length) (a b : ℤ) :
    Ends lim P d unionRight (unionState pa pb pc la lb la.length j done.length a b μ') 16
      (UnionNext μ pa pb pc la lb la.length
        (unionState pa pb pc la lb la.length j done.length a b μ')) := by
  light_facts std pre inv
  have hB := pre.readB inv hj
  -- C[len] := B[j]; j := j + 1; len := len + 1
  light_store (pc + done.length) (lb[j] : ℕ) using hB
  light_set (j + 1 : ℕ)
  light_set ((done ++ [lb[j]]).length : ℕ)
  exact union_emit inv _ _ _ _ le_rfl le_rfl (by omega) (by omega)
    (by rw [List.drop_length, List.drop_eq_getElem_cons hj]; simp [Spec.mergeUnion])

/-! ## The procedure -/

/-- **union**: a call writes the merge of the two lists to pc, returns its length and changes no
cell outside the output, in at most 70 (na + nb + 1) steps. -/
theorem union_entry (std : Std lim) (hP : P[pUnion]? = some unionBody) {c : ℕ} (hc : 70 ≤ c) :
    UnionSpec lim P c := by
  intro pa pb pc la lb μ hsa hsb hpa hpb hsp d hd
  have pre : UnionPre lim μ pa pb pc la lb := ⟨hsa, hsb, hpa, hpb, hsp⟩
  refine .mono_const (.of_body hP ?_) hc
  refine Ends.seq ((la.length + lb.length) * 44 + 4) (lb.length * 20 + 6) ?_ (by omega)
  -- while i < na
  refine Ends.whileVariant (UnionLoop μ pa pb pc la lb 0) (unionRest la lb) 40 ?start
    (fun _ _ => ⟨trivial, trivial⟩) ?round ?next (by simp [unionRest])
  case start =>
    exact ⟨0, 0, [], 0, 0, μ, le_rfl, by rw [unionState, ← frame_append_zeros _ 5]; rfl, by omega,
      by omega, by simp, by simp, by simp [SegN], .refl⟩
  case round =>
    rintro _ ⟨i, j, done, a, b, μ', -, rfl, inv⟩ hi
    replace hi : i < la.length := by simpa using hi
    -- if j < nb
    refine Ends.iteLast (fun hj => ?_) (fun hj => ?_)
    · exact unionBoth_ends std pre inv hi (by simpa using hj) a b
    · obtain rfl : j = lb.length := le_antisymm inv.hj (by simpa using hj)
      exact unionLeft_ends std pre inv hi a b
  case next =>
    rintro _ ⟨i, j, done, a, b, μ', -, rfl, inv⟩ hi
    obtain rfl : i = la.length := le_antisymm inv.hi (by simpa using hi)
    -- while j < nb
    refine Ends.seq (lb.length * 20 + 4) 2 ?_ (by omega)
    refine Ends.whileVariant (UnionLoop μ pa pb pc la lb la.length) (unionRest la lb) 16
      ⟨_, j, done, a, b, μ', le_rfl, rfl, inv⟩ (fun _ _ => ⟨trivial, trivial⟩) ?round ?done
      (by simp [unionRest])
    case round =>
      rintro _ ⟨i, j, done, a, b, μ', hi, rfl, inv⟩ hj
      obtain rfl : i = la.length := le_antisymm inv.hi hi
      exact unionRight_ends std pre inv (by simpa using hj) a b
    case done =>
      rintro _ ⟨i, j, done, a, b, μ', hi, rfl, inv⟩ hj
      obtain rfl : i = la.length := le_antisymm inv.hi hi
      obtain rfl : j = lb.length := le_antisymm inv.hj (by simpa using hj)
      obtain rfl : done = Spec.mergeUnion la lb := by simpa [Spec.mergeUnion] using inv.merged
      -- return len
      light_set ((Spec.mergeUnion la lb).length : ℕ)
      exact ⟨by simp, inv.written, inv.rest⟩

end Light.Sec2

end
end

section

/-!
# The pruned recursion with its helpers

Let a program hold the bodies of fill, segBounds, union, pick and pruned as its procedures number
pFill, pSegBounds, pUnion, pPick and pPruned.  Then a call of pruned does what PrunedSpec says: it
writes the values of Pruned (Section 2.4.2) at the codes of its list to out, changes no cell but
these and its stack, and takes at most 5500 steps for each call of the recursion and for each code
passed to a call.  The proof puts the specifications of the four helpers into PrunedCtx.entry.
-/

public section

namespace Light.Sec2

open ThreeSumApsp

/-- **pruned** does what PrunedSpec says, in at most 5500 prunedWork steps.  Here
5500 = 50 · 70 + 2000, and 70 is the largest of the constants in the times of the four helpers. -/
theorem pruned_entry {lim : Limits} {P : Program} (std : Std lim)
    (hFill : P[pFill]? = some fillBody) (hSeg : P[pSegBounds]? = some segBoundsBody)
    (hUnion : P[pUnion]? = some unionBody) (hPick : P[pPick]? = some pickBody)
    (hPruned : P[pPruned]? = some prunedBody) : PrunedSpec lim P 5500 :=
  PrunedCtx.entry (h := 70)
    { std := std
      body := hPruned
      fill := fill_entry std hFill (by norm_num)
      segBounds := segBounds_entry std hSeg (by norm_num [cSegBounds])
      union := union_entry std hUnion le_rfl
      pickSet := pickSet_entry std hPick (by norm_num [cPick])
      pickAdd := pickAdd_entry std hPick (by norm_num [cPick]) }

end Light.Sec2

end
end

section

/-!
# Band and block of every row, by counting (Section 2.3.4)

Section 2.3.4 cuts the N rows of X into bands of K₀ blocks of N₀ rows.  counters(N, K0, N0, dst)
writes, for every row I < N, its band I / (K0 N0) to the cell dst + I and its block I / N0 % K0 to
the cell dst + N + I.  There is no division: three counters (band, block, offset) are stepped from
each row to the next, as `Spec.stepCtr` says, and `Spec.ctrAt_succ` says that they are the
quotients and remainders.

A round writes two cells (`Counted.step`) and steps the counters (`countersRound_spec`);
`counters_spec` runs through the rows, and `counters_entry` is the specification that the callers of
the procedure assume.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Counters

/-- The local variables of counters: Total = N, Blocks = K0, Width = N0, Dest = dst (the arguments);
Row is the current row, and Band, Block, Offset are its band, its block and its offset. -/
abbrev Total : ℕ := 0
@[inherit_doc Total] abbrev Blocks : ℕ := 1
@[inherit_doc Total] abbrev Width : ℕ := 2
@[inherit_doc Total] abbrev Dest : ℕ := 3
@[inherit_doc Total] abbrev Row : ℕ := 4
@[inherit_doc Total] abbrev Band : ℕ := 5
@[inherit_doc Total] abbrev Block : ℕ := 6
@[inherit_doc Total] abbrev Offset : ℕ := 7

end Counters

open Counters in
/-- One round: the band and the block of the current row are written, and the counters move on to
the next row. -/
def countersRound : Stmt :=
  .store (v Dest +' v Row) (v Band) ;;
  .store (v Dest +' v Total +' v Row) (v Block) ;;
  .set Row (v Row +' k 1) ;;
  .set Offset (v Offset +' k 1) ;;
  .ite (v Offset <' v Width) .skip (
    .set Offset (k 0) ;;
    .set Block (v Block +' k 1) ;;
    .ite (v Block <' v Blocks) .skip (
      .set Block (k 0) ;;
      .set Band (v Band +' k 1)))

open Counters in
/-- counters(N, K0, N0, dst).  The row and the three counters are not set at the beginning: local
variables that are not arguments start at 0. -/
def countersBody : Stmt := .while (v Row <' v Total) countersRound

namespace Counters

variable {μ μ' : ℕ → ℤ} {N K0 N0 dst i : ℕ}

/-- The memory before round i: band and block of the rows below i are written, and no cell outside
the 2 N cells from dst has changed. -/
def Counted (μ : ℕ → ℤ) (N K0 N0 dst i : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ I < i, μ' (dst + I) = (I / (K0 * N0) : ℕ) ∧ μ' (dst + N + I) = (I / N0 % K0 : ℕ)) ∧
    SameOutside μ μ' dst (2 * N)

/-- The two cells that round i writes. -/
theorem Counted.step (h : Counted μ N K0 N0 dst i μ') (hi : i < N) :
    Counted μ N K0 N0 dst (i + 1) (Function.update (Function.update μ' (dst + i)
      ((Spec.ctrAt K0 N0 i).band : ℕ)) (dst + N + i) ((Spec.ctrAt K0 N0 i).block : ℕ)) := by
  refine ⟨fun I hI => ?_, (h.2.update ⟨by omega, by omega⟩ _).update ⟨by omega, by omega⟩ _⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hI with hI | rfl
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact h.1 I hI
  · rw [Function.update_of_ne (by omega), Function.update_self, Function.update_self]
    exact ⟨rfl, rfl⟩

/-- The state before round i: the counters are those of row i. -/
def Inv (μ : ℕ → ℤ) (N K0 N0 dst i : ℕ) (σ : State) : Prop :=
  ∃ μ' : ℕ → ℤ, σ = ⟨frame [N, K0, N0, dst, i, (Spec.ctrAt K0 N0 i).band,
    (Spec.ctrAt K0 N0 i).block, (Spec.ctrAt K0 N0 i).off], μ'⟩ ∧ Counted μ N K0 N0 dst i μ'

end Counters

open Counters

variable {μ : ℕ → ℤ} {N K0 N0 dst : ℕ}

/-- **One round** writes the band and the block of row `i` and steps the counters to those of row
`i + 1`. -/
theorem countersRound_spec (std : Std lim) (hsp : dst + 2 * N ≤ lim.space) (hK : 0 < K0)
    (hN0 : 0 < N0) (hw : ((K0 + N0 : ℕ) : ℤ) ≤ lim.word) {i : ℕ} (hi : i < N) {σ : State}
    (h : Inv μ N K0 N0 dst i σ) :
    Ends lim P d countersRound σ countersRound.blockCost (Inv μ N K0 N0 dst (i + 1)) := by
  obtain ⟨μ', rfl, hI⟩ := h
  light_facts std
  push_cast at hw
  have hnext := Spec.ctrAt_succ hK hN0 i
  have hstep := hI.step hi
  have hband : (Spec.ctrAt K0 N0 i).band ≤ i := Nat.div_le_self _ _
  have hblock : (Spec.ctrAt K0 N0 i).block < K0 := Nat.mod_lt _ hK
  have hoff : (Spec.ctrAt K0 N0 i).off < N0 := Nat.mod_lt _ hN0
  generalize Spec.ctrAt K0 N0 i = c at *
  unfold countersRound
  rw [Spec.stepCtr] at hnext
  -- mem[dst + Row] := Band; mem[dst + N + Row] := Block; Row := Row + 1; Offset := Offset + 1
  light_store (dst + i) c.band
  light_store (dst + N + i) c.block
  light_set (i + 1 : ℕ)
  light_set (c.off + 1 : ℕ)
  -- if Offset < N0
  refine Ends.iteLast (fun hc => Ends.skip ⟨_, ?_, hstep⟩) fun hc => ?_
  · -- The next row of the same block.
    rw [hnext, if_pos (by simp at hc; omega)]
    rfl
  -- Offset := 0; Block := Block + 1; if Block < K0
  light_set 0
  light_set (c.block + 1 : ℕ)
  refine Ends.iteLast (fun hc' => Ends.skip ⟨_, ?_, hstep⟩) fun hc' => ?_
  · -- The first row of the next block of the same band.
    rw [hnext, if_neg (by simp at hc; omega), if_pos (by simp at hc'; omega)]
    rfl
  · -- The first row of the first block of the next band: Block := 0; Band := Band + 1
    refine Ends.setToThen 0 (Ends.setTo ((c.band + 1 : ℕ) : ℤ) ⟨_, ?_, hstep⟩)
    rw [hnext, if_neg (by simp at hc; omega), if_neg (by simp at hc'; omega)]
    rfl

/-- **counters** writes the band and the block of every row and changes nothing else. -/
theorem counters_spec (std : Std lim) (hsp : dst + 2 * N ≤ lim.space) (hK : 0 < K0) (hN0 : 0 < N0)
    (hw : ((K0 + N0 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d countersBody ⟨frame [N, K0, N0, dst], μ⟩ (44 * (N + 1)) fun σ' =>
      (∀ I < N, σ'.mem (dst + I) = (I / (K0 * N0) : ℕ) ∧
        σ'.mem (dst + N + I) = (I / N0 % K0 : ℕ)) ∧ SameOutside μ σ'.mem dst (2 * N) := by
  have hspace := std.space_le
  -- while Row < N; a round takes at most 40 steps
  refine Ends.whileConst (Inv μ N K0 N0 dst) N countersRound.blockCost ?start ?round ?done
    (by simp [countersRound]; omega)
  case start =>
    refine ⟨μ, ?_, fun I hI => absurd hI (by omega), .refl⟩
    -- The row and the three counters start at 0.
    rw [← frame_append_zeros _ 4]
    simp [Spec.ctrAt]
  case round =>
    intro i σ hi h
    have hround := countersRound_spec (P := P) (d := d) std hsp hK hN0 hw hi h
    obtain ⟨μ', rfl, -⟩ := h
    exact ⟨by light_side, by light_side, hround⟩
  case done =>
    rintro _ ⟨μ', rfl, hcells, same⟩
    exact ⟨by light_side, by light_side, hcells, same⟩

/-- **The specification that the callers of counters assume.** -/
theorem counters_entry (std : Std lim) (hP : P[pCounters]? = some countersBody) {c : ℕ}
    (hc : 44 ≤ c) : CountersSpec lim P c :=
  fun _ _ _ _ _ hsp hK hN0 hw _ _ => .mono_const (.of_body hP (counters_spec std hsp hK hN0 hw)) hc

end Light.Sec2

end
end

section

/-!
# A binomial coefficient, by Pascal's triangle

Section 2.3.4 needs the number K = (L choose m) of subsets of size m.  binom(L, m, pas) returns this
binomial coefficient.  The cells pas, …, pas + L hold a row of Pascal's triangle.  Row 0 is 1
followed by zeros (`binomFirst_spec`), and the next row is formed in place, from right to left, so
that the two entries that are added are still those of the old row.  `binomPlace_spec` treats one
entry, by Pascal's rule, `binomInner_spec` one row, and `binom_spec` runs through the rows;
`binom_entry` is the specification that the callers of the procedure assume.
-/

@[expose] public section

namespace Light.Sec2

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Binom

/-- The local variables of binom: Levels = L, Size = m, Addr = pas (the arguments); Row is the
number of the row, and Place the place in it. -/
abbrev Levels : ℕ := 0
@[inherit_doc Levels] abbrev Size : ℕ := 1
@[inherit_doc Levels] abbrev Addr : ℕ := 2
@[inherit_doc Levels] abbrev Row : ℕ := 3
@[inherit_doc Levels] abbrev Place : ℕ := 4

end Binom

open Binom

/-- One entry of the next row: the entry above it plus the entry to the left of that. -/
def binomPlace : Stmt :=
  .store (v Addr +' v Place) (M (v Addr +' v Place) +' M (v Addr +' v Place -' k 1)) ;;
  .set Place (v Place -' k 1)

/-- The loop that turns row i of the triangle into row i + 1, from right to left. -/
def binomInner : Stmt := .while (k 0 <' v Place) binomPlace

/-- One round of the loop over the rows. -/
def binomRow : Stmt := .set Place (v Levels) ;; binomInner ;; .set Row (v Row +' k 1)

/-- Row 0 of the triangle: 1 followed by L zeros. -/
def binomFirst : Stmt :=
  .store (v Addr) (k 1) ;;
  .set Place (k 1) ;;
  .while (v Place <' v Levels +' k 1) (
    .store (v Addr +' v Place) (k 0) ;;
    .set Place (v Place +' k 1))

/-- binom(L, m, pas).  The number of the row is not set at the beginning: local variables that are
not arguments start at 0.  The result of a procedure is what it leaves in local variable 0. -/
def binomBody : Stmt :=
  binomFirst ;;
  .while (v Row <' v Levels) binomRow ;;
  .set Levels (M (v Addr +' v Size))

namespace Binom

/-! ## One row from the row before it -/

/-- The memory while row i is turned into row i + 1: the entries to the right of place p are those
of row i + 1, the others still those of row i; no cell outside the L + 2 cells that the procedure
may use has changed. -/
def Mixed (μ : ℕ → ℤ) (L pas i p : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ j ≤ L, μ' (pas + j) = if p < j then (((i + 1).choose j : ℕ) : ℤ) else (i.choose j : ℕ)) ∧
    SameOutside μ μ' pas (L + 2)

/-- One more entry has been replaced. -/
theorem Mixed.step {μ μ' : ℕ → ℤ} {L pas i p : ℕ} (h : Mixed μ L pas i (p + 1) μ')
    (hp : p + 1 ≤ L) :
    Mixed μ L pas i p (Function.update μ' (pas + (p + 1)) ((i + 1).choose (p + 1) : ℕ)) := by
  refine ⟨fun j hj => ?_, h.2.update ⟨by omega, by omega⟩ _⟩
  by_cases hjp : j = p + 1
  · rw [hjp, Function.update_self, if_pos (by omega)]
  · rw [Function.update_of_ne (by omega), h.1 j hj]
    exact if_congr (by omega) rfl rfl

variable {μ : ℕ → ℤ} {L m pas i : ℕ} {T : ℕ} {Q : State → Prop}

/-- The state after r entries have been replaced: the place is L - r. -/
def Inv (μ : ℕ → ℤ) (L m pas i r : ℕ) (σ : State) : Prop :=
  ∃ μ' : ℕ → ℤ, σ = ⟨frame [L, m, pas, i, (L - r : ℕ)], μ'⟩ ∧ Mixed μ L pas i (L - r) μ'

/-- **One entry**, by Pascal's rule. -/
theorem binomPlace_spec (std : Std lim) (hsp : pas + (L + 2) ≤ lim.space) (hi : i < L)
    (hw : ((2 ^ L : ℕ) : ℤ) ≤ lim.word) {r : ℕ} (hr : r < L) {σ : State}
    (h : Inv μ L m pas i r σ) :
    Ends lim P d binomPlace σ binomPlace.blockCost (Inv μ L m pas i (r + 1)) := by
  obtain ⟨μ', rfl, hI⟩ := h
  light_facts std
  obtain ⟨p, hp⟩ : ∃ p, L - r = p + 1 := ⟨L - r - 1, by omega⟩
  unfold Inv
  rw [hp] at hI ⊢
  rw [show L - (r + 1) = p by omega]
  -- The two entries that are added are still those of row i, and their sum fits in a word.
  have habove : μ' (pas + (p + 1)) = (i.choose (p + 1) : ℕ) := by
    rw [hI.1 (p + 1) (by omega), if_neg (by omega)]
  have hleft : μ' (pas + p) = (i.choose p : ℕ) := by rw [hI.1 p (by omega), if_neg (by omega)]
  have hsum : (i + 1).choose (p + 1) = i.choose p + i.choose (p + 1) := Nat.choose_succ_succ' i p
  have hfits : (i + 1).choose (p + 1) ≤ 2 ^ L :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) hi)
  have haddr : ((pas : ℤ) + ((p : ℤ) + 1) - 1).toNat = pas + p := by omega
  have haddr' : ((pas : ℤ) + ((p : ℤ) + 1)).toNat = pas + (p + 1) := by omega
  unfold binomPlace
  -- mem[pas + Place] := mem[pas + Place] + mem[pas + Place - 1]; Place := Place - 1
  light_store (pas + (p + 1)) ((i + 1).choose (p + 1) : ℕ) using habove, hleft, haddr, haddr', hsum
  light_set p
  exact ⟨_, rfl, hI.step (by omega)⟩

/-- **One row**: the loop over the places turns row i of the triangle into row i + 1. -/
theorem binomInner_spec (std : Std lim) (hsp : pas + (L + 2) ≤ lim.space) (hi : i < L)
    (hw : ((2 ^ L : ℕ) : ℤ) ≤ lim.word) (hrow : ∀ j ≤ L, μ (pas + j) = (i.choose j : ℕ))
    (done : ∀ μ' : ℕ → ℤ, (∀ j ≤ L, μ' (pas + j) = ((i + 1).choose j : ℕ)) →
      SameOutside μ μ' pas (L + 2) → Q ⟨frame [L, m, pas, i, 0], μ'⟩)
    (hT : 23 * L + 4 ≤ T) :
    Ends lim P d binomInner ⟨frame [L, m, pas, i, L], μ⟩ T Q := by
  have h100 := std.const_le
  -- while 0 < Place
  refine Ends.whileConst (Inv μ L m pas i) L binomPlace.blockCost ?start ?round ?done
    (by simp [binomPlace]; omega)
  case start => exact ⟨μ, rfl, fun j hj => by rw [if_neg (by omega), hrow j hj], .refl⟩
  case round =>
    intro r σ hr h
    have hplace := binomPlace_spec (P := P) (d := d) std hsp hi hw hr h
    obtain ⟨μ', rfl, -⟩ := h
    exact ⟨by light_side, by light_side, hplace⟩
  case done =>
    rintro _ ⟨μ', rfl, hcells, same⟩
    refine ⟨by light_side, by light_side, ?_⟩
    have hdone := done μ' (fun j hj => ?_) same
    · simpa using hdone
    · -- Entry 0 is 1 in every row.
      rw [hcells j hj, Nat.sub_self]
      split_ifs with hj0
      · rfl
      · rw [show j = 0 by omega, Nat.choose_zero_right, Nat.choose_zero_right]

/-! ## The loop over the rows -/

/-- The state before round i: the cells hold row i of the triangle. -/
def RowAt (μ : ℕ → ℤ) (L m pas i : ℕ) (σ : State) : Prop :=
  ∃ (p : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [L, m, pas, i, p], μ'⟩ ∧
    (∀ j ≤ L, μ' (pas + j) = (i.choose j : ℕ)) ∧ SameOutside μ μ' pas (L + 2)

/-- The time of one round of the loop over the rows. -/
def tRow (L : ℕ) : ℕ := 23 * L + 10

/-- **One round of the loop over the rows** turns row `i` of the triangle into row `i + 1`. -/
theorem binomRow_spec (std : Std lim) (hsp : pas + (L + 2) ≤ lim.space) (hi : i < L)
    (hw : ((2 ^ L : ℕ) : ℤ) ≤ lim.word) {σ : State} (h : RowAt μ L m pas i σ) :
    Ends lim P d binomRow σ (tRow L) (RowAt μ L m pas (i + 1)) := by
  obtain ⟨p, μ', rfl, hrow, same⟩ := h
  light_facts std
  unfold binomRow tRow
  -- Place := L
  light_set L
  refine Ends.next _ (binomInner_spec std hsp hi hw hrow ?_ le_rfl)
  intro μ'' hnew same'
  -- Row := Row + 1
  light_set (i + 1 : ℕ)
  exact ⟨_, _, rfl, hnew, same.trans same'⟩

/-- **Row 0** of the triangle is written: 1 followed by `L` zeros. -/
theorem binomFirst_spec (std : Std lim) (hsp : pas + (L + 2) ≤ lim.space)
    (done : ∀ σ, RowAt μ L m pas 0 σ → Q σ) (hT : 15 * L + 11 ≤ T) :
    Ends lim P d binomFirst ⟨frame [L, m, pas], μ⟩ T Q := by
  light_facts std
  -- mem[pas] := 1; Place := 1; while Place < L + 1
  light_store pas 1
  light_set (0 + 1 : ℕ)
  refine Ends.whileBlock
    (fun q σ => σ = ⟨frame [L, m, pas, 0, (q + 1 : ℕ)],
      wrote (Function.update μ pas 1) (pas + 1) (fun _ => 0) q⟩) L ?start ?round ?done
  case start =>
    rw [wrote_zero]
    rfl
  case round =>
    rintro q _ hq rfl
    have haddr : ((pas : ℤ) + ((q : ℤ) + 1)).toNat = pas + 1 + q := by omega
    -- mem[pas + Place] := 0; Place := Place + 1
    exact ⟨by light_side, by light_side, by light_side,
      by simp [update_frame_setLocal, ← wrote_succ, haddr]⟩
  case done =>
    rintro _ rfl
    refine ⟨by light_side, by light_side, done _ ⟨_, _, rfl, fun j hj => ?_,
      (SameOutside.refl.update ⟨by omega, by omega⟩ 1).trans
        ((sameOutside_wrote le_rfl).mono (by omega) (by omega))⟩⟩
    -- (0 choose 0) = 1, and (0 choose j + 1) = 0.
    cases j with
    | zero => rw [wrote_rest (Or.inl (by omega)), Nat.add_zero, Function.update_self]; rfl
    | succ j => rw [← Nat.add_assoc, Nat.add_right_comm, wrote_done (by omega)]; rfl

end Binom

variable {μ : ℕ → ℤ} {L m pas : ℕ}

/-- **binom** returns (L choose m) and changes no cell outside the L + 2 cells from pas. -/
theorem binom_spec (std : Std lim) (hsp : pas + (L + 2) ≤ lim.space) (hm : m ≤ L)
    (hw : ((2 ^ L : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d binomBody ⟨frame [L, m, pas], μ⟩ (30 * (L + 1) ^ 2) fun σ' =>
      σ'.loc 0 = (L.choose m : ℕ) ∧ SameOutside μ σ'.mem pas (L + 2) := by
  light_facts std
  -- Row 0.
  refine Ends.next _ (binomFirst_spec std hsp ?_ le_rfl) (by ring_nf; omega)
  intro σ hfirst
  -- while Row < L; the L rounds take L (23 L + 14) steps
  refine Ends.next _ (Ends.whileConst (RowAt μ L m pas) L (tRow L) hfirst ?round ?done le_rfl)
    (by simp [tRow]; ring_nf; omega)
  case round =>
    intro i σ hi h
    have hrow := binomRow_spec (P := P) (d := d) std hsp hi hw h
    obtain ⟨p, μ', rfl, -⟩ := h
    exact ⟨by light_side, by light_side, hrow⟩
  case done =>
    rintro _ ⟨p, μ', rfl, hrow, same⟩
    refine ⟨by light_side, by light_side, ?_⟩
    -- The result: local 0 := mem[pas + m]
    exact Ends.setTo (L.choose m : ℕ) ⟨by simp, same⟩
      (by light_side [hrow m hm]) (by simp [tRow]; ring_nf; omega)

/-- **The specification that the callers of binom assume.** -/
theorem binom_entry (std : Std lim) (hP : P[pBinom]? = some binomBody) {c : ℕ} (hc : 30 ≤ c) :
    BinomSpec lim P c :=
  fun _ _ _ _ hsp hm hw _ _ => .mono_const (.of_body hP (binom_spec std hsp hm hw)) hc

end Light.Sec2

end
end

section

/-!
# The tables of the coefficients of Schönhage's identity

Section 2.2 defines, for each of the ten terms λ of Schönhage's identity, two linear forms φ_λ and
ψ_λ in seven variables each; step (2) of the recursion applies them.  coef(phi) writes the
coefficient φ_λ(s) of the variable number s < 7 in the form of the term number λ < 10 to the cell
phi + 7 λ + s, and ψ_λ(t) to the cell phi + 70 + 7 λ + t.  The body is a straight line of 140
stores, made from the two tables `Spec.phiTable` and `Spec.psiTable`.  `storeSigns_spec` treats
such a line of stores by induction on the list, and `coef_entry`, the specification that the callers
of the procedure assume, applies it to the two tables.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

/-- A coefficient as an expression: 1, 0, or 0 - 1. -/
def signExpr (x : ℤ) : Expr := if x = 1 then k 1 else if x = 0 then k 0 else k 0 -' k 1

/-- The only local variable of coef: its argument phi. -/
abbrev Coef.Dest : ℕ := 0

open Coef in
/-- Stores the numbers of the list l, each of them 1, 0 or -1, into the cells from phi + i on. -/
def storeSigns : ℕ → List ℤ → Stmt
  | _, [] => .skip
  | i, x :: l => .store (v Dest +' k i) (signExpr x) ;; storeSigns (i + 1) l

/-- coef(phi). -/
def coefBody : Stmt := storeSigns 0 (Spec.phiFlat ++ Spec.psiFlat)

/-- A coefficient's expression stays within the limits and gives the coefficient. -/
private theorem signExpr_gives (h1 : (1 : ℤ) ≤ lim.word) {x : ℤ} (hx : x = 1 ∨ x = 0 ∨ x = -1)
    (σ : State) : (signExpr x).Gives lim σ x := by
  rcases hx with rfl | rfl | rfl <;> simp [signExpr] <;> omega

/-- A coefficient's expression costs at most 3 steps. -/
private theorem signExpr_cost (x : ℤ) : (signExpr x).cost ≤ 3 := by
  unfold signExpr
  split_ifs <;> simp

/-- **storeSigns** writes the list to the cells from base + i on, changes nothing else, and takes
at most 7 steps for each number. -/
theorem storeSigns_spec (std : Std lim) {base : ℕ} (l : List ℤ) (i : ℕ) (μ : ℕ → ℤ)
    (hl : ∀ x ∈ l, x = 1 ∨ x = 0 ∨ x = -1) (hsp : base + i + l.length ≤ lim.space) :
    Ends lim P d (storeSigns i l) ⟨frame [base], μ⟩ (7 * l.length) fun σ' =>
      Seg σ'.mem (base + i) l ∧ SameOutside μ σ'.mem (base + i) l.length := by
  light_facts std
  induction l generalizing i μ with
  | nil => exact Ends.skip ⟨Seg.nil, .refl⟩
  | cons x l ih =>
    rw [List.length_cons] at hsp ⊢
    have hcost := signExpr_cost x
    -- mem[phi + i] := x, in at most 7 steps, and then the rest of the list
    refine Ends.storeToThen (base + i) x
      ((ih (i + 1) _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (by omega)).mono
        (by simp; omega) ?_)
      (he := ⟨by light_side, signExpr_gives (by omega) (hl x List.mem_cons_self) _, by omega⟩)
      (hT := by simp; omega)
    rintro σ' ⟨hrest, same⟩
    refine ⟨seg_cons.2 ⟨?_, by rwa [Nat.add_assoc]⟩, fun b hb => ?_⟩
    · rw [same (base + i) (Or.inl (by omega)), Function.update_self]
    · rw [same b (by omega), Function.update_of_ne (by omega)]

/-- All coefficients are 1, 0 or -1. -/
private theorem coef_signs :
    ∀ x ∈ Spec.phiFlat ++ Spec.psiFlat, x = 1 ∨ x = 0 ∨ x = -1 := by
  simp [Spec.phiFlat, Spec.psiFlat, Spec.phiTable, Spec.psiTable]

/-- **coef** writes the two tables and changes nothing else, in 7 · 140 steps: the specification
that its callers assume. -/
theorem coef_entry (std : Std lim) (hP : P[pCoef]? = some coefBody) {c : ℕ} (hc : 980 ≤ c) :
    CoefSpec lim P c := by
  intro phi μ hsp d _
  have hlen : (Spec.phiFlat ++ Spec.psiFlat).length = 140 := by simp
  have hphi := Spec.length_phiFlat
  refine ⟨coefBody, hP, (storeSigns_spec std _ 0 μ coef_signs (by omega)).mono (by omega) ?_⟩
  rintro σ' ⟨hcells, same⟩
  rw [Nat.add_zero] at hcells same
  obtain ⟨hphiCells, hpsiCells⟩ := seg_append.1 hcells
  exact ⟨hphiCells, hphi ▸ hpsiCells, hlen ▸ same⟩

end Light.Sec2

end
end

section

/-!
# Tables of digits, by an odometer

The programs for Theorem 5 turn the number of a row or of a column into a string ("locate the output
strings", in the proof of Theorem 5), so they need the digits of these numbers in base 3 and in
base 4. digits(n, b, len, dst) writes, for every x < n, the len digits of x % b^len in base b, most
significant first, to the len cells from dst + x * len.  There is no division: row 0 is zero, and
row x + 1 is row x plus one, formed from the least significant digit on with a carry.

* The pure side: `carryInto b j x` is the carry into the place of weight b^j when 1 is added to x,
  defined as the routine computes it, and `placeDigit_succ` says that a place of x plus its carry,
  reduced if it reaches b, is the place of x + 1.
* `digitsPlace_spec` treats one place, `digitsInner_spec` one row, `digitsZero_spec` row 0, and
  `digits_spec` runs through the rows; `digits_entry` is the specification that the callers of the
  procedure assume.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec2

namespace Digits

/-! ## Adding 1 to a number, place by place -/

/-- The digit of weight b^j of x. -/
def placeDigit (b j x : ℕ) : ℕ := x / b ^ j % b

/-- The carry into the digit of weight b^j when 1 is added to x: 1 into the last place, and then 1
as long as the digit plus the carry reaches b. -/
def carryInto (b : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j + 1, x => if placeDigit b j x + carryInto b j x < b then 0 else 1

/-- A digit is less than the base. -/
private theorem placeDigit_lt {b : ℕ} (hb : 0 < b) (j x : ℕ) : placeDigit b j x < b :=
  Nat.mod_lt _ hb

/-- A carry is 0 or 1. -/
private theorem carryInto_le_one (b j x : ℕ) : carryInto b j x ≤ 1 := by
  cases j with
  | zero => exact le_rfl
  | succ j =>
    rw [carryInto]
    split_ifs <;> omega

/-- Adding a carry c to q: the last digit of q grows by c, or becomes 0 and gives a carry. -/
private theorem add_carry {b : ℕ} (hb : 0 < b) (q : ℕ) {c : ℕ} (hc : c ≤ 1) :
    (q + c) / b = q / b + (if q % b + c < b then 0 else 1) ∧
      (q + c) % b = if q % b + c < b then q % b + c else 0 := by
  have hlt : q % b < b := Nat.mod_lt q hb
  obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
  · simp [hlt]
  · split_ifs with h
    · exact Nat.succ_div_mod_of_lt h
    · exact Nat.succ_div_mod_of_eq (by omega)

/-- The digits of x + 1 from the place of weight b^j on are those of x plus the carry. -/
private theorem succ_div_pow {b : ℕ} (hb : 0 < b) (j x : ℕ) :
    (x + 1) / b ^ j = x / b ^ j + carryInto b j x := by
  induction j with
  | zero => simp [carryInto]
  | succ j ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, (add_carry hb _ (carryInto_le_one b j x)).1,
      Nat.div_div_eq_div_mul]
    rfl

/-- **One place of the odometer.**  The digit of x + 1 is the digit of x plus the carry, or 0 if
this reaches b. -/
theorem placeDigit_succ {b : ℕ} (hb : 0 < b) (j x : ℕ) :
    placeDigit b j (x + 1) =
      if placeDigit b j x + carryInto b j x < b then placeDigit b j x + carryInto b j x else 0 := by
  rw [placeDigit, succ_div_pow hb, (add_carry hb _ (carryInto_le_one b j x)).2]
  rfl

/-- The digits below place len do not change when the number is reduced modulo b^len. -/
private theorem mod_pow_div_mod (b c : ℕ) {j len : ℕ} (hj : j < len) :
    c % b ^ len / b ^ j % b = c / b ^ j % b := by
  obtain ⟨e, rfl⟩ : ∃ e, len = j + (e + 1) := ⟨len - j - 1, by omega⟩
  rw [Nat.pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self b e.succ_ne_zero)]

/-- The entry number q of the row of x. -/
private theorem getElem_digitList {b len x q : ℕ} (hq : q < len)
    (h : q < (ThreeSumApsp.digitList b len (x % b ^ len)).length) :
    (ThreeSumApsp.digitList b len (x % b ^ len))[q] = placeDigit b (len - 1 - q) x := by
  simp [ThreeSumApsp.digitList, ThreeSumApsp.digit, placeDigit,
    mod_pow_div_mod b x (show len - 1 - q < len by omega)]

/-! ## The program -/

/-- The local variables of digits: Total = n, Base = b, Len = len, Dest = dst (the arguments); Row
is the number of the row being written, Cur its address and Prev the address of the row before it;
Place is the place, Carry the carry into it, and Digit the new digit. -/
abbrev Total : ℕ := 0
@[inherit_doc Total] abbrev Base : ℕ := 1
@[inherit_doc Total] abbrev Len : ℕ := 2
@[inherit_doc Total] abbrev Dest : ℕ := 3
@[inherit_doc Total] abbrev Row : ℕ := 4
@[inherit_doc Total] abbrev Cur : ℕ := 5
@[inherit_doc Total] abbrev Prev : ℕ := 6
@[inherit_doc Total] abbrev Place : ℕ := 7
@[inherit_doc Total] abbrev Carry : ℕ := 8
@[inherit_doc Total] abbrev Digit : ℕ := 9

end Digits

open Digits

variable {lim : Limits} {P : Program} {d : ℕ}

/-- One place of the new row: the digit of the row before it plus the carry, or 0 if this reaches
b; in the second case the carry stays 1. -/
def digitsPlace : Stmt :=
  .set Place (v Place -' k 1) ;;
  .set Digit (M (v Prev +' v Place) +' v Carry) ;;
  .ite (v Digit <' v Base) (
    .store (v Cur +' v Place) (v Digit) ;;
    .set Carry (k 0)) (
    .store (v Cur +' v Place) (k 0))

/-- The loop that forms one row from the row before it, from the last place on. -/
def digitsInner : Stmt := .while (k 0 <' v Place) digitsPlace

/-- One round of the loop over the rows. -/
def digitsRow : Stmt :=
  .set Place (v Len) ;;
  .set Carry (k 1) ;;
  digitsInner ;;
  .set Row (v Row +' k 1) ;;
  .set Prev (v Cur) ;;
  .set Cur (v Cur +' v Len)

/-- Row 0 is zero.  The place is not set at the beginning: local variables that are not arguments
start at 0. -/
def digitsZero : Stmt :=
  .while (v Place <' v Len) (
    .store (v Dest +' v Place) (k 0) ;;
    .set Place (v Place +' k 1))

/-- digits(n, b, len, dst). -/
def digitsBody : Stmt :=
  .ite (k 0 <' v Total) (
    digitsZero ;;
    .set Row (k 1) ;;
    .set Prev (v Dest) ;;
    .set Cur (v Dest +' v Len) ;;
    .while (v Row <' v Total) digitsRow) .skip

namespace Digits

/-! ## One row from the row before it -/

/-- The memory after r places of the row of y + 1 have been written to the len cells from cur, from
the last place on; no other cell has changed. -/
def Placed (μ : ℕ → ℤ) (b len cur y r : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ j < r, μ' (cur + (len - 1 - j)) = (placeDigit b j (y + 1) : ℕ)) ∧ SameOutside μ μ' cur len

/-- One more place. -/
theorem Placed.step {μ μ' : ℕ → ℤ} {b len cur y r : ℕ} (h : Placed μ b len cur y r μ')
    (hr : r < len) :
    Placed μ b len cur y (r + 1)
      (Function.update μ' (cur + (len - 1 - r)) (placeDigit b r (y + 1) : ℕ)) := by
  refine ⟨fun j hj => ?_, h.2.update ⟨by omega, by omega⟩ _⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · rw [Function.update_of_ne (by omega)]
    exact h.1 j hj
  · exact Function.update_self ..

/-- The state after r places: the place is len - r, and the carry is the carry into place r. -/
def Inv (μ : ℕ → ℤ) (n b len dst row cur prev y r : ℕ) (σ : State) : Prop :=
  ∃ (x : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame [n, b, len, dst, row, cur, prev, (len - r : ℕ), carryInto b r y, x], μ'⟩ ∧
      Placed μ b len cur y r μ'

variable {μ : ℕ → ℤ} {n b len dst row cur prev y : ℕ} {T : ℕ} {Q : State → Prop}

/-- **One place** of the new row is written, and the carry into the next place is formed. -/
theorem digitsPlace_spec (std : Std lim) (hb : 2 ≤ b) (hbw : (b : ℤ) ≤ lim.word)
    (hcur : cur + len ≤ lim.space) (hprev : prev + len ≤ cur)
    (hrow : ∀ q < len, μ (prev + q) = (placeDigit b (len - 1 - q) y : ℕ)) {r : ℕ} (hr : r < len)
    {σ : State} (h : Inv μ n b len dst row cur prev y r σ) :
    Ends lim P d digitsPlace σ digitsPlace.blockCost
      (Inv μ n b len dst row cur prev y (r + 1)) := by
  obtain ⟨x, μ', rfl, hI⟩ := h
  light_facts std
  have hdigit := placeDigit_lt (show 0 < b by omega) r y
  have hcarry := carryInto_le_one b r y
  have hnew := placeDigit_succ (show 0 < b by omega) r y
  have hstep := hI.step hr
  rw [show len - 1 - r = len - (r + 1) by omega, hnew] at hstep
  -- The digit of the row before has not been overwritten.
  have hread : μ' (prev + (len - (r + 1))) = (placeDigit b r y : ℕ) := by
    rw [hI.2 _ (Or.inl (by omega)), hrow _ (by omega), show len - 1 - (len - (r + 1)) = r by omega]
  unfold digitsPlace
  -- Place := Place - 1; Digit := mem[Prev + Place] + Carry
  light_set (len - (r + 1) : ℕ)
  light_set (placeDigit b r y + carryInto b r y : ℕ) using hread
  -- if Digit < b
  refine Ends.iteLast (fun hc => ?_) fun hc => ?_
  · -- No carry out of this place: mem[Cur + Place] := Digit; Carry := 0
    have hlt : placeDigit b r y + carryInto b r y < b := by simp at hc; omega
    rw [if_pos hlt] at hstep
    refine Ends.storeToThen (cur + (len - (r + 1))) ((placeDigit b r y + carryInto b r y : ℕ) : ℤ)
      (Ends.setTo ((0 : ℕ) : ℤ) ⟨((placeDigit b r y + carryInto b r y : ℕ) : ℤ), _, ?_, hstep⟩)
    rw [carryInto, if_pos hlt]
    rfl
  · -- A carry out of this place, so the carry into it was 1 and stays: mem[Cur + Place] := 0
    have hlt : ¬ placeDigit b r y + carryInto b r y < b := by simp at hc; omega
    rw [if_neg hlt] at hstep
    refine Ends.storeTo (cur + (len - (r + 1))) ((0 : ℕ) : ℤ)
      ⟨((placeDigit b r y + carryInto b r y : ℕ) : ℤ), _, ?_, hstep⟩
    rw [carryInto, if_neg hlt, show carryInto b r y = 1 by omega]
    rfl

/-- **One row**: the loop over the places writes the row of y + 1 to the len cells from cur, from
the row of y in the len cells from prev. -/
theorem digitsInner_spec (std : Std lim) (hb : 2 ≤ b) (hbw : (b : ℤ) ≤ lim.word)
    (hcur : cur + len ≤ lim.space) (hprev : prev + len ≤ cur)
    (hrow : ∀ q < len, μ (prev + q) = (placeDigit b (len - 1 - q) y : ℕ)) {x₀ : ℤ}
    (done : ∀ (c x : ℤ) (μ' : ℕ → ℤ),
      (∀ q < len, μ' (cur + q) = (placeDigit b (len - 1 - q) (y + 1) : ℕ)) →
      SameOutside μ μ' cur len → Q ⟨frame [n, b, len, dst, row, cur, prev, 0, c, x], μ'⟩)
    (hT : 26 * len + 4 ≤ T) :
    Ends lim P d digitsInner ⟨frame [n, b, len, dst, row, cur, prev, len, 1, x₀], μ⟩ T Q := by
  have h100 := std.const_le
  -- while 0 < Place
  refine Ends.whileConst (Inv μ n b len dst row cur prev y) len digitsPlace.blockCost ?start ?round
    ?done
    (by simp [digitsPlace]; omega)
  case start => exact ⟨x₀, μ, rfl, fun j hj => absurd hj (by omega), .refl⟩
  case round =>
    intro r σ hr h
    have hplace := digitsPlace_spec (P := P) (d := d) std hb hbw hcur hprev hrow hr h
    obtain ⟨x, μ', rfl, -⟩ := h
    exact ⟨by light_side, by light_side, hplace⟩
  case done =>
    rintro _ ⟨x, μ', rfl, hcells, same⟩
    refine ⟨by light_side, by light_side, ?_⟩
    have hdone := done (carryInto b len y) x μ' (fun q hq => ?_) same
    · simpa using hdone
    · rw [← hcells (len - 1 - q) (by omega), show len - 1 - (len - 1 - q) = q by omega]

/-! ## The loop over the rows -/

/-- The state after the rows 0, …, i have been written: they stand in the table, and no cell outside
the table has changed. -/
def RowsDone (μ : ℕ → ℤ) (n b len dst i : ℕ) (σ : State) : Prop :=
  ∃ (p c x : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [n, b, len, dst, (i + 1 : ℕ), (dst + (i + 1) * len : ℕ),
      (dst + i * len : ℕ), p, c, x], μ'⟩ ∧
    (∀ y < i + 1, ∀ q < len, μ' (dst + y * len + q) = (placeDigit b (len - 1 - q) y : ℕ)) ∧
    SameOutside μ μ' dst (n * len)

/-- The time of one round of the loop over the rows. -/
def tRow (len : ℕ) : ℕ := 26 * len + 18

/-- **One round of the loop over the rows** writes row `i + 1`, the digits of `i + 1`, from row
`i`. -/
theorem digitsRow_spec (std : Std lim) (hb : 2 ≤ b) (hbw : (b : ℤ) ≤ lim.word)
    (hsp : dst + n * len ≤ lim.space) (hnw : (n : ℤ) ≤ lim.word) {i : ℕ} (hi : i + 1 < n)
    {σ : State} (h : RowsDone μ n b len dst i σ) :
    Ends lim P d digitsRow σ (tRow len) (RowsDone μ n b len dst (i + 1)) := by
  obtain ⟨p, c, x, μ', rfl, hrows, same⟩ := h
  light_facts std
  have hroom : (i + 1) * len + len ≤ n * len := Nat.mul_add_le_mul hi le_rfl
  have hsucc : (i + 1) * len = i * len + len := Nat.succ_mul i len
  unfold digitsRow tRow
  -- Place := len; Carry := 1
  light_set len
  light_set 1
  -- while 0 < Place
  refine Ends.next _ (digitsInner_spec (y := i) std hb hbw (by omega) (by omega)
    (fun q hq => hrows i (by omega) q hq) ?_ le_rfl)
  intro c' x' μ'' hnew same'
  -- Row := Row + 1; Prev := Cur; Cur := Cur + len
  light_set (i + 1 + 1 : ℕ)
  light_set (dst + (i + 1) * len : ℕ)
  light_set (dst + (i + 1 + 1) * len : ℕ) using Nat.succ_mul
  refine ⟨_, _, _, _, rfl, fun y hy q hq => ?_,
      same.trans (same'.mono (by omega) (by omega))⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hy with hy | rfl
  · -- An earlier row lies before the cells that were written.
    have hbefore : y * len + len ≤ (i + 1) * len := Nat.mul_add_le_mul hy le_rfl
    rw [same' _ (Or.inl (by omega))]
    exact hrows y hy q hq
  · exact hnew q hq

/-- **Row 0** is zero. -/
theorem digitsZero_spec (std : Std lim) (hsp : dst + len ≤ lim.space)
    (done : Q ⟨frame [n, b, len, dst, 0, 0, 0, len], wrote μ dst (fun _ => 0) len⟩)
    (hT : 13 * len + 4 ≤ T) :
    Ends lim P d digitsZero ⟨frame [n, b, len, dst], μ⟩ T Q := by
  light_facts std
  -- while Place < len
  refine Ends.whileBlock (fun q σ => σ =
    ⟨frame [n, b, len, dst, 0, 0, 0, q], wrote μ dst (fun _ => 0) q⟩) len ?start ?round ?done
  case start =>
    -- The place starts at 0.
    rw [wrote_zero, ← frame_append_zeros _ 4]
    rfl
  case round =>
    rintro q _ hq rfl
    -- mem[dst + Place] := 0; Place := Place + 1
    exact ⟨by light_side, by light_side, by light_side,
      by simp [update_frame_setLocal, ← wrote_succ]⟩
  case done =>
    rintro _ rfl
    exact ⟨by light_side, by light_side, done⟩

end Digits

variable {μ : ℕ → ℤ} {n b len dst : ℕ}

/-- **digits** writes the table of digits and changes nothing else. -/
theorem digits_spec (std : Std lim) (hsp : dst + n * len ≤ lim.space) (hb : 2 ≤ b)
    (hbw : (b : ℤ) ≤ lim.word) (hnw : (n : ℤ) ≤ lim.word) :
    Ends lim P d digitsBody ⟨frame [n, b, len, dst], μ⟩ (60 * ((n + 1) * (len + 1))) fun σ' =>
      (∀ x < n, SegN σ'.mem (dst + x * len) (ThreeSumApsp.digitList b len (x % b ^ len))) ∧
        SameOutside μ σ'.mem dst (n * len) := by
  light_facts std
  -- if 0 < n
  refine Ends.iteLast (fun hpos => ?_) fun hzero => Ends.skip
    ⟨fun x hx => absurd hx (by simp at hzero; omega), .refl⟩
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by simp at hpos; omega⟩
  have hlen : (t + 1) * len = t * len + len := Nat.succ_mul t len
  -- Row 0.
  refine Ends.next _ (digitsZero_spec std (by omega) ?_ le_rfl) (by simp; ring_nf; omega)
  -- Row := 1; Prev := dst; Cur := dst + len, written as the invariant at i = 0 has them
  light_set (0 + 1 : ℕ)
  light_set (dst + 0 * len : ℕ)
  light_set (dst + (0 + 1) * len : ℕ)
  -- while Row < n; the n - 1 rounds take (n - 1) (26 len + 22) steps
  refine Ends.whileConst (RowsDone μ (t + 1) b len dst) t (tRow len) ?start ?round ?done
    (by simp [tRow]; ring_nf; omega)
  case start =>
    refine ⟨len, 0, 0, wrote μ dst (fun _ => 0) len, ?_, fun y hy q hq => ?_,
      sameOutside_wrote (hlen ▸ Nat.le_add_left ..)⟩
    · -- The carry and the digit start at 0.
      rw [← frame_append_zeros _ 2]
      rfl
    · obtain rfl : y = 0 := by omega
      rw [Nat.zero_mul, Nat.add_zero, wrote_done hq]
      simp [placeDigit]
  case round =>
    intro i σ hi h
    have hrow := digitsRow_spec (P := P) (d := d) std hb hbw hsp hnw (by omega) h
    obtain ⟨p, c, x, μ', rfl, -⟩ := h
    exact ⟨by light_side, by light_side, hrow⟩
  case done =>
    rintro _ ⟨p, c, x, μ', rfl, hrows, same⟩
    refine ⟨by light_side, by light_side, fun y hy q hq => ?_, same⟩
    have hq' : q < len := by simpa [ThreeSumApsp.digitList] using hq
    rw [List.getElem_map, getElem_digitList hq']
    exact hrows y hy q hq'

/-- **The specification that the callers of digits assume.** -/
theorem digits_entry (std : Std lim) (hP : P[pDigits]? = some digitsBody) {c : ℕ} (hc : 60 ≤ c) :
    DigitsSpec lim P c :=
  fun _ _ _ _ _ hsp hb hbw hnw _ _ => .mono_const (.of_body hP (digits_spec std hsp hb hbw hnw)) hc

end Light.Sec2

end
end

section

/-!
# The table of subsets

Section 2.3.4: "We fix K₀² ≤ K distinct subsets of {1, …, L} of size m, one for each block product
of the grid, the same in every tile."  Section 2.4.4 counts the time to "list the K₀² subsets".
subsets(L, m, KK, mask), which is called with KK = K₀², writes the first KK masks of the enumeration
`Spec.unrank`, one after the other, as 0/1 cells from mask.  Row 0 is m ones followed by zeros
(`firstRow_spec`).  Each further row is made from the row before it: one pass from the end of the
old row finds the last 1 that is followed by a 0 (`scan_spec`), and one pass writes the new row
(`write_spec`).  There is no arithmetic on the entries, and a row takes O(L) steps.  What the two
passes compute is described without a program by `scanAt` and `newCell`, with the facts
`bit_unrank_succ` and `scanAt_fits`; here each pass is connected with this description,
`tableRow_spec` treats one row, and `subsetTable_spec` runs through the rows.  `subsets_entry` is
the specification that the callers of the procedure assume.
-/

@[expose] public section

open ThreeSumApsp.Spec.Subsets

namespace Light.Sec2.Subsets

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The program -/

/-- The local variables of subsets: Levels = L, Size = m, Rows = KK, Table = mask (the arguments);
Row is the number of the current row and Addr its address; Phase, Ones and Pos are the state of the
scan (phase, number of ones at the end, position found); Cell is the counter of the inner loops. -/
abbrev Levels : ℕ := 0
@[inherit_doc Levels] abbrev Size : ℕ := 1
@[inherit_doc Levels] abbrev Rows : ℕ := 2
@[inherit_doc Levels] abbrev Table : ℕ := 3
@[inherit_doc Levels] abbrev Row : ℕ := 4
@[inherit_doc Levels] abbrev Addr : ℕ := 5
@[inherit_doc Levels] abbrev Phase : ℕ := 6
@[inherit_doc Levels] abbrev Ones : ℕ := 7
@[inherit_doc Levels] abbrev Pos : ℕ := 8
@[inherit_doc Levels] abbrev Cell : ℕ := 9

/-- One cell of the first row: 1 for the first m cells, then 0. -/
def firstRowRound : Stmt :=
  .ite (v Cell <' v Size) (.store (v Addr +' v Cell) (k 1)) (.store (v Addr +' v Cell) (k 0))

/-- The first row: m ones, then zeros. -/
def firstRowLoop : Stmt := .for Cell (v Levels) firstRowRound

/-- One round of the scan: the cell number Cell from the end of the row before the current one. -/
def scanRound : Stmt :=
  .ite (v Phase <' k 1)
    (.ite (M (v Addr -' k 1 -' v Cell) <' k 1) (.set Phase (k 1)) (.set Ones (v Ones +' k 1)))
    (.ite (v Phase <' k 2)
      (.ite (M (v Addr -' k 1 -' v Cell) <' k 1) .skip
        (.set Phase (k 2) ;; .set Pos (v Levels -' k 1 -' v Cell)))
      .skip)

/-- The scan of the row before the current one, from its end. -/
def scanLoop : Stmt :=
  .set Phase (k 0) ;; .set Ones (k 0) ;; .set Pos (k 0) ;; .for Cell (v Levels) scanRound

/-- One cell of the new row, from the row before it and the result of the scan. -/
def writeRound : Stmt :=
  .ite (v Cell <' v Pos) (.store (v Addr +' v Cell) (M (v Addr -' v Levels +' v Cell)))
    (.ite (v Cell <' v Pos +' k 1) (.store (v Addr +' v Cell) (k 0))
      (.ite (v Cell <' v Pos +' k 2 +' v Ones) (.store (v Addr +' v Cell) (k 1))
        (.store (v Addr +' v Cell) (k 0))))

/-- The new row, from the row before it and the result of the scan. -/
def writeLoop : Stmt := .for Cell (v Levels) writeRound

/-- A further row, from the row before it. -/
def nextRow : Stmt := scanLoop ;; writeLoop

/-- One round of the loop over the rows. -/
def tableRow : Stmt :=
  .ite (v Row <' k 1) firstRowLoop nextRow ;;
  .set Row (v Row +' k 1) ;; .set Addr (v Addr +' v Levels)

/-- subsets(L, m, KK, mask). -/
def subsetTableBody : Stmt :=
  .set Row (k 0) ;; .set Addr (v Table) ;; .while (v Row <' v Rows) tableRow

/-! ## The three passes -/

/-- The list of the local variables. -/
abbrev locals (L m KK mask s a : ℕ) (S : Scan) (j : ℤ) : List ℤ :=
  [L, m, KK, mask, s, a, S.phase, S.ones, S.pos, j]

/-- The row of L cells that ends just before the address a. -/
abbrev prevRow (μ : ℕ → ℤ) (a L : ℕ) : ℕ → ℤ := fun q => μ (a - L + q)

/-- The row that the writing pass forms from the row before the address a and the result S of its
scan. -/
abbrev newRow (μ : ℕ → ℤ) (a L : ℕ) (S : Scan) : ℕ → ℤ := fun r => newCell S (prevRow μ a L r) r

variable {μ : ℕ → ℤ} {L m KK mask s a : ℕ} {S : Scan} {j₀ : ℤ} {T : ℕ} {Q : State → Prop}

/-- **The first row**: the pass writes m ones and then zeros to the L cells from a. -/
theorem firstRow_spec (std : Std lim) (ha : a + L ≤ lim.space)
    (done : Q ⟨frame (locals L m KK mask s a S L), wrote μ a (fun r => if r < m then 1 else 0) L⟩)
    (hT : 17 * L + 6 ≤ T) :
    Ends lim P d firstRowLoop ⟨frame (locals L m KK mask s a S j₀), μ⟩ T Q := by
  light_facts std
  -- for Cell < L
  refine Ends.forFrame (fun j μ' => μ' = wrote μ a (fun r => if r < m then 1 else 0) j) L
    wrote_zero.symm ?round (fun μ' h => h ▸ done) (hT := by simp [firstRowRound]; omega)
  rintro j _ hj rfl
  unfold firstRowRound
  -- if Cell < m then mem[Addr + Cell] := 1 else mem[Addr + Cell] := 0
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_)
  · light_store (a + j) 1
    exact ⟨rfl, by rw [← wrote_succ, if_pos (by simpa using hc)]⟩
  · light_store (a + j) 0
    exact ⟨rfl, by rw [← wrote_succ, if_neg (by simpa using hc)]⟩

/-- One round of the scan does to the local variables what `scanStep` says of the cell number j from
the end of the row of L cells that ends just before the address a. -/
theorem scanRound_runs (std : Std lim) (hLa : L ≤ a) (ha : a ≤ lim.space) {j : ℕ} (hj : j < L)
    (hones : 0 ≤ S.ones ∧ S.ones ≤ j) :
    scanRound.Runs lim ⟨frame (locals L m KK mask s a S j), μ⟩ fun σ' => σ' =
      ⟨frame (locals L m KK mask s a (scanStep (μ (a - 1 - j)) ((L : ℤ) - 1 - j) S) j), μ⟩ := by
  light_facts std
  have haddr : ((a : ℤ) - 1 - j).toNat = a - 1 - j := by omega
  unfold scanRound scanStep
  by_cases hcount : S.phase < 1
  · -- Phase 0: a zero ends the counting, a one is counted.
    rw [if_pos hcount]
    refine .ite_pos ?_
    by_cases hx : μ (a - 1 - j) < 1
    · rw [if_pos hx]
      exact .ite_pos ⟨by light_side, by simp [update_frame_setLocal]⟩ (by simpa [haddr] using hx)
    · rw [if_neg hx]
      exact .ite_neg ⟨by light_side, by simp [update_frame_setLocal]⟩ (by simpa [haddr] using hx)
  · rw [if_neg hcount]
    refine .ite_neg ?_
    by_cases hpass : S.phase < 2
    · -- Phase 1: a zero is passed, a one is what the scan looks for.
      rw [if_pos hpass]
      refine .ite_pos ?_
      by_cases hx : μ (a - 1 - j) < 1
      · rw [if_pos hx]
        exact .ite_pos ⟨trivial, rfl⟩ (by simpa [haddr] using hx)
      · rw [if_neg hx]
        exact .ite_neg ⟨by light_side, by simp [update_frame_setLocal]⟩ (by simpa [haddr] using hx)
    · -- Phase 2: nothing is left to do.
      rw [if_neg hpass]
      exact .ite_neg ⟨trivial, rfl⟩

/-- **The scan** of the row of L cells that ends just before the address a changes no cell and
leaves its result in the local variables. -/
theorem scan_spec (std : Std lim) (hLa : L ≤ a) (ha : a ≤ lim.space)
    (done : Q ⟨frame (locals L m KK mask s a (scanAt (prevRow μ a L) L L) L), μ⟩)
    (hT : 33 * L + 12 ≤ T) :
    Ends lim P d scanLoop ⟨frame (locals L m KK mask s a S j₀), μ⟩ T Q := by
  light_facts std
  -- Phase := 0; Ones := 0; Pos := 0
  light_set 0
  light_set 0
  light_set 0
  -- for Cell < L
  refine Ends.for (fun j σ =>
      σ = ⟨frame (locals L m KK mask s a (scanAt (prevRow μ a L) L j) j), μ⟩)
    L _ ?start (fun j σ hj _ hσ => Ends.block ?round le_rfl) ?done ?bound
    (hT := by simp [scanRound]; omega)
  case start => simp [update_frame_setLocal, scanAt]
  case round =>
    subst hσ
    refine (scanRound_runs std hLa ha hj (scanAt_ones_le _ L j)).mono ?_
    rintro _ rfl
    rw [scanAt, prevRow, show a - L + (L - 1 - j) = a - 1 - j by omega]
    simp [update_frame_setLocal]
  case done => exact fun _ _ h => h ▸ done
  case bound => exact fun j _ _ _ h => h ▸ by light_side

/-- **The writing pass** writes the new row to the L cells from a, from the row of L cells before
it and the result S of the scan. -/
theorem write_spec (std : Std lim) (hLa : L ≤ a) (ha : a + L ≤ lim.space)
    (hS : S.Fits L) (done : Q ⟨frame (locals L m KK mask s a S L), wrote μ a (newRow μ a L S) L⟩)
    (hT : 31 * L + 6 ≤ T) :
    Ends lim P d writeLoop ⟨frame (locals L m KK mask s a S j₀), μ⟩ T Q := by
  light_facts std
  unfold Scan.Fits at hS
  -- for Cell < L
  refine Ends.forFrame (fun j μ' => μ' = wrote μ a (newRow μ a L S) j) L wrote_zero.symm
    ?round (fun μ' h => h ▸ done) (hT := by simp [writeRound]; omega)
  rintro j _ hj rfl
  -- The cell of the old row has not been overwritten.
  have haddr : ((a : ℤ) - L + j).toNat = a - L + j := by omega
  have hold : wrote μ a (newRow μ a L S) j (a - L + j) = μ (a - L + j) :=
    wrote_rest (Or.inl (by omega))
  unfold writeRound
  rw [← wrote_succ, newRow, newCell]
  -- if Cell < Pos then mem[Addr + Cell] := mem[Addr - L + Cell] else if Cell < Pos + 1 then 0
  -- else if Cell < Pos + 2 + Ones then 1 else 0: the four cases of newCell
  refine Ends.iteLast (fun c₁ => ?_) fun c₁ => Ends.iteLast (fun c₂ => ?_) fun c₂ =>
    Ends.iteLast (fun c₃ => ?_) fun c₃ => ?_
  · light_store (a + j) (μ (a - L + j)) using haddr, hold
    exact ⟨rfl, by rw [if_pos (by simpa using c₁)]⟩
  · light_store (a + j) 0
    exact ⟨rfl, by rw [if_neg (by simpa using c₁), if_pos (by simpa using c₂)]⟩
  · light_store (a + j) 1
    exact ⟨rfl, by
      rw [if_neg (by simpa using c₁), if_neg (by simpa using c₂), if_pos (by simpa using c₃)]⟩
  · light_store (a + j) 0
    exact ⟨rfl, by
      rw [if_neg (by simpa using c₁), if_neg (by simpa using c₂), if_neg (by simpa using c₃)]⟩

/-- **A further row**: the two passes write the new row to the L cells from a, from the row of L
cells before it, if the result of the scan leaves room. -/
theorem nextRow_spec (std : Std lim) (hLa : L ≤ a) (ha : a + L ≤ lim.space)
    (hroom : (scanAt (prevRow μ a L) L L).Fits L)
    (done : Q ⟨frame (locals L m KK mask s a (scanAt (prevRow μ a L) L L) L),
      wrote μ a (newRow μ a L (scanAt (prevRow μ a L) L L)) L⟩)
    (hT : 64 * L + 18 ≤ T) :
    Ends lim P d nextRow ⟨frame (locals L m KK mask s a S j₀), μ⟩ T Q :=
  Ends.next _ (scan_spec std hLa (by omega) (write_spec std hLa ha hroom done (by omega)) le_rfl)

/-! ## The loop over the rows -/

/-- The state before row number s is written: the rows before it stand in the table, and no cell
outside the table has changed. -/
def RowsDone (μ : ℕ → ℤ) (L m KK mask s : ℕ) (σ : State) : Prop :=
  ∃ (S : Scan) (j : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame (locals L m KK mask s (mask + s * L) S j), μ'⟩ ∧
    (∀ t < s, SegB μ' (mask + t * L) (Spec.unrank L m t)) ∧ SameOutside μ μ' mask (KK * L)

/-- The time of one round of the loop over the rows. -/
def tRow (L : ℕ) : ℕ := 64 * L + 30

/-- The end of a round: row number s has been written, and the number and the address of the row
move on. -/
private theorem rowDone_spec (std : Std lim) (hmask : mask + KK * L ≤ lim.space)
    (hKK : (KK : ℤ) ≤ lim.word) (hs : s < KK) {μ' : ℕ → ℤ} {f : ℕ → ℤ} {j : ℤ}
    (hrows : ∀ t < s, SegB μ' (mask + t * L) (Spec.unrank L m t))
    (same : SameOutside μ μ' mask (KK * L))
    (hf : ∀ r < L, f r = bit ((Spec.unrank L m s).getD r false))
    (hT : 8 ≤ T := by light_time) :
    Ends lim P d (.set Row (v Row +' k 1) ;; .set Addr (v Addr +' v Levels))
      ⟨frame (locals L m KK mask s (mask + s * L) S j), wrote μ' (mask + s * L) f L⟩ T
      (RowsDone μ L m KK mask (s + 1)) := by
  light_facts std
  have hroom : s * L + L ≤ KK * L := Nat.mul_add_le_mul hs le_rfl
  -- Row := Row + 1; Addr := Addr + L
  light_set (s + 1 : ℕ)
  light_set (mask + (s + 1) * L : ℕ) using Nat.succ_mul
  refine ⟨S, j, _, rfl, fun t ht => ?_,
      same.trans ((sameOutside_wrote le_rfl).mono (by omega) (by omega))⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
  · -- An earlier row lies before the cells that were written.
    have hbefore : t * L + L ≤ s * L := Nat.mul_add_le_mul ht le_rfl
    refine Seg.of_sameOutside (hrows t ht) (sameOutside_wrote le_rfl) (Or.inl ?_)
    rw [List.length_map, Spec.length_unrank]
    omega
  · -- The new row.
    intro r hr
    rw [List.length_map, Spec.length_unrank] at hr
    rw [wrote_done hr, hf r hr, List.getElem_map,
      List.getD_eq_getElem _ _ (by rwa [Spec.length_unrank])]
    rfl

/-- **One round of the loop over the rows** writes row number `s`, the mask number `s`. -/
theorem tableRow_spec (std : Std lim) (hmask : mask + KK * L ≤ lim.space) (hm : m ≤ L)
    (hKK : KK ≤ L.choose m) (hKL : ((KK + L : ℕ) : ℤ) ≤ lim.word) (hs : s < KK) {σ : State}
    (h : RowsDone μ L m KK mask s σ) :
    Ends lim P d tableRow σ (tRow L) (RowsDone μ L m KK mask (s + 1)) := by
  obtain ⟨S, j, μ', rfl, hrows, same⟩ := h
  light_facts std
  push_cast at hKL
  have hroom : s * L + L ≤ KK * L := Nat.mul_add_le_mul hs le_rfl
  unfold tableRow tRow
  -- if Row < 1
  refine Ends.iteThen (fun hc => ?_) (fun hc => ?_)
  · -- The first row.
    obtain rfl : s = 0 := by simp at hc; omega
    refine Ends.next _ (firstRow_spec std (by omega) ?_ le_rfl)
    exact rowDone_spec std hmask (by omega) hs hrows same fun r hr => (bit_unrank_zero hm hr).symm
  · -- A further row, from the row before it.
    obtain ⟨p, rfl⟩ : ∃ p, s = p + 1 := ⟨s - 1, by simp at hc; omega⟩
    have hsucc : (p + 1) * L = p * L + L := Nat.succ_mul p L
    have hprev : ∀ q < L, prevRow μ' (mask + (p + 1) * L) L q
        = bit ((Spec.unrank L m p).getD q false) := fun q hq => by
      rw [prevRow, show mask + (p + 1) * L - L + q = mask + p * L + q by omega]
      exact SegB.get (hrows p (by omega)) (by rwa [Spec.length_unrank])
    have hnext : p + 1 < L.choose m := by omega
    refine Ends.next _ (nextRow_spec std (by omega) (by omega) (scanAt_fits hnext hprev) ?_ le_rfl)
    exact rowDone_spec std hmask (by omega) hs hrows same fun r hr =>
      (bit_unrank_succ hnext hprev hr).symm

/-- **subsets** writes the table and changes nothing else. -/
theorem subsetTable_spec (std : Std lim) (hmask : mask + KK * L ≤ lim.space) (hm : m ≤ L)
    (hKK : KK ≤ L.choose m) (hKL : ((KK + L : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d subsetTableBody ⟨frame [L, m, KK, mask], μ⟩ (64 * ((KK + 1) * (L + 1))) fun σ' =>
      (∀ s < KK, SegB σ'.mem (mask + s * L) (Spec.unrank L m s)) ∧
        SameOutside μ σ'.mem mask (KK * L) := by
  light_facts std
  -- Row := 0; Addr := mask
  light_set 0
  light_set mask
  -- while Row < KK; the KK rounds take KK (64 L + 34) steps
  refine Ends.whileConst (RowsDone μ L m KK mask) KK (tRow L) ?start ?round ?done
    (by simp [tRow]; ring_nf; omega)
  case start =>
    refine ⟨⟨0, 0, 0⟩, 0, μ, ?_, fun t ht => absurd ht (by omega), .refl⟩
    -- The state of the scan and the counter of the inner loops start at 0.
    simp only [setLocal, Nat.zero_mul, Nat.add_zero]
    rw [← frame_append_zeros _ 4]
    rfl
  case round =>
    intro s σ hs h
    have hrow := tableRow_spec (P := P) (d := d) std hmask hm hKK hKL hs h
    obtain ⟨S, j, μ', rfl, -⟩ := h
    push_cast at hKL
    exact ⟨by light_side, by light_side, hrow⟩
  case done =>
    rintro _ ⟨S, j, μ', rfl, hrows, same⟩
    push_cast at hKL
    exact ⟨by light_side, by light_side, hrows, same⟩

end Light.Sec2.Subsets

namespace Light.Sec2

open ThreeSumApsp Subsets

variable {lim : Limits} {P : Program}

/-- **The specification that the callers of subsets assume.** -/
theorem subsets_entry (std : Std lim) (hP : P[pSubsets]? = some subsetTableBody) {c : ℕ}
    (hc : 64 ≤ c) : SubsetsSpec lim P c :=
  fun _ _ _ _ _ hmask hm hKK hKL _ _ =>
    .mono_const (.of_body hP (subsetTable_spec std hmask hm hKK hKL)) hc

end Light.Sec2

end
end

section

/-!
# The tile and the output string of each wanted position

Section 2.4.4: "Each wanted position (I, J) ∈ W lies in one tile T and is indexed by one output
string of T".  For the i-th wanted position (I, J) the routine wanted(w, L, Lo, N, K0, nB, aWI, aWJ,
band, dig3, mask, tid) writes the number BAND[I] · nB + BAND[J] of its tile to tid + i, the code
Spec.outCodeOfPos L m I J of its output string to tid + w + i, and the L digits of the code to
tid + 2 w + i L.  The code is formed by Horner's rule in base 10 while walking the mask of the
subset number BLOCK[I] · K₀ + BLOCK[J]: digit 9 at a level of the subset, and otherwise 3 x + y for
the next base-3 digits x, y of the offsets of I and J.  O(L) steps for each position.

In the paper's letters (Sections 2.3.3 and 2.3.4): D = 4^m, N₀ = 3^(L-m) is the side of a block,
K₀ = ⌊√binom(L, m)⌋ is the number of blocks along the side of a tile, and the offset of I is
I mod N₀, the place of I within its block.

A round of the loop over the positions has three parts, each with its lemma: `prepBlock_ends` (the
position, its tile and the three addresses), `levelLoop_ends` (the walk along the mask; one level is
`levelRound_ends`) and `finishBlock_ends` (the tile and the code are stored).  `wantedRound_ends`
puts them together, `wantedBody_ends` is the loop, and `wanted_entry` is the result for the callers:
a call of procedure `pWanted` does what `WantedSpec` says.
-/

@[expose] public section

namespace Light.Sec2.Wanted

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The program -/

namespace Local

/-- The number w of wanted positions. -/
abbrev WW : ℕ := 0
/-- The number L of levels. -/
abbrev LL : ℕ := 1
/-- Lo = L - m, the number of base-3 digits of an offset. -/
abbrev LO : ℕ := 2
/-- The size N. -/
abbrev NN : ℕ := 3
/-- K₀, the number of blocks along the side of a tile. -/
abbrev KK : ℕ := 4
/-- The number nB of bands. -/
abbrev NB : ℕ := 5
/-- The rows of the wanted positions. -/
abbrev AWI : ℕ := 6
/-- The columns of the wanted positions. -/
abbrev AWJ : ℕ := 7
/-- The table BAND, followed by the table BLOCK. -/
abbrev BAND : ℕ := 8
/-- The base-3 digits of the offsets. -/
abbrev DIG3 : ℕ := 9
/-- The masks of the subsets. -/
abbrev MASK : ℕ := 10
/-- Where the numbers of the tiles, the codes and the digits are written. -/
abbrev TID : ℕ := 11
/-- The number i of the position. -/
abbrev CI : ℕ := 12
/-- The row I. -/
abbrev PI : ℕ := 13
/-- The column J. -/
abbrev PJ : ℕ := 14
/-- The address of the mask. -/
abbrev AM : ℕ := 15
/-- The address of the next digit of the offset of I. -/
abbrev AI : ℕ := 16
/-- The address of the next digit of the offset of J. -/
abbrev AJ : ℕ := 17
/-- The number formed so far. -/
abbrev ACC : ℕ := 18
/-- The level. -/
abbrev LEV : ℕ := 19
/-- The address of the row of digits. -/
abbrev ROW : ℕ := 20
/-- The digit. -/
abbrev DIG : ℕ := 21
/-- The number of the tile. -/
abbrev TILE : ℕ := 22

end Local

open Local

/-- The digit is stored and appended to the number, and the level moves on. -/
def levelTail : Stmt :=
  .store (v ROW +' v LEV) (v DIG) ;;
  .set ACC (v ACC *' k 10 +' v DIG) ;;
  .set LEV (v LEV +' k 1)

/-- The digit of the level: 9 at a level of the subset, and otherwise 3 x + y for the next digits
x, y of the two offsets. -/
def levelDigit : Stmt :=
  .ite (M (v AM +' v LEV) <' k 1)
    (.set DIG (k 3 *' M (v AI) +' M (v AJ)) ;; .set AI (v AI +' k 1) ;; .set AJ (v AJ +' k 1))
    (.set DIG (k 9))

/-- One level of the walk along the mask. -/
def levelRound : Stmt :=
  levelDigit ;; levelTail

/-- The walk along the mask. -/
def levelLoop : Stmt :=
  .while (v LEV <' v LL) levelRound

/-- Before the walk: the position, the number of its tile, and the three addresses. -/
def prepBlock : Stmt :=
  .set PI (M (v AWI +' v CI)) ;; .set PJ (M (v AWJ +' v CI)) ;;
  .set TILE (M (v BAND +' v PI) *' v NB +' M (v BAND +' v PJ)) ;;
  .set AM (v MASK +' (M (v BAND +' v NN +' v PI) *' v KK +' M (v BAND +' v NN +' v PJ)) *' v LL) ;;
  .set AI (v DIG3 +' v PI *' v LO) ;; .set AJ (v DIG3 +' v PJ *' v LO) ;;
  .set ACC (k 0) ;; .set LEV (k 0)

/-- After the walk: the number of the tile and the code are stored, and the counters move on. -/
def finishBlock : Stmt :=
  .store (v TID +' v CI) (v TILE) ;;
  .store (v TID +' v WW +' v CI) (v ACC) ;;
  .set CI (v CI +' k 1) ;; .set ROW (v ROW +' v LL)

/-- wanted(w, L, Lo, N, K0, nB, aWI, aWJ, band, dig3, mask, tid). -/
def wantedBody : Stmt :=
  .set CI (k 0) ;; .set ROW (v TID +' v WW +' v WW) ;;
  .while (v CI <' v WW) (prepBlock ;; levelLoop ;; finishBlock)

/-- The time of wanted. -/
def tWanted (w L : ℕ) : ℕ := w * (42 * L + 86) + 12

/-- The twelve arguments of wanted. -/
structure Args where
  /-- The number of wanted positions. -/
  w : ℕ
  /-- The number of levels. -/
  L : ℕ
  /-- The number of base-3 digits of an offset. -/
  Lo : ℕ
  /-- The size. -/
  N : ℕ
  /-- The number of blocks along the side of a tile. -/
  K₀ : ℕ
  /-- The number of bands. -/
  nB : ℕ
  /-- The rows of the wanted positions. -/
  aWI : ℕ
  /-- The columns of the wanted positions. -/
  aWJ : ℕ
  /-- The tables BAND and BLOCK. -/
  band : ℕ
  /-- The base-3 digits of the offsets. -/
  dig3 : ℕ
  /-- The masks. -/
  mask : ℕ
  /-- The output. -/
  tid : ℕ

/-- The state of wanted: the arguments, the number i of the position, the address row of its row of
digits, and what the other locals hold. -/
abbrev wstate (a : Args) (i : ℕ) (pI pJ am aI aJ acc lev : ℤ) (row : ℕ) (dig tile : ℤ)
    (μ : ℕ → ℤ) : State :=
  ⟨frame [a.w, a.L, a.Lo, a.N, a.K₀, a.nB, a.aWI, a.aWJ, a.band, a.dig3, a.mask, a.tid, i, pI, pJ,
    am, aI, aJ, acc, lev, row, dig, tile], μ⟩

/-! ## The walk along one mask -/

/-- What the walk along one mask needs: the mask `mk` at `am`, with `m` levels in the subset and
`Lo` outside it, and the base-3 digits `rI` and `rJ` of the two offsets at `aI` and `aJ`, all below
the row of digits that it writes. -/
structure LevelPre (lim : Limits) (μ : ℕ → ℤ) (m : ℕ) (mk : List Bool) (rI rJ : List ℕ)
    (L Lo am aI aJ row : ℕ) : Prop where
  len : mk.length = L
  cntIn : mk.count true = m
  cnt : mk.count false = Lo
  hmk : ∀ l < L, μ (am + l) = if mk.getD l false then 1 else 0
  segI : SegN μ aI rI
  segJ : SegN μ aJ rJ
  lenI : rI.length = Lo
  lenJ : rJ.length = Lo
  ltI : ∀ x ∈ rI, x < 3
  ltJ : ∀ x ∈ rJ, x < 3
  am_le : am + L ≤ row
  aI_le : aI + Lo ≤ row
  aJ_le : aJ + Lo ≤ row
  row_le : row + L ≤ lim.space
  pow_le : ((10 ^ (L + 1) : ℕ) : ℤ) ≤ lim.word

variable {μ μ' : ℕ → ℤ} {m : ℕ} {mk : List Bool} {rI rJ : List ℕ} {L Lo am aI aJ row l : ℕ}

/-- The order of the regions of the memory. -/
theorem LevelPre.sizes (pre : LevelPre lim μ m mk rI rJ L Lo am aI aJ row) :
    am + L ≤ row ∧ aI + Lo ≤ row ∧ aJ + Lo ≤ row ∧ row + L ≤ lim.space :=
  ⟨pre.am_le, pre.aI_le, pre.aJ_le, pre.row_le⟩

/-- The number of levels outside the subset among the first `l` levels: so many digits of each
offset have been used. -/
def usedAt (mk : List Bool) (l : ℕ) : ℕ := (mk.take l).count false

/-- The number formed by Horner's rule from the first `l` digits of the output string. -/
def accAt (m : ℕ) (mk : List Bool) (rI rJ : List ℕ) (l : ℕ) : ℕ :=
  ThreeSumApsp.ofDigitList 10 ((Spec.outDigits m mk rI rJ).take l)

/-- The digit of the output string at level `l`. -/
def digitAt (m : ℕ) (mk : List Bool) (rI rJ : List ℕ) (l : ℕ) : ℕ :=
  (Spec.outDigits m mk rI rJ).getD l 0

/-- The first l digits have been written, and nothing else has changed. -/
structure LevelMem (μ μ' : ℕ → ℤ) (m : ℕ) (mk : List Bool) (rI rJ : List ℕ) (L row l : ℕ) :
    Prop where
  done : SegN μ' row ((Spec.outDigits m mk rI rJ).take l)
  rest : SameOutside μ μ' row L

/-- One more digit is written. -/
theorem LevelMem.write (h : LevelMem μ μ' m mk rI rJ L row l) (hlen : mk.length = L) (hl : l < L) :
    LevelMem μ (Function.update μ' (row + l) (digitAt m mk rI rJ l)) m mk rI rJ L row (l + 1) :=
  ⟨h.done.take_succ (by rw [Spec.length_outDigits, hlen]; exact hl),
    h.rest.update ⟨by omega, by omega⟩ _⟩

/-- One more digit, and the number formed from `l + 1` digits fits in a word. -/
theorem LevelPre.accAt_succ (pre : LevelPre lim μ m mk rI rJ L Lo am aI aJ row) (hl : l < L) :
    accAt m mk rI rJ (l + 1) = accAt m mk rI rJ l * 10 + digitAt m mk rI rJ l ∧
      (accAt m mk rI rJ (l + 1) : ℤ) ≤ lim.word := by
  have hlen : l + 1 ≤ (Spec.outDigits m mk rI rJ).length := by
    rw [Spec.length_outDigits, pre.len]
    exact hl
  have hlt := ThreeSumApsp.ofDigitList_lt ((Spec.outDigits m mk rI rJ).take (l + 1)) fun d hd =>
    Spec.lt_of_mem_outDigits pre.ltI pre.ltJ d (List.mem_of_mem_take hd)
  rw [List.length_take, Nat.min_eq_left hlen] at hlt
  have hpow : 10 ^ (l + 1) ≤ 10 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact ⟨ThreeSumApsp.ofDigitList_take_succ 10 _ hlen,
    le_trans (by exact_mod_cast (hlt.le.trans hpow)) pre.pow_le⟩

/-- The invariant of the walk, before level l. -/
def LevelInv (a : Args) (i : ℕ) (pI pJ tile : ℤ) (μ : ℕ → ℤ) (m : ℕ) (mk : List Bool)
    (rI rJ : List ℕ) (am aI aJ row l : ℕ) (σ : State) : Prop :=
  ∃ (dig : ℤ) (μ' : ℕ → ℤ),
    σ = wstate a i pI pJ am (aI + usedAt mk l : ℕ) (aJ + usedAt mk l : ℕ) (accAt m mk rI rJ l) l row
      dig tile μ' ∧
    LevelMem μ μ' m mk rI rJ a.L row l

variable {a : Args} {i : ℕ} {pI pJ tile : ℤ}

/-- The end of a level: the digit of level l is in DIG, and the two addresses have moved. -/
theorem levelTail_ends (std : Std lim) (pre : LevelPre lim μ m mk rI rJ a.L Lo am aI aJ row)
    (h : LevelMem μ μ' m mk rI rJ a.L row l) (hl : l < a.L) :
    Ends lim P d levelTail
      (wstate a i pI pJ am (aI + usedAt mk (l + 1) : ℕ) (aJ + usedAt mk (l + 1) : ℕ)
        (accAt m mk rI rJ l) l row (digitAt m mk rI rJ l) tile μ') 15
      (LevelInv a i pI pJ tile μ m mk rI rJ am aI aJ row (l + 1)) := by
  have hw := std.space_le
  have h100 := std.const_le
  have hsizes := pre.sizes
  obtain ⟨hnext, hacc⟩ := pre.accAt_succ hl
  rw [hnext] at hacc
  push_cast at hacc
  unfold levelTail
  -- mem[row + lev] := dig
  light_store (row + l) (digitAt m mk rI rJ l)
  -- acc := acc * 10 + dig
  refine Ends.setToThen (accAt m mk rI rJ (l + 1) : ℕ) ?_ (by rw [hnext]; simp [abs_le]; omega)
  -- lev := lev + 1
  light_set (l + 1 : ℕ)
  exact ⟨_, _, rfl, h.write pre.len hl⟩

/-- The mask can be read at any time. -/
theorem LevelPre.readMask (pre : LevelPre lim μ m mk rI rJ L Lo am aI aJ row)
    (h : LevelMem μ μ' m mk rI rJ L row l) (hl : l < L) :
    μ' (am + l) = if mk.getD l false then 1 else 0 := by
  have hsizes := pre.sizes
  rw [h.rest _ (by omega)]
  exact pre.hmk l hl

/-- A level outside the subset: the digit is 3 x + y for the next digits x, y of the two offsets,
and the two addresses move on. -/
theorem levelDigit_outside (std : Std lim) (pre : LevelPre lim μ m mk rI rJ a.L Lo am aI aJ row)
    (h : LevelMem μ μ' m mk rI rJ a.L row l) (hl : l < a.L) (hout : mk.getD l false = false)
    (dig : ℤ) :
    Ends lim P d
      (.set DIG (k 3 *' M (v AI) +' M (v AJ)) ;; .set AI (v AI +' k 1) ;; .set AJ (v AJ +' k 1))
      (wstate a i pI pJ am (aI + usedAt mk l : ℕ) (aJ + usedAt mk l : ℕ) (accAt m mk rI rJ l) l row
        dig tile μ') 16
      (· = wstate a i pI pJ am (aI + usedAt mk (l + 1) : ℕ) (aJ + usedAt mk (l + 1) : ℕ)
        (accAt m mk rI rJ l) l row (digitAt m mk rI rJ l) tile μ') := by
  have hw := std.space_le
  have h100 := std.const_le
  have hsizes := pre.sizes
  have hlen : l < mk.length := pre.len ▸ hl
  have hlt : usedAt mk l < Lo := pre.cnt ▸ List.count_take_lt hlen false hout
  have hnext : usedAt mk (l + 1) = usedAt mk l + 1 := by
    unfold usedAt
    rw [List.count_take_succ_getD mk false hlen false, if_pos hout]
  have hreadI : μ' (aI + usedAt mk l) = (rI.getD (usedAt mk l) 0 : ℕ) := by
    rw [h.rest _ (by omega)]
    exact pre.segI.read (pre.lenI ▸ hlt)
  have hreadJ : μ' (aJ + usedAt mk l) = (rJ.getD (usedAt mk l) 0 : ℕ) := by
    rw [h.rest _ (by omega)]
    exact pre.segJ.read (pre.lenJ ▸ hlt)
  have hI3 : rI.getD (usedAt mk l) 0 < 3 := List.getD_of_forall_mem (by norm_num) pre.ltI _
  have hJ3 : rJ.getD (usedAt mk l) 0 < 3 := List.getD_of_forall_mem (by norm_num) pre.ltJ _
  have hdigit : digitAt m mk rI rJ l = 3 * rI.getD (usedAt mk l) 0 + rJ.getD (usedAt mk l) 0 :=
    Spec.getD_outDigits_of_false (pre.lenI.trans pre.cnt.symm) (pre.lenJ.trans pre.cnt.symm) hlen
      hout
  generalize rI.getD (usedAt mk l) 0 = x at hreadI hI3 hdigit
  generalize rJ.getD (usedAt mk l) 0 = y at hreadJ hJ3 hdigit
  -- dig := 3 * mem[ai] + mem[aj]
  light_set (digitAt m mk rI rJ l : ℕ) using hreadI, hreadJ, hdigit
  -- ai := ai + 1; aj := aj + 1
  light_set (aI + usedAt mk (l + 1) : ℕ) using hnext
  light_set (aJ + usedAt mk (l + 1) : ℕ) using hnext
  rfl

/-- The digit of level l is formed. -/
theorem levelDigit_ends (std : Std lim) (pre : LevelPre lim μ m mk rI rJ a.L Lo am aI aJ row)
    (h : LevelMem μ μ' m mk rI rJ a.L row l) (hl : l < a.L) (dig : ℤ) :
    Ends lim P d levelDigit
      (wstate a i pI pJ am (aI + usedAt mk l : ℕ) (aJ + usedAt mk l : ℕ) (accAt m mk rI rJ l) l row
        dig tile μ') 23
      (· = wstate a i pI pJ am (aI + usedAt mk (l + 1) : ℕ) (aJ + usedAt mk (l + 1) : ℕ)
        (accAt m mk rI rJ l) l row (digitAt m mk rI rJ l) tile μ') := by
  have hw := std.space_le
  have h100 := std.const_le
  have hsizes := pre.sizes
  have hmask := pre.readMask h hl
  have hlen : l < mk.length := pre.len ▸ hl
  unfold levelDigit
  -- if mem[am + lev] < 1
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by light_side)
  · replace hc : μ' (am + l) < 1 := by simpa using hc
    have hout : mk.getD l false = false := by
      by_contra hin
      rw [hmask, if_pos (by simpa using hin)] at hc
      omega
    exact levelDigit_outside std pre h hl hout dig
  · -- a level of the subset
    replace hc : ¬ μ' (am + l) < 1 := by simpa using hc
    have hin : mk.getD l false = true := by
      by_contra hout
      rw [hmask, if_neg hout] at hc
      omega
    have hdigit : digitAt m mk rI rJ l = 9 := Spec.getD_outDigits_of_true pre.cntIn hlen hin
    have hnext : usedAt mk (l + 1) = usedAt mk l := by
      unfold usedAt
      rw [List.count_take_succ_getD mk false hlen false, if_neg (by rw [hin]; decide), Nat.add_zero]
    -- dig := 9
    rw [hnext]
    light_set (digitAt m mk rI rJ l : ℕ) using hdigit
    rfl

/-- **One level of the walk.** -/
theorem levelRound_ends (std : Std lim) (pre : LevelPre lim μ m mk rI rJ a.L Lo am aI aJ row)
    (hl : l < a.L) {σ : State} (hσ : LevelInv a i pI pJ tile μ m mk rI rJ am aI aJ row l σ) :
    Ends lim P d levelRound σ 38 (LevelInv a i pI pJ tile μ m mk rI rJ am aI aJ row (l + 1)) := by
  obtain ⟨dig, μ', rfl, h⟩ := hσ
  refine Ends.next _ ((levelDigit_ends std pre h hl dig).mono le_rfl ?_)
  rintro _ rfl
  exact levelTail_ends std pre h hl

/-- **The walk along one mask** writes the digits and leaves the number in ACC. -/
theorem levelLoop_ends (std : Std lim) (pre : LevelPre lim μ m mk rI rJ a.L Lo am aI aJ row)
    (dig : ℤ) :
    Ends lim P d levelLoop (wstate a i pI pJ am aI aJ 0 0 row dig tile μ) (42 * a.L + 4)
      (LevelInv a i pI pJ tile μ m mk rI rJ am aI aJ row a.L) := by
  -- while lev < L
  refine Ends.whileConst (LevelInv a i pI pJ tile μ m mk rI rJ am aI aJ row) a.L 38 ?start ?round
    ?done (by simp; omega)
  case start => exact ⟨dig, μ, by simp [usedAt, accAt], by simp [SegN, Seg], .refl⟩
  case round =>
    intro l σ hl hσ
    obtain ⟨dig', μ', rfl, -⟩ := id hσ
    exact ⟨⟨trivial, trivial⟩, by simpa using hl, levelRound_ends std pre hl hσ⟩
  case done =>
    intro σ hσ
    obtain ⟨dig', μ', rfl, -⟩ := id hσ
    exact ⟨⟨trivial, trivial⟩, by simp, hσ⟩

/-! ## Before and after the walk -/

/-- What the block before the walk needs: the values it reads, and room for the numbers it forms.
(In, Jn) is the position, bI and bJ are its bands, gI and gJ its blocks. -/
structure PrepPre (lim : Limits) (μ : ℕ → ℤ) (a : Args) (i In Jn bI bJ gI gJ : ℕ) : Prop where
  vI : μ (a.aWI + i) = In
  vJ : μ (a.aWJ + i) = Jn
  vbI : μ (a.band + In) = bI
  vbJ : μ (a.band + Jn) = bJ
  vgI : μ (a.band + a.N + In) = gI
  vgJ : μ (a.band + a.N + Jn) = gJ
  hWI : a.aWI + i < lim.space
  hWJ : a.aWJ + i < lim.space
  hbI : a.band + a.N + In < lim.space
  hbJ : a.band + a.N + Jn < lim.space
  htile : ((bI * a.nB + bJ : ℕ) : ℤ) ≤ lim.word
  hsub : ((gI * a.K₀ + gJ : ℕ) : ℤ) ≤ lim.word
  hmask : ((a.mask + (gI * a.K₀ + gJ) * a.L : ℕ) : ℤ) ≤ lim.space
  hdI : ((a.dig3 + In * a.Lo : ℕ) : ℤ) ≤ lim.space
  hdJ : ((a.dig3 + Jn * a.Lo : ℕ) : ℤ) ≤ lim.space

/-- **The block before the walk.** -/
theorem prepBlock_ends {In Jn bI bJ gI gJ : ℕ} (std : Std lim)
    (pre : PrepPre lim μ a i In Jn bI bJ gI gJ) (x₁ x₂ x₃ x₄ x₅ x₆ x₇ dig x₈ : ℤ) :
    Ends lim P d prepBlock (wstate a i x₁ x₂ x₃ x₄ x₅ x₆ x₇ row dig x₈ μ) 58
      (· = wstate a i In Jn (a.mask + (gI * a.K₀ + gJ) * a.L : ℕ) (a.dig3 + In * a.Lo : ℕ)
        (a.dig3 + Jn * a.Lo : ℕ) 0 0 row dig (bI * a.nB + bJ : ℕ) μ) := by
  have hw := std.space_le
  have h100 := std.const_le
  have hplaces := And.intro pre.hWI (And.intro pre.hWJ (And.intro pre.hbI pre.hbJ))
  have hnumbers := And.intro pre.htile (And.intro pre.hsub (And.intro pre.hmask
    (And.intro pre.hdI pre.hdJ)))
  push_cast at hnumbers
  have hpos₁ : (0 : ℤ) ≤ bI * a.nB := by positivity
  have hpos₂ : (0 : ℤ) ≤ gI * a.K₀ := by positivity
  have hpos₃ : (0 : ℤ) ≤ (gI * a.K₀ + gJ) * a.L := by positivity
  have hpos₄ : (0 : ℤ) ≤ In * a.Lo := by positivity
  have hpos₅ : (0 : ℤ) ≤ Jn * a.Lo := by positivity
  have haddrI : ((a.band : ℤ) + a.N + In).toNat = a.band + a.N + In := by omega
  have haddrJ : ((a.band : ℤ) + a.N + Jn).toNat = a.band + a.N + Jn := by omega
  unfold prepBlock
  -- pi := mem[awi + i]; pj := mem[awj + i]
  light_set In using pre.vI
  light_set Jn using pre.vJ
  -- tile := mem[band + pi] * nb + mem[band + pj]
  light_set (bI * a.nB + bJ : ℕ) using pre.vbI, pre.vbJ
  -- am := mask + (mem[band + n + pi] * k0 + mem[band + n + pj]) * L
  light_set (a.mask + (gI * a.K₀ + gJ) * a.L : ℕ) using haddrI, haddrJ, pre.vgI, pre.vgJ
  -- ai := dig3 + pi * lo; aj := dig3 + pj * lo
  light_set (a.dig3 + In * a.Lo : ℕ)
  light_set (a.dig3 + Jn * a.Lo : ℕ)
  -- acc := 0; lev := 0
  light_set 0
  light_set 0
  rfl

/-- **The block after the walk.** -/
theorem finishBlock_ends (std : Std lim) (hcode : a.tid + a.w + i < lim.space)
    (hrow : row + a.L ≤ lim.space) (x₁ x₂ x₃ x₄ x₅ acc x₇ dig tile : ℤ) :
    Ends lim P d finishBlock (wstate a i x₁ x₂ x₃ x₄ x₅ acc x₇ row dig tile μ) 20
      (· = wstate a (i + 1) x₁ x₂ x₃ x₄ x₅ acc x₇ (row + a.L) dig tile
        (Function.update (Function.update μ (a.tid + i) tile) (a.tid + a.w + i) acc)) := by
  have hw := std.space_le
  have h100 := std.const_le
  unfold finishBlock
  -- mem[tid + i] := tile
  light_store (a.tid + i) tile
  -- mem[tid + w + i] := acc
  light_store (a.tid + a.w + i) acc
  -- i := i + 1; row := row + L
  light_set (i + 1 : ℕ)
  light_set (row + a.L : ℕ)
  rfl

/-! ## One position -/

/-- The arguments of wanted. -/
abbrev wargs (p : Par) (w aWI aWJ band dig3 mask tid : ℕ) : Args :=
  ⟨w, p.L, p.Lo, p.N, p.K0, p.nB, aWI, aWJ, band, dig3, mask, tid⟩

/-- The number, among the K₀² subsets of the table, of the subset of the position (I, J). -/
def subsetNo (p : Par) (I J : ℕ) : ℕ := Spec.maskNo p.L p.m I J

/-- What wanted leaves for the position number i. -/
def Row (p : Par) (w tid : ℕ) (I J : ℕ → ℕ) (μ : ℕ → ℤ) (i : ℕ) : Prop :=
  μ (tid + i) = (I i / (p.K0 * p.N0) * p.nB + J i / (p.K0 * p.N0) : ℕ) ∧
  μ (tid + w + i) = (Spec.outCodeOfPos p.L p.m (I i) (J i) : ℕ) ∧
  SegN μ (tid + 2 * w + i * p.L) (Spec.outDigitsOfPos p.L p.m (I i) (J i))

/-- The first i positions are done, and only the output has changed. -/
structure WantedMem (p : Par) (w tid : ℕ) (I J : ℕ → ℕ) (μ μ' : ℕ → ℤ) (i : ℕ) : Prop where
  done : ∀ i' < i, Row p w tid I J μ' i'
  rest : SameOutside μ μ' tid (2 * w + w * p.L)

section Position

variable {p : Par} {w aWI aWJ band dig3 mask tid : ℕ} {I J : ℕ → ℕ}
  (pre : WantedPre lim p w aWI aWJ band dig3 mask tid I J μ)
  (mem : WantedMem p w tid I J μ μ' i) (hi : i < w)
include pre

/-- The subset of a position is one of the K₀² subsets of the table. -/
theorem WantedPre.subsetNo_lt (In Jn : ℕ) : subsetNo p In Jn < p.K0 * p.K0 :=
  Nat.mul_add_lt_mul (Nat.mod_lt _ (K0_pos pre.hmL)) (Nat.mod_lt _ (K0_pos pre.hmL))

omit pre in
/-- K₀² is at most 10^(L+1), which fits in a word by the hypothesis of wanted. -/
theorem K0_mul_K0_le (p : Par) : p.K0 * p.K0 ≤ 10 ^ (p.L + 1) :=
  calc p.K0 * p.K0 ≤ p.L.choose p.m := Nat.sqrt_le _
    _ ≤ 2 ^ p.L := Nat.choose_le_two_pow _ _
    _ ≤ 10 ^ p.L := Nat.pow_le_pow_left (by norm_num) _
    _ ≤ 10 ^ (p.L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

include hi

/-- The order of the regions of the memory, as far as the position number i is concerned. -/
theorem WantedPre.sizes :
    tid + (2 * w + w * p.L) ≤ lim.space ∧ aWI + w ≤ tid ∧ aWJ + w ≤ tid ∧ band + 2 * p.N ≤ tid ∧
      dig3 + p.N * p.Lo ≤ tid ∧ mask + p.K0 * p.K0 * p.L ≤ tid ∧ I i < p.N ∧ J i < p.N ∧
      i * p.L + p.L ≤ w * p.L ∧ I i * p.Lo + p.Lo ≤ p.N * p.Lo ∧ J i * p.Lo + p.Lo ≤ p.N * p.Lo ∧
      subsetNo p (I i) (J i) * p.L + p.L ≤ p.K0 * p.K0 * p.L :=
  ⟨pre.room, pre.hWI, pre.hWJ, pre.tab.band_le, pre.tab.dig3_le, pre.tab.mask_le, (pre.hI i hi).2,
    (pre.hJ i hi).2, Nat.mul_add_le_mul hi le_rfl, Nat.mul_add_le_mul (pre.hI i hi).2 le_rfl,
    Nat.mul_add_le_mul (pre.hJ i hi).2 le_rfl, Nat.mul_add_le_mul (pre.subsetNo_lt _ _) le_rfl⟩

include mem

/-- The block before the walk finds what it assumes. -/
theorem WantedPre.prep :
    PrepPre lim μ' (wargs p w aWI aWJ band dig3 mask tid) i (I i) (J i) (I i / (p.K0 * p.N0))
      (J i / (p.K0 * p.N0)) (I i / p.N0 % p.K0) (J i / p.N0 % p.K0) := by
  have hsizes := pre.sizes hi
  have hread : ∀ c, c < tid → μ' c = μ c := fun c hc => mem.rest c (Or.inl hc)
  have hsub := pre.subsetNo_lt (I i) (J i)
  have hKK := K0_mul_K0_le p
  have htile : I i / (p.K0 * p.N0) * p.nB + J i / (p.K0 * p.N0) < p.nB * p.nB :=
    Nat.mul_add_lt_mul (bandOf_lt_numBands pre.hmL p.N _ (pre.hI i hi).2)
      (bandOf_lt_numBands pre.hmL p.N _ (pre.hJ i hi).2)
  have hsquare : p.nB * p.nB ≤ (p.nB + 1) * (p.nB + 1) := Nat.mul_le_mul (by omega) (by omega)
  rw [subsetNo, Spec.maskNo, show N0 p.L p.m = p.N0 from rfl, show K0 p.L p.m = p.K0 from rfl]
    at hsub hsizes
  exact
    { vI := (hread _ (by dsimp only; omega)).trans (pre.hI i hi).1
      vJ := (hread _ (by dsimp only; omega)).trans (pre.hJ i hi).1
      vbI := by rw [hread _ (by dsimp only; omega)]; exact pre.tab.hband _ (pre.hI i hi).2
      vbJ := by rw [hread _ (by dsimp only; omega)]; exact pre.tab.hband _ (pre.hJ i hi).2
      vgI := by rw [hread _ (by dsimp only; omega)]; exact pre.tab.hblock _ (pre.hI i hi).2
      vgJ := by rw [hread _ (by dsimp only; omega)]; exact pre.tab.hblock _ (pre.hJ i hi).2
      hWI := by dsimp only; omega
      hWJ := by dsimp only; omega
      hbI := by dsimp only; omega
      hbJ := by dsimp only; omega
      htile := le_trans (by exact_mod_cast (htile.le.trans hsquare)) pre.hnB
      hsub := le_trans (by exact_mod_cast (hsub.le.trans hKK)) pre.hpow
      hmask := by exact_mod_cast (by omega :
        mask + (I i / p.N0 % p.K0 * p.K0 + J i / p.N0 % p.K0) * p.L ≤ lim.space)
      hdI := by exact_mod_cast (by omega : dig3 + I i * p.Lo ≤ lim.space)
      hdJ := by exact_mod_cast (by omega : dig3 + J i * p.Lo ≤ lim.space) }

/-- The walk finds what it assumes. -/
theorem WantedPre.level :
    LevelPre lim μ' p.m (Spec.unrank p.L p.m (subsetNo p (I i) (J i)))
      (ThreeSumApsp.digitList 3 p.Lo (I i % p.N0)) (ThreeSumApsp.digitList 3 p.Lo (J i % p.N0)) p.L
          p.Lo
      (mask + subsetNo p (I i) (J i) * p.L) (dig3 + I i * p.Lo) (dig3 + J i * p.Lo)
      (tid + 2 * w + i * p.L) := by
  have hsizes := pre.sizes hi
  have hread : ∀ c, c < tid → μ' c = μ c := fun c hc => mem.rest c (Or.inl hc)
  have hsub := pre.subsetNo_lt (I i) (J i)
  have hlen := Spec.length_unrank p.L p.m (subsetNo p (I i) (J i))
  exact
    { len := hlen
      cntIn := Spec.count_unrank (hsub.trans_le (Nat.sqrt_le _))
      cnt := Spec.count_false_unrank (hsub.trans_le (Nat.sqrt_le _))
      hmk := fun l hl => by
        rw [hread _ (by omega), pre.tab.hmask _ hsub l (by simpa [hlen] using hl),
          List.getElem_map, List.getD_eq_getElem _ _ (by rw [hlen]; exact hl)]
      segI := (pre.tab.hdig3 _ (pre.hI i hi).2).of_sameOutside mem.rest
        (Or.inl (by rw [ThreeSumApsp.length_digitList]; omega))
      segJ := (pre.tab.hdig3 _ (pre.hJ i hi).2).of_sameOutside mem.rest
        (Or.inl (by rw [ThreeSumApsp.length_digitList]; omega))
      lenI := ThreeSumApsp.length_digitList ..
      lenJ := ThreeSumApsp.length_digitList ..
      ltI := fun _ => ThreeSumApsp.lt_of_mem_digitList (by norm_num)
      ltJ := fun _ => ThreeSumApsp.lt_of_mem_digitList (by norm_num)
      am_le := by omega
      aI_le := by omega
      aJ_le := by omega
      row_le := by omega
      pow_le := pre.hpow }

/-- After the walk and the two stores the position number i is done. -/
theorem WantedMem.next {μ₂ : ℕ → ℤ}
    (lm : LevelMem μ' μ₂ p.m (Spec.unrank p.L p.m (subsetNo p (I i) (J i)))
      (ThreeSumApsp.digitList 3 p.Lo (I i % p.N0)) (ThreeSumApsp.digitList 3 p.Lo (J i % p.N0)) p.L
      (tid + 2 * w + i * p.L) p.L) :
    WantedMem p w tid I J μ
      (Function.update (Function.update μ₂ (tid + i)
          ((I i / (p.K0 * p.N0) * p.nB + J i / (p.K0 * p.N0) : ℕ) : ℤ)) (tid + w + i)
        (accAt p.m (Spec.unrank p.L p.m (subsetNo p (I i) (J i)))
          (ThreeSumApsp.digitList 3 p.Lo (I i % p.N0)) (ThreeSumApsp.digitList 3 p.Lo (J i % p.N0))
              p.L : ℤ))
      (i + 1) := by
  have hsizes := pre.sizes hi
  -- After all levels the digits are those of the output string of the position.
  have hall : (Spec.outDigitsOfPos p.L p.m (I i) (J i)).take p.L
      = Spec.outDigitsOfPos p.L p.m (I i) (J i) :=
    List.take_of_length_le (Spec.length_outDigitsOfPos ..).le
  have hdone : SegN μ₂ (tid + 2 * w + i * p.L)
      ((Spec.outDigitsOfPos p.L p.m (I i) (J i)).take p.L) := lm.done
  rw [hall] at hdone
  -- Only two cells and the row of digits of this position have changed since the round began.
  have hsame : ∀ (x y : ℤ) (c : ℕ), c ≠ tid + i → c ≠ tid + w + i →
      (c < tid + 2 * w + i * p.L ∨ tid + 2 * w + i * p.L + p.L ≤ c) →
      Function.update (Function.update μ₂ (tid + i) x) (tid + w + i) y c = μ' c :=
    fun x y c h₁ h₂ h₃ => by
      rw [Function.update_of_ne h₂, Function.update_of_ne h₁]
      exact lm.rest c h₃
  refine ⟨fun i' hi' => ?_, fun c hc => ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | rfl
    · obtain ⟨htile, hcode, hdigits⟩ := mem.done i' hlt
      have hrows : i' * p.L + p.L ≤ i * p.L := Nat.mul_add_le_mul hlt le_rfl
      refine ⟨?_, ?_, fun l hl => ?_⟩
      · rw [hsame _ _ _ (by omega) (by omega) (by omega)]
        exact htile
      · rw [hsame _ _ _ (by omega) (by omega) (by omega)]
        exact hcode
      · have hlL : l < p.L := by simpa using hl
        rw [hsame _ _ _ (by omega) (by omega) (by omega)]
        exact hdigits l hl
    · refine ⟨?_, ?_, fun l hl => ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_self]
      · rw [Function.update_self, Spec.outCodeOfPos, ← hall]
        rfl
      · have hlL : l < p.L := by simpa using hl
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hdone l hl
  · rw [hsame _ _ c (by omega) (by omega) (by omega)]
    exact mem.rest c hc

end Position

/-- The invariant of the loop over the positions, before the position number i. -/
def WantedInv (p : Par) (w aWI aWJ band dig3 mask tid : ℕ) (I J : ℕ → ℕ) (μ : ℕ → ℤ) (i : ℕ)
    (σ : State) : Prop :=
  ∃ (x₁ x₂ x₃ x₄ x₅ x₆ x₇ dig x₈ : ℤ) (μ' : ℕ → ℤ),
    σ = wstate (wargs p w aWI aWJ band dig3 mask tid) i x₁ x₂ x₃ x₄ x₅ x₆ x₇
      (tid + 2 * w + i * p.L) dig x₈ μ' ∧
    WantedMem p w tid I J μ μ' i

variable {p : Par} {w aWI aWJ band dig3 mask tid : ℕ} {I J : ℕ → ℕ}

/-- **One position.** -/
theorem wantedRound_ends (std : Std lim)
    (pre : WantedPre lim p w aWI aWJ band dig3 mask tid I J μ) (hi : i < w) {σ : State}
    (hσ : WantedInv p w aWI aWJ band dig3 mask tid I J μ i σ) :
    Ends lim P d (prepBlock ;; levelLoop ;; finishBlock) σ (42 * p.L + 82)
      (WantedInv p w aWI aWJ band dig3 mask tid I J μ (i + 1)) := by
  obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, dig, x₈, μ', rfl, mem⟩ := hσ
  have hsizes := pre.sizes hi
  -- the position, its tile and the three addresses
  light_piece (prepBlock_ends std (pre.prep mem hi) x₁ x₂ x₃ x₄ x₅ x₆ x₇ dig x₈) with _ rfl
  -- the walk along the mask
  light_piece (levelLoop_ends std (pre.level mem hi) dig) with _ ⟨dig', μ₂, rfl, lm⟩
  -- the tile and the code are stored
  light_piece (finishBlock_ends std (by dsimp only; omega) (by dsimp only; omega) _ _ _ _ _ _ _ _
    _) with _ rfl
  exact ⟨_, _, _, _, _, _, _, _, _, _, by rw [Nat.succ_mul i p.L, ← Nat.add_assoc],
    mem.next pre hi lm⟩

/-- **wanted** writes tile numbers, codes and digits, changes nothing else, and takes at most
tWanted w L steps. -/
theorem wantedBody_ends (std : Std lim)
    (pre : WantedPre lim p w aWI aWJ band dig3 mask tid I J μ) :
    Ends lim P d wantedBody
      ⟨frame [w, p.L, p.Lo, p.N, p.K0, p.nB, aWI, aWJ, band, dig3, mask, tid], μ⟩ (tWanted w p.L)
      fun σ' => WantedMem p w tid I J μ σ'.mem w := by
  have hw := std.space_le
  have h100 := std.const_le
  have hroom := pre.room
  unfold wantedBody tWanted
  -- i := 0; row := tid + w + w
  light_set (0 : ℕ)
  light_set (tid + 2 * w + 0 * p.L : ℕ)
  -- while i < w
  refine Ends.whileConst (WantedInv p w aWI aWJ band dig3 mask tid I J μ) w (42 * p.L + 82) ?start
    ?round ?done (by simp; exact Nat.mul_le_mul_left _ (by omega))
  case start =>
    exact ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, μ, by rw [wstate, ← frame_append_zeros _ 2]; rfl,
      fun _ h => absurd h (by omega), .refl⟩
  case round =>
    intro i σ hi hσ
    obtain ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, dig, x₈, μ', rfl, -⟩ := id hσ
    exact ⟨⟨trivial, trivial⟩, by simpa using hi, wantedRound_ends std pre hi hσ⟩
  case done =>
    rintro _ ⟨x₁, x₂, x₃, x₄, x₅, x₆, x₇, dig, x₈, μ', rfl, mem⟩
    exact ⟨⟨trivial, trivial⟩, by simp, mem⟩

end Light.Sec2.Wanted

namespace Light.Sec2

open ThreeSumApsp Wanted

variable {lim : Limits} {P : Program}

/-- **wanted**: in a program that has Wanted.wantedBody as procedure number pWanted, a call writes
the tile, the code and the digits of the code of each wanted position, changes no other cell, and
takes at most 86 (w + 1) (L + 1) steps. -/
theorem wanted_entry (std : Std lim) (hP : P[pWanted]? = some wantedBody) {c : ℕ} (hc : 86 ≤ c) :
    WantedSpec lim P c := by
  intro p w aWI aWJ band dig3 mask tid μ I J pre d _
  refine .mono_const (.of_body hP ((wantedBody_ends std pre).mono ?_ ?_)) hc
  · have hleft : w * (42 * p.L + 86) = 42 * (w * p.L) + 86 * w := by ring
    have hright : 86 * ((w + 1) * (p.L + 1)) = 86 * (w * p.L) + 86 * w + 86 * p.L + 86 := by ring
    unfold tWanted
    omega
  · rintro σ' ⟨hrows, hrest⟩
    refine ⟨fun i hi => ?_, hrest⟩
    obtain ⟨htile, hcode, hdigits⟩ := hrows i hi
    exact ⟨htile, hcode, (Spec.digitList_outCodeOfPos ..).symm ▸ hdigits⟩

end Light.Sec2

end
end

section

/-!
# Theorem 5 in the light language: gathering the codes in sorted order

Section 2.4.4: "sort the sets W_T", the wanted positions of each tile T.  Sorting produces a
permutation of the wanted positions.  The procedure gather(w, perm, src, dst) then copies their
codes into sorted order: dst[i] := src[perm[i]] for i < w.

gather_entry shows that a call ends within 20 (w + 1) steps, with dst[i] = src[π[i]] for the list π
at perm, and that no cell outside the w cells of dst has changed.  The proof is one loop with the
invariant GatherInv; each round reads two cells that are still as at the start and writes dst[i].
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

variable {lim : Limits} {P : Program}

namespace GatherLocal

/-- The number w of cells. -/
abbrev Len : ℕ := 0
/-- The permutation. -/
abbrev Perm : ℕ := 1
/-- The array that is read. -/
abbrev Src : ℕ := 2
/-- The array that is written. -/
abbrev Dest : ℕ := 3
/-- The counter i of the loop. -/
abbrev Pos : ℕ := 4

end GatherLocal

open GatherLocal

/-- gather(w, perm, src, dst): dst[i] := src[perm[i]] for i < w. -/
def gatherBody : Stmt :=
  .for Pos (v Len) (.store (v Dest +' v Pos) (M (v Src +' M (v Perm +' v Pos))))

/-- The memory before round i: the first i cells of dst are filled, and no cell outside the w cells
of dst has changed. -/
def GatherInv (μ : ℕ → ℤ) (w src dst : ℕ) (π : List ℕ) (i : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ j (h : j < π.length), j < i → μ' (dst + j) = μ (src + π[j])) ∧ SameOutside μ μ' dst w

/-- **gather**: a call ends within 20 (w + 1) steps with dst[i] = src[π[i]] for i < w, and no cell
outside the w cells of dst has changed. -/
theorem gather_entry (std : Std lim) (hP : P[pGather]? = some gatherBody) {c : ℕ} (hc : 20 ≤ c) :
    GatherSpec lim P c := by
  intro w perm src dst μ π hspace hlen hperm hlt hpermDst hsrcDst d _
  have hword := std.space_le
  have hconst := std.const_le
  refine .mono_const (.of_body hP ?_) hc
  -- for i < w
  refine Ends.forFrame (GatherInv μ w src dst π) w
    ⟨fun j _ hj => absurd hj (by omega), .refl⟩ ?round ?done
  case round =>
    rintro i μ' hi ⟨filled, rest⟩
    -- The two cells that the round reads are still as at the start: perm[i] = π[i], and src[π[i]].
    have hiπ : i < π.length := by omega
    have hentry : π[i] < w := hlt _ (List.getElem_mem _)
    have hp : μ' (perm + i) = (π[i] : ℕ) := (rest _ (by omega)).trans (hperm.getElem hiπ)
    have hs : μ' (src + π[i]) = μ (src + π[i]) := rest _ (by omega)
    -- dst[i] := src[perm[i]]
    light_store (dst + i) (μ (src + π[i])) using hp, hs
    refine ⟨rfl, fun j hj hji => ?_, rest.update ⟨by omega, by omega⟩ _⟩
    -- The cells below dst + i are as before, and the cell dst + i has just been written.
    rcases Nat.lt_succ_iff_lt_or_eq.1 hji with hji | rfl
    · exact (Function.update_of_ne (by omega) _ _).trans (filled j hj hji)
    · exact Function.update_self ..
  case done => exact fun μ' ⟨filled, rest⟩ => ⟨fun j hj => filled j hj (by omega), rest⟩

end Light.Sec2

end
end

section

/-!
# Theorem 5 in the light language: sorting the wanted positions

sortWanted(w, L, nT, tid, dgt, perm): "sort the sets W_T" (Section 2.4.4), by a radix sort of the
indices 0, …, w - 1, in O((L + 1) (w + 10) + nT) steps.  The routine writes the list 0, …, w - 1 to
perm (swInit_ends).  Then, unless w = 0, it makes L stable passes on the stored digits of the codes,
the last digit first: after r of them the list is sorted by the last r digits (swDigit_ends for one
pass, swDigits_ends for all).  One more pass, on the numbers of the tiles, sorts the list by tile
and code and leaves the number of positions in the tiles below s, for every s (swTiles_ends).
sortWantedBody_ends puts the parts together, and sortWanted_entry is the specification
SortWantedSpec that the callers use.
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec2

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The program -/

namespace SortWanted

/-- The local variables of sortWanted: the arguments w (Num), L (Levels), nT (Tiles), tid (TileOf),
dgt (Digits), perm (Perm); a counter (Idx); the unused results of the calls (Res).  A pass
(radixPass) reads w and perm from the locals 0 and 5 and writes to local 7, which are Num, Perm and
Res. -/
abbrev Num : ℕ := 0
@[inherit_doc Num] abbrev Levels : ℕ := 1
@[inherit_doc Num] abbrev Tiles : ℕ := 2
@[inherit_doc Num] abbrev TileOf : ℕ := 3
@[inherit_doc Num] abbrev Digits : ℕ := 4
@[inherit_doc Num] abbrev Perm : ℕ := 5
@[inherit_doc Num] abbrev Idx : ℕ := 6
@[inherit_doc Num] abbrev Res : ℕ := 7

end SortWanted

open SortWanted

/-- perm[i] := i for i < w. -/
def swInit : Stmt := .for Idx (v Num) (.store (v Perm +' v Idx) (v Idx))

/-- The pass on the digit whose index is in the counter. -/
def swDigit : Stmt :=
  radixPass pCountSort pCopy (v Digits) (v Levels) (v Idx) (k 10) (v Perm +' v Num +' v Num)

/-- The passes on the digits L - 1, …, 0. -/
def swDigits : Stmt :=
  .set Idx (v Levels) ;;
  .while (k 0 <' v Idx) (.set Idx (v Idx -' k 1) ;; swDigit)

/-- The pass on the numbers of the tiles. -/
def swTiles : Stmt :=
  radixPass pCountSort pCopy (v TileOf) (k 1) (k 0) (v Tiles)
    (v Perm +' v Num +' v Num +' v Tiles +' k 11)

/-- sortWanted(w, L, nT, tid, dgt, perm).  For w = 0 there are no passes on the digits: only for
w > 0 do the assumptions say that L fits in a word. -/
def sortWantedBody : Stmt := swInit ;; .ite (k 0 <' v Num) swDigits .skip ;; swTiles

/-! ## What is assumed, and the state between the passes -/

namespace SortWanted

/-- A state of sortWanted: the arguments, the counter i, the last result r, and the memory. -/
abbrev Args.state (A : Args) (i r : ℤ) (μ' : ℕ → ℤ) : State :=
  ⟨frame [A.w, A.L, A.nT, A.tid, A.dgt, A.perm, i, r], μ'⟩

end SortWanted

/-- The list π at perm is a rearrangement of 0, …, w - 1 that is sorted by g, and only the room
cells from perm on have changed. -/
structure SwSorted (μ : ℕ → ℤ) (A : Args) (g : ℕ → ℕ) (π : List ℕ) (μ' : ℕ → ℤ) : Prop where
  same : SameOutside μ μ' A.perm A.room
  perm : π.Perm (List.range A.w)
  seg : SegN μ' A.perm π
  sorted : (π.map g).Pairwise (· ≤ ·)

/-- The state between two passes: the counter is i, and the list at perm is sorted by g. -/
def SwState (μ : ℕ → ℤ) (A : Args) (g : ℕ → ℕ) (i : ℤ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ) (π : List ℕ), σ = A.state i r μ' ∧ SwSorted μ A g π μ'

variable {μ μ' : ℕ → ℤ} {A : Args} {t x g : ℕ → ℕ} {π : List ℕ} {σ : State}

/-- The list has w entries. -/
theorem SwSorted.length (h : SwSorted μ A g π μ') : π.length = A.w := by
  simpa using h.perm.length_eq

/-- The entries of the list are below w. -/
theorem SwSorted.lt (h : SwSorted μ A g π μ') : ∀ i ∈ π, i < A.w :=
  fun i hi => by simpa using h.perm.mem_iff.1 hi

/-! ## The list 0, …, w - 1 -/

/-- The first j cells of perm hold 0, …, j - 1, and nothing outside the w cells from perm has
changed. -/
def SwInitInv (μ : ℕ → ℤ) (A : Args) (j : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ i < j, μ' (A.perm + i) = i) ∧ SameOutside μ μ' A.perm A.w

/-- swInit: the list 0, …, w - 1 stands at perm; it is sorted by the last 0 digits. -/
theorem swInit_ends (std : Std lim) (pre : SwPre lim μ A t x) (idx r : ℤ) :
    Ends lim P d swInit (A.state idx r μ) (13 * A.w + 6)
      (SwState μ A (fun i => x i % 10 ^ 0) A.w) := by
  have hw := std.space_le
  have hspace := pre.space
  have hroom := A.room_eq
  -- for i < w
  refine Ends.forFrame (SwInitInv μ A) A.w ⟨fun i hi => absurd hi (by omega), .refl⟩
    ?round ?done
  case round =>
    rintro i μ' hi ⟨filled, rest⟩
    -- perm[i] := i
    light_store (A.perm + i) i
    refine ⟨rfl, fun j hj => ?_, rest.update ⟨by omega, by omega⟩ _⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact (Function.update_of_ne (by omega) _ _).trans (filled j hj)
    · exact Function.update_self ..
  case done =>
    rintro μ' ⟨filled, rest⟩
    exact ⟨r, μ', List.range A.w, rfl,
      { same := rest.mono le_rfl (by omega)
        perm := .refl _
        seg := fun i hi => by simpa using filled i (by simpa using hi)
        sorted := by simp [Nat.mod_one, List.pairwise_replicate] }⟩

/-! ## The passes on the digits -/

/-- The digit with index L - 1 - r is the digit number r from the least significant. -/
theorem digit_from_end {L r : ℕ} (hr : r < L) (x : ℕ) :
    digit 10 L x (L - (r + 1)) = x / 10 ^ r % 10 := by
  unfold digit
  rw [show L - 1 - (L - (r + 1)) = r by omega]

/-- The layout of the pass on digit number r from the least significant. -/
abbrev SortWanted.Args.digitPass (A : Args) (r : ℕ) : RadixPass.Args :=
  ⟨A.w, A.perm, A.dgt, A.L, A.L - (r + 1), 10, A.perm + A.w + A.w, A.room⟩

/-- What the pass on digit number r assumes: the digits still stand where they stood. -/
theorem SwSorted.digitPre (std : Std lim) (pre : SwPre lim μ A t x) (h : SwSorted μ A g π μ')
    {r : ℕ} (hr : r < A.L) : RadixPass.Pre lim μ' (A.digitPass r) π fun i => x i / 10 ^ r % 10 := by
  have hbefore := pre.dgtBefore
  have hroom := A.room_eq
  have hidx : ∀ i < A.w, i * A.L + (A.L - (r + 1)) < A.w * A.L := fun i hi =>
    Nat.mul_add_lt_mul hi (by omega)
  exact
    { hw := std.space_le
      len := h.length
      lt := h.lt
      seg := h.seg
      keyBefore := fun i hi => by
        have := hidx i hi
        dsimp only
        omega
      keys := fun i hi => by
        have hlt := hidx i hi
        dsimp only
        rw [Nat.add_assoc, h.same _ (Or.inl (by omega)), ← Nat.add_assoc,
          (pre.codes i hi).getElem (by simp [digitList]; omega)]
        simp only [digitList, List.getElem_map, List.getElem_range]
        rw [digit_from_end hr]
      keyLt := fun i _ => Nat.mod_lt _ (by omega)
      cntAfter := by dsimp only; omega
      cntIn := by dsimp only; omega
      space := pre.space }

/-- After the pass on digit number r, a list that was sorted by the last r digits is sorted by the
last r + 1 digits. -/
theorem SwSorted.digit_succ {μ'' : ℕ → ℤ} {r : ℕ} (h : SwSorted μ A (fun i => x i % 10 ^ r) π μ')
    (passed : RadixPass.Post μ' (A.digitPass r) π (fun i => x i / 10 ^ r % 10) μ'') :
    ∃ π', SwSorted μ A (fun i => x i % 10 ^ (r + 1)) π' μ'' := by
  obtain ⟨same, -, π', stable, seg⟩ := passed
  exact ⟨π',
    { same := h.same.trans same
      perm := stable.perm.trans h.perm
      seg := seg
      sorted := by
        simpa only [Nat.mod_pow_succ, Nat.add_comm, Nat.mul_comm] using
          stable.sorted (B := 10 ^ r) (fun i _ => Nat.mod_lt _ (by positivity)) h.sorted }⟩

/-- One pass: the counter holds the index L - 1 - r of digit number r. -/
theorem swDigit_ends (hpc : P[pCountSort]? = some countSortBody) (hpp : P[pCopy]? = some copyBody)
    (hd : d < lim.depth) (std : Std lim) (pre : SwPre lim μ A t x) {r : ℕ} (hr : r < A.L)
    (h : SwState μ A (fun i => x i % 10 ^ r) (A.L - (r + 1) : ℕ) σ) :
    Ends lim P d swDigit σ (84 * A.w + 58 * 10 + 81)
      (SwState μ A (fun i => x i % 10 ^ (r + 1)) (A.L - (r + 1) : ℕ)) := by
  obtain ⟨res, μ', π, rfl, sorted⟩ := h
  have hw := std.space_le
  have h100 := std.const_le
  have hspace := pre.space
  have hroom := A.room_eq
  -- the pass on the digit with index i
  refine (radixPass_ends hpc hpp (sorted.digitPre std pre hr) (hT := by light_time)).mono le_rfl ?_
  rintro ⟨_, μ''⟩ ⟨⟨res', rfl⟩, passed⟩
  obtain ⟨π', sorted'⟩ := sorted.digit_succ passed
  exact ⟨res', μ'', π', by rw [update_frame_setLocal]; rfl, sorted'⟩

/-- swDigits: after the L passes the list is sorted by the codes. -/
theorem swDigits_ends (hpc : P[pCountSort]? = some countSortBody) (hpp : P[pCopy]? = some copyBody)
    (hd : d < lim.depth) (std : Std lim) (pre : SwPre lim μ A t x) (hpos : 0 < A.w) {idx : ℤ}
    (h : SwState μ A (fun i => x i % 10 ^ 0) idx σ) :
    Ends lim P d swDigits σ (A.L * (84 * A.w + 58 * 10 + 89) + 6)
      (SwState μ A (fun i => x i % 10 ^ A.L) (0 : ℕ)) := by
  obtain ⟨res, μ', π, rfl, sorted⟩ := h
  have hw := std.space_le
  have h100 := std.const_le
  have hspace := pre.space
  have hbefore := pre.dgtBefore
  have hlevels : A.L ≤ A.w * A.L := Nat.le_mul_of_pos_left _ hpos
  -- i := L
  light_set A.L
  -- while 0 < i; before round r the counter is L - r; a round is 4 steps for i := i - 1 and a pass
  refine Ends.whileConst (fun r => SwState μ A (fun i => x i % 10 ^ r) (A.L - r : ℕ)) A.L
    (4 + (84 * A.w + 58 * 10 + 81)) ⟨res, μ', π, rfl, sorted⟩ ?round ?done
    (by simp; ring_nf; omega)
  case round =>
    rintro r _ hr ⟨res, μ', π, rfl, sorted⟩
    refine ⟨by light_side, by light_side, ?_⟩
    -- i := i - 1
    light_set (A.L - (r + 1) : ℕ)
    -- the pass on the digit with index i
    exact (swDigit_ends hpc hpp hd std pre hr ⟨res, μ', π, rfl, sorted⟩).mono (by simp) fun _ h => h
  case done =>
    rintro _ ⟨res, μ', π, rfl, sorted⟩
    rw [Nat.sub_self]
    exact ⟨by light_side, by light_side, res, μ', π, rfl, sorted⟩

/-! ## The pass on the tiles -/

/-- The layout of the pass on the numbers of the tiles. -/
abbrev SortWanted.Args.tilePass (A : Args) : RadixPass.Args :=
  ⟨A.w, A.perm, A.tid, 1, 0, A.nT, A.perm + A.w + A.w + A.nT + 11, A.room⟩

/-- What the pass on the tiles assumes: the numbers of the tiles still stand where they stood. -/
theorem SwSorted.tilePre (std : Std lim) (pre : SwPre lim μ A t x) (h : SwSorted μ A g π μ') :
    RadixPass.Pre lim μ' A.tilePass π t := by
  have hbefore := pre.tidBefore
  have hroom := A.room_eq
  exact
    { hw := std.space_le
      len := h.length
      lt := h.lt
      seg := h.seg
      keyBefore := fun i hi => by dsimp only at hi ⊢; omega
      keys := fun i hi => by
        dsimp only at hi ⊢
        rw [Nat.mul_one, Nat.add_zero, h.same _ (Or.inl (by omega))]
        exact pre.tiles i hi
      keyLt := pre.tileLt
      cntAfter := by dsimp only; omega
      cntIn := by dsimp only; omega
      space := pre.space }

/-- What sortWanted achieves: the list at perm sorts the positions by tile and code, the cell s
after the scratch space holds the number of positions in the tiles below s, and only the room cells
from perm on have changed. -/
def SwDone (μ : ℕ → ℤ) (A : Args) (t x : ℕ → ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∃ π : List ℕ, π.Perm (List.range A.w) ∧ SegN μ' A.perm π ∧
      (π.map fun i => t i * 10 ^ A.L + x i).Pairwise (· ≤ ·)) ∧
    (∀ s ≤ A.nT, μ' (A.perm + 2 * A.w + (A.nT + 11) + s)
      = (((List.range A.w).filter fun i => t i < s).length : ℕ)) ∧
    SameOutside μ μ' A.perm A.room

/-- After the pass on the tiles, a list that was sorted by the codes is sorted by tile and code, and
the counters of the pass count the positions in the tiles below s. -/
theorem SwSorted.tile_succ {μ'' : ℕ → ℤ} (pre : SwPre lim μ A t x)
    (h : SwSorted μ A (fun i => x i % 10 ^ A.L) π μ')
    (passed : RadixPass.Post μ' A.tilePass π t μ'') :
    SwDone μ A t x μ'' := by
  obtain ⟨same, starts, π', stable, seg⟩ := passed
  dsimp only at starts
  have hperm := stable.perm.trans h.perm
  refine ⟨⟨π', hperm, seg, ?_⟩, fun s hs => ?_, h.same.trans same⟩
  · rw [List.map_congr_left (g := fun i => t i * 10 ^ A.L + x i % 10 ^ A.L)]
    · exact stable.sorted (B := 10 ^ A.L) (fun i _ => Nat.mod_lt _ (by positivity)) h.sorted
    · intro i hi
      rw [Nat.mod_eq_of_lt (pre.codeLt i (by simpa using hperm.mem_iff.1 hi))]
  · rw [show A.perm + 2 * A.w + (A.nT + 11) + s = A.perm + A.w + A.w + A.nT + 11 + s by omega,
      starts s hs, show cntLt (keyAt t π) s A.w = cntLt (keyAt t π) s π.length by rw [h.length],
      cntLt_keyAt, h.perm.countP_eq, List.countP_eq_length_filter]

/-- swTiles: the last pass. -/
theorem swTiles_ends (hpc : P[pCountSort]? = some countSortBody) (hpp : P[pCopy]? = some copyBody)
    (hd : d < lim.depth) (std : Std lim) (pre : SwPre lim μ A t x) {idx : ℤ}
    (h : SwState μ A (fun i => x i % 10 ^ A.L) idx σ) :
    Ends lim P d swTiles σ (84 * A.w + 58 * A.nT + 85) fun σ' => SwDone μ A t x σ'.mem := by
  obtain ⟨res, μ', π, rfl, sorted⟩ := h
  have hw := std.space_le
  have h100 := std.const_le
  have hspace := pre.space
  have hroom := A.room_eq
  -- the pass on the numbers of the tiles
  exact (radixPass_ends hpc hpp (sorted.tilePre std pre) (hT := by light_time)).mono le_rfl
    fun _ ⟨_, passed⟩ => sorted.tile_succ pre passed

/-! ## The routine -/

/-- The body of sortWanted achieves SwDone; the time is the sum of the times of the three parts and
of the test. -/
theorem sortWantedBody_ends (hpc : P[pCountSort]? = some countSortBody)
    (hpp : P[pCopy]? = some copyBody) (hd : d < lim.depth) (std : Std lim)
    (pre : SwPre lim μ A t x) :
    Ends lim P d sortWantedBody ⟨frame [A.w, A.L, A.nT, A.tid, A.dgt, A.perm], μ⟩
      (13 * A.w + 6 + 4 + (A.L * (84 * A.w + 58 * 10 + 89) + 6) + (84 * A.w + 58 * A.nT + 85))
      fun σ' => SwDone μ A t x σ'.mem := by
  have hw := std.space_le
  have h100 := std.const_le
  -- The two further locals, the counter and the result, are 0 at the start.
  rw [← frame_append_zeros _ 2]
  -- perm[i] := i for i < w
  light_piece (swInit_ends std pre 0 0) with _ ⟨res, μ', π, rfl, sorted⟩
  -- if 0 < w
  refine Ends.iteThen (fun hpos => ?_) (fun hzero => ?_)
  · -- the passes on the digits, then the pass on the tiles
    refine Ends.next _ ((swDigits_ends hpc hpp hd std pre (by simpa using hpos)
      ⟨res, μ', π, rfl, sorted⟩).mono le_rfl fun _ h => ?_)
    exact (swTiles_ends hpc hpp hd std pre h).mono (by simp; omega) fun _ h => h
  · -- skip, then the pass on the tiles; the empty list is sorted
    obtain rfl : π = [] := List.length_eq_zero_iff.1 (by
      have := sorted.length
      simp at hzero
      omega)
    refine Ends.next 0 (Ends.skip ?_)
    exact (swTiles_ends hpc hpp hd std pre
      ⟨res, μ', [], rfl, { sorted with sorted := by simp }⟩).mono (by simp; omega) fun _ h => h

/-- **sortWanted** meets its entry of the map, with the constant 97. -/
theorem sortWanted_entry (std : Std lim) (hpc : P[pCountSort]? = some countSortBody)
    (hpp : P[pCopy]? = some copyBody) (hps : P[pSortWanted]? = some sortWantedBody) {c : ℕ}
    (hc : 97 ≤ c) : SortWantedSpec lim P c := by
  intro A μ t x pre d hd
  refine .mono_const (.of_body hps
    ((sortWantedBody_ends hpc hpp (by omega) std pre).mono ?_ fun _ h => h)) hc
  -- 97 ((L + 1) (w + 10) + nT + 1) = L (97 w + 970) + 97 w + 97 nT + 1067
  have hmul : A.L * (84 * A.w + 58 * 10 + 89) ≤ A.L * (97 * A.w + 970) :=
    Nat.mul_le_mul_left A.L (by omega)
  have hexp : 97 * ((A.L + 1) * (A.w + 10) + A.nT + 1)
      = A.L * (97 * A.w + 970) + 97 * A.w + 97 * A.nT + 1067 := by ring
  rw [hexp]
  linarith [hmul]

end Light.Sec2

end
end

section

/-!
# Theorem 5: the program

The list of the procedures of Theorem 5's program, in the order of their numbers.  An entry is the
specification of a procedure together with a bound on its time, a constant times a shape.  In every
program that begins with this list, the procedures that the shared stage calls meet their entries
with the constant cShared5 (sharedCallees_of_prefix), and those that the solver calls with the
constant cMain5 (mainCallees_of_prefix).
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp ThreeSumApsp.WordRam

/-- The program of Theorem 5.  The numbers of the procedures begin with 1; number 0 is empty. -/
def program5 : Program :=
  [.skip, sharedBody, powBody, binomBody, sqrtBody, Subsets.subsetTableBody, countersBody,
   digitsBody, coefBody, bandArrayBody, encStepBody, encodeBody pEncStep pEncode, encodeBandsBody,
   Wanted.wantedBody, countSortBody, sortWantedBody, segBoundsBody, unionBody, pickBody, prunedBody,
   runTilesBody, reportBody, fillBody, copyBody, gatherBody, thm5Body]

/-- The program has 26 procedures. -/
theorem length_program5 : program5.length = 26 := rfl

/-- A procedure of program5 is a procedure, with the same number, of every program that begins with
program5. -/
theorem at_prefix {p : ℕ} {body : Stmt} (h : program5[p]? = some body) (R : Program) :
    (program5 ++ R)[p]? = some body :=
  getElem?_append_of_eq_some h R

/-! ## All entries -/

/-- The constant of the procedures that the shared stage calls. -/
def cShared5 : ℕ := 2000

/-- The constant of the procedures that the solver calls. -/
def cMain5 : ℕ := 12 * cShared5 + 600 + 5560

/-- The procedures that the shared stage calls meet their entries. -/
theorem sharedCallees_of_prefix (R : Program) (lim : Limits) (std : Std lim) :
    SharedCallees lim (program5 ++ R) cShared5 where
  pow := pow_entry std (at_prefix rfl R) (by decide)
  binom := binom_entry std (at_prefix rfl R) (by decide)
  sqrt := sqrt_entry (at_prefix rfl R) (by decide)
  coef := coef_entry std (at_prefix rfl R) (by decide)
  subsets := subsets_entry std (at_prefix rfl R) (by decide)
  counters := counters_entry std (at_prefix rfl R) (by decide)
  digits := digits_entry std (at_prefix rfl R) (by decide)
  bandsL := encodeBandsL_entry std (at_prefix rfl R) (bandArrayL_entry std (at_prefix rfl R))
    (encodeL_entry std (at_prefix rfl R) (at_prefix rfl R)) (by decide)
  bandsR := encodeBandsR_entry std (at_prefix rfl R) (bandArrayR_entry std (at_prefix rfl R))
    (encodeR_entry std (at_prefix rfl R) (at_prefix rfl R)) (by decide)

/-- **The procedures that the solver calls meet their entries**, in every program that begins with
program5. -/
theorem mainCallees_of_prefix (R : Program) (lim : Limits) (std : Std lim) :
    MainCallees lim (program5 ++ R) cMain5 where
  shared := shared_entry std (at_prefix rfl R) (sharedCallees_of_prefix R lim std) (by decide)
  wanted := wanted_entry std (at_prefix rfl R) (by decide)
  sort := sortWanted_entry std (at_prefix rfl R) (at_prefix rfl R) (at_prefix rfl R) (by decide)
  gather := gather_entry std (at_prefix rfl R) (by decide)
  tiles := runTiles_entry std (at_prefix rfl R)
    (pruned_entry std (at_prefix rfl R) (at_prefix rfl R) (at_prefix rfl R) (at_prefix rfl R)
      (at_prefix rfl R)) (by decide)
  report := report_entry std (at_prefix rfl R) (by decide)

end Light.Sec2

end
end

section

/-!
# The running-time claim "Theorem 5" for the light model, for the program of Theorem 5

programThin is program5 followed by regimeBody (the test whether an instance is in the regime of
Theorem 5), thinBruteBody (the brute force, for the instances outside it) and thinBody (the solver
for all instances). claim_theorem_5: it solves the thin matrix product on all instances, and for D ≥
4 a power of four, N ≥ D^18, w ≤ N²/√D and entries of at most N^c its time is at most a constant
times N² log² D / D^{1/18}. This is thin_claim for the program and the solver of Theorem 5.
-/

@[expose] public section

namespace Light.Sec2

open ThreeSumApsp

/-- The program of the thin matrix product on all instances. -/
def programThin : Program := program5 ++ [regimeBody, thinBruteBody, thinBody]

/-- **Theorem 5**, for programs of the light language. -/
theorem claim_theorem_5 : Claim.Theorem_5 lightModel :=
  thin_claim length_program5 rfl fun R => thm5_spec (mainCallees_of_prefix R)

end Light.Sec2

end
end

section

/-!
# The cells of the directory, by name

The routines of Section 4 find the sizes and the addresses of the tables in the directory, the
first cells of the block.  `DirCells p b0 μ` says what the cells that they read hold, one equation
for each cell, under the name that the cell has in the program texts (`Dir.bands`, `Dir.encA`, …).
A proof that treats `x := mem[b0 + Dir.bands]` names the equation `bands`.  The shared stage
establishes all of them (`SharedReadyP.dirCells`).
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp

/-- What the cells of the directory that the routines of Section 4 read hold. -/
structure DirCells (p : Sec2.Par) (b0 : ℕ) (μ : ℕ → ℤ) : Prop where
  levels : μ b0 = (p.L : ℕ)
  inner : μ (b0 + 1) = (p.m : ℕ)
  outer : μ ((b0 : ℤ) + 4).toNat = (p.Lo : ℕ)
  blocks : μ ((b0 : ℤ) + 7).toNat = (p.K0 : ℕ)
  bands : μ ((b0 : ℤ) + 9).toNat = (p.nB : ℕ)
  leaves : μ ((b0 : ℤ) + 10).toNat = (p.T : ℕ)
  mask : μ ((b0 : ℤ) + 21).toNat = (p.aMASK b0 : ℕ)
  band : μ ((b0 : ℤ) + 22).toNat = (p.aBAND b0 : ℕ)
  block : μ ((b0 : ℤ) + 23).toNat = (p.aBLOCK b0 : ℕ)
  digits : μ ((b0 : ℤ) + 24).toNat = (p.aDIG3 b0 : ℕ)
  encA : μ ((b0 : ℤ) + 26).toNat = (p.aENCA b0 : ℕ)
  encB : μ ((b0 : ℤ) + 27).toNat = (p.aENCB b0 : ℕ)
  sharedEnd : μ ((b0 : ℤ) + 30).toNat = (aWD p b0 : ℕ)

/-- After the shared stage the directory holds what `DirCells` says. -/
theorem _root_.Light.Sec2.SharedReadyP.dirCells {p : Sec2.Par} {hmL : p.m ≤ p.L} {aX aY b0 : ℕ}
    {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ} {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ} {μ : ℕ → ℤ}
    (h : Sec2.SharedReadyP p hmL aX aY b0 X Y μ) : DirCells p b0 μ where
  levels := dir_cell h (j := Dir.levels) (by norm_num)
  inner := dir_cell h (j := Dir.inner) (by norm_num)
  outer := h.dir_read (j := Dir.outer) (by norm_num)
  blocks := h.dir_read (j := Dir.blocks) (by norm_num)
  bands := h.dir_read (j := Dir.bands) (by norm_num)
  leaves := h.dir_read (j := Dir.leaves) (by norm_num)
  mask := h.dir_read (j := Dir.mask) (by norm_num)
  band := h.dir_read (j := Dir.band) (by norm_num)
  block := h.dir_read (j := Dir.block) (by norm_num)
  digits := h.dir_read (j := Dir.digits) (by norm_num)
  encA := h.dir_read (j := Dir.encA) (by norm_num)
  encB := h.dir_read (j := Dir.encB) (by norm_num)
  sharedEnd := h.dir_read (j := Dir.sharedEnd) (by norm_num)

end Light.Sec4

end
end

section

/-!
# The preprocessing of Theorem 30, at a given place of the memory

Proof of Theorem 30, "Preprocessing". The routine first runs the stage that it shares with
Theorem 5: the list of the subsets, the tables for the rows and columns, and the encodings of all
row bands and column bands, at the leaves with at most m nines (the pruned shared stage). It notes t
in the directory, computes the addresses of the areas of Section 4 (preCoreAddr), starts the trie
area with the array [0], and computes the values of all the boxes of all tiles, by Lemma 29
(preCoreFinish). The routine allTiles is handed the encodings as the memory holds them; at the
leaves that it reads they are the true ones (`allTries_mem_eq`). There is one lemma for each of the
two named parts; preCore_spec puts them behind the shared stage.
-/

@[expose] public section

namespace Light.Sec4

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The program -/

namespace PreCore

/-- The local variables of preCore: the arguments L, m, t, N, D, aX, aY, b0; a local for results
that are not used; the address of WD, the number nB, the addresses of CUR, BOX, FP, ROOTS, the
number m - t, and the address of TR. -/
abbrev Levels : ℕ := 0
@[inherit_doc Levels] abbrev Inner : ℕ := 1
@[inherit_doc Levels] abbrev Switch : ℕ := 2
@[inherit_doc Levels] abbrev Size : ℕ := 3
@[inherit_doc Levels] abbrev Width : ℕ := 4
@[inherit_doc Levels] abbrev MatX : ℕ := 5
@[inherit_doc Levels] abbrev MatY : ℕ := 6
@[inherit_doc Levels] abbrev Base : ℕ := 7
@[inherit_doc Levels] abbrev Void : ℕ := 8
@[inherit_doc Levels] abbrev Digits : ℕ := 9
@[inherit_doc Levels] abbrev Bands : ℕ := 10
@[inherit_doc Levels] abbrev Cur : ℕ := 11
@[inherit_doc Levels] abbrev Box : ℕ := 12
@[inherit_doc Levels] abbrev Free : ℕ := 13
@[inherit_doc Levels] abbrev Roots : ℕ := 14
@[inherit_doc Levels] abbrev Last : ℕ := 15
@[inherit_doc Levels] abbrev Tries : ℕ := 16

end PreCore

open PreCore in
/-- The addresses of the areas of Section 4, which lie one behind the other from WD on. -/
def preCoreAddr : Stmt :=
  .set Digits (M (v Base +' k Dir.sharedEnd)) ;;
  .set Bands (M (v Base +' k Dir.bands)) ;;
  .set Cur (v Digits +' v Levels) ;;
  .set Box (v Cur +' v Levels) ;;
  .set Free (v Box +' v Levels +' v Inner) ;;
  .set Roots (v Free +' k 1) ;;
  .set Last (v Inner -' v Switch) ;;
  .set Tries (v Roots +' v Bands *' v Bands)

open PreCore in
/-- The trie array starts as [0], of length 1; then the tries of all tiles. -/
def preCoreFinish : Stmt :=
  .store (v Tries) (k 0) ;;
  .store (v Free) (k 1) ;;
  .call Proc.allTiles [M (v Base +' k Dir.encA), M (v Base +' k Dir.encB), v Bands,
    M (v Base +' k Dir.leaves), v Roots, v Tries, v Free, v Cur, v Box, v Levels, v Last] Void

open PreCore in
/-- preCore(L, m, t, N, D, aX, aY, b0) builds the data structure for the matrices at aX and aY in
the block from b0 on. -/
def preCoreBody : Stmt :=
  .call Sec2.pSharedP [v Levels, v Inner, v Size, v Width, v MatX, v MatY, v Base] Void ;;
  .store (v Base +' k Dir.switch) (v Switch) ;;
  preCoreAddr ;;
  preCoreFinish

/-- What the locals hold after the shared stage; r is its result. -/
def preShared (p : Sec2.Par) (t aX aY b0 : ℕ) (r : ℤ) : List ℤ :=
  [p.L, p.m, t, p.N, p.D, aX, aY, b0, r]

/-- What the locals hold after the addresses have been computed. -/
def preLocals (p : Sec2.Par) (t aX aY b0 : ℕ) (r : ℤ) : List ℤ :=
  preShared p t aX aY b0 r ++ [(aWD p b0 : ℤ), p.nB, aCUR p b0, aBOX p b0, aFP p b0, aROOTS p b0,
    (p.m - t : ℕ), aTR p b0]

variable {lim : Limits} {P : Program} {d : ℕ} {p : Sec2.Par} {t : ℕ} {hmL : p.m ≤ p.L}
  {aX aY b0 : ℕ} {X : Matrix (Fin p.N) (Fin (D p.m)) ℤ} {Y : Matrix (Fin (D p.m)) (Fin p.N) ℤ}
  {U : ℤ} {μ : ℕ → ℤ}

/-! ## The addresses -/

/-- The addresses of the areas of Section 4 are computed as the map says. -/
theorem preCoreAddr_spec (ht : t ≤ p.m) (hlim : Lim30 lim p t b0 U)
    (hSR : Sec2.SharedReadyP p hmL aX aY b0 X Y μ) (r : ℤ) :
    Ends lim P d preCoreAddr ⟨frame (preShared p t aX aY b0 r), μ⟩ 38
      (· = ⟨frame (preLocals p t aX aY b0 r), μ⟩) := by
  have dir := hSR.dirCells
  light_facts hlim hlim.std
  obtain ⟨⟩ := areas p t b0
  unfold preLocals preShared
  -- the product nB², in the integers
  have hsq : ((p.nB * p.nB : ℕ) : ℤ) ≤ lim.space := by
    exact_mod_cast (by omega : p.nB * p.nB ≤ lim.space)
  have htr : ((aROOTS p b0 + p.nB * p.nB : ℕ) : ℤ) = aTR p b0 := by
    exact_mod_cast (by omega : aROOTS p b0 + p.nB * p.nB = aTR p b0)
  have hsq0 : (0 : ℤ) ≤ (p.nB : ℤ) * p.nB := by positivity
  push_cast at hsq htr
  -- digits := dir[30]; bands := dir[9]
  light_set (aWD p b0 : ℕ) using dir.sharedEnd
  light_set (p.nB : ℕ) using dir.bands
  -- cur := digits + L; box := cur + L; free := box + L + m; roots := free + 1
  light_set (aCUR p b0 : ℕ)
  light_set (aBOX p b0 : ℕ)
  light_set (aFP p b0 : ℕ)
  light_set (aROOTS p b0 : ℕ)
  -- last := m - t; tries := roots + nB nB
  light_set (p.m - t : ℕ)
  light_set (aTR p b0 : ℕ)
  rfl

/-! ## The tries -/

/-- The arguments of the call of allTiles, and the data behind them: the encodings are what the
memory μ holds. -/
def allArgs (p : Sec2.Par) (t b0 : ℕ) (μ : ℕ → ℤ) : AllTilesArgs where
  L := p.L
  m := p.m
  t := t
  nB := p.nB
  encA := memRow p b0 μ
  encB := memCol p b0 μ
  aENCA := p.aENCA b0
  aENCB := p.aENCB b0
  aR := aROOTS p b0
  tr := aTR p b0
  cap := trieCap p t
  fp := aFP p b0
  cur := aCUR p b0
  box := aBOX p b0

/-- The block, after the shared stage and with the trie array [0], holds what allTiles assumes. -/
theorem allArgs_pre (h : Lim30 lim p t b0 U) (ht : t ≤ p.m) (hX : ∀ i j, |X i j| ≤ U)
    (hY : ∀ i j, |Y i j| ≤ U) (hSR : Sec2.SharedReadyP p hmL aX aY b0 X Y μ)
    (hTM : TrieMem μ (aTR p b0) (trieCap p t) (aFP p b0) [0]) :
    AllTilesPre lim μ (allArgs p t b0 μ) := by
  -- a negative bound U is possible only if there are no entries; then 0 is a bound as well
  obtain ⟨U', hU0, hX', hY', hvalue⟩ : ∃ U' : ℤ, 0 ≤ U' ∧ (∀ i j, |X i j| ≤ U') ∧
      (∀ i j, |Y i j| ≤ U') ∧ 10 ^ p.m * ((7 ^ p.L * U') * (7 ^ p.L * U')) ≤ lim.word := by
    rcases le_or_gt 0 U with h0 | h0
    · exact ⟨U, h0, hX, hY, h.value⟩
    · have hword : (0 : ℤ) ≤ lim.word := le_trans (by norm_num) h.std.const_le
      exact ⟨0, le_rfl, fun i j => absurd ((abs_nonneg _).trans (hX i j)) (not_le.mpr h0),
        fun i j => absurd ((abs_nonneg _).trans (hY i j)) (not_le.mpr h0), by simpa using hword⟩
  have hsp := h.space
  have hT : 10 ^ p.L = p.T := rfl
  obtain ⟨⟩ := areas p t b0
  exact
    { std := h.std
      t_le := ht
      m_le := hmL
      value_le := ⟨7 ^ p.L * U', 7 ^ p.L * U',
        fun β hβ τ hτ => by
          change |memRow p b0 μ β τ| ≤ _
          rw [memRow_eq hSR hβ τ hτ]
          exact (abs_enc_le hmL X Y U' hU0 hX' hY' β β).1 τ,
        fun β hβ τ hτ => by
          change |memCol p b0 μ β τ| ≤ _
          rw [memCol_eq hSR hβ τ hτ]
          exact (abs_enc_le hmL X Y U' hU0 hX' hY' β β).2 τ, hvalue⟩
      pow_le := h.pow_le
      cap_ge := le_rfl
      order := by simp only [allArgs]; rw [hT]; omega
      segA := fun β _ => seg_memEnc μ _ p.L
      segB := fun β _ => seg_memEnc μ _ p.L
      trie := hTM }

/-- The trie area with the array [0], after the two stores. -/
theorem trieMem_start (p : Sec2.Par) (t b0 : ℕ) (μ : ℕ → ℤ) :
    TrieMem (Function.update (Function.update μ (aTR p b0) 0) (aFP p b0) 1) (aTR p b0)
      (trieCap p t) (aFP p b0) [0] := by
  obtain ⟨⟩ := areas p t b0
  refine ⟨fun i hi => ?_, Function.update_self .., by simp [trieCap], Or.inl (by omega)⟩
  obtain rfl : i = 0 := by simpa using hi
  rw [Nat.add_zero, Function.update_of_ne (by omega), Function.update_self]
  rfl

/-- After the shared stage, the last part completes the data structure; it changes only cells from
CUR to the end of the block. -/
theorem preCoreFinish_spec (hAll : AllTilesSpec lim P) (hlim : Lim30 lim p t b0 U) (ht : t ≤ p.m)
    (hX : ∀ i j, |X i j| ≤ U) (hY : ∀ i j, |Y i j| ≤ U) (hd : d + 5 ≤ lim.depth) (r : ℤ)
    (hSR : Sec2.SharedReadyP p hmL aX aY b0 X Y μ) (hcellT : μ (b0 + 31) = t) :
    Ends lim P d preCoreFinish ⟨frame (preLocals p t aX aY b0 r), μ⟩
      (tAllTiles p.L p.m t p.nB + 28) fun σ' =>
      DSReady p t hmL aX aY b0 X Y σ'.mem ∧
        SameOutside μ σ'.mem (aCUR p b0) (top p t b0 - aCUR p b0) := by
  light_facts hlim hlim.std
  have hend : p.sharedEnd b0 = aWD p b0 := rfl
  obtain ⟨⟩ := areas p t b0
  unfold preLocals preShared
  -- TR[0] := 0; FP := 1
  light_store (aTR p b0) 0
  light_store (aFP p b0) 1
  have hTM := trieMem_start p t b0 μ
  have same : SameOutside μ (Function.update (Function.update μ (aTR p b0) 0) (aFP p b0) 1)
      (aCUR p b0) (top p t b0 - aCUR p b0) :=
    (SameOutside.refl.update (by omega) 0).update (by omega) 1
  generalize Function.update (Function.update μ (aTR p b0) 0) (aFP p b0) 1 = μ₁ at *
  have hSR₁ : Sec2.SharedReadyP p hmL aX aY b0 X Y μ₁ :=
    hSR.of_agree fun b hb _ => same b (Or.inl (by omega))
  have dir := hSR₁.dirCells
  -- the tries of all tiles
  light_call (hAll _ μ₁ (allArgs_pre hlim ht hX hY hSR₁ hTM))
    using allArgs, dir.encA, dir.encB, dir.leaves, Sec2.Par.T with r' μ₂ ⟨hTM₂, hroots, same₂⟩
  -- the tries of the encodings as the memory holds them are those of the true encodings
  have htries : (allArgs p t b0 μ₁).tries = dsTries p t hmL X Y := allTries_mem_eq hSR₁
  rw [htries] at hTM₂ hroots
  have same' : SameOutside μ μ₂ (aCUR p b0) (top p t b0 - aCUR p b0) :=
    same.then same₂ fun b hb =>
      ⟨hb, by change b < aCUR p b0 ∨ aTR p b0 + trieCap p t ≤ b; omega⟩
  exact ⟨⟨hSR.of_agree fun b hb _ => same' b (Or.inl (by omega)),
    (same' _ (Or.inl (by omega))).trans hcellT, hroots, hTM₂.seg⟩, same'⟩

/-! ## The routine -/

/-- **preCore** meets its specification. -/
theorem preCore_spec {c : ℕ} (hP : P[Proc.preCore]? = some preCoreBody)
    (hShared : Sec2.SharedSpecP lim P c) (hAll : AllTilesSpec lim P) : PreCoreSpec lim P c := by
  intro p t hmL aX aY b0 X Y U μ ht hlim hX hY hMX hMY haX haY
  refine fun d hd => ⟨preCoreBody, hP, ?_⟩
  light_facts hlim hlim.std
  have hend : p.sharedEnd b0 = aWD p b0 := rfl
  obtain ⟨⟩ := areas p t b0
  unfold tPreCore
  -- the shared stage
  light_call (hShared p hmL aX aY b0 μ X Y U
    { space := by omega, matX := hMX, matY := hMY, belowX := haX, belowY := haY, absX := hX
      absY := hY, seven := hlim.enc, ten := hlim.pow }) with r μ₁ ⟨hSR₁, same₁⟩
  -- dir[31] := t
  light_store (b0 + 31) t
  have hSR₂ : Sec2.SharedReadyP p hmL aX aY b0 X Y (Function.update μ₁ (b0 + 31) t) :=
    hSR₁.of_agree fun b _ hb => Function.update_of_ne hb ..
  -- the addresses
  light_piece (preCoreAddr_spec ht hlim hSR₂ r) with _ rfl
  -- the tries
  refine (preCoreFinish_spec hAll hlim ht hX hY (by omega) r hSR₂ (Function.update_self ..)).mono
    (by simp; omega) ?_
  rintro σ' ⟨hDS, same₂⟩
  refine ⟨hDS, fun b hb => ?_⟩
  rw [same₂ b (by omega), Function.update_of_ne (by omega), same₁ b (by omega)]

end Light.Sec4

end
end

section

/-!
# What outDigits writes is the output string of the position

Nothing here is about programs.  The digits of the output string of a position are those that
outDigits writes (`digitsO_outStrOfPos`): both lists are the `L` digits of the code of the string
(`digitList_ofDigitList`, `digitList_outCodeOfPos`).
-/

public section

open ThreeSumApsp

namespace Light.Sec4

open ThreeSumApsp.Spec

/-! ## The digits of the output string of a position -/

/-- The digits of the output string of the position (I, J), for the computable layout. -/
theorem digitsO_outStrOfPos {L m : ℕ} (hmL : m ≤ L) (I J : ℕ) :
    digitsO (outStrOfPos (stdLayout hmL) I J) = outDigitsOfPos L m I J := by
  have hdigits := digitList_ofDigitList _ (digitsO_lt (outStrOfPos (stdLayout hmL) I J))
  rw [length_digitsO, ofDigitList_digitsO, codeO_outStrOfPos, digitList_outCodeOfPos] at hdigits
  exact hdigits.symm

end Light.Sec4

end
end
