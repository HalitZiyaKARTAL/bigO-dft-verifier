module

public import Submission.M32

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# A pass over an array

`pass c len dst e` is the loop "for c < len: dst[c] := e".  The rule `Ends.pass` says what it does:
if round j computes f j, then the loop writes f 0, …, f (n - 1) to the n cells from dst, changes
nothing else, and takes n (cost of e + 12) + 6 steps.  A routine whose only loop writes cell dst + c
in round c, with the length and dst in local variables, is an instance: its proof only says what
round j reads.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- for c < len: dst[c] := e.  The local c is the counter. -/
abbrev pass (c : ℕ) (len dst e : Expr) : Stmt := Stmt.for c len (.store (dst +' v c) e)

variable {μ : ℕ → ℤ} {dst j : ℕ} {f : ℕ → ℤ}

/-- After the pass the n cells hold the list of the values f 0, …, f (n - 1). -/
theorem seg_wrote {n : ℕ} {l : List ℤ} (hl : l.length = n)
    (h : ∀ i (hi : i < l.length), l[i] = f i) : Seg (wrote μ dst f n) dst l := fun i hi => by
  rw [wrote_done (hl ▸ hi), h i hi]

/-- A pass that writes g of the entries of a list leaves the list mapped by g. -/
theorem seg_wrote_map (g : ℤ → ℤ) (L : List ℤ) :
    Seg (wrote μ dst (fun i => g (L.getD i 0)) L.length) dst (L.map g) :=
  seg_wrote (List.length_map g) fun i hi => by
    rw [List.getElem_map, List.getD_eq_getElem _ _ (by simpa using hi)]

/-- **The rule for a pass.**  The locals x and y hold the length n and the address dst.  In round j
the locals are the given ones with j in the counter, and the memory is `wrote μ dst f j`; there the
expression e has to be safe and have the value f j. -/
theorem Ends.pass {c x y n T : ℕ} {e : Expr} {loc : ℕ → ℤ} {Q : State → Prop} (f : ℕ → ℤ)
    (round : ∀ j < n, e.Safe lim ⟨Function.update loc c j, wrote μ dst f j⟩ ∧
      e.val ⟨Function.update loc c j, wrote μ dst f j⟩ = f j)
    (done : Q ⟨Function.update loc c n, wrote μ dst f n⟩)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst + n ≤ lim.space) (hlen : loc x = n)
    (haddr : loc y = dst) (hx : x ≠ c := by decide) (hy : y ≠ c := by decide)
    (hT : n * (e.cost + 12) + 6 ≤ T := by light_time) :
    Ends lim P d (pass c (v x) (v y) e) ⟨loc, μ⟩ T Q := by
  refine Ends.forMem (fun j μ' => μ' = wrote μ dst f j) n _ wrote_zero.symm
    (fun j μ' hj hμ' => Ends.block ?round le_rfl)
    (fun μ' h => by rw [h]; exact done)
    (fun j μ' _ _ => ⟨trivial, (Function.update_of_ne hx _ _).trans hlen⟩) (by omega)
    (le_trans (le_of_eq (by simp only [Stmt.blockCost, Expr.cost]; ring)) hT)
  -- Round j: dst[j] := e.
  subst hμ'
  obtain ⟨hs, hv⟩ := round j hj
  have qc : Function.update loc c (j : ℤ) c = j := Function.update_self ..
  have qy : Function.update loc c (j : ℤ) y = dst := by rw [Function.update_of_ne hy, haddr]
  refine ⟨⟨?_, hs, ?_⟩, rfl, ?_⟩
  · simp only [Expr.Safe, Expr.val, Op.eval, qc, qy, true_and, abs_le]
    omega
  · simp only [Expr.val, Op.eval, qc, qy, Limits.Addr]
    omega
  · simp only [Stmt.after, Expr.val, Op.eval, qc, qy, hv, toNat_natCast_add_natCast, wrote_succ]

end Light

end
end

section

/-!
# Copying and filling a segment

copy(src, dst, n) copies n cells from src to dst (the two segments do not overlap), within
`copyTime n` steps.  fill(dst, n, x) writes x into n cells from dst, within `fillTime n` steps.
Both change no other cell (`copy_meets`, `fill_meets`).  Each of the two is one pass over the cells
from dst, so `Ends.pass` says what it does, and the proof only says what round i reads.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## copy -/

namespace Copy

/-- The local variables of copy: the arguments src, dst and n, and the counter. -/
abbrev Src : ℕ := 0
@[inherit_doc Src] abbrev Dst : ℕ := 1
@[inherit_doc Src] abbrev Len : ℕ := 2
@[inherit_doc Src] abbrev Idx : ℕ := 3

end Copy

open Copy in
/-- copy(src, dst, n): for i < n, dst[i] := src[i]. -/
def copyBody : Stmt := pass Idx (v Len) (v Dst) (M (v Src +' v Idx))

/-- The time of copy. -/
@[simp] def copyTime (n : ℕ) : ℕ := 16 * n + 6

/-- **copy(src, dst, n)** copies the n cells from src to dst and changes nothing else. -/
theorem copy_meets {p : ℕ} (hp : P[p]? = some copyBody) {μ : ℕ → ℤ} {src dst n : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hsrc : src + n ≤ lim.space) (hdst : dst + n ≤ lim.space)
    (hsep : Apart src n dst n) :
    Meets lim P p d [(src : ℤ), dst, n] μ (copyTime n) fun _ μ' =>
      (∀ i < n, μ' (dst + i) = μ (src + i)) ∧ SameOutside μ μ' dst n := by
  refine .of_body hp (Ends.pass (fun i => μ (src + i)) (fun i hi => ?_)
    ⟨fun i hi => wrote_done (f := fun i => μ (src + i)) hi, by light_keep⟩ hw hdst rfl rfl
    (hT := by light_time [copyTime]))
  -- Round i reads src[i], which no earlier round has written.
  have hread : wrote μ dst (fun i => μ (src + i)) i (src + i) = μ (src + i) :=
    wrote_rest (by omega)
  light_side [hread]

/-! ## fill -/

namespace Fill

/-- The local variables of fill: the arguments dst, n and x, and the counter. -/
abbrev Dst : ℕ := 0
@[inherit_doc Dst] abbrev Len : ℕ := 1
@[inherit_doc Dst] abbrev Val : ℕ := 2
@[inherit_doc Dst] abbrev Idx : ℕ := 3

end Fill

open Fill in
/-- fill(dst, n, x): for i < n, dst[i] := x. -/
def fillBody : Stmt := pass Idx (v Len) (v Dst) (v Val)

/-- The time of fill. -/
@[simp] def fillTime (n : ℕ) : ℕ := 13 * n + 6

/-- **fill(dst, n, x)** writes x into the n cells from dst and changes nothing else. -/
theorem fill_meets {p : ℕ} (hp : P[p]? = some fillBody) {μ : ℕ → ℤ} {dst n : ℕ} {x : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst + n ≤ lim.space) :
    Meets lim P p d [(dst : ℤ), n, x] μ (fillTime n) fun _ μ' =>
      Seg μ' dst (List.replicate n x) ∧ SameOutside μ μ' dst n :=
  .of_body hp (Ends.pass (fun _ => x) (fun i hi => by light_side)
    ⟨seg_wrote List.length_replicate fun i hi => List.getElem_replicate .., by light_keep⟩
    hw hdst rfl rfl (hT := by light_time [fillTime]))

end Light

end
end

section

/-!
# One encoding step (step (2) of Full, Section 2.3.1)

"For each term λ of Schönhage's identity, form A_λ := ∑_s φ_λ(s) a_s and B_λ := ∑_t ψ_λ(t) b_t."
The array a is in 7 n consecutive cells at src, slice after slice; the coefficients of all the forms
are in a table at tab, seven for each term; the array A_λ is written to n cells at dst.  B_λ is
formed by the same procedure, from the array b and the table of the coefficients of the ψ_λ.

`encStepVal` is the sum that belongs in a cell, summand by summand.  Its partial sums are small
(`EncStepPre.val_bounds`), and it does not change while the cells of `dst` are written
(`EncStepPre.val_congr`).  `encStepSum_spec` forms one sum, and `encStep_meets` runs through the
cells.
-/

@[expose] public section

namespace Light.Sec2

open Finset ThreeSumApsp

namespace EncStep

/-- The local variables of encStep: the arguments src, dst, n, lam, tab; the cell j of dst; the sum;
the number s of the summand. -/
abbrev Src : ℕ := 0
@[inherit_doc Src] abbrev Dest : ℕ := 1
@[inherit_doc Src] abbrev Len : ℕ := 2
@[inherit_doc Src] abbrev TermNo : ℕ := 3
@[inherit_doc Src] abbrev Table : ℕ := 4
@[inherit_doc Src] abbrev Cell : ℕ := 5
@[inherit_doc Src] abbrev Acc : ℕ := 6
@[inherit_doc Src] abbrev Var : ℕ := 7

end EncStep

open EncStep

/-- One summand: Acc := Acc + tab[7 lam + s] · src[s n + j]. -/
def encStepAdd : Stmt :=
  .set Acc
    (v Acc +' M (v Table +' k 7 *' v TermNo +' v Var) *' M (v Src +' v Var *' v Len +' v Cell))

/-- The sum over s < 7 of tab[7 lam + s] · src[s n + j]. -/
def encStepSum : Stmt := .for Var (k 7) encStepAdd

/-- One cell of dst. -/
def encStepCell : Stmt := .set Acc (k 0) ;; encStepSum ;; .store (v Dest +' v Cell) (v Acc)

/-- encStep(src, dst, n, lam, tab): for j < n, dst[j] := ∑_{s < 7} tab[7 lam + s] · src[s n + j]. -/
def encStepBody : Stmt := .for Cell (v Len) encStepCell

/-! ## The sums -/

/-- The first s summands of what encStep writes at dst + j. -/
def encStepVal (μ : ℕ → ℤ) (src lam tab n j s : ℕ) : ℤ :=
  ∑ i ∈ range s, μ (tab + 7 * lam + i) * μ (src + i * n + j)

/-- What encStep writes at dst + c. -/
abbrev encStepOut (μ : ℕ → ℤ) (src lam tab n : ℕ) : ℕ → ℤ := fun c => encStepVal μ src lam tab n c 7

/-- One more summand. -/
private theorem encStepVal_succ (μ : ℕ → ℤ) (src lam tab n j s : ℕ) :
    encStepVal μ src lam tab n j (s + 1)
      = encStepVal μ src lam tab n j s + μ (tab + 7 * lam + s) * μ (src + s * n + j) :=
  Finset.sum_range_succ ..

/-- The hypotheses of `encStep`: the seven coefficients and the array at `src` lie below the `n`
cells at `dst`, which lie in the memory; the coefficients are -1, 0 or 1, the numbers are at most
`V` in absolute value, and `7 V` fits in a word. -/
structure EncStepPre (lim : Limits) (μ : ℕ → ℤ) (src dst n lam tab : ℕ) (V : ℤ) : Prop where
  std : Std lim
  tab_le : tab + 7 * lam + 7 ≤ dst
  src_le : src + 7 * n ≤ dst
  dst_le : dst + n ≤ lim.space
  coef : ∀ i < 7, -1 ≤ μ (tab + 7 * lam + i) ∧ μ (tab + 7 * lam + i) ≤ 1
  vals : ∀ i < 7 * n, -V ≤ μ (src + i) ∧ μ (src + i) ≤ V
  word_bound : 7 * V ≤ lim.word

variable {lim : Limits} {P : Program} {d : ℕ} {μ μ' : ℕ → ℤ} {src dst n lam tab j : ℕ} {V : ℤ}

/-- The product of a coefficient in {-1, 0, 1} and a number of absolute value at most `V`. -/
theorem enc_coef_mul_bound {x y V : ℤ} (hx : -1 ≤ x ∧ x ≤ 1) (hy : -V ≤ y ∧ y ≤ V) :
    -V ≤ x * y ∧ x * y ≤ V := by
  have h : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases h with rfl | rfl | rfl <;> constructor <;> omega

/-- A sum of `s` numbers of absolute value at most `V` is at most `s V` in absolute value. -/
theorem enc_sum_bound {f : ℕ → ℤ} {V : ℤ} (s : ℕ) (h : ∀ i < s, -V ≤ f i ∧ f i ≤ V) :
    -(s * V) ≤ ∑ i ∈ range s, f i ∧ ∑ i ∈ range s, f i ≤ s * V := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hsum := ih fun i hi => h i (by omega)
    have hnew := h s (by omega)
    rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    omega

namespace EncStepPre

/-- One summand is at most `V` in absolute value. -/
private theorem summand_bounds (pre : EncStepPre lim μ src dst n lam tab V) (hj : j < n) {s : ℕ}
    (hs : s < 7) : -V ≤ μ (tab + 7 * lam + s) * μ (src + s * n + j) ∧
      μ (tab + 7 * lam + s) * μ (src + s * n + j) ≤ V := by
  have hval := pre.vals (s * n + j) (Nat.mul_add_lt_mul hs hj)
  rw [← Nat.add_assoc] at hval
  exact enc_coef_mul_bound (pre.coef s hs) hval

/-- The sum of `s` summands is at most `s V` in absolute value. -/
private theorem val_bounds (pre : EncStepPre lim μ src dst n lam tab V) (hj : j < n) {s : ℕ}
    (hs : s ≤ 7) :
    -(s * V) ≤ encStepVal μ src lam tab n j s ∧ encStepVal μ src lam tab n j s ≤ s * V :=
  enc_sum_bound s fun _ hi => pre.summand_bounds hj (by omega)

/-- The hypotheses still hold when cells of `dst` have been written. -/
theorem keep (pre : EncStepPre lim μ src dst n lam tab V) (same : SameOutside μ μ' dst n) :
    EncStepPre lim μ' src dst n lam tab V := by
  light_facts pre
  exact { pre with
    coef := fun i hi => by rw [same _ (by omega)]; exact pre.coef i hi
    vals := fun i hi => by rw [same _ (by omega)]; exact pre.vals i hi }

/-- The sums do not change when cells of `dst` are written. -/
private theorem val_congr (pre : EncStepPre lim μ src dst n lam tab V)
    (same : SameOutside μ μ' dst n) (hj : j < n) :
    encStepVal μ' src lam tab n j 7 = encStepVal μ src lam tab n j 7 := by
  light_facts pre
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi7 : i < 7 := Finset.mem_range.mp hi
  have hlt : i * n + j < 7 * n := Nat.mul_add_lt_mul hi7 hj
  rw [same _ (by omega), same _ (by omega)]

end EncStepPre

/-! ## The program -/

variable {T : ℕ} {Q : State → Prop}

/-- **One sum**: the loop over the seven summands leaves the sum for cell j in the local Acc. -/
theorem encStepSum_spec (pre : EncStepPre lim μ src dst n lam tab V) (hj : j < n) {s₀ : ℤ}
    (done : Q ⟨frame [src, dst, n, lam, tab, j, encStepVal μ src lam tab n j 7, (7 : ℕ)], μ⟩)
    (hT : 202 ≤ T) :
    Ends lim P d encStepSum ⟨frame [src, dst, n, lam, tab, j, 0, s₀], μ⟩ T Q := by
  light_facts pre pre.std
  -- for Var < 7
  refine Ends.for (fun s σ => σ =
      ⟨frame [src, dst, n, lam, tab, j, encStepVal μ src lam tab n j s, s], μ⟩) 7
    encStepAdd.blockCost ?start ?round ?done ?bound (by omega) (by simp [encStepAdd]; omega)
  case start => simp [update_frame_setLocal, encStepVal]
  case done => exact fun _ _ h => h ▸ done
  case bound => exact fun s _ _ _ h => h ▸ by light_side
  case round =>
    rintro s _ hs - rfl
    -- The two cells that are read, and the sizes of the numbers.
    have hlt : s * n + j < 7 * n := Nat.mul_add_lt_mul hs hj
    have hsum := pre.val_bounds hj (show s ≤ 7 by omega)
    have hnew := pre.summand_bounds hj hs
    have hnext := pre.val_bounds hj (show s + 1 ≤ 7 by omega)
    have hsV : ((s + 1 : ℕ) : ℤ) * V ≤ 7 * V := by
      have hV : 0 ≤ V := by have := pre.vals 0 (by omega); omega
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hV
    have hcoef : ((tab : ℤ) + 7 * lam + s).toNat = tab + 7 * lam + s := by omega
    have hcell : ((src : ℤ) + s * n + j).toNat = src + s * n + j := by
      rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_add, Int.toNat_natCast]
    have hprod : ((s * n : ℕ) : ℤ) = s * n := Nat.cast_mul s n
    -- Acc := Acc + tab[7 lam + Var] * src[Var n + Cell]
    unfold encStepAdd
    refine Ends.setTo (encStepVal μ src lam tab n j (s + 1)) ⟨by simp, ?_⟩ ?_
    · simp [update_frame_setLocal]
    · rw [encStepVal_succ] at hnext ⊢
      simp [Limits.Addr, abs_le, hcoef, hcell, -abs_mul]
      omega

/-- A bound on the number of steps of `encStep` on `n` cells. -/
def tEncStep (n : ℕ) : ℕ := 217 * n + 6

/-- **encStep** writes `∑_{s < 7} tab[7 lam + s] · src[s n + j]` to `dst[j]` for all `j < n` and
changes nothing else. -/
theorem encStep_meets {p : ℕ} (hp : P[p]? = some encStepBody)
    (pre : EncStepPre lim μ src dst n lam tab V) :
    Meets lim P p d [src, dst, n, lam, tab] μ (tEncStep n) fun _ μ' =>
      (∀ j < n, μ' (dst + j) = encStepVal μ src lam tab n j 7) ∧ SameOutside μ μ' dst n := by
  refine .of_body hp ?_
  light_facts pre pre.std
  -- for Cell < n: the first Cell cells of dst have been written
  refine Ends.forShape
    (fun j (s : ℤ × ℤ) μ' => ⟨frame [src, dst, n, lam, tab, j, s.1, s.2], μ'⟩)
    (fun j μ' => μ' = wrote μ dst (encStepOut μ src lam tab n) j) n 209 (0, 0) wrote_zero.symm
    ?round ?done (by rw [update_frame_setLocal, ← frame_append_zeros _ 2]; rfl)
    (hT := by simp [tEncStep]; omega)
  case done =>
    rintro s _ rfl
    exact ⟨fun j hj => wrote_done (f := encStepOut μ src lam tab n) hj,
      sameOutside_wrote (f := encStepOut μ src lam tab n) le_rfl⟩
  case round =>
    rintro j s _ hj rfl
    have same : SameOutside μ (wrote μ dst (encStepOut μ src lam tab n) j) dst n :=
      sameOutside_wrote hj.le
    unfold encStepCell
    -- Acc := 0; the sum; mem[dst + Cell] := Acc
    light_set 0
    refine Ends.next _ (encStepSum_spec (pre.keep same) hj ?_ le_rfl)
    rw [pre.val_congr same hj]
    light_store (dst + j) (encStepVal μ src lam tab n j 7)
    exact ⟨(encStepVal μ src lam tab n j 7, (7 : ℕ)), _, rfl, wrote_succ⟩

end Light.Sec2

end
end

section

/-!
# The encoding of an array by the recursion of Section 2.4.1

"To compute it, we run Full with b left out and without step (4)" (Section 2.4.1).  If L = 0 the
leaf stores its number.  Otherwise, for each term λ, step (2) writes A_λ to a scratch area and the
recursive call of step (3) encodes it into the part of the output that belongs to the leaves below
λ.  The language has no division, so the lengths 7^{L-1} and 10^{L-1} of the parts are read from two
tables of powers.

`encIdx` is what `encode` computes, in terms of positions in arrays.  `encode` writes it to the
output within `encTime L = O(10^L)` steps (`encTime_le`), using `scrSize L` scratch cells.  The
proof is by induction on `L`:

* the hypotheses of `encode` at level `L + 1` give those of `encStep` (`EncodePre.toStep`) and,
  after it, those of the recursive call (`EncodePre.toRec`);
* the two calls for the term `λ` fill the part of the output below `λ` (`TermsDone.step`,
  `encodeTerm_spec`);
* `encode_leaf` is the case `L = 0`, `encode_node` the loop over the ten terms, and `encode_spec`
  the induction.
-/

@[expose] public section

namespace Light.Sec2

open Finset ThreeSumApsp

namespace Encode

/-- The local variables of encode: the arguments L, src, out, scr, tab, p7, p10; the lengths 7^{L-1}
and 10^{L-1}; the number of the term; the result of a call, which is not used. -/
abbrev Level : ℕ := 0
@[inherit_doc Level] abbrev Src : ℕ := 1
@[inherit_doc Level] abbrev Out : ℕ := 2
@[inherit_doc Level] abbrev Scr : ℕ := 3
@[inherit_doc Level] abbrev Table : ℕ := 4
@[inherit_doc Level] abbrev Pow7 : ℕ := 5
@[inherit_doc Level] abbrev Pow10 : ℕ := 6
@[inherit_doc Level] abbrev Len7 : ℕ := 7
@[inherit_doc Level] abbrev Len10 : ℕ := 8
@[inherit_doc Level] abbrev TermNo : ℕ := 9
@[inherit_doc Level] abbrev Res : ℕ := 10

end Encode

open Encode

/-- The two calls for one term: step (2) into the scratch area, and step (3) from there into the
part of the output that belongs to the term. -/
def encodeTerm (pS pE : ℕ) : Stmt :=
  .call pS [v Src, v Scr, v Len7, v TermNo, v Table] Res ;;
  .call pE [v Level -' k 1, v Scr, v Out +' v TermNo *' v Len10, v Scr +' v Len7, v Table, v Pow7,
    v Pow10] Res

/-- encode(L, src, out, scr, tab, p7, p10).  pS and pE are the numbers that the procedures encStep
and encode have in the program. -/
def encodeBody (pS pE : ℕ) : Stmt :=
  .ite (v Level =' k 0)
    (.store (v Out) (M (v Src)))
    (.set Len7 (M (v Pow7 +' v Level -' k 1)) ;;
     .set Len10 (M (v Pow10 +' v Level -' k 1)) ;;
     .for TermNo (k 10) (encodeTerm pS pE))

/-! ## What encode computes, how much room and how much time it needs -/

/-- The array A_lam of step (2), in terms of positions in arrays: a is the input array (7^{L+1}
numbers, seven slices of 7^L) and c the table of the coefficients (c (7 lam + s) is the coefficient
of slice number s in the term number lam). -/
def encSlice (c a : ℕ → ℤ) (L lam : ℕ) : ℕ → ℤ :=
  fun j => ∑ s ∈ range 7, c (7 * lam + s) * a (s * 7 ^ L + j)

/-- What encode computes, in terms of positions in arrays: a is the input array (7^L numbers), c the
table of the coefficients, and i < 10^L the position of a leaf. -/
def encIdx (c : ℕ → ℤ) : (L : ℕ) → (ℕ → ℤ) → ℕ → ℤ
  | 0, a, _ => a 0
  | L + 1, a, i => encIdx c L (encSlice c a L (i / 10 ^ L)) (i % 10 ^ L)

/-- The part of the encoding below the term number lam is the encoding of A_lam. -/
private theorem encIdx_succ (c a : ℕ → ℤ) (L lam : ℕ) {i : ℕ} (hi : i < 10 ^ L) :
    encIdx c (L + 1) a (lam * 10 ^ L + i) = encIdx c L (encSlice c a L lam) i := by
  rw [encIdx, Nat.mul_add_div_of_lt hi, Nat.mul_add_mod_of_lt hi]

/-- The number of scratch cells that encode uses: 7^{L-1} + ⋯ + 7 + 1. -/
def scrSize : ℕ → ℕ
  | 0 => 0
  | L + 1 => 7 ^ L + scrSize L

/-- A bound on the number of steps of `encode`: at level `L + 1`, ten times the two calls for a
term, and 104 steps. -/
def encTime : ℕ → ℕ
  | 0 => 8
  | L + 1 => 104 + 10 * (24 + tEncStep (7 ^ L) + encTime L)

/-- The time of the two calls for one term. -/
def tTerm (L : ℕ) : ℕ := 24 + tEncStep (7 ^ L) + encTime L

/-- The constant of the running time of `encode`. -/
def cEncode : ℕ := 777

/-- The number of steps is `O(10^L)`.  The two further terms on the left make the induction go
through. -/
theorem encTime_le (L : ℕ) : encTime L + 724 * 7 ^ L + 45 ≤ cEncode * 10 ^ L := by
  unfold cEncode
  induction L with
  | zero => simp [encTime]
  | succ L ih =>
    simp only [encTime, tEncStep, pow_succ]
    omega

/-! ## The hypotheses -/

/-- Where the arrays of `encode` lie: the three tables, then the output, the input and the scratch
area, one behind the other. -/
structure EncodeLayout (lim : Limits) (src out scr tab p7 p10 L : ℕ) : Prop where
  std : Std lim
  tab_le : tab + 70 ≤ out
  p7_le : p7 + L ≤ out
  p10_le : p10 + L ≤ out
  out_le : out + 10 ^ L ≤ src
  src_le : src + 7 ^ L ≤ scr
  scr_le : scr + scrSize L ≤ lim.space

/-- The hypotheses of `encode`: the layout, what the cells hold, and how large the numbers are. -/
structure EncodePre (lim : Limits) (μ : ℕ → ℤ) (src out scr tab p7 p10 : ℕ) (V : ℤ) (L : ℕ)
    (a c : ℕ → ℤ) : Prop where
  lay : EncodeLayout lim src out scr tab p7 p10 L
  srcV : ∀ j < 7 ^ L, μ (src + j) = a j
  src_bound : ∀ j < 7 ^ L, -V ≤ a j ∧ a j ≤ V
  tabV : ∀ i < 70, μ (tab + i) = c i
  coef_bound : ∀ i < 70, -1 ≤ c i ∧ c i ≤ 1
  p7V : ∀ i < L, μ (p7 + i) = ((7 ^ i : ℕ) : ℤ)
  p10V : ∀ i < L, μ (p10 + i) = ((10 ^ i : ℕ) : ℤ)
  word_bound : ((7 ^ L : ℕ) : ℤ) * V ≤ lim.word

/-- What `encode` guarantees: the encoding is in `out`, and only the `10^L` cells of `out` and the
`scrSize L` cells of the scratch area have changed. -/
def EncodePost (μ : ℕ → ℤ) (out scr L : ℕ) (a c : ℕ → ℤ) (μ' : ℕ → ℤ) : Prop :=
  (∀ i < 10 ^ L, μ' (out + i) = encIdx c L a i) ∧ SameOutside2 μ μ' out (10 ^ L) scr (scrSize L)

variable {lim : Limits} {P : Program} {d : ℕ} {μ μ' μ₁ μ₂ : ℕ → ℤ}
  {src out scr tab p7 p10 L lam : ℕ} {V : ℤ} {a c : ℕ → ℤ}

/-- The layout at level `L + 1`, with the sizes in terms of `10^L`, `7^L` and `scrSize L`. -/
theorem EncodeLayout.places_succ (lay : EncodeLayout lim src out scr tab p7 p10 (L + 1)) :
    tab + 70 ≤ out ∧ p7 + (L + 1) ≤ out ∧ p10 + (L + 1) ≤ out ∧ out + 10 * 10 ^ L ≤ src ∧
      src + 7 * 7 ^ L ≤ scr ∧ scr + (7 ^ L + scrSize L) ≤ lim.space ∧
      (lim.space : ℤ) ≤ lim.word ∧ (100 : ℤ) ≤ lim.word := by
  simpa only [pow_succ', scrSize] using And.intro lay.tab_le <| And.intro lay.p7_le <|
    And.intro lay.p10_le <| And.intro lay.out_le <| And.intro lay.src_le <|
    And.intro lay.scr_le <| And.intro lay.std.space_le lay.std.const_le

/-- What has not changed at level `L + 1`, with the sizes in terms of `10^L`, `7^L` and
`scrSize L`. -/
private theorem sameOutside2_succ (h : SameOutside2 μ μ' out (10 ^ (L + 1)) scr (scrSize (L + 1))) :
    SameOutside2 μ μ' out (10 * 10 ^ L) scr (7 ^ L + scrSize L) := by
  simpa only [pow_succ', scrSize] using h

/-- The layout of the recursive call for the term number `lam`: it reads the first `7^L` cells of
the scratch area, writes the part of the output below the term, and has the rest of the scratch
area. -/
private theorem EncodeLayout.toRec (lay : EncodeLayout lim src out scr tab p7 p10 (L + 1))
    (hlam : lam < 10) :
    EncodeLayout lim scr (out + lam * 10 ^ L) (scr + 7 ^ L) tab p7 p10 L := by
  have hplaces := lay.places_succ
  have hpart : lam * 10 ^ L + 10 ^ L ≤ 10 * 10 ^ L := Nat.mul_add_le_mul hlam le_rfl
  exact ⟨lay.std, by omega, by omega, by omega, by omega, by omega, by omega⟩

namespace EncodePre

/-- The bound `V` is not negative. -/
private theorem V_nonneg (pre : EncodePre lim μ src out scr tab p7 p10 V L a c) : 0 ≤ V := by
  have := pre.src_bound 0 (by positivity)
  omega

/-- In the course of `encode` at level `L + 1`, the hypotheses of `encStep` hold for every term. -/
private theorem toStep (pre : EncodePre lim μ src out scr tab p7 p10 V (L + 1) a c)
    (hlam : lam < 10) (same : SameOutside2 μ μ' out (10 ^ (L + 1)) scr (scrSize (L + 1))) :
    EncStepPre lim μ' src scr (7 ^ L) lam tab V := by
  have hplaces := pre.lay.places_succ
  have hkept := sameOutside2_succ same
  have hV := pre.V_nonneg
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

/-- After `encStep` has written `A_lam` to the scratch area, the hypotheses of `encode` hold at
level `L` for the recursive call. -/
private theorem toRec (pre : EncodePre lim μ src out scr tab p7 p10 V (L + 1) a c) (hlam : lam < 10)
    (same : SameOutside2 μ μ' out (10 ^ (L + 1)) scr (scrSize (L + 1)))
    (hstep : ∀ j < 7 ^ L, μ₁ (scr + j) = encStepVal μ' src lam tab (7 ^ L) j 7)
    (same₁ : SameOutside μ' μ₁ scr (7 ^ L)) :
    EncodePre lim μ₁ scr (out + lam * 10 ^ L) (scr + 7 ^ L) tab p7 p10 (7 * V) L
      (encSlice c a L lam) c := by
  have hplaces := pre.lay.places_succ
  have hkept := sameOutside2_succ same
  have hword := pre.word_bound
  have hsrc : ∀ j < 7 * 7 ^ L, μ' (src + j) = a j := fun j hj => by
    rw [hkept _ (by omega)]
    exact pre.srcV j (by rw [pow_succ']; omega)
  have htab : ∀ i < 70, μ' (tab + i) = c i := fun i hi => by
    rw [hkept _ (by omega)]
    exact pre.tabV i hi
  exact
    { lay := pre.lay.toRec hlam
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

/-! ## One term -/

/-- The memory before the round of the term number `lam`: the parts of the output below the earlier
terms are filled, and only the output and the scratch area have changed. -/
def TermsDone (μ : ℕ → ℤ) (out scr L : ℕ) (a c : ℕ → ℤ) (lam : ℕ) (μ' : ℕ → ℤ) : Prop :=
  (∀ i < lam * 10 ^ L, μ' (out + i) = encIdx c (L + 1) a i) ∧
    SameOutside2 μ μ' out (10 ^ (L + 1)) scr (scrSize (L + 1))

/-- The two calls for the term number `lam` fill the part of the output below it. -/
theorem TermsDone.step (lay : EncodeLayout lim src out scr tab p7 p10 (L + 1)) (hlam : lam < 10)
    (h : TermsDone μ out scr L a c lam μ') (same₁ : SameOutside μ' μ₁ scr (7 ^ L))
    (hpost : EncodePost μ₁ (out + lam * 10 ^ L) (scr + 7 ^ L) L (encSlice c a L lam) c μ₂) :
    TermsDone μ out scr L a c (lam + 1) μ₂ := by
  have hplaces := lay.places_succ
  have hpart : lam * 10 ^ L + 10 ^ L ≤ 10 * 10 ^ L := Nat.mul_add_le_mul hlam le_rfl
  obtain ⟨hdone, same⟩ := h
  obtain ⟨hnew, same₂⟩ := hpost
  have hkept := sameOutside2_succ same
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [Nat.succ_mul] at hi
    by_cases hold : i < lam * 10 ^ L
    · -- The parts below the earlier terms are not touched.
      rw [same₂ _ (by omega), same₁ _ (by omega), hdone i hold]
    · -- The part below this term.
      obtain ⟨i, rfl⟩ : ∃ i', i = lam * 10 ^ L + i' := ⟨i - lam * 10 ^ L, by omega⟩
      rw [← Nat.add_assoc, hnew i (by omega), encIdx_succ c a L lam (by omega)]
  · simp only [pow_succ', scrSize]
    clear same
    light_keep

/-- The list of the local variables at level L + 1. -/
abbrev Encode.locals (L src out scr tab p7 p10 lam : ℕ) (r : ℤ) : List ℤ :=
  [(L + 1 : ℕ), src, out, scr, tab, p7, p10, (7 ^ L : ℕ), (10 ^ L : ℕ), lam, r]

/-- The specification of encode at level L, for a caller at depth d. -/
def EncodeMeets (lim : Limits) (P : Program) (pE d tab p7 p10 L : ℕ) (c : ℕ → ℤ) : Prop :=
  ∀ (μ : ℕ → ℤ) (src out scr : ℕ) (V : ℤ) (a : ℕ → ℤ),
    EncodePre lim μ src out scr tab p7 p10 V L a c →
    Meets lim P pE (d + 1) [L, src, out, scr, tab, p7, p10] μ (encTime L) fun _ μ' =>
      EncodePost μ out scr L a c μ'

variable {pS pE : ℕ}

/-- **One term**: step (2) and step (3) fill the part of the output below the term number `lam`. -/
theorem encodeTerm_spec (hS : P[pS]? = some encStepBody)
    (hrec : EncodeMeets lim P pE d tab p7 p10 L c)
    (pre : EncodePre lim μ src out scr tab p7 p10 V (L + 1) a c) (hd : d < lim.depth)
    (hlam : lam < 10) (h : TermsDone μ out scr L a c lam μ') (r : ℤ) :
    Ends lim P d (encodeTerm pS pE) ⟨frame (locals L src out scr tab p7 p10 lam r), μ'⟩ (tTerm L)
      fun σ' => ∃ (r' : ℤ) (μ'' : ℕ → ℤ),
        σ' = ⟨frame (locals L src out scr tab p7 p10 lam r'), μ''⟩ ∧
          TermsDone μ out scr L a c (lam + 1) μ'' := by
  have hplaces := pre.lay.places_succ
  -- The arguments of the two calls fit in a word, by the layout and the next three facts.
  have hpart : lam * 10 ^ L + 10 ^ L ≤ 10 * 10 ^ L := Nat.mul_add_le_mul hlam le_rfl
  have hprod : ((lam * 10 ^ L : ℕ) : ℤ) = lam * 10 ^ L := by push_cast; rfl
  have hpow : ((7 ^ L : ℕ) : ℤ) = 7 ^ L := by push_cast; rfl
  unfold encodeTerm tTerm
  -- Res := encStep(src, scr, 7^L, lam, tab)
  light_call (encStep_meets hS (pre.toStep hlam h.2)) with r₁ μ₁ ⟨hstep, same₁⟩
  -- Res := encode(L, scr, out + lam 10^L, scr + 7^L, tab, p7, p10)
  refine Ends.callTo (hrec _ _ _ _ _ _ (pre.toRec hlam h.2 hstep same₁)) ?_
  exact fun r₂ μ₂ hpost => ⟨r₂, μ₂, rfl, h.step pre.lay hlam same₁ hpost⟩

/-! ## The recursion -/

/-- **A leaf**: the number is copied. -/
theorem encode_leaf (pre : EncodePre lim μ src out scr tab p7 p10 V 0 a c) :
    Ends lim P d (encodeBody pS pE) ⟨frame [(0 : ℕ), src, out, scr, tab, p7, p10], μ⟩ (encTime 0)
      fun σ' => EncodePost μ out scr 0 a c σ'.mem := by
  light_facts pre.lay pre.lay.std
  have hread : μ src = a 0 := pre.srcV 0 (by norm_num)
  -- if Level = 0 then mem[Out] := mem[Src]
  refine Ends.iteLast (fun _ => ?_) (fun h => absurd (by simp) h) (hT := by simp [encTime])
  refine Ends.storeTo out (a 0) ⟨fun i hi => ?_, by light_keep⟩
    (by light_side [hread]) (by simp [encTime])
  obtain rfl : i = 0 := by simpa using hi
  exact Function.update_self ..

/-- **An inner vertex**: the two lengths are read from the tables, and the loop runs through the ten
terms. -/
theorem encode_node (hS : P[pS]? = some encStepBody)
    (hrec : EncodeMeets lim P pE d tab p7 p10 L c)
    (pre : EncodePre lim μ src out scr tab p7 p10 V (L + 1) a c) (hd : d < lim.depth) :
    Ends lim P d (encodeBody pS pE) ⟨frame [(L + 1 : ℕ), src, out, scr, tab, p7, p10], μ⟩
      (encTime (L + 1)) fun σ' => EncodePost μ out scr (L + 1) a c σ'.mem := by
  have hplaces := pre.lay.places_succ
  have haddr7 : ((p7 : ℤ) + ((L : ℤ) + 1) - 1).toNat = p7 + L := by omega
  have haddr10 : ((p10 : ℤ) + ((L : ℤ) + 1) - 1).toNat = p10 + L := by omega
  have hread7 := pre.p7V L (by omega)
  have hread10 := pre.p10V L (by omega)
  rw [encTime]
  -- if Level = 0
  refine Ends.iteLast (fun h => absurd h (by simp; omega)) (fun _ => ?_)
  -- Len7 := mem[Pow7 + Level - 1]; Len10 := mem[Pow10 + Level - 1]
  light_set (7 ^ L : ℕ) using haddr7, hread7
  light_set (10 ^ L : ℕ) using haddr10, hread10
  -- for TermNo < 10: the parts of the output below the earlier terms are filled
  refine Ends.forShape (fun lam r μ' => ⟨frame (locals L src out scr tab p7 p10 lam r), μ'⟩)
    (TermsDone μ out scr L a c) 10 (tTerm L) 0 ⟨fun i hi => absurd hi (by omega), .refl⟩
    (fun lam r μ' hlam h => encodeTerm_spec hS hrec pre hd hlam h r)
    (fun _ μ' h => ⟨fun i hi => h.1 i (by rwa [pow_succ'] at hi), h.2⟩)
    (by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl)
    (hT := by simp [tTerm]; omega)

/-- **encode** is correct and takes at most `encTime L` steps, in every program whose procedures
number pS and pE are encStep and encode.  It nests calls at most L deep. -/
theorem encode_spec (hS : P[pS]? = some encStepBody) (hE : P[pE]? = some (encodeBody pS pE))
    (hd : d + L ≤ lim.depth) (pre : EncodePre lim μ src out scr tab p7 p10 V L a c) :
    Ends lim P d (encodeBody pS pE) ⟨frame [L, src, out, scr, tab, p7, p10], μ⟩ (encTime L)
      fun σ' => EncodePost μ out scr L a c σ'.mem := by
  induction L generalizing d μ src out scr V a with
  | zero => exact encode_leaf pre
  | succ L ih =>
    exact encode_node hS (fun _ _ _ _ _ _ pre' => Meets.of_body hE (ih (by omega) pre')) pre
      (by omega)

end Light.Sec2

end
end

section

/-!
# One pass of a radix sort on a list of indices

The pass sorts the list of indices at perm stably by a key that is read through the index: countSort
writes the sorted list into the w cells after the list, and copy brings it back.  What countSort
leaves is the result of a stable pass on lists (`exists_stablePass`), and `radixPass_ends` puts the
two calls together.  The pass is used with different expressions for the place of the keys, so these
are parameters.
-/

@[expose] public section

open ThreeSumApsp

namespace Light

variable {lim : Limits} {P : Program} {d : ℕ}

/-- What countSort leaves at dst is a list, and it is the result of a stable pass. -/
theorem exists_stablePass {μ' : ℕ → ℤ} {dst : ℕ} {π : List ℕ} {kd : ℕ → ℕ}
    (h : ∀ j (hj : j < π.length), μ' (dst + sortPos (keyAt kd π) π.length j) = (π[j] : ℤ)) :
    ∃ π', IsStablePass kd π π' ∧ SegN μ' dst π' := by
  refine ⟨(readSeg μ' dst π.length).map Int.toNat, ⟨by simp, fun j hj => ?_⟩, fun q hq => ?_⟩
  · have hp := sortPos_lt (keyAt kd π) hj
    rw [List.getD_eq_getElem _ _ (by simpa using hp)]
    simp [h j hj]
  · have hq' : q < π.length := by simpa using hq
    obtain ⟨j, hj, rfl⟩ := exists_sortPos_eq (keyAt kd π) hq'
    simp [h j hj]

namespace RadixPass

/-- The local variables that the pass uses: w, perm, and a local that takes the results of the two
calls, which are not used. -/
abbrev Num : ℕ := 0
@[inherit_doc Num] abbrev Perm : ℕ := 5
@[inherit_doc Num] abbrev Unused : ℕ := 7

/-- The pass: procedure pc is countSort, procedure pp is copy. -/
def _root_.Light.radixPass (pc pp : ℕ) (ekey estride eoff enb ecnt : Expr) : Stmt :=
  .call pc [v Num, v Perm, v Perm +' v Num, ekey, estride, eoff, enb, ecnt] Unused ;;
  .call pp [v Perm +' v Num, v Perm, v Num] Unused

/-- Where the data of a pass lie. -/
structure Args where
  /-- the number of indices -/
  w : ℕ
  /-- where the list of indices stands; the w cells after it are scratch space -/
  perm : ℕ
  /-- the key of the index i is in the cell key + i · stride + off -/
  key : ℕ
  /-- see key -/
  stride : ℕ
  /-- see key -/
  off : ℕ
  /-- all keys are below nb -/
  nb : ℕ
  /-- nb + 1 cells for the counters -/
  cnt : ℕ
  /-- only the R cells from perm on may change -/
  R : ℕ

/-- The arguments of the call of countSort. -/
abbrev Args.sort (A : Args) : CountSort.Args :=
  ⟨A.w, A.perm, A.perm + A.w, A.key, A.stride, A.off, A.nb, A.cnt⟩

end RadixPass

/-- What a pass assumes: the list π of indices below w stands at perm, the keys lie before the list,
and the counters after the list and its scratch space, within the R cells that may change. -/
structure RadixPass.Pre (lim : Limits) (μ : ℕ → ℤ) (A : RadixPass.Args) (π : List ℕ)
    (kd : ℕ → ℕ) : Prop where
  hw : (lim.space : ℤ) ≤ lim.word
  len : π.length = A.w
  lt : ∀ i ∈ π, i < A.w
  seg : SegN μ A.perm π
  keyBefore : ∀ i < A.w, A.key + i * A.stride + A.off < A.perm
  keys : ∀ i < A.w, μ (A.key + i * A.stride + A.off) = kd i
  keyLt : ∀ i < A.w, kd i < A.nb
  cntAfter : A.perm + 2 * A.w ≤ A.cnt
  cntIn : A.cnt + (A.nb + 1) ≤ A.perm + A.R
  space : A.perm + A.R ≤ lim.space

/-- What a pass achieves: the list at perm is the result of a stable pass by the key kd, cnt[t] is
the number of indices with a key below t, and only the R cells from perm on have changed. -/
structure RadixPass.Post (μ : ℕ → ℤ) (A : RadixPass.Args) (π : List ℕ) (kd : ℕ → ℕ)
    (μ' : ℕ → ℤ) : Prop where
  same : SameOutside μ μ' A.perm A.R
  starts : ∀ t ≤ A.nb, μ' (A.cnt + t) = cntLt (keyAt kd π) t A.w
  sorted : ∃ π', IsStablePass kd π π' ∧ SegN μ' A.perm π'

variable {μ : ℕ → ℤ} {A : RadixPass.Args} {π : List ℕ} {kd : ℕ → ℕ}

/-- What countSort assumes holds for the pass: the items are the list at perm, and they go to the w
cells after it. -/
theorem RadixPass.Pre.sort (pre : RadixPass.Pre lim μ A π kd) :
    CountSort.Pre lim μ A.sort (fun j => π.getD j 0) (keyAt kd π) := by
  obtain ⟨hw, len, lt, seg, keyBefore, keys, keyLt, cntAfter, cntIn, space⟩ := pre
  have hit : ∀ i < A.w, π.getD i 0 < A.w := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact lt _ (List.getElem_mem _)
  have hbefore : ∀ i < A.w, A.key + π.getD i 0 * A.stride + A.off < A.perm :=
    fun i hi => keyBefore _ (hit i hi)
  exact
    { hw := hw
      srcB := by dsimp only; omega
      dstB := by dsimp only; omega
      cntB := by dsimp only; omega
      items := fun i hi => seg.read (by dsimp only at hi; omega)
      keyB := fun i hi => (hbefore i hi).trans_le (by omega)
      keys := fun i hi => keys _ (hit i hi)
      keyLt := fun i hi => keyLt _ (hit i hi)
      srcDst := Or.inl le_rfl
      srcCnt := Or.inl (by dsimp only; omega)
      dstCnt := Or.inl (by dsimp only; omega)
      keyDst := fun i hi => Or.inl ((hbefore i hi).trans_le (by dsimp only; omega))
      keyCnt := fun i hi => Or.inl ((hbefore i hi).trans_le (by dsimp only; omega)) }

/-- The memory after countSort (μ₁) and after the copy (μ₂). -/
theorem RadixPass.Post.of_sorted_copied {μ₁ μ₂ : ℕ → ℤ} (pre : RadixPass.Pre lim μ A π kd)
    (sorted : CountSort.Post μ A.sort (fun j => π.getD j 0) (keyAt kd π) μ₁)
    (copied : ∀ i < A.w, μ₂ (A.perm + i) = μ₁ (A.perm + A.w + i))
    (same₂ : SameOutside μ₁ μ₂ A.perm A.w) : RadixPass.Post μ A π kd μ₂ := by
  obtain ⟨placed, starts, (same₁ : SameOutside2 μ μ₁ (A.perm + A.w) A.w A.cnt (A.nb + 1))⟩ := sorted
  dsimp only at placed starts
  have len := pre.len
  light_facts pre
  refine ⟨fun b hb => (same₂ b (by omega)).trans (same₁ b ⟨by omega, by omega⟩),
    fun t ht => (same₂ (A.cnt + t) (by omega)).trans (starts t ht), ?_⟩
  -- What stands after the list is the result of a stable pass, and it has been copied back.
  obtain ⟨π', stable, seg⟩ := exists_stablePass (μ' := μ₁) (dst := A.perm + A.w) (π := π)
    fun j hj => by rw [len, placed j (by omega), List.getD_eq_getElem _ _ hj]
  have len' : π'.length = π.length := stable.1
  refine ⟨π', stable, fun i hi => ?_⟩
  rw [← seg i hi]
  exact copied i (by simpa [len', len] using hi)

/-- **pass**: the list π of indices at perm is replaced by the result of a stable pass by the key
kd.  The five expressions give the place of the keys, the number of buckets and the place of the
counters.  Of the local variables only `Unused` changes. -/
theorem radixPass_ends {pc pp T : ℕ} {ekey estride eoff enb ecnt : Expr} {loc : ℕ → ℤ}
    (hpc : P[pc]? = some countSortBody) (hpp : P[pp]? = some copyBody)
    (pre : RadixPass.Pre lim μ A π kd)
    (hlen : loc RadixPass.Num = A.w := by light_side)
    (hperm : loc RadixPass.Perm = A.perm := by light_side)
    (hkey : ekey.Gives lim ⟨loc, μ⟩ A.key := by light_side)
    (hstride : estride.Gives lim ⟨loc, μ⟩ A.stride := by light_side)
    (hoff : eoff.Gives lim ⟨loc, μ⟩ A.off := by light_side)
    (hnb : enb.Gives lim ⟨loc, μ⟩ A.nb := by light_side)
    (hcnt : ecnt.Gives lim ⟨loc, μ⟩ A.cnt := by light_side)
    (hd : d < lim.depth := by omega)
    (hT : 84 * A.w + 58 * A.nb + 72 +
      (ekey.cost + estride.cost + eoff.cost + enb.cost + ecnt.cost) ≤ T := by light_time) :
    Ends lim P d (radixPass pc pp ekey estride eoff enb ecnt) ⟨loc, μ⟩ T fun σ' =>
      (∃ r, σ'.loc = Function.update loc RadixPass.Unused r) ∧ RadixPass.Post μ A π kd σ'.mem := by
  have hw := pre.hw
  light_facts pre
  -- countSort(w, perm, perm + w, key, stride, off, nb, cnt)
  refine Ends.callThen (countSort_meets hpc pre.sort) ?_
    (by simp [abs_le, hlen, hperm, hkey.1, hkey.2, hstride.1, hstride.2, hoff.1, hoff.2, hnb.1,
      hnb.2, hcnt.1, hcnt.2]; omega) hd (by simp; omega)
  intro _ μ₁ sorted
  -- copy(perm + w, perm, w)
  refine Ends.callLast (copy_meets (src := A.perm + A.w) (dst := A.perm) (n := A.w) hpp hw
    (hsrc := by omega) (hdst := by omega) (hsep := Or.inr le_rfl)) ?_
    (by light_side [hlen, hperm]) hd (by simp; omega)
  rintro r μ₂ ⟨copied, same₂⟩
  exact ⟨⟨r, by simp⟩, .of_sorted_copied pre sorted copied same₂⟩

end Light

end
end

section

/-!
# Two passes over an array, for the (min,+)-product found bit by bit

Two routines of the host for [VW18, Theorem 4.2], one of the reductions behind Theorem 21(b).

addc(len, x, src, dst): dst[i] := src[i] + x, in at most 19 len + 6 steps (addc_meets).
bump(len, x, fl, lo): lo[i] := lo[i] + x (1 − fl[i]), in at most 30 len + 6 steps: where the flag
is 0 the entry grows by x (bump_meets).
Both change no other cell.  Each is one pass, so each proof only says what round j reads.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp

variable {lim : Limits} {P : Program} {d : ℕ}

namespace Pass

/-- The local variables of addc and bump: the arguments len, x (Summand), the array that is only
read (src or fl) and the array that is written (dst or lo), and the counter. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Summand : ℕ := 1
@[inherit_doc Len] abbrev Source : ℕ := 2
@[inherit_doc Len] abbrev Dest : ℕ := 3
@[inherit_doc Len] abbrev Index : ℕ := 4

end Pass

open Pass in
/-- addc(len, x, src, dst): for i < len, dst[i] := src[i] + x. -/
def addcBody : Stmt := pass Index (v Len) (v Dest) (M (v Source +' v Index) +' v Summand)

open Pass in
/-- bump(len, x, fl, lo): for i < len, lo[i] := lo[i] + x (1 − fl[i]). -/
def bumpBody : Stmt :=
  pass Index (v Len) (v Dest)
    (M (v Dest +' v Index) +' v Summand *' (k 1 -' M (v Source +' v Index)))

/-- **addc** writes the list with x added to every entry to dst and changes nothing else. -/
theorem addc_meets {p : ℕ} (hp : P[p]? = some addcBody) {μ : ℕ → ℤ} {src len : ℕ} {L : List ℤ}
    (x : ℤ) (dst : ℕ) (hL : Seg μ src L) (hlen : L.length = len)
    (hsep : Apart src len dst len)
    (hlim : (lim.space : ℤ) ≤ lim.word ∧ src + len ≤ lim.space ∧ dst + len ≤ lim.space)
    (hfits : ∀ y ∈ L, |y + x| ≤ lim.word) :
    Meets lim P p d [(len : ℤ), x, src, dst] μ (19 * len + 6) fun _ μ' =>
      Seg μ' dst (L.map (· + x)) ∧ SameOutside μ μ' dst len := by
  subst hlen
  obtain ⟨hw, hsrc, hdst⟩ := hlim
  set f : ℕ → ℤ := fun i => L.getD i 0 + x with hf
  have hfi : ∀ i (hi : i < L.length), f i = L[i] + x := fun i hi => by
    rw [hf]
    simp only [List.getD_eq_getElem _ _ hi]
  refine .of_body hp (Ends.pass f (fun j hj => ?_) ?_ hw hdst rfl rfl)
  · -- round j reads src[j], which lies outside the cells that are written
    have hread : wrote μ dst f j (src + j) = L[j] := (wrote_rest (by omega)).trans (hL j hj)
    have hfitsj := abs_le.1 (hfits _ (List.getElem_mem hj))
    rw [update_frame_setLocal]
    simp [Limits.Addr, abs_le, hread, hfi j hj]; omega
  · dsimp only
    refine ⟨fun i hi => ?_, sameOutside_wrote le_rfl⟩
    have hi' : i < L.length := by simpa using hi
    rw [wrote_done hi', List.getElem_map, hfi i hi']

/-- **bump** adds x (1 − flag) to every entry of the list at lo and changes nothing else.  The flags
are 0 or 1, and V bounds the entries. -/
theorem bump_meets {p : ℕ} (hp : P[p]? = some bumpBody) {μ : ℕ → ℤ} {fl lo len : ℕ} {F L : List ℤ}
    {V : ℤ} (x : ℤ) (hF : Seg μ fl F) (hL : Seg μ lo L) (hlen : F.length = len ∧ L.length = len)
    (hsep : Apart fl len lo len)
    (hlim : (lim.space : ℤ) ≤ lim.word ∧ fl + len ≤ lim.space ∧ lo + len ≤ lim.space)
    (hflag : ∀ f ∈ F, f = 0 ∨ f = 1) (hle : AbsLe L V) (hfits : |x| + V ≤ lim.word ∧ 1 ≤ lim.word) :
    Meets lim P p d [(len : ℤ), x, fl, lo] μ (30 * len + 6) fun _ μ' =>
      Seg μ' lo (List.zipWith (fun l f => l + x * (1 - f)) L F) ∧ SameOutside μ μ' lo len := by
  obtain ⟨lF, lL⟩ := hlen
  obtain ⟨hw, hfl, hlo⟩ := hlim
  set f : ℕ → ℤ := fun i => L.getD i 0 + x * (1 - F.getD i 0) with hf
  have hfi : ∀ i (hF : i < F.length) (hL : i < L.length), f i = L[i] + x * (1 - F[i]) :=
    fun i hF hL => by
      rw [hf]
      simp only [List.getD_eq_getElem _ _ hF, List.getD_eq_getElem _ _ hL]
  refine .of_body hp (Ends.pass f (fun j hj => ?_) ?_ hw hlo rfl rfl)
  · -- round j reads the flag fl[j], which is never written, and lo[j], which it then overwrites
    have hreadF : wrote μ lo f j (fl + j) = F[j] := (wrote_rest (by omega)).trans (hF j (by omega))
    have hreadL : wrote μ lo f j (lo + j) = L[j] := (wrote_rest (by omega)).trans (hL j (by omega))
    have hentry := abs_le.1 (hle.getElem (i := j) (by omega))
    have hx := abs_le.1 (le_refl |x|)
    rw [update_frame_setLocal]
    rcases hflag _ (List.getElem_mem (show j < F.length by omega)) with h | h
    all_goals
      simp [Limits.Addr, abs_le, -abs_mul, hreadF, hreadL, hfi j (by omega) (by omega), h]; omega
  · dsimp only
    exact ⟨seg_wrote (by simp [lF, lL]) fun i hi => by
      rw [List.getElem_zipWith, hfi], sameOutside_wrote le_rfl⟩

end Light.Sec3

end
end

section

/-!
# Merge sort

sort(n, a, fr) sorts the n cells from a in place, in ascending order (`sort_meets`).  It is the
recursive merge sort: sort the first ⌈n/2⌉ cells, sort the rest, merge the two halves into the n
cells from the free pointer fr, and copy them back.  It calls half, merge and copy.

The proof is an induction on n.  `body_ends` treats the body of the procedure, given that the
procedure sorts the lists of half the length, and `join_ends` its last two calls; `sorted_merge`
says that what the four calls leave is a sorted permutation of the list.  The number of steps,
`sortTime n`, is of the order n log n (`clog_split`, `time_split`), and the calls are nested
⌈log₂ n⌉ + 1 deep.  Numbers are only compared and copied, so their size does not matter.
-/

@[expose] public section

namespace Light

variable {lim : Limits} {P : Program}

namespace MergeSort

/-- The local variables of sort: the arguments n, a and fr; h = ⌈n/2⌉; and a local that takes the
results of the calls, which are not used. -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Start : ℕ := 1
@[inherit_doc Len] abbrev Free : ℕ := 2
@[inherit_doc Len] abbrev Half : ℕ := 3
@[inherit_doc Len] abbrev Unused : ℕ := 4

end MergeSort

open MergeSort in
/-- The two sorted halves are merged into the cells from fr and copied back. -/
def sortJoin (pMerge pCopy : ℕ) : Stmt :=
  .call pMerge [v Start, v Half, v Start +' v Half, v Len -' v Half, v Free] Unused ;;
  .call pCopy [v Free, v Start, v Len] Unused

open MergeSort in
/-- sort(n, a, fr).  The parameters are the procedure numbers of sort itself, half, merge and
copy. -/
def sortBody (pSort pHalf pMerge pCopy : ℕ) : Stmt :=
  .ite (k 1 <' v Len) (
    .call pHalf [v Len] Half ;;
    .call pSort [v Half, v Start, v Free] Unused ;;
    .call pSort [v Len -' v Half, v Start +' v Half, v Free] Unused ;;
    sortJoin pMerge pCopy) .skip

/-- The time of sort. -/
def sortTime (n : ℕ) : ℕ := 61 * (n * Nat.clog 2 n) + 74 * (n - 1) + 4

namespace MergeSort

/-- The recursion for n ⌈log₂ n⌉. -/
theorem clog_split {n : ℕ} (hn : 2 ≤ n) :
    (n + 1) / 2 * Nat.clog 2 ((n + 1) / 2) + (n - (n + 1) / 2) * Nat.clog 2 (n - (n + 1) / 2) + n
      ≤ n * Nat.clog 2 n := by
  have h1 : Nat.clog 2 n = Nat.clog 2 ((n + 1) / 2) + 1 := by
    simpa using Nat.clog_of_two_le (b := 2) (by norm_num) hn
  have h2 : Nat.clog 2 (n - (n + 1) / 2) ≤ Nat.clog 2 ((n + 1) / 2) :=
    Nat.clog_mono_right 2 (by omega)
  have hh : (n + 1) / 2 ≤ n := by omega
  rw [h1]
  generalize (n + 1) / 2 = h at *
  generalize Nat.clog 2 h = c at *
  have a1 : (n - h) * Nat.clog 2 (n - h) ≤ (n - h) * c := Nat.mul_le_mul_left _ h2
  have a2 : h * c + (n - h) * c = n * c := by
    rw [← Nat.add_mul]
    congr 1
    omega
  have a3 : n * (c + 1) = n * c + n := by ring
  omega

/-- The program holds the four procedures. -/
structure Procs (P : Program) (pSort pHalf pMerge pCopy : ℕ) : Prop where
  sort : P[pSort]? = some (sortBody pSort pHalf pMerge pCopy)
  half : P[pHalf]? = some halfBody
  merge : P[pMerge]? = some mergeBody
  copy : P[pCopy]? = some copyBody

/-- The recursion for the number of steps. -/
theorem time_split {n : ℕ} (hn : 2 ≤ n) :
    61 * n + 70 + sortTime ((n + 1) / 2) + sortTime (n - (n + 1) / 2) ≤ sortTime n := by
  have := clog_split hn
  unfold sortTime
  omega

/-- What sort leaves: a sorted permutation of the list L at a; of the cells below fr only those of
the list may have changed. -/
def Sorted (μ : ℕ → ℤ) (a fr : ℕ) (L : List ℤ) (μ' : ℕ → ℤ) : Prop :=
  (∃ L' : List ℤ, Seg μ' a L' ∧ L'.Perm L ∧ L'.Pairwise (· ≤ ·)) ∧
    KeptBut μ μ' fr a L.length

/-- A list of at most one number is sorted. -/
theorem sorted_refl {μ : ℕ → ℤ} {a fr : ℕ} {L : List ℤ} (hseg : Seg μ a L) (hL : L.length ≤ 1) :
    Sorted μ a fr L μ := by
  refine ⟨⟨L, hseg, .refl _, ?_⟩, .refl⟩
  match L, hL with
  | [], _ => exact .nil
  | [x], _ => exact List.pairwise_singleton _ _

/-- The two halves are sorted one after the other, merged into the cells from fr, and copied
back. -/
theorem sorted_merge {μ μ₁ μ₂ μ₃ μ₄ : ℕ → ℤ} {a fr h m : ℕ} {L S₁ S₂ : List ℤ} (hh : h ≤ L.length)
    (hP₁ : S₁.Perm (L.take h)) (hO₁ : S₁.Pairwise (· ≤ ·))
    (hk₁ : KeptBut μ μ₁ fr a (L.take h).length) (hP₂ : S₂.Perm (L.drop h))
    (hO₂ : S₂.Pairwise (· ≤ ·)) (hk₂ : KeptBut μ₁ μ₂ fr (a + h) (L.drop h).length)
    (hk₃ : SameOutside μ₂ μ₃ fr m) (hS₄ : Seg μ₄ a (S₁.merge S₂))
    (hk₄ : SameOutside μ₃ μ₄ a L.length) : Sorted μ a fr L μ₄ := by
  refine ⟨⟨S₁.merge S₂, hS₄, ?_, hO₁.merge hO₂⟩, fun c hc => ?_⟩
  · calc (S₁.merge S₂).Perm (S₁ ++ S₂) := List.merge_perm_append _
      _ |>.Perm (L.take h ++ L.drop h) := hP₁.append hP₂
      _ = L := List.take_append_drop h L
  · have hl₁ : (L.take h).length = h := by simp; omega
    have hl₂ : (L.drop h).length = L.length - h := by simp
    have := hc.2
    rw [hk₄ c hc.2, hk₃ c (Or.inl hc.1), hk₂ c ⟨hc.1, by omega⟩, hk₁ c ⟨hc.1, by omega⟩]

variable {pSort pHalf pMerge pCopy : ℕ}

/-- Two lists, one after the other in the memory, are merged into the cells from fr and copied
back. -/
theorem join_ends (C : Procs P pSort pHalf pMerge pCopy)
    (hw : (lim.space : ℤ) ≤ lim.word) {d a fr h n : ℕ} {r : ℤ} {S₁ S₂ : List ℤ} {μ : ℕ → ℤ}
    (hl₁ : S₁.length = h) (hl₂ : S₂.length = n - h) (hh : h ≤ n) (hn : 1 ≤ n) (hS₁ : Seg μ a S₁)
    (hS₂ : Seg μ (a + h) S₂) (haf : a + n ≤ fr) (hfr : fr + n ≤ lim.space) (hd : d < lim.depth) :
    Ends lim P d (sortJoin pMerge pCopy) ⟨frame [n, a, fr, h, r], μ⟩ (56 * n + 34) fun σ' =>
      ∃ μ' : ℕ → ℤ, SameOutside μ μ' fr n ∧ Seg σ'.mem a (S₁.merge S₂) ∧
        SameOutside μ' σ'.mem a n := by
  have hlm : (S₁.merge S₂).length = n := by rw [List.length_merge]; omega
  -- merge(a, h, a + h, n - h, fr)
  have hmerge := merge_meets (d := d + 1) C.merge (a := a) (b := a + h) (dst := fr) (l := S₁)
    (r := S₂) ⟨hw, hS₁, hS₂, by omega, by omega, by omega, Or.inl (by omega), Or.inl (by omega)⟩
  rw [hl₁, hl₂, show h + (n - h) = n by omega] at hmerge
  light_call hmerge with _ μ₁ ⟨hseg, hk₁⟩
  -- copy(fr, a, n)
  light_call (copy_meets C.copy (src := fr) (dst := a) (n := n) hw (by omega) (by omega)
    (by omega)) with _ μ₂ ⟨hcopy, hk₂⟩
  exact ⟨μ₁, hk₁, fun i hi => (hcopy i (by omega)).trans (hseg i hi), hk₂⟩

/-- The body of sort, given that the procedure sorts the lists of at most half the length, rounded
up. -/
theorem body_ends (C : Procs P pSort pHalf pMerge pCopy)
    (hw : (lim.space : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word) {d a fr : ℕ} {L : List ℤ}
    {μ : ℕ → ℤ} (hseg : Seg μ a L) (haf : a + L.length ≤ fr) (hfr : fr + L.length ≤ lim.space)
    (hd : d < lim.depth)
    (ih : ∀ (a' : ℕ) (L' : List ℤ) (μ' : ℕ → ℤ), 1 < L.length → 2 * L'.length ≤ L.length + 1 →
      Seg μ' a' L' → a' + L'.length ≤ fr →
      Meets lim P pSort (d + 1) [L'.length, a', fr] μ' (sortTime L'.length) fun _ =>
        Sorted μ' a' fr L') :
    Ends lim P d (sortBody pSort pHalf pMerge pCopy) ⟨frame [L.length, a, fr], μ⟩
      (sortTime L.length) fun σ' => Sorted μ a fr L σ'.mem := by
  -- if 1 < n
  refine Ends.iteLast (fun hc => ?_) (fun hc => Ends.skip (sorted_refl hseg (by simpa using hc)))
    (hT := by simp [sortTime])
  have hn : 1 < L.length := by simpa using hc
  have htime := time_split hn
  have hhalf := half_meets (d := d + 1) C.half μ (h := L.length)
    (le_trans (by exact_mod_cast (by omega : L.length + 1 ≤ lim.space)) hw)
  have hlt : (L.length + 1) / 2 < L.length := by omega
  have hpos : 1 ≤ (L.length + 1) / 2 := by omega
  have htwice : 2 * ((L.length + 1) / 2) ≤ L.length + 1 := by omega
  have htwice' : L.length ≤ 2 * ((L.length + 1) / 2) := by omega
  generalize (L.length + 1) / 2 = h at *
  have hl₁ : (L.take h).length = h := by simp; omega
  have hl₂ : (L.drop h).length = L.length - h := by simp
  -- h := half(n)
  light_call hhalf with _ μ₀ ⟨rfl, hμ₀⟩
  obtain rfl : μ = μ₀ := hμ₀.symm
  -- sort(h, a, fr)
  have hsort₁ := ih a (L.take h) μ hn (by omega) (hseg.take h) (by omega)
  rw [hl₁] at hsort₁
  light_call hsort₁ with _ μ₁ ⟨⟨S₁, hS₁, hP₁, hO₁⟩, hk₁⟩
  have hseg₂ : Seg μ₁ (a + h) (L.drop h) :=
    (hseg.drop h).congr fun i hi => hk₁ _ ⟨by omega, Or.inr (by omega)⟩
  -- sort(n - h, a + h, fr)
  have hsort₂ := ih (a + h) (L.drop h) μ₁ hn (by omega) hseg₂ (by omega)
  rw [hl₂] at hsort₂
  light_call hsort₂ with _ μ₂ ⟨⟨S₂, hS₂, hP₂, hO₂⟩, hk₂⟩
  have hlS₁ := hP₁.length_eq
  have hS₁' : Seg μ₂ a S₁ := hS₁.congr fun i hi => hk₂ _ ⟨by omega, Or.inl (by omega)⟩
  -- merge and copy
  refine (join_ends C hw (hP₁.length_eq.trans hl₁) (hP₂.length_eq.trans hl₂) hlt.le hn.le hS₁' hS₂
    haf hfr hd).mono (by light_time) ?_
  rintro _ ⟨μ₃, hk₃, hS₄, hk₄⟩
  exact sorted_merge hlt.le hP₁ hO₁ hk₁ hP₂ hO₂ hk₂ hk₃ hS₄ hk₄

/-- **sort(n, a, fr)** leaves a sorted permutation of the list at a.  Of the cells below fr only the
n cells from a may change; the n cells from fr are used. -/
theorem _root_.Light.sort_meets (C : Procs P pSort pHalf pMerge pCopy)
    (hw : (lim.space : ℤ) ≤ lim.word) (h1 : (1 : ℤ) ≤ lim.word) {a fr : ℕ} {L : List ℤ} {μ : ℕ → ℤ}
    (hseg : Seg μ a L) (haf : a + L.length ≤ fr) (hfr : fr + L.length ≤ lim.space) :
    ∀ d, d + Nat.clog 2 L.length + 1 ≤ lim.depth →
      Meets lim P pSort d [L.length, a, fr] μ (sortTime L.length) fun _ => Sorted μ a fr L := by
  induction hn : L.length using Nat.strong_induction_on generalizing a L μ with
  | _ n ih =>
    subst hn
    intro d hd
    refine Meets.of_body C.sort (body_ends C hw h1 hseg haf hfr (by omega)
      fun a' L' μ' hn hhalf hseg' haf' =>
        ih L'.length (by omega) hseg' haf' (by omega) rfl (d + 1) ?_)
    -- one level of calls fewer for half the length
    have hclog : Nat.clog 2 L.length = Nat.clog 2 ((L.length + 1) / 2) + 1 := by
      simpa using Nat.clog_of_two_le (b := 2) (by norm_num) hn
    have := Nat.clog_mono_right 2 (by omega : L'.length ≤ (L.length + 1) / 2)
    omega

end MergeSort

end Light

end
end
