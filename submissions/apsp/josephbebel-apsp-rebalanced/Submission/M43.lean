module

public import Mathlib.Data.Nat.Size
public import Submission.M32
public import Submission.M33
public import Submission.M34
public import Submission.M35
public import Submission.M42
public import Submission.M44

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

section

/-!
# Two loops over arrays for all pairs from all-edges Exact Triangle

transpose(n, src, dst) writes the transposed `n × n` matrix to dst, one row at a time
(`transpose_meets`).  or(len, dst, src) sets dst[i] to the "or" of two flags (`or_meets`).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## A row of the transposed matrix -/

/-- row(n, s, dst): for i < n, dst[i] := mem[s + i n]. -/
def rowBody : Stmt := pass 3 (v 0) (v 2) (M (v 1 +' v 3 *' v 0))

/-- The row `j` of the transposed matrix: the column `j` of `L`. -/
def colOf (n : ℕ) (L : List ℤ) (j : ℕ) : List ℤ := (List.range n).map fun i => L.getD (i * n + j) 0

/-- **row** writes the column `j` of the matrix at src to dst. -/
theorem row_meets {p : ℕ} (hp : P[p]? = some rowBody) {μ : ℕ → ℤ} {src dst n j : ℕ}
    {L : List ℤ} (hL : Seg μ src L) (hlen : L.length = n * n) (hj : j < n)
    (hw : (lim.space : ℤ) ≤ lim.word) (hsrc : src + n * n ≤ lim.space)
    (hdst : dst + n ≤ lim.space) (hsep : src + n * n ≤ dst ∨ dst + n ≤ src) :
    Meets lim P p d [(n : ℤ), ((src + j : ℕ) : ℤ), (dst : ℤ)] μ (20 * n + 6) fun _ μ' =>
      Seg μ' dst (colOf n L j) ∧ SameOutside μ μ' dst n := by
  refine .of_body hp ?_
  simp only [rowBody]
  refine Ends.pass (fun i => L.getD (i * n + j) 0) (fun i hi => ?_) ?_ hw hdst rfl rfl
    (hT := by simp [Expr.cost]; omega)
  · have hij : i * n + j < n * n := by nlinarith
    have hread : wrote μ dst (fun i => L.getD (i * n + j) 0) i (src + (i * n + j)) =
        L.getD (i * n + j) 0 := by
      rw [wrote_rest (by unfold Outside; omega), hL _ (by omega),
        List.getD_eq_getElem _ _ (by omega)]
    obtain ⟨hA, hAbs⟩ := Limits.addr_of_lt hw (x := src + (i * n + j)) (by omega)
    have hprod : (i * n : ℕ) < lim.space := by omega
    obtain ⟨-, hpfits⟩ := Limits.addr_of_lt hw hprod
    push_cast at hA hAbs hpfits
    have h1 : frame [(n : ℤ), ((src + j : ℕ) : ℤ), (dst : ℤ)] 1 = ((src + j : ℕ) : ℤ) := rfl
    have h0 : frame [(n : ℤ), ((src + j : ℕ) : ℤ), (dst : ℤ)] 0 = n := rfl
    have haddr' : ((src + j : ℕ) : ℤ) + (i : ℤ) * n = ((src + (i * n + j) : ℕ) : ℤ) := by
      push_cast; ring
    simp only [Expr.Safe, Expr.val, Op.eval, Function.update_self,
      Function.update_of_ne (show (1 : ℕ) ≠ 3 by decide),
      Function.update_of_ne (show (0 : ℕ) ≠ 3 by decide), h0, h1, haddr']
    refine ⟨⟨?_, by push_cast; exact hA⟩, ?_⟩
    · simp only [true_and]
      push_cast
      exact ⟨hpfits, hAbs⟩
    · rw [Int.toNat_natCast, hread]
  · dsimp only
    exact ⟨seg_wrote (by simp [colOf]) fun i hi => by simp [colOf], sameOutside_wrote le_rfl⟩

/-! ## The transposed matrix -/

/-- transpose(n, src, dst): for j < n, row(n, src + j, dst + j n). -/
def transBody (pRow : ℕ) : Stmt := .for 3 (v 0) (.call pRow [v 0, v 1 +' v 3, v 2 +' v 3 *' v 0] 4)

/-- The transposed matrix. -/
def transL (n : ℕ) (L : List ℤ) : List ℤ :=
  (List.range (n * n)).map fun q => L.getD (q % n * n + q / n) 0

/-- The time of transpose. -/
def tTranspose (n : ℕ) : ℕ := 20 * (n * n) + 25 * n + 6

/-- **transpose** writes the transposed matrix of the matrix at src to dst. -/
theorem transpose_meets {p pRow : ℕ} (hp : P[p]? = some (transBody pRow))
    (hrow : P[pRow]? = some rowBody) {μ : ℕ → ℤ} {src dst n : ℕ}
    {L : List ℤ} (hL : Seg μ src L) (hlen : L.length = n * n)
    (hw : (lim.space : ℤ) ≤ lim.word) (hsrc : src + n * n ≤ lim.space)
    (hdst : dst + n * n ≤ lim.space) (hsep : src + n * n ≤ dst ∨ dst + n * n ≤ src)
    (hd : d < lim.depth) :
    Meets lim P p d [(n : ℤ), (src : ℤ), (dst : ℤ)] μ (tTranspose n) fun _ μ' =>
      Seg μ' dst (transL n L) ∧ SameOutside μ μ' dst (n * n) := by
  refine .of_body hp ?_
  have hn2 : n ≤ n * n ∨ n = 0 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exact .inr h
    · exact .inl (Nat.le_mul_of_pos_left n h)
  have hnw : (n : ℤ) ≤ lim.word := by
    have : (n : ℤ) ≤ lim.space := by exact_mod_cast (show n ≤ lim.space by rcases hn2 with h | h <;> omega)
    omega
  refine Ends.forShape (fun j s μ' => ⟨frame [(n : ℤ), (src : ℤ), (dst : ℤ), (j : ℤ), s], μ'⟩)
    (fun j μ' => (∀ j' < j, Seg μ' (dst + j' * n) (colOf n L j')) ∧
      SameOutside μ μ' dst (n * n)) n (20 * n + 17) (0 : ℤ)
    ⟨fun j' hj' => absurd hj' (Nat.not_lt_zero _), SameOn.refl⟩ ?round ?done
    (first := by
      rw [update_frame_setLocal]
      exact congrArg (State.mk · μ) (frame_append_zeros _ 1).symm)
    (hT := by simp [Expr.cost, tTranspose]; ring_nf; omega)
  case round =>
    rintro j s μ' hj ⟨hrows, hout⟩
    have hjn : j * n + n ≤ n * n := by nlinarith
    have hL' : Seg μ' src L := hL.keep (SameOn.mono hout fun b hb => by
      simp only [Inside, Outside] at hb ⊢; omega)
    have hm := row_meets (d := d + 1) hrow hL' hlen hj hw hsrc (dst := dst + j * n)
      (by omega) (by omega)
    refine Ends.callTo hm (fun r μ'' ⟨hseg, hsame⟩ => ⟨r, μ'', ?_, ?_, ?_⟩)
      (ha := ?_) (hT := by simp [Expr.cost]; omega)
    · simp
    · intro j' hj'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with hlt | rfl
      · refine (hrows j' hlt).keep (SameOn.mono hsame fun b hb => ?_)
        have : j' * n + n ≤ j * n := by nlinarith
        unfold Outside at hb ⊢
        simp [colOf] at hb
        omega
      · exact hseg
    · exact hout.trans (SameOn.mono hsame fun b hb => by unfold Outside at hb ⊢; omega)
    · have hjw : ((j * n : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (show j * n ≤ lim.space by omega)
      have hsw : ((src + j : ℕ) : ℤ) ≤ lim.space := by
        exact_mod_cast (show src + j ≤ lim.space by nlinarith)
      have hdw : ((dst + j * n : ℕ) : ℤ) ≤ lim.space := by
        exact_mod_cast (show dst + j * n ≤ lim.space by omega)
      push_cast at hjw hsw hdw
      refine ⟨?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        simp [Expr.Safe, Expr.val, Op.eval, abs_le]
        have h0 : (0 : ℤ) ≤ (j : ℤ) * n := by positivity
        have h1 : (0 : ℤ) ≤ lim.space := by positivity
        refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
      · simp [Expr.val, Op.eval]
  case done =>
    rintro s μ' ⟨hrows, hout⟩
    refine ⟨fun q hq => ?_, hout⟩
    simp only [transL, List.length_map, List.length_range] at hq
    have hnpos : 0 < n := by rcases Nat.eq_zero_or_pos n with h | h <;> simp_all
    have hqn : q / n < n := Nat.div_lt_of_lt_mul hq
    have hrow := hrows (q / n) hqn (q % n) (by simp [colOf]; exact Nat.mod_lt _ hnpos)
    rw [show dst + q / n * n + q % n = dst + q by
      have := Nat.div_add_mod' q n; omega] at hrow
    simp [hrow, colOf, transL]

/-! ## Or of flags -/

/-- The flags of a predicate on the numbers below `N`. -/
noncomputable def flagsOf (N : ℕ) (A : ℕ → Prop) : List ℤ := (List.range N).map fun q => flag (A q)

@[simp] theorem length_flagsOf (N : ℕ) (A : ℕ → Prop) : (flagsOf N A).length = N := by
  simp [flagsOf]

/-- or(len, dst, src): for i < len, dst[i] := dst[i] + src[i] - dst[i] src[i]. -/
def orBody : Stmt :=
  pass 3 (v 0) (v 1) (M (v 1 +' v 3) +' M (v 2 +' v 3) -' M (v 1 +' v 3) *' M (v 2 +' v 3))

theorem flag_or_eq (A B : Prop) : flag A + flag B - flag A * flag B = flag (A ∨ B) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [flag_of, flag_of_not, hA, hB]

/-- **or** sets each flag at dst to the "or" of it and the flag at src. -/
theorem or_meets {p : ℕ} (hp : P[p]? = some orBody) {μ : ℕ → ℤ} {src dst N : ℕ}
    {A B : ℕ → Prop} (hA : Seg μ dst (flagsOf N A)) (hB : Seg μ src (flagsOf N B))
    (hw : (lim.space : ℤ) ≤ lim.word) (hw2 : (2 : ℤ) ≤ lim.word)
    (hsrc : src + N ≤ lim.space) (hdst : dst + N ≤ lim.space)
    (hsep : src + N ≤ dst ∨ dst + N ≤ src) :
    Meets lim P p d [(N : ℤ), (dst : ℤ), (src : ℤ)] μ (32 * N + 6) fun _ μ' =>
      Seg μ' dst (flagsOf N fun q => A q ∨ B q) ∧ SameOutside μ μ' dst N := by
  refine .of_body hp ?_
  simp only [orBody]
  refine Ends.pass (fun i => flag (A i ∨ B i)) (fun i hi => ?_) ?_ hw hdst rfl rfl
    (hT := by simp [Expr.cost]; omega)
  · have ha : wrote μ dst (fun i => flag (A i ∨ B i)) i (dst + i) = flag (A i) := by
      rw [wrote_rest (by unfold Outside; omega), hA i (by simp [flagsOf]; omega)]
      simp [flagsOf]
    have hb : wrote μ dst (fun i => flag (A i ∨ B i)) i (src + i) = flag (B i) := by
      rw [wrote_rest (by unfold Outside; omega), hB i (by simp [flagsOf]; omega)]
      simp [flagsOf]
    obtain ⟨hAd, hBd⟩ := Limits.addr_of_lt hw (x := dst + i) (by omega)
    obtain ⟨hAs, hBs⟩ := Limits.addr_of_lt hw (x := src + i) (by omega)
    push_cast at hAd hAs hBd hBs
    have e1 : frame [(N : ℤ), (dst : ℤ), (src : ℤ)] 1 = dst := rfl
    have e2 : frame [(N : ℤ), (dst : ℤ), (src : ℤ)] 2 = src := rfl
    obtain ⟨hfa, hfa'⟩ := flag_mem (A i)
    obtain ⟨hfb, hfb'⟩ := flag_mem (B i)
    simp only [Expr.Safe, Expr.val, Op.eval, Function.update_self,
      Function.update_of_ne (show (1 : ℕ) ≠ 3 by decide),
      Function.update_of_ne (show (2 : ℕ) ≠ 3 by decide), e1, e2,
      show ((dst : ℤ) + (i : ℤ)).toNat = dst + i by omega,
      show ((src : ℤ) + (i : ℤ)).toNat = src + i by omega, ha, hb, flag_or_eq, true_and,
      and_true]
    have hab : 0 ≤ flag (A i) * flag (B i) := mul_nonneg hfa hfb
    have hab' : flag (A i) * flag (B i) ≤ 1 := by nlinarith
    obtain ⟨hfo, hfo'⟩ := flag_mem (A i ∨ B i)
    refine ⟨⟨⟨hBd, hAd⟩, ⟨hBs, hAs⟩, ?_⟩, ⟨⟨hBd, hAd⟩, ⟨hBs, hAs⟩, ?_⟩, ?_⟩ <;>
      (rw [abs_le]; constructor <;> linarith)
  · dsimp only
    refine ⟨seg_wrote (by simp [flagsOf]) fun i hi => by simp [flagsOf], sameOutside_wrote le_rfl⟩

end Light.Sec3

end
end

section

/-!
# All pairs by prefixes, pair by pair

`X[i,k] + Y[k,j] < V[i,j]` exactly if `−V[i,j] + Yᵀ[j,k] + X[i,k] < 0`, a negative triangle on the
edge `(i, j)`.  As for Negative Triangle, this holds exactly if, at one of the levels `ℓ < L` and
for `e = 2` or `e = 3`, the instance of the prefixes has a zero triangle on the edge `(i, j)`
(`pair_iff_exists_level`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-- For three weights: a negative sum, by prefixes. -/
theorem neg_iff_exists_level {U L : ℕ} {w₁ w₂ w₃ : ℤ} (h₁ : |w₁| ≤ U) (h₂ : |w₂| ≤ U)
    (h₃ : |w₃| ≤ U) (hL : 3 * U < 2 ^ L) :
    w₁ + w₂ + w₃ < 0 ↔ ∃ ℓ < L, ∃ e : ℤ, (e = 2 ∨ e = 3) ∧
      ((triOf 1 [w₁] [w₂] [w₃]).mapWeights (Theorem21.negToExact U ℓ e)).S 0 0 0 = 0 := by
  have hT : (triOf 1 [w₁] [w₂] [w₃]).WeightsBoundedBy (U : ℤ) :=
    triOf_bounded (by simpa [AbsLe] using h₁) (by simpa [AbsLe] using h₂)
      (by simpa [AbsLe] using h₃)
  have h := Theorem21.hasNegativeTriangle_iff _ hT hL
  have hS : ∀ (T : TriangleInstance ℤ 1) (P : Fin 1 → Fin 1 → Fin 1 → Prop),
      (∃ a b c, P a b c) ↔ P 0 0 0 := fun _ P =>
    ⟨fun ⟨a, b, c, h⟩ => by rwa [Subsingleton.elim a 0, Subsingleton.elim b 0,
      Subsingleton.elim c 0] at h, fun h => ⟨0, 0, 0, h⟩⟩
  simp only [TriangleInstance.HasNegativeTriangle, TriangleInstance.HasZeroTriangle,
    TriangleInstance.IsZeroTriangle] at h
  rw [hS (triOf 1 [w₁] [w₂] [w₃]) fun a b c => _] at h
  simp only [hS (triOf 1 [w₁] [w₂] [w₃]) fun a b c => _] at h
  simpa [TriangleInstance.S, triOf] using h

/-- The weights `−V`. -/
def negL (V : List ℤ) : List ℤ := affL (-1) 0 V

/-- The prefixes of the first matrix at the level `ℓ`. -/
def pairsQAB (U ℓ : ℕ) (V : List ℤ) : List ℤ := (affL 2 (2 * U) (negL V)).map (prefQ ℓ)

/-- The prefixes of the second matrix at the level `ℓ`. -/
def pairsQBC (n U ℓ : ℕ) (Y : List ℤ) : List ℤ :=
  (affL 2 (2 * U) (Light.Sec3.transL n Y)).map (prefQ ℓ)

theorem absLe_negL {V : List ℤ} {U : ℤ} (h : AbsLe V U) : AbsLe (negL V) U := by
  intro x hx
  simp only [negL, affL, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  simpa using h y hy

theorem absLe_transL {n : ℕ} {Y : List ℤ} {U : ℕ} (h : AbsLe Y U) :
    AbsLe (Light.Sec3.transL n Y) U := by
  intro x hx
  simp only [Light.Sec3.transL, List.mem_map] at hx
  obtain ⟨q, -, rfl⟩ := hx
  exact AbsLe.abs_getD_le (Int.natCast_nonneg U) h _

theorem getD_transL {n : ℕ} {Y : List ℤ} {b c : ℕ} (hb : b < n) (hc : c < n) :
    (Light.Sec3.transL n Y).getD (b * n + c) 0 = Y.getD (c * n + b) 0 := by
  have hlt : b * n + c < n * n := by nlinarith
  rw [Light.Sec3.transL, List.getD_eq_getElem _ _ (by simpa using hlt)]
  simp only [List.getElem_map, List.getElem_range]
  rw [show (b * n + c) % n = c by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc],
    show (b * n + c) / n = b by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, Nat.zero_add]]

/-- **All pairs by prefixes**, for the pair `q = i n + j`. -/
theorem pair_iff_exists_level {n U L : ℕ} {X Y V : List ℤ} (lX : X.length = n * n)
    (lY : Y.length = n * n) (lV : V.length = n * n) (hX : AbsLe X U) (hY : AbsLe Y U)
    (hV : AbsLe V U) (hL : 3 * U < 2 ^ L) {q : ℕ} (hq : q < n * n) :
    (∃ k < n, X.getD (q / n * n + k) 0 + Y.getD (k * n + q % n) 0 < V.getD q 0) ↔
      ∃ ℓ < L, ∃ e : ℤ, (e = 2 ∨ e = 3) ∧ ∃ c < n, (pairsQAB U ℓ V).getD q 0 +
        (pairsQBC n U ℓ Y).getD (q % n * n + c) 0 + (negThird U ℓ e X).getD (q / n * n + c) 0
          = 0 := by
  have hn : 0 < n := by rcases Nat.eq_zero_or_pos n with h | h <;> simp_all
  have ha : q / n < n := Nat.div_lt_of_lt_mul hq
  have hb : q % n < n := Nat.mod_lt _ hn
  have hU : (0 : ℤ) ≤ U := Int.natCast_nonneg U
  have lN : (negL V).length = n * n := by simp [negL, lV]
  have lT : (Light.Sec3.transL n Y).length = n * n := by simp [Light.Sec3.transL]
  have hlev := fun ℓ e => triOf_level lN lT lX (absLe_negL hV) (absLe_transL hY) hX ℓ e
  -- the sum of the prefix instance on (q / n, q % n, c), by the level lemma
  have hsum : ∀ ℓ (e : ℤ) (c : ℕ) (hc : c < n), (pairsQAB U ℓ V).getD q 0 +
      (pairsQBC n U ℓ Y).getD (q % n * n + c) 0 + (negThird U ℓ e X).getD (q / n * n + c) 0 =
      ((triOf 1 [-V.getD q 0] [Y.getD (c * n + q % n) 0] [X.getD (q / n * n + c) 0]).mapWeights
        (Theorem21.negToExact U ℓ e)).S 0 0 0 := by
    intro ℓ e c hc
    have h := congrArg (fun T => TriangleInstance.S T ⟨q / n, ha⟩ ⟨q % n, hb⟩ ⟨c, hc⟩) (hlev ℓ e)
    have hq' : q / n * n + q % n = q := Nat.div_add_mod' q n
    have hnegq : (negL V).getD q 0 = -V.getD q 0 := by
      rw [negL, affL, List.getD_map_of_lt _ (by omega) 0 0]
      ring
    simp only [TriangleInstance.S, triOf, TriangleInstance.mapWeights, hq', pairsQAB,
      pairsQBC] at h ⊢
    rw [h, hnegq, getD_transL hb hc]
    simp [triOf, Theorem21.negToExact]
  constructor
  · rintro ⟨k, hk, hlt⟩
    have h₁ : |-V.getD q 0| ≤ U := by rw [abs_neg]; exact AbsLe.abs_getD_le hU hV q
    obtain ⟨ℓ, hℓ, e, he, h0⟩ := (neg_iff_exists_level h₁ (AbsLe.abs_getD_le hU hY _)
      (AbsLe.abs_getD_le hU hX _) hL).1 (by linarith)
    exact ⟨ℓ, hℓ, e, he, k, hk, by rw [hsum ℓ e k hk]; exact h0⟩
  · rintro ⟨ℓ, hℓ, e, he, c, hc, h0⟩
    have h₁ : |-V.getD q 0| ≤ U := by rw [abs_neg]; exact AbsLe.abs_getD_le hU hV q
    have := (neg_iff_exists_level h₁ (AbsLe.abs_getD_le hU hY (c * n + q % n))
      (AbsLe.abs_getD_le hU hX (q / n * n + c)) hL).2 ⟨ℓ, hℓ, e, he, by rw [← hsum ℓ e c hc]; exact h0⟩
    exact ⟨c, hc, by linarith⟩

end ThreeSumApsp.Spec

end
end

section

/-!
# All pairs from all-edges Exact Triangle, as a host

pa(n, U, x, y, v, out, fr) finds, for all pairs `(i, j)` at once, whether some `k` has
`X[i,k] + Y[k,j] < V[i,j]`.  It is the host nt of Negative Triangle with all-edges Exact Triangle in
the place of Exact Triangle: the weights are `−V`, `Yᵀ` and `X`, a triangle on the edge `(i, j)` is
negative exactly if the pair `(i, j)` has the property, and at each of the `2L` questions the flags
of the answer are or-ed into out (`isHost_pa`).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

/-! ## The text -/

namespace PaHost

abbrev Verts : ℕ := 0
abbrev Bound : ℕ := 1
abbrev MatX : ℕ := 2
abbrev MatY : ℕ := 3
abbrev MatV : ℕ := 4
abbrev Out : ℕ := 5
abbrev PreAB : ℕ := 6
abbrev Cells : ℕ := 7
abbrev Power : ℕ := 8
abbrev Levels : ℕ := 9
abbrev Round : ℕ := 10
abbrev Res : ℕ := 11
abbrev Bound6 : ℕ := 12
abbrev PreBC : ℕ := 13
abbrev PreAC : ℕ := 14
abbrev RestAB : ℕ := 15
abbrev RestBC : ℕ := 16
abbrev RestAC : ℕ := 17
abbrev Third : ℕ := 18
abbrev Flags : ℕ := 19
abbrev SolverFree : ℕ := 20
abbrev Cells3 : ℕ := 21

end PaHost

open PaHost

/-- The beginning of pa: sizes and addresses. -/
def paInit : Stmt :=
  .set Cells (v Verts *' v Verts) ;;
  .set Bound6 (k 6 *' v Bound) ;;
  .set PreBC (v PreAB +' v Cells) ;;
  .set PreAC (v PreBC +' v Cells) ;;
  .set RestAB (v PreAC +' v Cells) ;;
  .set RestBC (v RestAB +' v Cells) ;;
  .set RestAC (v RestBC +' v Cells) ;;
  .set Third (v RestAC +' v Cells) ;;
  .set Flags (v Third +' v Cells) ;;
  .set SolverFree (v Flags +' v Cells) ;;
  .set Cells3 (k 3 *' v Cells) ;;
  .set Power (k 1) ;;
  .set Levels (k 0)

/-- The number of levels L and the power 2^L, by doubling. -/
def paPow : Stmt :=
  .while (v Power ≤' v Bound6) (
    .set Power (k 2 *' v Power) ;;
    .set Levels (v Levels +' k 1))

/-- The arrays r and q at the top level, and zeros in out. -/
def paFill (pAff pTr pFill : ℕ) : Stmt :=
  .call pAff [v Cells, v MatV, k 0 -' k 2, k 2 *' v Bound, v RestAB] Res ;;
  .call pTr [v Verts, v MatY, v Third] Res ;;
  .call pAff [v Cells, v Third, k 2, k 2 *' v Bound, v RestBC] Res ;;
  .call pAff [v Cells, v MatX, k 0 -' k 2, k 4 *' v Bound, v RestAC] Res ;;
  .call pAff [v Cells3, v RestAB, k 0, k 0, v PreAB] Res ;;
  .call pFill [v Out, v Cells, k 0] Res

/-- One question to the solver of all-edges Exact Triangle, and the or of its flags into out. -/
def paProbe (pAE pAff pOr e : ℕ) : Stmt :=
  .call pAff [v Cells, v PreAC, k 0 -' k 1, k e, v Third] Res ;;
  .call pAE [v Verts, v Bound6, v PreAB, v PreBC, v Third, v Flags, v SolverFree] Res ;;
  .call pOr [v Cells, v Out, v Flags] Res

/-- One round: the next level, and its two questions. -/
def paRound (pAE pAff pDown pOr : ℕ) : Stmt :=
  .call pDown [v Cells3, v PreAB, v RestAB, v Power] Res ;;
  paProbe pAE pAff pOr 2 ;;
  paProbe pAE pAff pOr 3

/-- pa(n, U, x, y, v, out, fr). -/
def paBody (pAE pAff pDown pTr pFill pOr : ℕ) : Stmt :=
  paInit ;; paPow ;; paFill pAff pTr pFill ;;
    .for Round (v Levels) (paRound pAE pAff pDown pOr) ;; .set 0 (k 0)

/-- The time of pa, if the solver of all-edges Exact Triangle takes T n U steps. -/
def paTime (T : ℕ → ℕ → ℕ) (n U : ℕ) : ℕ :=
  250 * (n * n) + 400 + ntLevels U * (250 * (n * n) + 200 + 2 * T n (6 * U))

/-- The need of pa, if the solver needs r n U. -/
def paNeed (r : ℕ → ℕ → Need) (n U : ℕ) : Need where
  word := 24 * U + 8 + (r n (6 * U)).word
  cells := 8 * (n * n) + (r n (6 * U)).cells
  depth := (r n (6 * U)).depth + 2

theorem lt_two_pow_ntLevels' (U : ℕ) : 6 * U < 2 ^ ntLevels U :=
  Nat.lt_pow_succ_log_self (by norm_num) _

theorem two_pow_ntLevels_le' {U : ℕ} (hU : 1 ≤ U) : 2 ^ ntLevels U ≤ 12 * U := by
  have := Nat.pow_log_le_self 2 (show 6 * U ≠ 0 by omega)
  rw [ntLevels, pow_succ]
  omega

/-! ## The local variables and the hypotheses -/

namespace PaHost

/-- The locals of pa after its beginning. -/
abbrev locals (q : PairsInst) (fr : ℕ) (pw lv rd res : ℤ) : List ℤ :=
  [q.n, q.U, q.x, q.y, q.v, q.out, fr, (q.n * q.n : ℕ), pw, lv, rd, res, (6 * q.U : ℕ),
    (fr + q.n * q.n : ℕ), (fr + 2 * (q.n * q.n) : ℕ), (fr + 3 * (q.n * q.n) : ℕ),
    (fr + 4 * (q.n * q.n) : ℕ), (fr + 5 * (q.n * q.n) : ℕ), (fr + 6 * (q.n * q.n) : ℕ),
    (fr + 7 * (q.n * q.n) : ℕ), (fr + 8 * (q.n * q.n) : ℕ), (3 * (q.n * q.n) : ℕ)]

/-- The program has the solver and the loops over arrays, the instance is as the task prescribes,
and the limits allow for the need of pa. -/
structure Ctx (P₀ R' : Program) (p pAff pDown pTr pRow pFill pOr : ℕ) (T : ℕ → ℕ → ℕ)
    (r : ℕ → ℕ → Need) (lim : Limits) (d : ℕ) (q : PairsInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  solver : Solves aeTask P₀ p T r
  aff : (P₀ ++ R')[pAff]? = some affineBody
  down : (P₀ ++ R')[pDown]? = some prefDownBody
  tr : (P₀ ++ R')[pTr]? = some (transBody pRow)
  row : (P₀ ++ R')[pRow]? = some rowBody
  fill : (P₀ ++ R')[pFill]? = some fillBody
  or : (P₀ ++ R')[pOr]? = some orBody
  pre : q.Pre μ fr
  ok : (paNeed r q.n q.U).Ok lim fr d

variable {P₀ R' : Program} {p pAff pDown pTr pRow pFill pOr : ℕ} {T : ℕ → ℕ → ℕ}
  {r : ℕ → ℕ → Need} {lim : Limits} {d : ℕ} {q : PairsInst} {μ : ℕ → ℤ} {fr : ℕ}

local notation "Cx" => Ctx P₀ R' p pAff pDown pTr pRow pFill pOr T r lim d q μ fr

/-- The arithmetic facts of the hypotheses as one conjunction. -/
theorem Ctx.places (C : Cx) :
    ((lim.space : ℤ) ≤ lim.word ∧ 24 * (q.U : ℤ) + 8 + (r q.n (6 * q.U)).word ≤ lim.word ∧
      fr + (8 * (q.n * q.n) + (r q.n (6 * q.U)).cells) ≤ lim.space ∧
      d + ((r q.n (6 * q.U)).depth + 2) ≤ lim.depth) ∧ 1 ≤ q.n * q.n ∧ q.n ≤ q.n * q.n ∧
      (q.X.length = q.n * q.n ∧ q.Y.length = q.n * q.n ∧ q.V.length = q.n * q.n) ∧
      q.x + q.n * q.n ≤ fr ∧ q.y + q.n * q.n ≤ fr ∧ q.v + q.n * q.n ≤ fr ∧
      q.out + q.n * q.n ≤ fr ∧ 1 ≤ q.U :=
  ⟨⟨C.ok.space, by exact_mod_cast C.ok.word, C.ok.cells, C.ok.depth⟩,
    Nat.mul_pos C.pre.n_pos C.pre.n_pos, Nat.le_mul_of_pos_left _ C.pre.n_pos,
    ⟨C.pre.lenX, C.pre.lenY, C.pre.lenV⟩, C.pre.belowX, C.pre.belowY, C.pre.belowV,
    C.pre.belowOut, C.pre.U_pos⟩

/-- **affine** as a procedure, for a source and a destination that lie apart, below the free pointer
of the solver. -/
theorem Ctx.affine_meets (C : Cx) {μ' : ℕ → ℤ} {l : List ℤ} {src dst : ℕ} {m c : ℤ}
    (hl : Seg μ' src l)
    (hplace : src + l.length ≤ fr + 8 * (q.n * q.n) ∧ dst + l.length ≤ fr + 8 * (q.n * q.n) ∧
      (src + l.length ≤ dst ∨ dst + l.length ≤ src))
    (hfits : ∀ w ∈ l, |m * w| ≤ lim.word ∧ |m * w + c| ≤ lim.word) :
    Meets lim (P₀ ++ R') pAff (d + 1) [l.length, src, m, c, dst] μ' (20 * l.length + 6)
      fun _ μ'' => Seg μ'' dst (affL m c l) ∧ SameOutside μ' μ'' dst l.length := by
  have hplaces := C.places
  exact Sec3.affine_meets C.aff hl C.ok.space (by omega) (by omega) hplace.2.2 hfits

/-! ## The lists -/

/-- The shifted and doubled weights `2(−V + U)`, `2(Yᵀ + U)`, `2(2U − X)`. -/
noncomputable abbrev zs (q : PairsInst) : List ℤ := negStart q.U (negL q.V) (transL q.n q.Y) q.X

theorem affL_negL (U : ℕ) (V : List ℤ) : affL 2 (2 * U) (negL V) = affL (-2) (2 * U) V := by
  simp only [affL, negL, List.map_map]
  congr 1
  funext w
  simp only [Function.comp_apply]
  ring

theorem length_zs (C : Cx) : (zs q).length = 3 * (q.n * q.n) := by
  have hp := C.places
  simp only [zs, negStart, List.length_append, length_affL, negL, transL, List.length_map,
    List.length_range]
  omega

theorem zs_range (C : Cx) :
    ∀ z ∈ zs q, 0 ≤ z ∧ z ≤ 6 * (q.U : ℤ) ∧ z < 2 ^ ntLevels q.U := by
  intro z hz
  obtain ⟨h0, h1⟩ := bounds_of_mem_negStart (absLe_negL C.pre.leV) (absLe_transL C.pre.leY)
    C.pre.leX z hz
  have h2 : ((6 * q.U : ℕ) : ℤ) < ((2 ^ ntLevels q.U : ℕ) : ℤ) := by
    exact_mod_cast lt_two_pow_ntLevels' q.U
  push_cast at h2
  exact ⟨h0, h1, by omega⟩

/-- The flags of the pairs found at the levels from ℓ₀ on. -/
def PYes (q : PairsInst) (ℓ : ℕ) (e : ℤ) (i : ℕ) : Prop :=
  ∃ c < q.n, (pairsQAB q.U ℓ q.V).getD i 0 + (pairsQBC q.n q.U ℓ q.Y).getD (i % q.n * q.n + c) 0 +
    (negThird q.U ℓ e q.X).getD (i / q.n * q.n + c) 0 = 0

/-- A question at one of the levels from ℓ₀ on has found the pair `i`. -/
def PFound (q : PairsInst) (L ℓ₀ : ℕ) (i : ℕ) : Prop :=
  ∃ ℓ, ℓ₀ ≤ ℓ ∧ ℓ < L ∧ ∃ e : ℤ, (e = 2 ∨ e = 3) ∧ PYes q ℓ e i

/-- The memory of pa at the level ℓ: the prefixes and the rests, the flags found so far in out, and
nothing else below the free pointer has changed. -/
def PaMem (q : PairsInst) (μ : ℕ → ℤ) (fr ℓ : ℕ) (A : ℕ → Prop) (μ' : ℕ → ℤ) : Prop :=
  Seg μ' fr ((zs q).map (prefQ ℓ)) ∧
    Seg μ' (fr + 3 * (q.n * q.n)) ((zs q).map (prefR (ntLevels q.U) ℓ)) ∧
    Seg μ' q.out (flagsOf (q.n * q.n) A) ∧ KeptBut μ μ' fr q.out (q.n * q.n)

/-! ## The beginning -/

/-- **The beginning of pa** sets the sizes and the addresses. -/
theorem init_spec (C : Cx) :
    Ends lim (P₀ ++ R') d paInit ⟨frame [q.n, q.U, q.x, q.y, q.v, q.out, fr], μ⟩ paInit.blockCost
      fun σ' => σ' = ⟨frame (locals q fr 1 0 0 0), μ⟩ := by
  have hplaces := C.places
  have hsquare : (0 : ℤ) ≤ (q.n : ℤ) * q.n := by positivity
  unfold paInit
  light_set (q.n * q.n : ℕ)
  light_set (6 * q.U : ℕ)
  light_set (fr + q.n * q.n : ℕ)
  light_set (fr + 2 * (q.n * q.n) : ℕ)
  light_set (fr + 3 * (q.n * q.n) : ℕ)
  light_set (fr + 4 * (q.n * q.n) : ℕ)
  light_set (fr + 5 * (q.n * q.n) : ℕ)
  light_set (fr + 6 * (q.n * q.n) : ℕ)
  light_set (fr + 7 * (q.n * q.n) : ℕ)
  light_set (fr + 8 * (q.n * q.n) : ℕ)
  light_set (3 * (q.n * q.n) : ℕ)
  light_set 1
  light_set 0
  rfl

/-- The state of the loop that doubles after i rounds. -/
def PowInv (q : PairsInst) (μ : ℕ → ℤ) (fr i : ℕ) (σ : State) : Prop :=
  σ = ⟨frame (locals q fr (2 ^ i : ℕ) i 0 0), μ⟩

/-- **The loop that doubles** computes the number L of levels and 2^L. -/
theorem pow_spec (C : Cx) :
    Ends lim (P₀ ++ R') d paPow ⟨frame (locals q fr 1 0 0 0), μ⟩ (14 * ntLevels q.U + 6)
      fun σ' => σ' = ⟨frame (locals q fr (2 ^ ntLevels q.U : ℕ) (ntLevels q.U) 0 0), μ⟩ := by
  have hplaces := C.places
  have hL := two_pow_ntLevels_le' C.pre.U_pos
  refine Ends.whileBlock (PowInv q μ fr) (ntLevels q.U) (by simp [PowInv]) ?round ?done
    (by simp; omega)
  case round =>
    rintro i _ hi rfl
    have hpow : 2 ^ (i + 1) ≤ 2 ^ ntLevels q.U := Nat.pow_le_pow_right (by norm_num) hi
    have hlt : i + 1 < 2 ^ (i + 1) := Nat.lt_two_pow_self
    rw [pow_succ'] at hpow hlt
    generalize hpw : 2 ^ i = pw at hpow hlt ⊢
    exact ⟨by light_side, by simp; omega, by light_side,
      by simp [PowInv, pow_succ', hpw, update_frame_setLocal, locals]⟩
  case done =>
    rintro _ rfl
    have hlt := lt_two_pow_ntLevels' q.U
    generalize 2 ^ ntLevels q.U = pw at hL hlt ⊢
    exact ⟨by light_side, by simp; omega, rfl⟩

/-! ## The arrays at the top level -/

/-- The three shifted and doubled matrices, one after the other, are the array r at the start. -/
theorem seg_zs (C : Cx) {μ' : ℕ → ℤ}
    (h1 : Seg μ' (fr + 3 * (q.n * q.n)) (affL 2 (2 * q.U) (negL q.V)))
    (h2 : Seg μ' (fr + 4 * (q.n * q.n)) (affL 2 (2 * q.U) (transL q.n q.Y)))
    (h3 : Seg μ' (fr + 5 * (q.n * q.n)) (affL (-2) (4 * q.U) q.X)) :
    Seg μ' (fr + 3 * (q.n * q.n)) (zs q) := by
  have hp := C.places
  rw [zs, negStart, seg_append, seg_append]
  simp only [length_affL, negL, transL, List.length_map, List.length_range, hp.2.2.2.1.2.2]
  rw [show fr + 3 * (q.n * q.n) + q.n * q.n = fr + 4 * (q.n * q.n) by omega,
    show fr + 4 * (q.n * q.n) + q.n * q.n = fr + 5 * (q.n * q.n) by omega]
  exact ⟨h1, h2, h3⟩

theorem flagsOf_false (N : ℕ) {A : ℕ → Prop} (h : ∀ i, ¬ A i) :
    flagsOf N A = List.replicate N 0 := by
  simp [flagsOf, flag_of_not (h _), List.map_const']

theorem flagsOf_congr (N : ℕ) {A B : ℕ → Prop} (h : ∀ i, A i ↔ B i) : flagsOf N A = flagsOf N B := by
  simp only [flagsOf]
  congr 1
  funext i
  exact flag_congr (h i)

/-- **The calls of fill** write the arrays r and q for the top level, and zeros to out. -/
theorem fill_spec (C : Cx) (pw lv rd res : ℤ) :
    Ends lim (P₀ ++ R') d (paFill pAff pTr pFill) ⟨frame (locals q fr pw lv rd res), μ⟩
      (200 * (q.n * q.n) + 200) fun σ' => ∃ res' μ',
        σ' = ⟨frame (locals q fr pw lv rd res'), μ'⟩ ∧
          PaMem q μ fr (ntLevels q.U) (PFound q (ntLevels q.U) (ntLevels q.U)) μ' := by
  have hpre := C.pre
  have hplaces := C.places
  have hlenZ := length_zs C
  have hZ := zs_range C
  have hW : 24 * (q.U : ℤ) + 8 ≤ lim.word := by omega
  have hfits : ∀ (l : List ℤ) (m c : ℤ), AbsLe l q.U → (m = 2 ∨ m = -2) →
      (c = 2 * q.U ∨ c = 4 * q.U) → ∀ w ∈ l, |m * w| ≤ lim.word ∧ |m * w + c| ≤ lim.word := by
    intro l m c hl hm hc w hw
    have := abs_le.1 (hl w hw)
    rcases hm with rfl | rfl <;> rcases hc with rfl | rfl <;> simp only [abs_le] <;> omega
  have lT : (transL q.n q.Y).length = q.n * q.n := by simp [transL]
  unfold paFill
  -- Res := pAff(Cells, MatV, 0 - 2, 2 * Bound, RestAB)
  refine Ends.callToThen (C.affine_meets (m := -2) (c := 2 * q.U) (dst := fr + 3 * (q.n * q.n))
    hpre.segV (by omega) (hfits _ _ _ hpre.leV (.inr rfl) (.inl rfl))) ?_
    (ha := by light_side [hpre.lenV]) (hT := by simp [hpre.lenV]; omega)
  rintro r₁ μ₁ ⟨s₁, o₁⟩
  -- Res := pTr(Verts, MatY, Third)
  refine Ends.callToThen (transpose_meets (d := d + 1) C.tr C.row (hpre.segY.keep (by
      light_keep [hpre.lenV])) hpre.lenY C.ok.space (by omega) (dst := fr + 6 * (q.n * q.n))
      (by omega) (by omega) (by omega)) ?_
    (ha := by light_side) (hT := by simp [hpre.lenV, tTranspose]; omega)
  rintro r₂ μ₂ ⟨s₂, o₂⟩
  -- Res := pAff(Cells, Third, 2, 2 * Bound, RestBC)
  refine Ends.callToThen (C.affine_meets (m := 2) (c := 2 * q.U) (dst := fr + 4 * (q.n * q.n))
    s₂ (by rw [lT]; omega) (hfits _ _ _ (absLe_transL hpre.leY) (.inl rfl) (.inl rfl))) ?_
    (ha := by light_side [lT]) (hT := by simp [hpre.lenV, tTranspose, lT]; omega)
  rintro r₃ μ₃ ⟨s₃, o₃⟩
  -- Res := pAff(Cells, MatX, 0 - 2, 4 * Bound, RestAC)
  refine Ends.callToThen (C.affine_meets (m := -2) (c := 4 * q.U) (dst := fr + 5 * (q.n * q.n))
    (hpre.segX.keep (by light_keep [hpre.lenV, lT])) (by omega)
    (hfits _ _ _ hpre.leX (.inr rfl) (.inr rfl))) ?_
    (ha := by light_side [hpre.lenX]) (hT := by simp [hpre.lenV, tTranspose, lT, hpre.lenX]; omega)
  rintro r₄ μ₄ ⟨s₄, o₄⟩
  have sZ : Seg μ₄ (fr + 3 * (q.n * q.n)) (zs q) := by
    refine seg_zs C ?_ ?_ s₄
    · rw [affL_negL]
      exact s₁.keep (by light_keep [hpre.lenV, lT])
    · exact s₃.keep (by light_keep [hpre.lenX])
  -- Res := pAff(Cells3, RestAB, 0, 0, PreAB)
  refine Ends.callToThen (C.affine_meets (m := 0) (c := 0) (dst := fr) sZ (by omega)
    fun w _ => by simp; omega) ?_ (ha := by light_side [hlenZ])
    (hT := by simp [hpre.lenV, tTranspose, lT, hpre.lenX, hlenZ]; omega)
  rintro r₅ μ₅ ⟨s₅, o₅⟩
  -- Res := pFill(Out, Cells, 0)
  refine Ends.callTo (fill_meets (d := d + 1) (x := 0) C.fill C.ok.space
    (show q.out + q.n * q.n ≤ lim.space by omega)) ?_
    (ha := by light_side) (hT := by simp [hpre.lenV, tTranspose, lT, hpre.lenX, hlenZ]; omega)
  rintro r₆ μ₆ ⟨s₆, o₆⟩
  refine ⟨r₆, μ₆, rfl, ?_, ?_, ?_, ?_⟩
  · rw [map_prefQ_start fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.2⟩]
    exact s₅.keep (by light_keep [hlenZ])
  · rw [map_prefR_start fun z hz => ⟨(hZ z hz).1, (hZ z hz).2.2⟩]
    exact sZ.keep (by light_keep [hlenZ])
  · rw [flagsOf_false _ fun i ⟨ℓ, h1, h2, _⟩ => by omega]
    exact s₆
  · intro c hc
    light_keep

/-! ## One question -/

/-- The instance of all-edges Exact Triangle for the level ℓ and the exact value e, as it lies in
the arrays of pa. -/
def aeQ (q : PairsInst) (fr ℓ : ℕ) (e : ℤ) : AEInst :=
  ⟨⟨q.n, 6 * q.U, fr, fr + q.n * q.n, fr + 6 * (q.n * q.n), pairsQAB q.U ℓ q.V,
    pairsQBC q.n q.U ℓ q.Y, negThird q.U ℓ e q.X⟩, fr + 7 * (q.n * q.n)⟩

/-- The prefixes are between 0 and 6U. -/
theorem prefQ_range' (C : Cx) (ℓ : ℕ) {z : ℤ} (hz : z ∈ zs q) :
    0 ≤ prefQ ℓ z ∧ prefQ ℓ z ≤ 6 * (q.U : ℤ) := by
  obtain ⟨h0, h1, -⟩ := zs_range C z hz
  exact ⟨prefQ_nonneg h0 ℓ, (prefQ_le h0 ℓ).trans h1⟩

/-- The three parts of the array q. -/
theorem seg_parts' (C : Cx) {μ' : ℕ → ℤ} {ℓ : ℕ} (hq : Seg μ' fr ((zs q).map (prefQ ℓ))) :
    Seg μ' fr (pairsQAB q.U ℓ q.V) ∧ Seg μ' (fr + q.n * q.n) (pairsQBC q.n q.U ℓ q.Y) ∧
      Seg μ' (fr + 2 * (q.n * q.n)) ((affL (-2) (4 * q.U) q.X).map (prefQ ℓ)) := by
  have hp := C.places
  simp only [zs, negStart, List.map_append] at hq
  rw [seg_append, seg_append] at hq
  simp only [List.length_map, length_affL, negL, transL, List.length_range, hp.2.2.2.1.2.2] at hq
  rwa [show fr + q.n * q.n + q.n * q.n = fr + 2 * (q.n * q.n) by omega] at hq

/-- The question is an instance of all-edges Exact Triangle as the task prescribes. -/
theorem aeQ_pre (C : Cx) {μ' : ℕ → ℤ} {ℓ : ℕ} {e : ℤ} (he : e = 2 ∨ e = 3)
    (hq : Seg μ' fr ((zs q).map (prefQ ℓ)))
    (hthird : Seg μ' (fr + 6 * (q.n * q.n)) (negThird q.U ℓ e q.X)) :
    (aeQ q fr ℓ e).Pre μ' (fr + 8 * (q.n * q.n)) := by
  obtain ⟨hqX, hqY, -⟩ := seg_parts' C hq
  have hp := C.places
  have hle : ∀ l : List ℤ, (∀ z ∈ l, z ∈ zs q) →
      AbsLe (l.map (prefQ ℓ)) ((6 * q.U : ℕ) : ℤ) := by
    intro l hl y hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have := prefQ_range' C ℓ (hl z hz)
    push_cast
    exact abs_le.2 ⟨by omega, by omega⟩
  exact {
    n_pos := C.pre.n_pos
    U_pos := by simp only [aeQ]; omega
    lenAB := by simp [aeQ, pairsQAB, negL, hp.2.2.2.1.2.2]
    lenBC := by simp [aeQ, pairsQBC, transL]
    lenAC := by simp [aeQ, negThird, hp.2.2.2.1.1]
    segAB := hqX
    segBC := hqY
    segAC := hthird
    leAB := hle _ fun z hz => by simp [zs, negStart, hz]
    leBC := hle _ fun z hz => by simp [zs, negStart, hz]
    leAC := fun y hy => by
      simp only [aeQ]
      push_cast
      exact abs_le_of_mem_negThird C.pre.U_pos C.pre.leX ℓ he y hy
    belowAB := by simp only [aeQ]; omega
    belowBC := by simp only [aeQ]; omega
    belowAC := by simp only [aeQ]; omega
    belowOut := by simp only [aeQ]; omega
    apartAB := by simp only [aeQ]; omega
    apartBC := by simp only [aeQ]; omega
    apartAC := by simp only [aeQ]; omega }

/-- The state of pa between two steps of a round. -/
def St (q : PairsInst) (μ : ℕ → ℤ) (fr : ℕ) (rd : ℤ) (ℓ : ℕ) (A : ℕ → Prop) (σ : State) : Prop :=
  ∃ (res : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (locals q fr (2 ^ ntLevels q.U : ℕ) (ntLevels q.U) rd res), μ'⟩ ∧
      PaMem q μ fr ℓ A μ'

/-- **One question** leaves the arrays as they are and or-s the flags of its answer into out. -/
theorem probe_spec (C : Cx) {ℓ e : ℕ} (he : e = 2 ∨ e = 3) {rd : ℤ} {A : ℕ → Prop} {σ : State}
    (hσ : St q μ fr rd ℓ A σ) :
    Ends lim (P₀ ++ R') d (paProbe p pAff pOr e) σ (55 * (q.n * q.n) + 60 + T q.n (6 * q.U))
      (St q μ fr rd ℓ fun i => A i ∨ PYes q ℓ e i) := by
  obtain ⟨res, μ₀, rfl, hq, hr, hout, hk⟩ := hσ
  have hpre := C.pre
  have hplaces := C.places
  have hlenZ := length_zs C
  have he' : (e : ℤ) = 2 ∨ (e : ℤ) = 3 := by rcases he with rfl | rfl <;> simp
  have hlenV : ((affL (-2) (4 * q.U) q.X).map (prefQ ℓ)).length = q.n * q.n := by
    simp [hpre.lenX]
  unfold paProbe
  -- Res := pAff(Cells, PreAC, 0 - 1, e, Third)
  refine Ends.callToThen (C.affine_meets (m := -1) (c := e) (dst := fr + 6 * (q.n * q.n))
    (seg_parts' C hq).2.2 (by omega) fun w hx => ?_) ?_
    (ha := by light_side [hlenV]) (hT := by simp [hlenV]; omega)
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    have := prefQ_range' C ℓ (z := z) (by simp [zs, negStart, hz])
    simp only [abs_le]
    omega
  rintro r₁ μ₁ ⟨hthird, h₁⟩
  rw [hlenV] at h₁
  -- Res := pAE(Verts, Bound6, PreAB, PreBC, Third, Flags, SolverFree)
  refine Ends.callToThen (C.solver.meets R' (aeQ q fr ℓ e) (fr + 8 * (q.n * q.n))
    (aeQ_pre C he' (hq.keep (by light_keep [hlenZ])) hthird)
    { word := by simp only [aeTask, aeQ]; omega
      cells := by simp only [aeTask, aeQ]; omega
      space := C.ok.space
      depth := by simp only [aeTask, aeQ]; omega }) ?_ (by simp [aeTask, aeQ])
    (hT := by simp [aeTask, aeQ, hlenV]; omega)
  rintro r₂ μ₂ ⟨hflags, h₂⟩
  replace hflags : Seg μ₂ (fr + 7 * (q.n * q.n)) (flagsOf (q.n * q.n) (PYes q ℓ e)) := hflags
  replace h₂ : KeptBut μ₁ μ₂ (fr + 8 * (q.n * q.n)) (fr + 7 * (q.n * q.n)) (q.n * q.n) := h₂
  -- Res := pOr(Cells, Out, Flags)
  refine Ends.callTo (or_meets (d := d + 1) C.or (hout.keep (by light_keep [length_flagsOf])) hflags C.ok.space
    (by omega) (by omega) (by omega) (by omega)) ?_ (ha := by light_side)
    (hT := by simp [aeTask, aeQ, hlenV]; omega)
  rintro r₃ μ₃ ⟨hout₃, h₃⟩
  refine ⟨r₃, μ₃, ?_, hq.keep (by light_keep [hlenZ]), hr.keep (by light_keep [hlenZ]), hout₃,
    fun c hc => ?_⟩
  · rfl
  · light_keep

/-! ## The rounds -/

theorem pFound_step (q : PairsInst) {L ℓ : ℕ} (h : ℓ < L) (i : ℕ) :
    ((PFound q L (ℓ + 1) i ∨ PYes q ℓ 2 i) ∨ PYes q ℓ 3 i) ↔ PFound q L ℓ i := by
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

/-- What prefDown needs holds at every level above 0. -/
theorem down_pre' (C : Cx) {μ' : ℕ → ℤ} {ℓ : ℕ}
    (hℓ : ℓ + 1 ≤ ntLevels q.U) (hq : Seg μ' fr ((zs q).map (prefQ (ℓ + 1))))
    (hr : Seg μ' (fr + 3 * (q.n * q.n)) ((zs q).map (prefR (ntLevels q.U) (ℓ + 1)))) :
    PrefPre lim μ' fr (fr + 3 * (q.n * q.n)) (2 ^ ntLevels q.U)
      ((zs q).map (prefQ (ℓ + 1))) ((zs q).map (prefR (ntLevels q.U) (ℓ + 1))) := by
  have hplaces := C.places
  have hlenZ := length_zs C
  have hL : ((2 ^ ntLevels q.U : ℕ) : ℤ) ≤ ((12 * q.U : ℕ) : ℤ) := by
    exact_mod_cast two_pow_ntLevels_le' C.pre.U_pos
  push_cast at hL
  refine ⟨hq, hr, by simp, C.ok.space, by simp [hlenZ]; omega, by simp [hlenZ]; omega,
    by simp [hlenZ], by omega, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have := prefQ_range' C (ℓ + 1) hz
    simp only [abs_le]
    omega
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have h0 := prefR_nonneg (ntLevels q.U) (ℓ + 1) z
    have h1 := prefR_lt hℓ z
    simp only [abs_le]
    omega

/-- **One round**: from the level ℓ + 1 to the level ℓ, and the two questions at the level ℓ. -/
theorem round_spec (C : Cx) {ℓ : ℕ} (hℓ : ℓ + 1 ≤ ntLevels q.U) {rd : ℤ} {σ : State}
    (hσ : St q μ fr rd (ℓ + 1) (PFound q (ntLevels q.U) (ℓ + 1)) σ) :
    Ends lim (P₀ ++ R') d (paRound p pAff pDown pOr) σ
      (230 * (q.n * q.n) + 140 + 2 * T q.n (6 * q.U))
      (St q μ fr rd ℓ (PFound q (ntLevels q.U) ℓ)) := by
  obtain ⟨res, μ₀, rfl, hq, hr, hout, hk⟩ := hσ
  have hplaces := C.places
  have hlenZ := length_zs C
  unfold paRound
  -- Res := pDown(Cells3, PreAB, RestAB, Power)
  refine Ends.callToThen (prefDown_meets C.down (down_pre' C hℓ hq hr)) ?_ (by simp [hlenZ])
    (hT := by simp [hlenZ]; omega)
  rintro r₁ μ₁ ⟨hq₁, hr₁, hrest⟩
  rw [zipWith_shiftQ hℓ] at hq₁
  rw [map_shiftR hℓ] at hr₁
  simp only [List.length_map, hlenZ] at hrest
  have hσ₁ : St q μ fr rd ℓ (PFound q (ntLevels q.U) (ℓ + 1))
      ⟨frame (locals q fr (2 ^ ntLevels q.U : ℕ) (ntLevels q.U) rd r₁), μ₁⟩ :=
    ⟨r₁, μ₁, rfl, hq₁, hr₁,
      hout.keep fun c hc => by
        simp only [Inside, length_flagsOf] at hc
        exact hrest c (Or.inl (by omega)) (Or.inl (by omega)),
      fun c hc => (hrest c (Or.inl hc.1) (Or.inl (by omega))).trans (hk c hc)⟩
  refine Ends.next _ ((probe_spec C (Or.inl rfl) hσ₁).mono le_rfl fun σ₂ hσ₂ => ?_)
    (by simp [hlenZ]; omega)
  refine (probe_spec C (Or.inr rfl) hσ₂).mono (by simp [hlenZ]; omega) fun σ₃ hσ₃ => ?_
  obtain ⟨r₃, μ₃, rfl, h1, h2, h3, h4⟩ := hσ₃
  refine ⟨r₃, μ₃, rfl, h1, h2, ?_, h4⟩
  simp only [Nat.cast_ofNat] at h3
  rwa [flagsOf_congr _ (pFound_step q (Nat.lt_of_succ_le hℓ))] at h3

/-- The number of the round can be read and changed. -/
theorem St.round {rd : ℤ} {ℓ : ℕ} {A : ℕ → Prop} {σ : State} (h : St q μ fr rd ℓ A σ) (rd' : ℤ) :
    σ.loc Round = rd ∧ St q μ fr rd' ℓ A { σ with loc := Function.update σ.loc Round rd' } := by
  obtain ⟨res, μ', rfl, hm⟩ := h
  exact ⟨rfl, res, μ', by rw [update_frame_setLocal]; rfl, hm⟩

/-- **The L rounds**: in the end out holds the flags of the pairs found at some level. -/
theorem rounds_spec (C : Cx) {res : ℤ} {μ' : ℕ → ℤ}
    (hm : PaMem q μ fr (ntLevels q.U) (PFound q (ntLevels q.U) (ntLevels q.U)) μ') :
    Ends lim (P₀ ++ R') d (.for Round (v Levels) (paRound p pAff pDown pOr))
      ⟨frame (locals q fr (2 ^ ntLevels q.U : ℕ) (ntLevels q.U) 0 res), μ'⟩
      (6 + ntLevels q.U * (230 * (q.n * q.n) + 148 + 2 * T q.n (6 * q.U)))
      (St q μ fr (ntLevels q.U) 0 (PFound q (ntLevels q.U) 0)) := by
  have hplaces := C.places
  have hL : ((ntLevels q.U : ℕ) : ℤ) ≤ ((12 * q.U : ℕ) : ℤ) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := ntLevels q.U)).le.trans
      (two_pow_ntLevels_le' C.pre.U_pos)
  push_cast at hL
  refine Ends.for (fun t σ => St q μ fr t (ntLevels q.U - t)
    (PFound q (ntLevels q.U) (ntLevels q.U - t)) σ) (ntLevels q.U)
    (230 * (q.n * q.n) + 140 + 2 * T q.n (6 * q.U)) ?start ?round ?done ?bound (by omega) ?time
  case start =>
    refine ⟨res, μ', ?_, by simpa using hm⟩
    rw [update_frame_setLocal]
    rfl
  case round =>
    intro t σ ht _ hσ
    obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ntLevels q.U - t = ℓ + 1 := ⟨ntLevels q.U - t - 1, by omega⟩
    rw [show ntLevels q.U - (t + 1) = ℓ by omega]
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

theorem flagsOf_congr' (N : ℕ) {A B : ℕ → Prop} (h : ∀ i < N, A i ↔ B i) :
    flagsOf N A = flagsOf N B := by
  simp only [flagsOf]
  exact List.map_congr_left fun i hi => flag_congr (h i (List.mem_range.1 hi))

/-- **pa is correct**, in every program that begins with the solver's program and has the loops
over arrays. -/
theorem pa_spec (C : Cx) :
    Ends lim (P₀ ++ R') d (paBody p pAff pDown pTr pFill pOr)
      ⟨frame [q.n, q.U, q.x, q.y, q.v, q.out, fr], μ⟩ (paTime T q.n q.U)
      fun σ' => pairsTask.Post q μ fr (σ'.loc 0) σ'.mem := by
  have hpre := C.pre
  have hplaces := C.places
  have hrounds : ntLevels q.U * (250 * (q.n * q.n) + 200 + 2 * T q.n (6 * q.U)) =
      ntLevels q.U * (230 * (q.n * q.n) + 148 + 2 * T q.n (6 * q.U)) +
        ntLevels q.U * (20 * (q.n * q.n) + 52) := by
    ring
  have hL1 : 14 * ntLevels q.U ≤ ntLevels q.U * (20 * (q.n * q.n) + 52) := by nlinarith
  unfold paBody paTime
  refine Ends.next _ ((init_spec C).mono le_rfl ?_) (by simp [paInit]; omega)
  rintro _ rfl
  refine Ends.next _ ((pow_spec C).mono le_rfl ?_) (by simp [paInit]; omega)
  rintro _ rfl
  refine Ends.next _ ((fill_spec C _ _ _ _).mono le_rfl ?_) (by simp [paInit]; omega)
  rintro _ ⟨res, μ₁, rfl, hm⟩
  refine Ends.next _ ((rounds_spec C hm).mono le_rfl ?_) (by simp [paInit]; omega)
  rintro _ ⟨res', μ₂, rfl, -, -, hout, hk⟩
  refine Ends.setTo 0 ⟨?_, hk⟩ (hT := by simp [paInit]; omega)
  have h3 : 3 * q.U < 2 ^ ntLevels q.U := by have := lt_two_pow_ntLevels' q.U; omega
  change Seg μ₂ q.out (flagsOf (q.n * q.n) fun i => ∃ k < q.n,
    q.X.getD (i / q.n * q.n + k) 0 + q.Y.getD (k * q.n + i % q.n) 0 < q.V.getD i 0)
  rw [flagsOf_congr' _ fun i hi => pair_iff_exists_level hpre.lenX hpre.lenY hpre.lenV hpre.leX
    hpre.leY hpre.leV h3 hi]
  refine (flagsOf_congr _ fun i => ?_) ▸ hout
  exact ⟨fun ⟨ℓ, _, h2, h⟩ => ⟨ℓ, h2, h⟩, fun ⟨ℓ, h2, h⟩ => ⟨ℓ, Nat.zero_le _, h2, h⟩⟩

end PaHost

/-- The need of pa is polynomially bounded if the need of the solver is. -/
theorem polyNeed_paNeed {r : ℕ → ℕ → Need} (h : PolyNeed r) : PolyNeed (paNeed r) := by
  unfold paNeed
  poly_need [h.word, h.cells, h.depth]

/-- **All pairs from all-edges Exact Triangle.** -/
theorem isHost_pa : IsHost aeTask pairsTask paTime paNeed := by
  refine ⟨fun P p T r hsol => ⟨[affineBody, prefDownBody, rowBody, transBody (P.length + 2),
    fillBody, orBody, paBody p P.length (P.length + 1) (P.length + 3) (P.length + 4)
      (P.length + 5)], P.length + 6, paBody p P.length (P.length + 1) (P.length + 3)
      (P.length + 4) (P.length + 5), by simp, fun R lim d x μ fr hpre hok => ?_⟩,
    fun r => polyNeed_paNeed⟩
  rw [List.append_assoc]
  exact PaHost.pa_spec (pRow := P.length + 2) ⟨hsol, by simp, by simp, by simp, by simp, by simp, by simp, hpre, hok⟩

end Light.Sec3

end
end

section

/-!
# Residues without division

"We reduce the weights modulo a prime p" (proof of Theorem 17).  The language has no division.  The
residue of a number w modulo p is found by greedy subtraction of 2^len p, …, 2p, p, which are kept
in a table.

* bitLen(U) returns the number of binary digits of U, by doubling (`bitLen_spec`).
* dblTable(dst, p, len) writes p, 2p, …, 2^len p to dst (`dblTable_spec`).
* resid(w, dbl, len) returns w mod p, for |w| < 2^len, given the table at dbl (`resid_meets`).  What
  the routine holds after i rounds is `greedyAt p len w i`: it is not negative, below 2^(len+1-i) p,
  and congruent to w (`greedyAt_inv`), so that it ends with the residue (`greedyAt_end`).
* residues(src, dst, m, dbl, len) writes the residues of the m numbers at src to dst, by one call of
  resid for each (`residues_spec`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The number of binary digits -/

namespace BitLen

/-- The local variables of bitLen: the argument U, the number of doublings, and the power of two. -/
abbrev Arg : ℕ := 0
@[inherit_doc Arg] abbrev Len : ℕ := 1
@[inherit_doc Arg] abbrev Pow : ℕ := 2

end BitLen

open BitLen in
/-- bitLen(U). -/
def bitLenBody : Stmt :=
  .set Len (k 0) ;;
  .set Pow (k 1) ;;
  .while (v Pow ≤' v Arg) (
    .set Pow (v Pow +' v Pow) ;;
    .set Len (v Len +' k 1)) ;;
  .set Arg (v Len)

/-- The time of bitLen. -/
def tBitLen (U : ℕ) : ℕ := 14 * bitLen U + 12

/-- **bitLen** returns the least len with U < 2^len and changes no cell.  It forms numbers up to
2U + 1. -/
theorem bitLen_spec {μ : ℕ → ℤ} {U : ℕ} (hU : ((2 * U + 2 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d bitLenBody ⟨frame [U], μ⟩ (tBitLen U) fun σ' =>
      σ'.loc 0 = (bitLen U : ℕ) ∧ σ'.mem = μ := by
  have hlow : ∀ j, j < bitLen U → 2 ^ j ≤ U := fun j hj => Nat.lt_size.1 hj
  have hup : U < 2 ^ bitLen U := Nat.lt_size_self U
  push_cast at hU
  unfold tBitLen
  generalize bitLen U = n at hlow hup
  -- len := 0; pow := 1
  light_set (0 : ℕ)
  light_set (1 : ℕ)
  -- while pow ≤ U: pow := pow + pow; len := len + 1.  Before round j, len = j and pow = 2^j.
  refine Ends.next _ (Ends.whileBlock (fun j σ => σ = ⟨frame [U, j, (2 ^ j : ℕ)], μ⟩) n
    (by simp) ?round ?done le_rfl)
  case round =>
    rintro j _ hj rfl
    have hpow := hlow j hj
    have hjlt : j < 2 ^ j := Nat.lt_two_pow_self
    have hsucc : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
    rw [hsucc]
    generalize 2 ^ j = q at hpow hjlt
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    have hupZ : (U : ℤ) < 2 ^ n := by exact_mod_cast hup
    -- return len
    exact ⟨by light_side, by light_side, Ends.setTo n (by simp)⟩

/-! ## The table of the doubles -/

/-- One more entry of the table. -/
theorem dblList_succ (p len : ℕ) :
    dblList p (len + 1) = dblList p len ++ [((p * 2 ^ (len + 1) : ℕ) : ℤ)] := by
  simp [dblList, List.range_succ]

/-- The table has len + 1 entries. -/
@[simp] theorem length_dblList (p len : ℕ) : (dblList p len).length = len + 1 := by simp [dblList]

/-- Entry j of the table is 2^j p. -/
theorem read_dblList {μ : ℕ → ℤ} {dbl p len j : ℕ} (h : Seg μ dbl (dblList p len)) (hj : j ≤ len) :
    μ (dbl + j) = ((p * 2 ^ j : ℕ) : ℤ) := by
  rw [h j (by simp; omega)]
  simp [dblList]

namespace DblTable

/-- The local variables of dblTable: the arguments dst, p, len; the exponent; the entry. -/
abbrev Dst : ℕ := 0
@[inherit_doc Dst] abbrev Prime : ℕ := 1
@[inherit_doc Dst] abbrev Len : ℕ := 2
@[inherit_doc Dst] abbrev Exp : ℕ := 3
@[inherit_doc Dst] abbrev Entry : ℕ := 4

end DblTable

open DblTable in
/-- dblTable(dst, p, len). -/
def dblTableBody : Stmt :=
  .set Exp (k 0) ;;
  .set Entry (v Prime) ;;
  .store (v Dst) (v Entry) ;;
  .while (v Exp <' v Len) (
    .set Entry (v Entry +' v Entry) ;;
    .set Exp (v Exp +' k 1) ;;
    .store (v Dst +' v Exp) (v Entry))

/-- The time of dblTable. -/
def tDblTable (len : ℕ) : ℕ := 17 * len + 11

/-- The state of dblTable before round j: the entries p, …, 2^j p are written, the last of them is
in a local, and no cell outside the table has changed. -/
def DblInv (μ : ℕ → ℤ) (dst p len j : ℕ) (σ : State) : Prop :=
  ∃ μ', σ = ⟨frame [dst, p, len, j, (p * 2 ^ j : ℕ)], μ'⟩ ∧ Seg μ' dst (dblList p j) ∧
    SameOutside μ μ' dst (len + 1)

/-- **dblTable** writes p, 2p, …, 2^len p and changes nothing else.  It forms numbers up to
2^len p. -/
theorem dblTable_spec {μ : ℕ → ℤ} {dst p len : ℕ} (hw : (lim.space : ℤ) ≤ lim.word)
    (hdst : dst + (len + 1) ≤ lim.space) (hp : ((p * 2 ^ len : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d dblTableBody ⟨frame [dst, p, len], μ⟩ (tDblTable len) fun σ' =>
      Seg σ'.mem dst (dblList p len) ∧ SameOutside μ σ'.mem dst (len + 1) := by
  have hfits : ∀ j ≤ len, ((p * 2 ^ j : ℕ) : ℤ) ≤ lim.word := fun j hj =>
    le_trans (by exact_mod_cast Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by norm_num) hj)) hp
  unfold tDblTable
  -- exp := 0; entry := p; dst[0] := entry
  light_set (0 : ℕ)
  light_set p
  light_store dst p
  -- while exp < len
  refine Ends.whileBlock (DblInv μ dst p len) len ?start ?round ?done
  case start =>
    refine ⟨Function.update μ dst p, by simp, ?_, SameOutside.refl.update ⟨by omega, by omega⟩ _⟩
    simpa [dblList] using (Seg.nil (μ := μ) (a := dst)).snoc p
  case round =>
    rintro j _ hj ⟨μ', rfl, seg, rest⟩
    have hnext := hfits (j + 1) hj
    have hdouble : p * 2 ^ (j + 1) = p * 2 ^ j + p * 2 ^ j := by ring
    have haddr : ((dst : ℤ) + ((j : ℤ) + 1)).toNat = dst + (dblList p j).length := by
      rw [length_dblList]
      omega
    -- entry := entry + entry; exp := exp + 1; dst[exp] := entry
    refine ⟨by light_side, by light_side, ?_, Function.update μ' (dst + (dblList p j).length)
      ((p * 2 ^ (j + 1) : ℕ) : ℤ), ?_, dblList_succ p j ▸ seg.snoc _,
      rest.update ⟨by omega, by rw [length_dblList]; omega⟩ _⟩
    · rw [hdouble] at hnext
      generalize p * 2 ^ j = q at hnext
      light_side
    · rw [hdouble]
      simp [update_frame_setLocal, haddr]
  case done =>
    rintro _ ⟨μ', rfl, seg, rest⟩
    exact ⟨by light_side, by light_side, seg, rest⟩

/-! ## One residue -/

/-- The number that resid holds after i rounds: it starts from w + 2^len p, and round number i
subtracts 2^(len-i) p if that leaves a number that is not negative. -/
def greedyAt (p len : ℕ) (w : ℤ) : ℕ → ℤ
  | 0 => w + ((p * 2 ^ len : ℕ) : ℤ)
  | i + 1 =>
    if ((p * 2 ^ (len - i) : ℕ) : ℤ) ≤ greedyAt p len w i then
      greedyAt p len w i - ((p * 2 ^ (len - i) : ℕ) : ℤ)
    else greedyAt p len w i

/-- A multiple of p is congruent to 0. -/
private theorem mul_pow_modEq_zero (p j : ℕ) : ((p * 2 ^ j : ℕ) : ℤ) ≡ 0 [ZMOD (p : ℤ)] := by
  rw [Int.modEq_zero_iff_dvd, Nat.cast_mul]
  exact Dvd.intro _ rfl

/-- 2^(j+1) p is twice 2^j p. -/
private theorem cast_mul_pow_succ (p j : ℕ) :
    ((p * 2 ^ (j + 1) : ℕ) : ℤ) = 2 * ((p * 2 ^ j : ℕ) : ℤ) := by
  rw [pow_succ]
  push_cast
  ring

/-- After i rounds the number is not negative, below 2^(len+1-i) p, and congruent to w. -/
theorem greedyAt_inv {p len : ℕ} {w : ℤ} (hp : 1 ≤ p) (hw : |w| < 2 ^ len) : ∀ i, i ≤ len + 1 →
    0 ≤ greedyAt p len w i ∧ greedyAt p len w i < ((p * 2 ^ (len + 1 - i) : ℕ) : ℤ) ∧
      greedyAt p len w i ≡ w [ZMOD (p : ℤ)] := by
  intro i
  induction i with
  | zero =>
    intro _
    obtain ⟨hlow, hhigh⟩ := abs_lt.1 hw
    have hle : (2 : ℤ) ^ len ≤ ((p * 2 ^ len : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_left (2 ^ len) hp
    rw [greedyAt, Nat.sub_zero, cast_mul_pow_succ]
    exact ⟨by linarith, by linarith,
      by simpa only [add_zero] using (Int.ModEq.refl w).add (mul_pow_modEq_zero p len)⟩
  | succ i ih =>
    intro hi
    obtain ⟨hlow, hhigh, hmod⟩ := ih (by omega)
    rw [show len + 1 - i = (len - i) + 1 by omega, cast_mul_pow_succ] at hhigh
    rw [show len + 1 - (i + 1) = len - i by omega, greedyAt]
    split_ifs with h
    · exact ⟨by linarith, by linarith,
        by simpa only [sub_zero] using hmod.sub (mul_pow_modEq_zero p (len - i))⟩
    · exact ⟨hlow, by linarith, hmod⟩

/-- Greedy subtraction gives the remainder. -/
theorem greedyAt_end {p len : ℕ} {w : ℤ} (hp : 1 ≤ p) (hw : |w| < 2 ^ len) :
    greedyAt p len w (len + 1) = (resid p w : ℕ) := by
  obtain ⟨hlow, hhigh, hmod⟩ := greedyAt_inv hp hw (len + 1) le_rfl
  rw [Nat.sub_self, pow_zero, mul_one] at hhigh
  rw [resid_cast (by omega), ← Int.emod_eq_of_lt hlow hhigh]
  exact hmod

/-- Every number that resid holds is below 2^(len+1) p. -/
theorem greedyAt_lt {p len : ℕ} {w : ℤ} (hp : 1 ≤ p) (hw : |w| < 2 ^ len) {i : ℕ}
    (hi : i ≤ len + 1) : greedyAt p len w i < ((p * 2 ^ (len + 1) : ℕ) : ℤ) := by
  obtain ⟨-, hhigh, -⟩ := greedyAt_inv hp hw i hi
  exact hhigh.trans_le (by
    exact_mod_cast Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by norm_num) (by omega)))

namespace Resid

/-- The local variables of resid: the arguments w, dbl, len; one more than the next exponent; the
number that is reduced. -/
abbrev Arg : ℕ := 0
@[inherit_doc Arg] abbrev Dbl : ℕ := 1
@[inherit_doc Arg] abbrev Len : ℕ := 2
@[inherit_doc Arg] abbrev Exp : ℕ := 3
@[inherit_doc Arg] abbrev Num : ℕ := 4

end Resid

open Resid in
/-- resid(w, dbl, len). -/
def residBody : Stmt :=
  .set Num (v Arg +' M (v Dbl +' v Len)) ;;
  .set Exp (v Len +' k 1) ;;
  .while (k 0 <' v Exp) (
    .set Exp (v Exp -' k 1) ;;
    .ite (M (v Dbl +' v Exp) ≤' v Num) (.set Num (v Num -' M (v Dbl +' v Exp))) .skip) ;;
  .set Arg (v Num)

/-- The time of resid. -/
def tResid (len : ℕ) : ℕ := 24 * len + 41

/-- **resid** returns w mod p and changes no cell.  It forms numbers up to 2^(len+1) p. -/
theorem resid_meets {μ : ℕ → ℤ} {pResid dbl p len : ℕ} {w : ℤ} (hP : P[pResid]? = some residBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (hp : 1 ≤ p) (hseg : Seg μ dbl (dblList p len))
    (hlt : |w| < 2 ^ len) (hdbl : dbl + (len + 1) ≤ lim.space)
    (hword : ((p * 2 ^ (len + 1) : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P pResid d [w, dbl, len] μ (tResid len) fun r μ' => r = (resid p w : ℕ) ∧ μ' = μ := by
  refine .of_body hP ?_
  have hlow := fun i hi => (greedyAt_inv hp hlt i hi).1
  have hhigh := fun i (hi : i ≤ len + 1) => greedyAt_lt hp hlt hi
  unfold tResid
  -- num := w + dbl[len]; exp := len + 1
  have hlow0 := hlow 0 (by omega)
  have hhigh0 := hhigh 0 (by omega)
  have hfirst : w + μ (dbl + len) = greedyAt p len w 0 := by rw [read_dblList hseg le_rfl, greedyAt]
  light_set (greedyAt p len w 0) using hfirst
  light_set (len + 1 : ℕ)
  -- while 0 < exp.  Before round i, exp = len + 1 - i and num = greedyAt p len w i.
  refine Ends.next _ (Ends.whileBlock
    (fun i σ => σ = ⟨frame [w, dbl, len, (len + 1 - i : ℕ), greedyAt p len w i], μ⟩) (len + 1)
    (by simp) ?round ?done le_rfl) (by simp; omega)
  case round =>
    rintro i _ hi rfl
    have hlowi := hlow i hi.le
    have hhighi := hhigh i hi.le
    have hread := read_dblList hseg (show len - i ≤ len by omega)
    have hexp : ((len + 1 - i : ℕ) : ℤ) - 1 = (len - i : ℕ) := by omega
    have hnext : len + 1 - (i + 1) = len - i := by omega
    have hpos : (0 : ℤ) ≤ ((p * 2 ^ (len - i) : ℕ) : ℤ) := Int.natCast_nonneg _
    rw [hnext, greedyAt]
    generalize greedyAt p len w i = g at hlowi hhighi
    generalize ((p * 2 ^ (len - i) : ℕ) : ℤ) = q at hread hpos
    -- exp := exp - 1; if dbl[exp] ≤ num then num := num - dbl[exp]
    refine ⟨by light_side, by light_side, ?_, ?_⟩
    · simp [Limits.Addr, abs_le, hexp, hread]
      omega
    · by_cases hle : q ≤ g <;> simp [update_frame_setLocal, hexp, hread, hle]
  case done =>
    rintro _ rfl
    -- return num
    exact ⟨by light_side, by light_side,
      Ends.setTo (greedyAt p len w (len + 1)) (by simp [greedyAt_end hp hlt])
      (hT := by simp; omega)⟩

/-! ## The residues of a list -/

namespace Residues

/-- The local variables of residues: the arguments src, dst, m, dbl, len; the counter; the
residue. -/
abbrev Src : ℕ := 0
@[inherit_doc Src] abbrev Dst : ℕ := 1
@[inherit_doc Src] abbrev Num : ℕ := 2
@[inherit_doc Src] abbrev Dbl : ℕ := 3
@[inherit_doc Src] abbrev Len : ℕ := 4
@[inherit_doc Src] abbrev Idx : ℕ := 5
@[inherit_doc Src] abbrev Res : ℕ := 6

end Residues

open Residues in
/-- residues(src, dst, m, dbl, len).  The parameter pResid is the number of the procedure resid in
the program. -/
def residuesBody (pResid : ℕ) : Stmt :=
  .for Idx (v Num) (
    .call pResid [M (v Src +' v Idx), v Dbl, v Len] Res ;;
    .store (v Dst +' v Idx) (v Res))

/-- The time of residues. -/
def tResidues (m len : ℕ) : ℕ := m * (tResid len + 21) + 6

/-- What residues assumes: the table of the doubles of p stands at dbl, and the list l of m numbers
of absolute value at most U < 2^len at src; the m cells at dst lie in the memory and meet
neither. -/
structure ResiduesPre (lim : Limits) (μ : ℕ → ℤ) (src dst m dbl p len U : ℕ) (l : List ℤ) :
    Prop where
  hw : (lim.space : ℤ) ≤ lim.word
  prime : 1 ≤ p
  segDbl : Seg μ dbl (dblList p len)
  segSrc : Seg μ src l
  length : l.length = m
  le : AbsLe l U
  lt : U < 2 ^ len
  spaceDbl : dbl + (len + 1) ≤ lim.space
  spaceSrc : src + m ≤ lim.space
  spaceDst : dst + m ≤ lim.space
  count : m < lim.space
  apartSrc : Apart dst m src m
  apartDbl : Apart dst m dbl (len + 1)
  word : ((p * 2 ^ (len + 1) : ℕ) : ℤ) ≤ lim.word

/-- The state of residues before round i: the first i residues are written, and no cell outside dst
has changed. -/
def ResiduesInv (μ : ℕ → ℤ) (src dst m dbl p len : ℕ) (l : List ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [src, dst, m, dbl, len, i, r], μ'⟩ ∧
    SegN μ' dst (residList p (l.take i)) ∧ SameOutside μ μ' dst m

/-- One more residue. -/
theorem residList_take_succ (p : ℕ) {l : List ℤ} {i : ℕ} (hi : i < l.length) :
    residList p (l.take (i + 1)) = residList p (l.take i) ++ [resid p l[i]] := by
  rw [residList, residList, List.take_add_one, List.getElem?_eq_getElem hi, List.map_append]
  rfl

open Residues in
/-- **residues** writes the residues of a list and changes nothing else. -/
theorem residues_spec {μ : ℕ → ℤ} {pResid src dst m dbl p len U : ℕ} {l : List ℤ}
    (hP : P[pResid]? = some residBody) (hd : d < lim.depth)
    (pre : ResiduesPre lim μ src dst m dbl p len U l) :
    Ends lim P d (residuesBody pResid) ⟨frame [src, dst, m, dbl, len], μ⟩ (tResidues m len)
      fun σ' => SegN σ'.mem dst (residList p l) ∧ SameOutside μ σ'.mem dst m := by
  obtain ⟨hw, hp, segDbl, segSrc, rfl, hle, hlt, spaceDbl, spaceSrc, spaceDst, hm, apartSrc,
    apartDbl, hword⟩ := pre
  have hltZ : (U : ℤ) < 2 ^ len := by exact_mod_cast hlt
  unfold tResidues
  -- for i < m
  refine Ends.for (ResiduesInv μ src dst l.length dbl p len l) l.length (tResid len + 13)
    ?start ?round ?done ?bound
  case start =>
    exact ⟨0, μ, congrArg (fun loc => (⟨loc, μ⟩ : State))
      ((update_frame_setLocal _ _ _).trans (frame_append_zeros _ 1).symm), Seg.nil, .refl⟩
  case bound =>
    rintro i _ - - ⟨r, μ', rfl, -, -⟩
    simp
  case round =>
    rintro i _ hi - ⟨r, μ', rfl, seg, rest⟩
    have hread : μ' (src + i) = l[i] := (rest _ (by omega)).trans (segSrc.get hi)
    have hlen : (residList p (l.take i)).length = i := by simp [residList]; omega
    -- res := resid(src[i], dbl, len)
    light_call (resid_meets (w := l[i]) hP hw hp
      (segDbl.keep (by light_keep [length_dblList]))
      ((hle.getElem hi).trans_lt hltZ) spaceDbl hword) using hread with _ μ₁ ⟨rfl, rfl⟩
    -- dst[i] := res
    light_store (dst + i) (resid p l[i] : ℕ)
    refine ⟨by simp, resid p l[i],
      Function.update μ₁ (dst + i) (resid p l[i] : ℕ), by simp [update_frame_setLocal], ?_,
      rest.update ⟨by omega, by omega⟩ _⟩
    have hsnoc := seg.snoc (resid p l[i])
    rwa [hlen, ← residList_take_succ p hi] at hsnoc
  case done =>
    rintro _ - ⟨r, μ', rfl, seg, rest⟩
    exact ⟨by simpa using seg, rest⟩

end Light.Sec3

end
end

section

/-!
# The count for one prime (proof of Theorem 17, "Hashing modulo a prime")

"For every prime p in the range we count the triples with S(a,b,c) ≡ 0 (mod p)", where S(a,b,c) =
w(a,b) + w(b,c) + w(a,c) is the weight of the triangle.  "Let P[a,c] := x^{w(a,c) mod p} and Q[c,b]
:= x^{w(b,c) mod p} be matrices over the ring ℤ[x]/(x^p - 1) […]; then F(p) + Z₀ is the sum over the
pairs (a,b) ∈ A × B of the coefficient of x^{-w(a,b) mod p} in (PQ)[a,b]."  Here F(p) is the number
of triples with S(a,b,c) ≠ 0 and p ∣ S(a,b,c), and Z₀ the number of triples with S(a,b,c) = 0.

countPrime(n, ab, bc, ac, p, len, K, N2, w) computes this count for one prime, in a work area at w.
Two letters of the quotation mean something else in the code.  There w is the address of the work
area, and the weights are the three lists ab, bc and ac.  And `P` is the program, while the matrices
P and Q occur only as the lists `matPList` and `matQList`.

The routine has three parts.

* The addresses of the parts of the work area (`cpAddr_spec`); they lie one behind the other
  (`cp_places`).
* Six tables: the doubles of p, the residues of the three lists of weights, the places of the
  Z-order, and the sizes 4^i p of the matrices of Strassen's recursion, which szTable(dst, p, J)
  writes (`szTable_spec`, `cpTables_spec`, `CpTabs`).
* The matrices P and Q in Z-order, their product by Strassen's algorithm, and the sum of the
  coefficients (`cpProduct_spec`).

`countPrime_spec` puts the three parts together.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The program -/

/-- The numbers of the procedures that countPrime calls. -/
structure CpNums : Type where
  pDbl : ℕ
  pResid : ℕ
  pResidues : ℕ
  pSpread : ℕ
  pSz : ℕ
  pBuild : ℕ
  pCount : ℕ
  str : StrNums

/-- The program holds the procedures that countPrime calls. -/
structure CpCtx (P : Program) (ν : CpNums) : Prop where
  hDbl : P[ν.pDbl]? = some dblTableBody
  hResid : P[ν.pResid]? = some residBody
  hResidues : P[ν.pResidues]? = some (residuesBody ν.pResid)
  hSpread : P[ν.pSpread]? = some spreadTableBody
  hSz : P[ν.pSz]? = some szTableBody
  hBuild : P[ν.pBuild]? = some buildZBody
  hCount : P[ν.pCount]? = some countZeroBody
  str : StrProg P ν.str

namespace CountPrime

/-- The local variables of countPrime.  The arguments n, ab, bc, ac, p, len, K, N2, w: N2 = 2^K is
the number of rows and columns of the padded matrices, and w, the address of the work area, is also
the address of the table of doubles.  Then n²; the addresses of the residues of the lists ab, bc and
ac, of the table of places and of the table of sizes; the size 4^K p of a matrix; the addresses
of P, Q, PQ and of the scratch space of Strassen's algorithm; a local that takes the results of the
calls, except the last one, whose result (the count) goes to local 0 and is returned. -/
abbrev Num : ℕ := 0
@[inherit_doc Num] abbrev ListAB : ℕ := 1
@[inherit_doc Num] abbrev ListBC : ℕ := 2
@[inherit_doc Num] abbrev ListAC : ℕ := 3
@[inherit_doc Num] abbrev Prime : ℕ := 4
@[inherit_doc Num] abbrev Len : ℕ := 5
@[inherit_doc Num] abbrev Level : ℕ := 6
@[inherit_doc Num] abbrev Rows : ℕ := 7
@[inherit_doc Num] abbrev Work : ℕ := 8
@[inherit_doc Num] abbrev Square : ℕ := 9
@[inherit_doc Num] abbrev ResAB : ℕ := 10
@[inherit_doc Num] abbrev ResBC : ℕ := 11
@[inherit_doc Num] abbrev ResAC : ℕ := 12
@[inherit_doc Num] abbrev Places : ℕ := 13
@[inherit_doc Num] abbrev Sizes : ℕ := 14
@[inherit_doc Num] abbrev Size : ℕ := 15
@[inherit_doc Num] abbrev MatP : ℕ := 16
@[inherit_doc Num] abbrev MatQ : ℕ := 17
@[inherit_doc Num] abbrev MatR : ℕ := 18
@[inherit_doc Num] abbrev Scr : ℕ := 19
@[inherit_doc Num] abbrev Res : ℕ := 20

end CountPrime

open CountPrime in
/-- The first part of countPrime: the addresses of the parts of the work area. -/
def cpAddr : Stmt :=
  .set Square (v Num *' v Num) ;;
  .set ResAB (v Work +' v Len +' k 1) ;;
  .set ResBC (v ResAB +' v Square) ;;
  .set ResAC (v ResBC +' v Square) ;;
  .set Places (v ResAC +' v Square) ;;
  .set Sizes (v Places +' v Rows) ;;
  .set Size (v Rows *' v Rows *' v Prime) ;;
  .set MatP (v Sizes +' v Level +' k 1) ;;
  .set MatQ (v MatP +' v Size) ;;
  .set MatR (v MatQ +' v Size) ;;
  .set Scr (v MatR +' v Size)

open CountPrime in
/-- The second part: the table of doubles, the residues of the three lists, the table of places, the
table of sizes. -/
def cpTables (ν : CpNums) : Stmt :=
  .call ν.pDbl [v Work, v Prime, v Len] Res ;;
  .call ν.pResidues [v ListAB, v ResAB, v Square, v Work, v Len] Res ;;
  .call ν.pResidues [v ListBC, v ResBC, v Square, v Work, v Len] Res ;;
  .call ν.pResidues [v ListAC, v ResAC, v Square, v Work, v Len] Res ;;
  .call ν.pSpread [v Places, v Rows] Res ;;
  .call ν.pSz [v Sizes, v Prime, v Level] Res

open CountPrime in
/-- The third part: the matrices P and Q, their product, the count. -/
def cpProduct (ν : CpNums) : Stmt :=
  .call ν.pBuild [v MatP, v ResAC, v Places, v Num, v Rows, v Prime, k 2, k 1] Res ;;
  .call ν.pBuild [v MatQ, v ResBC, v Places, v Num, v Rows, v Prime, k 1, k 2] Res ;;
  .call ν.str.pStr [v MatR, v MatP, v MatQ, v Level, v Sizes, v Prime, v Scr] Res ;;
  .call ν.pCount [v MatR, v ResAB, v Places, v Num, v Prime] Num

/-- countPrime(n, ab, bc, ac, p, len, K, N2, w). -/
def countPrimeBody (ν : CpNums) : Stmt := cpAddr ;; cpTables ν ;; cpProduct ν

/-- The number of cells of the work area of countPrime.  (The last summand is not written; it is
room that Strassen's algorithm asks for.) -/
def countCells (n p len K : ℕ) : ℕ :=
  (len + 1) + 3 * (n * n) + 2 ^ K + (K + 1) + 3 * (4 ^ K * p) + strScr p K + (8 * (4 ^ K * p) + 1)

/-- An upper bound on the number of steps of countPrime. -/
def countTime (n p len K : ℕ) : ℕ :=
  tDblTable len + 3 * tResidues (n * n) len + (30 * 2 ^ K + 17) + tSzTable K +
    2 * buildZTime n (2 ^ K) p + strSteps p K + countZeroTime n + 150

/-! ## The layout of the work area -/

/-- The address of the residues of the list ab. -/
def cpRab (w len : ℕ) : ℕ := w + (len + 1)

/-- The address of the residues of the list bc. -/
def cpRbc (w len n : ℕ) : ℕ := cpRab w len + n * n

/-- The address of the residues of the list ac. -/
def cpRac (w len n : ℕ) : ℕ := cpRbc w len n + n * n

/-- The address of the table of places. -/
def cpMort (w len n : ℕ) : ℕ := cpRac w len n + n * n

/-- The address of the table of sizes. -/
def cpSzt (w len n K : ℕ) : ℕ := cpMort w len n + 2 ^ K

/-- The address of the matrix P. -/
def cpPm (w len n K : ℕ) : ℕ := cpSzt w len n K + (K + 1)

/-- The address of the matrix Q. -/
def cpQm (w len n K p : ℕ) : ℕ := cpPm w len n K + 4 ^ K * p

/-- The address of the product. -/
def cpRm (w len n K p : ℕ) : ℕ := cpQm w len n K p + 4 ^ K * p

/-- The address of the scratch space of Strassen's algorithm. -/
def cpScr (w len n K p : ℕ) : ℕ := cpRm w len n K p + 4 ^ K * p

/-- The parts of the work area lie one behind the other; as one fact. -/
theorem cp_places (w len n K p : ℕ) :
    cpRab w len = w + (len + 1) ∧ cpRbc w len n = cpRab w len + n * n ∧
      cpRac w len n = cpRbc w len n + n * n ∧ cpMort w len n = cpRac w len n + n * n ∧
      cpSzt w len n K = cpMort w len n + 2 ^ K ∧ cpPm w len n K = cpSzt w len n K + (K + 1) ∧
      cpQm w len n K p = cpPm w len n K + 4 ^ K * p ∧
      cpRm w len n K p = cpQm w len n K p + 4 ^ K * p ∧
      cpScr w len n K p = cpRm w len n K p + 4 ^ K * p ∧
      w + countCells n p len K = cpScr w len n K p + strScr p K + (8 * (4 ^ K * p) + 1) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp only [cpScr, cpRm, cpQm, cpPm, cpSzt, cpMort, cpRac, cpRbc, cpRab, countCells]
  omega

/-- The local variables of countPrime after its first part. -/
@[simp] def cpFrame (n ab bc ac p len K w : ℕ) : List ℤ :=
  [n, ab, bc, ac, p, len, K, (2 ^ K : ℕ), w, (n * n : ℕ), cpRab w len, cpRbc w len n,
    cpRac w len n, cpMort w len n, cpSzt w len n K, (4 ^ K * p : ℕ), cpPm w len n K,
    cpQm w len n K p, cpRm w len n K p, cpScr w len n K p]

/-- **The first part of countPrime**, in 50 steps. -/
theorem cpAddr_spec {μ : ℕ → ℤ} {n ab bc ac p len K w : ℕ} (hw : (lim.space : ℤ) ≤ lim.word)
    (hp : 1 ≤ p) (hcells : w + countCells n p len K ≤ lim.space) :
    Ends lim P d cpAddr ⟨frame [n, ab, bc, ac, p, len, K, (2 ^ K : ℕ), w], μ⟩ 50 fun σ' =>
      σ' = ⟨frame (cpFrame n ab bc ac p len K w), μ⟩ := by
  have hplaces := cp_places w len n K p
  have hsq : ((2 ^ K : ℕ) : ℤ) * ((2 ^ K : ℕ) : ℤ) = ((4 ^ K : ℕ) : ℤ) := by
    rw [← Nat.cast_mul, ← mul_pow]
    norm_num
  have hsize : ((4 ^ K : ℕ) : ℤ) * p = ((4 ^ K * p : ℕ) : ℤ) := by push_cast; ring
  have hle : 4 ^ K ≤ 4 ^ K * p := Nat.le_mul_of_pos_right _ hp
  rw [cpFrame]
  generalize 4 ^ K * p = size at *
  generalize 4 ^ K = F at *
  generalize 2 ^ K = N2 at *
  refine Ends.setToThen (n * n : ℕ) <| Ends.setToThen (cpRab w len) <|
    Ends.setToThen (cpRbc w len n) <| Ends.setToThen (cpRac w len n) <|
    Ends.setToThen (cpMort w len n) <| Ends.setToThen (cpSzt w len n K) <|
    Ends.setToThen size (he := by light_side [hsq, hsize]) <|
    Ends.setToThen (cpPm w len n K) <| Ends.setToThen (cpQm w len n K p) <|
    Ends.setToThen (cpRm w len n K p) <| Ends.setTo (cpScr w len n K p) rfl

/-! ## What countPrime assumes -/

/-- What countPrime needs: the three lists of n² weights of absolute value at most U < 2^len lie
below the work area, the work area lies in the memory, and the numbers that are formed fit in a
word. -/
structure CountPrimePre (lim : Limits) (d : ℕ) (μ : ℕ → ℤ) (x : TriInst) (p len K w : ℕ) :
    Prop where
  space_le : (lim.space : ℤ) ≤ lim.word
  inst : x.Pre μ w
  p_pos : 1 ≤ p
  hK : K = Nat.clog 2 x.n
  hU : x.U < 2 ^ len
  cells : w + countCells x.n p len K ≤ lim.space
  wordDbl : ((p * 2 ^ (len + 1) : ℕ) : ℤ) ≤ lim.word
  wordStr : ((4 * (16 ^ K * p) : ℕ) : ℤ) ≤ lim.word
  wordSum : ((x.n * x.n * (16 ^ K * p) : ℕ) : ℤ) ≤ lim.word
  depth : d + 2 * K + 2 ≤ lim.depth

/-- A list of residues is as long as the list of numbers. -/
@[simp] theorem length_residList (p : ℕ) (l : List ℤ) : (residList p l).length = l.length := by
  simp [residList]

/-- Residues modulo p are below p. -/
theorem lt_of_mem_residList {p : ℕ} (hp : 1 ≤ p) {l : List ℤ} {x : ℕ} (hx : x ∈ residList p l) :
    x < p := by
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hx
  exact resid_lt (by omega) w

section Premise

variable {μ : ℕ → ℤ} {x : TriInst} {p len K w : ℕ}

/-- The constant 4 fits in a word. -/
theorem CountPrimePre.four_le_word (pre : CountPrimePre lim d μ x p len K w) :
    (4 : ℤ) ≤ lim.word := by
  refine le_trans ?_ pre.wordStr
  have : 1 ≤ 16 ^ K * p := Nat.mul_pos (by positivity) pre.p_pos
  exact_mod_cast (by omega : 4 ≤ 4 * (16 ^ K * p))

/-- The size of a matrix fits in a word. -/
theorem CountPrimePre.size_le_word (pre : CountPrimePre lim d μ x p len K w) :
    ((4 ^ K * p : ℕ) : ℤ) ≤ lim.word := by
  have hle : 4 ^ K * p ≤ 16 ^ K * p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) K)
  exact le_trans (by exact_mod_cast (by omega : 4 ^ K * p ≤ 4 * (16 ^ K * p))) pre.wordStr

/-- The number of entries of a matrix fits in a word. -/
theorem CountPrimePre.sq_le_word (pre : CountPrimePre lim d μ x p len K w) :
    ((2 ^ K * 2 ^ K : ℕ) : ℤ) ≤ lim.word := by
  rw [show 2 ^ K * 2 ^ K = 4 ^ K by rw [← mul_pow]; norm_num]
  exact le_trans (by exact_mod_cast Nat.le_mul_of_pos_right _ pre.p_pos) pre.size_le_word

/-- The entries of the table of doubles fit in a word. -/
theorem CountPrimePre.dbl_le_word (pre : CountPrimePre lim d μ x p len K w) :
    ((p * 2 ^ len : ℕ) : ℤ) ≤ lim.word := by
  refine le_trans ?_ pre.wordDbl
  exact_mod_cast Nat.mul_le_mul_left p (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ len))

end Premise

/-! ## The procedures that countPrime calls -/

section meets

variable {μ : ℕ → ℤ}

/-- **dblTable** as a procedure. -/
theorem dblTable_meets {q dst p len : ℕ} (hP : P[q]? = some dblTableBody)
    (hw : (lim.space : ℤ) ≤ lim.word) (hdst : dst + (len + 1) ≤ lim.space)
    (hp : ((p * 2 ^ len : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P q d [dst, p, len] μ (tDblTable len) fun _ μ' =>
      Seg μ' dst (dblList p len) ∧ SameOutside μ μ' dst (len + 1) :=
  Meets.of_body hP (dblTable_spec hw hdst hp)

/-- **residues** as a procedure. -/
theorem residues_meets {q pResid src dst m dbl p len U : ℕ} {l : List ℤ}
    (hP : P[q]? = some (residuesBody pResid)) (hR : P[pResid]? = some residBody)
    (hd : d < lim.depth) (pre : ResiduesPre lim μ src dst m dbl p len U l) :
    Meets lim P q d [src, dst, m, dbl, len] μ (tResidues m len) fun _ μ' =>
      SegN μ' dst (residList p l) ∧ SameOutside μ μ' dst m :=
  Meets.of_body hP (residues_spec hR hd pre)

end meets

/-! ## The tables -/

/-- The tables of countPrime are in their places. -/
structure CpTabs (μ : ℕ → ℤ) (x : TriInst) (p len K w : ℕ) : Prop where
  dbl : Seg μ w (dblList p len)
  rab : SegN μ (cpRab w len) (residList p x.AB)
  rbc : SegN μ (cpRbc w len x.n) (residList p x.BC)
  rac : SegN μ (cpRac w len x.n) (residList p x.AC)
  mort : Seg μ (cpMort w len x.n) (spreadList (2 ^ K))
  szt : Seg μ (cpSzt w len x.n K) (szList p K)

section parts

variable {ν : CpNums} {μ₀ μ μ' : ℕ → ℤ} {x : TriInst} {p len K w : ℕ}

/-- The tables stay in their places when only cells behind them change. -/
theorem CpTabs.keep (tabs : CpTabs μ x p len K w) (pre : CountPrimePre lim d μ₀ x p len K w)
    (hs : Kept μ μ' (cpPm w len x.n K) := by light_keep) : CpTabs μ' x p len K w := by
  have hplaces := cp_places w len x.n K p
  have hrows := Nat.one_le_two_pow (n := K)
  have lenM := length_spreadList (2 ^ K)
  light_facts pre.inst
  exact ⟨tabs.dbl.keep, tabs.rab.keep, tabs.rbc.keep, tabs.rac.keep, tabs.mort.keep,
    tabs.szt.keep⟩

/-- What a call of residues from countPrime assumes: the list l of weights at src lies below the
work area, the table of doubles is written, and the residues go to dst, behind that table. -/
theorem CountPrimePre.residuesPre (pre : CountPrimePre lim d μ₀ x p len K w)
    {src dst : ℕ} {l : List ℤ} (segDbl : Seg μ w (dblList p len)) (segSrc : Seg μ src l)
    (hlen : l.length = x.n * x.n) (hle : AbsLe l x.U) (hsrc : src + x.n * x.n ≤ w)
    (hdst : w + (len + 1) ≤ dst) (hend : dst + x.n * x.n ≤ lim.space) :
    ResiduesPre lim μ src dst (x.n * x.n) w p len x.U l := by
  have cells := pre.cells
  exact ⟨pre.space_le, pre.p_pos, segDbl, segSrc, hlen, hle, pre.hU, by omega, by omega, hend,
    by omega, Or.inr (by omega), Or.inr (by omega), pre.wordDbl⟩

open CountPrime in
/-- **The second part of countPrime** writes the six tables. -/
theorem cpTables_spec (ctx : CpCtx P ν) (pre : CountPrimePre lim d μ x p len K w) :
    Ends lim P d (cpTables ν) ⟨frame (cpFrame x.n x.ab x.bc x.ac p len K w), μ⟩
      (tDblTable len + 3 * tResidues (x.n * x.n) len + (30 * 2 ^ K + 17) + tSzTable K + 35)
      fun σ' => ∃ (r : ℤ) (μ' : ℕ → ℤ),
        σ' = ⟨frame (cpFrame x.n x.ab x.bc x.ac p len K w ++ [r]), μ'⟩ ∧
          CpTabs μ' x p len K w ∧ SameOutside μ μ' w (countCells x.n p len K) := by
  have hplaces := cp_places w len x.n K p
  have hrows := Nat.one_le_two_pow (n := K)
  have lenM := length_spreadList (2 ^ K)
  have cells := pre.cells
  have depth := pre.depth
  light_facts pre.inst
  -- the table of doubles
  light_call (dblTable_meets (dst := w) ctx.hDbl pre.space_le (by omega) pre.dbl_le_word)
    with _ μ₁ ⟨dbl₁, rest₁⟩
  -- the residues of the list ab
  light_call (residues_meets ctx.hResidues ctx.hResid (by omega)
    (pre.residuesPre (dst := cpRab w len) dbl₁ pre.inst.segAB.keep pre.inst.lenAB pre.inst.leAB
      pre.inst.belowAB (by omega) (by omega))) with _ μ₂ ⟨rab₂, rest₂⟩
  -- the residues of the list bc
  light_call (residues_meets ctx.hResidues ctx.hResid (by omega)
    (pre.residuesPre (dst := cpRbc w len x.n) dbl₁.keep pre.inst.segBC.keep pre.inst.lenBC
      pre.inst.leBC pre.inst.belowBC (by omega) (by omega))) with _ μ₃ ⟨rbc₃, rest₃⟩
  -- the residues of the list ac
  light_call (residues_meets ctx.hResidues ctx.hResid (by omega)
    (pre.residuesPre (dst := cpRac w len x.n) dbl₁.keep pre.inst.segAC.keep pre.inst.lenAC
      pre.inst.leAC pre.inst.belowAC (by omega) (by omega))) with _ μ₄ ⟨rac₄, rest₄⟩
  -- the table of places
  light_call (spreadTable_meets (dst := cpMort w len x.n) ctx.hSpread pre.space_le
    pre.four_le_word pre.sq_le_word (by omega)) with _ μ₅ ⟨mort₅, rest₅⟩
  -- the table of sizes
  light_call (szTable_meets (dst := cpSzt w len x.n K) ctx.hSz pre.space_le pre.four_le_word
    (by omega) pre.size_le_word) with r μ₆ ⟨szt₆, rest₆⟩
  -- Each call has written behind the tables that were there.
  exact ⟨r, μ₆, rfl, ⟨dbl₁.keep, rab₂.keep, rbc₃.keep, rac₄.keep, mort₅.keep, szt₆⟩,
    by light_keep⟩

/-! ## The product and the count -/

/-- What a call of buildZ from countPrime assumes: the residues R stand at r, one of the three lists
of residues, and the matrix goes to dst, behind the tables. -/
theorem CountPrimePre.buildZPre (pre : CountPrimePre lim d μ₀ x p len K w)
    (tabs : CpTabs μ x p len K w) {dst r : ℕ} {l : List ℤ} (segR : SegN μ r (residList p l))
    (hlen : l.length = x.n * x.n) (hr : r + x.n * x.n ≤ cpMort w len x.n)
    (hdst : cpPm w len x.n K ≤ dst) (hend : dst + 4 ^ K * p ≤ cpScr w len x.n K p) :
    BuildZPre lim μ dst r (cpMort w len x.n) x.n K p (residList p l) := by
  have hplaces := cp_places w len x.n K p
  have hrows := Nat.one_le_two_pow (n := K)
  have cells := pre.cells
  exact
    { space_le := pre.space_le
      res :=
        { len := by simp [hlen], seg := segR, lt := fun _ h => lt_of_mem_residList pre.p_pos h }
      table := { len := length_spreadList _, seg := tabs.mort }
      n_le := pre.hK ▸ Nat.le_pow_clog (by norm_num) x.n, p_pos := pre.p_pos, dst_le := by omega
      apartR := Or.inr (by omega), apartM := Or.inr (by omega) }

open CountPrime in
/-- **The third part of countPrime** returns the count. -/
theorem cpProduct_spec (ctx : CpCtx P ν) (pre : CountPrimePre lim d μ₀ x p len K w)
    (tabs : CpTabs μ x p len K w) (r : ℤ) :
    Ends lim P d (cpProduct ν) ⟨frame (cpFrame x.n x.ab x.bc x.ac p len K w ++ [r]), μ⟩
      (2 * buildZTime x.n (2 ^ K) p + strSteps p K + countZeroTime x.n + 36) fun σ' =>
        σ'.loc 0 = countOf x.n p x.AB x.BC x.AC ∧
          SameOutside μ σ'.mem w (countCells x.n p len K) := by
  have hplaces := cp_places w len x.n K p
  have hrows := Nat.one_le_two_pow (n := K)
  have h4 := pre.four_le_word
  have hw := pre.space_le
  have cells := pre.cells
  have depth := pre.depth
  have lenP := length_matPList x.n p K (residList p x.AC)
  -- the matrix P
  light_call (buildZ_P_meets ctx.hBuild (pre.buildZPre tabs (dst := cpPm w len x.n K) tabs.rac
    pre.inst.lenAC (by omega) le_rfl (by omega))) with _ μ₁ ⟨segP, rest₁⟩
  have tabs₁ : CpTabs μ₁ x p len K w := tabs.keep pre
  -- the matrix Q
  light_call (buildZ_Q_meets ctx.hBuild (pre.buildZPre tabs₁ (dst := cpQm w len x.n K p) tabs₁.rbc
    pre.inst.lenBC (by omega) (by omega) (by omega))) with _ μ₂ ⟨segQ, rest₂⟩
  have tabs₂ : CpTabs μ₂ x p len K w := tabs₁.keep pre
  -- the product
  light_call (strassen_spec ctx.str pre.space_le K
    { dst := cpRm w len x.n K p, a := cpPm w len x.n K, b := cpQm w len x.n K p
      szt := cpSzt w len x.n K, p := p, scr := cpScr w len x.n K p, len := 4 ^ K * p, J := K
      A := matPList x.n p K (residList p x.AC), B := matQList x.n p K (residList p x.BC)
      α := 1, β := 1 } μ₂
    { size := rfl, prime := pre.p_pos
      opA := { len := lenP, bound := absLe_matPList _ _ _ _, seg := segP.keep }
      opB := { len := length_matQList _ _ _ _, bound := absLe_matQList _ _ _ _, seg := segQ }
      table := { len := length_szList _ _, seg := tabs₂.szt }
      word := by rw [strassenBound_one_one]; exact_mod_cast pre.wordStr } _ (by omega))
    with _ μ₃ ⟨segR, rest₃⟩
  dsimp only at segR rest₃
  have tabs₃ : CpTabs μ₃ x p len K w := tabs₂.keep pre
  -- the count
  light_call (countZero_meets ctx.hCount (V := strassenBound p K 1 1)
    { space_le := pre.space_le
      mat :=
        { len := length_strassenList p K _ _ lenP (length_matQList _ _ _ _), seg := segR
          bound := absLe_strassenList p K _ _ 1 1 (absLe_matPList _ _ _ _) (absLe_matQList _ _ _ _)
            (by norm_num) (by norm_num) }
      res :=
        { len := by simp [pre.inst.lenAB], seg := tabs₃.rab
          lt := fun _ h => lt_of_mem_residList pre.p_pos h }
      table := { len := length_spreadList _, seg := tabs₃.mort }
      n_le := pre.hK ▸ Nat.le_pow_clog (by norm_num) x.n, rm_lt := by omega
      sum_le := by rw [strassenBound_one_one]; exact_mod_cast pre.wordSum })
    with _ μ₄ ⟨rfl, rfl⟩
  exact ⟨by simp [countOf, pre.hK], by light_keep⟩

/-- **countPrime** returns the count of the proof of Theorem 17 for the prime p, and changes only
cells of its work area. -/
theorem countPrime_spec (ctx : CpCtx P ν) (pre : CountPrimePre lim d μ x p len K w) :
    Ends lim P d (countPrimeBody ν) ⟨frame [x.n, x.ab, x.bc, x.ac, p, len, K, (2 ^ K : ℕ), w], μ⟩
      (countTime x.n p len K) fun σ' =>
        σ'.loc 0 = countOf x.n p x.AB x.BC x.AC ∧
          SameOutside μ σ'.mem w (countCells x.n p len K) := by
  unfold countTime
  -- the addresses
  light_piece (cpAddr_spec pre.space_le pre.p_pos pre.cells) with _ rfl
  -- the tables
  light_piece (cpTables_spec ctx pre) with _ ⟨r, μ₁, rfl, tabs, rest₁⟩
  -- the product and the count
  light_piece (cpProduct_spec ctx pre tabs r) with σ' ⟨hcount, rest₂⟩
  exact ⟨hcount, rest₁.trans rest₂⟩

/-- **countPrime** as a procedure. -/
theorem countPrime_meets {q : ℕ} (hP : P[q]? = some (countPrimeBody ν)) (ctx : CpCtx P ν)
    (pre : CountPrimePre lim d μ x p len K w) :
    Meets lim P q d [x.n, x.ab, x.bc, x.ac, p, len, K, (2 ^ K : ℕ), w] μ (countTime x.n p len K)
      fun r μ' =>
        r = countOf x.n p x.AB x.BC x.AC ∧ SameOutside μ μ' w (countCells x.n p len K) :=
  Meets.of_body hP (countPrime_spec ctx pre)

end parts

/-! ## Larger primes need more cells and more time -/

/-- The work area grows with p. -/
theorem countCells_mono {p q : ℕ} (h : p ≤ q) (n len K : ℕ) :
    countCells n p len K ≤ countCells n q len K := by
  have hsize : 4 ^ K * p ≤ 4 ^ K * q := Nat.mul_le_mul_left _ h
  have hscr := strScr_mono h K
  unfold countCells
  omega

/-- The time grows with p. -/
theorem countTime_mono {p q : ℕ} (h : p ≤ q) (n len K : ℕ) :
    countTime n p len K ≤ countTime n q len K := by
  have hsize : 2 ^ K * 2 ^ K * p ≤ 2 ^ K * 2 ^ K * q := Nat.mul_le_mul_left _ h
  have hsteps := strSteps_mono h K
  unfold countTime buildZTime
  omega

end Light.Sec3

end
end

section

/-!
# The choice of the prime (proof of Theorem 17, "Hashing modulo a prime")

"We reduce the weights modulo a prime p ∈ [√D/2, √D), chosen deterministically. […] For every prime
p in the range we count the triples with S(a,b,c) ≡ 0 (mod p). […] We select the prime with the
smallest count".  Here S(a,b,c) is the weight of the triangle, the sum of its entries in the three
lists of weights ab, bc and ac, and D is the parameter of Theorem 17.

choosePrime(n, U, ab, bc, ac, D, w), where w is the address of the work area, lists the primes of
the range (`primesList D`) at w, computes the number len of binary digits of U and the numbers
K = ⌈log₂ n⌉ and 2^K (`chLevel_spec`), and goes through the primes once.  A round counts for one
prime, by a call of countPrime with the work area behind the list of the primes, and keeps the prime
if it is the first one or its count is smaller than the best so far (`chKeep_spec`,
`chRound_spec`).

On the pure side, `bestOf f L i` is the first of the first i primes with the smallest count, one
more prime changes it as the program does (`BestSoFar.step`), and at the end it is the chosen prime
(`bestOf_length`).  `choosePrime_spec` is the whole routine.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The program -/

/-- The numbers of the procedures that choosePrime calls. -/
structure ChNums : Type where
  pPrimes : ℕ
  pBitLen : ℕ
  pCountPrime : ℕ
  cp : CpNums
  pSqrt : ℕ
  pSieve : ℕ

/-- The program holds the procedures that choosePrime calls. -/
structure ChCtx (P : Program) (ν : ChNums) : Prop where
  hPrimes : P[ν.pPrimes]? = some (primesBody ν.pSqrt ν.pSieve)
  hBitLen : P[ν.pBitLen]? = some bitLenBody
  hCountPrime : P[ν.pCountPrime]? = some (countPrimeBody ν.cp)
  cp : CpCtx P ν.cp
  primes : Primes.Ctx P ν.pSqrt ν.pSieve

namespace ChoosePrime

/-- The local variables of choosePrime: the arguments n, U, ab, bc, ac, D, w; the number of primes;
len; K; 2^K; the address of the work area of countPrime; the number of the prime; the prime; its
count; the best prime so far; its count. -/
abbrev Num : ℕ := 0
@[inherit_doc Num] abbrev Bound : ℕ := 1
@[inherit_doc Num] abbrev ListAB : ℕ := 2
@[inherit_doc Num] abbrev ListBC : ℕ := 3
@[inherit_doc Num] abbrev ListAC : ℕ := 4
@[inherit_doc Num] abbrev Range : ℕ := 5
@[inherit_doc Num] abbrev Work : ℕ := 6
@[inherit_doc Num] abbrev Primes : ℕ := 7
@[inherit_doc Num] abbrev Len : ℕ := 8
@[inherit_doc Num] abbrev Level : ℕ := 9
@[inherit_doc Num] abbrev Rows : ℕ := 10
@[inherit_doc Num] abbrev Area : ℕ := 11
@[inherit_doc Num] abbrev Idx : ℕ := 12
@[inherit_doc Num] abbrev Prime : ℕ := 13
@[inherit_doc Num] abbrev Count : ℕ := 14
@[inherit_doc Num] abbrev Best : ℕ := 15
@[inherit_doc Num] abbrev BestCount : ℕ := 16

end ChoosePrime

open ChoosePrime in
/-- K = ⌈log₂ n⌉ and 2^K, by doubling. -/
def chLevel : Stmt :=
  .set Level (k 0) ;;
  .set Rows (k 1) ;;
  .while (v Rows <' v Num) (
    .set Rows (v Rows +' v Rows) ;;
    .set Level (v Level +' k 1))

open ChoosePrime in
/-- The prime is kept if it is the first one or its count is smaller than the best so far. -/
def chKeep : Stmt :=
  .ite (v Idx =' k 0) (.set Best (v Prime) ;; .set BestCount (v Count))
    (.ite (v Count <' v BestCount) (.set Best (v Prime) ;; .set BestCount (v Count)) .skip)

open ChoosePrime in
/-- One round: the count for the prime number i. -/
def chRound (ν : ChNums) : Stmt :=
  .set Prime (M (v Work +' v Idx)) ;;
  .call ν.pCountPrime
    [v Num, v ListAB, v ListBC, v ListAC, v Prime, v Len, v Level, v Rows, v Area] Count ;;
  chKeep

open ChoosePrime in
/-- choosePrime(n, U, ab, bc, ac, D, w). -/
def choosePrimeBody (ν : ChNums) : Stmt :=
  .call ν.pPrimes [v Work, v Range] Primes ;;
  .call ν.pBitLen [v Bound] Len ;;
  chLevel ;;
  .set Area (v Work +' v Primes) ;;
  .set Best (k 0) ;;
  .set BestCount (k 0) ;;
  .for Idx (v Primes) (chRound ν) ;;
  .set Num (v Best)

/-- The number of cells that choosePrime may change, from w on: the list of the primes and the work
area of countPrime for the largest possible prime. -/
def chooseCells (n U D : ℕ) : ℕ :=
  Nat.sqrt D + countCells n (Nat.sqrt D) (bitLen U) (Nat.clog 2 n)

/-- An upper bound on the number of steps of choosePrime. -/
def chooseTime (n U D : ℕ) : ℕ :=
  tPrimes D + tBitLen U + 12 * Nat.clog 2 n +
    Nat.sqrt D * (countTime n (Nat.sqrt D) (bitLen U) (Nat.clog 2 n) + 50) + 60

/-- What choosePrime needs: the three lists of n² weights of absolute value at most U lie below w,
the cells from w on lie in the memory, and the numbers that are formed fit in a word. -/
structure ChoosePrimePre (lim : Limits) (d : ℕ) (μ : ℕ → ℤ) (x : TriInst) (D w : ℕ) : Prop where
  space_le : (lim.space : ℤ) ≤ lim.word
  inst : x.Pre μ w
  cells : w + chooseCells x.n x.U D ≤ lim.space
  wordD : ((4 * D + 4 : ℕ) : ℤ) ≤ lim.word
  wordU : ((2 * x.U + 2 : ℕ) : ℤ) ≤ lim.word
  wordN : ((2 * x.n + 1 : ℕ) : ℤ) ≤ lim.word
  wordDbl : ((Nat.sqrt D * 2 ^ (bitLen x.U + 1) : ℕ) : ℤ) ≤ lim.word
  wordStr : ((4 * (16 ^ Nat.clog 2 x.n * Nat.sqrt D) : ℕ) : ℤ) ≤ lim.word
  wordSum : ((x.n * x.n * (16 ^ Nat.clog 2 x.n * Nat.sqrt D) : ℕ) : ℤ) ≤ lim.word
  depth : d + 2 * Nat.clog 2 x.n + 3 ≤ lim.depth

/-! ## The pure side: the best prime so far -/

/-- The count is not negative: it is a number of triples. -/
theorem countOf_nonneg (n : ℕ) {p : ℕ} (hp : 1 ≤ p) (AB BC AC : List ℤ) :
    0 ≤ countOf n p AB BC AC := by
  rw [countOf_eq n AB BC AC (by omega)]
  exact Int.natCast_nonneg _

/-- What the locals best and cnt hold after i primes: nothing yet, or the best prime so far and its
count c, where c q is the count for the prime q. -/
def BestSoFar (c : ℕ → ℤ) (L : List ℕ) (i : ℕ) (best cnt : ℤ) : Prop :=
  (i = 0 ∧ best = 0) ∨
    (1 ≤ i ∧ best = (bestOf (fun q => (c q).toNat) L i : ℕ) ∧
      cnt = c (bestOf (fun q => (c q).toNat) L i) ∧ 0 ≤ cnt)

/-- One more prime: it is kept if it is the first one or its count is smaller. -/
theorem BestSoFar.step {c : ℕ → ℤ} {L : List ℕ} {i : ℕ} {best cnt : ℤ}
    (h : BestSoFar c L i best cnt) (hi : i < L.length) (hc : 0 ≤ c L[i]) :
    BestSoFar c L (i + 1) (if i = 0 ∨ c L[i] < cnt then (L[i] : ℕ) else best)
      (if i = 0 ∨ c L[i] < cnt then c L[i] else cnt) := by
  refine Or.inr ⟨Nat.succ_pos i, ?_⟩
  obtain ⟨rfl, -⟩ | ⟨hi1, rfl, rfl, hcnt⟩ := h
  · rw [show bestOf (fun q => (c q).toNat) L (0 + 1) = L[0] from
      (bestOf_one _ L).trans (List.getD_eq_getElem _ _ hi)]
    simp [hc]
  · have hcmp : (c L[i]).toNat < (c (bestOf (fun q => (c q).toNat) L i)).toNat ↔
        c L[i] < c (bestOf (fun q => (c q).toNat) L i) := by omega
    rw [bestOf_succ _ L hi1 hi]
    simp only [hcmp, show i ≠ 0 by omega, false_or]
    split_ifs <;> simp [hc, hcnt]

/-! ## The parts of the program -/

/-- The local variables of choosePrime during the loop over the primes. -/
@[simp] def chFrame (n U ab bc ac D w nP len K : ℕ) (i q c best cnt : ℤ) : List ℤ :=
  [n, U, ab, bc, ac, D, w, nP, len, K, (2 ^ K : ℕ), (w + nP : ℕ), i, q, c, best, cnt]

section parts

variable {ν : ChNums} {μ μ' : ℕ → ℤ} {n U ab bc ac D w nP len K : ℕ} {AB BC AC : List ℤ}

/-- **K = ⌈log₂ n⌉ and 2^K.** -/
theorem chLevel_spec (hword : ((2 * n + 1 : ℕ) : ℤ) ≤ lim.word) :
    Ends lim P d chLevel ⟨frame [n, U, ab, bc, ac, D, w, nP, len], μ⟩ (12 * Nat.clog 2 n + 8)
      fun σ' => σ' = ⟨frame [n, U, ab, bc, ac, D, w, nP, len, (Nat.clog 2 n : ℕ),
        (2 ^ Nat.clog 2 n : ℕ)], μ⟩ := by
  have test : ∀ j, 2 ^ j < n ↔ j < Nat.clog 2 n := fun j =>
    (Nat.lt_clog_iff_pow_lt (by norm_num)).symm
  generalize Nat.clog 2 n = L at test
  push_cast at hword
  -- level := 0; rows := 1
  light_set (0 : ℕ)
  light_set (1 : ℕ)
  -- while rows < n: rows := rows + rows; level := level + 1.  Before round j, rows = 2^j.
  refine Ends.whileBlock
    (fun j σ => σ = ⟨frame [n, U, ab, bc, ac, D, w, nP, len, j, (2 ^ j : ℕ)], μ⟩) L (by simp) ?round
    ?done
  case round =>
    rintro j _ hj rfl
    have hlt := (test j).2 hj
    have hjlt : j < 2 ^ j := Nat.lt_two_pow_self
    rw [pow_succ, Nat.mul_two]
    generalize 2 ^ j = q at hlt hjlt
    exact ⟨by light_side, by light_side, by light_side, by simp [update_frame_setLocal]⟩
  case done =>
    rintro _ rfl
    have hnot := mt (test L).1 (lt_irrefl L)
    generalize 2 ^ L = q at hnot
    exact ⟨by light_side, by light_side, rfl⟩

/-- **Keeping the better prime.** -/
theorem chKeep_spec (h0 : 0 ≤ lim.word) (i : ℕ) (q c best cnt : ℤ) :
    Ends lim P d chKeep ⟨frame (chFrame n U ab bc ac D w nP len K i q c best cnt), μ⟩ 12 fun σ' =>
      σ' = ⟨frame (chFrame n U ab bc ac D w nP len K i q c
        (if i = 0 ∨ c < cnt then q else best) (if i = 0 ∨ c < cnt then c else cnt)), μ⟩ := by
  refine Ends.block ⟨by simp [chKeep, h0], ?_⟩ (by simp [chKeep])
  by_cases hi : i = 0 <;> by_cases hc : c < cnt <;>
    simp [chKeep, update_frame_setLocal, hi, hc]

variable {x : TriInst}

/-- The cells that choosePrime may change lie in the memory: the list of the primes, and the work
area of countPrime. -/
theorem ChoosePrimePre.cells_le (pre : ChoosePrimePre lim d μ x D w) :
    w + (Nat.sqrt D + countCells x.n (Nat.sqrt D) (bitLen x.U) (Nat.clog 2 x.n)) ≤ lim.space :=
  pre.cells

/-- What countPrime assumes holds for each prime q of the range, with the work area behind the list
of the primes, as long as only cells from w on have changed. -/
theorem ChoosePrimePre.countPre (pre : ChoosePrimePre lim d μ x D w)
    (rest : SameOutside μ μ' w (chooseCells x.n x.U D)) {q : ℕ} (hq : q ∈ primesList D) :
    CountPrimePre lim (d + 1) μ' x q (bitLen x.U) (Nat.clog 2 x.n) (w + (primesList D).length) := by
  have cells := pre.cells_le
  have depth := pre.depth
  have hprimes := length_primesList_le D
  have hqS : q ≤ Nat.sqrt D := le_sqrt_of_mem_primesList hq
  have hcells := countCells_mono hqS x.n (bitLen x.U) (Nat.clog 2 x.n)
  exact
    { space_le := pre.space_le, inst := pre.inst.keep.mono (Nat.le_add_right _ _)
      p_pos := (mem_primesList.1 hq).1.one_le, hK := rfl, hU := Nat.lt_size_self x.U
      cells := by omega
      wordDbl := le_trans (by exact_mod_cast Nat.mul_le_mul_right _ hqS) pre.wordDbl
      wordStr := le_trans
        (by exact_mod_cast Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hqS)) pre.wordStr
      wordSum := le_trans
        (by exact_mod_cast Nat.mul_le_mul_left (x.n * x.n) (Nat.mul_le_mul_left _ hqS)) pre.wordSum
      depth := by omega }

/-- The state of choosePrime before round i: the best prime so far and its count are in their
locals, the list of the primes stands at w, and only cells from w on have changed. -/
def ChInv (μ : ℕ → ℤ) (x : TriInst) (D w i : ℕ) (σ : State) : Prop :=
  ∃ (q c best cnt : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (chFrame x.n x.U x.ab x.bc x.ac D w (primesList D).length (bitLen x.U)
      (Nat.clog 2 x.n) i q c best cnt), μ'⟩ ∧
    BestSoFar (fun p => countOf x.n p x.AB x.BC x.AC) (primesList D) i best cnt ∧
    SegN μ' w (primesList D) ∧ SameOutside μ μ' w (chooseCells x.n x.U D)

open ChoosePrime in
/-- **One round of choosePrime.** -/
theorem chRound_spec (ctx : ChCtx P ν) (pre : ChoosePrimePre lim d μ x D w) {i : ℕ}
    (hi : i < (primesList D).length) {σ : State} (h : ChInv μ x D w i σ) :
    Ends lim P d (chRound ν) σ (countTime x.n (Nat.sqrt D) (bitLen x.U) (Nat.clog 2 x.n) + 28)
      fun σ' => σ'.loc Idx = i ∧ ChInv μ x D w (i + 1)
        { σ' with loc := Function.update σ'.loc Idx ((i : ℤ) + 1) } := by
  obtain ⟨q₀, c₀, best, cnt, μ', rfl, hbest, seg, rest⟩ := h
  have hw := pre.space_le
  have cells := pre.cells_le
  have depth := pre.depth
  have hprimes := length_primesList_le D
  have hmem : (primesList D)[i] ∈ primesList D := List.getElem_mem hi
  have htime := countTime_mono (le_sqrt_of_mem_primesList hmem) x.n (bitLen x.U) (Nat.clog 2 x.n)
  have hcells :=
    countCells_mono (le_sqrt_of_mem_primesList hmem) x.n (bitLen x.U) (Nat.clog 2 x.n)
  have hread : μ' (w + i) = ((primesList D)[i] : ℕ) := by
    rw [seg i (by simpa using hi), List.getElem_map]
  -- prime := w[i]
  light_set ((primesList D)[i] : ℕ) using hread
  -- count := countPrime(n, ab, bc, ac, prime, len, K, 2^K, area)
  refine Ends.callToThen (countPrime_meets ctx.hCountPrime ctx.cp (pre.countPre rest hmem)) ?_
    (hT := by simp; omega)
  rintro _ μ'' ⟨rfl, rest'⟩
  -- The prime is kept if it is the first one or its count is smaller.
  refine (chKeep_spec (by omega) i _ _ best cnt).mono (by simp; omega) ?_
  rintro _ rfl
  refine ⟨by simp, ((primesList D)[i] : ℕ), countOf x.n (primesList D)[i] x.AB x.BC x.AC, _, _,
    μ'', by simp [update_frame_setLocal],
    hbest.step hi (countOf_nonneg x.n (mem_primesList.1 hmem).1.one_le x.AB x.BC x.AC),
    seg.keep, rest.trans (rest'.mono (by omega) ?_)⟩
  unfold chooseCells
  omega

/-- **primes** as a procedure. -/
theorem primes_meets {q dst pSqrt pSieve : ℕ} (hP : P[q]? = some (primesBody pSqrt pSieve))
    (C : Primes.Ctx P pSqrt pSieve) (hw : (lim.space : ℤ) ≤ lim.word)
    (hD : ((4 * D + 4 : ℕ) : ℤ) ≤ lim.word) (hdst : dst + (2 * Nat.sqrt D + 1) ≤ lim.space)
    (hd : d < lim.depth) :
    Meets lim P q d [dst, D] μ (tPrimes D) fun r μ' =>
      r = ((primesList D).length : ℕ) ∧ SegN μ' dst (primesList D) ∧
        SameOutside μ μ' dst (2 * Nat.sqrt D + 1) :=
  Meets.of_body hP (primes_spec C hw hD hdst hd)

/-- **bitLen** as a procedure. -/
theorem bitLen_meets {q : ℕ} (hP : P[q]? = some bitLenBody)
    (hU : ((2 * U + 2 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P q d [U] μ (tBitLen U) fun r μ' => r = (bitLen U : ℕ) ∧ μ' = μ :=
  Meets.of_body hP (bitLen_spec hU)

open ChoosePrime in
/-- **choosePrime** returns the first prime of the range with the smallest count (0 if the range has
no prime), and changes only cells of its work area. -/
theorem choosePrime_spec (ctx : ChCtx P ν) (pre : ChoosePrimePre lim d μ x D w) :
    Ends lim P d (choosePrimeBody ν) ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, D, w], μ⟩
      (chooseTime x.n x.U D) fun σ' =>
        σ'.loc 0 = (chosenPrime x.n D x.AB x.BC x.AC : ℕ) ∧
          SameOutside μ σ'.mem w (chooseCells x.n x.U D) := by
  have hw := pre.space_le
  have cells := pre.cells_le
  have depth := pre.depth
  have hprimes := length_primesList_le D
  have hroom : Nat.sqrt D + 1 ≤ countCells x.n (Nat.sqrt D) (bitLen x.U) (Nat.clog 2 x.n) := by
    have hle : Nat.sqrt D ≤ 4 ^ Nat.clog 2 x.n * Nat.sqrt D :=
      Nat.le_mul_of_pos_left _ (by positivity)
    unfold countCells
    generalize 4 ^ Nat.clog 2 x.n * Nat.sqrt D = A at hle ⊢
    generalize 2 ^ Nat.clog 2 x.n = B
    omega
  have hloop : (primesList D).length *
      (countTime x.n (Nat.sqrt D) (bitLen x.U) (Nat.clog 2 x.n) + 36) ≤
      Nat.sqrt D * (countTime x.n (Nat.sqrt D) (bitLen x.U) (Nat.clog 2 x.n) + 50) :=
    Nat.mul_le_mul (length_primesList_le D) (by omega)
  unfold chooseTime
  -- primes := the primes of the range, at w
  light_call (primes_meets (dst := w) ctx.hPrimes ctx.primes pre.space_le pre.wordD
    (by omega) (by omega)) with _ μ₁ ⟨rfl, seg, rest⟩
  -- len := bitLen(U)
  light_call (bitLen_meets ctx.hBitLen pre.wordU) with _ μ₂ ⟨rfl, hμ⟩
  rw [hμ]
  -- K and 2^K
  light_piece (chLevel_spec pre.wordN) with _ rfl
  -- area := w + primes; best := 0; bestCount := 0
  light_set (w + (primesList D).length : ℕ)
  light_set 0
  light_set 0
  -- for i < primes: one round
  refine Ends.next _ (Ends.for (ChInv μ x D w) (primesList D).length
    (countTime x.n (Nat.sqrt D) (bitLen x.U) (Nat.clog 2 x.n) + 28) ?start
    (fun i σ hi _ h => chRound_spec ctx pre hi h) ?done ?bound (hT := le_rfl))
    (by simp; ring_nf at hloop ⊢; omega)
  case start =>
    exact ⟨0, 0, 0, 0, μ₁, by simp [update_frame_setLocal], Or.inl ⟨rfl, rfl⟩, seg,
      rest.mono le_rfl (by unfold chooseCells; omega)⟩
  case bound =>
    rintro i _ - - ⟨q, c, best, cnt, μ', rfl, -⟩
    simp
  case done =>
    rintro _ - ⟨q, c, best, cnt, μ', rfl, hbest, -, rest'⟩
    -- return best
    refine Ends.setTo best ⟨?_, rest'⟩ (hT := by simp; ring_nf at hloop ⊢; omega)
    change best = (((primesList D).argmin fun q => (countOf x.n q x.AB x.BC x.AC).toNat).getD 0 : ℕ)
    obtain ⟨hnil, rfl⟩ | ⟨hpos, rfl, -, -⟩ := hbest
    · rw [List.eq_nil_of_length_eq_zero hnil]
      rfl
    · rw [bestOf_length]

/-- **choosePrime** as a procedure. -/
theorem choosePrime_meets {q : ℕ} (hP : P[q]? = some (choosePrimeBody ν)) (ctx : ChCtx P ν)
    (pre : ChoosePrimePre lim d μ x D w) :
    Meets lim P q d [x.n, x.U, x.ab, x.bc, x.ac, D, w] μ (chooseTime x.n x.U D) fun r μ' =>
      r = (chosenPrime x.n D x.AB x.BC x.AC : ℕ) ∧ SameOutside μ μ' w (chooseCells x.n x.U D) :=
  Meets.of_body hP (choosePrime_spec ctx pre)

end parts

end Light.Sec3

end
end

section

/-!
# The host of Theorem 17: the top procedure

The host procedure et17(n, U, ab, bc, ac, fr) decides Exact Triangle with the help of an arbitrary
solver of Lop-AE-SparseTri (proof of Theorem 17).  It computes the parameters `D` and `g` by two
procedures that are parameters of the construction, and `s = ⌊√D⌋`.  For small `n`
(`D < 16`, `n < D`, `g < 1` or `s < g`) it runs the brute force.  Otherwise it chooses the prime,
computes the largest number of query pairs, the number of vertices of a piece and the number of
pieces, lays out its arrays from the free pointer on, computes the residues of the weights, sorts
the pairs `(a, b)` into classes, cuts the classes into chunks, and runs the loop over the instances.

This file holds the program (`et17Body`), its time and its need (`hostTime`, `hostNeed`), what it
assumes about the program around it (`Et17Ctx`), and the data, the addresses and the local variables
of a run.

**The way through the files on the host**, each named by its main result.

1. The instances as data, with no program in sight: what the host writes, what the solver answers
   and which scans succeed (`HostData`); a zero triangle is found if and only if there is one
   (`HostData.found_m`); a failed scan belongs to a false positive of its own
   (`HostData.sum_fails_le`); there are at most 4ng instances (`HostData.m_le`).
2. The loop over the instances (`hostLoop_spec`).
3. The text of the top procedure (this file), in three parts and the small case.
4. The parts: the parameters and the small case (`et17Params_spec`, `et17Small_spec`); the prime,
   the sizes and the addresses (`et17Sizes_spec`, `et17Addr_spec`); the arrays and the call of the
   loop (`et17Tables_spec`).
5. What the parts need: the limits cover what the called procedures ask for (`choosePre_of_ok`,
   `hostLim_of_ok`), and the time of a run is within the worst case (`hostRunTime_le`).
6. The parts together: et17 decides Exact Triangle (`et17_spec`).
7. The list of the procedures with their numbers; with a solver it is a solver (`et17Procs`,
   `et17_solves`).
8. For the claim: the need is polynomially bounded (`hostNeed_poly`), the time obeys the bound of
   Theorem 17 (`obeysBound17_hostTime`), and so the claim holds for programs of the light language
   (`claim17_of_host`, `claim_theorem_17₅`, `claim_theorem_17₂₆`).

The layout, from the free pointer `fr` on: the table of doubles (`len + 1` cells, where
`len = bitLen U` is the number of binary digits of `U`; cell `j` holds `2^j p`, for residues without
division); the residues of `w(a,b)`, `w(b,c)`, `w(a,c)` (`n²` each); the starts of the classes
(`p + 1`); running places (`p`; while the pairs are sorted, cell `ϱ` holds the next free place of
the class `ϱ`); rows and columns of the sorted pairs (`n²` each); the three components of the table
of chunks (`n² + p` each); `X` (`n D`); `Y` (`D n`); the answers (`cap`); the solver's free pointer.

Notation: `κ` is the exponent in `|w(e)| ≤ n^κ`, the paper's ν; as in the paper, `F(p)` is the
number of false positives of `p`, that is, of triples with `S(a,b,c) = w(a,b) + w(b,c) + w(a,c) ≠ 0`
and `p ∣ S(a,b,c)`.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The procedure -/

/-- The numbers of the procedures that et17 calls, directly or through the procedures that it
calls: the two parameter procedures, sqrt, brute, scan, choosePrime, queryCapNat, ceilDiv, bitLen,
dblTable, resid, residues, classes, chunks, hostLoop, the solver, writeX, writeY, scanPairs, and
the procedures below choosePrime. -/
structure Et17Nums : Type where
  pD : ℕ
  pG : ℕ
  pSqrt : ℕ
  pBrute : ℕ
  pScan : ℕ
  pChoose : ℕ
  pCap : ℕ
  pCeil : ℕ
  pBitLen : ℕ
  pDbl : ℕ
  pResid : ℕ
  pResidues : ℕ
  pClasses : ℕ
  pChunks : ℕ
  pLoop : ℕ
  pS : ℕ
  pWriteX : ℕ
  pWriteY : ℕ
  pScanPairs : ℕ
  ch : ChNums

namespace Et17

/-- The locals of `et17`.  The arguments: `n`, `U`, the addresses of the three arrays of weights,
and the free pointer (the table of doubles is there).  Then `D`, `g`, `s = ⌊√D⌋`, the prime `p`,
`cap`, the number `q` of vertices of a piece, the number `h` of pieces, `len = bitLen U`, and `n²`.
Then the addresses of the residues of `w(a,b)`, `w(b,c)`, `w(a,c)`, of the starts of the classes,
the running places, the rows and the columns of the sorted pairs, the three components of the table
of chunks, `X`, `Y`, the answers, and the solver's free pointer.  Then `n² + p`, the number of
chunks, the number of instances, a flag (also the place for results that are not used), and `n D`.
-/
abbrev Size : ℕ := 0
@[inherit_doc Size] abbrev Bound : ℕ := 1
@[inherit_doc Size] abbrev AdrAB : ℕ := 2
@[inherit_doc Size] abbrev AdrBC : ℕ := 3
@[inherit_doc Size] abbrev AdrAC : ℕ := 4
@[inherit_doc Size] abbrev Free : ℕ := 5
@[inherit_doc Size] abbrev ParD : ℕ := 6
@[inherit_doc Size] abbrev ParG : ℕ := 7
@[inherit_doc Size] abbrev RootD : ℕ := 8
@[inherit_doc Size] abbrev ThePrime : ℕ := 9
@[inherit_doc Size] abbrev Cap : ℕ := 10
@[inherit_doc Size] abbrev PieceLen : ℕ := 11
@[inherit_doc Size] abbrev NumPieces : ℕ := 12
@[inherit_doc Size] abbrev Bits : ℕ := 13
@[inherit_doc Size] abbrev SizeSq : ℕ := 14
@[inherit_doc Size] abbrev ResAB : ℕ := 16
@[inherit_doc Size] abbrev ResBC : ℕ := 17
@[inherit_doc Size] abbrev ResAC : ℕ := 18
@[inherit_doc Size] abbrev Cls : ℕ := 19
@[inherit_doc Size] abbrev Cur : ℕ := 20
@[inherit_doc Size] abbrev Rows : ℕ := 21
@[inherit_doc Size] abbrev Cols : ℕ := 22
@[inherit_doc Size] abbrev TabR : ℕ := 23
@[inherit_doc Size] abbrev TabL : ℕ := 24
@[inherit_doc Size] abbrev TabW : ℕ := 25
@[inherit_doc Size] abbrev MatX : ℕ := 26
@[inherit_doc Size] abbrev MatY : ℕ := 27
@[inherit_doc Size] abbrev AdrOut : ℕ := 28
@[inherit_doc Size] abbrev SolverFree : ℕ := 29
@[inherit_doc Size] abbrev Room : ℕ := 30
@[inherit_doc Size] abbrev NumChunks : ℕ := 31
@[inherit_doc Size] abbrev NumInst : ℕ := 32
@[inherit_doc Size] abbrev Small : ℕ := 33
@[inherit_doc Size] abbrev Area : ℕ := 34

end Et17

open Et17 in
/-- The first part of et17: `D`, `g`, `s`, and the flag that says whether `n` is small. -/
def et17Params (ν : Et17Nums) : Stmt :=
  .call ν.pD [v Size] ParD ;;
  .call ν.pG [v ParD] ParG ;;
  .call ν.pSqrt [v ParD] RootD ;;
  .ite (v ParD <' k 16) (.set Small (k 1)) (.set Small (v Small)) ;;
  .ite (v Size <' v ParD) (.set Small (k 1)) (.set Small (v Small)) ;;
  .ite (v ParG <' k 1) (.set Small (k 1)) (.set Small (v Small)) ;;
  .ite (v RootD <' v ParG) (.set Small (k 1)) (.set Small (v Small)) ;;
  .skip

open Et17 in
/-- The end of the second part: the sizes n², nD, n² + p, and the addresses of the arrays. -/
def et17Addr : Stmt :=
  .set SizeSq (v Size *' v Size) ;;
  .set Area (v Size *' v ParD) ;;
  .set Room (v SizeSq +' v ThePrime) ;;
  .set ResAB (v Free +' (v Bits +' k 1)) ;;
  .set ResBC (v ResAB +' v SizeSq) ;;
  .set ResAC (v ResBC +' v SizeSq) ;;
  .set Cls (v ResAC +' v SizeSq) ;;
  .set Cur (v Cls +' (v ThePrime +' k 1)) ;;
  .set Rows (v Cur +' v ThePrime) ;;
  .set Cols (v Rows +' v SizeSq) ;;
  .set TabR (v Cols +' v SizeSq) ;;
  .set TabL (v TabR +' v Room) ;;
  .set TabW (v TabL +' v Room) ;;
  .set MatX (v TabW +' v Room) ;;
  .set MatY (v MatX +' v Area) ;;
  .set AdrOut (v MatY +' v Area) ;;
  .set SolverFree (v AdrOut +' v Cap) ;;
  .skip

open Et17 in
/-- The second part: the prime, the sizes, and the addresses of the arrays. -/
def et17Sizes (ν : Et17Nums) : Stmt :=
  .call ν.pChoose [v Size, v Bound, v AdrAB, v AdrBC, v AdrAC, v ParD, v Free] ThePrime ;;
  .call ν.pCap [v Size, v ParD] Cap ;;
  .call ν.pCeil [v RootD, v ParG] PieceLen ;;
  .call ν.pCeil [v Size, v PieceLen] NumPieces ;;
  .call ν.pBitLen [v Bound] Bits ;;
  et17Addr

open Et17 in
/-- The third part: the residues, the classes, the chunks, and the loop over the instances. -/
def et17Tables (ν : Et17Nums) : Stmt :=
  .call ν.pDbl [v Free, v ThePrime, v Bits] Small ;;
  .call ν.pResidues [v AdrAB, v ResAB, v SizeSq, v Free, v Bits] Small ;;
  .call ν.pResidues [v AdrBC, v ResBC, v SizeSq, v Free, v Bits] Small ;;
  .call ν.pResidues [v AdrAC, v ResAC, v SizeSq, v Free, v Bits] Small ;;
  .call ν.pClasses [v ResAB, v Size, v ThePrime, v Cls, v Cur, v Rows, v Cols] Small ;;
  .call ν.pChunks [v Cls, v ThePrime, v Cap, v TabR, v TabL, v TabW] NumChunks ;;
  .set NumInst (v NumPieces *' v NumChunks) ;;
  .call ν.pLoop [v Size, v ParD, v ThePrime, v PieceLen, v NumChunks, v NumInst, v AdrAB, v AdrBC,
    v AdrAC, v ResAC, v ResBC, v Rows, v Cols, v TabR, v TabL, v TabW, v MatX, v MatY, v AdrOut,
    v SolverFree] 0

open Et17 in
/-- et17(n, U, ab, bc, ac, fr). -/
def et17Body (ν : Et17Nums) : Stmt :=
  et17Params ν ;;
  .ite (v Small =' k 1)
    (.call ν.pBrute [v Size, v Bound, v AdrAB, v AdrBC, v AdrAC, v Free] 0)
    (et17Sizes ν ;; et17Tables ν)

/-! ## Time and need

The additive constants in the time functions are upper bounds for the cost of evaluating arguments,
of calls and of tests.  They are not meant to be tight. -/

/-- n is small for the parameters D and g: the host runs the brute force. -/
def SmallCase (n D g : ℕ) : Prop := D < 16 ∨ n < D ∨ g < 1 ∨ Nat.sqrt D < g

instance (n D g : ℕ) : Decidable (SmallCase n D g) := by unfold SmallCase; infer_instance

/-- The largest time of the solver on an instance with at most cap query pairs. -/
def supTime (Tn : List ℕ → ℕ) (n D cap : ℕ) : ℕ :=
  (Finset.range (cap + 1)).sup fun w => Tn [n, D, w]

/-- The largest need of the solver on an instance with at most cap query pairs. -/
def supNeed (need : List ℕ → Need) (n D cap : ℕ) : Need :=
  ⟨(Finset.range (cap + 1)).sup fun w => (need [n, D, w]).word,
    (Finset.range (cap + 1)).sup fun w => (need [n, D, w]).cells,
    (Finset.range (cap + 1)).sup fun w => (need [n, D, w]).depth⟩

/-- Proof of Theorem 17: "F(p) = O(n³ log(3n^ν)/√D) = O(ν n³ log n/√D)" for the selected prime.
Here the second form, with the constant `Hashing.falsePositiveConst` and with κ = kappaOf n U =
max(1, log U / log n), so that U ≤ n^κ. -/
noncomputable def falsePositiveBound (n U D : ℕ) : ℕ :=
  ⌊Hashing.falsePositiveConst * (kappaOf n U * (n : ℝ) ^ 3 * Real.log n / Real.sqrt D)⌋₊

/-- The time of the parameter procedures, of the square root and of the tests. -/
def hostSetup (tD tG : ℕ → ℕ) (n D : ℕ) : ℕ := tD n + tG D + (18 * Nat.sqrt D + 12) + 60

/-- A bound on the time of the loop over the instances: at most 4ng instances, with pieces of at
most q vertices and at most cap query pairs, and at most falsePositiveBound + 1 scans. -/
noncomputable def hostLoopBound (Tn : List ℕ → ℕ) (n U D g : ℕ) : ℕ :=
  4 * n * g *
      (tWrites n D (pieceSizeNat D g) + supTime Tn n D (queryCapNat n D)
        + tAnswers (queryCapNat n D))
    + tScanCall (pieceSizeNat D g) * (falsePositiveBound n U D + 1) + 14

/-- The time of et17 after the tests, if n is not small. -/
noncomputable def hostMain (Tn : List ℕ → ℕ) (n U D g : ℕ) : ℕ :=
  chooseTime n U D + tQueryCapNat n D + tCeilDiv (Nat.sqrt D) g + tCeilDiv n (pieceSizeNat D g)
    + tBitLen U + tDblTable (bitLen U) + 3 * tResidues (n * n) (bitLen U) + tClasses n (Nat.sqrt D)
    + tChunks (Nat.sqrt D) (4 * n * g) + hostLoopBound Tn n U D g + 300

/-- **A bound on the time of the host in the worst case**, for the parameter functions Dfun, Gfun
with the times tD, tG, over a solver with the time Tn. -/
noncomputable def hostTime (Dfun Gfun tD tG : ℕ → ℕ) (Tn : List ℕ → ℕ) (n U : ℕ) : ℕ :=
  hostSetup tD tG n (Dfun n) +
    if SmallCase n (Dfun n) (Gfun (Dfun n)) then tBrute n + 20
    else hostMain Tn n U (Dfun n) (Gfun (Dfun n))

/-- The cells of the arrays of et17, with s in place of the prime. -/
def hostLayout (n U D : ℕ) : ℕ :=
  (bitLen U + 1) + 3 * (n * n) + (Nat.sqrt D + 1) + Nat.sqrt D + 2 * (n * n)
    + 3 * (n * n + Nat.sqrt D) + 2 * (n * D) + queryCapNat n D

/-- The largest number that et17 and the procedures below it form, apart from the solver; a and b
bound the numbers that the two parameter procedures form. -/
def hostWord (a b n U D g : ℕ) : ℕ :=
  a + b                                                     -- the two parameter procedures
    + (4 * D + 4)                                           -- the square root, the primes up to √D
    + (3 * U + 1)                                           -- a sum of three weights
    + (2 * U + 2)                                           -- the number of binary digits of U
    + (2 * n + 1)                                           -- the power of two above n
    + Nat.sqrt D * 2 ^ (bitLen U + 1)                       -- the table of doubles
    + 4 * (16 ^ Nat.clog 2 n * Nat.sqrt D)                  -- the entries in Strassen's algorithm
    + n * n * (16 ^ Nat.clog 2 n * Nat.sqrt D)              -- the count for a prime
    + (4 * n ^ 4 + D + 2)                                   -- cap
    + (Nat.sqrt D + g + 1)                                  -- the size of a piece
    + (n + pieceSizeNat D g + 1)                                -- the number of pieces
    + 4 * n * g                                             -- the number of instances
    + 100

/-- The need of the host for given parameters D and g. -/
def hostNeedAt (a b : ℕ) (need : List ℕ → Need) (n U D g : ℕ) : Need :=
  ⟨hostWord a b n U D g + (supNeed need n D (queryCapNat n D)).word,
    chooseCells n U D + hostLayout n U D + (supNeed need n D (queryCapNat n D)).cells + 2,
    2 * Nat.clog 2 n + 8 + (supNeed need n D (queryCapNat n D)).depth⟩

/-- **The need of the host**, over a solver with the need `need`; wD and wG bound the numbers that
the parameter procedures form. -/
def hostNeed (Dfun Gfun wD wG : ℕ → ℕ) (need : List ℕ → Need) (n U : ℕ) : Need :=
  hostNeedAt (wD n) (wG (Dfun n)) need n U (Dfun n) (Gfun (Dfun n))

/-! ## The context -/

/-- A procedure that computes a function of one number and changes no cell; t is its time, w bounds
the numbers it forms, and it nests calls at most three deep. -/
def ParamProc (P : Program) (p : ℕ) (f t w : ℕ → ℕ) : Prop :=
  ∀ (lim : Limits) (d x : ℕ) (μ : ℕ → ℤ), 1 ≤ x → (lim.space : ℤ) ≤ lim.word →
    ((w x : ℕ) : ℤ) ≤ lim.word → d + 4 ≤ lim.depth →
    Meets lim P p (d + 1) [(x : ℤ)] μ (t x) fun r μ' => r = (f x : ℕ) ∧ μ' = μ

/-- The context of et17: the solver and what hostLoop calls; the procedures of the host; the
two parameter procedures. -/
structure Et17Ctx (P₀ R : Program) (ν : Et17Nums) (Tn : List ℕ → ℕ) (need : List ℕ → Need)
    (Dfun Gfun tD tG wD wG : ℕ → ℕ) : Prop where
  loop : HostCtx P₀ R ν.pS ν.pWriteX ν.pWriteY ν.pScanPairs ν.pScan Tn need
  hLoop : (P₀ ++ R)[ν.pLoop]? = some (hostLoopBody ν.pS ν.pWriteX ν.pWriteY ν.pScanPairs)
  hSqrt : (P₀ ++ R)[ν.pSqrt]? = some sqrtBody
  hBrute : (P₀ ++ R)[ν.pBrute]? = some (bruteBody ν.pScan)
  hChoose : (P₀ ++ R)[ν.pChoose]? = some (choosePrimeBody ν.ch)
  ch : ChCtx (P₀ ++ R) ν.ch
  hCap : (P₀ ++ R)[ν.pCap]? = some queryCapNatBody
  hCeil : (P₀ ++ R)[ν.pCeil]? = some ceilDivBody
  hBitLen : (P₀ ++ R)[ν.pBitLen]? = some bitLenBody
  hDbl : (P₀ ++ R)[ν.pDbl]? = some dblTableBody
  hResid : (P₀ ++ R)[ν.pResid]? = some residBody
  hResidues : (P₀ ++ R)[ν.pResidues]? = some (residuesBody ν.pResid)
  hClasses : (P₀ ++ R)[ν.pClasses]? = some classesBody
  hChunks : (P₀ ++ R)[ν.pChunks]? = some chunksBody
  dProc : ParamProc (P₀ ++ R) ν.pD Dfun tD wD
  gProc : ParamProc (P₀ ++ R) ν.pG Gfun tG wG
  D_pos : ∀ n, 1 ≤ n → 1 ≤ Dfun n

/-! ## The data, the addresses and the local variables of a run -/

/-- The data of the loop over the instances, for the parameters D and g. -/
def hostData (x : TriInst) (D g : ℕ) : HostData :=
  ⟨x.n, D, chosenPrime x.n D x.AB x.BC x.AC, pieceSizeNat D g, queryCapNat x.n D, x.AB, x.BC, x.AC⟩

/-- The address of the residues of `w(a,b)`; the table of doubles is at fr. -/
def aRab (_X : HostData) (U fr : ℕ) : ℕ := fr + (bitLen U + 1)
/-- The address of the residues of `w(b,c)`. -/
def aRbc (X : HostData) (U fr : ℕ) : ℕ := aRab X U fr + X.n * X.n
/-- The address of the residues of `w(a,c)`. -/
def aRac (X : HostData) (U fr : ℕ) : ℕ := aRbc X U fr + X.n * X.n
/-- The address of the starts of the classes. -/
def aCls (X : HostData) (U fr : ℕ) : ℕ := aRac X U fr + X.n * X.n
/-- The address of the running places. -/
def aCur (X : HostData) (U fr : ℕ) : ℕ := aCls X U fr + (X.p + 1)
/-- The address of the rows of the sorted pairs. -/
def aQi (X : HostData) (U fr : ℕ) : ℕ := aCur X U fr + X.p
/-- The address of the columns of the sorted pairs. -/
def aQj (X : HostData) (U fr : ℕ) : ℕ := aQi X U fr + X.n * X.n
/-- The address of the residues of the chunks. -/
def aCr (X : HostData) (U fr : ℕ) : ℕ := aQj X U fr + X.n * X.n
/-- The address of the starts of the chunks. -/
def aCl (X : HostData) (U fr : ℕ) : ℕ := aCr X U fr + (X.n * X.n + X.p)
/-- The address of the lengths of the chunks. -/
def aCw (X : HostData) (U fr : ℕ) : ℕ := aCl X U fr + (X.n * X.n + X.p)
/-- The address of the matrix `matX` of an instance. -/
def aX (X : HostData) (U fr : ℕ) : ℕ := aCw X U fr + (X.n * X.n + X.p)
/-- The address of the matrix `matY` of an instance. -/
def aY (X : HostData) (U fr : ℕ) : ℕ := aX X U fr + X.n * X.D
/-- The address of the answers. -/
def aOut (X : HostData) (U fr : ℕ) : ℕ := aY X U fr + X.n * X.D
/-- The free pointer that is handed to the solver. -/
def aFr (X : HostData) (U fr : ℕ) : ℕ := aOut X U fr + X.cap

/-- The arrays of the host stand one after the other. -/
theorem host_places (X : HostData) (U fr : ℕ) :
    aRab X U fr = fr + (bitLen U + 1) ∧ aRbc X U fr = aRab X U fr + X.n * X.n ∧
      aRac X U fr = aRbc X U fr + X.n * X.n ∧ aCls X U fr = aRac X U fr + X.n * X.n ∧
      aCur X U fr = aCls X U fr + (X.p + 1) ∧ aQi X U fr = aCur X U fr + X.p ∧
      aQj X U fr = aQi X U fr + X.n * X.n ∧ aCr X U fr = aQj X U fr + X.n * X.n ∧
      aCl X U fr = aCr X U fr + (X.n * X.n + X.p) ∧ aCw X U fr = aCl X U fr + (X.n * X.n + X.p) ∧
      aX X U fr = aCw X U fr + (X.n * X.n + X.p) ∧ aY X U fr = aX X U fr + X.n * X.D ∧
      aOut X U fr = aY X U fr + X.n * X.D ∧ aFr X U fr = aOut X U fr + X.cap :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The addresses that hostLoop gets. -/
def hostAddr (x : TriInst) (X : HostData) (fr : ℕ) : HostAddr :=
  ⟨x.ab, x.bc, x.ac, aRac X x.U fr, aRbc X x.U fr, aQi X x.U fr, aQj X x.U fr, aCr X x.U fr,
    aCl X x.U fr, aCw X x.U fr, aX X x.U fr, aY X x.U fr, aOut X x.U fr, aFr X x.U fr⟩

/-- The locals at the start: the arguments, then zeros. -/
def et17Loc0 (x : TriInst) (fr : ℕ) : List ℤ :=
  [(x.n : ℤ), (x.U : ℤ), (x.ab : ℤ), (x.bc : ℤ), (x.ac : ℤ), (fr : ℤ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The locals after the first part. -/
def et17LocA (x : TriInst) (fr D g : ℕ) : List ℤ :=
  [(x.n : ℤ), (x.U : ℤ), (x.ab : ℤ), (x.bc : ℤ), (x.ac : ℤ), (fr : ℤ), (D : ℤ), (g : ℤ),
    ((Nat.sqrt D : ℕ) : ℤ), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    (if SmallCase x.n D g then 1 else 0), 0]

/-- The locals of the third part, for the data X of the loop: those after the second part, with the
number of chunks in NumChunks and the result of the last call in Small.  ParG and RootD are not
read. -/
abbrev Et17.locals (x : TriInst) (X : HostData) (fr : ℕ) (g s nch res : ℤ) : List ℤ :=
  [(X.n : ℤ), (x.U : ℤ), (x.ab : ℤ), (x.bc : ℤ), (x.ac : ℤ), (fr : ℤ), (X.D : ℤ), g, s, (X.p : ℤ),
    (X.cap : ℤ), (X.q : ℤ), (X.h : ℤ), ((bitLen x.U : ℕ) : ℤ), ((X.n * X.n : ℕ) : ℤ), 0,
    ((aRab X x.U fr : ℕ) : ℤ), ((aRbc X x.U fr : ℕ) : ℤ), ((aRac X x.U fr : ℕ) : ℤ),
    ((aCls X x.U fr : ℕ) : ℤ), ((aCur X x.U fr : ℕ) : ℤ), ((aQi X x.U fr : ℕ) : ℤ),
    ((aQj X x.U fr : ℕ) : ℤ), ((aCr X x.U fr : ℕ) : ℤ), ((aCl X x.U fr : ℕ) : ℤ),
    ((aCw X x.U fr : ℕ) : ℤ), ((aX X x.U fr : ℕ) : ℤ), ((aY X x.U fr : ℕ) : ℤ),
    ((aOut X x.U fr : ℕ) : ℤ), ((aFr X x.U fr : ℕ) : ℤ), ((X.n * X.n + X.p : ℕ) : ℤ), nch, 0, res,
    ((X.n * X.D : ℕ) : ℤ)]

/-- The locals after the second part (n is not small, so the flag is 0). -/
def et17LocB (x : TriInst) (fr D g : ℕ) : List ℤ :=
  Et17.locals x (hostData x D g) fr g (Nat.sqrt D : ℕ) 0 0

/-- The time of the third part in a run: it depends on the data. -/
def hostRunTime (Tn : List ℕ → ℕ) (X : HostData) (U : ℕ) : ℕ :=
  tDblTable (bitLen U) + 3 * tResidues (X.n * X.n) (bitLen U) + tClasses X.n X.p
    + tChunks X.p X.chunkCount + tHostLoop Tn X + 80

end Light.Sec3

end
end

section

/-!
# The host of Theorem 17: the limits

The host procedure `et17` (Exact Triangle by Theorem 17) states what it needs of the limits of a
run: word size, memory, depth of calls (`hostNeedAt`).  This file shows that this need covers what
the procedures that it calls ask for.

* The arrays of the host lie one behind the other and fit into the cells that `hostLayout` counts
  (`aFr_le`).
* Every number that is at most `hostWord` fits in a word (`le_word_of_le_hostWord`).
* So the preconditions of the choice of the prime and of the loop over the instances hold
  (`choosePre_of_ok`, `hostLim_of_ok`).  For the solver this uses that an instance has at most
  `⌊n²/√D⌋` query pairs (`HostData.w_le_cap`, `need_le_supNeed`).
-/

public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The case that n is not small -/

/-- The host falls back on the brute force exactly if the hypotheses of Theorem 17 fail. -/
theorem not_smallCase_iff {n D g : ℕ} : ¬ SmallCase n D g ↔ BigCase n D g := by
  unfold SmallCase
  exact ⟨fun h => ⟨by omega, by omega, by omega, by omega⟩,
    fun ⟨_, _, _, _⟩ => by omega⟩

/-- The chosen prime is at most √D. -/
theorem hostData_p_le (x : TriInst) {D : ℕ} (g : ℕ) (hD : 16 ≤ D) :
    (hostData x D g).p ≤ Nat.sqrt D :=
  chosenPrime_le_sqrt x.AB x.BC x.AC hD

/-- The chosen prime is at least 2. -/
theorem two_le_hostData_p (x : TriInst) {D : ℕ} (g : ℕ) (hD : 16 ≤ D) : 2 ≤ (hostData x D g).p :=
  two_le_chosenPrime x.AB x.BC x.AC hD

/-- There are at most `4ng` instances. -/
theorem hostData_m_le {x : TriInst} {D g : ℕ} (h : BigCase x.n D g) :
    (hostData x D g).m ≤ 4 * x.n * g :=
  HostData.m_le h (chosenPrime_mem x.AB x.BC x.AC h.sixteen_le)

/-- The data of a run are valid. -/
theorem hostData_valid {x : TriInst} {μ : ℕ → ℤ} {fr D g : ℕ} (hpre : x.Pre μ fr)
    (h : BigCase x.n D g) : (hostData x D g).Valid :=
  HostData.valid_of_params h (chosenPrime_mem x.AB x.BC x.AC h.sixteen_le) hpre.lenAB hpre.lenBC
    hpre.lenAC

/-! ## The addresses -/

/-- The free pointer of the solver, written out. -/
private theorem aFr_eq (X : HostData) (U fr : ℕ) :
    aFr X U fr = fr + (bitLen U + 1) + 3 * (X.n * X.n) + (X.p + 1) + X.p + 2 * (X.n * X.n)
      + 3 * (X.n * X.n + X.p) + 2 * (X.n * X.D) + X.cap := by
  simp only [aFr, aOut, aY, aX, aCw, aCl, aCr, aQj, aQi, aCur, aCls, aRac, aRbc, aRab]
  omega

/-- The arrays of et17 fit into the cells that hostLayout counts. -/
theorem aFr_le {x : TriInst} {D g : ℕ} (hD : 16 ≤ D) (fr : ℕ) :
    aFr (hostData x D g) x.U fr ≤ fr + hostLayout x.n x.U D := by
  have hp := hostData_p_le x g hD
  rw [aFr_eq]
  unfold hostLayout
  change fr + (bitLen x.U + 1) + 3 * (x.n * x.n) + ((hostData x D g).p + 1) + (hostData x D g).p
    + 2 * (x.n * x.n) + 3 * (x.n * x.n + (hostData x D g).p) + 2 * (x.n * D) + queryCapNat x.n D ≤ _
  omega

/-! ## The words -/

/-- The numbers of the host fit in a word. -/
private theorem hostWord_le {lim : Limits} {d a b : ℕ} {need : List ℕ → Need} {n U fr D g : ℕ}
    (hok : (hostNeedAt a b need n U D g).Ok lim fr d) :
    ((hostWord a b n U D g : ℕ) : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast Nat.le_add_right _ _) hok.word

/-- A number that is at most hostWord fits in a word. -/
theorem le_word_of_le_hostWord {lim : Limits} {d a b : ℕ} {need : List ℕ → Need} {n U fr D g : ℕ}
    (hok : (hostNeedAt a b need n U D g).Ok lim fr d) {z : ℕ}
    (hz : z ≤ hostWord a b n U D g := by unfold hostWord; omega) : ((z : ℕ) : ℤ) ≤ lim.word :=
  le_trans (by exact_mod_cast hz) (hostWord_le hok)

/-- What choosePrime needs. -/
theorem choosePre_of_ok {lim : Limits} {d a b : ℕ} {need : List ℕ → Need} {x : TriInst} {μ : ℕ → ℤ}
    {fr D g : ℕ} (hpre : x.Pre μ fr) (hok : (hostNeedAt a b need x.n x.U D g).Ok lim fr d) :
    ChoosePrimePre lim (d + 1) μ x D fr := by
  have hcells : fr + (chooseCells x.n x.U D + hostLayout x.n x.U D
      + (supNeed need x.n D (queryCapNat x.n D)).cells + 2) ≤ lim.space := hok.cells
  have hdepth : d + (2 * Nat.clog 2 x.n + 8 + (supNeed need x.n D (queryCapNat x.n D)).depth)
      ≤ lim.depth := hok.depth
  exact
    { space_le := hok.space
      inst := hpre
      cells := by omega
      wordD := le_word_of_le_hostWord hok
      wordU := le_word_of_le_hostWord hok
      wordN := le_word_of_le_hostWord hok
      wordDbl := le_word_of_le_hostWord hok
      wordStr := le_word_of_le_hostWord hok
      wordSum := le_word_of_le_hostWord hok
      depth := by omega }

/-- The need of the solver on an instance with at most cap query pairs is at most supNeed. -/
private theorem need_le_supNeed (need : List ℕ → Need) (n D : ℕ) {cap w : ℕ} (hw : w ≤ cap) :
    (need [n, D, w]).word ≤ (supNeed need n D cap).word ∧
      (need [n, D, w]).cells ≤ (supNeed need n D cap).cells ∧
      (need [n, D, w]).depth ≤ (supNeed need n D cap).depth := by
  have hm : w ∈ Finset.range (cap + 1) := Finset.mem_range.2 (by omega)
  exact ⟨Finset.le_sup (f := fun v => (need [n, D, v]).word) hm,
    Finset.le_sup (f := fun v => (need [n, D, v]).cells) hm,
    Finset.le_sup (f := fun v => (need [n, D, v]).depth) hm⟩

/-- What hostLoop asks of the limits. -/
theorem hostLim_of_ok {lim : Limits} {d a b : ℕ} {need : List ℕ → Need} {x : TriInst}
    {fr D g : ℕ} (hbig : BigCase x.n D g) (hok : (hostNeedAt a b need x.n x.U D g).Ok lim fr d) :
    HostLim lim (d + 1) (hostData x D g) x.U (hostAddr x (hostData x D g) fr) need := by
  have hD : 16 ≤ D := hbig.sixteen_le
  have hcells : fr + (chooseCells x.n x.U D + hostLayout x.n x.U D
      + (supNeed need x.n D (queryCapNat x.n D)).cells + 2) ≤ lim.space := hok.cells
  have hdepth : d + (2 * Nat.clog 2 x.n + 8 + (supNeed need x.n D (queryCapNat x.n D)).depth)
      ≤ lim.depth := hok.depth
  have hword : ((hostWord a b x.n x.U D g + (supNeed need x.n D (queryCapNat x.n D)).word : ℕ) : ℤ)
      ≤ lim.word := hok.word
  have hfr := aFr_le (x := x) (g := g) hD fr
  have hp := hostData_p_le x g hD
  have hm := hostData_m_le hbig
  have hlay : 2 * Nat.sqrt D ≤ hostLayout x.n x.U D := by unfold hostLayout; omega
  exact
    { space := hok.space
      fr := by change aFr (hostData x D g) x.U fr < lim.space; omega
      prime := by omega
      count := le_word_of_le_hostWord hok (hm.trans (by unfold hostWord; omega))
      step := le_word_of_le_hostWord hok (by
        change x.n + pieceSizeNat D g ≤ _
        unfold hostWord
        omega)
      weights := le_word_of_le_hostWord hok
      depth := by omega
      solver := fun t ht => by
        have hwc : (hostData x D g).w t ≤ queryCapNat x.n D := (hostData x D g).w_le_cap ht
        obtain ⟨hsword, hscells, hsdepth⟩ := need_le_supNeed need x.n D hwc
        change (need [x.n, D, (hostData x D g).w t]).Ok lim (aFr (hostData x D g) x.U fr)
          (d + 1 + 1)
        exact ⟨le_trans (Nat.cast_le.2 (hsword.trans (Nat.le_add_left _ _))) hword, by omega,
          hok.space, by omega⟩ }

end Light.Sec3

end
end

section

/-!
# The host of Theorem 17: the arrays and the loop

The third part of the host procedure `et17` (Exact Triangle by Theorem 17) fills the table of
doubles and the three lists of residues (`resid_then`), sorts the pairs into classes and cuts the
classes into chunks (`classes_then`), and calls the loop over the instances.

`et17Tables_spec` is the specification of the whole part: within `hostRunTime` steps, local 0 holds
the bit `found m` of the loop over the instances, and the cells below the free pointer are
unchanged.  Three lemmas connect the calls to the loop: `ready_of` (a run of et17 provides what this
part needs), `hostMem_of` (the arrays that the loop reads are in the memory) and `hostLay_of` (they
lie where the loop expects them).
-/

@[expose] public section

open ThreeSumApsp.Spec

namespace Light.Sec3

open ThreeSumApsp

namespace Et17

/-- A call that puts its result into the local Small. -/
theorem setLocal_res (x : TriInst) (X : HostData) (fr : ℕ) (g s nch res r : ℤ) :
    setLocal (locals x X fr g s nch res) Small r = locals x X fr g s nch r := rfl

/-- What the third part needs, for the data X of the loop: the limits, the prime, and the three
matrices below the free pointer. -/
structure Ready (lim : Limits) (d : ℕ) (x : TriInst) (X : HostData) (μ : ℕ → ℤ) (fr : ℕ) :
    Prop where
  space : (lim.space : ℤ) ≤ lim.word
  depth : d + 2 ≤ lim.depth
  prime : 1 ≤ X.p
  word : ((X.p * 2 ^ (bitLen x.U + 1) : ℕ) : ℤ) ≤ lim.word
  top : aFr X x.U fr < lim.space
  segAB : Seg μ x.ab X.AB
  segBC : Seg μ x.bc X.BC
  segAC : Seg μ x.ac X.AC
  lenAB : X.AB.length = X.n * X.n
  lenBC : X.BC.length = X.n * X.n
  lenAC : X.AC.length = X.n * X.n
  leAB : AbsLe X.AB x.U
  leBC : AbsLe X.BC x.U
  leAC : AbsLe X.AC x.U
  belowAB : x.ab + X.n * X.n ≤ fr
  belowBC : x.bc + X.n * X.n ≤ fr
  belowAC : x.ac + X.n * X.n ≤ fr

variable {lim : Limits} {P : Program} {d : ℕ} {x : TriInst} {X : HostData} {μ : ℕ → ℤ} {fr : ℕ}

/-- The places of the lists of residues: they stand one after the other behind the table of doubles,
and end where the array of the classes begins, below the free pointer of the solver. -/
private theorem resid_places (X : HostData) (U fr : ℕ) :
    aRab X U fr = fr + (bitLen U + 1) ∧ aRbc X U fr = aRab X U fr + X.n * X.n ∧
      aRac X U fr = aRbc X U fr + X.n * X.n ∧ aCls X U fr = aRac X U fr + X.n * X.n ∧
      aCls X U fr ≤ aFr X U fr := by
  have := host_places X U fr
  omega

/-- The places of the arrays of the classes and the chunks: they stand one after the other behind
the lists of residues, and end at aX, the first matrix of the instance that is handed to the solver,
below the free pointer of the solver. -/
private theorem class_places (X : HostData) (U fr : ℕ) :
    aRbc X U fr = aRab X U fr + X.n * X.n ∧ aRac X U fr = aRbc X U fr + X.n * X.n ∧
      aCls X U fr = aRac X U fr + X.n * X.n ∧ aCur X U fr = aCls X U fr + (X.p + 1) ∧
      aQi X U fr = aCur X U fr + X.p ∧ aQj X U fr = aQi X U fr + X.n * X.n ∧
      aCr X U fr = aQj X U fr + X.n * X.n ∧ aCl X U fr = aCr X U fr + (X.n * X.n + X.p) ∧
      aCw X U fr = aCl X U fr + (X.n * X.n + X.p) ∧ aX X U fr = aCw X U fr + (X.n * X.n + X.p) ∧
      aX X U fr ≤ aFr X U fr := by
  have := host_places X U fr
  omega

/-- The memory after the first four calls: the three lists of residues; only cells between the free
pointer and the array of the classes have changed. -/
structure ResidMem (x : TriInst) (X : HostData) (fr : ℕ) (μ μ' : ℕ → ℤ) : Prop where
  rab : SegN μ' (aRab X x.U fr) X.RAB
  rbc : SegN μ' (aRbc X x.U fr) X.RBC
  rac : SegN μ' (aRac X x.U fr) X.RAC
  same : SameOn (fun c => c < fr ∨ aCls X x.U fr ≤ c) μ μ'

/-- The memory after the next two calls: the pairs, class after class, and the table of the chunks;
only cells between the array of the classes and aX, the first matrix of the instance that is handed
to the solver, have changed. -/
structure ClassMem (x : TriInst) (X : HostData) (fr : ℕ) (μ μ' : ℕ → ℤ) : Prop where
  qi : SegN μ' (aQi X x.U fr) X.QI
  qj : SegN μ' (aQj X x.U fr) X.QJ
  cr : SegN μ' (aCr X x.U fr) (X.CT.map fun c => c.residue)
  cl : SegN μ' (aCl X x.U fr) (X.CT.map fun c => c.start)
  cw : SegN μ' (aCw X x.U fr) (X.CT.map fun c => c.len)
  same : SameOn (fun c => c < aCls X x.U fr ∨ aX X x.U fr ≤ c) μ μ'

/-- What residues needs, for a matrix below the free pointer and a destination between the table of
doubles and the end of the arrays. -/
theorem Ready.residuesPre (h : Ready lim d x X μ fr) {μ' : ℕ → ℤ} {src dst : ℕ} {l : List ℤ}
    (hdbl : Seg μ' fr (dblList X.p (bitLen x.U))) (hsrc : Seg μ' src l)
    (hlen : l.length = X.n * X.n) (hle : AbsLe l x.U) (hbelow : src + X.n * X.n ≤ fr)
    (hlow : fr + (bitLen x.U + 1) ≤ dst := by omega)
    (hhigh : dst + X.n * X.n < lim.space := by omega) :
    ResiduesPre lim μ' src dst (X.n * X.n) fr X.p (bitLen x.U) x.U l :=
  { hw := h.space
    prime := h.prime
    segDbl := hdbl
    segSrc := hsrc
    length := hlen
    le := hle
    lt := Nat.lt_size_self _
    spaceDbl := by omega
    spaceSrc := by omega
    spaceDst := by omega
    count := by omega
    apartSrc := by omega
    apartDbl := by omega
    word := h.word }

/-- **The table of doubles and the three lists of residues**, followed by the rest t of the text. -/
theorem resid_then {pDbl pResid pResidues : ℕ} (hDbl : P[pDbl]? = some dblTableBody)
    (hResid : P[pResid]? = some residBody) (hResidues : P[pResidues]? = some (residuesBody pResid))
    (hr : Ready lim d x X μ fr) {g s : ℤ} {t : Stmt} {T : ℕ} {Q : State → Prop}
    (h : ∀ res μ', ResidMem x X fr μ μ' → Ends lim P d t ⟨frame (locals x X fr g s 0 res), μ'⟩
      (T - (tDblTable (bitLen x.U) + 3 * tResidues (X.n * X.n) (bitLen x.U) + 26)) Q)
    (hT : tDblTable (bitLen x.U) + 3 * tResidues (X.n * X.n) (bitLen x.U) + 26 ≤ T) :
    Ends lim P d
      (.call pDbl [v Free, v ThePrime, v Bits] Small ;;
        .call pResidues [v AdrAB, v ResAB, v SizeSq, v Free, v Bits] Small ;;
        .call pResidues [v AdrBC, v ResBC, v SizeSq, v Free, v Bits] Small ;;
        .call pResidues [v AdrAC, v ResAC, v SizeSq, v Free, v Bits] Small ;; t)
      ⟨frame (locals x X fr g s 0 0), μ⟩ T Q := by
  have hdepth := hr.depth
  have htop := hr.top
  have hplaces := resid_places X x.U fr
  have lenAB := hr.lenAB
  have lenBC := hr.lenBC
  have lenAC := hr.lenAC
  have hAB := hr.belowAB
  have hBC := hr.belowBC
  have hAC := hr.belowAC
  have hword : ((X.p * 2 ^ bitLen x.U : ℕ) : ℤ) ≤ lim.word := le_trans (by
    exact_mod_cast Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)))
    hr.word
  have lenDbl : (dblList X.p (bitLen x.U)).length = bitLen x.U + 1 := by simp [dblList]
  have lenRAB : X.RAB.length = X.n * X.n := (length_residList _ _).trans hr.lenAB
  have lenRBC : X.RBC.length = X.n * X.n := (length_residList _ _).trans hr.lenBC
  -- Small := pDbl(Free, ThePrime, Bits)
  light_call (dblTable_meets (dst := fr) (p := X.p) (len := bitLen x.U) hDbl hr.space
    (by omega) hword) with r₁ μ₁ ⟨hdbl, same₁⟩
  rw [setLocal_res]
  -- Small := pResidues(AdrAB, ResAB, SizeSq, Free, Bits)
  light_call (residues_meets hResidues hResid (by omega) (hr.residuesPre
    (dst := aRab X x.U fr) hdbl hr.segAB.keep hr.lenAB hr.leAB hr.belowAB)) with r₂ μ₂ ⟨hrab, same₂⟩
  rw [setLocal_res]
  -- Small := pResidues(AdrBC, ResBC, SizeSq, Free, Bits)
  light_call (residues_meets hResidues hResid (by omega) (hr.residuesPre
    (dst := aRbc X x.U fr) hdbl.keep hr.segBC.keep hr.lenBC hr.leBC hr.belowBC))
    with r₃ μ₃ ⟨hrbc, same₃⟩
  rw [setLocal_res]
  -- Small := pResidues(AdrAC, ResAC, SizeSq, Free, Bits)
  light_call (residues_meets hResidues hResid (by omega) (hr.residuesPre
    (dst := aRac X x.U fr) hdbl.keep hr.segAC.keep hr.lenAC hr.leAC hr.belowAC))
    with r₄ μ₄ ⟨hrac, same₄⟩
  rw [setLocal_res]
  exact (h r₄ μ₄ ⟨hrab.keep, hrbc.keep, hrac, by light_keep⟩).mono (by simp; omega) fun _ hQ => hQ

/-- There are at most n² + p chunks. -/
theorem Ready.chunkCount_le (hr : Ready lim d x X μ fr) (hcap : 1 ≤ X.cap) :
    X.chunkCount ≤ X.n * X.n + X.p :=
  length_chunkTab_le_add hcap fun i hi => lt_of_mem_residList hr.prime (by
    rw [List.getD_eq_getElem _ _ (by rw [HostData.RAB, length_residList, hr.lenAB]; exact hi)]
    exact List.getElem_mem _)

/-- **The classes and the chunks**, followed by the rest t of the text. -/
theorem classes_then {pClasses pChunks : ℕ} (hClasses : P[pClasses]? = some classesBody)
    (hChunks : P[pChunks]? = some chunksBody) (hr : Ready lim d x X μ fr) (hcap : 1 ≤ X.cap)
    {μ₁ : ℕ → ℤ} (hrab : SegN μ₁ (aRab X x.U fr) X.RAB) {g s res : ℤ} {t : Stmt} {T : ℕ}
    {Q : State → Prop}
    (h : ∀ res' μ', ClassMem x X fr μ₁ μ' → Ends lim P d t
      ⟨frame (locals x X fr g s X.chunkCount res'), μ'⟩
      (T - (tClasses X.n X.p + tChunks X.p X.chunkCount + 17)) Q)
    (hT : tClasses X.n X.p + tChunks X.p X.chunkCount + 17 ≤ T) :
    Ends lim P d
      (.call pClasses [v ResAB, v Size, v ThePrime, v Cls, v Cur, v Rows, v Cols] Small ;;
        .call pChunks [v Cls, v ThePrime, v Cap, v TabR, v TabL, v TabW] NumChunks ;; t)
      ⟨frame (locals x X fr g s 0 res), μ₁⟩ T Q := by
  have hchunks : X.chunkCount = (chunkTabOf X.p X.cap (classStarts X.n X.p X.RAB)).length := rfl
  rw [hchunks] at h hT
  have hdepth := hr.depth
  have hp := hr.prime
  have htop := hr.top
  have hplaces := class_places X x.U fr
  have lenRAB : X.RAB.length = X.n * X.n := (length_residList _ _).trans hr.lenAB
  have ltRAB : ∀ r ∈ X.RAB, r < X.p := fun r hmem => lt_of_mem_residList (by omega) hmem
  have hroom : (chunkTabOf X.p X.cap (classStarts X.n X.p X.RAB)).length ≤ X.n * X.n + X.p :=
    hr.chunkCount_le hcap
  -- Small := pClasses(ResAB, Size, ThePrime, Cls, Cur, Rows, Cols)
  refine Ends.callToThen (classes_meets hClasses hr.space
    { rab := aRab X x.U fr, n := X.n, p := X.p, cls := aCls X x.U fr, cur := aCur X x.U fr,
      qi := aQi X x.U fr, qj := aQj X x.U fr, RAB := X.RAB } μ₁
    { seg := hrab, len := lenRAB, lt := ltRAB }) ?_ (by simp)
  rintro r₁ μ₂ ⟨hcls, hqi, hqj, same₂⟩
  dsimp only at hcls hqi hqj same₂
  rw [setLocal_res]
  -- NumChunks := pChunks(Cls, ThePrime, Cap, TabR, TabL, TabW)
  refine Ends.callToThen (chunks_meets hChunks hr.space
    { cls := aCls X x.U fr, p := X.p, cap := X.cap, cr := aCr X x.U fr, cl := aCl X x.U fr,
      cw := aCw X x.U fr, R := X.n * X.n + X.p, B := X.n * X.n, C := classStarts X.n X.p X.RAB } μ₂
    { seg := hcls, len := length_classStarts X.n X.p X.RAB,
      le := fun y hy => le_of_mem_classStarts hy, room := hroom }) ?_ (by simp)
    (hT := by simp only [ChunksArgs.table]; light_time)
  rintro _ μ₃ ⟨rfl, hcr, hcl, hcw, same₃⟩
  simp only [ChunksArgs.table, ChunksArgs.Same] at hcr hcl hcw same₃ ⊢
  have hsorted : (sortedIdx X.n X.p X.RAB).length ≤ X.n * X.n := by
    rw [length_sortedIdx_eq]
    exact classStart_le_sq X.n X.RAB X.p
  have keep : ∀ {a : ℕ} {l : List ℕ}, SegN μ₂ a l → a + l.length ≤ aCr X x.U fr → SegN μ₃ a l := by
    intro a l hs hle
    refine Seg.congr hs fun i hi => same₃ _ ⟨Or.inl ?_, Or.inl ?_, Or.inl ?_⟩ <;>
      (simp only [List.length_map] at hi; omega)
  refine (h r₁ μ₃ ⟨keep hqi (by simp only [HostData.QI, queryRows, List.length_map]; omega),
    keep hqj (by simp only [HostData.QJ, queryCols, List.length_map]; omega), hcr, hcl, hcw,
    fun c hc => ?_⟩).mono (by simp; omega) fun _ hQ => hQ
  exact (same₃ c ⟨by omega, by omega, by omega⟩).trans (same₂ c (by simp only [Outside]; omega))

/-- Where the arrays lie, for the addresses of et17. -/
theorem hostLay_of (hr : Ready lim d x X μ fr) (hchunks : X.chunkCount ≤ X.n * X.n + X.p) :
    HostLay X (hostAddr x X fr) := by
  light_facts hr
  have hplaces := host_places X x.U fr
  have hcomm : X.D * X.n = X.n * X.D := Nat.mul_comm _ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun t ht => ?_⟩
  case refine_13 =>
    have := X.w_le_cap ht
    simp only [hostAddr]
    omega
  all_goals
    simp only [hostAddr]
    omega

/-- The arrays that the loop over the instances reads are in the memory. -/
theorem hostMem_of (hr : Ready lim d x X μ fr) {μ₁ μ₂ : ℕ → ℤ}
    (hresid : ResidMem x X fr μ μ₁) (hclass : ClassMem x X fr μ₁ μ₂) :
    HostMem X (hostAddr x X fr) μ₂ := by
  light_facts hr hresid hclass
  have hplaces := resid_places X x.U fr
  have lenRAC : X.RAC.length = X.n * X.n := (length_residList _ _).trans hr.lenAC
  have lenRBC : X.RBC.length = X.n * X.n := (length_residList _ _).trans hr.lenBC
  exact
    { segAB := hr.segAB.keep
      segBC := hr.segBC.keep
      segAC := hr.segAC.keep
      segRAC := hresid.rac.keep
      segRBC := hresid.rbc.keep
      segQI := hclass.qi
      segQJ := hclass.qj
      segCR := hclass.cr
      segCL := hclass.cl
      segCW := hclass.cw }

/-- What the third part needs holds for the data of a run of et17. -/
theorem ready_of {need : List ℕ → Need} {D g a b : ℕ} (hpre : x.Pre μ fr)
    (hbig : BigCase x.n D g) (hok : (hostNeedAt a b need x.n x.U D g).Ok lim fr d) :
    Ready lim d x (hostData x D g) μ fr := by
  have hD16 := hbig.sixteen_le
  have hcells := hok.cells
  have hdepth := hok.depth
  have htop := aFr_le (x := x) (g := g) hD16 fr
  have hp := two_le_hostData_p x g hD16
  have hps := Nat.mul_le_mul_right (2 ^ (bitLen x.U + 1)) (hostData_p_le x g hD16)
  simp only [hostNeedAt] at hcells hdepth
  exact
    { space := hok.space
      depth := by omega
      prime := by omega
      word := le_word_of_le_hostWord hok
      top := by omega
      segAB := hpre.segAB
      segBC := hpre.segBC
      segAC := hpre.segAC
      lenAB := hpre.lenAB
      lenBC := hpre.lenBC
      lenAC := hpre.lenAC
      leAB := hpre.leAB
      leBC := hpre.leBC
      leAC := hpre.leAC
      belowAB := hpre.belowAB
      belowBC := hpre.belowBC
      belowAC := hpre.belowAC }

end Et17

open Et17 in
/-- **The third part of et17**: the result of the loop over the instances; only cells from the free
pointer on change. -/
theorem et17Tables_spec {P₀ R : Program} {ν : Et17Nums} {Tn : List ℕ → ℕ} {need : List ℕ → Need}
    {Dfun Gfun tD tG wD wG : ℕ → ℕ} (C : Et17Ctx P₀ R ν Tn need Dfun Gfun tD tG wD wG)
    {lim : Limits} {d : ℕ} (x : TriInst) (μ : ℕ → ℤ) (fr D g a b : ℕ) (hpre : x.Pre μ fr)
    (hbig : BigCase x.n D g) (hok : (hostNeedAt a b need x.n x.U D g).Ok lim fr d) :
    Ends lim (P₀ ++ R) d (et17Tables ν) ⟨frame (et17LocB x fr D g), μ⟩
      (hostRunTime Tn (hostData x D g) x.U)
      fun σ' => σ'.loc 0 = bit ((hostData x D g).found (hostData x D g).m) ∧ Kept μ σ'.mem fr := by
  have hr := ready_of hpre hbig hok
  have hlim := hostLim_of_ok hbig hok
  have hv := hostData_valid hpre hbig
  unfold et17LocB
  generalize hostData x D g = X at hr hlim hv ⊢
  have hdepth := hr.depth
  have hfr : fr ≤ aX X x.U fr := by
    have := host_places X x.U fr
    omega
  unfold et17Tables hostRunTime
  -- the table of doubles and the residues; the classes and the chunks
  refine resid_then C.hDbl C.hResid C.hResidues hr (fun r₁ μ₁ hresid => ?_) (by omega)
  refine classes_then C.hClasses C.hChunks hr hv.cap_pos hresid.rab
    (fun r₂ μ₂ hclass => ?_) (by omega)
  -- NumInst := NumPieces * NumChunks
  have hcount := hlim.count
  have hm : (X.m : ℤ) = (X.h : ℤ) * X.chunkCount := by
    rw [HostData.m]
    push_cast
    rfl
  have hpos : (0 : ℤ) ≤ (X.h : ℤ) * X.chunkCount := by positivity
  light_set (X.m : ℕ) using hm
  -- the result is pLoop(…)
  light_call (Meets.of_body (Q := fun r μ' => r = bit (X.found X.m) ∧
      Kept μ₂ μ' (hostAddr x X fr).x) C.hLoop
    (hostLoop_spec C.loop ⟨hv, hr.leAB, hr.leBC, hr.leAC⟩ (hostMem_of hr hresid hclass)
      (hostLay_of hr (hr.chunkCount_le hv.cap_pos)) hlim)) using hostLoopArgs, hostAddr
    with r μ₃ ⟨rfl, hkept⟩
  refine ⟨rfl, fun c hc => ?_⟩
  have hcls : fr ≤ aCls X x.U fr := by
    have := host_places X x.U fr
    omega
  exact (hkept c (lt_of_lt_of_le hc hfr)).trans ((hclass.same c (Or.inl (by omega))).trans
    (hresid.same c (Or.inl hc)))

end Light.Sec3

end
end

section

/-!
# The host of Theorem 17: the parameters and the small case

The first part of the host procedure `et17` (Exact Triangle by Theorem 17) computes `D`, `g` and
`s = ⌊√D⌋` and tests whether `n` is small (`et17Params_spec`).  If it is, the host calls the brute
force (`et17Small_spec`; proof of Theorem 19: "smaller instances are solved by brute force").
-/

public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {P₀ R : Program} {ν : Et17Nums} {Tn : List ℕ → ℕ} {need : List ℕ → Need}
  {Dfun Gfun tD tG wD wG : ℕ → ℕ} {lim : Limits} {d : ℕ}

/-- **The first part of et17**: the parameters, and whether n is small.  No cell changes. -/
theorem et17Params_spec (C : Et17Ctx P₀ R ν Tn need Dfun Gfun tD tG wD wG) (x : TriInst)
    (μ : ℕ → ℤ) (fr : ℕ) (hpre : x.Pre μ fr)
    (hok : (hostNeed Dfun Gfun wD wG need x.n x.U).Ok lim fr d) :
    Ends lim (P₀ ++ R) d (et17Params ν) ⟨frame (et17Loc0 x fr), μ⟩
      (tD x.n + tG (Dfun x.n) + (18 * Nat.sqrt (Dfun x.n) + 12) + 40)
      fun σ' => σ' = ⟨frame (et17LocA x fr (Dfun x.n) (Gfun (Dfun x.n))), μ⟩ := by
  have hn := hpre.n_pos
  have hDpos := C.D_pos x.n hn
  unfold hostNeed at hok
  have hdepth := hok.depth
  simp only [hostNeedAt] at hdepth
  generalize hD : Dfun x.n = D at *
  generalize hg : Gfun D = g at *
  -- The numbers that this part forms fit in a word.
  have hwD : ((wD x.n : ℕ) : ℤ) ≤ lim.word := le_word_of_le_hostWord hok
  have hwG : ((wG D : ℕ) : ℤ) ≤ lim.word := le_word_of_le_hostWord hok
  have hsqrt : ((3 * D + 4 : ℕ) : ℤ) ≤ lim.word := le_word_of_le_hostWord hok
  have h16 : ((16 : ℕ) : ℤ) ≤ lim.word := le_word_of_le_hostWord hok
  unfold et17Params et17Loc0 et17LocA
  -- D := Dfun(n); g := Gfun(D)
  light_call (C.dProc lim d x.n μ hn hok.space hwD (by omega)) with _ μ ⟨rfl, rfl⟩
  rw [hD]
  light_call (C.gProc lim d D μ hDpos hok.space hwG (by omega)) with _ μ ⟨rfl, rfl⟩
  rw [hg]
  -- s := sqrt(D)
  light_call (sqrt_meets (K := D) C.hSqrt μ hsqrt) with _ μ ⟨rfl, rfl⟩
  -- the four tests: D < 16, n < D, g < 1, s < g
  refine Ends.block ⟨by simp; omega, ?_⟩
  by_cases hD16 : D < 16 <;> by_cases hnD : x.n < D <;> by_cases hg0 : g = 0 <;>
    by_cases hsg : Nat.sqrt D < g <;> simp [update_frame_setLocal, SmallCase, hD16, hnD, hg0, hsg]

open Et17 in
/-- **The small case**: the call of the brute force. -/
theorem et17Small_spec (C : Et17Ctx P₀ R ν Tn need Dfun Gfun tD tG wD wG) (x : TriInst)
    (μ : ℕ → ℤ) (fr D g a b : ℕ) (hpre : x.Pre μ fr)
    (hok : (hostNeedAt a b need x.n x.U D g).Ok lim fr d) :
    Ends lim (P₀ ++ R) d (.call ν.pBrute [v Size, v Bound, v AdrAB, v AdrBC, v AdrAC, v Free] 0)
      ⟨frame (et17LocA x fr D g), μ⟩ (tBrute x.n + 8)
      fun σ' => etTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  have hbrute : (bruteNeed x.n x.U).Ok lim fr (d + 1) :=
    hok.mono (by simp only [bruteNeed, hostNeedAt, hostWord]; omega)
      (by simp only [bruteNeed]; omega) (by simp only [bruteNeed, hostNeedAt]; omega)
  have hdepth := hok.depth
  simp only [hostNeedAt] at hdepth
  refine Ends.callTo (brute_meets C.hBrute C.loop.scan x μ fr hpre hbrute) ?_ (by simp [et17LocA])
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨by simp [et17LocA], fun _ _ => rfl⟩

end Light.Sec3

end
end

section

/-!
# The host of Theorem 17: the prime, the sizes, the addresses

This file proves the specification of the second part of the host procedure `et17` (Exact Triangle
by Theorem 17), which chooses the prime and computes the sizes and the addresses of the arrays:
five calls (`et17Sizes_spec`) and then seventeen assignments (`et17Addr_spec`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-- **The sizes and the addresses.**  Of the locals that are set before, only Size, Free, ParD,
ThePrime, Cap and Bits are read. -/
theorem et17Addr_spec {μ : ℕ → ℤ} (x : TriInst) (X : HostData) {fr : ℕ} {g s : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (htop : aFr X x.U fr ≤ lim.space) :
    Ends lim P d et17Addr
      ⟨frame [(X.n : ℤ), (x.U : ℤ), (x.ab : ℤ), (x.bc : ℤ), (x.ac : ℤ), (fr : ℤ), (X.D : ℤ), g, s,
        (X.p : ℤ), (X.cap : ℤ), (X.q : ℤ), (X.h : ℤ), ((bitLen x.U : ℕ) : ℤ), 0, 0, 0, 0, 0, 0, 0,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], μ⟩
      et17Addr.blockCost fun σ' => σ' = ⟨frame (Et17.locals x X fr g s 0 0), μ⟩ := by
  have hplaces := host_places X x.U fr
  have hsquare : (0 : ℤ) ≤ (X.n : ℤ) * X.n := by positivity
  have harea : (0 : ℤ) ≤ (X.n : ℤ) * X.D := by positivity
  unfold et17Addr
  -- SizeSq := Size * Size ; Area := Size * ParD ; Room := SizeSq + ThePrime
  light_set (X.n * X.n : ℕ)
  light_set (X.n * X.D : ℕ)
  light_set (X.n * X.n + X.p : ℕ)
  -- ResAB := Free + (Bits + 1) ; ResBC := ResAB + SizeSq ; ResAC := ResBC + SizeSq
  light_set (aRab X x.U fr)
  light_set (aRbc X x.U fr)
  light_set (aRac X x.U fr)
  -- Cls := ResAC + SizeSq ; Cur := Cls + (ThePrime + 1) ; Rows := Cur + ThePrime
  light_set (aCls X x.U fr)
  light_set (aCur X x.U fr)
  light_set (aQi X x.U fr)
  -- Cols := Rows + SizeSq ; TabR := Cols + SizeSq ; TabL := TabR + Room ; TabW := TabL + Room
  light_set (aQj X x.U fr)
  light_set (aCr X x.U fr)
  light_set (aCl X x.U fr)
  light_set (aCw X x.U fr)
  -- MatX := TabW + Room ; MatY := MatX + Area ; AdrOut := MatY + Area
  light_set (aX X x.U fr)
  light_set (aY X x.U fr)
  light_set (aOut X x.U fr)
  -- SolverFree := AdrOut + Cap
  light_set (aFr X x.U fr)
  rfl

/-- What the second part uses: the parameters are not small, and the limits allow for one more
level of calls, for the arrays and for the numbers that the four small procedures form. -/
structure SizesReady (lim : Limits) (d : ℕ) (x : TriInst) (fr D g : ℕ) : Prop where
  one_le_D : 1 ≤ D
  one_le_g : 1 ≤ g
  one_le_piece : 1 ≤ pieceSizeNat D g
  depth : d < lim.depth
  top : aFr (hostData x D g) x.U fr ≤ lim.space
  wordCap : ((4 * x.n ^ 4 + D + 2 : ℕ) : ℤ) ≤ lim.word
  wordPiece : ((Nat.sqrt D + g + 1 : ℕ) : ℤ) ≤ lim.word
  wordPieces : ((x.n + pieceSizeNat D g + 1 : ℕ) : ℤ) ≤ lim.word
  wordBits : ((2 * x.U + 2 : ℕ) : ℤ) ≤ lim.word

/-- The need of the host provides what the second part uses. -/
theorem sizesReady_of {need : List ℕ → Need} {x : TriInst} {fr D g a b : ℕ}
    (hbig : BigCase x.n D g) (hok : (hostNeedAt a b need x.n x.U D g).Ok lim fr d) :
    SizesReady lim d x fr D g := by
  have hD16 : 16 ≤ D := hbig.sixteen_le
  have hg1 : 1 ≤ g := hbig.one_le_g
  have hsqrt : 4 ≤ Nat.sqrt D := Nat.le_sqrt.2 (by omega)
  have hdepth := hok.depth
  have hcells := hok.cells
  have htop := aFr_le (x := x) (g := g) hD16 fr
  simp only [hostNeedAt] at hdepth hcells
  exact
    { one_le_D := by omega
      one_le_g := hg1
      one_le_piece := (Nat.lt_ceilDiv_iff hg1).2 (by omega)
      depth := by omega
      top := by omega
      wordCap := le_word_of_le_hostWord hok
      wordPiece := le_word_of_le_hostWord hok
      wordPieces := le_word_of_le_hostWord hok
      wordBits := le_word_of_le_hostWord hok }

/-- **The second part of et17**: the prime, the sizes and the addresses are in the locals; only
cells from the free pointer on have changed. -/
theorem et17Sizes_spec {P₀ R : Program} {ν : Et17Nums} {Tn : List ℕ → ℕ} {need : List ℕ → Need}
    {Dfun Gfun tD tG wD wG : ℕ → ℕ} (C : Et17Ctx P₀ R ν Tn need Dfun Gfun tD tG wD wG)
    (x : TriInst) (μ : ℕ → ℤ) (fr D g a b : ℕ) (hpre : x.Pre μ fr)
    (hbig : BigCase x.n D g) (hok : (hostNeedAt a b need x.n x.U D g).Ok lim fr d) :
    Ends lim (P₀ ++ R) d (et17Sizes ν) ⟨frame (et17LocA x fr D g), μ⟩
      (chooseTime x.n x.U D + tQueryCapNat x.n D + tCeilDiv (Nat.sqrt D) g +
        tCeilDiv x.n (pieceSizeNat D g) + tBitLen x.U + 120)
      fun σ' => ∃ μ', σ' = ⟨frame (et17LocB x fr D g), μ'⟩ ∧ Kept μ μ' fr := by
  have hr := sizesReady_of (x := x) hbig hok
  have hdepth := hr.depth
  unfold et17Sizes et17LocA
  rw [if_neg (not_smallCase_iff.2 hbig)]
  -- ThePrime := pChoose(Size, Bound, AdrAB, AdrBC, AdrAC, ParD, Free)
  light_call (choosePrime_meets C.hChoose C.ch (choosePre_of_ok hpre hok)) with _ μ₁ ⟨rfl, hμ₁⟩
  -- Cap := pCap(Size, ParD)
  light_call (queryCapNat_meets C.hCap hr.one_le_D hr.wordCap) with _ μ₁ ⟨rfl, rfl⟩
  -- PieceLen := pCeil(RootD, ParG)
  light_call (ceilDiv_meets C.hCeil hr.one_le_g hr.wordPiece) with _ μ₁ ⟨rfl, rfl⟩
  -- NumPieces := pCeil(Size, PieceLen)
  light_call (ceilDiv_meets C.hCeil hr.one_le_piece hr.wordPieces) using pieceSizeNat
    with _ μ₁ ⟨rfl, rfl⟩
  -- Bits := pBitLen(Bound)
  light_call (bitLen_meets C.hBitLen hr.wordBits) with _ μ₁ ⟨rfl, rfl⟩
  -- the sizes and the addresses
  refine (et17Addr_spec x (hostData x D g) hok.space hr.top).mono (by simp [et17Addr]; omega) ?_
  rintro _ rfl
  exact ⟨μ₁, rfl, fun c hc => hμ₁ c (Or.inl hc)⟩

end Light.Sec3

end
end

section

/-!
# The host of Theorem 17: the time of a run is within the worst case

The host procedure `et17` (Exact Triangle by Theorem 17) first computes the parameters, chooses the
prime and computes the sizes.  The time of what follows (the table of doubles, the residues, the
classes, the chunks and the loop over the instances; `hostRunTime`) depends on the data: the prime,
the number of chunks, the scans.  Here it is bounded by the corresponding summands of `hostMain`,
which depend on `n`, `U`, `D` and `g` only (`hostRunTime_le`).

* The prime is at most `√D` (`hostData_p_le`), and there are at most `4ng` instances and no more
  chunks than instances (`hostData_m_le`, `HostTime.chunkCount_le_m`).
* An instance has a piece of at most `q = ⌈s/g⌉` vertices, where `s = ⌊√D⌋`, and at most `⌊n²/√D⌋`
  query pairs, so its time without the scans is at most the worst case (`HostTime.instance_le`).
* All scans but one fail, and a failed scan belongs to a false positive of the chosen prime.  The
  proof of Theorem 17 bounds their number (`F_le_falsePositiveBound`).
-/

public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-- The number of false positives of the chosen prime is at most `falsePositiveBound`. -/
theorem F_le_falsePositiveBound {x : TriInst} {μ : ℕ → ℤ} {fr D g : ℕ} (hpre : x.Pre μ fr)
    (h : BigCase x.n D g) :
    (triOf x.n x.AB x.BC x.AC).F (chosenPrime x.n D x.AB x.BC x.AC)
      ≤ falsePositiveBound x.n x.U D :=
  Nat.le_floor (F_chosenPrime_le h.sixteen_le h.le_n hpre.U_pos hpre.leAB hpre.leBC hpre.leAC)

namespace HostTime

/-! ## One instance -/

/-- Writing the two matrices of an instance takes longer for a longer piece. -/
private theorem tWrites_mono (n D : ℕ) {a b : ℕ} (h : a ≤ b) : tWrites n D a ≤ tWrites n D b := by
  unfold tWrites tWriteX tWriteY
  gcongr

/-- The time of the solver on an instance with at most `cap` query pairs is at most `supTime`, its
largest time on such instances. -/
private theorem le_supTime (Tn : List ℕ → ℕ) (n D : ℕ) {w cap : ℕ} (h : w ≤ cap) :
    Tn [n, D, w] ≤ supTime Tn n D cap :=
  Finset.le_sup (f := fun w => Tn [n, D, w]) (Finset.mem_range.2 (by omega))

/-- The time of an instance with a piece of `len ≤ q` vertices, `w ≤ cap` query pairs and `execs`
scans is at most the worst case for `q` and `cap` plus the time of the scans. -/
private theorem instance_le (Tn : List ℕ → ℕ) (n D execs : ℕ) {len q w cap : ℕ} (hlen : len ≤ q)
    (hw : w ≤ cap) :
    tWrites n D len + Tn [n, D, w] + tScanPairs w len execs
      ≤ tWrites n D q + supTime Tn n D cap + tAnswers cap + tScanCall q * execs := by
  have hwrites := tWrites_mono n D hlen
  have hsolver := le_supTime Tn n D hw
  have hanswers : tAnswers w ≤ tAnswers cap := by
    unfold tAnswers
    gcongr
  have hscans : tScanCall len * execs ≤ tScanCall q * execs := by
    unfold tScanCall tScan
    gcongr
  unfold tScanPairs
  omega

/-- A sum of `m ≤ M` terms `f t ≤ A + B e(t)` is at most `M A + B E` if the `e(t)` add up to at most
`E`. -/
private theorem sum_le_mul_add {m M A B E : ℕ} {f e : ℕ → ℕ} (hf : ∀ t < m, f t ≤ A + B * e t)
    (hm : m ≤ M) (he : ∑ t ∈ Finset.range m, e t ≤ E) :
    ∑ t ∈ Finset.range m, f t ≤ M * A + B * E :=
  calc ∑ t ∈ Finset.range m, f t ≤ ∑ t ∈ Finset.range m, (A + B * e t) :=
        Finset.sum_le_sum fun t ht => hf t (Finset.mem_range.1 ht)
    _ = m * A + B * ∑ t ∈ Finset.range m, e t := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          Finset.mul_sum]
    _ ≤ M * A + B * E := Nat.add_le_add (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_left _ he)

/-! ## The data of a run -/

variable {x : TriInst} {μ : ℕ → ℤ} {fr D g : ℕ}

/-- There are at most as many chunks as instances. -/
private theorem chunkCount_le_m {X : HostData} (hv : X.Valid) : X.chunkCount ≤ X.m := by
  have hn := hv.n_pos
  have hq := hv.q_pos
  have hpieces : 1 ≤ X.h := by
    rw [HostData.h, Nat.ceilDiv_eq_add_pred_div, Nat.le_div_iff_mul_le (by omega)]
    omega
  rw [HostData.m]
  exact Nat.le_mul_of_pos_left _ hpieces

/-- All scans but one fail, and there are at most `falsePositiveBound` failed scans. -/
private theorem sum_execs_le_falsePositiveBound (hpre : x.Pre μ fr) (hbig : BigCase x.n D g) :
    ∑ t ∈ Finset.range (hostData x D g).m, (hostData x D g).execs t
      ≤ falsePositiveBound x.n x.U D + 1 :=
  (hostData x D g).sum_execs_le.trans (Nat.add_le_add_right
    ((HostData.sum_fails_le (hostData_valid hpre hbig)).trans
      (F_le_falsePositiveBound hpre hbig)) 1)

end HostTime

open HostTime

variable {x : TriInst} {μ : ℕ → ℤ} {fr D g : ℕ}

/-- The time of the loop over the instances is within its bound.  Both sides are a sum over the
instances plus the same constant; the piece of an instance has `min q (n - c₀)` vertices. -/
private theorem tHostLoop_le (hpre : x.Pre μ fr) (hbig : BigCase x.n D g) (Tn : List ℕ → ℕ) :
    tHostLoop Tn (hostData x D g) ≤ hostLoopBound Tn x.n x.U D g :=
  Nat.add_le_add_right (sum_le_mul_add
    (fun _ ht => instance_le Tn x.n D _ (Nat.min_le_left _ _) ((hostData x D g).w_le_cap ht))
    (hostData_m_le hbig) (sum_execs_le_falsePositiveBound hpre hbig)) 14

/-- **The time of a run after the choice of the prime is within the worst case.** -/
theorem hostRunTime_le (hpre : x.Pre μ fr) (hbig : BigCase x.n D g) (Tn : List ℕ → ℕ) :
    hostRunTime Tn (hostData x D g) x.U
      ≤ tDblTable (bitLen x.U) + 3 * tResidues (x.n * x.n) (bitLen x.U)
        + tClasses x.n (Nat.sqrt D) + tChunks (Nat.sqrt D) (4 * x.n * g)
        + hostLoopBound Tn x.n x.U D g + 80 := by
  have hprime : (hostData x D g).p ≤ Nat.sqrt D := hostData_p_le x g hbig.sixteen_le
  have hchunks : (hostData x D g).chunkCount ≤ 4 * x.n * g :=
    (chunkCount_le_m (hostData_valid hpre hbig)).trans (hostData_m_le hbig)
  have hloop := tHostLoop_le hpre hbig Tn
  have hn : (hostData x D g).n = x.n := rfl
  unfold hostRunTime
  rw [hn]
  unfold tClasses tChunks
  omega

end Light.Sec3

end
end

section

/-!
# The host of Theorem 17: et17 decides Exact Triangle

The three parts of the host procedure `et17` (Exact Triangle by Theorem 17) and the small case are
put together (`et17_spec`).  Correctness is `HostData.found_m`: a zero triangle is found if and only
if there is one.
-/

public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

/-- **et17 decides Exact Triangle.**  In every program `P₀ ++ R` that satisfies the context
`Et17Ctx` (it holds the solver, the procedures of the host and the two parameter procedures), on an
instance with `x.Pre μ fr` and within limits that allow for `hostNeed`, the body of et17 ends within
`hostTime` steps in a state that satisfies `etTask.Post`. -/
theorem et17_spec {P₀ R : Program} {ν : Et17Nums} {Tn : List ℕ → ℕ} {need : List ℕ → Need}
    {Dfun Gfun tD tG wD wG : ℕ → ℕ} (C : Et17Ctx P₀ R ν Tn need Dfun Gfun tD tG wD wG)
    {lim : Limits} {d : ℕ} (x : TriInst) (μ : ℕ → ℤ) (fr : ℕ) (hpre : x.Pre μ fr)
    (hok : (hostNeed Dfun Gfun wD wG need x.n x.U).Ok lim fr d) :
    Ends lim (P₀ ++ R) d (et17Body ν) ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, fr], μ⟩
      (hostTime Dfun Gfun tD tG Tn x.n x.U) fun σ' => etTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  have hparams := et17Params_spec C x μ fr hpre hok
  have hone : (1 : ℤ) ≤ lim.word := by
    have hword := hok.word
    simp only [hostNeed, hostNeedAt, hostWord] at hword
    omega
  rw [← frame_append_zeros [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, fr] 29]
  unfold hostNeed at hok
  unfold et17Body hostTime hostSetup
  generalize Dfun x.n = D at *
  generalize Gfun D = g at *
  -- the parameters
  refine Ends.next _ (hparams.mono le_rfl ?_) (by omega)
  rintro _ rfl
  -- if n is small: the brute force
  by_cases hs : SmallCase x.n D g
  · rw [if_pos hs]
    exact Ends.iteLast (fun _ => (et17Small_spec C x μ fr D g _ _ hpre hok).mono
      (by simp; omega) fun _ h => h) (fun h => absurd (by simp [et17LocA, hs]) h) (by simp; omega)
  rw [if_neg hs]
  refine Ends.iteLast (fun h => absurd h (by simp [et17LocA, hs])) (fun _ => ?_) (by simp; omega)
  -- otherwise: the sizes, then the tables and the loop over the instances
  have hbig := not_smallCase_iff.1 hs
  have htime := hostRunTime_le hpre hbig Tn
  refine Ends.next _ ((et17Sizes_spec C x μ fr D g _ _ hpre hbig hok).mono le_rfl ?_)
    (by unfold hostMain; simp; omega)
  rintro _ ⟨μ', rfl, hk⟩
  refine (et17Tables_spec C x μ' fr D g _ _ (hpre.keep hk) hbig hok).mono
    (by unfold hostMain; simp; omega) ?_
  rintro σ'' ⟨hresult, hk'⟩
  refine ⟨?_, fun a ha => (hk' a ha).trans (hk a ha)⟩
  rw [hresult, HostData.found_m (hostData_valid hpre hbig), ← flag_eq_bit]
  exact flag_congr (hasZero_iff x.n x.AB x.BC x.AC)

end Light.Sec3

end
end

section

/-!
# The host of Theorem 17: the program, assembled

The procedures of the host are appended to a program `P₀` that already holds a solver of
Lop-AE-SparseTri and the two procedures that compute the parameters `D` and `g`.  This file has the
list of the procedures (`et17Procs`), their numbers (`et17NumsAt`), the proof that the program so
obtained is the context that the top procedure assumes (`et17Ctx_assembled`), and the
result: the host solves Exact Triangle (`et17_solves`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-- The numbers of the procedures of Strassen's algorithm, if the list of the procedures of the host
starts at the number `o`. -/
def strNumsAt (o : ℕ) : StrNums := ⟨o + 12, o + 13, o + 14, o + 15, o + 16⟩

/-- The numbers of the procedures that countPrime calls. -/
def cpNumsAt (o : ℕ) : CpNums := ⟨o + 5, o + 6, o + 7, o + 8, o + 9, o + 10, o + 11, strNumsAt o⟩

/-- The numbers of the procedures that choosePrime calls. -/
def chNumsAt (o : ℕ) : ChNums := ⟨o + 3, o + 4, o + 17, cpNumsAt o, o, o + 28⟩

/-- The numbers of the procedures that the top procedure calls: `pS` is the solver, `pD` and `pG`
compute the parameters. -/
def et17NumsAt (pS pD pG o : ℕ) : Et17Nums where
  pD := pD
  pG := pG
  pSqrt := o
  pBrute := o + 2
  pScan := o + 1
  pChoose := o + 18
  pCap := o + 19
  pCeil := o + 20
  pBitLen := o + 4
  pDbl := o + 5
  pResid := o + 6
  pResidues := o + 7
  pClasses := o + 21
  pChunks := o + 22
  pLoop := o + 26
  pS := pS
  pWriteX := o + 23
  pWriteY := o + 24
  pScanPairs := o + 25
  ch := chNumsAt o

/-- The procedures of the host: procedure number `i` of this list gets the number `o + i`.  The top
procedure has the number `o + 27`; behind it stands the sieve of Eratosthenes, which `primes`
calls. -/
def et17Procs (pS pD pG o : ℕ) : Program :=
  let ν := et17NumsAt pS pD pG o
  [sqrtBody,                                                -- 0
    scanBody,                                               -- 1
    bruteBody ν.pScan,                                      -- 2
    primesBody ν.ch.pSqrt ν.ch.pSieve,                      -- 3
    bitLenBody,                                             -- 4
    dblTableBody,                                           -- 5
    residBody,                                              -- 6
    residuesBody ν.pResid,                                  -- 7
    spreadTableBody,                                        -- 8
    szTableBody,                                            -- 9
    buildZBody,                                             -- 10
    countZeroBody,                                          -- 11
    vlinBody,                                               -- 12
    cconvBody,                                              -- 13
    fillBody,                                               -- 14
    phaseBody ν.ch.cp.str,                                  -- 15
    strBody ν.ch.cp.str,                                    -- 16
    countPrimeBody ν.ch.cp,                                 -- 17
    choosePrimeBody ν.ch,                                   -- 18
    queryCapNatBody,                                              -- 19
    ceilDivBody,                                            -- 20
    classesBody,                                            -- 21
    chunksBody,                                             -- 22
    writeXBody,                                             -- 23
    writeYBody,                                             -- 24
    scanPairsBody ν.pScan,                                  -- 25
    hostLoopBody pS ν.pWriteX ν.pWriteY ν.pScanPairs,       -- 26
    et17Body ν,                                             -- 27
    sieveBody]                                              -- 28

variable {P₀ : Program} {pS pD pG : ℕ} {Tn : List ℕ → ℕ} {need : List ℕ → Need}
  {Dfun Gfun tD tG wD wG : ℕ → ℕ}

/-- **The context of the top procedure**, in the assembled program with anything appended to
it. -/
theorem et17Ctx_assembled (hsol : SolvesN lopDetectTask P₀ pS Tn need)
    (hD : ∀ R, ParamProc (P₀ ++ R) pD Dfun tD wD) (hG : ∀ R, ParamProc (P₀ ++ R) pG Gfun tG wG)
    (hpos : ∀ n, 1 ≤ n → 1 ≤ Dfun n) (R : Program) :
    Et17Ctx P₀ (et17Procs pS pD pG P₀.length ++ R) (et17NumsAt pS pD pG P₀.length) Tn need Dfun Gfun
      tD tG wD wG := by
  -- Procedure number `i` of the list.
  have L : ∀ {i : ℕ} {body : Stmt}, (et17Procs pS pD pG P₀.length)[i]? = some body →
      (P₀ ++ (et17Procs pS pD pG P₀.length ++ R))[P₀.length + i]? = some body :=
    fun h => getElem?_append_append R h
  exact
    { loop := ⟨hsol, L rfl, L rfl, L rfl, L rfl⟩
      hLoop := L rfl
      hSqrt := L (i := 0) rfl
      hBrute := L rfl
      hChoose := L rfl
      ch := ⟨L rfl, L rfl, L rfl,
        ⟨L rfl, L rfl, L rfl, L rfl, L rfl,
          L rfl, L rfl,
          ⟨L rfl, L rfl, L rfl, L rfl, L rfl⟩⟩,
        ⟨L (i := 0) rfl, L rfl⟩⟩
      hCap := L rfl
      hCeil := L rfl
      hBitLen := L rfl
      hDbl := L rfl
      hResid := L rfl
      hResidues := L rfl
      hClasses := L rfl
      hChunks := L rfl
      dProc := hD _
      gProc := hG _
      D_pos := hpos }

/-- **The host of Theorem 17 as a solver of Exact Triangle**: from a solver of Lop-AE-SparseTri and
two procedures that compute the parameters, in one program `P₀`, the appended procedures make a
solver of Exact Triangle with the time `hostTime` and the need `hostNeed`. -/
theorem et17_solves (hsol : SolvesN lopDetectTask P₀ pS Tn need)
    (hD : ∀ R, ParamProc (P₀ ++ R) pD Dfun tD wD) (hG : ∀ R, ParamProc (P₀ ++ R) pG Gfun tG wG)
    (hpos : ∀ n, 1 ≤ n → 1 ≤ Dfun n) :
    Solves etTask (P₀ ++ et17Procs pS pD pG P₀.length) (P₀.length + 27)
      (hostTime Dfun Gfun tD tG Tn) (hostNeed Dfun Gfun wD wG need) := by
  refine ⟨et17Body (et17NumsAt pS pD pG P₀.length), ?_, fun R lim d x μ fr hpre hok => ?_⟩
  · have htop := getElem?_append_append (P₀ := P₀) (B := et17Procs pS pD pG P₀.length) [] (i := 27)
      rfl
    rwa [List.append_nil] at htop
  · rw [List.append_assoc]
    exact et17_spec (et17Ctx_assembled hsol hD hG hpos R) x μ fr hpre hok

end Light.Sec3

end
end

section

/-!
# All-edges host: the top procedures

The host of all-edges Exact Triangle has two procedures above the loop.

* aeTop(n, U, ab, bc, ac, out, fr) fills the `n²` flags with 0, puts the address `out` into the cell
  `fr`, and calls aeCore with the free pointer `fr + 1`.
* aeCore(n, U, ab, bc, ac, fr) is et17 with the loop of the all-edges form; the address of the flags
  is read from the cell `fr - 1`.  The first two parts of et17 (the parameters; the prime, the sizes
  and the addresses) are used unchanged, with their specifications.  In the small case aeCore calls
  the all-edges brute force.

The procedures of the host of Theorem 17 stay in the program, so that its context `Et17Ctx` holds and
the specifications of the parts can be used.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

open Et17 in
/-- The third part of aeCore: the residues, the classes, the chunks, and the loop over the
instances, which gets the address of the flags from the cell below the free pointer. -/
def aeTables (ν : Et17Nums) (pAELoop : ℕ) : Stmt :=
  .call ν.pDbl [v Free, v ThePrime, v Bits] Small ;;
  .call ν.pResidues [v AdrAB, v ResAB, v SizeSq, v Free, v Bits] Small ;;
  .call ν.pResidues [v AdrBC, v ResBC, v SizeSq, v Free, v Bits] Small ;;
  .call ν.pResidues [v AdrAC, v ResAC, v SizeSq, v Free, v Bits] Small ;;
  .call ν.pClasses [v ResAB, v Size, v ThePrime, v Cls, v Cur, v Rows, v Cols] Small ;;
  .call ν.pChunks [v Cls, v ThePrime, v Cap, v TabR, v TabL, v TabW] NumChunks ;;
  .set NumInst (v NumPieces *' v NumChunks) ;;
  .call pAELoop [v Size, v ParD, v ThePrime, v PieceLen, v NumChunks, v NumInst, v AdrAB, v AdrBC,
    v AdrAC, v ResAC, v ResBC, v Rows, v Cols, v TabR, v TabL, v TabW, v MatX, v MatY, v AdrOut,
    v SolverFree, M (v Free -' k 1)] 0

open Et17 in
/-- aeCore(n, U, ab, bc, ac, fr), with the address of the flags in the cell fr - 1. -/
def aeCoreBody (ν : Et17Nums) (pAEBrute pAELoop : ℕ) : Stmt :=
  et17Params ν ;;
  .ite (v Small =' k 1)
    (.call pAEBrute [v Size, v Bound, v AdrAB, v AdrBC, v AdrAC, M (v Free -' k 1), v Free] 0)
    (et17Sizes ν ;; aeTables ν pAELoop)

/-- aeTop(n, U, ab, bc, ac, out, fr). -/
def aeTopBody (pFill pCore : ℕ) : Stmt :=
  .call pFill [v 5, v 0 *' v 0, k 0] 7 ;;
  .store (v 6) (v 5) ;;
  .call pCore [v 0, v 1, v 2, v 3, v 4, v 6 +' k 1] 7 ;;
  .set 0 (k 0)

/-! ## Time -/

/-- A bound on the time of the loop over the instances: at most 4ng instances, with pieces of at
most q vertices and at most cap query pairs, and at most falsePositiveBound + n² scans. -/
noncomputable def aeLoopBound (Tn : List ℕ → ℕ) (n U D g : ℕ) : ℕ :=
  4 * n * g *
      (tWrites n D (pieceSizeNat D g) + supTime Tn n D (queryCapNat n D)
        + tAEAnswers (queryCapNat n D))
    + (tScanCall (pieceSizeNat D g) + 20) * (falsePositiveBound n U D + n * n) + 14

/-- The time of aeCore after the tests, if n is not small. -/
noncomputable def aeHostMain (Tn : List ℕ → ℕ) (n U D g : ℕ) : ℕ :=
  chooseTime n U D + tQueryCapNat n D + tCeilDiv (Nat.sqrt D) g + tCeilDiv n (pieceSizeNat D g)
    + tBitLen U + tDblTable (bitLen U) + 3 * tResidues (n * n) (bitLen U) + tClasses n (Nat.sqrt D)
    + tChunks (Nat.sqrt D) (4 * n * g) + aeLoopBound Tn n U D g + 300

/-- A bound on the time of aeCore in the worst case. -/
noncomputable def aeCoreTime (Dfun Gfun tD tG : ℕ → ℕ) (Tn : List ℕ → ℕ) (n U : ℕ) : ℕ :=
  hostSetup tD tG n (Dfun n) +
    if SmallCase n (Dfun n) (Gfun (Dfun n)) then tAEBrute n + 20
    else aeHostMain Tn n U (Dfun n) (Gfun (Dfun n))

/-- **A bound on the time of the all-edges host.** -/
noncomputable def aeHostTime (Dfun Gfun tD tG : ℕ → ℕ) (Tn : List ℕ → ℕ) (n U : ℕ) : ℕ :=
  fillTime (n * n) + aeCoreTime Dfun Gfun tD tG Tn n U + 40

/-- The time of the third part of aeCore in a run. -/
def aeRunTime (Tn : List ℕ → ℕ) (X : HostData) (U : ℕ) : ℕ :=
  tDblTable (bitLen U) + 3 * tResidues (X.n * X.n) (bitLen U) + tClasses X.n X.p
    + tChunks X.p X.chunkCount + tAELoop Tn X + 80

/-- **The need of the all-edges host**: that of the host of Theorem 17, one more cell and one more
level of calls, and the product `n²`. -/
def aeHostNeed (Dfun Gfun wD wG : ℕ → ℕ) (need : List ℕ → Need) (n U : ℕ) : Need :=
  ⟨(hostNeed Dfun Gfun wD wG need n U).word + n * n,
    (hostNeed Dfun Gfun wD wG need n U).cells + 1,
    (hostNeed Dfun Gfun wD wG need n U).depth + 1⟩

/-! ## The context -/

/-- The context of aeTop: the context of et17, and the procedures of the all-edges host. -/
structure AECtx (P₀ R : Program) (ν : Et17Nums) (pAEBrute pAELoop pScanPairsAE pCore pFill : ℕ)
    (Tn : List ℕ → ℕ) (need : List ℕ → Need) (Dfun Gfun tD tG wD wG : ℕ → ℕ) : Prop where
  et : Et17Ctx P₀ R ν Tn need Dfun Gfun tD tG wD wG
  hScanPairsAE : (P₀ ++ R)[pScanPairsAE]? = some (scanPairsAEBody ν.pScan)
  hAELoop : (P₀ ++ R)[pAELoop]? = some (aeLoopBody ν.pS ν.pWriteX ν.pWriteY pScanPairsAE)
  hAEBrute : (P₀ ++ R)[pAEBrute]? = some (aeBruteBody ν.pScan)
  hCore : (P₀ ++ R)[pCore]? = some (aeCoreBody ν pAEBrute pAELoop)
  hFill : (P₀ ++ R)[pFill]? = some fillBody

variable {P₀ R : Program} {ν : Et17Nums} {pAEBrute pAELoop pScanPairsAE pCore pFill : ℕ}
  {Tn : List ℕ → ℕ} {need : List ℕ → Need} {Dfun Gfun tD tG wD wG : ℕ → ℕ}

/-- The context of the loop. -/
theorem AECtx.loop (C : AECtx P₀ R ν pAEBrute pAELoop pScanPairsAE pCore pFill Tn need Dfun Gfun tD
    tG wD wG) : AEHostCtx P₀ R ν.pS ν.pWriteX ν.pWriteY pScanPairsAE ν.pScan Tn need :=
  ⟨C.et.loop.sol, C.et.loop.writeX, C.et.loop.writeY, C.hScanPairsAE, C.et.loop.scan⟩

/-! ## The third part -/

open Et17 in
/-- **The third part of aeCore**: below the free pointer, the memory with the marks after all
instances.  The flags lie below the cell `fr` that holds their address, and they are 0. -/
theorem aeTables_spec (C : AECtx P₀ R ν pAEBrute pAELoop pScanPairsAE pCore pFill Tn need Dfun Gfun
    tD tG wD wG) {lim : Limits} {d : ℕ} (x : AEInst) (μ : ℕ → ℤ) (fr D g a b : ℕ)
    (hpre : x.Pre μ fr) (hcell : μ fr = x.out) (hzero : ∀ q < x.n * x.n, μ (x.out + q) = 0)
    (hbig : BigCase x.n D g) (hok : (hostNeedAt a b need x.n x.U D g).Ok lim (fr + 1) d) :
    Ends lim (P₀ ++ R) d (aeTables ν pAELoop) ⟨frame (et17LocB x.toTriInst (fr + 1) D g), μ⟩
      (aeRunTime Tn (hostData x.toTriInst D g) x.U)
      fun σ' => Kept (withMarks μ x.out (x.n * x.n)
        ((hostData x.toTriInst D g).marks (hostData x.toTriInst D g).m)) σ'.mem (fr + 1) := by
  have hpre' : x.toTriInst.Pre μ (fr + 1) := hpre.toPre.mono (by omega)
  have hr := ready_of hpre' hbig hok
  have hlim := hostLim_of_ok hbig hok
  have hv := hostData_valid hpre' hbig
  have hbo := hpre.belowOut
  have hAB := hpre.apartAB
  have hBC := hpre.apartBC
  have hAC := hpre.apartAC
  unfold et17LocB
  generalize hX : hostData x.toTriInst D g = X at hr hlim hv ⊢
  have hn : X.n = x.n := by rw [← hX]; rfl
  have hdepth := hr.depth
  have hplaces := host_places X x.U (fr + 1)
  have hfr : fr + 1 ≤ aX X x.U (fr + 1) := by omega
  unfold aeTables aeRunTime
  refine resid_then C.et.hDbl C.et.hResid C.et.hResidues hr (fun r₁ μ₁ hresid => ?_) (by omega)
  refine classes_then C.et.hClasses C.et.hChunks hr hv.cap_pos hresid.rab
    (fun r₂ μ₂ hclass => ?_) (by omega)
  -- below the free pointer nothing has changed
  have hsame : ∀ c < fr + 1, μ₂ c = μ c := fun c hc =>
    (hclass.same c (Or.inl (by omega))).trans (hresid.same c (Or.inl hc))
  -- NumInst := NumPieces * NumChunks
  have hcount := hlim.count
  have hm : (X.m : ℤ) = (X.h : ℤ) * X.chunkCount := by
    rw [HostData.m]
    push_cast
    rfl
  have hpos : (0 : ℤ) ≤ (X.h : ℤ) * X.chunkCount := by positivity
  light_set (X.m : ℕ) using hm
  -- the loop
  have hcell₂ : μ₂ fr = x.out := (hsame fr (by omega)).trans hcell
  have hzero₂ : ∀ q < X.n * X.n, μ₂ (x.out + q) = 0 := fun q hq => by
    rw [hn] at hq
    rw [hsame _ (by omega)]
    exact hzero q hq
  have hL : AEMarksLay X (hostAddr x.toTriInst X (fr + 1)) x.out := by
    have hnn : X.n * X.n = x.n * x.n := by rw [hn]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [hostAddr, Apart, hnn]
    all_goals try omega
  have hloop := aeLoop_spec C.loop ⟨hv, hr.leAB, hr.leBC, hr.leAC⟩ (hostMem_of hr hresid hclass)
    (hostLay_of hr (hr.chunkCount_le hv.cap_pos)) hlim hL hzero₂
  refine Ends.callTo (Meets.of_body (Q := fun _ μ' => Kept (aeBase X x.out μ₂ X.m) μ'
      (hostAddr x.toTriInst X (fr + 1)).x) C.hAELoop hloop) ?_ ?_ (by omega) (by simp; omega)
  · intro r μ₃ hkept c hc
    change μ₃ c = _
    rw [hkept c (by simp only [hostAddr]; omega)]
    simp only [aeBase, hn]
    unfold withMarks
    split_ifs
    · rfl
    · exact hsame c hc
  · constructor
    · intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [Expr.Safe]
      have htop := hr.top
      have hsp := hr.space
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      simp only [Limits.Addr]
      omega
    · simp [aeLoopArgs, hostAddr, setLocal, hcell₂]

/-! ## The time of a run -/

namespace AETime

private theorem tWrites_mono (n D : ℕ) {a b : ℕ} (h : a ≤ b) : tWrites n D a ≤ tWrites n D b := by
  unfold tWrites tWriteX tWriteY
  gcongr

private theorem le_supTime (Tn : List ℕ → ℕ) (n D : ℕ) {w cap : ℕ} (h : w ≤ cap) :
    Tn [n, D, w] ≤ supTime Tn n D cap :=
  Finset.le_sup (f := fun w => Tn [n, D, w]) (Finset.mem_range.2 (by omega))

/-- The time of one instance is at most the worst case plus the time of its scans. -/
private theorem instance_le (Tn : List ℕ → ℕ) (n D execs : ℕ) {len q w cap : ℕ} (hlen : len ≤ q)
    (hw : w ≤ cap) :
    tWrites n D len + Tn [n, D, w] + tScanPairsAE w len execs
      ≤ tWrites n D q + supTime Tn n D cap + tAEAnswers cap + (tScanCall q + 20) * execs := by
  have hwrites := tWrites_mono n D hlen
  have hsolver := le_supTime Tn n D hw
  have hanswers : tAEAnswers w ≤ tAEAnswers cap := by
    unfold tAEAnswers
    gcongr
  have hscans : (tScanCall len + 20) * execs ≤ (tScanCall q + 20) * execs := by
    unfold tScanCall tScan
    gcongr
  unfold tScanPairsAE
  omega

private theorem sum_le_mul_add {m M A B E : ℕ} {f e : ℕ → ℕ} (hf : ∀ t < m, f t ≤ A + B * e t)
    (hm : m ≤ M) (he : ∑ t ∈ Finset.range m, e t ≤ E) :
    ∑ t ∈ Finset.range m, f t ≤ M * A + B * E :=
  calc ∑ t ∈ Finset.range m, f t ≤ ∑ t ∈ Finset.range m, (A + B * e t) :=
        Finset.sum_le_sum fun t ht => hf t (Finset.mem_range.1 ht)
    _ = m * A + B * ∑ t ∈ Finset.range m, e t := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
          Finset.mul_sum]
    _ ≤ M * A + B * E := Nat.add_le_add (Nat.mul_le_mul_right _ hm) (Nat.mul_le_mul_left _ he)

private theorem chunkCount_le_m {X : HostData} (hv : X.Valid) : X.chunkCount ≤ X.m := by
  have hn := hv.n_pos
  have hq := hv.q_pos
  have hpieces : 1 ≤ X.h := by
    rw [HostData.h, Nat.ceilDiv_eq_add_pred_div, Nat.le_div_iff_mul_le (by omega)]
    omega
  rw [HostData.m]
  exact Nat.le_mul_of_pos_left _ hpieces

variable {x : TriInst} {μ : ℕ → ℤ} {fr D g : ℕ}

private theorem sum_aeExecs_le_bound (hpre : x.Pre μ fr) (hbig : BigCase x.n D g) :
    ∑ t ∈ Finset.range (hostData x D g).m, (hostData x D g).aeExecs t
      ≤ falsePositiveBound x.n x.U D + x.n * x.n :=
  (HostData.sum_aeExecs_le (hostData_valid hpre hbig)).trans
    (Nat.add_le_add_right (F_le_falsePositiveBound hpre hbig) _)

private theorem tAELoop_le (hpre : x.Pre μ fr) (hbig : BigCase x.n D g) (Tn : List ℕ → ℕ) :
    tAELoop Tn (hostData x D g) ≤ aeLoopBound Tn x.n x.U D g :=
  Nat.add_le_add_right (sum_le_mul_add
    (fun _ ht => instance_le Tn x.n D _ (Nat.min_le_left _ _) ((hostData x D g).w_le_cap ht))
    (hostData_m_le hbig) (sum_aeExecs_le_bound hpre hbig)) 14

/-- **The time of a run after the choice of the prime is within the worst case.** -/
theorem aeRunTime_le (hpre : x.Pre μ fr) (hbig : BigCase x.n D g) (Tn : List ℕ → ℕ) :
    aeRunTime Tn (hostData x D g) x.U
      ≤ tDblTable (bitLen x.U) + 3 * tResidues (x.n * x.n) (bitLen x.U)
        + tClasses x.n (Nat.sqrt D) + tChunks (Nat.sqrt D) (4 * x.n * g)
        + aeLoopBound Tn x.n x.U D g + 80 := by
  have hprime : (hostData x D g).p ≤ Nat.sqrt D := hostData_p_le x g hbig.sixteen_le
  have hchunks : (hostData x D g).chunkCount ≤ 4 * x.n * g :=
    (chunkCount_le_m (hostData_valid hpre hbig)).trans (hostData_m_le hbig)
  have hloop := tAELoop_le hpre hbig Tn
  have hn : (hostData x D g).n = x.n := rfl
  unfold aeRunTime
  rw [hn]
  unfold tClasses tChunks
  omega

end AETime

/-! ## The procedures -/

/-- An instance stays where it is if no cell below the free pointer changes. -/
theorem AEInst.Pre.keep {x : AEInst} {μ μ' : ℕ → ℤ} {fr : ℕ} (h : x.Pre μ fr)
    (hs : Kept μ μ' fr) : x.Pre μ' fr :=
  { h with toPre := h.toPre.keep hs }

/-- The free pointer may grow. -/
theorem AEInst.Pre.mono {x : AEInst} {μ : ℕ → ℤ} {fr fr' : ℕ} (h : x.Pre μ fr) (hfr : fr ≤ fr') :
    x.Pre μ fr' :=
  { h with toPre := h.toPre.mono hfr, belowOut := h.belowOut.trans hfr }

open Et17 in
/-- **aeCore writes the flags.** -/
theorem aeCore_spec (C : AECtx P₀ R ν pAEBrute pAELoop pScanPairsAE pCore pFill Tn need Dfun Gfun
    tD tG wD wG) {lim : Limits} {d : ℕ} (x : AEInst) (μ : ℕ → ℤ) (fr : ℕ) (hpre : x.Pre μ fr)
    (hcell : μ fr = x.out) (hzero : ∀ q < x.n * x.n, μ (x.out + q) = 0)
    (hok : (hostNeed Dfun Gfun wD wG need x.n x.U).Ok lim (fr + 1) d) :
    Ends lim (P₀ ++ R) d (aeCoreBody ν pAEBrute pAELoop)
      ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, (fr + 1 : ℕ)], μ⟩
      (aeCoreTime Dfun Gfun tD tG Tn x.n x.U) fun σ' =>
        Seg σ'.mem x.out (aeFlags x.n x.AB x.BC x.AC) ∧ KeptBut μ σ'.mem fr x.out (x.n * x.n) := by
  have hpre' : x.toTriInst.Pre μ (fr + 1) := hpre.toPre.mono (by omega)
  have hparams := et17Params_spec C.et x.toTriInst μ (fr + 1) hpre' hok
  have hone : (1 : ℤ) ≤ lim.word := by
    have hword := hok.word
    simp only [hostNeed, hostNeedAt, hostWord] at hword
    omega
  have hbo := hpre.belowOut
  rw [← frame_append_zeros [(x.n : ℤ), x.U, x.ab, x.bc, x.ac, ((fr + 1 : ℕ) : ℤ)] 29]
  unfold hostNeed at hok
  unfold aeCoreBody aeCoreTime hostSetup
  generalize Dfun x.n = D at *
  generalize Gfun D = g at *
  refine Ends.next _ (hparams.mono le_rfl ?_) (by omega)
  rintro _ rfl
  by_cases hs : SmallCase x.n D g
  · -- the small case: the brute force
    rw [if_pos hs]
    have hbrute : (aeBruteNeed x.n x.U).Ok lim (fr + 1) (d + 1) :=
      hok.mono (by simp only [aeBruteNeed, hostNeedAt, hostWord]; omega)
        (by simp only [aeBruteNeed]; omega) (by simp only [aeBruteNeed, hostNeedAt]; omega)
    have hdepth := hok.depth
    simp only [hostNeedAt] at hdepth
    have hcells := hok.cells
    refine Ends.iteLast (fun _ => ?_) (fun h => absurd (by simp [et17LocA, hs]) h) (by simp; omega)
    refine Ends.callTo (aeBrute_meets C.hAEBrute C.et.loop.scan x μ (fr + 1)
      (hpre.mono (by omega)) hbrute) ?_ ?_ (by omega) (by simp; omega)
    · rintro _ μ' ⟨hseg, hkept⟩
      exact ⟨hseg, fun c hc => hkept c ⟨by omega, hc.2⟩⟩
    · constructor
      · intro e he
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        have hsp := hok.space
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals simp [Expr.Safe, et17LocA]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        simp only [Limits.Addr]
        omega
      · simp [et17LocA, hcell]
  rw [if_neg hs]
  refine Ends.iteLast (fun h => absurd h (by simp [et17LocA, hs])) (fun _ => ?_) (by simp; omega)
  -- otherwise: the sizes, then the tables and the loop over the instances
  have hbig := not_smallCase_iff.1 hs
  have htime := AETime.aeRunTime_le hpre' hbig Tn
  refine Ends.next _ ((et17Sizes_spec C.et x.toTriInst μ (fr + 1) D g _ _ hpre' hbig hok).mono
    le_rfl ?_) (by unfold aeHostMain; simp; omega)
  rintro _ ⟨μ', rfl, hk⟩
  have hpre₁ : x.Pre μ' fr := hpre.keep fun c hc => hk c (by omega)
  refine (aeTables_spec C x μ' fr D g _ _ hpre₁ ((hk fr (by omega)).trans hcell)
    (fun q hq => (hk _ (by omega)).trans (hzero q hq)) hbig hok).mono
    (by unfold aeHostMain; simp; omega) ?_
  rintro σ'' hk'
  have hv := hostData_valid hpre' hbig
  refine ⟨fun q hq => ?_, fun c hc => ?_⟩
  · rw [length_aeFlags] at hq
    rw [hk' _ (by omega), withMarks_in _ hq, getElem_aeFlags]
    exact HostData.bit_marks_m hv hq
  · rw [hk' c (by omega), withMarks_out _ hc.2]
    exact hk c (by omega)

/-- **aeTop solves all-edges Exact Triangle.** -/
theorem aeTop_spec (C : AECtx P₀ R ν pAEBrute pAELoop pScanPairsAE pCore pFill Tn need Dfun Gfun
    tD tG wD wG) {lim : Limits} {d : ℕ} (x : AEInst) (μ : ℕ → ℤ) (fr : ℕ) (hpre : x.Pre μ fr)
    (hok : (aeHostNeed Dfun Gfun wD wG need x.n x.U).Ok lim fr d) :
    Ends lim (P₀ ++ R) d (aeTopBody pFill pCore)
      ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr], μ⟩
      (aeHostTime Dfun Gfun tD tG Tn x.n x.U) fun σ' => aeTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  have hw := hok.space
  have hcells := hok.cells
  have hdepth := hok.depth
  have hword := hok.word
  simp only [aeHostNeed] at hcells hdepth hword
  have hbo := hpre.belowOut
  have hAB := hpre.apartAB
  have hBC := hpre.apartBC
  have hAC := hpre.apartAC
  have lAB := hpre.lenAB
  have lBC := hpre.lenBC
  have lAC := hpre.lenAC
  have hbAB := hpre.belowAB
  have hbBC := hpre.belowBC
  have hbAC := hpre.belowAC
  have hnn : ((x.n * x.n : ℕ) : ℤ) ≤ lim.word := by
    have : (0 : ℤ) ≤ ((hostNeed Dfun Gfun wD wG need x.n x.U).word : ℤ) := by positivity
    push_cast at hword ⊢
    omega
  have hcore : (hostNeed Dfun Gfun wD wG need x.n x.U).Ok lim (fr + 1) (d + 1) :=
    ⟨by push_cast at hword; omega, by omega, hw, by omega⟩
  unfold aeTopBody aeHostTime
  -- fill(out, n², 0)
  light_call (fill_meets (d := d + 1) (dst := x.out) (n := x.n * x.n) (x := 0) C.hFill hw
    (by omega)) with r₁ μ₁ ⟨hfill, same₁⟩
  -- mem[fr] := out
  refine Ends.storeToThen fr (x.out : ℤ) ?_ (by light_side) (by light_time)
  -- aeCore(n, U, ab, bc, ac, fr + 1)
  set μ₂ := Function.update μ₁ fr (x.out : ℤ) with hμ₂
  have hpre₂ : x.Pre μ₂ fr :=
    { hpre with
      segAB := fun i hi => by
        rw [hμ₂, Function.update_of_ne (by omega), same₁ _ (by omega)]
        exact hpre.segAB i hi
      segBC := fun i hi => by
        rw [hμ₂, Function.update_of_ne (by omega), same₁ _ (by omega)]
        exact hpre.segBC i hi
      segAC := fun i hi => by
        rw [hμ₂, Function.update_of_ne (by omega), same₁ _ (by omega)]
        exact hpre.segAC i hi }
  have hcell : μ₂ fr = x.out := by simp [hμ₂]
  have hzero : ∀ q < x.n * x.n, μ₂ (x.out + q) = 0 := fun q hq => by
    rw [hμ₂, Function.update_of_ne (by omega)]
    have := hfill q (by simpa using hq)
    simpa using this
  have hcall : Meets lim (P₀ ++ R) pCore (d + 1) [x.n, x.U, x.ab, x.bc, x.ac, (fr + 1 : ℕ)] μ₂
      (aeCoreTime Dfun Gfun tD tG Tn x.n x.U) fun _ μ' =>
        Seg μ' x.out (aeFlags x.n x.AB x.BC x.AC) ∧ KeptBut μ₂ μ' fr x.out (x.n * x.n) :=
    Meets.of_body C.hCore (aeCore_spec C x μ₂ fr hpre₂ hcell hzero hcore)
  light_call hcall with r₃ μ₃ ⟨hseg, hkept⟩
  -- return 0
  refine Ends.setTo 0 ⟨hseg, fun c hc => ?_⟩ (by simp; omega) (by simp; omega)
  change μ₃ c = μ c
  rw [hkept c hc, hμ₂, Function.update_of_ne (by omega)]
  exact same₁ c hc.2

/-! ## The program, assembled -/

/-- The procedures of the all-edges host behind those of the host of Theorem 17, which start at
the number `o`: scanPairsAE, aeLoop, aeBrute, aeCore, and the top procedure aeTop, which gets the
number `o + 33`. -/
def aeExtra (pS pD pG o : ℕ) : Program :=
  let ν := et17NumsAt pS pD pG o
  [scanPairsAEBody ν.pScan,                                 -- 29
    aeLoopBody pS ν.pWriteX ν.pWriteY (o + 29),             -- 30
    aeBruteBody ν.pScan,                                    -- 31
    aeCoreBody ν (o + 31) (o + 30),                         -- 32
    aeTopBody (o + 14) (o + 32)]                            -- 33

/-- The procedures of the all-edges host. -/
def aeProcs (pS pD pG o : ℕ) : Program := et17Procs pS pD pG o ++ aeExtra pS pD pG o

theorem length_et17Procs (pS pD pG o : ℕ) : (et17Procs pS pD pG o).length = 29 := rfl

/-- **The context of the top procedure**, in the assembled program with anything appended to it. -/
theorem aeCtx_assembled {P₀ : Program} {pS pD pG : ℕ} {Tn : List ℕ → ℕ} {need : List ℕ → Need}
    {Dfun Gfun tD tG wD wG : ℕ → ℕ} (hsol : SolvesN lopDetectTask P₀ pS Tn need)
    (hD : ∀ R, ParamProc (P₀ ++ R) pD Dfun tD wD) (hG : ∀ R, ParamProc (P₀ ++ R) pG Gfun tG wG)
    (hpos : ∀ n, 1 ≤ n → 1 ≤ Dfun n) (R : Program) :
    AECtx P₀ (aeProcs pS pD pG P₀.length ++ R) (et17NumsAt pS pD pG P₀.length)
      (P₀.length + 31) (P₀.length + 30) (P₀.length + 29) (P₀.length + 32) (P₀.length + 14)
      Tn need Dfun Gfun tD tG wD wG := by
  have hR : aeProcs pS pD pG P₀.length ++ R =
      et17Procs pS pD pG P₀.length ++ (aeExtra pS pD pG P₀.length ++ R) := by
    rw [aeProcs, List.append_assoc]
  have L : ∀ {i : ℕ} {body : Stmt}, (aeExtra pS pD pG P₀.length)[i]? = some body →
      (P₀ ++ (aeProcs pS pD pG P₀.length ++ R))[P₀.length + (29 + i)]? = some body := by
    intro i body h
    rw [aeProcs, List.append_assoc]
    exact getElem?_append_append (B := et17Procs pS pD pG P₀.length ++ aeExtra pS pD pG P₀.length)
      R (by rw [List.getElem?_append_right (by simp [length_et17Procs]), length_et17Procs,
        Nat.add_sub_cancel_left]; exact h)
  have hfill : (P₀ ++ (aeProcs pS pD pG P₀.length ++ R))[P₀.length + 14]? = some fillBody := by
    rw [aeProcs, List.append_assoc]
    exact getElem?_append_append (B := et17Procs pS pD pG P₀.length ++ aeExtra pS pD pG P₀.length)
      R (by rw [List.getElem?_append_left (by simp [length_et17Procs])]; rfl)
  refine ⟨?_, L (i := 0) rfl, L (i := 1) rfl, L (i := 2) rfl, L (i := 3) rfl, hfill⟩
  rw [hR]
  exact et17Ctx_assembled hsol hD hG hpos _

/-- **The all-edges host as a solver of all-edges Exact Triangle**: from a solver of
Lop-AE-SparseTri and two procedures that compute the parameters, in one program `P₀`. -/
theorem ae_solves {P₀ : Program} {pS pD pG : ℕ} {Tn : List ℕ → ℕ} {need : List ℕ → Need}
    {Dfun Gfun tD tG wD wG : ℕ → ℕ} (hsol : SolvesN lopDetectTask P₀ pS Tn need)
    (hD : ∀ R, ParamProc (P₀ ++ R) pD Dfun tD wD) (hG : ∀ R, ParamProc (P₀ ++ R) pG Gfun tG wG)
    (hpos : ∀ n, 1 ≤ n → 1 ≤ Dfun n) :
    Solves aeTask (P₀ ++ aeProcs pS pD pG P₀.length) (P₀.length + 33)
      (aeHostTime Dfun Gfun tD tG Tn) (aeHostNeed Dfun Gfun wD wG need) := by
  refine ⟨aeTopBody (P₀.length + 14) (P₀.length + 32), ?_, fun R lim d x μ fr hpre hok => ?_⟩
  · have := (aeCtx_assembled hsol hD hG hpos []).hCore
    have htop : (P₀ ++ (aeProcs pS pD pG P₀.length ++ []))[P₀.length + 33]? =
        some (aeTopBody (P₀.length + 14) (P₀.length + 32)) := by
      rw [aeProcs, List.append_assoc]
      exact getElem?_append_append
        (B := et17Procs pS pD pG P₀.length ++ aeExtra pS pD pG P₀.length) []
        (by rw [List.getElem?_append_right (by simp [length_et17Procs])]; rfl)
    simpa using htop
  · rw [List.append_assoc]
    exact aeTop_spec (aeCtx_assembled hsol hD hG hpos R) x μ fr hpre hok

end Light.Sec3

end
end

section

/-!
# The host of Theorem 17: the need stays polynomial

The need of a procedure says what it asks of the limits of a run: the largest number that it forms,
the cells that it uses, and the depth of its calls.  If the need of the solver is polynomially
bounded (`PolyNeedN`), then so is the need of the host (`hostNeed_poly`: `PolyNeed` of `hostNeed`).
The need of the host is an explicit expression in `n`, `U`, `D`, `g` and a few quantities derived
from them.  Each of these is at most a polynomial in `(n + 1)(U + 1)` (`PolyBounded`), and such
bounds are closed under sums, products and powers.

* The quantities: `⌊√D⌋ ≤ D`, the number of binary digits of `U` is at most `U`,
  `2^{len + 1} ≤ 4(U + 1)`, `2^⌈log₂ n⌉ ≤ 2(n + 1)`, `⌊n²/√D⌋ ≤ n²`, `⌈s/g⌉ ≤ s + g` with
  `s = ⌊√D⌋`.
* The numbers (`polyBounded_hostWord`), the cells (`polyBounded_chooseCells`,
  `polyBounded_hostLayout`), and each of the three parts of the need of the solver on the instances
  of the host (`polyBounded_sup`).  The depth adds `O(⌈log₂ n⌉)` calls (`polyBounded_clog`).
-/

public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

namespace HostPoly

/-! ## The quantities -/

/-- `⌊n²/√D⌋ ≤ n²`. -/
private theorem queryCapNat_le_sq (n D : ℕ) : queryCapNat n D ≤ n ^ 2 := by
  unfold queryCapNat
  calc Nat.sqrt (n ^ 4 / D) ≤ Nat.sqrt (n ^ 4) := Nat.sqrt_le_sqrt (Nat.div_le_self _ _)
    _ = Nat.sqrt (n ^ 2 * n ^ 2) := by rw [← pow_add]
    _ = n ^ 2 := Nat.sqrt_eq _

/-- `2^{len + 1} ≤ 4(U + 1)` for the number `len` of binary digits of `U`. -/
private theorem two_pow_bitLen_le (U : ℕ) : 2 ^ (bitLen U + 1) ≤ 4 * (U + 1) := by
  rcases Nat.eq_zero_or_pos U with rfl | hU
  · simp [bitLen]
  · have hlen : 0 < bitLen U := Nat.size_pos.2 hU
    obtain ⟨b, hb⟩ : ∃ b, bitLen U = b + 1 := ⟨bitLen U - 1, by omega⟩
    have hpow : 2 ^ b ≤ U := Nat.lt_size.1 (by unfold bitLen at hb; omega)
    rw [hb, pow_succ, pow_succ]
    omega

/-- `2^⌈log₂ n⌉ ≤ 2(n + 1)`. -/
private theorem two_pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * (n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have := Nat.pow_clog_le_mul Nat.one_lt_two hn
    omega

/-- The number of binary digits of `U` is at most `U`. -/
private theorem polyBounded_bitLen : PolyBounded fun _ U => bitLen U :=
  PolyBounded.snd.of_le fun _ _ => Nat.size_le.2 Nat.lt_two_pow_self

/-- `2^{len + 1} ≤ 4(U + 1)` is polynomially bounded. -/
private theorem polyBounded_two_pow_bitLen : PolyBounded fun _ U => 2 ^ (bitLen U + 1) := by
  growth_poly [Scale.SoftO.of_forall_le two_pow_bitLen_le]

/-- The size of the matrices of Strassen's recursion. -/
private theorem polyBounded_two_pow_clog : PolyBounded fun n _ => 2 ^ Nat.clog 2 n := by
  growth_poly [Scale.SoftO.of_forall_le two_pow_clog_le]

/-- The depth of Strassen's recursion. -/
private theorem polyBounded_clog : PolyBounded fun n _ => Nat.clog 2 n :=
  polyBounded_two_pow_clog.of_le fun _ _ => Nat.lt_two_pow_self.le

/-- `(2^c)^⌈log₂ n⌉ = (2^⌈log₂ n⌉)^c`. -/
private theorem polyBounded_pow_clog (c : ℕ) : PolyBounded fun n _ => (2 ^ c) ^ Nat.clog 2 n :=
  (by growth_poly [polyBounded_two_pow_clog] :
    PolyBounded fun n _ => (2 ^ Nat.clog 2 n) ^ c).of_le fun n _ => by
      rw [← pow_mul, ← pow_mul, mul_comm]

variable {D g : ℕ → ℕ}

/-- The number of query pairs of an instance. -/
private theorem polyBounded_queryCapNat : PolyBounded fun n _ => queryCapNat n (D n) := by
  growth_poly [Scale.SoftO.of_forall_le₂ queryCapNat_le_sq]

/-! ## The numbers, the cells, and the solver -/

section parts

variable (hD : PolyBounded fun n _ => D n)
include hD

/-- The numbers that the host forms. -/
private theorem polyBounded_hostWord {a b : ℕ → ℕ} (ha : PolyBounded fun n _ => a n)
    (hb : PolyBounded fun n _ => b n) (hg : PolyBounded fun n _ => g n) :
    PolyBounded fun n U => hostWord (a n) (b n) n U (D n) (g n) := by
  have hring : PolyBounded fun n _ => 16 ^ Nat.clog 2 n := polyBounded_pow_clog 4
  unfold hostWord pieceSizeNat
  growth_poly [ha, hb, hD, hg, polyBounded_two_pow_bitLen, hring, Scale.SoftO.ceilDiv]

/-- The cells of the arrays of the host. -/
private theorem polyBounded_hostLayout : PolyBounded fun n U => hostLayout n U (D n) := by
  unfold hostLayout
  growth_poly [hD, polyBounded_bitLen, polyBounded_queryCapNat]

/-- The cells for the choice of the prime.  The scratch space of Strassen's recursion is at most
the size `4^K s` of a matrix, with `K = ⌈log₂ n⌉` and `s = ⌊√D⌋`. -/
private theorem polyBounded_chooseCells : PolyBounded fun n U => chooseCells n U (D n) := by
  have hmatrix : PolyBounded fun n _ => 4 ^ Nat.clog 2 n := polyBounded_pow_clog 2
  unfold chooseCells countCells
  growth_poly [hD, polyBounded_bitLen, polyBounded_two_pow_clog, polyBounded_clog, hmatrix,
    Scale.SoftO.of_forall_le₂ strScr_le]

/-- A polynomially bounded function of the parameters `n`, `D`, `w` of an instance, at its largest
over the instances of the host, which have at most `⌊n²/√D⌋` query pairs. -/
private theorem polyBounded_sup {f : List ℕ → ℕ} {s k : ℕ} (hf : ∀ ps, f ps ≤ polyBound s k ps) :
    PolyBounded fun n _ => (Finset.range (queryCapNat n (D n) + 1)).sup fun w => f [n, D n, w] := by
  have hbound :
      PolyBounded fun n _ => 2 ^ s * ((n + 1) * ((D n + 1) * (queryCapNat n (D n) + 1))) ^ k := by
    growth_poly [hD, polyBounded_queryCapNat]
  refine hbound.of_le fun n _ => Finset.sup_le fun w hw => (hf _).trans ?_
  have hw' : w ≤ queryCapNat n (D n) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hw)
  simp only [polyBound, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  gcongr

end parts

end HostPoly

open HostPoly in
/-- **The need of the host stays polynomial**, if the parameters, the numbers that the parameter
procedures form, and the need of the solver are polynomially bounded. -/
theorem hostNeed_poly {Dfun Gfun wD wG : ℕ → ℕ} {need : List ℕ → Need}
    (hD : PolyBounded fun n _ => Dfun n) (hG : PolyBounded fun n _ => Gfun (Dfun n))
    (hwD : PolyBounded fun n _ => wD n) (hwG : PolyBounded fun n _ => wG (Dfun n))
    (h : PolyNeedN need) :
    PolyNeed (hostNeed Dfun Gfun wD wG need) := by
  obtain ⟨s, k, hle⟩ := h
  unfold hostNeed hostNeedAt supNeed
  poly_need [polyBounded_hostWord hD hwD hwG hG, polyBounded_chooseCells hD,
    polyBounded_hostLayout hD, polyBounded_clog, polyBounded_sup hD fun ps => (hle ps).1,
    polyBounded_sup hD fun ps => (hle ps).2.1, polyBounded_sup hD fun ps => (hle ps).2.2]

end Light.Sec3

end
end

section

/-!
# Theorem 17: the time of each routine, up to a constant

The running time of the reduction of Theorem 17 is a sum of the time functions of its routines.  The
theorem bounds the additional time by "O(ν n³ log n/g + n^{ω+o(1)} D^{3/2} + n² D g)", where ν is
the exponent in `|w(e)| ≤ n^ν`; it is `κ` below.  The form for programs, `Claim.Theorem_17`, has,
here, Strassen's exponent `log₂ 7` in the second term.  This file bounds each
routine by a monomial in `n`, `√D` and `κ log n`, uniformly in `n`, `D`, `g`, `U` and `κ` under the
hypotheses of the theorem, and says which monomials are within which of the three terms.  No
constant is computed.

* `Steps t B` says that the number `t` of steps is `O(B)`, uniformly in the parameters.  Such bounds
  can be added and multiplied, and they absorb constant factors.
* Every time function is a polynomial in a few quantities, and each of these is at most a monomial
  `mon a b c = n^a (√D)^b (κ log n)^c`: `⌊√D⌋`, `g` and the size `⌈s/g⌉` of a piece are at most
  `√D`; `2^⌈log₂ n⌉ ≤ 2n`; the number of binary digits of `U ≤ n^κ` is `O(κ log n)` (section "The
  basic quantities").  So a routine takes `O(mon a b c)` steps (`StepsMon t a b c`), and the
  exponents are read off its time function, in the calculus `Scale.SoftO` on the scale `costScale`.
* All three bases are at least 1.  So a monomial is within the first term if its exponents are at
  most `(2, 1, 1)`, within the second if they are at most `(2, 3, 0)`, within the third if they are
  at most `(2, 2, 0)` (`Scale.SoftO.withinScans`, `Scale.SoftO.withinPrime`,
  `Scale.SoftO.withinBuild`).
* The choice of the prime runs through at most `√D` primes (`steps_chooseTime`).  The product of the
  two matrices is within the second term, as in the paper: Strassen's recursion makes
  `7^⌈log₂ n⌉ = O(n^{log₂ 7})` products of polynomials of degree below `p ≤ √D`
  (`steps_sqrt_mul_strSteps`).  The residues of the weights, computed bit by bit for each prime,
  take `O(√D n² κ log n)` steps, which is within the first term.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The hypotheses -/

/-- The parameters of Theorem 17 as one record, so that a bound up to a constant can be stated
uniformly in all of them. -/
structure CostParams where
  /-- The number of vertices per part. -/
  n : ℕ
  /-- The parameter `D` of the reduction. -/
  D : ℕ
  /-- The parameter `g` of the reduction. -/
  g : ℕ
  /-- The bound on the absolute values of the weights. -/
  U : ℕ
  /-- The exponent in `U ≤ n^κ`. -/
  κ : ℝ

/-- The hypotheses of Theorem 17, with the bound `U` on the weights.  The claim for
programs adds `κ ≥ 1`, as in Theorem 19. -/
structure CostParams.Hyp (θ : CostParams) : Prop where
  /-- `D ≥ 16`. -/
  hD16 : 16 ≤ θ.D
  /-- `D ≤ n`. -/
  hDn : θ.D ≤ θ.n
  /-- `g ≥ 1`. -/
  hg : 1 ≤ θ.g
  /-- `g ≤ √D`. -/
  hgD : (θ.g : ℝ) ≤ Real.sqrt θ.D
  /-- `κ ≥ 1`. -/
  hκ : 1 ≤ θ.κ
  /-- The weights are at most `n^κ` in absolute value. -/
  hUn : (θ.U : ℝ) ≤ (θ.n : ℝ) ^ θ.κ

namespace CostParams.Hyp

variable {θ : CostParams} (h : θ.Hyp)
include h

/-- `D ≥ 1`, as a natural number. -/
theorem one_le_D_nat : 1 ≤ θ.D := (by norm_num : 1 ≤ 16).trans h.hD16

/-- `n ≥ 16`. -/
theorem sixteen_le_n : 16 ≤ θ.n := h.hD16.trans h.hDn

/-- `n ≥ 1`, as a natural number. -/
theorem one_le_n_nat : 1 ≤ θ.n := (by norm_num : 1 ≤ 16).trans h.sixteen_le_n

/-- `n ≥ 1`. -/
theorem one_le_n : (1 : ℝ) ≤ θ.n := Nat.one_le_cast.2 h.one_le_n_nat

/-- `g ≥ 1`. -/
theorem one_le_g : (1 : ℝ) ≤ θ.g := Nat.one_le_cast.2 h.hg

/-- `g > 0`. -/
theorem g_pos : (0 : ℝ) < θ.g := zero_lt_one.trans_le h.one_le_g

/-- `√D ≥ g ≥ 1`. -/
theorem one_le_sqrt : 1 ≤ Real.sqrt θ.D := h.one_le_g.trans h.hgD

/-- `√D > 0`. -/
theorem sqrt_pos : 0 < Real.sqrt θ.D := zero_lt_one.trans_le h.one_le_sqrt

/-- `log n ≥ 1`, because `n ≥ 16`. -/
theorem one_le_log : 1 ≤ Real.log θ.n :=
  Real.one_le_log_natCast_of_three_le ((by norm_num : 3 ≤ 16).trans h.sixteen_le_n)

/-- `κ log n ≥ 1`. -/
theorem one_le_κ_mul_log : 1 ≤ θ.κ * Real.log θ.n :=
  one_le_mul_of_one_le_of_one_le h.hκ h.one_le_log

/-- `√D g ≤ D ≤ n`. -/
theorem sqrt_mul_g_le : Real.sqrt θ.D * θ.g ≤ θ.n :=
  calc Real.sqrt θ.D * θ.g ≤ Real.sqrt θ.D * Real.sqrt θ.D := by
        gcongr
        exact h.hgD
    _ = θ.D := Real.mul_self_sqrt θ.D.cast_nonneg
    _ ≤ θ.n := Nat.cast_le.2 h.hDn

/-- `√D ≤ n`. -/
theorem sqrt_le_n : Real.sqrt θ.D ≤ θ.n :=
  (le_mul_of_one_le_right (Real.sqrt_nonneg _) h.one_le_g).trans h.sqrt_mul_g_le

end CostParams.Hyp

/-! ## Numbers of steps up to a constant -/

/-- The number `t` of steps is `O(B)`, uniformly in the parameters, under the hypotheses of
Theorem 17. -/
def Steps (t : CostParams → ℕ) (B : CostParams → ℝ) : Prop :=
  Dominated CostParams.Hyp (fun θ => (t θ : ℝ)) B

namespace Steps

variable {t t₁ t₂ : CostParams → ℕ} {B B₁ B₂ : CostParams → ℝ}

/-- A smaller number of steps. -/
theorem mono_left (h : Steps t₂ B) (hle : ∀ θ, θ.Hyp → t₁ θ ≤ t₂ θ) : Steps t₁ B :=
  Dominated.mono_left h fun θ hθ => Nat.cast_le.2 (hle θ hθ)

/-- A larger bound. -/
theorem mono_right (h : Steps t B₁) (hle : ∀ θ, θ.Hyp → B₁ θ ≤ B₂ θ) : Steps t B₂ :=
  Dominated.mono_right h hle

/-- `O(B) + O(B) = O(B)`. -/
protected theorem add (h₁ : Steps t₁ B) (h₂ : Steps t₂ B) : Steps (fun θ => t₁ θ + t₂ θ) B := by
  simpa only [Steps, Nat.cast_add] using Dominated.add h₁ h₂

/-- `O(B₁) · O(B₂) = O(B₁ B₂)`. -/
protected theorem mul (h₁ : Steps t₁ B₁) (h₂ : Steps t₂ B₂) :
    Steps (fun θ => t₁ θ * t₂ θ) fun θ => B₁ θ * B₂ θ := by
  simpa only [Steps, Nat.cast_mul] using
    Dominated.mul h₁ h₂ (fun _ _ => Nat.cast_nonneg _) fun _ _ => Nat.cast_nonneg _

/-- A constant factor is absorbed. -/
theorem const_mul {c : ℕ} (h : Steps t B) : Steps (fun θ => c * t θ) B := by
  simpa only [Steps, Nat.cast_mul] using Dominated.const_mul h c.cast_nonneg

/-- A constant number of steps is `O(B)` if `B ≥ 1`. -/
protected theorem const {c : ℕ} (hB : ∀ θ, θ.Hyp → 1 ≤ B θ) : Steps (fun _ => c) B :=
  Dominated.const _ hB

end Steps

/-! ## Monomials -/

/-- The scale of Theorem 17: monomials in `n`, `√D` and `κ log n`, under the hypotheses of the
theorem. -/
noncomputable def costScale : Scale CostParams (Fin 3) :=
  .ofBases CostParams.Hyp ![fun θ => θ.n, fun θ => Real.sqrt θ.D, fun θ => θ.κ * Real.log θ.n]
    fun i θ h => by
      fin_cases i
      exacts [h.one_le_n, h.one_le_sqrt, h.one_le_κ_mul_log]

/-- The monomial `n^a (√D)^b (κ log n)^c`. -/
noncomputable abbrev mon (a b c : ℕ) : CostParams → ℝ := costScale.mon ![a, b, c]

theorem mon_eq (a b c : ℕ) (θ : CostParams) :
    mon a b c θ = (θ.n : ℝ) ^ a * Real.sqrt θ.D ^ b * (θ.κ * Real.log θ.n) ^ c := by
  simp [Scale.mon, costScale, Scale.ofBases, Fin.prod_univ_three]

/-- The number `t` of steps is `O(n^a (√D)^b (κ log n)^c)`. -/
abbrev StepsMon (t : CostParams → ℕ) (a b c : ℕ) : Prop := costScale.SoftO t ![a, b, c]

/-- A bound by a monomial, as a bound up to a constant. -/
theorem steps_of_softO {t : CostParams → ℕ} {e : Fin 3 → ℕ} (h : costScale.SoftO t e) :
    Steps t (costScale.mon e) :=
  h.dominated fun _ _ => rfl

/-! ## The basic quantities -/

/-- The number of vertices per part. -/
theorem steps_n : StepsMon (fun θ => θ.n) 1 0 0 :=
  (Scale.SoftO.of_le_base 0 fun _ _ => le_rfl).mono (by decide)

/-- `s = ⌊√D⌋ ≤ √D`. -/
theorem steps_sqrt : StepsMon (fun θ => Nat.sqrt θ.D) 0 1 0 :=
  (Scale.SoftO.of_le_base 1 fun _ _ => Real.nat_sqrt_le_real_sqrt).mono (by decide)

/-- `D = (√D)²`. -/
theorem steps_D : StepsMon (fun θ => θ.D) 0 2 0 :=
  .of_dominated <| .of_le fun θ _ => by
    simp only [mon_eq, pow_zero, mul_one, one_mul, Real.sq_sqrt θ.D.cast_nonneg, le_refl]

/-- `g ≤ √D`. -/
private theorem steps_g : StepsMon (fun θ => θ.g) 0 1 0 :=
  (Scale.SoftO.of_le_base (s := costScale) 1 fun _ hθ => hθ.hgD).mono (by decide)

/-- `2^⌈log₂ n⌉ ≤ 2n`. -/
private theorem steps_two_pow_clog : StepsMon (fun θ => 2 ^ Nat.clog 2 θ.n) 1 0 0 :=
  (by growth [steps_n] : StepsMon (fun θ => 2 * θ.n) 1 0 0).of_le fun _ hθ =>
    Nat.pow_clog_le_mul one_lt_two hθ.one_le_n_nat

/-- `⌈log₂ n⌉ ≤ 2^⌈log₂ n⌉`. -/
private theorem steps_clog : StepsMon (fun θ => Nat.clog 2 θ.n) 1 0 0 :=
  steps_two_pow_clog.of_le fun _ _ => Nat.lt_two_pow_self.le

/-- The number of binary digits of `U ≤ n^κ` is `O(κ log n)`: `2^{len - 1} ≤ U` gives
`(len - 1) log 2 ≤ κ log n`. -/
private theorem steps_bitLen : StepsMon (fun θ => bitLen θ.U) 0 0 1 := by
  refine .of_dominated (Dominated.of_le_const_mul (C := 3) (by norm_num) fun θ hθ => ?_)
  simp only [mon_eq, pow_zero, one_mul, pow_one]
  have hΛ : 1 ≤ θ.κ * Real.log θ.n := hθ.one_le_κ_mul_log
  rcases Nat.eq_zero_or_pos θ.U with hU | hU
  · rw [hU, bitLen, Nat.size_zero, Nat.cast_zero]
    linarith [hΛ]
  · have hlen : 1 ≤ bitLen θ.U := Nat.size_pos.2 hU
    have hpow : 2 ^ (bitLen θ.U - 1) ≤ θ.U := Nat.lt_size.1 (Nat.sub_lt hlen one_pos)
    have hlog := Real.log_le_log (by positivity)
      (le_trans (by exact_mod_cast hpow : (2 : ℝ) ^ (bitLen θ.U - 1) ≤ θ.U) hθ.hUn)
    rw [Real.log_pow, Real.log_rpow (zero_lt_one.trans_le hθ.one_le_n), Nat.cast_sub hlen,
      Nat.cast_one] at hlog
    have hhalf := mul_le_mul_of_nonneg_left Real.one_half_lt_log_two.le
      (sub_nonneg.2 (Nat.one_le_cast.2 hlen : (1 : ℝ) ≤ bitLen θ.U))
    -- `(len - 1)/2 ≤ (len - 1) log 2 ≤ κ log n` and `1 ≤ κ log n`.
    linarith [hlog, hhalf, hΛ]

/-- A piece has `⌈s/g⌉ ≤ s` vertices. -/
private theorem steps_pieceSizeNat : StepsMon (fun θ => pieceSizeNat θ.D θ.g) 0 1 0 :=
  steps_sqrt.of_le fun _ hθ => (Nat.ceilDiv_le_iff hθ.hg).2 (Nat.le_mul_of_pos_right _ hθ.hg)

/-- `⌊n²/√D⌋ ≤ n²/√D`. -/
theorem cast_queryCapNat_le {θ : CostParams} (hθ : θ.Hyp) :
    (queryCapNat θ.n θ.D : ℝ) ≤ (θ.n : ℝ) ^ 2 / Real.sqrt θ.D := by
  rw [queryCapNat_eq θ.n hθ.one_le_D_nat]
  exact Nat.floor_le (by positivity)

/-- `⌊n²/√D⌋ ≤ n²`. -/
private theorem steps_queryCapNat : StepsMon (fun θ => queryCapNat θ.n θ.D) 2 0 0 :=
  .of_dominated <| .of_le fun θ hθ => (cast_queryCapNat_le hθ).trans (by
    simpa only [mon_eq, pow_zero, mul_one] using div_le_self (by positivity) hθ.one_le_sqrt)

/-! ## The routines -/

/-- The number of binary digits of `U`. -/
theorem steps_tBitLen : StepsMon (fun θ => tBitLen θ.U) 0 0 1 := by
  unfold tBitLen
  growth [steps_bitLen]

/-- The table of the doubles of the prime. -/
theorem steps_tDblTable : StepsMon (fun θ => tDblTable (bitLen θ.U)) 0 0 1 := by
  unfold tDblTable
  growth [steps_bitLen]

/-- The residues of the `n²` weights of one kind: `O(log U)` steps for each. -/
theorem steps_tResidues : StepsMon (fun θ => tResidues (θ.n * θ.n) (bitLen θ.U)) 2 0 1 := by
  unfold tResidues tResid
  growth [steps_n, steps_bitLen]

/-- Sorting the pairs into classes. -/
theorem steps_tClasses : StepsMon (fun θ => tClasses θ.n (Nat.sqrt θ.D)) 2 1 0 := by
  unfold tClasses
  growth [steps_n, steps_sqrt]

/-- Cutting the classes into chunks. -/
theorem steps_tChunks : StepsMon (fun θ => tChunks (Nat.sqrt θ.D) (4 * θ.n * θ.g)) 1 1 0 := by
  unfold tChunks
  growth [steps_n, steps_sqrt, steps_g]

/-- The list of the primes in `[√D/2, √D)`. -/
private theorem steps_tPrimes : StepsMon (fun θ => tPrimes θ.D) 0 3 0 := by
  unfold tPrimes
  growth [steps_sqrt]

/-- Writing the matrix `X` of an instance takes `O(nD)` steps. -/
theorem steps_tWriteX : StepsMon (fun θ => tWriteX θ.n θ.D (pieceSizeNat θ.D θ.g)) 1 2 0 := by
  unfold tWriteX
  growth [steps_n, steps_D, steps_pieceSizeNat]

/-- Writing the matrix `Y` of an instance takes `O(nD)` steps. -/
theorem steps_tWriteY : StepsMon (fun θ => tWriteY θ.n θ.D (pieceSizeNat θ.D θ.g)) 1 2 0 := by
  unfold tWriteY
  growth [steps_n, steps_D, steps_pieceSizeNat]

/-- The table of the sizes of the blocks. -/
private theorem steps_tSzTable : StepsMon (fun θ => tSzTable (Nat.clog 2 θ.n)) 1 0 0 := by
  unfold tSzTable
  growth [steps_clog]

/-- One of the matrices `P`, `Q` over `ℤ[x]/(x^p - 1)` in Z-order: `O(n² √D)`. -/
private theorem steps_buildZTime :
    StepsMon (fun θ => buildZTime θ.n (2 ^ Nat.clog 2 θ.n) (Nat.sqrt θ.D)) 2 1 0 := by
  unfold buildZTime
  growth [steps_n, steps_sqrt, steps_two_pow_clog]

/-- Reading the count off the product. -/
private theorem steps_countZeroTime : StepsMon (fun θ => countZeroTime θ.n) 2 0 0 := by
  unfold countZeroTime
  growth [steps_n]

/-- `⌊n²/√D⌋`, by counting up. -/
theorem steps_tQueryCapNat : StepsMon (fun θ => tQueryCapNat θ.n θ.D) 2 0 0 := by
  unfold tQueryCapNat
  growth [steps_queryCapNat]

/-- The number `⌈s/g⌉` of vertices of a piece, by counting up. -/
theorem steps_tCeilDiv_piece : StepsMon (fun θ => tCeilDiv (Nat.sqrt θ.D) θ.g) 0 1 0 := by
  have hpiece : StepsMon (fun θ => Nat.sqrt θ.D ⌈/⌉ θ.g) 0 1 0 := steps_pieceSizeNat
  unfold tCeilDiv
  growth [hpiece]

/-- The number of pieces, by counting up. -/
theorem steps_tCeilDiv_num : StepsMon (fun θ => tCeilDiv θ.n (pieceSizeNat θ.D θ.g)) 1 0 0 := by
  have hnum : StepsMon (fun θ => θ.n ⌈/⌉ pieceSizeNat θ.D θ.g) 1 0 0 :=
    steps_n.of_le fun θ hθ => by
      have hsqrt : 0 < Nat.sqrt θ.D := Nat.sqrt_pos.2 ((by norm_num : 0 < 16).trans_le hθ.hD16)
      have hpiece : 0 < pieceSizeNat θ.D θ.g := (Nat.lt_ceilDiv_iff hθ.hg).2 (by rwa [zero_mul])
      exact (Nat.ceilDiv_le_iff hpiece).2 (Nat.le_mul_of_pos_right _ hpiece)
  unfold tCeilDiv
  growth [hnum]

/-! ## The three terms of the bound dominate the monomials -/

/-- `D^{3/2} = (√D)³`. -/
private theorem rpow_three_half (D : ℕ) : (D : ℝ) ^ (3 / 2 : ℝ) = Real.sqrt D ^ 3 := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul D.cast_nonneg]
  norm_num

/-- `n² √D κ log n ≤ κ n³ log n/g`, because `√D g ≤ n`. -/
private theorem mon_le_termScans {θ : CostParams} (hθ : θ.Hyp) :
    mon 2 1 1 θ ≤ termScans θ.n θ.g θ.κ := by
  have hκ : 0 ≤ θ.κ := zero_le_one.trans hθ.hκ
  rw [termScans, le_div_iff₀ hθ.g_pos]
  calc mon 2 1 1 θ * θ.g
      = (θ.n : ℝ) ^ 2 * θ.κ * Real.log θ.n * (Real.sqrt θ.D * θ.g) := by
        rw [mon_eq]
        ring
    _ ≤ (θ.n : ℝ) ^ 2 * θ.κ * Real.log θ.n * θ.n := by
        gcongr _ * ?_
        exact hθ.sqrt_mul_g_le
    _ = θ.κ * (θ.n : ℝ) ^ 3 * Real.log θ.n := by ring

/-- `n² (√D)³ ≤ n^{log₂ 7} D^{3/2}`. -/
private theorem mon_le_termPrime {θ : CostParams} (hθ : θ.Hyp) :
    mon 2 3 0 θ ≤ termPrime strassen θ.n θ.D := by
  have htwo : (2 : ℝ) ≤ Real.logb 2 7 := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num)]
    norm_num
  rw [termPrime, strassen, rpow_three_half, mon_eq, pow_zero, mul_one, ← Real.rpow_ofNat]
  gcongr
  exact hθ.one_le_n

/-- `n² (√D)² ≤ n² D g`. -/
private theorem mon_le_termBuild {θ : CostParams} (hθ : θ.Hyp) :
    mon 2 2 0 θ ≤ termBuild θ.n θ.D θ.g := by
  rw [termBuild, mon_eq, pow_zero, mul_one, Real.sq_sqrt θ.D.cast_nonneg]
  exact le_mul_of_one_le_right (by positivity) hθ.one_le_g

/-- The sum of the three terms of the bound of Theorem 17. -/
noncomputable def budget (θ : CostParams) : ℝ :=
  termScans θ.n θ.g θ.κ + termPrime strassen θ.n θ.D + termBuild θ.n θ.D θ.g

/-- The first term is not negative. -/
private theorem termScans_nonneg {θ : CostParams} (hθ : θ.Hyp) : 0 ≤ termScans θ.n θ.g θ.κ := by
  have hκ : 0 ≤ θ.κ := zero_le_one.trans hθ.hκ
  unfold termScans
  positivity

/-- The second term is not negative. -/
private theorem termPrime_nonneg (θ : CostParams) : 0 ≤ termPrime strassen θ.n θ.D := by
  unfold termPrime strassen
  positivity

/-- The third term is not negative. -/
private theorem termBuild_nonneg (θ : CostParams) : 0 ≤ termBuild θ.n θ.D θ.g := by
  unfold termBuild
  positivity

/-- The sum is not negative. -/
theorem budget_nonneg {θ : CostParams} (hθ : θ.Hyp) : 0 ≤ budget θ :=
  add_nonneg (add_nonneg (termScans_nonneg hθ) (termPrime_nonneg θ)) (termBuild_nonneg θ)

/-- The first term is at most the sum. -/
theorem termScans_le_budget (θ : CostParams) : termScans θ.n θ.g θ.κ ≤ budget θ := by
  unfold budget
  linarith [termPrime_nonneg θ, termBuild_nonneg θ]

/-- The second term is at most the sum. -/
private theorem termPrime_le_budget {θ : CostParams} (hθ : θ.Hyp) :
    termPrime strassen θ.n θ.D ≤ budget θ := by
  unfold budget
  linarith [termScans_nonneg hθ, termBuild_nonneg θ]

/-- The third term is at most the sum. -/
theorem termBuild_le_budget {θ : CostParams} (hθ : θ.Hyp) :
    termBuild θ.n θ.D θ.g ≤ budget θ := by
  unfold budget
  linarith [termScans_nonneg hθ, termPrime_nonneg θ]

section within

variable {t : CostParams → ℕ} {e : Fin 3 → ℕ}

/-- Within the first term, `κ n³ log n/g`. -/
theorem _root_.ThreeSumApsp.Scale.SoftO.withinScans (h : costScale.SoftO t e)
    (he : ∀ i, e i ≤ ![2, 1, 1] i := by decide) : Steps t budget :=
  (steps_of_softO (h.mono he)).mono_right fun θ hθ =>
    (mon_le_termScans hθ).trans (termScans_le_budget θ)

/-- Within the second term, `n^{log₂ 7} D^{3/2}`. -/
theorem _root_.ThreeSumApsp.Scale.SoftO.withinPrime (h : costScale.SoftO t e)
    (he : ∀ i, e i ≤ ![2, 3, 0] i := by decide) : Steps t budget :=
  (steps_of_softO (h.mono he)).mono_right fun _ hθ =>
    (mon_le_termPrime hθ).trans (termPrime_le_budget hθ)

/-- Within the third term, `n² D g`. -/
theorem _root_.ThreeSumApsp.Scale.SoftO.withinBuild (h : costScale.SoftO t e)
    (he : ∀ i, e i ≤ ![2, 2, 0] i := by decide) : Steps t budget :=
  (steps_of_softO (h.mono he)).mono_right fun _ hθ =>
    (mon_le_termBuild hθ).trans (termBuild_le_budget hθ)

end within

namespace Steps

variable {t₁ t₂ m : CostParams → ℕ} {B : CostParams → ℝ}

/-- A factor is distributed over a sum. -/
theorem mul_add (h₁ : Steps (fun θ => m θ * t₁ θ) B) (h₂ : Steps (fun θ => m θ * t₂ θ) B) :
    Steps (fun θ => m θ * (t₁ θ + t₂ θ)) B :=
  (h₁.add h₂).mono_left fun _ _ => (Nat.mul_add _ _ _).le

end Steps

/-! ## The choice of the prime -/

/-- A sequence with `a(j+1) = 7 a(j) + b 4^j x + c` grows like `7^j`. -/
private theorem le_mul_seven_pow {a : ℕ → ℕ} {b c x : ℕ}
    (h : ∀ j, a (j + 1) = 7 * a j + b * (4 ^ j * x) + c) (j : ℕ) :
    a j + b * (4 ^ j * x) + c ≤ (a 0 + a 1) * 7 ^ j := by
  induction j with
  | zero =>
    rw [h 0]
    omega
  | succ j ih =>
    rw [h j, pow_succ 4, pow_succ 7]
    -- `7 a(j) + 5 b 4^j x + 2c ≤ 7 (a(j) + b 4^j x + c)`.
    linarith [ih, Nat.zero_le (b * (4 ^ j * x)), Nat.zero_le c]

/-- `7^⌈log₂ n⌉ = O(n^{log₂ 7})`. -/
private theorem steps_seven_pow_clog :
    Steps (fun θ => 7 ^ Nat.clog 2 θ.n) fun θ => (θ.n : ℝ) ^ Real.logb 2 7 :=
  Dominated.of_le_const_mul (C := 7) (by norm_num) fun θ hθ => by
    have hn : 1 ≤ θ.n := hθ.one_le_n_nat
    exact_mod_cast seven_pow_clog_le hn

/-- Strassen's recursion on matrices over `ℤ[x]/(x^p - 1)`, for all primes of the range:
`O(√D · 7^⌈log₂ n⌉ p²) = O(n^{log₂ 7} D^{3/2})`. -/
private theorem steps_sqrt_mul_strSteps :
    Steps (fun θ => Nat.sqrt θ.D * strSteps (Nat.sqrt θ.D) (Nat.clog 2 θ.n)) budget := by
  -- `strSteps p 0` is a quadratic polynomial in `p`, and
  -- `strSteps p (j + 1) = 7 strSteps p j + b 4^j p + c` with two numerals `b`, `c`.
  have hbase : StepsMon (fun θ => strSteps (Nat.sqrt θ.D) 0 + strSteps (Nat.sqrt θ.D) 1) 0 2 0 := by
    simp only [strSteps]
    growth [steps_sqrt]
  refine (((steps_of_softO steps_sqrt).mul ((steps_of_softO hbase).mul
    steps_seven_pow_clog)).mono_left fun θ _ => ?_).mono_right fun θ hθ => ?_
  · exact Nat.mul_le_mul_left _ (le_trans (by omega)
      (le_mul_seven_pow (a := strSteps (Nat.sqrt θ.D)) (fun _ => rfl) (Nat.clog 2 θ.n)))
  · refine le_trans (le_of_eq ?_) (termPrime_le_budget hθ)
    simp only [termPrime, strassen, rpow_three_half, mon_eq]
    ring

/-- The counts for all primes of the range: at most `√D` times the time of one count and a constant
`k`.  The summands stand in the order of `countTime`. -/
private theorem steps_sqrt_mul_countTime {k : ℕ} :
    Steps (fun θ => Nat.sqrt θ.D *
      (countTime θ.n (Nat.sqrt θ.D) (bitLen θ.U) (Nat.clog 2 θ.n) + k)) budget :=
  -- the table of doubles
  (steps_sqrt.mul steps_tDblTable).withinScans
  -- the residues of the three kinds of weights
  |>.mul_add (by growth [steps_sqrt, steps_tResidues] : StepsMon _ 2 1 1).withinScans
  -- the table for the Z-order
  |>.mul_add (by growth [steps_sqrt, steps_two_pow_clog] : StepsMon _ 1 1 0).withinScans
  -- the table of the sizes of the blocks
  |>.mul_add (steps_sqrt.mul steps_tSzTable).withinScans
  -- the matrices `P` and `Q`
  |>.mul_add (by growth [steps_sqrt, steps_buildZTime] : StepsMon _ 2 2 0).withinPrime
  -- their product
  |>.mul_add steps_sqrt_mul_strSteps
  -- the count
  |>.mul_add (steps_sqrt.mul steps_countZeroTime).withinScans
  -- calls and returns
  |>.mul_add (steps_sqrt.mul (.const _)).withinScans
  |>.mul_add (steps_sqrt.mul (.const _)).withinScans

/-- **The choice of the prime** is within the bound.  The summands stand in the order of
`chooseTime`: the list of the primes, the number of binary digits of `U`, `⌈log₂ n⌉`, and the
counts. -/
theorem steps_chooseTime : Steps (fun θ => chooseTime θ.n θ.U θ.D) budget :=
  steps_tPrimes.withinPrime
  |>.add steps_tBitLen.withinScans
  |>.add ((Scale.SoftO.const _).mul steps_clog).withinScans
  |>.add steps_sqrt_mul_countTime
  |>.add (Scale.SoftO.const _).withinScans

end Light.Sec3

end
end

section

/-!
# The time of the host of Theorem 17 obeys the bound of Theorem 17

Theorem 17 reduces Exact Triangle to at most `4ng` instances "plus O(ν n³ log n/g + n^{ω+o(1)}
D^{3/2} + n² D g) additional time".  The form for programs, `Claim.Theorem_17`, has, here,
Strassen's exponent in the second term; its right side is `bound17`.  The time
function of the host is the time of `4ng` calls of the solver plus a rest, its time over a solver
that takes no time (`hostTime_eq`), and the rest is bounded term by term, up to a constant.

* The parameters, the choice of the prime, the residues, the classes and the chunks are within the
  three terms of the bound (`steps_hostSetup`, `steps_chooseTime`, `steps_tResidues`,
  `steps_tClasses`, `steps_tChunks`).
* Writing the matrices of the instances takes `O(ng) · O(nD)` steps, the third term
  (`steps_instances_mul_tWrites`).
* Reading the answers takes a constant number of steps for each of the at most `n²/√D` query pairs
  of an instance (`steps_tAnswers`).  This is the term `C n²/√D` beside the time of the solver.
* There are at most `F(p) + 1 = O(κ n³ log n/√D)` scans, where `F(p)` is the number of false
  positives of the chosen prime, of `O(√D/g)` steps each: the first term
  (`steps_falsePositiveBound`, `steps_tScanCall`, `steps_scans`).

The sum is `steps_hostRest`, and `obeysBound17_hostTime` puts it into the form of `bound17`.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The scans -/

/-- One scan looks at the `⌈s/g⌉ ≤ 2√D/g` vertices of a piece, where `s = ⌊√D⌋`, so it takes
`O(√D/g)` steps. -/
private theorem steps_tScanCall :
    Steps (fun θ => tScanCall (pieceSizeNat θ.D θ.g)) fun θ => Real.sqrt θ.D / θ.g := by
  have hone : ∀ θ : CostParams, θ.Hyp → 1 ≤ Real.sqrt θ.D / θ.g := fun θ hθ =>
    (one_le_div hθ.g_pos).2 hθ.hgD
  have hpiece : Steps (fun θ => pieceSizeNat θ.D θ.g) fun θ => Real.sqrt θ.D / θ.g := by
    refine Dominated.of_le_const_mul (C := 2) (by norm_num) fun θ hθ => ?_
    have hlt : (pieceSizeNat θ.D θ.g : ℝ) * θ.g < (Nat.sqrt θ.D : ℝ) + θ.g := by
      exact_mod_cast Nat.ceilDiv_mul_lt (a := Nat.sqrt θ.D) hθ.hg
    rw [← mul_div_assoc, le_div_iff₀ hθ.g_pos]
    -- `⌈s/g⌉ g < s + g ≤ √D + √D`.
    linarith [hlt, Real.nat_sqrt_le_real_sqrt (a := θ.D), hθ.hgD]
  exact (hpiece.const_mul.add (.const hone)).add (.const hone)

/-- The exponent that the host's bound on the false positives uses is at most `κ`. -/
private theorem kappaOf_le_of_hyp {θ : CostParams} (hθ : θ.Hyp) : kappaOf θ.n θ.U ≤ θ.κ := by
  rcases Nat.eq_zero_or_pos θ.U with hU | hU
  · simp [kappaOf, hU, hθ.hκ]
  · exact kappaOf_le ((by norm_num : 2 ≤ 16).trans hθ.sixteen_le_n) hU hθ.hκ hθ.hUn

/-- Proof of Theorem 17: there are at most `F(p) + 1 = O(κ n³ log n/√D)` scans, where `F(p)` is the
number of false positives of the chosen prime `p`.  The host bounds it by `falsePositiveBound`. -/
private theorem steps_falsePositiveBound :
    Steps (fun θ => falsePositiveBound θ.n θ.U θ.D + 1) fun θ =>
      θ.κ * (θ.n : ℝ) ^ 3 * Real.log θ.n / Real.sqrt θ.D := by
  have hconst : 0 ≤ Hashing.falsePositiveConst :=
    zero_le_one.trans Hashing.one_le_falsePositiveConst
  refine Steps.add ?_ (.const fun θ hθ => ?_)
  · -- `falsePositiveBound` is the constant of the false positives times `κ' n³ log n/√D`, rounded
    -- down, where `κ' = kappaOf n U ≤ κ`.
    refine Dominated.of_le_const_mul hconst fun θ hθ => (Nat.floor_le ?_).trans ?_
    · have hκ' : 0 ≤ kappaOf θ.n θ.U := zero_le_one.trans (one_le_kappaOf θ.n θ.U)
      positivity
    · gcongr
      exact kappaOf_le_of_hyp hθ
  · rw [one_le_div hθ.sqrt_pos]
    calc Real.sqrt θ.D ≤ mon 1 0 0 θ := by simpa [mon_eq] using hθ.sqrt_le_n
      _ ≤ mon 3 0 1 θ := Scale.mon_le_mon (by decide) hθ
      _ = θ.κ * (θ.n : ℝ) ^ 3 * Real.log θ.n := by
          rw [mon_eq]
          ring

/-- **The scans**: `O(√D/g) · O(κ n³ log n/√D)` is within the first term of the bound. -/
private theorem steps_scans :
    Steps (fun θ => tScanCall (pieceSizeNat θ.D θ.g) * (falsePositiveBound θ.n θ.U θ.D + 1))
      budget := by
  refine (steps_tScanCall.mul steps_falsePositiveBound).mono_right fun θ hθ =>
    le_trans (le_of_eq ?_) (termScans_le_budget θ)
  have hr : 0 < Real.sqrt θ.D := hθ.sqrt_pos
  have hg : (0 : ℝ) < θ.g := hθ.g_pos
  unfold termScans
  field_simp

/-! ## What is done for each instance -/

/-- The bound `4ng` on the number of instances is `O(ng)`. -/
private theorem steps_instances : Steps (fun θ => 4 * θ.n * θ.g) fun θ => (θ.n : ℝ) * θ.g :=
  (Steps.const_mul (Dominated.refl _ _)).mul (Dominated.refl _ _)

/-- Writing the two matrices of an instance takes `O(nD)` steps. -/
private theorem steps_tWrites :
    StepsMon (fun θ => tWrites θ.n θ.D (pieceSizeNat θ.D θ.g)) 1 2 0 := by
  unfold tWrites
  growth [steps_tWriteX, steps_tWriteY]

/-- Writing the matrices of all instances, `O(ng) · O(nD)`, is within the third term of the bound.
-/
private theorem steps_instances_mul_tWrites :
    Steps (fun θ => 4 * θ.n * θ.g * tWrites θ.n θ.D (pieceSizeNat θ.D θ.g)) budget :=
  (steps_instances.mul (steps_of_softO steps_tWrites)).mono_right fun θ hθ =>
    le_trans (le_of_eq (by
      simp only [termBuild, mon_eq, pow_zero, mul_one, pow_one, Real.sq_sqrt θ.D.cast_nonneg]
      ring)) (termBuild_le_budget hθ)

/-- Reading the answers of one instance takes `O(n²/√D)` steps, a constant number for each query
pair. -/
private theorem steps_tAnswers :
    Steps (fun θ => tAnswers (queryCapNat θ.n θ.D)) fun θ => (θ.n : ℝ) ^ 2 / Real.sqrt θ.D := by
  refine Steps.add (Steps.const_mul (Dominated.of_le fun θ hθ => cast_queryCapNat_le hθ))
    (.const fun θ hθ => ?_)
  rw [one_le_div hθ.sqrt_pos]
  exact hθ.sqrt_le_n.trans (le_self_pow₀ hθ.one_le_n two_ne_zero)

/-! ## The sum -/

/-- The time of the host without the calls of the solver: its time over a solver that takes no time.
-/
private noncomputable def hostRest (tD tG : ℕ → ℕ) (θ : CostParams) : ℕ :=
  hostSetup tD tG θ.n θ.D + hostMain (fun _ => 0) θ.n θ.U θ.D θ.g

private theorem supTime_zero (n D cap : ℕ) : supTime (fun _ => 0) n D cap = 0 := by
  simp [supTime]

/-- Under the hypotheses of Theorem 17 the host does not fall back on the brute force. -/
private theorem not_smallCase_of_hyp {θ : CostParams} (hθ : θ.Hyp) : ¬ SmallCase θ.n θ.D θ.g := by
  have hg : θ.g ≤ Nat.sqrt θ.D := by
    rw [Nat.le_sqrt']
    exact_mod_cast (Real.le_sqrt θ.g.cast_nonneg θ.D.cast_nonneg).1 hθ.hgD
  have hD16 := hθ.hD16
  have hDn := hθ.hDn
  have hg1 := hθ.hg
  unfold SmallCase
  omega

/-- The time of the host is the time of `4ng` calls of the solver plus the rest. -/
private theorem hostTime_eq {θ : CostParams} (hθ : θ.Hyp) {Dfun Gfun : ℕ → ℕ} (tD tG : ℕ → ℕ)
    (Tn : List ℕ → ℕ) (hD : Dfun θ.n = θ.D) (hG : Gfun θ.D = θ.g) :
    hostTime Dfun Gfun tD tG Tn θ.n θ.U
      = 4 * θ.n * θ.g * supTime Tn θ.n θ.D (queryCapNat θ.n θ.D) + hostRest tD tG θ := by
  rw [hostTime, hD, hG, if_neg (not_smallCase_of_hyp hθ), hostRest, hostMain, hostMain,
    hostLoopBound, hostLoopBound, supTime_zero]
  ring

/-- What bounds the time of the host without the calls of the solver: `ng · n²/√D`, for reading the
answers of the instances, plus the three terms of the bound of Theorem 17. -/
private noncomputable def restBound (θ : CostParams) : ℝ :=
  (θ.n : ℝ) * θ.g * ((θ.n : ℝ) ^ 2 / Real.sqrt θ.D) + budget θ

/-- What is within the three terms is within `restBound`. -/
private theorem Steps.toRest {t : CostParams → ℕ} (h : Steps t budget) : Steps t restBound :=
  h.mono_right fun θ _ => le_add_of_nonneg_left (by positivity)

/-- The parameters, the square root of `D` and the tests at the beginning are within the bound, if
the routines that compute `D` and `g` are. -/
private theorem steps_hostSetup {tD tG : ℕ → ℕ} (hD : Steps (fun θ => tD θ.n) budget)
    (hG : Steps (fun θ => tG θ.D) budget) : Steps (fun θ => hostSetup tD tG θ.n θ.D) budget :=
  hD.add hG
  |>.add (by growth [steps_sqrt] : StepsMon _ 0 1 0).withinBuild
  |>.add (Scale.SoftO.const _).withinBuild

/-- The loop over the instances, without the calls of the solver, is within the bound: writing the
matrices, no time for the solver, reading the answers, and the scans. -/
private theorem steps_hostLoopBound :
    Steps (fun θ => hostLoopBound (fun _ => 0) θ.n θ.U θ.D θ.g) restBound :=
  steps_instances_mul_tWrites.toRest
  |>.mul_add ((Scale.SoftO.const 0).withinBuild.toRest.mono_left fun θ _ => by
    rw [supTime_zero, Nat.mul_zero])
  |>.mul_add ((steps_instances.mul steps_tAnswers).mono_right fun _ hθ =>
    le_add_of_nonneg_right (budget_nonneg hθ))
  |>.add steps_scans.toRest
  |>.add (Scale.SoftO.const _).withinBuild.toRest

/-- **Everything but the calls of the solver** is within the bound, if the routines that compute `D`
and `g` are.  The summands stand in the order of `hostMain`. -/
private theorem steps_hostRest {tD tG : ℕ → ℕ} (hD : Steps (fun θ => tD θ.n) budget)
    (hG : Steps (fun θ => tG θ.D) budget) : Steps (hostRest tD tG) restBound :=
  (steps_hostSetup hD hG).toRest.add <|
    steps_chooseTime.toRest
    |>.add steps_tQueryCapNat.withinBuild.toRest
    |>.add steps_tCeilDiv_piece.withinBuild.toRest
    |>.add steps_tCeilDiv_num.withinBuild.toRest
    |>.add steps_tBitLen.withinScans.toRest
    |>.add steps_tDblTable.withinScans.toRest
    |>.add ((Scale.SoftO.const _).mul steps_tResidues).withinScans.toRest
    |>.add steps_tClasses.withinBuild.toRest
    |>.add steps_tChunks.withinBuild.toRest
    |>.add steps_hostLoopBound
    |>.add (Scale.SoftO.const _).withinBuild.toRest

/-- A bound `T` on the time of the solver that is monotone in the number of query pairs bounds its
largest time on the instances of the host. -/
private theorem cast_supTime_le {Tn : List ℕ → ℕ} {T : ℕ → ℕ → ℕ → ℝ}
    (hT : ∀ n D w w' : ℕ, 1 ≤ n → 1 ≤ D → w ≤ w' → (Tn [n, D, w] : ℝ) ≤ T n D w') {n D : ℕ}
    (hn : 1 ≤ n) (hD : 1 ≤ D) (cap : ℕ) : ((supTime Tn n D cap : ℕ) : ℝ) ≤ T n D cap := by
  obtain ⟨w, hw, hsup⟩ : ∃ w ∈ Finset.range (cap + 1),
      (Finset.range (cap + 1)).sup (fun w => Tn [n, D, w]) = Tn [n, D, w] :=
    Finset.exists_mem_eq_sup _ ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ _
  rw [supTime, hsup]
  exact hT n D w cap hn hD (Nat.lt_succ_iff.1 (Finset.mem_range.1 hw))

/-- **The bound of Theorem 17 for the host.**  The parameter routines compute `Dfun n` from `n` and
`Gfun D` from `D`.  These agree with the parameters `D n` and `g n` of the claim, which are defined
with real powers, and the routines run within the bound. -/
theorem obeysBound17_hostTime (D g : ℕ → ℕ) {Dfun Gfun tD tG : ℕ → ℕ} (hDf : ∀ n, Dfun n = D n)
    (hGf : ∀ n, 1 ≤ n → Gfun (D n) = g n) (hD : Steps (fun θ => tD θ.n) budget)
    (hG : Steps (fun θ => tG θ.D) budget) :
    ObeysBound17 strassen D g (hostTime Dfun Gfun tD tG) := by
  obtain ⟨C, hC, hsteps⟩ := steps_hostRest hD hG
  refine ⟨C, hC, fun Tn T hT n U κ h16 hDn hg1 hg hκ hU => ?_⟩
  have hθ : CostParams.Hyp ⟨n, D n, g n, U, κ⟩ := ⟨h16, hDn, hg1, hg, hκ, hU⟩
  have hn1 : 1 ≤ n := hθ.one_le_n_nat
  have hD1 : 1 ≤ D n := hθ.one_le_D_nat
  have hsolver := cast_supTime_le hT hn1 hD1 (queryCapNat n (D n))
  have hrest : (hostRest tD tG ⟨n, D n, g n, U, κ⟩ : ℝ)
      ≤ C * ((n : ℝ) * g n * ((n : ℝ) ^ 2 / Real.sqrt (D n)) + budget ⟨n, D n, g n, U, κ⟩) :=
    hsteps _ hθ
  have hquery : 0 ≤ C * ((n : ℝ) * g n * ((n : ℝ) ^ 2 / Real.sqrt (D n))) := by positivity
  rw [hostTime_eq hθ tD tG Tn (hDf n) (hGf n hn1)]
  rw [queryCapNat_eq n hD1] at hsolver ⊢
  push_cast
  -- The calls cost `4ng T`; in the rest, `C ng · n²/√D ≤ 4ng · C n²/√D`.
  calc 4 * (n : ℝ) * g n * (supTime Tn n (D n) (queryCap n (D n)) : ℝ)
        + (hostRest tD tG ⟨n, D n, g n, U, κ⟩ : ℝ)
      ≤ 4 * (n : ℝ) * g n * T n (D n) (queryCap n (D n))
        + C * ((n : ℝ) * g n * ((n : ℝ) ^ 2 / Real.sqrt (D n)) + budget ⟨n, D n, g n, U, κ⟩) := by
        gcongr
    _ ≤ bound17 strassen D g C T n κ := by
        unfold bound17 budget
        linarith [hquery]

end Light.Sec3

end
end

section

/-!
# Theorem 17 for programs of the light language, with the two choices of parameters of Section 3.3

Theorem 17 reduces Exact Triangle to at most `4ng` instances of Lop-AE-SparseTri(n, D). As
a claim about programs: from every solver of Lop-AE-SparseTri there is a solver of Exact Triangle
whose time obeys the bound of the theorem, here with Strassen's algorithm for the matrix product
(`Claim.Theorem_17` with `strassen`).  The program is the host `et17`.

The host takes the procedures that compute `D` from `n` and `g` from `D` as parameters.  Here they
are the routines for the two choices of the proof of Theorem 19: "Let D be the largest power of four
with D ≤ n^{1/18} [...] and let g := ⌈D^{1/36}⌉", and "Let D := ⌊n^{1/18}⌋ and g := ⌈D^{0.0315}⌉".
The program is the solver's program, followed by the parameter routines (`paramProcs`), followed by
the procedures of the host.

1. The four routines are parameter procedures in the sense of the host (`paramProc_d5`,
   `paramProc_g5`, `paramProc_d26`, `paramProc_g26`).
2. The parameters and the numbers that the routines form are polynomially bounded
   (`polyBounded_paramD₅Nat`, `polyBounded_paramG₅Nat`, `polyBounded_wD5`, `polyBounded_wG5`,
   and the same for the second choice).  So the need of the host (word size, cells, depth of calls)
   is polynomially bounded if that of the solver is (`hostNeed_poly`).  With `et17_solves` this
   makes the host turn solvers into solvers (`host_of_paramProcs`).
3. The routines take `O(n)`, respectively `O(D)`, steps (`steps_tD5`, `steps_tG5`, `steps_tD26`,
   `steps_tG26`).  So the time of the host obeys the bound of the theorem (`obeysBound17_hostTime`).
   Together: `claim_theorem_17₅` and `claim_theorem_17₂₆`.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-! ## The parameter routines -/

/-- The six parameter routines, placed behind a program of length `o`, at the numbers `o`, …,
`o + 5`.  The arguments are the numbers of the routines that a routine calls. -/
private def paramProcs (o : ℕ) : Program :=
  [powLtBody, rootCeilBody o, d26Body (o + 1), d5Body (o + 2), g5Body (o + 1), g26Body (o + 1)]

/-- A bound on the numbers that `d26Body` forms. -/
private def wD26 (n : ℕ) : ℕ := (n + 1) * (paramD₂₆Nat n + 1) + 19

/-- A bound on the numbers that `d5Body` forms. -/
private def wD5 (n : ℕ) : ℕ := wD26 n + 4 * (paramD₂₆Nat n + 1)

/-- A bound on the numbers that `g5Body` forms. -/
private def wG5 (D : ℕ) : ℕ := D * paramG₅Nat D + 37

/-- A bound on the numbers that `g26Body` forms.  It looks for the least `g` with `g^2000 ≥ D^63`,
since `0.0315 = 63/2000`. -/
private def wG26 (D : ℕ) : ℕ := D ^ 63 * paramG₂₆Nat D + 2001

/-- The routine number `i` stands at the place `Q.length + i` of the whole program. -/
private theorem paramProcs_get (Q R : Program) {i : ℕ} {body : Stmt}
    (h : (paramProcs Q.length)[i]? = some body) :
    (Q ++ paramProcs Q.length ++ R)[Q.length + i]? = some body := by
  rw [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  exact getElem?_append_of_eq_some h R

/-- `d26Body` computes `⌊n^{1/18}⌋`. -/
private theorem paramProc_d26 (Q R : Program) :
    ParamProc (Q ++ paramProcs Q.length ++ R) (Q.length + 2) paramD₂₆Nat tD26 wD26 := by
  intro lim d x μ _ _ hw hd
  exact ⟨_, paramProcs_get Q R (i := 2) rfl, d26_spec (paramProcs_get Q R (i := 1) rfl)
    (paramProcs_get Q R (i := 0) rfl) hw (by omega)⟩

/-- `d5Body` computes the largest power of four that is at most `n^{1/18}`. -/
private theorem paramProc_d5 (Q R : Program) :
    ParamProc (Q ++ paramProcs Q.length ++ R) (Q.length + 3) paramD₅Nat tD5 wD5 := by
  intro lim d x μ _ _ hw hd
  have hroot : ((wD26 x : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by unfold wD5; exact_mod_cast (by omega)) hw
  have hpower : ((4 * (paramD₂₆Nat x + 1) : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by unfold wD5; exact_mod_cast (by omega)) hw
  exact ⟨_, paramProcs_get Q R (i := 3) rfl, d5_spec (paramProcs_get Q R (i := 2) rfl)
    (paramProcs_get Q R (i := 1) rfl) (paramProcs_get Q R (i := 0) rfl) hroot hpower (by omega)⟩

/-- `g5Body` computes `⌈D^{1/36}⌉`. -/
private theorem paramProc_g5 (Q R : Program) :
    ParamProc (Q ++ paramProcs Q.length ++ R) (Q.length + 4) paramG₅Nat tG5 wG5 := by
  intro lim d x μ hx _ hw hd
  exact ⟨_, paramProcs_get Q R (i := 4) rfl, g5_spec (paramProcs_get Q R (i := 1) rfl)
    (paramProcs_get Q R (i := 0) rfl) hx hw (by omega)⟩

/-- `g26Body` computes `⌈D^{0.0315}⌉`. -/
private theorem paramProc_g26 (Q R : Program) :
    ParamProc (Q ++ paramProcs Q.length ++ R) (Q.length + 5) paramG₂₆Nat tG26 wG26 := by
  intro lim d x μ hx _ hw hd
  exact ⟨_, paramProcs_get Q R (i := 5) rfl, g26_spec (paramProcs_get Q R (i := 1) rfl)
    (paramProcs_get Q R (i := 0) rfl) hx hw (by omega)⟩

/-! ## The parameters and the words are polynomially bounded -/

/-- `⌊n^{1/18}⌋ ≤ n`. -/
private theorem polyBounded_paramD₂₆Nat : PolyBounded fun n _ => paramD₂₆Nat n :=
  PolyBounded.fst.of_le fun n _ => paramD₂₆Nat_le n

/-- The largest power of four that is at most `n^{1/18}` is at most `⌊n^{1/18}⌋`; the `+ 1` serves
`n = 0`. -/
private theorem polyBounded_paramD₅Nat : PolyBounded fun n _ => paramD₅Nat n :=
  (by growth_poly [polyBounded_paramD₂₆Nat] :
    PolyBounded fun n _ => paramD₂₆Nat n + 1).of_le fun n _ => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [paramD₅Nat]
    · exact (paramD₅Nat_le_paramD₂₆Nat hn).trans (Nat.le_succ _)

/-- `⌈D^{1/36}⌉ ≤ D`; the `+ 1` serves `D = 0`. -/
private theorem polyBounded_paramG₅Nat {D : ℕ → ℕ} (hD : PolyBounded fun n _ => D n) :
    PolyBounded fun n _ => paramG₅Nat (D n) :=
  (by growth_poly [hD] : PolyBounded fun n _ => D n + 1).of_le fun n _ => by
    rcases Nat.eq_zero_or_pos (D n) with h0 | hpos
    · simp [h0, paramG₅Nat, rootCeil]
    · exact (paramG₅Nat_le hpos).trans (Nat.le_succ _)

/-- `⌈D^{0.0315}⌉ ≤ D`; the `+ 1` serves `D = 0`. -/
private theorem polyBounded_paramG₂₆Nat {D : ℕ → ℕ} (hD : PolyBounded fun n _ => D n) :
    PolyBounded fun n _ => paramG₂₆Nat (D n) :=
  (by growth_poly [hD] : PolyBounded fun n _ => D n + 1).of_le fun n _ => by
    rcases Nat.eq_zero_or_pos (D n) with h0 | hpos
    · simp [h0, paramG₂₆Nat, rootCeil]
    · exact (paramG₂₆Nat_le hpos).trans (Nat.le_succ _)

/-- The numbers of `d26Body`. -/
private theorem polyBounded_wD26 : PolyBounded fun n _ => wD26 n := by
  unfold wD26
  growth_poly [polyBounded_paramD₂₆Nat]

/-- The numbers of `d5Body`. -/
private theorem polyBounded_wD5 : PolyBounded fun n _ => wD5 n := by
  unfold wD5
  growth_poly [polyBounded_wD26, polyBounded_paramD₂₆Nat]

/-- The numbers of `g5Body`. -/
private theorem polyBounded_wG5 : PolyBounded fun n _ => wG5 (paramD₅Nat n) := by
  unfold wG5
  growth_poly [polyBounded_paramD₅Nat, polyBounded_paramG₅Nat polyBounded_paramD₅Nat]

/-- The numbers of `g26Body`. -/
private theorem polyBounded_wG26 : PolyBounded fun n _ => wG26 (paramD₂₆Nat n) := by
  unfold wG26
  growth_poly [polyBounded_paramD₂₆Nat, polyBounded_paramG₂₆Nat polyBounded_paramD₂₆Nat]

/-! ## The time of the parameter routines -/

/-- `⌊n^{1/18}⌋ ≤ n`. -/
private theorem steps_paramD₂₆Nat : StepsMon (fun θ => paramD₂₆Nat θ.n) 1 0 0 :=
  steps_n.of_le fun θ _ => paramD₂₆Nat_le θ.n

/-- `d26Body` takes a constant number of steps for each number up to `⌊n^{1/18}⌋ + 1`. -/
private theorem steps_tD26 : StepsMon (fun θ => tD26 θ.n) 1 0 0 := by
  unfold tD26
  growth [steps_paramD₂₆Nat]

/-- `d5Body` calls `d26Body` and then multiplies by four `⌊log₄ ⌊n^{1/18}⌋⌋` times. -/
private theorem steps_tD5 : StepsMon (fun θ => tD5 θ.n) 1 0 0 := by
  unfold tD5
  growth [steps_tD26, steps_paramD₂₆Nat, Scale.SoftO.log]

/-- `g5Body` takes a constant number of steps for each number up to `⌈D^{1/36}⌉ ≤ D`. -/
private theorem steps_tG5 : StepsMon (fun θ => tG5 θ.D) 0 2 0 := by
  have hg : StepsMon (fun θ => paramG₅Nat θ.D) 0 2 0 :=
    steps_D.of_le fun _ hθ => paramG₅Nat_le hθ.one_le_D_nat
  unfold tG5
  growth [hg]

/-- `g26Body` takes a constant number of steps for each number up to `⌈D^{0.0315}⌉ ≤ D`. -/
private theorem steps_tG26 : StepsMon (fun θ => tG26 θ.D) 0 2 0 := by
  have hg : StepsMon (fun θ => paramG₂₆Nat θ.D) 0 2 0 :=
    steps_D.of_le fun _ hθ => paramG₂₆Nat_le hθ.one_le_D_nat
  unfold tG26
  growth [hg]

/-! ## The host with parameter routines -/

/-- The host over two of the parameter routines, at the places `i` and `j` of `paramProcs`, turns a
solver of Lop-AE-SparseTri into a solver of Exact Triangle and keeps the need polynomial. -/
private theorem host_of_paramProcs {Dfun Gfun tD tG wD wG : ℕ → ℕ} {i j : ℕ}
    (hD : ∀ Q R, ParamProc (Q ++ paramProcs Q.length ++ R) (Q.length + i) Dfun tD wD)
    (hG : ∀ Q R, ParamProc (Q ++ paramProcs Q.length ++ R) (Q.length + j) Gfun tG wG)
    (hpos : ∀ n, 1 ≤ n → 1 ≤ Dfun n)
    (hpoly : ∀ r, PolyNeedN r → PolyNeed (hostNeed Dfun Gfun wD wG r)) :
    ∀ (Q : Program) (pS : ℕ) (Tn : List ℕ → ℕ) (r : List ℕ → Need), PolyNeedN r →
      SolvesN lopDetectTask Q pS Tn r →
      ∃ (R : Program) (p' : ℕ), Solves etTask (Q ++ R) p' (hostTime Dfun Gfun tD tG Tn)
        (hostNeed Dfun Gfun wD wG r) ∧ PolyNeed (hostNeed Dfun Gfun wD wG r) := by
  intro Q pS Tn r hr hs
  have h := et17_solves (P₀ := Q ++ paramProcs Q.length) (hs.append _) (hD Q) (hG Q) hpos
  rw [List.append_assoc] at h
  exact ⟨_, _, h, hpoly r hr⟩

/-- **Theorem 17** for programs of the light language, with D "the largest power of four with D ≤
n^{1/18}" and "g := ⌈D^{1/36}⌉". -/
theorem claim_theorem_17₅ : Claim.Theorem_17 lightModel strassen paramD₅ paramG₅ :=
  claim17_of_host strassen paramD₅ paramG₅ _ _
    (host_of_paramProcs paramProc_d5 paramProc_g5 (fun n _ => one_le_paramD₅Nat n) fun _ =>
      hostNeed_poly polyBounded_paramD₅Nat (polyBounded_paramG₅Nat polyBounded_paramD₅Nat)
        polyBounded_wD5 polyBounded_wG5)
    (obeysBound17_hostTime paramD₅ paramG₅ paramD₅Nat_eq (fun n _ => paramG₅Nat_eq n)
      steps_tD5.withinBuild steps_tG5.withinBuild)

/-- **Theorem 17** for programs of the light language, with "D := ⌊n^{1/18}⌋ and g :=
⌈D^{0.0315}⌉". -/
theorem claim_theorem_17₂₆ : Claim.Theorem_17 lightModel strassen paramD₂₆ paramG₂₆ :=
  claim17_of_host strassen paramD₂₆ paramG₂₆ _ _
    (host_of_paramProcs paramProc_d26 paramProc_g26 (fun _ hn => one_le_paramD₂₆Nat hn) fun _ =>
      hostNeed_poly polyBounded_paramD₂₆Nat (polyBounded_paramG₂₆Nat polyBounded_paramD₂₆Nat)
        polyBounded_wD26 polyBounded_wG26)
    (obeysBound17_hostTime paramD₂₆ paramG₂₆ paramD₂₆Nat_eq (fun _ hn => paramG₂₆Nat_eq hn)
      steps_tD26.withinBuild steps_tG26.withinBuild)

end Light.Sec3

end
end

section

/-!
# Theorem 19 from Theorem 17 and Corollaries 15 and 16

Theorem 17 reduces Exact Triangle to `4 n g` calls of Lop-AE-SparseTri plus some extra time.  The
proof of Theorem 19 puts in the cost of one call (Corollary 15 or Corollary 16) and the parameters
`D` and `g`, and adds up.  Both routes have the same three steps:

1. the parameters satisfy the hypotheses of Theorem 17 and of the corollary (`Theorem19.choice_*`);
2. one call, with the reading of its answers, costs `O(I)` (`call_cost_corollary_15` and
   `call_cost_corollary_16`);
3. the sum of all terms is `O(κ P)` (`Theorem19.total_*`, the calculation of the proof of
   Theorem 19).

`time_le_of_calls` puts the three steps together.  The result keeps the dependence on `κ`
(`Claim.Theorem_19_explicit`).  From it follow the two bounds as printed, for every constant `κ`
(`Claim.Theorem_19_explicit.eventually_le`), and a bound for all sizes and all bounds on the
weights, which is what Theorem 21 is applied to (`exactTriangleUniform_of_explicit`): small sizes by
brute force (`dominated_bruteForce`), large sizes by the explicit bound with
`κ = max 1 (log u / log s)` (`dominated_explicit`).
-/

@[expose] public section

namespace ThreeSumApsp

/-- **How both routes of Theorem 19 end.**  Theorem 17 bounds the time by
`calls · call + C · extra`.  If one call costs at most `c I`, and if the calculation of the proof of
Theorem 19 bounds `calls · c I + C · extra` by `B`, then the time is at most `B`. -/
theorem time_le_of_calls {T calls call I extra B C c : ℝ}
    (h17 : T ≤ calls * call + C * extra) (hcall : call ≤ c * I)
    (hsum : calls * (c * I) + C * extra ≤ B) (hcalls : 0 ≤ calls) : T ≤ B :=
  (h17.trans (add_le_add (mul_le_mul_of_nonneg_left hcall hcalls) le_rfl)).trans hsum

/-- One call on the route through Corollary 16, with the reading of its answers, costs
`O(n²/D^{0.063})`: an instance has `|W| ≤ n²/√D` query pairs, so `|W| D^{0.437} ≤ n²/D^{0.063}`. -/
theorem call_cost_corollary_16 {n D : ℕ} {t C C₁₆ : ℝ} (hD : 1 ≤ D) (hC : 0 ≤ C) (hC₁₆ : 0 ≤ C₁₆)
    (ht : t ≤ C₁₆ * wantedBound n D (queryCap n D)) :
    t + C * ((n : ℝ) ^ 2 / Real.sqrt D)
      ≤ (2 * C₁₆ + C) * ((n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ)) := by
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hpos₁ : 0 < (D : ℝ) ^ (0.437 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hpos₂ : 0 < (D : ℝ) ^ (0.063 : ℝ) := Real.rpow_pos_of_pos hD0 _
  have hsqrt : Real.sqrt D = (D : ℝ) ^ (0.437 : ℝ) * (D : ℝ) ^ (0.063 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hD0]
    norm_num
  have hquery : (queryCap n D : ℝ) * (D : ℝ) ^ (0.437 : ℝ)
      ≤ (n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ) :=
    calc (queryCap n D : ℝ) * (D : ℝ) ^ (0.437 : ℝ)
        ≤ (n : ℝ) ^ 2 / Real.sqrt D * (D : ℝ) ^ (0.437 : ℝ) :=
          mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hpos₁.le
      _ = (n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ) := by
          rw [hsqrt]
          field_simp
  have hread := sq_div_sqrt_le_sq_div_rpow n hD (a := 0.063) (by norm_num)
  calc t + C * ((n : ℝ) ^ 2 / Real.sqrt D)
      ≤ C₁₆ * ((n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ) + (n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ))
          + C * ((n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ)) :=
        add_le_add (ht.trans (mul_le_mul_of_nonneg_left (add_le_add hquery le_rfl) hC₁₆))
          (mul_le_mul_of_nonneg_left hread hC)
    _ = (2 * C₁₆ + C) * ((n : ℝ) ^ 2 / (D : ℝ) ^ (0.063 : ℝ)) := by ring

/-- One call on the route through Corollary 15, with the reading of its answers, costs
`O(n² log² D / D^{1/18})`. -/
theorem call_cost_corollary_15 {n D : ℕ} {t C C₁₅ : ℝ} (hD : 4 ≤ D) (hC : 0 ≤ C)
    (ht : t ≤ C₁₅ * thinBound n D) :
    t + C * ((n : ℝ) ^ 2 / Real.sqrt D) ≤ (C₁₅ + C) * thinBound n D :=
  calc t + C * ((n : ℝ) ^ 2 / Real.sqrt D) ≤ C₁₅ * thinBound n D + C * thinBound n D :=
        add_le_add ht (mul_le_mul_of_nonneg_left (sq_div_sqrt_le_thinBound n hD) hC)
    _ = _ := by ring

/-- The deduction "By Theorem 5" in the proof of Theorem 19: from Theorem 17 (with
Strassen's algorithm) and the first case of Corollary 15, with `D` the largest power of four at most
`n^{1/18}` and `g = ⌈D^{1/36}⌉`. -/
theorem Theorem19.explicit_of_theorem_17_corollary_15 (M : DetTimeModel)
    (h17 : Claim.Theorem_17 M strassen paramD₅ paramG₅)
    (h15 : Claim.Corollary_15_first M) : Claim.Theorem_19_explicit M (1 / 648) 2 := by
  obtain ⟨C, hC, h17⟩ := h17
  obtain ⟨C₁₅, _, Td, hC₁₅, -, hTd, h15⟩ := h15
  obtain ⟨T, hT, h17⟩ := h17 Td hTd
  obtain ⟨C₀, -, htotal⟩ := Theorem19.total_theorem_5
  refine ⟨C₀ * (C₁₅ + C + C), T, hT, fun n κ u hn hκ hu => ?_⟩
  -- Step 1: the parameters.
  have P := Theorem19.choice_theorem_5 hn
  have hD16 := P.sixteen_le
  have h17 := h17 n κ u hD16 P.le_n P.one_le_ceil P.ceil_le_sqrt hκ hu
  -- Step 2: one call.
  have hcall := call_cost_corollary_15 (by omega) hC
    (h15 n (paramD₅ n) (queryCap n (paramD₅ n)) ⟨_, rfl⟩ (by omega) P.pow_eighteen_le
      (Nat.floor_le (by positivity))).2
  -- Step 3: the sum of the proof of Theorem 19.
  have hsum := htotal hn (a := C₁₅ + C) (b := C) (by positivity) hC hκ
  exact (time_le_of_calls h17 hcall hsum (by positivity)).trans_eq (by ring)

/-- The deduction "By Corollary 26" in the proof of Theorem 19: from Theorem 17 (with
Strassen's algorithm) and Corollary 16, with `D = ⌊n^{1/18}⌋` and `g = ⌈D^{0.0315}⌉`. -/
theorem Theorem19.explicit_of_theorem_17_corollary_16 (M : DetTimeModel)
    (h17 : Claim.Theorem_17 M strassen paramD₂₆ paramG₂₆)
    (h16 : Claim.Corollary_16 M) : Claim.Theorem_19_explicit M 0.00175 1 := by
  obtain ⟨C, hC, h17⟩ := h17
  obtain ⟨C₁₆, _, Td, hC₁₆, -, hTd, h16⟩ := h16
  obtain ⟨T, hT, h17⟩ := h17 Td hTd
  obtain ⟨C₀, -, htotal⟩ := Theorem19.total_corollary_26
  refine ⟨C₀ * (2 * C₁₆ + C + C), T, hT, fun n κ u hn hκ hu => ?_⟩
  -- Step 1: the parameters.
  have P := Theorem19.choice_corollary_26 hn
  have hD16 := P.sixteen_le
  have h17 := h17 n κ u hD16 P.le_n P.one_le_ceil P.ceil_le_sqrt hκ hu
  -- Step 2: one call.
  have hcall := call_cost_corollary_16 (by omega) hC hC₁₆
    (h16 n _ (queryCap n (paramD₂₆ n)) (by omega) P.pow_eighteen_le).2
  -- Step 3: the sum of the proof of Theorem 19.
  have hsum := htotal hn (a := 2 * C₁₆ + C) (b := C) (by positivity) hC hκ
  rw [pow_one]
  exact (time_le_of_calls h17 hcall hsum (by positivity)).trans_eq (by ring)

/-! ## The bounds as printed -/

/-- The explicit form along `u = n^κ`: for every `κ` and all large `n` the time is at most
`K max(κ, 1) n^{3-δ} (log n)^e`. -/
theorem Claim.Theorem_19_explicit.eventually_le {M : DetTimeModel} {δ : ℝ} {e : ℕ}
    (h : Claim.Theorem_19_explicit M δ e) :
    ∃ (K : ℝ) (T : ℕ → ℝ → ℝ), M.exactTriangle T ∧ ∀ κ : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      T n ((n : ℝ) ^ κ) ≤ K * max κ 1 * ((n : ℝ) ^ (3 - δ) * Real.log n ^ e) := by
  obtain ⟨K, T, hT, hb⟩ := h
  refine ⟨K, T, hT, fun κ => ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (16 ^ 18)] with n hn
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (le_trans (by norm_num) hn)
  exact (hb n (max κ 1) _ hn (le_max_right _ _)
    (Real.rpow_le_rpow_of_exponent_le hn1 (le_max_left _ _))).trans_eq (mul_assoc _ _ _).symm

/-- The first bound of Theorem 19 in the printed form, for every constant `κ ≥ 1`, from
the explicit form. -/
theorem Theorem19.first_of_explicit (M : DetTimeModel)
    (h : Claim.Theorem_19_explicit M (1 / 648) 2) : Claim.Theorem_19_first M := by
  obtain ⟨K, T, hT, hb⟩ := h.eventually_le
  exact fun κ _ => ⟨_, T, hT, hb κ⟩

/-- The second bound of Theorem 19 in the printed form, with
"O(n^{3-ε'} log n) ≤ O(n^{3-ε_T})", from the explicit form. -/
theorem Theorem19.second_of_explicit (M : DetTimeModel)
    (h : Claim.Theorem_19_explicit M 0.00175 1) : Claim.Theorem_19_second M := by
  obtain ⟨K, T, hT, hb⟩ := h.eventually_le
  exact fun κ _ => ⟨_, T, hT, by simpa only [pow_one] using hb κ,
    UpperPowPolylog.upperBigOPow ⟨_, _, hb κ⟩ (by norm_num)⟩

/-- The first deterministic line of Theorem 2, "Exact Triangle on n-vertex graphs in
O(n^{2.9983}) time", for the tripartite form of the problem, from the explicit form of Theorem 19
(`3 - ε_T = 2.9983`). -/
theorem exactTriangleIn_of_explicit (M : DetTimeModel)
    (h : Claim.Theorem_19_explicit M 0.00175 1) : Claim.ExactTriangleIn M 2.9983 := by
  obtain ⟨K, T, hT, hb⟩ := h.eventually_le
  exact fun κ _ => ⟨T, hT, UpperPowPolylog.upperBigOPow ⟨_, _, hb κ⟩ (by norm_num)⟩

/-! ## A bound for all sizes and all bounds on the weights -/

/-- The number `s` of vertices per part and the bound `u` on the weights. -/
structure SizeBound where
  /-- The number of vertices per part. -/
  s : ℕ
  /-- The bound on the absolute values of the weights. -/
  u : ℝ

/-- The time `uniformTime` without its constant: `s^{3-δ} (log s + 1)^e (1 + log u)²`. -/
private noncomputable abbrev uniformShape (δ : ℝ) (e : ℕ) (p : SizeBound) : ℝ :=
  (p.s : ℝ) ^ (3 - δ) * (Real.log p.s + 1) ^ e * (1 + logU p.u) ^ 2

/-- Each of the three factors of `uniformShape` is at least 1. -/
private theorem one_le_uniformShape {δ : ℝ} (e : ℕ) (hδ1 : δ ≤ 1) {p : SizeBound} (hs : 1 ≤ p.s) :
    1 ≤ uniformShape δ e p :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow (Nat.one_le_cast.2 hs) (by linarith)) (one_le_log_add_one_pow p.s e))
    (one_le_pow₀ (one_le_one_add_logU p.u))

/-- "Smaller instances are solved by brute force": below a fixed size `n₀`, the time
`s³ (1 + log u)` is `O(s^{3-δ} (log s + 1)^e (1 + log u)²)`, because `s^δ ≤ n₀^δ`. -/
private theorem dominated_bruteForce {δ : ℝ} (e n₀ : ℕ) (hδ0 : 0 ≤ δ) :
    Dominated (fun p : SizeBound => (1 ≤ p.s ∧ 1 ≤ p.u) ∧ p.s < n₀)
      (fun p => (p.s : ℝ) ^ 3 * (1 + logU p.u)) (uniformShape δ e) := by
  refine .of_le_const_mul (C := (n₀ : ℝ) ^ δ) (by positivity) fun p hp => ?_
  have hlog := one_le_log_add_one_pow p.s e
  have hwords := one_le_one_add_logU p.u
  have hs0 : (0 : ℝ) < p.s := Nat.cast_pos.2 hp.1.1
  have hsplit : (p.s : ℝ) ^ 3 = (p.s : ℝ) ^ δ * (p.s : ℝ) ^ (3 - δ) := by
    rw [← Real.rpow_add hs0, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have hsmall : (p.s : ℝ) ^ δ ≤ (n₀ : ℝ) ^ δ :=
    Real.rpow_le_rpow hs0.le (Nat.cast_le.2 hp.2.le) hδ0
  calc (p.s : ℝ) ^ 3 * (1 + logU p.u)
      = (p.s : ℝ) ^ δ * ((p.s : ℝ) ^ (3 - δ) * 1 * (1 + logU p.u) ^ 1) := by rw [hsplit]; ring
    _ ≤ (n₀ : ℝ) ^ δ * ((p.s : ℝ) ^ (3 - δ) * (Real.log p.s + 1) ^ e * (1 + logU p.u) ^ 2) := by
        gcongr
        norm_num

/-- Weights up to `u` are weights up to `s^κ` for `κ = max 1 (log u / log s)`. -/
private theorem le_rpow_max_log_div {s : ℕ} {u : ℝ} (hs : 3 ≤ s) (hu : 1 ≤ u) :
    u ≤ (s : ℝ) ^ max 1 (Real.log u / Real.log s) := by
  have hs0 : (0 : ℝ) < s := Nat.cast_pos.2 (by omega)
  have hlogs : 1 ≤ Real.log s := Real.one_le_log_natCast_of_three_le hs
  calc u = (s : ℝ) ^ (Real.log u / Real.log s) := by
        rw [Real.rpow_def_of_pos hs0, mul_div_cancel₀ _ (by linarith),
          Real.exp_log (zero_lt_one.trans_le hu)]
    _ ≤ (s : ℝ) ^ max 1 (Real.log u / Real.log s) :=
        Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.2 (by omega)) (le_max_right _ _)

/-- The exponent `max 1 (log u / log s)` is at most `1 + log u`. -/
private theorem max_log_div_le {s : ℕ} {u : ℝ} (hs : 3 ≤ s) (hu : 1 ≤ u) :
    max 1 (Real.log u / Real.log s) ≤ 1 + logU u := by
  refine max_le (one_le_one_add_logU u) ?_
  linarith [div_le_self (Real.log_nonneg hu) (Real.one_le_log_natCast_of_three_le hs),
    log_le_logU (zero_lt_one.trans_le hu)]

/-- From the size `16^18` on: the explicit bound of Theorem 19 with `κ = max 1 (log u / log s)`. -/
private theorem dominated_explicit {T : ℕ → ℝ → ℝ} {K δ : ℝ} {e : ℕ}
    (hb : ∀ (n : ℕ) (κ u : ℝ), 16 ^ 18 ≤ n → 1 ≤ κ → u ≤ (n : ℝ) ^ κ →
      T n u ≤ K * (κ * ((n : ℝ) ^ (3 - δ) * Real.log n ^ e))) :
    Dominated (fun p : SizeBound => (1 ≤ p.s ∧ 1 ≤ p.u) ∧ ¬ p.s < 16 ^ 18) (fun p => T p.s p.u)
      (uniformShape δ e) := by
  have h3 : ∀ p : SizeBound, ¬ p.s < 16 ^ 18 → 3 ≤ p.s := fun p hp =>
    (by norm_num : 3 ≤ 16 ^ 18).trans (not_lt.1 hp)
  refine (Dominated.of_exists_const (g := fun p => max 1 (Real.log p.u / Real.log p.s) *
    ((p.s : ℝ) ^ (3 - δ) * Real.log p.s ^ e)) ⟨K, fun p hp => ?_⟩ fun p _ => ?_).trans
    (.of_le fun p hp => ?_)
  · exact hb p.s _ p.u (not_lt.1 hp.2) (le_max_left _ _) (le_rpow_max_log_div (h3 p hp.2) hp.1.2)
  · positivity
  · have hκ := max_log_div_le (h3 p hp.2) hp.1.2
    have hlog := Real.log_natCast_nonneg p.s
    have hwords := le_self_pow₀ (one_le_one_add_logU p.u) two_ne_zero
    calc max 1 (Real.log p.u / Real.log p.s) * ((p.s : ℝ) ^ (3 - δ) * Real.log p.s ^ e)
        ≤ (1 + logU p.u) ^ 2 * ((p.s : ℝ) ^ (3 - δ) * (Real.log p.s + 1) ^ e) := by
          gcongr
          · exact hκ.trans hwords
          · linarith
      _ = uniformShape δ e p := by ring

/-- From the explicit form of Theorem 19, brute force for small instances
("smaller instances are solved by brute force") and two closure properties: Exact Triangle in time
`K s^{3-δ} (log s + 1)^e (1 + log u)²` for all `s` and `u`.

NOTE.  This step is not in the paper; see `Claim.ExactTriangleUniform` for why our rendering of
"Plug Theorem 19 into Theorem 21" needs it. -/
theorem exactTriangleUniform_of_explicit (M : DetTimeModel) {δ : ℝ} (e : ℕ) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hex : Claim.Theorem_19_explicit M δ e) (hbf : Claim.BruteForce M)
    (hch : Closure.ChooseBySize M) (hmono : Closure.MonoExactTriangle M) :
    Claim.ExactTriangleUniform M δ e := by
  obtain ⟨K, T, hT, hb⟩ := hex
  obtain ⟨C, hbf⟩ := hbf
  obtain ⟨C₀, hch⟩ := hch (16 ^ 18)
  have hshape : ∀ p : SizeBound, 1 ≤ p.s ∧ 1 ≤ p.u → 1 ≤ uniformShape δ e p := fun p hp =>
    one_le_uniformShape e hδ1 hp.1
  have hsmall := (dominated_bruteForce e (16 ^ 18) hδ0).const_mul_of_nonneg C fun p _ =>
    mul_nonneg (by positivity) (zero_le_one.trans (one_le_one_add_logU p.u))
  obtain ⟨K', hK'0, hK'⟩ := (Dominated.ite hsmall (dominated_explicit hb) fun p hp =>
    zero_le_one.trans (hshape p hp)).add (.const C₀ hshape)
  refine ⟨1 + K', le_add_of_nonneg_right hK'0,
    hmono _ _ (fun s u hs hu => ?_) (hch _ T hbf hT)⟩
  exact (hK' ⟨s, u⟩ ⟨hs, hu⟩).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
    (zero_le_one.trans (hshape ⟨s, u⟩ ⟨hs, hu⟩)))

end ThreeSumApsp

end
end

section

/-!
# Theorem 21(b): repeated squaring computes the distances

For Theorem 21(b): if no closed walk has negative weight, then squaring the weight matrix `⌈log₂ n⌉`
times in the (min,+)-product yields the distance matrix, and all finite entries that occur have
absolute value at most `nU`, where `U` bounds the edge weights (`theorem_21b_repeated_squaring`,
`theorem_21b_entries_bounded`).

Under this hypothesis, after `t` squarings the entry at `(i, j)` is the least weight of a walk from
`i` to `j` with at most `2^t` edges: it is the weight of such a walk (`exists_walk_of_entry`) and at
most the weight of every such walk (`entry_le_walkWeight`).  Cutting closed pieces out of a walk
shows that fewer than `n` edges are enough (`exists_short_walk`), and a walk of finite weight with
`k` edges has weight at most `kU` in absolute value (`abs_walkWeight_le`).
-/

public section

namespace ThreeSumApsp

namespace Theorem21

/-- The end of a walk that is followed by a second walk. -/
private theorem walkEnd_append {n : ℕ} (i : Fin n) (p q : List (Fin n)) :
    walkEnd i (p ++ q) = walkEnd (walkEnd i p) q := by
  induction p generalizing i with
  | nil => rfl
  | cons j p ih => exact ih j

/-- The weight of a walk that is followed by a second walk is the sum of the two weights. -/
private theorem walkWeight_append {R : Type} [AddCommGroup R] {n : ℕ}
    (w : Fin n → Fin n → WithTop R) (i : Fin n) (p q : List (Fin n)) :
    walkWeight w i (p ++ q) = walkWeight w i p + walkWeight w (walkEnd i p) q := by
  induction p generalizing i with
  | nil => simp [walkWeight, walkEnd]
  | cons j p ih => simp [walkWeight, walkEnd, ih, add_assoc]

/-- Every entry of the matrix after `t` squarings is the weight of a walk with at most `2^t` edges.
-/
theorem exists_walk_of_entry {R : Type} [AddCommGroup R] [LinearOrder R] {n : ℕ}
    (w : Fin n → Fin n → WithTop R) (t : ℕ) (i j : Fin n) :
    ∃ rest : List (Fin n), walkEnd i rest = j ∧ rest.length ≤ 2 ^ t ∧
      walkWeight w i rest = minPlusSquares w t i j := by
  induction t generalizing i j with
  | zero =>
    by_cases hij : i = j
    · subst hij
      exact ⟨[], rfl, by simp, by simp [walkWeight, minPlusSquares, weightMatrix]⟩
    · exact ⟨[j], rfl, by simp, by simp [walkWeight, minPlusSquares, weightMatrix, hij]⟩
  | succ t ih =>
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_inf Finset.univ ⟨i, Finset.mem_univ i⟩
      fun k => minPlusSquares w t i k + minPlusSquares w t k j
    obtain ⟨p, hpend, hplen, hpweight⟩ := ih i k
    obtain ⟨q, hqend, hqlen, hqweight⟩ := ih k j
    refine ⟨p ++ q, ?_, ?_, ?_⟩
    · rw [walkEnd_append, hpend, hqend]
    · rw [List.length_append, pow_succ]
      omega
    · rw [walkWeight_append, hpend, hpweight, hqweight]
      exact hk.symm

/-- A walk with at least `n` edges visits some vertex twice: it consists of a walk `p`, a closed
walk `c` with at least one edge, and a walk `q`. -/
private theorem exists_closed_piece {n : ℕ} (i : Fin n) (rest : List (Fin n))
    (h : n ≤ rest.length) :
    ∃ p c q : List (Fin n),
      rest = p ++ c ++ q ∧ c ≠ [] ∧ walkEnd (walkEnd i p) c = walkEnd i p := by
  -- Among the `rest.length + 1` vertices that the walk visits, two are equal.
  obtain ⟨a, b, hab, hb, hrep⟩ : ∃ a b : ℕ, a < b ∧ b ≤ rest.length ∧
      walkEnd i (rest.take a) = walkEnd i (rest.take b) := by
    obtain ⟨a, b, hne, hrep⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (rest.length + 1) => walkEnd i (rest.take k)) (by simp; omega)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨a, b, hlt, by omega, hrep⟩
    · exact ⟨b, a, hlt, by omega, hrep.symm⟩
  have htake : rest.take b = rest.take a ++ (rest.drop a).take (b - a) := by
    rw [← List.take_add, Nat.add_sub_cancel' hab.le]
  refine ⟨rest.take a, (rest.drop a).take (b - a), rest.drop b, ?_, ?_, ?_⟩
  · rw [← htake, List.take_append_drop]
  · refine List.ne_nil_of_length_pos ?_
    rw [List.length_take, List.length_drop]
    omega
  · rw [← walkEnd_append, ← htake, hrep]

/-- If no closed walk has negative weight, every walk can be replaced by a walk with the same ends,
fewer than `n` edges, no more edges than before, and no larger weight: cut out closed pieces. -/
theorem exists_short_walk {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] {n : ℕ}
    (w : Fin n → Fin n → WithTop R) (hw : NoNegativeCycle w) (i : Fin n) (rest : List (Fin n)) :
    ∃ rest' : List (Fin n), walkEnd i rest' = walkEnd i rest ∧ rest'.length < n ∧
      rest'.length ≤ rest.length ∧ walkWeight w i rest' ≤ walkWeight w i rest := by
  induction hlen : rest.length using Nat.strong_induction_on generalizing rest with
  | _ len ih =>
    rcases lt_or_ge rest.length n with hshort | hlong
    · exact ⟨rest, rfl, hshort, hlen.le, le_rfl⟩
    · -- The walk is `p`, then the closed walk `c`, then `q`; go on with `p`, then `q`.
      obtain ⟨p, c, q, rfl, hc, hclosed⟩ := exists_closed_piece i rest hlong
      have hend : walkEnd i (p ++ q) = walkEnd i (p ++ c ++ q) := by
        simp only [walkEnd_append, hclosed]
      have hweight : walkWeight w i (p ++ q) ≤ walkWeight w i (p ++ c ++ q) := by
        simp only [walkWeight_append, walkEnd_append, hclosed]
        gcongr
        exact le_add_of_nonneg_right (hw _ _ hclosed)
      have hless : (p ++ q).length < len := by
        have := List.length_pos_iff.mpr hc
        simp only [List.length_append] at hlen ⊢
        omega
      obtain ⟨rest', hend', hlt, hle, hweight'⟩ := ih _ hless (p ++ q) rfl
      exact ⟨rest', hend'.trans hend, hlt, by omega, hweight'.trans hweight⟩

/-- If no closed walk has negative weight, the entry after `t` squarings is at most the weight of
every walk with at most `2^t` edges. -/
theorem entry_le_walkWeight {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    {n : ℕ} (w : Fin n → Fin n → WithTop R) (hw : NoNegativeCycle w) (t : ℕ) (i : Fin n)
    (rest : List (Fin n)) (hlen : rest.length ≤ 2 ^ t) :
    minPlusSquares w t i (walkEnd i rest) ≤ walkWeight w i rest := by
  induction t generalizing i rest with
  | zero =>
    match rest, hlen with
    | [], _ => simp [walkWeight, walkEnd, minPlusSquares, weightMatrix]
    | [j], _ =>
      by_cases hij : i = j
      · -- The diagonal entry is 0, and a loop has weight at least 0.
        subst hij
        have h := hw i [i] rfl
        simpa [walkEnd, minPlusSquares, weightMatrix] using h
      · simp [walkWeight, walkEnd, minPlusSquares, weightMatrix, hij]
    | _ :: _ :: _, h => simp at h
  | succ t ih =>
    -- The walk is `p`, its first `2^t` edges, followed by `q`, the others.
    obtain ⟨p, q, rfl, hp, hq⟩ : ∃ p q, rest = p ++ q ∧ p.length ≤ 2 ^ t ∧ q.length ≤ 2 ^ t := by
      refine ⟨rest.take (2 ^ t), rest.drop (2 ^ t), (List.take_append_drop _ _).symm,
        List.length_take_le _ _, ?_⟩
      rw [List.length_drop]
      rw [pow_succ] at hlen
      omega
    rw [walkEnd_append, walkWeight_append]
    calc minPlusSquares w (t + 1) i (walkEnd (walkEnd i p) q)
        ≤ minPlusSquares w t i (walkEnd i p)
            + minPlusSquares w t (walkEnd i p) (walkEnd (walkEnd i p) q) :=
          Finset.inf_le (f := fun k =>
            minPlusSquares w t i k + minPlusSquares w t k (walkEnd (walkEnd i p) q))
            (Finset.mem_univ _)
      _ ≤ walkWeight w i p + walkWeight w (walkEnd i p) q := add_le_add (ih i p hp) (ih _ q hq)

/-- If the edge weights are at most `U` in absolute value, a walk of finite weight with `k` edges
has weight at most `kU` in absolute value. -/
theorem abs_walkWeight_le {R : Type} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R] {n : ℕ}
    (w : Fin n → Fin n → WithTop R) (U : R) (hwU : EdgeWeightsBoundedBy w U) (i : Fin n)
    (rest : List (Fin n)) (x : R) (hx : walkWeight w i rest = (x : WithTop R)) :
    |x| ≤ rest.length • U := by
  induction rest generalizing i x with
  | nil =>
    obtain rfl : x = 0 := (WithTop.coe_injective (hx : ((0 : R) : WithTop R) = x)).symm
    simp
  | cons j rest ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := WithTop.add_eq_coe.mp hx
    rw [← hab, List.length_cons, succ_nsmul']
    exact (abs_add_le a b).trans (add_le_add (hwU i j a ha.symm) (ih j b hb.symm))

end Theorem21

/-- For **Theorem 21(b)**, repeated squaring: if no closed walk has negative weight, then squaring
the weight matrix `⌈log₂ n⌉` times in the (min,+)-product yields the distance matrix.
(`Nat.clog 2 n` is `⌈log₂ n⌉`.)  Stated for weights in any linearly ordered commutative group, so
that it covers integer and real weights. -/
theorem theorem_21b_repeated_squaring {R : Type} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n : ℕ} (w : Fin n → Fin n → WithTop R) (hw : NoNegativeCycle w) :
    IsDistanceMatrix w (minPlusSquares w (Nat.clog 2 n)) := by
  intro i j
  constructor
  · obtain ⟨rest, hend, -, hweight⟩ := Theorem21.exists_walk_of_entry w (Nat.clog 2 n) i j
    exact ⟨rest, hend, hweight⟩
  · rintro x ⟨rest, rfl, rfl⟩
    -- A shortest walk needs fewer than `n ≤ 2^⌈log₂ n⌉` edges.
    obtain ⟨rest', hend, hlt, -, hle⟩ := Theorem21.exists_short_walk w hw i rest
    rw [← hend]
    exact (Theorem21.entry_le_walkWeight w hw _ i rest'
      (hlt.le.trans (Nat.le_pow_clog (by norm_num) n))).trans hle

/-- For **Theorem 21(b)**, repeated squaring: a bound on the entries.  If the edge weights have
absolute value at most `U`, every finite entry of every matrix of the repeated squaring has absolute
value at most `nU`; with `U = n^ν` this is `n^{ν+1}`.

NOTE.  A missing edge has the weight `⊤` here, while the (min,+)-product of Theorem 21(b) is on
integer matrices with entries of absolute value at most `U` (`IsMinPlusProduct`).  Nothing is stated
here about replacing `⊤` by a large number. -/
theorem theorem_21b_entries_bounded {R : Type} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {n : ℕ} (w : Fin n → Fin n → WithTop R) (hw : NoNegativeCycle w) (U : R)
    (hU : 0 ≤ U) (hwU : EdgeWeightsBoundedBy w U) (t : ℕ) (i j : Fin n) (x : R)
    (hx : minPlusSquares w t i j = (x : WithTop R)) : |x| ≤ n • U := by
  -- The entry is the weight of a walk with at most `2^t` edges.  Cutting it short gives a walk with
  -- fewer than `n` edges, whose weight is no larger, and no smaller because the entry is a minimum.
  obtain ⟨rest, hend, hlen, hweight⟩ := Theorem21.exists_walk_of_entry w t i j
  obtain ⟨rest', hend', hlt, hlen', hle⟩ := Theorem21.exists_short_walk w hw i rest
  have hge := Theorem21.entry_le_walkWeight w hw t i rest' (hlen'.trans hlen)
  rw [hend', hend, hx] at hge
  have hshort : walkWeight w i rest' = (x : WithTop R) :=
    le_antisymm (hle.trans (hweight.trans hx).le) hge
  exact (Theorem21.abs_walkWeight_le w U hwU i rest' x hshort).trans
    (nsmul_le_nsmul_left hU hlt.le)

end ThreeSumApsp

end
end

section

/-!
# Repeated squaring on lists of integers

For Theorem 21(b): if no closed walk has negative weight, then squaring the weight matrix `⌈log₂ n⌉`
times in the (min,+)-product yields the distance matrix, and all finite entries that occur have
absolute value at most `nU`, where `U` bounds the edge weights. The matrices of the repeated
squaring have entries that may be `+∞`, while a solver for the (min,+)-product works on integers.
Here `+∞` is written as the integer `3nU`.

* `squareList n U ADJ W t` is the list, row by row, after `t` rounds.  A round is a (min,+)-product
  of the list with itself, after which every entry above `nU` is set back to `3nU`.
* One round is right (`Encodes.square`): finite entries have absolute value at most `nU`, so a sum
  with an infinite term is at least `2nU`, and a finite sum is the sum of the two codes.
* By induction the list holds the matrix `minPlusSquares` of the repeated squaring, entry
  by entry (`encodes_squareList`), and after `⌈log₂ n⌉` rounds it holds the distances
  (`squareList_distances`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## Entries that may be infinite, as integers -/

/-- The list `L` holds, row by row, the matrix `D`, with `INF` for `+∞`: the code `d.untopD INF` of
an entry `d` is the number itself, or `INF` if `d = +∞`. -/
def Encodes (n : ℕ) (INF : ℤ) (L : List ℤ) (D : Fin n → Fin n → WithTop ℤ) : Prop :=
  ∀ i j : Fin n, entry n L i j = (D i j).untopD INF

/-- Every number above `thr` becomes `INF`. -/
def clip (thr INF x : ℤ) : ℤ := if thr < x then INF else x

/-- A code is at least `-B` if `3B` stands for `+∞` and the numbers are bounded by `B`. -/
private theorem neg_le_untopD {B : ℤ} (hB : 0 ≤ B) {d : WithTop ℤ}
    (hd : ∀ x : ℤ, d = (x : WithTop ℤ) → |x| ≤ B) : -B ≤ d.untopD (3 * B) := by
  cases d with
  | top => rw [WithTop.untopD_top]; omega
  | coe x => exact (abs_le.1 (hd x rfl)).1

/-- If a sum of two entries is `+∞`, then the two codes add up to at least `2B`. -/
private theorem two_mul_le_untopD_add_untopD {B : ℤ} (hB : 0 ≤ B) {d d' : WithTop ℤ}
    (hd : ∀ x : ℤ, d = (x : WithTop ℤ) → |x| ≤ B) (hd' : ∀ x : ℤ, d' = (x : WithTop ℤ) → |x| ≤ B)
    (h : d + d' = ⊤) : 2 * B ≤ d.untopD (3 * B) + d'.untopD (3 * B) := by
  have hlow := neg_le_untopD hB hd
  have hlow' := neg_le_untopD hB hd'
  rcases WithTop.add_eq_top.1 h with rfl | rfl
  · rw [WithTop.untopD_top]; omega
  · rw [WithTop.untopD_top]; omega

/-- If a sum of two entries is a number, then the two codes add up to this number. -/
private theorem untopD_add_untopD_of_coe {INF y : ℤ} {d d' : WithTop ℤ}
    (h : d + d' = (y : WithTop ℤ)) : d.untopD INF + d'.untopD INF = y := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := WithTop.add_eq_coe.1 h
  exact hab

/-! ## The lists of the repeated squaring -/

/-- The weight matrix of the graph (0 on the diagonal), row by row, with `INF` where there is no
edge. -/
def weightList (n : ℕ) (INF : ℤ) (ADJ W : List ℤ) : List ℤ :=
  (List.range (n * n)).map fun q =>
    if q / n = q % n then 0 else if ADJ.getD q 0 = 1 then W.getD q 0 else INF

/-- The matrix after `t` squarings, row by row, with `3nU` for `+∞`. -/
def squareList (n U : ℕ) (ADJ W : List ℤ) : ℕ → List ℤ
  | 0 => weightList n (3 * (n * U : ℕ)) ADJ W
  | t + 1 =>
    (minPlusList n (squareList n U ADJ W t) (squareList n U ADJ W t)).map
      (clip (n * U : ℕ) (3 * (n * U : ℕ)))

/-- Each list of the repeated squaring has `n²` entries. -/
theorem length_squareList (n U : ℕ) (ADJ W : List ℤ) (t : ℕ) :
    (squareList n U ADJ W t).length = n * n := by
  cases t <;> simp [squareList, weightList, length_minPlusList]

/-- The list of the weights holds the weight matrix of the graph. -/
theorem encodes_weightList (n : ℕ) (INF : ℤ) (ADJ W : List ℤ) :
    Encodes n INF (weightList n INF ADJ W) (weightMatrix (graphOf n ADJ W)) := by
  intro i j
  rw [entry, weightList, List.getD_map_range _ (Nat.mul_add_lt_mul i.isLt j.isLt),
    Nat.mul_add_div_of_lt j.isLt,
    Nat.mul_add_mod_of_lt j.isLt]
  simp only [weightMatrix, Matrix.of_apply, graphOf, Fin.ext_iff]
  split_ifs <;> rfl

/-- **One round.**  If a list holds a matrix `D` whose finite entries are bounded by `B`, with `3B`
for `+∞`, and the finite entries of the (min,+)-product of `D` with itself are bounded by `B` too,
then the (min,+)-product of the list with itself, with every entry above `B` set to `3B`, holds that
product. -/
theorem Encodes.square {n : ℕ} {B : ℤ} (hB : 1 ≤ B) {L : List ℤ}
    {D : Matrix (Fin n) (Fin n) (WithTop ℤ)} (hL : Encodes n (3 * B) L D)
    (hD : ∀ i j (x : ℤ), D i j = (x : WithTop ℤ) → |x| ≤ B)
    (hD' : ∀ i j (x : ℤ), minPlus D D i j = (x : WithTop ℤ) → |x| ≤ B) :
    Encodes n (3 * B) ((minPlusList n L L).map (clip B (3 * B))) (minPlus D D) := by
  intro i j
  have hB0 : 0 ≤ B := by omega
  rw [entry, minPlusList, List.map_map, List.getD_map_range _ (Nat.mul_add_lt_mul i.isLt j.isLt),
    Function.comp_apply, Nat.mul_add_div_of_lt j.isLt, Nat.mul_add_mod_of_lt j.isLt]
  -- The entry `m` of the product of the lists is the smallest sum of two codes, attained at `k₁`.
  obtain ⟨k₁, hk₁, hmin⟩ := exists_minPlusEntry_eq i.pos L L i j
  lift k₁ to Fin n using hk₁
  rw [hL i k₁, hL k₁ j] at hmin
  have hle : ∀ k : Fin n,
      minPlusEntry n L L i j ≤ (D i k).untopD (3 * B) + (D k j).untopD (3 * B) := fun k => by
    rw [← hL i k, ← hL k j]
    exact minPlusEntry_le n L L i j k.isLt
  generalize minPlusEntry n L L i j = m at hmin hle
  -- The entry of the product of the matrices is the smallest sum of two entries, attained at `k₀`.
  have hinf : ∀ k, minPlus D D i j ≤ D i k + D k j := fun k => Finset.inf_le (Finset.mem_univ k)
  obtain ⟨k₀, -, hk₀⟩ : ∃ k₀ ∈ Finset.univ, minPlus D D i j = D i k₀ + D k₀ j :=
    Finset.exists_mem_eq_inf Finset.univ ⟨i, Finset.mem_univ i⟩ fun k => D i k + D k j
  cases hx : minPlus D D i j with
  | top =>
    -- Every sum is `+∞`, so `m ≥ 2B > B`, and `m` is set to `3B`.
    have hbig := two_mul_le_untopD_add_untopD hB0 (hD i k₁) (hD k₁ j) (top_le_iff.1 (hx ▸ hinf k₁))
    rw [WithTop.untopD_top, clip, if_pos (by omega)]
  | coe x =>
    -- The smallest sum is a number `x ≤ B`.  Then `m = x`, and `m` is not changed.
    have hxB := abs_le.1 (hD' i j x hx)
    have hmx : m ≤ x := (hle k₀).trans_eq (untopD_add_untopD_of_coe (hk₀.symm.trans hx))
    have hxm : x ≤ m := by
      cases hy : D i k₁ + D k₁ j with
      | top =>
        -- `x ≤ B ≤ 2B ≤ m`
        have hbig := two_mul_le_untopD_add_untopD hB0 (hD i k₁) (hD k₁ j) hy
        omega
      | coe y =>
        rw [hmin, untopD_add_untopD_of_coe hy]
        exact WithTop.coe_le_coe.1 (hx ▸ hy ▸ hinf k₁)
    rw [WithTop.untopD_coe, clip, if_neg (by omega)]
    omega

/-- The edge weights of the graph read from lists are bounded if the list of the weights is. -/
theorem edgeWeightsBoundedBy_graphOf {n : ℕ} {ADJ W : List ℤ} {U : ℤ} (hU : 0 ≤ U)
    (hW : AbsLe W U) : EdgeWeightsBoundedBy (graphOf n ADJ W) U := by
  intro i j x hx
  rw [graphOf] at hx
  split_ifs at hx
  · obtain rfl := WithTop.coe_injective hx
    exact AbsLe.abs_getD_le hU hW _
  · exact absurd hx WithTop.top_ne_coe

variable {n U : ℕ} {ADJ W : List ℤ}

/-- For Theorem 21(b): the finite entries of the matrices of the repeated squaring have absolute
value at most `nU`. -/
theorem abs_minPlusSquares_le (hW : AbsLe W U) (hc : NoNegativeCycle (graphOf n ADJ W)) (t : ℕ)
    (i j : Fin n) (x : ℤ)
    (hx : minPlusSquares (graphOf n ADJ W) t i j = (x : WithTop ℤ)) : |x| ≤ ((n * U : ℕ) : ℤ) := by
  simpa using theorem_21b_entries_bounded (graphOf n ADJ W) hc (U : ℤ) (by positivity)
    (edgeWeightsBoundedBy_graphOf (by positivity) hW) t i j x hx

/-- **Repeated squaring on lists.**  After `t` rounds the list holds the matrix after `t` squarings
(`minPlusSquares`). -/
theorem encodes_squareList (hn : 1 ≤ n) (hU : 1 ≤ U) (hW : AbsLe W U)
    (hc : NoNegativeCycle (graphOf n ADJ W)) (t : ℕ) :
    Encodes n (3 * (n * U : ℕ)) (squareList n U ADJ W t) (minPlusSquares (graphOf n ADJ W) t) := by
  induction t with
  | zero => exact encodes_weightList _ _ _ _
  | succ t ih =>
    exact Encodes.square (by exact_mod_cast Nat.mul_pos hn hU) ih (abs_minPlusSquares_le hW hc t)
      (abs_minPlusSquares_le hW hc (t + 1))

/-- The entries of the lists of the repeated squaring are bounded by `3nU`. -/
theorem abs_squareList_le (hn : 1 ≤ n) (hU : 1 ≤ U) (hW : AbsLe W U)
    (hc : NoNegativeCycle (graphOf n ADJ W)) (t : ℕ) :
    AbsLe (squareList n U ADJ W t) (3 * (n * U) : ℕ) := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Nat.exists_eq_mul_add_of_lt_mul (length_squareList n U ADJ W t ▸ hq)
  rw [← List.getD_eq_getElem _ 0 hq, ← entry, encodes_squareList hn hU hW hc t ⟨a, ha⟩ ⟨b, hb⟩]
  cases hd : minPlusSquares (graphOf n ADJ W) t ⟨a, ha⟩ ⟨b, hb⟩ with
  | top =>
    rw [WithTop.untopD_top, abs_of_nonneg (by positivity)]
    exact le_of_eq (by push_cast; rfl)
  | coe y =>
    have hy := abs_minPlusSquares_le hW hc t _ _ y hd
    rw [WithTop.untopD_coe]
    omega

/-- **The answer.**  After `⌈log₂ n⌉` rounds the list holds the distances: an entry is `3nU` if and
only if the distance is `+∞`, and it is the distance otherwise. -/
theorem squareList_distances (hn : 1 ≤ n) (hU : 1 ≤ U) (hW : AbsLe W U)
    (hc : NoNegativeCycle (graphOf n ADJ W)) :
    ∃ dist : Fin n → Fin n → WithTop ℤ, IsDistanceMatrix (graphOf n ADJ W) dist ∧ ∀ i j : Fin n,
      (dist i j = ⊤ → entry n (squareList n U ADJ W (Nat.clog 2 n)) i j = 3 * (n * U : ℕ)) ∧
      ∀ z : ℤ, dist i j = (z : WithTop ℤ) →
        entry n (squareList n U ADJ W (Nat.clog 2 n)) i j = z ∧ z ≠ 3 * (n * U : ℕ) := by
  refine ⟨minPlusSquares (graphOf n ADJ W) (Nat.clog 2 n), theorem_21b_repeated_squaring _ hc,
    fun i j => ⟨fun h => ?_, fun z h => ?_⟩⟩
  · rw [encodes_squareList hn hU hW hc _ i j, h, WithTop.untopD_top]
  · rw [encodes_squareList hn hU hW hc _ i j, h, WithTop.untopD_coe]
    have hz := abs_le.1 (abs_minPlusSquares_le hW hc _ i j z h)
    have hpos : 1 ≤ n * U := Nat.mul_pos hn hU
    exact ⟨rfl, by omega⟩

end ThreeSumApsp.Spec

end
end

section

/-!
# APSP by repeated squaring: the three passes over the matrix

For Theorem 21(b).  The host for APSP keeps the current matrix as a list of
`n²` integers, in which a large number `INF` stands for `+∞`.  This file has its three simple
passes, each with its specification (`clip_meets`, `apInit_meets`, `apOut_meets`).

* clip(len, thr, INF, src, dst) copies `len` cells from `src` to `dst` and replaces every number
  above `thr` by `INF`.
* apInit(n, INF, adj, w, A) writes the weight matrix of the graph to `A`: 0 on the diagonal, the
  weight where there is an edge, `INF` elsewhere.
* apOut(len, INF, A, out) writes two cells for each cell of `A`: (0, 0) for `INF`, and (1, x) for
  any other number `x`.

In each proof the memory after j rounds is written down (`wrote`, `zeroedDiag`), one lemma says what
a round does to the state, and the loop rule does the rest.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## clip -/

namespace Clip

/-- The number of cells. -/
abbrev Len : ℕ := 0
/-- The threshold. -/
abbrev Thresh : ℕ := 1
/-- The number that stands for +∞. -/
abbrev Big : ℕ := 2
/-- The address of the source. -/
abbrev Src : ℕ := 3
/-- The address of the destination. -/
abbrev Dst : ℕ := 4
/-- The counter q. -/
abbrev Idx : ℕ := 5

end Clip

open Clip in
/-- clip(len, thr, INF, src, dst): for q < len, dst[q] := INF if src[q] > thr, and src[q]
otherwise. -/
def clipBody : Stmt :=
  .for Idx (v Len) (
    .ite (v Thresh <' M (v Src +' v Idx))
      (.store (v Dst +' v Idx) (v Big))
      (.store (v Dst +' v Idx) (M (v Src +' v Idx))))

/-- **clip** writes the clipped list to dst, changes nothing else, and takes at most 23 len + 6
steps. -/
theorem clip_meets {p : ℕ} (hp : P[p]? = some clipBody) {μ : ℕ → ℤ} {src dst : ℕ} {thr INF : ℤ}
    {L : List ℤ} (hL : Seg μ src L) (hw : (lim.space : ℤ) ≤ lim.word)
    (hsrc : src + L.length ≤ lim.space) (hdst : dst + L.length ≤ lim.space)
    (hsep : src + L.length ≤ dst ∨ dst + L.length ≤ src) :
    Meets lim P p d [L.length, thr, INF, src, dst] μ (23 * L.length + 6) fun _ μ' =>
      Seg μ' dst (L.map (clip thr INF)) ∧ SameOutside μ μ' dst L.length := by
  refine .of_body hp ?_
  refine Ends.forFrame (fun j μ' => μ' = wrote μ dst (fun i => clip thr INF (L.getD i 0)) j)
    L.length wrote_zero.symm ?round ?done (hT := by simp; omega)
  case round =>
    intro j μ' hj hμ
    have hread : μ' (src + j) = L.getD j 0 :=
      hμ ▸ (wrote_rest (by omega)).trans (hL.getD hj 0)
    have hnext : Function.update μ' (dst + j) (clip thr INF (L.getD j 0)) = _ := hμ ▸ wrote_succ
    -- from here on x = src[j]
    generalize L.getD j 0 = x at hread hnext
    -- if Thresh < mem[Src + Idx]
    refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by light_side)
    · have hc' : thr < x := by simpa [hread] using hc
      rw [clip, if_pos hc'] at hnext
      -- mem[Dst + Idx] := Big
      light_store (dst + j) INF
      exact ⟨rfl, hnext⟩
    · have hc' : ¬ thr < x := by simpa [hread] using hc
      rw [clip, if_neg hc'] at hnext
      -- mem[Dst + Idx] := mem[Src + Idx]
      light_store (dst + j) x using hread
      exact ⟨rfl, hnext⟩
  case done =>
    rintro _ rfl
    dsimp only
    exact ⟨seg_wrote_map _ L, sameOutside_wrote le_rfl⟩

/-! ## apInit -/

namespace ApInit

/-- The number n of vertices. -/
abbrev Verts : ℕ := 0
/-- The number that stands for +∞. -/
abbrev Big : ℕ := 1
/-- The address of the adjacency matrix. -/
abbrev AdjAt : ℕ := 2
/-- The address of the weights. -/
abbrev WtsAt : ℕ := 3
/-- The address of A. -/
abbrev Mat : ℕ := 4
/-- The counter of both passes. -/
abbrev Idx : ℕ := 5
/-- n², in the first pass. -/
abbrev Cells : ℕ := 6
/-- The address of the diagonal cell, in the second pass. -/
abbrev Diag : ℕ := 6

end ApInit

open ApInit in
/-- The round of the first pass: A[q] := w[q] if adj[q] = 1, and INF otherwise. -/
def apInitFill : Stmt :=
  .ite (M (v AdjAt +' v Idx) =' k 1) (.store (v Mat +' v Idx) (M (v WtsAt +' v Idx)))
    (.store (v Mat +' v Idx) (v Big))

open ApInit in
/-- The round of the second pass: the diagonal cell becomes 0; the next one is n + 1 cells on. -/
def apInitDiag : Stmt := .store (v Diag) (k 0) ;; .set Diag (v Diag +' v Verts +' k 1)

open ApInit in
/-- apInit(n, INF, adj, w, A): the first pass fills the n² cells of A, the second pass puts 0 on the
diagonal. -/
def apInitBody : Stmt :=
  .set Cells (v Verts *' v Verts) ;;
  .for Idx (v Cells) apInitFill ;;
  .set Diag (v Mat) ;;
  .for Idx (v Verts) apInitDiag

/-- The entry number q of the weight matrix, the diagonal apart. -/
def apInitCell (INF : ℤ) (ADJ W : List ℤ) (q : ℕ) : ℤ :=
  if ADJ.getD q 0 = 1 then W.getD q 0 else INF

/-- The memory μ after the first j diagonal cells of the matrix at A have become 0. -/
def zeroedDiag (μ : ℕ → ℤ) (A n j : ℕ) : ℕ → ℤ :=
  fun a => if ∃ i < j, a = A + i * (n + 1) then 0 else μ a

private theorem zeroedDiag_zero {μ : ℕ → ℤ} {A n : ℕ} : zeroedDiag μ A n 0 = μ := by
  funext a
  simp [zeroedDiag]

/-- What round j of the second pass writes. -/
private theorem zeroedDiag_succ {μ : ℕ → ℤ} {A n : ℕ} (j : ℕ) :
    Function.update (zeroedDiag μ A n j) (A + j * (n + 1)) 0 = zeroedDiag μ A n (j + 1) := by
  funext a
  simp only [zeroedDiag, Nat.exists_lt_succ_right, Function.update_apply]
  by_cases h : a = A + j * (n + 1) <;> simp [h]

/-- After both passes the weight matrix stands at A. -/
private theorem seg_zeroedDiag_wrote {μ : ℕ → ℤ} {A n : ℕ} {INF : ℤ} {ADJ W : List ℤ} :
    Seg (zeroedDiag (wrote μ A (apInitCell INF ADJ W) (n * n)) A n n) A
      (weightList n INF ADJ W) := by
  intro q hq
  have hq' : q < n * n := by simpa [weightList] using hq
  have hdiag : (∃ i < n, A + q = A + i * (n + 1)) ↔ q / n = q % n :=
    ⟨fun ⟨i, hi, h⟩ => by
      obtain ⟨h1, h2⟩ := (Nat.eq_mul_succ_iff hi).1 (Nat.add_left_cancel h)
      rw [h1, h2],
    fun h => ⟨q % n, Nat.mod_lt_of_lt_mul hq', congrArg (A + ·)
      ((Nat.eq_mul_succ_iff (Nat.mod_lt_of_lt_mul hq')).2 ⟨h, rfl⟩)⟩⟩
  simp only [zeroedDiag, hdiag, wrote_done hq', weightList, List.getElem_map, List.getElem_range,
    apInitCell]

/-- Both passes change the n² cells of A only. -/
private theorem sameOutside_zeroedDiag {μ μ' : ℕ → ℤ} {A n j : ℕ} (h : SameOutside μ μ' A (n * n))
    (hj : j ≤ n) : SameOutside μ (zeroedDiag μ' A n j) A (n * n) := by
  intro a ha
  have hno : ¬ ∃ i < j, a = A + i * (n + 1) := by
    rintro ⟨i, hi, rfl⟩
    have := Nat.mul_add_lt_mul (show i < n by omega) (show i < n by omega)
    rw [Nat.mul_succ] at ha
    simp only [Outside] at ha
    omega
  rw [zeroedDiag, if_neg hno]
  exact h a ha

/-- The invariant of the second pass of apInit before round j; μ is the memory after the first
pass. -/
def ApInitInv (μ : ℕ → ℤ) (n adj w A : ℕ) (INF : ℤ) (j : ℕ) (σ : State) : Prop :=
  σ = ⟨frame [n, INF, adj, w, A, j, (A + j * (n + 1) : ℕ)], zeroedDiag μ A n j⟩

/-- **One round of the first pass of apInit**, for the cells adj[j] = x and w[j] = y: the weight y
where there is an edge, and INF where there is none. -/
private theorem apInitFill_spec {μ : ℕ → ℤ} {adj w A j : ℕ} {n INF nn x y : ℤ}
    (hx : μ (adj + j) = x) (hy : μ (w + j) = y) (hw : (lim.space : ℤ) ≤ lim.word)
    (hplace : adj + j < lim.space ∧ w + j < lim.space ∧ A + j < lim.space) :
    Ends lim P d apInitFill ⟨frame [n, INF, adj, w, A, j, nn], μ⟩ apInitFill.blockCost fun σ' =>
      σ' = ⟨frame [n, INF, adj, w, A, j, nn],
        Function.update μ (A + j) (if x = 1 then y else INF)⟩ := by
  unfold apInitFill
  -- if mem[AdjAt + Idx] = 1
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by light_side)
  · have hc' : x = 1 := by simpa [hx] using hc
    rw [if_pos hc']
    -- mem[Mat + Idx] := mem[WtsAt + Idx]
    light_store (A + j) y using hy
    rfl
  · have hc' : x ≠ 1 := by simpa [hx] using hc
    rw [if_neg hc']
    -- mem[Mat + Idx] := Big
    light_store (A + j) INF
    rfl

/-- **One round of the second pass of apInit**, for the address o of the diagonal cell.  The next
address o + n + 1 is computed also in the last round, so it has to fit. -/
private theorem apInitDiag_spec {μ : ℕ → ℤ} {n o : ℕ} {INF adj w A j : ℤ}
    (hw : (lim.space : ℤ) ≤ lim.word) (ho : o + n + 1 ≤ lim.space) :
    Ends lim P d apInitDiag ⟨frame [n, INF, adj, w, A, j, o], μ⟩ apInitDiag.blockCost fun σ' =>
      σ' = ⟨frame [n, INF, adj, w, A, j, (o + (n + 1) : ℕ)], Function.update μ o 0⟩ := by
  unfold apInitDiag
  -- mem[Diag] := 0 ; Diag := Diag + Verts + 1
  light_store o 0
  light_set (o + (n + 1) : ℕ)
  rfl

/-- **apInit** writes the weight matrix to A, changes nothing else, and takes at most
23 n² + 17 n + 18 steps.  Only n² cells are written; the space 2 n² is asked for because after the
last round of the second pass the local Diag holds A + n (n + 1), which has to fit. -/
theorem apInit_meets {p : ℕ} (hp : P[p]? = some apInitBody) {μ : ℕ → ℤ} {n adj w A : ℕ} {INF : ℤ}
    {ADJ W : List ℤ} (hn : 1 ≤ n) (lenADJ : ADJ.length = n * n) (lenW : W.length = n * n)
    (segADJ : Seg μ adj ADJ) (segW : Seg μ w W) (hw : (lim.space : ℤ) ≤ lim.word)
    (hadj : adj + n * n ≤ lim.space) (hwt : w + n * n ≤ lim.space)
    (hA : A + 2 * (n * n) ≤ lim.space) (sepADJ : adj + n * n ≤ A ∨ A + n * n ≤ adj)
    (sepW : w + n * n ≤ A ∨ A + n * n ≤ w) :
    Meets lim P p d [n, INF, adj, w, A] μ (23 * (n * n) + 17 * n + 18) fun _ μ' =>
      Seg μ' A (weightList n INF ADJ W) ∧ SameOutside μ μ' A (n * n) := by
  refine .of_body hp ?_
  have hnn : n ≤ n * n := Nat.le_mul_of_pos_left n hn
  have hword : (n : ℤ) * n ≤ lim.word := by exact_mod_cast (show ((n * n : ℕ) : ℤ) ≤ _ by omega)
  have hpos : 0 ≤ (n : ℤ) * n := by positivity
  unfold apInitBody
  -- Cells := Verts * Verts
  light_set (n * n : ℕ)
  -- for Idx < Cells: the first pass
  refine Ends.next _ (Ends.forFrame (fun j μ' => μ' = wrote μ A (apInitCell INF ADJ W) j)
    (n * n) wrote_zero.symm ?round ?done (hT := le_rfl)) (by simp [apInitFill]; omega)
  case round =>
    rintro j _ hj rfl
    -- the cells adj[j] and w[j] are as at the start
    have hadjCell : wrote μ A (apInitCell INF ADJ W) j (adj + j) = ADJ.getD j 0 :=
      (wrote_rest (by omega)).trans (segADJ.getD (lenADJ ▸ hj) 0)
    have hwtCell : wrote μ A (apInitCell INF ADJ W) j (w + j) = W.getD j 0 :=
      (wrote_rest (by omega)).trans (segW.getD (lenW ▸ hj) 0)
    refine (apInitFill_spec hadjCell hwtCell hw (by omega)).mono le_rfl ?_
    rintro _ rfl
    exact ⟨rfl, wrote_succ⟩
  case done =>
    rintro _ rfl
    -- Diag := Mat
    refine Ends.setToThen A ?_ (hT := by simp [apInitFill]; omega)
    -- for Idx < Verts: the second pass
    refine Ends.for (ApInitInv (wrote μ A (apInitCell INF ADJ W) (n * n)) n adj w A INF) n
      apInitDiag.blockCost ?start ?round ?done ?bound (by omega)
      (by simp [apInitFill, apInitDiag]; omega)
    case start =>
      rw [ApInitInv, zeroedDiag_zero, Nat.zero_mul, Nat.add_zero]
      exact congrArg (State.mk · _) (update_frame_setLocal _ _ _)
    case round =>
      rintro j _ hj - rfl
      have hrow := Nat.mul_add_le_mul hj (le_refl (n + 1))
      rw [Nat.mul_succ n n] at hrow
      refine (apInitDiag_spec hw (by omega)).mono le_rfl ?_
      rintro _ rfl
      exact ⟨rfl, by rw [ApInitInv, update_frame_setLocal, Nat.cast_succ, zeroedDiag_succ,
        Nat.succ_mul, Nat.add_assoc]; rfl⟩
    case done =>
      rintro _ - rfl
      exact ⟨seg_zeroedDiag_wrote, sameOutside_zeroedDiag (sameOutside_wrote le_rfl) le_rfl⟩
    case bound =>
      rintro j _ - - rfl
      exact ⟨trivial, rfl⟩

/-! ## apOut -/

namespace ApOut

/-- The number of cells of A. -/
abbrev Len : ℕ := 0
/-- The number that stands for +∞. -/
abbrev Big : ℕ := 1
/-- The address of A. -/
abbrev Mat : ℕ := 2
/-- The address of the output. -/
abbrev Out : ℕ := 3
/-- The counter q. -/
abbrev Idx : ℕ := 4
/-- The address out + 2q. -/
abbrev Pos : ℕ := 5

end ApOut

open ApOut in
/-- The two cells of the output for the cell A[q]. -/
def apOutWrite : Stmt :=
  .ite (M (v Mat +' v Idx) =' v Big)
    (.store (v Pos) (k 0) ;; .store (v Pos +' k 1) (k 0))
    (.store (v Pos) (k 1) ;; .store (v Pos +' k 1) (M (v Mat +' v Idx)))

open ApOut in
/-- The round of apOut for the cell A[q]. -/
def apOutRound : Stmt := apOutWrite ;; .set Pos (v Pos +' k 2)

open ApOut in
/-- apOut(len, INF, A, out): for q < len, the cells out[2q], out[2q + 1] become 0, 0 if A[q] = INF,
and 1, A[q] otherwise. -/
def apOutBody : Stmt := .set Pos (v Out) ;; .for Idx (v Len) apOutRound

/-- Cell number c of the output: cells 2q and 2q + 1 are 0, 0 if L[q] = INF, and 1, L[q]
otherwise. -/
def apOutCell (INF : ℤ) (L : List ℤ) (c : ℕ) : ℤ :=
  if L.getD (c / 2) 0 = INF then 0 else if c % 2 = 0 then 1 else L.getD (c / 2) 0

/-- What round q writes. -/
private theorem wrote_apOutCell_succ {μ : ℕ → ℤ} {out : ℕ} {INF : ℤ} {L : List ℤ} (q : ℕ) :
    Function.update (Function.update (wrote μ out (apOutCell INF L) (2 * q)) (out + 2 * q)
      (if L.getD q 0 = INF then 0 else 1)) (out + 2 * q + 1)
      (if L.getD q 0 = INF then 0 else L.getD q 0) =
        wrote μ out (apOutCell INF L) (2 * (q + 1)) := by
  have heven : apOutCell INF L (2 * q) = if L.getD q 0 = INF then 0 else 1 := by
    simp only [apOutCell, Nat.mul_div_cancel_left q Nat.two_pos, Nat.mul_mod_right, if_true]
  have hodd : apOutCell INF L (2 * q + 1) = if L.getD q 0 = INF then 0 else L.getD q 0 := by
    simp only [apOutCell, show (2 * q + 1) / 2 = q by omega, show (2 * q + 1) % 2 = 1 by omega,
      one_ne_zero, if_false]
  rw [← heven, wrote_succ, Nat.add_assoc, ← hodd, wrote_succ]
  rfl

/-- The invariant of the loop of apOut before round j. -/
def ApOutInv (μ : ℕ → ℤ) (A out : ℕ) (INF : ℤ) (L : List ℤ) (j : ℕ) (σ : State) : Prop :=
  σ = ⟨frame [L.length, INF, A, out, j, (out + 2 * j : ℕ)], wrote μ out (apOutCell INF L) (2 * j)⟩

/-- **The two stores of a round of apOut**, for the cell A[j] = x and the address o of the output.
-/
private theorem apOutWrite_spec {μ : ℕ → ℤ} {A out o j : ℕ} {n INF x : ℤ} (hread : μ (A + j) = x)
    (hw : (lim.space : ℤ) ≤ lim.word)
    (hplace : A + j < lim.space ∧ o + 1 < lim.space ∧ A + j ≠ o) :
    Ends lim P d apOutWrite ⟨frame [n, INF, A, out, j, o], μ⟩ apOutWrite.blockCost fun σ' =>
      σ' = ⟨frame [n, INF, A, out, j, o], Function.update (Function.update μ o
        (if x = INF then 0 else 1)) (o + 1) (if x = INF then 0 else x)⟩ := by
  unfold apOutWrite
  -- if mem[Mat + Idx] = Big
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by light_side)
  · have hc' : x = INF := by simpa [hread] using hc
    rw [if_pos hc', if_pos hc']
    -- mem[Pos] := 0 ; mem[Pos + 1] := 0
    light_store o 0
    light_store (o + 1) 0
    rfl
  · have hc' : x ≠ INF := by simpa [hread] using hc
    rw [if_neg hc', if_neg hc']
    -- mem[Pos] := 1 ; mem[Pos + 1] := mem[Mat + Idx]
    light_store o 1
    light_store (o + 1) x using Function.update_of_ne hplace.2.2, hread
    rfl

/-- **One round of apOut** writes the pair for the cell A[j] and moves Pos on by two. -/
private theorem apOutRound_spec {μ : ℕ → ℤ} {A out : ℕ} {INF : ℤ} {L : List ℤ} (hL : Seg μ A L)
    (hw : (lim.space : ℤ) ≤ lim.word) (hA : A + L.length ≤ lim.space)
    (hout : out + 2 * L.length ≤ lim.space) (hsep : A + L.length ≤ out ∨ out + 2 * L.length ≤ A)
    {j : ℕ} (hj : j < L.length) :
    Ends lim P d apOutRound
      ⟨frame [L.length, INF, A, out, j, (out + 2 * j : ℕ)], wrote μ out (apOutCell INF L) (2 * j)⟩
      apOutRound.blockCost fun σ' =>
        σ' = ⟨frame [L.length, INF, A, out, j, (out + 2 * (j + 1) : ℕ)],
          wrote μ out (apOutCell INF L) (2 * (j + 1))⟩ := by
  have hread : wrote μ out (apOutCell INF L) (2 * j) (A + j) = L.getD j 0 :=
    (wrote_rest (by omega)).trans (hL.getD hj 0)
  rw [← wrote_apOutCell_succ]
  refine Ends.next _ ((apOutWrite_spec hread hw (by omega)).mono le_rfl ?_)
    (by simp [apOutRound])
  rintro _ rfl
  -- Pos := Pos + 2
  exact Ends.setTo (out + 2 * (j + 1) : ℕ) rfl (by light_side) (by simp [apOutRound])

/-- What apOut leaves from the address `out` on: for each number of the list `L` a pair of cells.
Its first cell holds 0 if the number is `INF`; otherwise the pair holds 1 and the number. -/
def PairsAt (μ' : ℕ → ℤ) (out : ℕ) (INF : ℤ) (L : List ℤ) : Prop :=
  ∀ i (hi : i < L.length), (L[i] = INF → μ' (out + 2 * i) = 0) ∧
    (L[i] ≠ INF → μ' (out + 2 * i) = 1 ∧ μ' (out + 2 * i + 1) = L[i])

/-- **apOut** writes the pairs to out, changes nothing else, and takes at most 30 len + 8 steps. -/
theorem apOut_meets {p : ℕ} (hp : P[p]? = some apOutBody) {μ : ℕ → ℤ} {A out : ℕ} {INF : ℤ}
    {L : List ℤ} (hL : Seg μ A L) (hw : (lim.space : ℤ) ≤ lim.word)
    (hA : A + L.length ≤ lim.space) (hout : out + 2 * L.length ≤ lim.space)
    (hsep : A + L.length ≤ out ∨ out + 2 * L.length ≤ A) :
    Meets lim P p d [L.length, INF, A, out] μ (30 * L.length + 8) fun _ μ' =>
      PairsAt μ' out INF L ∧ SameOutside μ μ' out (2 * L.length) := by
  refine .of_body hp ?_
  unfold apOutBody
  -- Pos := Out
  light_set out
  refine Ends.for (ApOutInv μ A out INF L) L.length apOutRound.blockCost ?start ?round ?done ?bound
    (by omega) (by simp [apOutRound, apOutWrite]; omega)
  case start =>
    rw [ApOutInv, wrote_zero]
    exact congrArg (State.mk · μ) (update_frame_setLocal _ _ _)
  case round =>
    rintro j _ hj - rfl
    refine (apOutRound_spec hL hw hA hout hsep hj).mono le_rfl ?_
    rintro _ rfl
    exact ⟨rfl, by rw [ApOutInv, update_frame_setLocal, Nat.cast_succ]; rfl⟩
  case done =>
    rintro _ - rfl
    refine ⟨fun i hi => ?_, sameOutside_wrote le_rfl⟩
    change (_ → wrote μ out (apOutCell INF L) (2 * L.length) (out + 2 * i) = 0) ∧
      (_ → wrote μ out (apOutCell INF L) (2 * L.length) (out + 2 * i) = 1 ∧
        wrote μ out (apOutCell INF L) (2 * L.length) (out + 2 * i + 1) = L[i])
    rw [wrote_done (by omega), Nat.add_assoc, wrote_done (by omega), apOutCell, apOutCell,
      show 2 * i / 2 = i by omega, show (2 * i + 1) / 2 = i by omega,
      List.getD_eq_getElem _ _ hi]
    exact ⟨fun h => if_pos h, fun h => ⟨by simp [h], by simp [h]⟩⟩
  case bound =>
    rintro j _ - - rfl
    exact ⟨trivial, rfl⟩

end Light.Sec3

end
end

section

/-!
# APSP from the (min,+)-product

For Theorem 21(b): if no closed walk has negative weight, then squaring the weight matrix ⌈log₂ n⌉
times in the (min,+)-product yields the distance matrix, and all finite entries that occur have
absolute value at most nU, where U bounds the edge weights.  The host below does this over an
arbitrary solver of the (min,+)-product.

ap(n, U, adj, w, out, fr) keeps the current matrix in the `n²` cells from `fr`, with `3nU` for `+∞`;
the product is written to the next `n²` cells, and the solver gets the free pointer `fr + 2n²`.
After each product the entries above `nU` are set back to `3nU` while the matrix is copied back.
The rounds are counted by doubling a number that starts at 1, as long as it is below `n`: these are
`⌈log₂ n⌉` rounds.

The proof follows the text: one round squares the matrix (`ApspHost.round_spec`), the last call
writes the answer (`ApspHost.out_spec`, `ApspHost.answer_correct`), and `ap_spec` puts the parts
together.  The result is `isHost_ap : IsHost mpTask apTask apTime apNeed`.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

namespace ApspHost

/-- The number n of vertices. -/
abbrev Verts : ℕ := 0
/-- The bound U on the weights. -/
abbrev Bound : ℕ := 1
/-- The address of the adjacency matrix. -/
abbrev AdjAt : ℕ := 2
/-- The address of the weights. -/
abbrev WtsAt : ℕ := 3
/-- The address of the answer. -/
abbrev Out : ℕ := 4
/-- The free pointer, where the current matrix is kept. -/
abbrev Free : ℕ := 5
/-- n². -/
abbrev Cells : ℕ := 6
/-- nU. -/
abbrev Thresh : ℕ := 7
/-- 3nU, which stands for +∞. -/
abbrev Big : ℕ := 8
/-- fr + n², where the product is written. -/
abbrev ProdAt : ℕ := 10
/-- fr + 2n², the free pointer of the solver. -/
abbrev SolverFree : ℕ := 11
/-- The power of two that counts the rounds. -/
abbrev Power : ℕ := 12
/-- Takes the results of the calls. -/
abbrev Res : ℕ := 13

end ApspHost

open ApspHost in
/-- One round: the product of the matrix with itself, clipped and copied back. -/
def apRound (pMP pClip : ℕ) : Stmt :=
  .call pMP [v Verts, v Big, v Free, v Free, v ProdAt, v SolverFree] Res ;;
  .call pClip [v Cells, v Thresh, v Big, v ProdAt, v Free] Res ;;
  .set Power (v Power +' v Power)

open ApspHost in
/-- ap(n, U, adj, w, out, fr), over the procedures number pMP (a solver of the (min,+)-product),
pInit, pClip and pOut (the three passes). -/
def apBody (pMP pInit pClip pOut : ℕ) : Stmt :=
  .set Cells (v Verts *' v Verts) ;;
  .set Thresh (v Verts *' v Bound) ;;
  .set Big (k 3 *' v Thresh) ;;
  .set ProdAt (v Free +' v Cells) ;;
  .set SolverFree (v ProdAt +' v Cells) ;;
  .call pInit [v Verts, v Big, v AdjAt, v WtsAt, v Free] Res ;;
  .set Power (k 1) ;;
  .while (v Power <' v Verts) (apRound pMP pClip) ;;
  .call pOut [v Cells, v Big, v Free, v Out] Res

/-- The time of the host, given the time of the solver: `⌈log₂ n⌉` products at the bound `3nU`, and
`O(n²)` steps for each product and at both ends. -/
def apTime (T : ℕ → ℕ → ℕ) (n U : ℕ) : ℕ :=
  Nat.clog 2 n * (T n (3 * (n * U)) + 23 * (n * n) + 29) + 53 * (n * n) + 17 * n + 65

/-- The need of the host, given the need of the solver. -/
def apNeed (r : ℕ → ℕ → Need) (n U : ℕ) : Need where
  word := max (r n (3 * (n * U))).word (3 * (n * U))
  cells := 2 * (n * n) + (r n (3 * (n * U))).cells
  depth := (r n (3 * (n * U))).depth + 1

namespace ApspHost

/-- The locals of the host during the loop; pw is the power of two that counts the rounds, res the
result of the last call.  Local 9 is not used and stays 0. -/
abbrev locals (x : GraphInst) (fr : ℕ) (pw res : ℤ) : List ℤ :=
  [x.n, x.U, x.adj, x.w, x.out, fr, (x.n * x.n : ℕ), (x.n * x.U : ℕ), 3 * (x.n * x.U : ℕ), 0,
    (fr + x.n * x.n : ℕ), (fr + 2 * (x.n * x.n) : ℕ), pw, res]

/-- The invariant of the loop before round t: the matrix after t squarings stands at the free
pointer, and nothing below it has changed. -/
def Inv (x : GraphInst) (μ : ℕ → ℤ) (fr t : ℕ) (σ : State) : Prop :=
  ∃ (res : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame (locals x fr (2 ^ t : ℕ) res), μ'⟩ ∧
    Seg μ' fr (squareList x.n x.U x.ADJ x.W t) ∧ Kept μ μ' fr

/-- The program has the solver and the three passes, the instance is as the task prescribes, and the
limits allow for the need of the host. -/
structure Ctx (P₀ R₀ : Program) (pMP pInit pClip pOut : ℕ) (T : ℕ → ℕ → ℕ) (r : ℕ → ℕ → Need)
    (lim : Limits) (d : ℕ) (x : GraphInst) (μ : ℕ → ℤ) (fr : ℕ) : Prop where
  solver : Solves mpTask P₀ pMP T r
  init : (P₀ ++ R₀)[pInit]? = some apInitBody
  clip : (P₀ ++ R₀)[pClip]? = some clipBody
  out : (P₀ ++ R₀)[pOut]? = some apOutBody
  pre : x.Pre μ fr
  ok : (apNeed r x.n x.U).Ok lim fr d

variable {P₀ R₀ : Program} {pMP pInit pClip pOut : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
  {lim : Limits} {d : ℕ} {x : GraphInst} {μ : ℕ → ℤ} {fr : ℕ}

/-- The arithmetic facts of the hypotheses as one conjunction: what the limits allow and what the
instance satisfies. -/
private theorem Ctx.places (C : Ctx P₀ R₀ pMP pInit pClip pOut T r lim d x μ fr) :
    ((lim.space : ℤ) ≤ lim.word ∧ 3 * ((x.n : ℤ) * x.U) ≤ lim.word ∧
      ((r x.n (3 * (x.n * x.U))).word : ℤ) ≤ lim.word ∧
      fr + (2 * (x.n * x.n) + (r x.n (3 * (x.n * x.U))).cells) ≤ lim.space ∧
      d + ((r x.n (3 * (x.n * x.U))).depth + 1) ≤ lim.depth) ∧
      x.n ≤ x.n * x.n ∧ 1 ≤ x.n * x.U ∧ x.adj + x.n * x.n ≤ fr ∧ x.w + x.n * x.n ≤ fr ∧
      x.out + 2 * (x.n * x.n) ≤ fr :=
  ⟨⟨C.ok.space, by exact_mod_cast le_trans (Nat.cast_le.2 (le_max_right _ _)) C.ok.word,
    le_trans (by exact_mod_cast le_max_left _ _) C.ok.word, C.ok.cells, C.ok.depth⟩,
    Nat.le_mul_of_pos_left _ C.pre.n_pos, Nat.mul_pos C.pre.n_pos C.pre.U_pos, C.pre.belowADJ,
    C.pre.belowW, C.pre.belowOut⟩

/-- The pairs that apOut writes for the matrix after ⌈log₂ n⌉ squarings are the answer. -/
private theorem answer_correct (hpre : x.Pre μ fr) {μ' : ℕ → ℤ}
    (hans : PairsAt μ' x.out (3 * (x.n * x.U : ℕ))
      (squareList x.n x.U x.ADJ x.W (Nat.clog 2 x.n))) :
    ∃ dist : Fin x.n → Fin x.n → WithTop ℤ, IsDistanceMatrix (graphOf x.n x.ADJ x.W) dist ∧
      ∀ i j : Fin x.n, (dist i j = ⊤ → μ' (x.out + 2 * (i.val * x.n + j.val)) = 0) ∧
        ∀ z : ℤ, dist i j = (z : WithTop ℤ) → μ' (x.out + 2 * (i.val * x.n + j.val)) = 1 ∧
          μ' (x.out + 2 * (i.val * x.n + j.val) + 1) = z := by
  obtain ⟨dist, hdist, hentries⟩ :=
    squareList_distances hpre.n_pos hpre.U_pos hpre.leW hpre.noNegativeCycle
  refine ⟨dist, hdist, fun i j => ?_⟩
  have hq : i.val * x.n + j.val < (squareList x.n x.U x.ADJ x.W (Nat.clog 2 x.n)).length := by
    rw [length_squareList]
    exact Nat.mul_add_lt_mul i.isLt j.isLt
  obtain ⟨htop, hfin⟩ := hentries i j
  rw [entry, List.getD_eq_getElem _ _ hq] at htop hfin
  obtain ⟨hzero, hone⟩ := hans _ hq
  refine ⟨fun h => hzero (htop h), fun z hz => ?_⟩
  obtain ⟨hval, hne⟩ := hfin z hz
  exact hval ▸ hone (hval ▸ hne)

/-- **One round of the host** squares the matrix at the free pointer: a (min,+)-product, the
clipping of the large entries, and the doubling of Power. -/
private theorem round_spec (C : Ctx P₀ R₀ pMP pInit pClip pOut T r lim d x μ fr) {t : ℕ}
    (ht : 2 ^ t < x.n) {σ : State} (hσ : Inv x μ fr t σ) :
    Ends lim (P₀ ++ R₀) d (apRound pMP pClip) σ (T x.n (3 * (x.n * x.U)) + 23 * (x.n * x.n) + 25)
      (Inv x μ fr (t + 1)) := by
  obtain ⟨res, μ', rfl, hseg, hkept⟩ := hσ
  have hplaces := C.places
  have hw := C.ok.space
  set L := squareList x.n x.U x.ADJ x.W t
  have hlen : L.length = x.n * x.n := length_squareList _ _ _ _ _
  have hlenP : (minPlusList x.n L L).length = x.n * x.n := length_minPlusList _ _ _
  have hle : AbsLe L ((3 * (x.n * x.U) : ℕ) : ℤ) :=
    abs_squareList_le C.pre.n_pos C.pre.U_pos C.pre.leW C.pre.noNegativeCycle t
  unfold apRound
  -- Res := pMP(Verts, Big, Free, Free, ProdAt, SolverFree)
  refine Ends.callToThen (C.solver.meets R₀
    (⟨x.n, 3 * (x.n * x.U), fr, fr, fr + x.n * x.n, L, L⟩ : MatInst) (fr + 2 * (x.n * x.n))
    ⟨C.pre.n_pos, by simp only; omega, hlen, hlen, hseg, hseg, hle, hle, by simp only; omega,
      by simp only; omega, by simp only; omega, Or.inl le_rfl, Or.inl le_rfl⟩
    { word := by simp only [mpTask]; omega
      cells := by simp only [mpTask]; omega
      space := hw
      depth := by simp only [mpTask]; omega }) ?_ (by simp [mpTask]) (by omega)
        (by simp [mpTask]; omega)
  rintro r₁ μ₁ ⟨hprod, hkept₁⟩
  simp only at hprod hkept₁
  -- Res := pClip(Cells, Thresh, Big, ProdAt, Free)
  refine Ends.callToThen (clip_meets C.clip (thr := (x.n * x.U : ℕ)) (INF := 3 * (x.n * x.U : ℕ))
    (dst := fr) hprod hw (by omega) (by omega) (Or.inr (by omega))) ?_ (by simp [hlenP])
    (by omega) (by simp [mpTask, hlenP]; omega)
  rintro r₂ μ₂ ⟨hseg₂, hsame₂⟩
  rw [hlenP] at hsame₂
  -- Power := Power + Power
  refine Ends.setTo (2 ^ (t + 1) : ℕ) ⟨r₂, μ₂, rfl, hseg₂, fun a ha => ?_⟩ ?_
    (by simp [mpTask, hlenP]; omega)
  · light_keep
  · have hpow : (2 : ℤ) ^ t < x.n := by exact_mod_cast ht
    have hpos : (0 : ℤ) ≤ 2 ^ t := by positivity
    simp [abs_le, pow_succ]
    omega

/-- **The end of the host**: the answer is written. -/
private theorem out_spec (C : Ctx P₀ R₀ pMP pInit pClip pOut T r lim d x μ fr) {σ : State}
    (hσ : Inv x μ fr (Nat.clog 2 x.n) σ) :
    Ends lim (P₀ ++ R₀) d (.call pOut [v Cells, v Big, v Free, v Out] Res) σ (30 * (x.n * x.n) + 14)
      fun σ' => apTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  obtain ⟨res, μ', rfl, hseg, hkept⟩ := hσ
  have hplaces := C.places
  have hw := C.ok.space
  have hlen : (squareList x.n x.U x.ADJ x.W (Nat.clog 2 x.n)).length = x.n * x.n :=
    length_squareList _ _ _ _ _
  -- Res := pOut(Cells, Big, Free, Out)
  refine Ends.callTo (apOut_meets C.out (INF := 3 * (x.n * x.U : ℕ)) (out := x.out) hseg hw
    (by omega) (by omega) (Or.inr (by omega))) ?_ (by simp [hlen]) (hT := by rw [hlen]; light_time)
  rintro r₂ μ₂ ⟨hans, hsame₂⟩
  rw [hlen] at hsame₂
  exact ⟨answer_correct C.pre hans, fun a ⟨ha, hout⟩ => (hsame₂ a hout).trans (hkept a ha)⟩

end ApspHost

open ApspHost in
/-- **The host is correct**, in every program that begins with the solver's program and has the
three passes. -/
theorem ap_spec {P₀ R₀ : Program} {pMP pInit pClip pOut : ℕ} {T : ℕ → ℕ → ℕ} {r : ℕ → ℕ → Need}
    {lim : Limits} {d : ℕ} {x : GraphInst} {μ : ℕ → ℤ} {fr : ℕ}
    (C : Ctx P₀ R₀ pMP pInit pClip pOut T r lim d x μ fr) :
    Ends lim (P₀ ++ R₀) d (apBody pMP pInit pClip pOut) ⟨frame (apTask.args x ++ [(fr : ℤ)]), μ⟩
      (apTime T x.n x.U) fun σ' => apTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  have hplaces := C.places
  have hw := C.ok.space
  have hpre := C.pre
  have hsquare : (0 : ℤ) ≤ (x.n : ℤ) * x.n := by positivity
  have hthresh : (0 : ℤ) ≤ (x.n : ℤ) * x.U := by positivity
  unfold apBody apTime
  change Ends _ _ _ _ ⟨frame [(x.n : ℤ), x.U, x.adj, x.w, x.out, fr], μ⟩ _ _
  -- Cells := Verts * Verts ; Thresh := Verts * Bound ; Big := 3 * Thresh
  light_set (x.n * x.n : ℕ)
  light_set (x.n * x.U : ℕ)
  light_set (3 * (x.n * x.U : ℕ))
  -- ProdAt := Free + Cells ; SolverFree := ProdAt + Cells
  light_set (fr + x.n * x.n : ℕ)
  light_set (fr + 2 * (x.n * x.n) : ℕ)
  -- Res := pInit(Verts, Big, AdjAt, WtsAt, Free)
  light_call (apInit_meets C.init (INF := 3 * (x.n * x.U : ℕ)) (A := fr) hpre.n_pos
    hpre.lenADJ hpre.lenW hpre.segADJ hpre.segW hw (by omega) (by omega) (by omega)
    (Or.inl hpre.belowADJ) (Or.inl hpre.belowW)) with r₁ μ₁ ⟨hseg₁, hsame₁⟩
  -- Power := 1
  light_set (2 ^ 0 : ℕ)
  -- while Power < Verts: the rounds
  refine Ends.next _ (Ends.whileConst (Inv x μ fr) (Nat.clog 2 x.n)
    (T x.n (3 * (x.n * x.U)) + 23 * (x.n * x.n) + 25)
    ⟨r₁, μ₁, rfl, hseg₁, fun a ha => hsame₁ a (Or.inl ha)⟩ ?round ?done le_rfl)
  case round =>
    rintro t σ ht hσ
    have hpow : 2 ^ t < x.n := Nat.pow_lt_of_lt_clog ht
    refine ⟨?_, ?_, round_spec C hpow hσ⟩ <;> obtain ⟨res, μ', rfl, -, -⟩ := hσ
    · exact ⟨trivial, trivial⟩
    · simpa using (by exact_mod_cast hpow : ((2 : ℤ) ^ t < x.n))
  case done =>
    intro σ hσ
    have hpow : x.n ≤ 2 ^ Nat.clog 2 x.n := Nat.le_pow_clog (by norm_num) x.n
    refine ⟨?_, ?_, (out_spec C hσ).mono (by light_time) fun _ h => h⟩ <;>
      obtain ⟨res, μ', rfl, -, -⟩ := hσ
    · exact ⟨trivial, trivial⟩
    · simpa using (by exact_mod_cast hpow : ((x.n : ℤ) ≤ 2 ^ Nat.clog 2 x.n))

/-- The need of the host is polynomially bounded if the need of the solver is. -/
theorem polyNeed_apNeed {r : ℕ → ℕ → Need} (hr : PolyNeed r) : PolyNeed (apNeed r) := by
  unfold apNeed
  poly_need [hr.word, hr.cells, hr.depth]

/-- **APSP from the (min,+)-product**, as a host. -/
theorem isHost_ap : IsHost mpTask apTask apTime apNeed := by
  refine ⟨fun P p T r hs => ?_, fun r hr => polyNeed_apNeed hr⟩
  refine ⟨[apInitBody, clipBody, apOutBody, apBody p P.length (P.length + 1) (P.length + 2)],
    P.length + 3, apBody p P.length (P.length + 1) (P.length + 2), by simp,
    fun R lim d x μ fr hpre hok => ?_⟩
  rw [List.append_assoc]
  exact ap_spec ⟨hs, by simp, by simp, by simp, hpre, hok⟩

end Light.Sec3

end
end

section

/-!
# APSP from the (min,+)-product: the claim

The running time of the host (`apTime`, `isHost_ap`) in the form of the claim
`ApspFromMinPlus`: `⌈log₂ n⌉ + 1` times the sum of the time of a (min,+)-product of
matrices whose entries are bounded by `3nu` and of `O(n² (1 + log(nu)))` (for Theorem 21(b)).
-/

public section

namespace Light.Sec3

open ThreeSumApsp

/-- APSP from the (min,+)-product, for programs of the light language. -/
theorem claim_apspFromMinPlus : Claim.ApspFromMinPlus lightModel := by
  refine ⟨3, 135, by norm_num, fun T hT => isHost_ap.solvedIn hT fun Tn hTn n U u hn hU hu => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hτ : (Tn n (3 * (n * U)) : ℝ) ≤ T n (3 * ((n : ℝ) * u)) := by
    refine hTn n (3 * (n * U)) _ hn (by have := Nat.mul_pos hn hU; omega) ?_
    push_cast
    have : (n : ℝ) * U ≤ n * u := mul_le_mul_of_nonneg_left hu (by positivity)
    linarith
  have hlog : 0 ≤ logU (3 * ((n : ℝ) * u)) :=
    Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
  have hτ0 : 0 ≤ T n (3 * ((n : ℝ) * u)) := le_trans (by positivity) hτ
  have hc0 : (0 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by positivity
  have hns : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hs1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hsℓ : 0 ≤ (n : ℝ) ^ 2 * logU (3 * ((n : ℝ) * u)) := by positivity
  simp only [apTime]
  push_cast
  rw [← sq (n : ℝ)]
  -- `t ≤ τ` are the time of the solver and its bound, `ℓ = log (3nu)`, `c` is the number of rounds
  -- and `s = n²`
  generalize (Tn n (3 * (n * U)) : ℝ) = t at hτ ⊢
  generalize T n (3 * ((n : ℝ) * u)) = τ at hτ hτ0 ⊢
  generalize logU (3 * ((n : ℝ) * u)) = ℓ at hsℓ ⊢
  generalize (Nat.clog 2 n : ℝ) = c at hc0 ⊢
  generalize (n : ℝ) ^ 2 = s at hns hs1 hsℓ ⊢
  have hround : t + 23 * s + 29 ≤ τ + 135 * (s * (1 + ℓ)) := by linarith
  have hends : 53 * s + 17 * n + 65 ≤ τ + 135 * (s * (1 + ℓ)) := by linarith
  calc c * (t + 23 * s + 29) + 53 * s + 17 * n + 65
      ≤ c * (τ + 135 * (s * (1 + ℓ))) + (τ + 135 * (s * (1 + ℓ))) := by
        linarith [mul_le_mul_of_nonneg_left hround hc0]
    _ = (c + 1) * (τ + 135 * (s * (1 + ℓ))) := by ring

end Light.Sec3

end
end

section

/-!
# Copying a block of a matrix

A routine for the hosts of [VW18, Theorem 4.2], one of the reductions behind Theorem 21(b).
subCopy(s, h, src, r0, c0, dst) copies the h × h block with upper left corner (r0,
c0) of the s × s matrix at src (row major) to dst (row major), one row at a time, with the routine
copy.  The destination lies behind the matrix.

The specification is subCopy_meets: afterwards the list subMat s h r0 c0 L stands at dst, and no
other cell has changed.  The proof is a loop over the rows with the invariant SubCopy.Inv; that
row i of the block is a piece of row r0 + i of the matrix is SubCopy.row_eq.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {P : Program} {d : ℕ}

/-! ## The program -/

namespace SubCopy

/-- The local variables of subCopy: the arguments s (Side), h (Block), src, r0, c0, dst; the row i;
and the result of copy, which is not used. -/
abbrev Side : ℕ := 0
@[inherit_doc Side] abbrev Block : ℕ := 1
@[inherit_doc Side] abbrev Source : ℕ := 2
@[inherit_doc Side] abbrev Row0 : ℕ := 3
@[inherit_doc Side] abbrev Col0 : ℕ := 4
@[inherit_doc Side] abbrev Dest : ℕ := 5
@[inherit_doc Side] abbrev Row : ℕ := 6
@[inherit_doc Side] abbrev Unused : ℕ := 7

end SubCopy

open SubCopy in
/-- subCopy(s, h, src, r0, c0, dst): for i < h, copy the h cells from src + (r0 + i) s + c0 to
dst + i h.  pCopy is the number of the procedure copy. -/
def subCopyBody (pCopy : ℕ) : Stmt :=
  .for Row (v Block) (
    .call pCopy [v Source +' (v Row0 +' v Row) *' v Side +' v Col0, v Dest +' v Row *' v Block,
      v Block] Unused)

/-- The number of steps of subCopy. -/
def subCopyTime (h : ℕ) : ℕ := h * (16 * h + 31) + 6

/-! ## The specification -/

namespace SubCopy

/-- Row i of the block is a piece of row r0 + i of the matrix. -/
theorem row_eq {μ : ℕ → ℤ} {s h src r0 c0 i j : ℕ} {L : List ℤ} (hL : Seg μ src L)
    (hlen : L.length = s * s) (hr : r0 + h ≤ s) (hc : c0 + h ≤ s) (hi : i < h) (hj : j < h) :
    μ (src + ((r0 + i) * s + c0) + j) = entry h (subMat s h r0 c0 L) i j := by
  have hidx : (r0 + i) * s + (c0 + j) < L.length :=
    hlen ▸ Nat.mul_add_lt_mul (by omega : r0 + i < s) (by omega : c0 + j < s)
  rw [entry_subMat hi hj, entry, List.getD_eq_getElem _ _ hidx, ← hL _ hidx]
  congr 1
  omega

/-- The state before row i is copied: the first i rows of the block B stand at dst, and no cell
outside the h² cells from dst has changed. -/
def Inv (μ : ℕ → ℤ) (s h src r0 c0 dst : ℕ) (B : List ℤ) (i : ℕ) (σ : State) : Prop :=
  ∃ (r : ℤ) (μ' : ℕ → ℤ), σ = ⟨frame [s, h, src, r0, c0, dst, i, r], μ'⟩ ∧
    (∀ q < i * h, μ' (dst + q) = B.getD q 0) ∧ SameOutside μ μ' dst (h * h)

end SubCopy

open SubCopy in
/-- **subCopy** writes the block of the matrix L at src to dst and changes nothing else.  The block
lies within the matrix and the destination behind it (hplace); the destination lies within the
memory, and one more level of calls is allowed (hlim). -/
theorem subCopy_meets {pSub pCopy : ℕ} (hSub : P[pSub]? = some (subCopyBody pCopy))
    (hCopy : P[pCopy]? = some copyBody) {μ : ℕ → ℤ} {s src : ℕ} {L : List ℤ} (h r0 c0 dst : ℕ)
    (hL : Seg μ src L) (hlen : L.length = s * s)
    (hplace : r0 + h ≤ s ∧ c0 + h ≤ s ∧ src + s * s ≤ dst)
    (hlim : (lim.space : ℤ) ≤ lim.word ∧ dst + h * h ≤ lim.space ∧ d < lim.depth) :
    Meets lim P pSub d [(s : ℤ), h, src, r0, c0, dst] μ (subCopyTime h) fun _ μ' =>
      Seg μ' dst (subMat s h r0 c0 L) ∧ SameOutside μ μ' dst (h * h) := by
  obtain ⟨hr, hc, hsrc⟩ := hplace
  obtain ⟨hw, hdst, hd⟩ := hlim
  have hh : h ≤ h * h := Nat.le_mul_self h
  unfold subCopyTime
  -- for i < h
  refine .of_body hSub (Ends.for (Inv μ s h src r0 c0 dst (subMat s h r0 c0 L)) h (16 * h + 23)
    ?start ?round ?done ?bound)
  case start =>
    exact ⟨0, μ, by rw [update_frame_setLocal, ← frame_append_zeros _ 1]; rfl,
      fun q hq => absurd hq (by omega), .refl⟩
  case bound =>
    rintro i _ - - ⟨r, μ', rfl, -⟩
    simp
  case round =>
    rintro i _ hi - ⟨r, μ', rfl, hrows, hrest⟩
    -- Row r0 + i of the matrix and row i of the block lie within their arrays.
    have hrowS : (r0 + i) * s + s ≤ s * s := Nat.mul_add_le_mul (by omega) le_rfl
    have hrowZ : 0 ≤ ((r0 : ℤ) + i) * s ∧ ((r0 : ℤ) + i) * s + s ≤ s * s := by
      exact_mod_cast And.intro (Nat.zero_le _) hrowS
    have hrowD : i * h + h ≤ h * h := Nat.mul_add_le_mul hi le_rfl
    -- copy(src + (r0 + i) s + c0, dst + i h, h)
    light_call (copy_meets hCopy (src := src + ((r0 + i) * s + c0)) (dst := dst + i * h)
      (n := h) hw (by omega) (by omega) (.inl (by omega))) with r' μ'' ⟨hcopy, hout⟩
    refine ⟨by simp, r', μ'', by rw [update_frame_setLocal]; rfl, fun q hq => ?_,
      hrest.trans (hout.mono (by omega) (by omega))⟩
    rcases Nat.lt_or_ge q (i * h) with hq' | hq'
    · -- The earlier rows lie below dst + i h and have not been touched.
      exact (hout _ (.inl (by omega))).trans (hrows q hq')
    · -- Row i has just been copied from the matrix, which is as at the start.
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hq'
      have hj : j < h := by rw [Nat.add_mul, Nat.one_mul] at hq; omega
      rw [← Nat.add_assoc, hcopy j hj, hrest _ (.inl (by omega)), row_eq hL hlen hr hc hi hj]
  case done =>
    rintro _ - ⟨r, μ', rfl, hrows, hrest⟩
    exact ⟨fun q hq => (hrows q (by simpa using hq)).trans (List.getD_eq_getElem _ _ hq), hrest⟩

end Light.Sec3

end
end

section

/-!
# All pairs with a witness, by marking

The middle step of [VW18, Theorem 4.2], one of the reductions behind Theorem 21(b).
Given three `n × n` matrices `X`, `Y`, `V`, the task is to mark all pairs `(i, j)` for which some
`k` has `X[i,k] + Y[k,j] < V[i,j]` (`Witness`, `PairHit`).  The three ranges are cut into blocks of
`s` indices.

* The last block of a range is moved back so that it ends at `n`; blocks may overlap, and there are
  no padding vertices (`blockOff`, `blockCount`, `exists_block`).
* For a triple of blocks, the `s × s × s` instance `blockTri` has the weights `X[i,k]`, `Y[k,j]` and
  `-V[i,j]`; a pair that is already marked gets the weight `F = 2U + 1` instead of `-V[i,j]`
  (`maskNeg`), which is too large for a negative triangle.
* So every negative triangle that is found is an unmarked pair with a witness (`unmarked_of_neg`),
  marking it keeps the marks right (`Marks.set`) and lowers the number of unmarked pairs
  (`count_set_one`).  If the instance of a triple has no negative triangle, then every pair of the
  triple with a witness in the middle block is marked (`BlockDone`, `blockDone_of_not`), and this
  stays so when more pairs are marked (`BlockDone.set`).
* When all triples are done, the marks are the answer (`Marks.complete`).
* `tripleIdx p I K J` is the position of a triple in the order in which the triples are visited.
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## Blocks -/

/-- The offset of block number `I`: `I s`, or `n - s` if the block would otherwise go beyond `n`. -/
def blockOff (n s I : ℕ) : ℕ := if I * s + s ≤ n then I * s else n - s

/-- The number of blocks: `⌈n/s⌉`. -/
def blockCount (n s : ℕ) : ℕ := (n + s - 1) / s

/-- A block ends at `n` or before. -/
theorem blockOff_add_le {n s : ℕ} (hs : s ≤ n) (I : ℕ) : blockOff n s I + s ≤ n := by
  unfold blockOff
  split_ifs <;> omega

/-- `i` blocks do not cover the range exactly if `i` is less than the number of blocks. -/
theorem lt_blockCount_iff {n s : ℕ} (hs : 1 ≤ s) (i : ℕ) : i < blockCount n s ↔ i * s < n :=
  Nat.lt_ceilDiv_iff hs

/-- The blocks overshoot the range by less than one block. -/
theorem blockCount_mul_lt {n s : ℕ} (hs : 1 ≤ s) : blockCount n s * s < n + s :=
  Nat.ceilDiv_mul_lt hs

/-- The blocks cover the range. -/
theorem le_blockCount_mul {n s : ℕ} (hs : 1 ≤ s) : n ≤ blockCount n s * s :=
  Nat.le_ceilDiv_mul hs

/-- A range that is not empty has a block. -/
theorem blockCount_pos {n s : ℕ} (hs : 1 ≤ s) (hn : 1 ≤ n) : 1 ≤ blockCount n s :=
  (lt_blockCount_iff hs 0).2 (by omega)

/-- There are at most `n` blocks. -/
theorem blockCount_le {n s : ℕ} (hs : 1 ≤ s) : blockCount n s ≤ n :=
  (Nat.ceilDiv_le_iff hs).2 (Nat.le_mul_of_pos_right n hs)

/-- Every index lies in a block. -/
theorem exists_block {n s i : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) (hi : i < n) :
    ∃ I < blockCount n s, ∃ a < s, i = blockOff n s I + a := by
  have hdiv : i / s * s + i % s = i := Nat.div_add_mod' i s
  have hmod : i % s < s := Nat.mod_lt _ hs1
  refine ⟨i / s, (lt_blockCount_iff hs1 _).2 (by omega), ?_⟩
  unfold blockOff
  split_ifs with h
  · exact ⟨i % s, hmod, hdiv.symm⟩
  · exact ⟨i - (n - s), by omega, by omega⟩

/-! ## The order of the triples -/

/-- The position of the triple `(I, K, J)` of numbers below `p` in the lexicographic order. -/
def tripleIdx (p I K J : ℕ) : ℕ := (I * p + K) * p + J

/-- The position determines the triple. -/
theorem tripleIdx_inj {p I K J I' K' J' : ℕ} (hK : K < p) (hJ : J < p) (hK' : K' < p)
    (hJ' : J' < p) (h : tripleIdx p I K J = tripleIdx p I' K' J') : I = I' ∧ K = K' ∧ J = J' := by
  obtain ⟨hIK, hJJ⟩ := Nat.mul_add_inj_of_lt hJ hJ' h
  obtain ⟨hII, hKK⟩ := Nat.mul_add_inj_of_lt hK hK' hIK
  exact ⟨hII, hKK, hJJ⟩

/-- The positions are below `p³`. -/
theorem tripleIdx_lt {p I K J : ℕ} (hI : I < p) (hK : K < p) (hJ : J < p) :
    tripleIdx p I K J < p * p * p :=
  Nat.mul_add_lt_mul (Nat.mul_add_lt_mul hI hK) hJ

/-- The next triple, when only `J` moves. -/
theorem tripleIdx_succ_J (p I K J : ℕ) : tripleIdx p I K (J + 1) = tripleIdx p I K J + 1 := rfl

/-- The next triple, when `J` starts again and `K` moves. -/
theorem tripleIdx_succ_K (p I K : ℕ) :
    tripleIdx (p + 1) I (K + 1) 0 = tripleIdx (p + 1) I K p + 1 := by
  unfold tripleIdx
  ring

/-- The next triple, when `J` and `K` start again and `I` moves. -/
theorem tripleIdx_succ_I (p I : ℕ) :
    tripleIdx (p + 1) (I + 1) 0 0 = tripleIdx (p + 1) I p p + 1 := by
  unfold tripleIdx
  ring

/-- The position after the last triple. -/
theorem tripleIdx_top (p : ℕ) : tripleIdx p p 0 0 = p * p * p := by
  simp [tripleIdx]

/-! ## The third matrix of a block instance -/

/-- The weights of the pairs `(a, c)`: `F` for a marked pair, and `-V` otherwise. -/
def maskNeg (F : ℤ) (O V : List ℤ) : List ℤ := List.zipWith (fun o v => if o = 1 then F else -v) O V

/-- The third matrix is as long as the shorter of the two lists. -/
@[simp] theorem length_maskNeg (F : ℤ) (O V : List ℤ) :
    (maskNeg F O V).length = min O.length V.length := by
  simp [maskNeg]

/-- An entry of the third matrix. -/
theorem getElem_maskNeg {F : ℤ} {O V : List ℤ} {i : ℕ} (hO : i < O.length) (hV : i < V.length)
    (h : i < (maskNeg F O V).length) : (maskNeg F O V)[i] = if O[i] = 1 then F else -V[i] := by
  simp [maskNeg]

/-- An entry of the third matrix, read with a default. -/
theorem getD_maskNeg {F : ℤ} {O V : List ℤ} {i : ℕ} (hO : i < O.length) (hV : i < V.length) :
    (maskNeg F O V).getD i 0 = if O.getD i 0 = 1 then F else -V.getD i 0 := by
  have h : i < (maskNeg F O V).length := by
    rw [length_maskNeg]
    omega
  rw [List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ hO, List.getD_eq_getElem _ _ hV,
    getElem_maskNeg hO hV]

/-- A bound on `F` and on the entries of `V` is a bound on the entries of the third matrix. -/
theorem abs_le_of_mem_maskNeg {F U : ℤ} {O V : List ℤ} (hF : |F| ≤ U) (hV : AbsLe V U) :
    AbsLe (maskNeg F O V) U := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < O.length ∧ i < V.length := by simpa using hi
  rw [getElem_maskNeg hi'.1 hi'.2]
  split_ifs
  · exact hF
  · rw [abs_neg]
    exact hV _ (List.getElem_mem _)

/-! ## Marks -/

/-- The index `k` is a witness for the pair `(i, j)`: `X[i,k] + Y[k,j] < V[i,j]`. -/
def Witness (n : ℕ) (X Y V : List ℤ) (i k j : ℕ) : Prop :=
  entry n X i k + entry n Y k j < entry n V i j

/-- The pair `(i, j)` has a witness `k < n`. -/
def PairHit (n : ℕ) (X Y V : List ℤ) (i j : ℕ) : Prop := ∃ k < n, Witness n X Y V i k j

/-- The list `O` of `n²` marks is right as far as it goes: every entry is 0 or 1, and every pair
marked 1 has a witness. -/
structure Marks (n : ℕ) (X Y V O : List ℤ) : Prop where
  len : O.length = n * n
  sound : ∀ i < n, ∀ j < n, entry n O i j = 0 ∨ (entry n O i j = 1 ∧ PairHit n X Y V i j)

/-- The triple of blocks at the offsets `oI`, `oK`, `oJ` is done: every pair of the first and the
third block that has a witness in the middle block is marked. -/
def BlockDone (n s : ℕ) (X Y V O : List ℤ) (oI oK oJ : ℕ) : Prop :=
  ∀ a < s, ∀ b < s, ∀ c < s,
    Witness n X Y V (oI + a) (oK + b) (oJ + c) → entry n O (oI + a) (oJ + c) = 1

/-- The instance for a triple of blocks. -/
def blockTri (n s : ℕ) (F : ℤ) (X Y V O : List ℤ) (oI oK oJ : ℕ) : TriangleInstance ℤ s :=
  triOf s (subMat n s oI oK X) (subMat n s oK oJ Y)
    (maskNeg F (subMat n s oI oJ O) (subMat n s oI oJ V))

/-- The weight of a triangle of the instance for a triple of blocks. -/
theorem blockTri_S (n s : ℕ) (F : ℤ) (X Y V O : List ℤ) (oI oK oJ : ℕ) (a b c : Fin s) :
    (blockTri n s F X Y V O oI oK oJ).S a b c =
      entry n X (oI + a) (oK + b) + entry n Y (oK + b) (oJ + c) +
        if entry n O (oI + a) (oJ + c) = 1 then F else -entry n V (oI + a) (oJ + c) := by
  have h : a.val * s + c.val < s * s := Nat.mul_add_lt_mul a.2 c.2
  simp only [blockTri, TriangleInstance.S, triOf, entry_subMat a.2 b.2, entry_subMat b.2 c.2,
    getD_maskNeg (O := subMat n s oI oJ O) (V := subMat n s oI oJ V) (by simpa using h)
      (by simpa using h), entry_subMat a.2 c.2]

/-- If the instance of a triple of blocks has no negative triangle, then the triple is done. -/
theorem blockDone_of_not {n s : ℕ} {F : ℤ} {X Y V O : List ℤ} {oI oK oJ : ℕ}
    (h : ¬ (blockTri n s F X Y V O oI oK oJ).HasNegativeTriangle) :
    BlockDone n s X Y V O oI oK oJ := by
  intro a ha b hb c hc hlt
  by_contra hO
  refine h ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ?_⟩
  rw [blockTri_S, if_neg hO]
  exact Int.sub_neg_of_lt hlt

/-- A negative triangle of the instance of a triple of blocks is an unmarked pair with a
witness. -/
theorem unmarked_of_neg {n s : ℕ} {U : ℕ} {X Y V O : List ℤ} {oI oK oJ : ℕ}
    (hX : AbsLe X U) (hY : AbsLe Y U) {a b c : Fin s}
    (h : (blockTri n s (2 * U + 1) X Y V O oI oK oJ).S a b c < 0) :
    entry n O (oI + a) (oJ + c) ≠ 1 ∧ Witness n X Y V (oI + a) (oK + b) (oJ + c) := by
  have hx := abs_le.1 (abs_entry_le n (Int.natCast_nonneg U) hX (oI + a) (oK + b))
  have hy := abs_le.1 (abs_entry_le n (Int.natCast_nonneg U) hY (oK + b) (oJ + c))
  rw [blockTri_S] at h
  split_ifs at h with hO
  · -- a marked pair: `X + Y ≥ -2U` and `F = 2U + 1`, so the weight would be positive
    omega
  · -- an unmarked pair: the weight is `X + Y - V < 0`
    exact ⟨hO, by unfold Witness; omega⟩

/-- Marking a pair that has a witness keeps the marks right. -/
theorem Marks.set {n : ℕ} {X Y V O : List ℤ} (h : Marks n X Y V O) {i j : ℕ} (hi : i < n)
    (hj : j < n) (hit : PairHit n X Y V i j) : Marks n X Y V (O.set (i * n + j) 1) := by
  refine ⟨by simp [h.len], fun i' hi' j' hj' => ?_⟩
  rw [entry, List.getD_set_of_lt (h.len ▸ Nat.mul_add_lt_mul hi hj)]
  split_ifs with e
  · obtain ⟨rfl, rfl⟩ := Nat.mul_add_inj_of_lt hj' hj e
    exact Or.inr ⟨rfl, hit⟩
  · exact h.sound i' hi' j' hj'

/-- Marking an unmarked pair makes the number of unmarked pairs smaller. -/
theorem count_set_one {O : List ℤ} {q : ℕ} (hq : q < O.length) (h0 : O.getD q 0 = 0) :
    (O.set q 1).count 0 + 1 = O.count 0 := by
  rw [List.getD_eq_getElem _ _ hq] at h0
  have hpos : 0 < O.count 0 := List.count_pos_iff.2 (h0 ▸ List.getElem_mem hq)
  rw [List.count_set hq, h0, if_pos (by decide), if_neg (by decide)]
  omega

/-- A triple of blocks that is done stays so when another pair is marked. -/
theorem BlockDone.set {n s : ℕ} {X Y V O : List ℤ} {oI oK oJ : ℕ}
    (h : BlockDone n s X Y V O oI oK oJ) {q : ℕ} (hq : q < O.length) :
    BlockDone n s X Y V (O.set q 1) oI oK oJ := by
  intro a ha b hb c hc hlt
  rw [entry, List.getD_set_of_lt hq]
  split_ifs
  · rfl
  · exact h a ha b hb c hc hlt

/-- **When all triples of blocks are done, the marks are the answer.** -/
theorem Marks.complete {n s : ℕ} {X Y V O : List ℤ} (h : Marks n X Y V O) (hs1 : 1 ≤ s)
    (hs : s ≤ n)
    (hdone : ∀ I < blockCount n s, ∀ K < blockCount n s, ∀ J < blockCount n s,
      BlockDone n s X Y V O (blockOff n s I) (blockOff n s K) (blockOff n s J))
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    entry n O i j = flag (PairHit n X Y V i j) := by
  by_cases hit : PairHit n X Y V i j
  · rw [flag_of hit]
    obtain ⟨k, hk, hlt⟩ := hit
    obtain ⟨I, hI, a, ha, rfl⟩ := exists_block hs1 hs hi
    obtain ⟨K, hK, b, hb, rfl⟩ := exists_block hs1 hs hk
    obtain ⟨J, hJ, c, hc, rfl⟩ := exists_block hs1 hs hj
    exact hdone I hI K hK J hJ a ha b hb c hc hlt
  · rw [flag_of_not hit]
    exact (h.sound i hi j hj).resolve_right fun hmark => hit hmark.2

/-- At the beginning no pair is marked. -/
theorem marks_replicate (n : ℕ) (X Y V : List ℤ) : Marks n X Y V (List.replicate (n * n) 0) :=
  ⟨List.length_replicate, fun _ _ _ _ => Or.inl (by simp)⟩

end ThreeSumApsp.Spec

end
end

section

/-!
# All pairs with a witness, with an algorithm that finds a negative triangle

The middle step of [VW18, Theorem 4.2], one of the reductions behind Theorem 21(b).  Given three n ×
n matrices X, Y, V, the host marks all pairs (i, j) for which some k has X[i,k] + Y[k,j] < V[i,j].
It cuts the three ranges into p = ⌈n/s⌉ blocks of s = ⌈n^{1/3}⌉ indices and visits the p³ triples of
blocks.  In each round it forms the s × s × s instance of the current triple, with the weights
X[i,k], Y[k,j], and -V[i,j], or 2U + 1 if (i, j) is already marked, and asks the solver for a
negative triangle.  A triangle that comes back marks a new pair; if there is none, the host goes on
to the next triple. So there are at most p³ + n² rounds.  The last block of a range is moved back so
that it ends at n (blocks may overlap), so there are no padding vertices.

The result is isHost_pairs : IsHost findTask pairsTask pairsTime pairsNeed.  The proof goes from the
inside to the outside: the third matrix of an instance (mask_meets); one question (ask_meets, with
the instance askInst and the meaning AskPost of the answer); the parts of a round (off_spec,
mark_spec, advance_spec); what a round achieves (Progress.mark and Progress.next: less is left to
do); a round (round_spec, with the invariant PairsInv); the host (pairs_spec; when nothing is left
to do the marks are the answer, Progress.complete).
-/

@[expose] public section

open ThreeSumApsp

namespace Light.Sec3

open ThreeSumApsp.Spec

variable {lim : Limits} {d : ℕ}

/-! ## The procedures -/

namespace Mask

/-- The local variables of mask: the arguments len, F (Large), ac (Mat), tmp (Flags), and the
counter q (Index). -/
abbrev Len : ℕ := 0
@[inherit_doc Len] abbrev Large : ℕ := 1
@[inherit_doc Len] abbrev Mat : ℕ := 2
@[inherit_doc Len] abbrev Flags : ℕ := 3
@[inherit_doc Len] abbrev Index : ℕ := 4

end Mask

open Mask in
/-- mask(len, F, ac, tmp): for q < len, ac[q] := F if tmp[q] = 1, and ac[q] := -ac[q] otherwise. -/
def maskBody : Stmt :=
  .for Index (v Len) (
    .ite (M (v Flags +' v Index) =' k 1)
      (.store (v Mat +' v Index) (v Large))
      (.store (v Mat +' v Index) (k 0 -' M (v Mat +' v Index))))

namespace Ask

/-- The local variables of ask: the arguments n, s (Side), F (Large), x, y, v, out, the offsets oI,
oK, oJ, and fr (Free); then s² (Area), and results that are not used. -/
abbrev N : ℕ := 0
@[inherit_doc N] abbrev Side : ℕ := 1
@[inherit_doc N] abbrev Large : ℕ := 2
@[inherit_doc N] abbrev X : ℕ := 3
@[inherit_doc N] abbrev Y : ℕ := 4
@[inherit_doc N] abbrev V : ℕ := 5
@[inherit_doc N] abbrev Out : ℕ := 6
@[inherit_doc N] abbrev OffI : ℕ := 7
@[inherit_doc N] abbrev OffK : ℕ := 8
@[inherit_doc N] abbrev OffJ : ℕ := 9
@[inherit_doc N] abbrev Free : ℕ := 10
@[inherit_doc N] abbrev Area : ℕ := 11
@[inherit_doc N] abbrev Unused : ℕ := 12

end Ask

open Ask in
/-- ask(n, s, F, x, y, v, out, oI, oK, oJ, fr): forms the instance of the triple of blocks at the
offsets oI, oK, oJ in the cells from fr (three matrices of s² cells; the block of marks is copied
behind them for a moment), and asks the solver for a negative triangle, with the place for the
answer at fr + 3s² and the free pointer fr + 3s² + 3.  The answer goes to local 0 and so is the
result. -/
def askBody (pFind pSub pMask : ℕ) : Stmt :=
  .set Area (v Side *' v Side) ;;
  .call pSub [v N, v Side, v X, v OffI, v OffK, v Free] Unused ;;
  .call pSub [v N, v Side, v Y, v OffK, v OffJ, v Free +' v Area] Unused ;;
  .call pSub [v N, v Side, v V, v OffI, v OffJ, v Free +' v Area +' v Area] Unused ;;
  .call pSub [v N, v Side, v Out, v OffI, v OffJ, v Free +' v Area +' v Area +' v Area] Unused ;;
  .call pMask [v Area, v Large, v Free +' v Area +' v Area, v Free +' v Area +' v Area +' v Area]
    Unused ;;
  .call pFind [v Side, v Large, v Free, v Free +' v Area, v Free +' v Area +' v Area,
    v Free +' v Area +' v Area +' v Area,
    v Free +' v Area +' v Area +' v Area +' k 3] 0

namespace Pairs

/-- The local variables of allPairs: the arguments n, U, x, y, v, out, fr (Free); the side s of a
block and the number p of blocks; the numbers I, K, J of the three blocks and their offsets oI, oK,
oJ; F = 2U + 1 (Large); the address fr + 3s² of the solver's answer; the last result (Reply). -/
abbrev N : ℕ := 0
@[inherit_doc N] abbrev U : ℕ := 1
@[inherit_doc N] abbrev X : ℕ := 2
@[inherit_doc N] abbrev Y : ℕ := 3
@[inherit_doc N] abbrev V : ℕ := 4
@[inherit_doc N] abbrev Out : ℕ := 5
@[inherit_doc N] abbrev Free : ℕ := 6
@[inherit_doc N] abbrev Side : ℕ := 7
@[inherit_doc N] abbrev Blocks : ℕ := 8
@[inherit_doc N] abbrev BlockI : ℕ := 9
@[inherit_doc N] abbrev BlockK : ℕ := 10
@[inherit_doc N] abbrev BlockJ : ℕ := 11
@[inherit_doc N] abbrev OffI : ℕ := 12
@[inherit_doc N] abbrev OffK : ℕ := 13
@[inherit_doc N] abbrev OffJ : ℕ := 14
@[inherit_doc N] abbrev Large : ℕ := 15
@[inherit_doc N] abbrev Answer : ℕ := 16
@[inherit_doc N] abbrev Reply : ℕ := 17

end Pairs

open Pairs in
/-- The offset of the block whose number is in the local src, into the local dst: I s, or n - s if
n < I s + s. -/
def offStmt (dst src : ℕ) : Stmt :=
  .set dst (v src *' v Side) ;;
  .ite (v N <' v dst +' v Side) (.set dst (v N -' v Side)) .skip

open Pairs in
/-- The next triple of blocks. -/
def advanceStmt : Stmt :=
  .set BlockJ (v BlockJ +' k 1) ;;
  .ite (v BlockJ =' v Blocks)
    (.set BlockJ (k 0) ;; .set BlockK (v BlockK +' k 1) ;;
     .ite (v BlockK =' v Blocks) (.set BlockK (k 0) ;; .set BlockI (v BlockI +' k 1)) .skip)
    .skip

open Pairs in
/-- The pair that the solver has found is marked: out[(oI + a) n + (oJ + c)] := 1, where a and c
stand in the first and the third cell of the solver's answer. -/
def markStmt : Stmt :=
  .store (v Out +' (v OffI +' M (v Answer)) *' v N +' (v OffJ +' M (v Answer +' k 2))) (k 1)

open Pairs in
/-- One round of allPairs: the offsets of the three blocks, the question, and then either a new mark
or the next triple of blocks. -/
def pairsRound (pAsk : ℕ) : Stmt :=
  offStmt OffI BlockI ;; offStmt OffK BlockK ;; offStmt OffJ BlockJ ;;
  .call pAsk [v N, v Side, v Large, v X, v Y, v V, v Out, v OffI, v OffK, v OffJ, v Free] Reply ;;
  .ite (v Reply =' k 1) markStmt advanceStmt

open Pairs in
/-- p := ⌈n/s⌉, by counting up. -/
def countStmt : Stmt :=
  .set Blocks (k 0) ;;
  .while (v Blocks *' v Side <' v N) (.set Blocks (v Blocks +' k 1))

open Pairs in
/-- allPairs(n, U, x, y, v, out, fr): s, p, F and the address of the solver's answer; no pair is
marked; then the rounds, from the first triple of blocks on. -/
def pairsBody (pCbrt pFill pAsk : ℕ) : Stmt :=
  .call pCbrt [v N] Side ;;
  countStmt ;;
  .set Large (v U +' v U +' k 1) ;;
  .set Answer (v Free +' k 3 *' (v Side *' v Side)) ;;
  .call pFill [v Out, v N *' v N, k 0] Reply ;;
  .set BlockI (k 0) ;; .set BlockK (k 0) ;; .set BlockJ (k 0) ;;
  .while (v BlockI <' v Blocks) (pairsRound pAsk)

/-! ## Time and need -/

/-- The number of steps of mask. -/
def maskTime (len : ℕ) : ℕ := 25 * len + 6

/-- The number of steps of ask, if the solver takes T. -/
def askTime (T : ℕ → ℕ → ℕ) (s U : ℕ) : ℕ :=
  4 * subCopyTime s + maskTime (s * s) + T s (2 * U + 1) + 100

/-- The number of steps of one round of allPairs: three offsets, the question, and a mark or the
next triple of blocks. -/
def Pairs.roundTime (T : ℕ → ℕ → ℕ) (s U : ℕ) : ℕ := askTime T s U + 83

/-- **The number of steps of allPairs**, if the solver that finds negative triangles takes T: at
most p³ + n² rounds, with s = ⌈n^{1/3}⌉ (see cbrtLeast_eq_cbrtCeil) and p = ⌈n/s⌉, each with one
question at size s and bound 2U + 1. -/
def pairsTime (T : ℕ → ℕ → ℕ) (n U : ℕ) : ℕ :=
  40 * n ^ 2 + 80 +
    (blockCount n (cbrtLeast n) ^ 3 + n ^ 2) *
        (220 * cbrtLeast n ^ 2 + 250 + T (cbrtLeast n) (2 * U + 1))

/-- **What allPairs needs**, if the solver needs r: the numbers up to 8n + 2U + 4, room for four
blocks and the solver's answer, three more levels of calls, and what the solver needs at the size
⌈n^{1/3}⌉ and the bound 2U + 1. -/
def pairsNeed (r : ℕ → ℕ → Need) (n U : ℕ) : Need where
  word := 8 * n + 2 * U + 4 + (r (cbrtLeast n) (2 * U + 1)).word
  cells := 4 * (cbrtLeast n * cbrtLeast n) + 3 + (r (cbrtLeast n) (2 * U + 1)).cells
  depth := 3 + (r (cbrtLeast n) (2 * U + 1)).depth

/-- The procedures that the host appends to the program of a solver whose program has o procedures
and whose procedure number is p: copy, fill, subCopy, cbrtCeil, mask, ask, allPairs, with the
numbers o, …, o + 6. -/
def pairsProcs (o p : ℕ) : Program :=
  [copyBody, fillBody, subCopyBody o, cbrtCeilBody, maskBody, askBody p (o + 2) (o + 4),
    pairsBody (o + 3) (o + 1) (o + 5)]

namespace Pairs

variable {P₀ R : Program} {p₀ pCbrt pFill pAsk pSub pCopy pMask : ℕ} {T : ℕ → ℕ → ℕ}
  {r : ℕ → ℕ → Need}

/-- The surroundings of allPairs: a solver that finds negative triangles, and the procedures that
the host adds. -/
structure Ctx (P₀ R : Program) (p pCbrt pFill pAsk pSub pCopy pMask : ℕ) (T : ℕ → ℕ → ℕ)
    (r : ℕ → ℕ → Need) : Prop where
  sol : Solves findTask P₀ p T r
  sub : (P₀ ++ R)[pSub]? = some (subCopyBody pCopy)
  copy : (P₀ ++ R)[pCopy]? = some copyBody
  mask : (P₀ ++ R)[pMask]? = some maskBody
  cbrt : (P₀ ++ R)[pCbrt]? = some cbrtCeilBody
  fill : (P₀ ++ R)[pFill]? = some fillBody
  ask : (P₀ ++ R)[pAsk]? = some (askBody p pSub pMask)

/-! ## The third matrix of an instance -/

/-- **mask** turns the block A of V held at ac into the third matrix of the instance, with the block
O of marks held at tmp, and changes nothing else. -/
theorem mask_meets {P : Program} {pMask : ℕ} (hp : P[pMask]? = some maskBody) {μ : ℕ → ℤ}
    {ac tmp U : ℕ} (len : ℕ) (F : ℤ) {A O : List ℤ} (hA : Seg μ ac A) (hO : Seg μ tmp O)
    (hlen : A.length = len ∧ O.length = len) (hle : AbsLe A U)
    (hplace : ac + len ≤ tmp ∧ tmp + len ≤ lim.space)
    (hlim : (lim.space : ℤ) ≤ lim.word ∧ (U : ℤ) ≤ lim.word) :
    Meets lim P pMask d [(len : ℤ), F, ac, tmp] μ (maskTime len) fun _ μ' =>
      Seg μ' ac (maskNeg F O A) ∧ SameOutside μ μ' ac len := by
  obtain ⟨lA, lO⟩ := hlen
  obtain ⟨hw, hU⟩ := hlim
  unfold maskTime
  set f : ℕ → ℤ := fun i => (maskNeg F O A).getD i 0 with hf
  -- for q < len: before round q, the first q entries of the new matrix have been written
  refine .of_body hp (Ends.forFrame (fun q μ' => μ' = wrote μ ac f q) len wrote_zero.symm
    ?round ?done (hT := by simp; omega))
  case round =>
    rintro q _ hq rfl
    -- The two cells that the round reads are as at the start.
    have hmark : wrote μ ac f q (tmp + q) = O[q] := hO.keep.get (by omega)
    have hval : wrote μ ac f q (ac + q) = A[q] := (wrote_rest (by omega)).trans (hA q (by omega))
    have hfits := abs_le.1 ((hle.getElem (i := q) (by omega)).trans hU)
    have hfq : f q = if O[q] = 1 then F else -A[q] := by
      rw [hf]
      simp only [getD_maskNeg (F := F) (show q < O.length by omega) (show q < A.length by omega),
        List.getD_eq_getElem _ _ (show q < O.length by omega),
        List.getD_eq_getElem _ _ (show q < A.length by omega)]
    -- if tmp[q] = 1
    refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by simp [Limits.Addr, abs_le]; omega)
    · -- ac[q] := F
      refine Ends.storeTo (ac + q) F ⟨rfl, ?_⟩
      rw [← wrote_succ, hfq, if_pos (by simpa [hmark] using hc)]
    · -- ac[q] := 0 - ac[q]
      refine Ends.storeTo (ac + q) (-A[q]) ⟨rfl, ?_⟩ (by simp [Limits.Addr, abs_le, hval]; omega)
      rw [← wrote_succ, hfq, if_neg (by simpa [hmark] using hc)]
  case done =>
    rintro _ rfl
    dsimp only
    exact ⟨fun i hi => (wrote_done (by simpa [lA, lO] using hi)).trans
      (List.getD_eq_getElem _ _ hi), sameOutside_wrote le_rfl⟩

/-! ## One question -/

/-- The instance of the triple of blocks at the offsets oI, oK, oJ, with its three matrices at fr,
fr + s², fr + 2s² and the place for the answer behind them: the weights X[i,k], Y[k,j], and -V[i,j],
or 2U + 1 if the pair (i, j) is marked in O. -/
def askInst (q : PairsInst) (O : List ℤ) (fr s oI oK oJ : ℕ) : FindInst where
  n := s
  U := 2 * q.U + 1
  ab := fr
  bc := fr + s * s
  ac := fr + s * s + s * s
  AB := subMat q.n s oI oK q.X
  BC := subMat q.n s oK oJ q.Y
  AC := maskNeg (2 * (q.U : ℤ) + 1) (subMat q.n s oI oJ O) (subMat q.n s oI oJ q.V)
  res := fr + s * s + s * s + s * s

/-- It is an instance, once its three matrices stand at their places. -/
theorem askInst_pre {q : PairsInst} {O : List ℤ} {μ μ' : ℕ → ℤ} {fr s oI oK oJ : ℕ}
    (hpre : q.Pre μ fr) (hs : 1 ≤ s) (sAB : Seg μ' fr (askInst q O fr s oI oK oJ).AB)
    (sBC : Seg μ' (fr + s * s) (askInst q O fr s oI oK oJ).BC)
    (sAC : Seg μ' (fr + s * s + s * s) (askInst q O fr s oI oK oJ).AC) :
    (askInst q O fr s oI oK oJ).Pre μ' (fr + 3 * (s * s) + 3) :=
  have hU : (0 : ℤ) ≤ ((2 * q.U + 1 : ℕ) : ℤ) := by positivity
  have hF : |2 * (q.U : ℤ) + 1| ≤ ((2 * q.U + 1 : ℕ) : ℤ) := abs_le.2 ⟨by omega, by omega⟩
  have hle : ∀ L : List ℤ, AbsLe L q.U → ∀ z ∈ L, |z| ≤ ((2 * q.U + 1 : ℕ) : ℤ) := fun L hL z hz =>
    (hL z hz).trans (by push_cast; omega)
  { n_pos := hs
    U_pos := by change 1 ≤ 2 * q.U + 1; omega
    lenAB := by simp [askInst]
    lenBC := by simp [askInst]
    lenAC := by simp [askInst]
    segAB := sAB
    segBC := sBC
    segAC := sAC
    leAB := abs_le_of_mem_subMat hU (hle _ hpre.leX)
    leBC := abs_le_of_mem_subMat hU (hle _ hpre.leY)
    leAC := abs_le_of_mem_maskNeg hF (abs_le_of_mem_subMat hU (hle _ hpre.leV))
    belowAB := by simp only [askInst]; omega
    belowBC := by simp only [askInst]; omega
    belowAC := by simp only [askInst]; omega
    belowRes := by simp only [askInst]; omega
    apartAB := by simp only [askInst]; omega
    apartBC := by simp only [askInst]; omega
    apartAC := by simp only [askInst]; omega }

/-- What ask returns: 0, and in the triple of blocks every pair with a witness is marked; or 1, and
the cells res and res + 2 hold a and c such that (oI + a, oJ + c) is an unmarked pair with a
witness. -/
def AskPost (q : PairsInst) (O : List ℤ) (s oI oK oJ res : ℕ) (z : ℤ) (μ' : ℕ → ℤ) : Prop :=
  (z = 0 ∧ BlockDone q.n s q.X q.Y q.V O oI oK oJ) ∨
  (z = 1 ∧ ∃ a < s, ∃ b < s, ∃ c < s, μ' res = a ∧ μ' (res + 2) = c ∧
    entry q.n O (oI + a) (oJ + c) ≠ 1 ∧ Witness q.n q.X q.Y q.V (oI + a) (oK + b) (oJ + c))

/-- What the answer of the solver means for the triple of blocks. -/
theorem askPost_of_post {q : PairsInst} {O : List ℤ} {μ μ₅ μ₆ : ℕ → ℤ} {fr fr' s oI oK oJ : ℕ}
    {z : ℤ} (hpre : q.Pre μ fr) (h : findTask.Post (askInst q O fr s oI oK oJ) μ₅ fr' z μ₆) :
    AskPost q O s oI oK oJ (fr + 3 * (s * s)) z μ₆ := by
  obtain ⟨hz, hyes, -⟩ := h
  have hres : fr + 3 * (s * s) = fr + s * s + s * s + s * s := by omega
  by_cases hneg : (blockTri q.n s (2 * (q.U : ℤ) + 1) q.X q.Y q.V O oI oK oJ).HasNegativeTriangle
  · have hone : z = 1 := hz.trans (flag_of hneg)
    obtain ⟨a, b, c, ma, -, mc, hS⟩ := hyes hone
    obtain ⟨hun, hlt⟩ := unmarked_of_neg (O := O) (V := q.V) hpre.leX hpre.leY hS
    exact .inr ⟨hone, a, a.2, b, b.2, c, c.2, hres ▸ ma, hres ▸ mc, hun, hlt⟩
  · exact .inl ⟨hz.trans (flag_of_not hneg), blockDone_of_not hneg⟩

/-- **ask** asks the solver about the triple of blocks at the offsets oI, oK, oJ, and changes no
cell below the free pointer. -/
theorem ask_meets (C : Ctx P₀ R p₀ pCbrt pFill pAsk pSub pCopy pMask T r) {q : PairsInst}
    {μ : ℕ → ℤ} {fr : ℕ} {O : List ℤ} (s oI oK oJ : ℕ) (hpre : q.Pre μ fr) (hO : Seg μ q.out O)
    (lO : O.length = q.n * q.n) (hs : 1 ≤ s) (hin : oI + s ≤ q.n ∧ oK + s ≤ q.n ∧ oJ + s ≤ q.n)
    (hok : (r s (2 * q.U + 1)).Ok lim (fr + 3 * (s * s) + 3) (d + 1))
    (hlim : fr + 4 * (s * s) ≤ lim.space ∧ 2 * (q.U : ℤ) + 1 ≤ lim.word ∧ d + 1 < lim.depth) :
    Meets lim (P₀ ++ R) pAsk d
      [(q.n : ℤ), s, 2 * (q.U : ℤ) + 1, q.x, q.y, q.v, q.out, oI, oK, oJ, fr] μ (askTime T s q.U)
      fun z μ' => Kept μ μ' fr ∧ AskPost q O s oI oK oJ (fr + 3 * (s * s)) z μ' := by
  have hw := hok.space
  have hcells := hok.cells
  light_facts hpre
  refine .of_body C.ask ?_
  unfold askBody askTime
  -- area := s * s
  refine Ends.setToThen (s * s : ℕ) ?_
  -- subCopy(n, s, x, oI, oK, fr)
  refine Ends.callToThen (subCopy_meets C.sub C.copy s oI oK fr hpre.segX hpre.lenX (by omega)
    (by omega)) ?_
  rintro _ μ₁ ⟨sX, same₁⟩
  -- subCopy(n, s, y, oK, oJ, fr + area)
  refine Ends.callToThen (subCopy_meets C.sub C.copy s oK oJ (fr + s * s) hpre.segY.keep hpre.lenY
    (by omega) (by omega)) ?_
  rintro _ μ₂ ⟨sY, same₂⟩
  -- subCopy(n, s, v, oI, oJ, fr + area + area)
  refine Ends.callToThen (subCopy_meets C.sub C.copy s oI oJ (fr + s * s + s * s) hpre.segV.keep
    hpre.lenV (by omega) (by omega)) ?_
  rintro _ μ₃ ⟨sV, same₃⟩
  -- subCopy(n, s, out, oI, oJ, fr + area + area + area)
  refine Ends.callToThen (subCopy_meets C.sub C.copy s oI oJ (fr + s * s + s * s + s * s) hO.keep lO
    (by omega) (by omega)) ?_
  rintro _ μ₄ ⟨sO, same₄⟩
  -- mask(area, F, fr + area + area, fr + area + area + area)
  refine Ends.callToThen (mask_meets C.mask (s * s) (2 * (q.U : ℤ) + 1) sV.keep sO
    ⟨by simp, by simp⟩ (abs_le_of_mem_subMat (by positivity) hpre.leV) (by omega) (by omega)) ?_
  rintro _ μ₅ ⟨sM, same₅⟩
  -- The solver is asked about the three matrices.
  refine Ends.callTo (T' := T s (2 * q.U + 1)) (C.sol.meets R (askInst q O fr s oI oK oJ)
    (fr + 3 * (s * s) + 3) (askInst_pre hpre hs sX.keep sY.keep sM) hok) ?_
    (by simp [findTask, askInst, abs_le]; omega)
  rintro z μ₆ hpost
  have same₆ : KeptBut μ₅ μ₆ _ (fr + s * s + s * s + s * s) 3 := hpost.2.2
  exact ⟨by light_keep, askPost_of_post hpre hpost⟩

/-! ## The parts of a round -/

variable {q : PairsInst} {s p I K J : ℕ} {O : List ℤ}

/-- The local variables of allPairs during the rounds, as a list. -/
abbrev locals (q : PairsInst) (fr s p I K J : ℕ) (oI oK oJ z : ℤ) : List ℤ :=
  [q.n, q.U, q.x, q.y, q.v, q.out, fr, s, p, I, K, J, oI, oK, oJ, 2 * (q.U : ℤ) + 1,
    (fr + 3 * (s * s) : ℕ), z]

/-- (I', K', J') is the triple of blocks after (I, K, J); after the last triple comes (p, 0, 0). -/
structure Next (p I K J I' K' J' : ℕ) : Prop where
  leI : I' ≤ p
  ltK : K' < p
  ltJ : J' < p
  top : I' = p → K' = 0 ∧ J' = 0
  idx : tripleIdx p I' K' J' = tripleIdx p I K J + 1

/-- advanceStmt goes on to the next triple of blocks. -/
theorem advance_spec {P : Program} {q : PairsInst} {μ : ℕ → ℤ} {fr s p I K J : ℕ} {oI oK oJ z : ℤ}
    (hlt : I < p ∧ K < p ∧ J < p) (hword : (p : ℤ) + 1 ≤ lim.word) :
    Ends lim P d advanceStmt ⟨frame (locals q fr s p I K J oI oK oJ z), μ⟩ 24 fun σ' =>
      ∃ I' K' J', σ' = ⟨frame (locals q fr s p I' K' J' oI oK oJ z), μ⟩ ∧
        Next p I K J I' K' J' := by
  unfold advanceStmt
  -- J := J + 1; if J = p
  refine Ends.setToThen (J + 1 : ℕ) ?_
  refine Ends.iteLast (fun hJ => ?_) (fun hJ => ?_)
  · obtain rfl : J + 1 = p := by simp at hJ; omega
    -- J := 0; K := K + 1; if K = p
    refine Ends.setToThen (0 : ℕ) ?_
    refine Ends.setToThen (K + 1 : ℕ) ?_
    refine Ends.iteLast (fun hK => ?_) (fun hK => ?_)
    · obtain rfl : K = J := by simpa using hK
      -- K := 0; I := I + 1
      refine Ends.setToThen (0 : ℕ) ?_
      refine Ends.setTo (I + 1 : ℕ) ?_
      exact ⟨I + 1, 0, 0, rfl,
        { leI := by omega, ltK := by omega, ltJ := by omega, top := fun _ => ⟨rfl, rfl⟩
          idx := tripleIdx_succ_I K I }⟩
    · have hK' : K ≠ J := by simpa using hK
      exact Ends.skip ⟨I, K + 1, 0, rfl,
        { leI := by omega, ltK := by omega, ltJ := by omega, top := fun h => by omega
          idx := tripleIdx_succ_K J I K }⟩
  · have hJ' : J + 1 ≠ p := by simp at hJ; omega
    exact Ends.skip ⟨I, K, J + 1, rfl,
      { leI := by omega, ltK := by omega, ltJ := by omega, top := fun h => by omega
        idx := tripleIdx_succ_J p I K J }⟩

/-- offStmt puts the offset of block number I into the local dst and changes nothing else.  The text
is used for three pairs of locals, so this is stated like a rule, for any list l of locals and any
Q: h says that Q holds of the state afterwards, and in a proof it is the goal that remains. -/
theorem off_spec {P : Program} {l : List ℤ} {μ : ℕ → ℤ} {dst src : ℕ} {Q : State → Prop} (n s I : ℕ)
    (h : Q ⟨frame (setLocal l dst (blockOff n s I : ℕ)), μ⟩) (hI : I * s < n ∧ s ≤ n)
    (hword : 2 * (n : ℤ) ≤ lim.word) (hN : frame l N = n := by rfl)
    (hS : frame l Side = s := by rfl) (hsrc : frame l src = I := by rfl)
    (hdst : N ≠ dst ∧ Side ≠ dst := by decide) :
    Ends lim P d (offStmt dst src) ⟨frame l, μ⟩ 14 Q := by
  rw [← update_frame_setLocal, blockOff] at h
  generalize frame l = loc at *
  have hN' : ∀ z, Function.update loc dst z N = n := fun z => by
    rw [Function.update_of_ne hdst.1, hN]
  have hS' : ∀ z, Function.update loc dst z Side = s := fun z => by
    rw [Function.update_of_ne hdst.2, hS]
  unfold offStmt
  -- dst := I * s
  refine Ends.setThen ?_ (by simp [hsrc, hS]; omega)
  -- if n < dst + s
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_) (by simp [hsrc, hS, hS', abs_le]; omega)
  · -- dst := n - s
    rw [if_neg (by simp [hsrc, hS, hS', hN'] at hc; omega)] at h
    exact Ends.setLast (by simpa [hS', hN', Nat.cast_sub hI.2] using h)
      (by simp [hS', hN', abs_le]; omega)
  · rw [if_pos (by simp [hsrc, hS, hS', hN'] at hc; omega)] at h
    exact Ends.skip (by simpa [hsrc, hS] using h)

/-- markStmt marks the pair (oI + a, oJ + c), where a and c stand in the solver's answer. -/
theorem mark_spec {P : Program} {μ : ℕ → ℤ} {fr oI oK oJ a c : ℕ} {z : ℤ}
    (ha : μ (fr + 3 * (s * s)) = a) (hc : μ (fr + 3 * (s * s) + 2) = c)
    (hlt : oI + a < q.n ∧ oJ + c < q.n) (hout : q.out + q.n * q.n ≤ fr)
    (hlim : (lim.space : ℤ) ≤ lim.word ∧ fr + 3 * (s * s) + 3 ≤ lim.space) :
    Ends lim P d markStmt ⟨frame (locals q fr s p I K J oI oK oJ z), μ⟩ 24 fun σ' =>
      σ' = ⟨frame (locals q fr s p I K J oI oK oJ z),
        Function.update μ (q.out + ((oI + a) * q.n + (oJ + c))) 1⟩ := by
  have hn : q.n ≤ q.n * q.n := Nat.le_mul_self _
  have hidx : (oI + a) * q.n + (oJ + c) < q.n * q.n := Nat.mul_add_lt_mul hlt.1 hlt.2
  have hidxZ : 0 ≤ ((oI : ℤ) + a) * q.n ∧
      ((oI : ℤ) + a) * q.n + ((oJ : ℤ) + c) < (q.n : ℤ) * q.n := by
    exact_mod_cast And.intro (Nat.zero_le _) hidx
  have hres : ((fr : ℤ) + 3 * ((s : ℤ) * s)).toNat = fr + 3 * (s * s) := by omega
  have hres2 : ((fr : ℤ) + 3 * ((s : ℤ) * s) + 2).toNat = fr + 3 * (s * s) + 2 := by omega
  unfold markStmt
  exact Ends.storeTo (q.out + ((oI + a) * q.n + (oJ + c))) 1 rfl
    (by simp [Limits.Addr, abs_le, -abs_mul, hres, hres2, ha, hc]; omega)

/-! ## The invariant -/

/-- How far the rounds have come: the marks O are right, and in the triples of blocks before
(I, K, J) every pair with a witness is marked. -/
structure Progress (q : PairsInst) (s p I K J : ℕ) (O : List ℤ) : Prop where
  leI : I ≤ p
  ltK : K < p
  ltJ : J < p
  top : I = p → K = 0 ∧ J = 0
  marks : Marks q.n q.X q.Y q.V O
  done : ∀ I' < p, ∀ K' < p, ∀ J' < p, tripleIdx p I' K' J' < tripleIdx p I K J →
    BlockDone q.n s q.X q.Y q.V O (blockOff q.n s I') (blockOff q.n s K') (blockOff q.n s J')

/-- What is left to do: the number of triples of blocks from (I, K, J) on, plus the number of
unmarked pairs. -/
def todo (p I K J : ℕ) (O : List ℤ) : ℕ := (p * p * p - tripleIdx p I K J) + O.count 0

/-- A new mark on a pair with a witness: less is left to do. -/
theorem Progress.mark (h : Progress q s p I K J O) {i j k : ℕ}
    (hlt : i < q.n ∧ j < q.n ∧ k < q.n) (hun : entry q.n O i j ≠ 1)
    (hit : Witness q.n q.X q.Y q.V i k j) :
    Progress q s p I K J (O.set (i * q.n + j) 1) ∧
      todo p I K J (O.set (i * q.n + j) 1) < todo p I K J O := by
  obtain ⟨hi, hj, hk⟩ := hlt
  have hidx : i * q.n + j < O.length := h.marks.len ▸ Nat.mul_add_lt_mul hi hj
  have hcount := count_set_one hidx
    ((h.marks.sound i hi j hj).resolve_right fun hmarked => hun hmarked.1)
  exact ⟨{ h with
    marks := h.marks.set hi hj ⟨k, hk, hit⟩
    done := fun I' hI' K' hK' J' hJ' hbefore => (h.done I' hI' K' hK' J' hJ' hbefore).set hidx },
    by unfold todo; omega⟩

/-- The current triple of blocks is done, and the next one comes: less is left to do. -/
theorem Progress.next (h : Progress q s p I K J O) (hI : I < p)
    (hblock : BlockDone q.n s q.X q.Y q.V O (blockOff q.n s I) (blockOff q.n s K)
      (blockOff q.n s J)) {I' K' J' : ℕ} (hn : Next p I K J I' K' J') :
    Progress q s p I' K' J' O ∧ todo p I' K' J' O < todo p I K J O := by
  have hlt := tripleIdx_lt hI h.ltK h.ltJ
  refine ⟨{ hn with marks := h.marks, done := fun I'' hI'' K'' hK'' J'' hJ'' hbefore => ?_ },
    by unfold todo; rw [hn.idx]; omega⟩
  -- A triple before the next one is a triple before the current one, or the current one.
  rcases Nat.lt_succ_iff_lt_or_eq.1 (hn.idx ▸ hbefore) with hlt' | heq
  · exact h.done I'' hI'' K'' hK'' J'' hJ'' hlt'
  · obtain ⟨rfl, rfl, rfl⟩ := tripleIdx_inj hK'' hJ'' h.ltK h.ltJ heq
    exact hblock

/-- The state between two rounds: the marks stand at out, and below the free pointer no other cell
has changed. -/
def PairsInv (q : PairsInst) (μ : ℕ → ℤ) (fr s p : ℕ) (σ : State) : Prop :=
  ∃ (I K J : ℕ) (O : List ℤ) (oI oK oJ z : ℤ) (μ' : ℕ → ℤ),
    σ = ⟨frame (locals q fr s p I K J oI oK oJ z), μ'⟩ ∧ KeptBut μ μ' fr q.out (q.n * q.n) ∧
    Seg μ' q.out O ∧ Progress q s p I K J O

/-- What is left to do, read off the state. -/
def pairsVar (q : PairsInst) (p : ℕ) (σ : State) : ℕ :=
  todo p (σ.loc BlockI).toNat (σ.loc BlockK).toNat (σ.loc BlockJ).toNat
    (readSeg σ.mem q.out (q.n * q.n))

private theorem pairsVar_eq {fr : ℕ} {oI oK oJ z : ℤ} {μ' : ℕ → ℤ} (hO : Seg μ' q.out O)
    (h : Progress q s p I K J O) :
    pairsVar q p ⟨frame (locals q fr s p I K J oI oK oJ z), μ'⟩ = todo p I K J O := by
  rw [hO.eq_readSeg, h.marks.len]
  simp [pairsVar]

/-- What the limits have to allow for: the need of the solver behind three matrices and its answer,
two levels further down; room for four blocks; the numbers up to 8n + 2U + 4; three levels of
calls. -/
structure Lim (lim : Limits) (d : ℕ) (r : ℕ → ℕ → Need) (q : PairsInst) (fr s : ℕ) : Prop where
  ok : (r s (2 * q.U + 1)).Ok lim (fr + 3 * (s * s) + 3) (d + 2)
  cells : fr + 4 * (s * s) + 3 ≤ lim.space
  word : 8 * (q.n : ℤ) + 2 * (q.U : ℤ) + 4 ≤ lim.word
  depth : d + 3 ≤ lim.depth

/-! ## A round -/

/-- One round keeps the invariant, and afterwards less is left to do. -/
theorem round_spec (C : Ctx P₀ R p₀ pCbrt pFill pAsk pSub pCopy pMask T r) {q : PairsInst}
    {μ : ℕ → ℤ} {fr s : ℕ} (hpre : q.Pre μ fr) (hlim : Lim lim d r q fr s) (hs : 1 ≤ s ∧ s ≤ q.n)
    {σ : State} (hI : PairsInv q μ fr s (blockCount q.n s) σ)
    (hc : (v BlockI <' v Blocks).Holds σ) :
    Ends lim (P₀ ++ R) d (pairsRound pAsk) σ (roundTime T s q.U) fun σ' =>
      PairsInv q μ fr s (blockCount q.n s) σ' ∧
        pairsVar q (blockCount q.n s) σ' < pairsVar q (blockCount q.n s) σ := by
  obtain ⟨I, K, J, O, z₁, z₂, z₃, z, μ', rfl, hk, hO, hP⟩ := hI
  have hIlt : I < blockCount q.n s := by simpa using hc
  have hpn : blockCount q.n s ≤ q.n := blockCount_le hs.1
  have hw := hlim.ok.space
  have hword := hlim.word
  have hcells := hlim.cells
  have hdepth := hlim.depth
  have hout := hpre.belowOut
  have hlen := hP.marks.len
  have bI := blockOff_add_le hs.2 I
  have bK := blockOff_add_le hs.2 K
  have bJ := blockOff_add_le hs.2 J
  rw [pairsVar_eq hO hP]
  unfold pairsRound roundTime
  -- oI, oK, oJ := the offsets of the three blocks
  refine Ends.next _ (off_spec q.n s I ?_ ⟨(lt_blockCount_iff hs.1 I).1 hIlt, hs.2⟩ (by omega))
  refine Ends.next _ (off_spec q.n s K ?_ ⟨(lt_blockCount_iff hs.1 K).1 hP.ltK, hs.2⟩ (by omega))
  refine Ends.next _ (off_spec q.n s J ?_ ⟨(lt_blockCount_iff hs.1 J).1 hP.ltJ, hs.2⟩ (by omega))
  -- reply := ask(n, s, F, x, y, v, out, oI, oK, oJ, fr)
  refine Ends.callToThen (ask_meets C s (blockOff q.n s I) (blockOff q.n s K) (blockOff q.n s J)
    hpre.keep hO hlen hs.1 ⟨bI, bK, bJ⟩ hlim.ok (by omega)) ?_
  rintro reply μ'' ⟨hkAsk, hpost⟩
  have hO'' : Seg μ'' q.out O := hO.keep
  -- if reply = 1
  refine Ends.iteLast (fun hyes => ?_) (fun hno => ?_)
  · -- The solver has found an unmarked pair with a witness: it is marked.
    obtain ⟨-, a, ha, b, hb, c, hc, ma, mc, hun, hwit⟩ :=
      hpost.resolve_left fun h => by simp [h.1] at hyes
    obtain ⟨hP', hless⟩ := hP.mark (k := blockOff q.n s K + b) (by omega) hun hwit
    have hidx := Nat.mul_add_lt_mul (show blockOff q.n s I + a < q.n by omega)
      (show blockOff q.n s J + c < q.n by omega)
    have hO' := hO''.update_in (hlen ▸ hidx) 1
    refine (mark_spec ma mc (by omega) hout ⟨hw, by omega⟩).mono (by light_time) ?_
    rintro _ rfl
    exact ⟨⟨I, K, J, _, _, _, _, _, _, rfl, by light_keep, hO', hP'⟩,
      by rw [pairsVar_eq hO' hP']; exact hless⟩
  · -- The triple of blocks is done: the next one comes.
    have hblock := (hpost.resolve_right fun h => hno (by simp [h.1])).2
    refine (advance_spec ⟨hIlt, hP.ltK, hP.ltJ⟩ (by omega)).mono (by light_time) ?_
    rintro _ ⟨I', K', J', rfl, hnext⟩
    obtain ⟨hP', hless⟩ := hP.next hIlt hblock hnext
    exact ⟨⟨I', K', J', O, _, _, _, _, μ'', rfl, by light_keep, hO'', hP'⟩,
      by rw [pairsVar_eq hO'' hP']; exact hless⟩

/-! ## The host -/

/-- countStmt puts p = ⌈n/s⌉ into its local and changes nothing else.  It is stated like off_spec,
for any list l of locals and any Q. -/
theorem count_spec {P : Program} {l : List ℤ} {μ : ℕ → ℤ} {Q : State → Prop} (n s : ℕ)
    (h : Q ⟨frame (setLocal l Blocks (blockCount n s : ℕ)), μ⟩) (hs : 1 ≤ s ∧ s ≤ n)
    (hword : 2 * (n : ℤ) + 1 ≤ lim.word) (hN : frame l N = n := by rfl)
    (hS : frame l Side = s := by rfl) :
    Ends lim P d countStmt ⟨frame l, μ⟩ (10 * blockCount n s + 8) Q := by
  have hpn : blockCount n s ≤ n := blockCount_le hs.1
  rw [← update_frame_setLocal] at h
  generalize frame l = loc at *
  unfold countStmt
  -- p := 0
  refine Ends.setThen ?_
  -- while p * s < n: p := p + 1
  refine Ends.whileBlock (fun j σ => σ = ⟨Function.update loc Blocks j, μ⟩) (blockCount n s)
    (by simp) ?round ?done
  case round =>
    rintro j _ hj rfl
    have hjs : j * s < n := (lt_blockCount_iff hs.1 j).1 hj
    exact ⟨by light_norm [N, Side, Blocks, hS, abs_le]; omega,
      by light_norm [N, Side, Blocks, hN, hS]; omega,
      by light_norm [Stmt.BlockSafe, abs_le]; omega, by simp⟩
  case done =>
    rintro _ rfl
    have hlow := le_blockCount_mul (n := n) hs.1
    have hhigh := blockCount_mul_lt (n := n) hs.1
    exact ⟨by light_norm [N, Side, Blocks, hS, abs_le]; omega,
      by light_norm [N, Side, Blocks, hN, hS]; omega, h⟩

/-- The list of marks is the list of flags of the task, when it holds the right flag for every
pair. -/
theorem eq_pairFlags {n : ℕ} {X Y V O : List ℤ} (lO : O.length = n * n)
    (h : ∀ i < n, ∀ j < n, entry n O i j = flag (PairHit n X Y V i j)) :
    O = pairFlags n X Y V := by
  refine List.ext_getElem (by simp [pairFlags, lO]) fun t ht _ => ?_
  obtain ⟨i, hi, j, hj, rfl⟩ := Nat.exists_eq_mul_add_of_lt_mul (lO ▸ ht)
  rw [← List.getD_eq_getElem _ 0 ht, ← entry, h i hi j hj]
  simp only [pairFlags, List.getElem_map, List.getElem_range, PairHit, Witness,
    Nat.mul_add_div_of_lt hj,
    Nat.mul_add_mod_of_lt hj]

/-- **When no triple of blocks is left, the marks are the answer.** -/
theorem Progress.complete (h : Progress q s (blockCount q.n s) (blockCount q.n s) K J O)
    (hs : 1 ≤ s ∧ s ≤ q.n) : O = pairFlags q.n q.X q.Y q.V := by
  obtain ⟨rfl, rfl⟩ := h.top rfl
  exact eq_pairFlags h.marks.len fun i hi j hj => h.marks.complete hs.1 hs.2
    (fun I' hI' K' hK' J' hJ' =>
      h.done I' hI' K' hK' J' hJ' (tripleIdx_top _ ▸ tripleIdx_lt hI' hK' hJ'))
    hi hj

/-- At the beginning all p³ triples of blocks and all pairs are left. -/
private theorem todo_start (p m : ℕ) : todo p 0 0 0 (List.replicate m 0) = p * p * p + m := by
  simp [todo, tripleIdx]

/-- At the beginning no pair is marked, and no triple of blocks has been visited. -/
theorem progress_start (q : PairsInst) (s : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    Progress q s p 0 0 0 (List.replicate (q.n * q.n) 0) :=
  { leI := by omega
    ltK := hp
    ltJ := hp
    top := fun _ => ⟨rfl, rfl⟩
    marks := marks_replicate ..
    done := fun I' _ K' _ J' _ hbefore => absurd hbefore (by simp [tripleIdx]) }

/-- What allPairs needs covers what the rounds need. -/
private theorem lim_of_ok {fr : ℕ} (hok : (pairsNeed r q.n q.U).Ok lim fr d) :
    Lim lim d r q fr (cbrtLeast q.n) := by
  have hword := hok.word
  have hcells := hok.cells
  have hdepth := hok.depth
  simp only [pairsNeed] at hword hcells hdepth
  exact
    { ok := by refine hok.mono ?_ ?_ ?_ <;> simp only [pairsNeed] <;> omega
      cells := by omega
      word := by omega
      depth := by omega }

/-- A round, with the test of the loop (4 steps). -/
private theorem roundTime_le (T : ℕ → ℕ → ℕ) (s U : ℕ) :
    roundTime T s U + 4 ≤ 220 * s ^ 2 + 250 + T s (2 * U + 1) := by
  have hs : s ≤ s ^ 2 := Nat.le_self_pow (by norm_num) s
  have hcopy : s * (16 * s + 31) = 16 * s ^ 2 + 31 * s := by ring
  unfold roundTime askTime subCopyTime maskTime
  rw [hcopy, ← pow_two]
  omega

/-- The steps of allPairs add up to at most pairsTime: cbrtCeil takes 12 s steps, countStmt 10 p,
fill 13 n², the other statements before the rounds 56 in all, and there are at most p³ + n² rounds,
each with the test of the loop. -/
private theorem time_le (T : ℕ → ℕ → ℕ) {n s p : ℕ} (U : ℕ) (hsn : s ≤ n) (hpn : p ≤ n) :
    12 * s + 10 * p + 13 * (n * n) + 56 + ((p * p * p + n * n) * (roundTime T s U + 4) + 4) ≤
      40 * n ^ 2 + 80 + (p ^ 3 + n ^ 2) * (220 * s ^ 2 + 250 + T s (2 * U + 1)) := by
  have hn : n ≤ n ^ 2 := Nat.le_self_pow (by norm_num) n
  have hrounds := Nat.mul_le_mul_left (p ^ 3 + n ^ 2) (roundTime_le T s U)
  rw [show p * p * p = p ^ 3 by ring, ← pow_two]
  omega

/-- **allPairs** solves the task. -/
theorem pairs_spec (C : Ctx P₀ R p₀ pCbrt pFill pAsk pSub pCopy pMask T r) {μ : ℕ → ℤ} {fr : ℕ}
    (hpre : q.Pre μ fr) (hok : (pairsNeed r q.n q.U).Ok lim fr d) :
    Ends lim (P₀ ++ R) d (pairsBody pCbrt pFill pAsk) ⟨frame (pairsTask.args q ++ [(fr : ℤ)]), μ⟩
      (pairsTime T q.n q.U) fun σ' => pairsTask.Post q μ fr (σ'.loc 0) σ'.mem := by
  have hlim := lim_of_ok hok
  have hs : 1 ≤ cbrtLeast q.n ∧ cbrtLeast q.n ≤ q.n :=
      ⟨one_le_cbrtLeast hpre.n_pos, cbrtLeast_le_self q.n⟩
  refine Ends.mono ?_ (time_le T q.U hs.2 (blockCount_le hs.1)) fun _ h => h
  have hw := hlim.ok.space
  have hword := hlim.word
  have hcells := hlim.cells
  have hdepth := hlim.depth
  have hout := hpre.belowOut
  have hP := progress_start q (cbrtLeast q.n) (blockCount_pos hs.1 hpre.n_pos)
  change Ends _ _ _ _ ⟨frame [(q.n : ℤ), q.U, q.x, q.y, q.v, q.out, fr], μ⟩ _ _
  unfold pairsBody
  -- s := cbrtCeil(n)
  refine Ends.callToThen (cbrtCeil_meets (n := q.n) C.cbrt μ (by push_cast; omega)) ?_
  rintro _ μ₀ ⟨rfl, hμ⟩
  obtain rfl : μ = μ₀ := hμ.symm
  unfold cbrtCeilTime
  generalize cbrtLeast q.n = s at *
  -- p := ⌈n/s⌉
  refine Ends.next _ (count_spec q.n s ?_ hs (by omega))
  -- large := 2U + 1; answer := fr + 3 s²
  refine Ends.setToThen (2 * (q.U : ℤ) + 1) ?_
  refine Ends.setToThen (fr + 3 * (s * s) : ℕ) ?_
  -- fill(out, n², 0): no pair is marked
  refine Ends.callToThen (fill_meets C.fill (dst := q.out) (n := q.n * q.n) (x := 0) hw (by omega))
    ?_
  rintro z μ₁ ⟨hO, hrest⟩
  -- I := 0; K := 0; J := 0
  refine Ends.setToThen (0 : ℕ) ?_
  refine Ends.setToThen (0 : ℕ) ?_
  refine Ends.setToThen (0 : ℕ) ?_
  -- The rounds.
  refine Ends.whileVariant (PairsInv q μ fr s (blockCount q.n s)) (pairsVar q (blockCount q.n s))
    (roundTime T s q.U)
    ⟨0, 0, 0, _, 0, 0, 0, z, μ₁, rfl, by light_keep, hO, hP⟩
    (fun _ _ => ⟨trivial, trivial⟩) (fun σ hI hc => round_spec C hpre hlim hs hI hc) ?done ?time
  case done =>
    rintro _ ⟨I, K, J, O, _, _, _, _, μ', rfl, hk, hO', hP'⟩ hc
    obtain rfl : I = blockCount q.n s := by have := hP'.leI; simp at hc; omega
    exact ⟨hP'.complete hs ▸ hO', hk⟩
  case time =>
    change pairsVar q _ ⟨frame (locals q fr s (blockCount q.n s) 0 0 0 0 0 0 z), μ₁⟩ * _ + _ ≤ _
    rw [pairsVar_eq hO hP, todo_start]
    light_time

/-! ## The need -/

/-- The need of allPairs is polynomially bounded if the need of the solver is. -/
theorem polyNeed_pairs (hr : PolyNeed r) : PolyNeed (pairsNeed r) := by
  unfold pairsNeed
  poly_need [hr.word, hr.cells, hr.depth, Scale.SoftO.of_forall_le cbrtLeast_le_self]

end Pairs

open Pairs

/-- **The middle step of [VW18, Theorem 4.2]: all pairs with a witness, from finding a negative
triangle.** -/
theorem isHost_pairs : IsHost findTask pairsTask pairsTime pairsNeed := by
  refine ⟨fun P p T r hsol => ⟨pairsProcs P.length p, P.length + 6, ?_⟩,
    fun r hr => polyNeed_pairs hr⟩
  refine ⟨pairsBody (P.length + 3) (P.length + 1) (P.length + 5), by simp [pairsProcs],
    fun R' lim d x μ fr hpre hok => ?_⟩
  rw [List.append_assoc]
  exact pairs_spec (pSub := P.length + 2) (pCopy := P.length) (pMask := P.length + 4)
    { sol := hsol
      sub := by simp [pairsProcs]
      copy := by simp [pairsProcs]
      mask := by simp [pairsProcs]
      cbrt := by simp [pairsProcs]
      fill := by simp [pairsProcs]
      ask := by simp [pairsProcs] } hpre hok

end Light.Sec3

end
end

section

/-!
# Finding a negative triangle by halving

[VW18, Lemma 4.1], one of the reductions behind Theorem 21(b): an algorithm that
decides whether a graph has a negative triangle also finds one.  The search keeps three offsets and
a side length `h` such that the `h × h × h` sub-instance at these offsets has a negative triangle
(`NegAt`), and replaces `h` by `⌈h/2⌉`.

* The sub-instance is an instance of its own, made of three blocks of the matrices (`subMat`,
  `hasNegativeTriangle_subMat_iff`), so the decision algorithm can be asked about it.
* Each of the three ranges `[o, o + h)` is covered by its two halves `[o, o + ⌈h/2⌉)` and
  `[o + h - ⌈h/2⌉, o + h)`, which overlap in one place if `h` is odd.  So one of the eight triples
  of halves (`octants`) has a negative triangle (`NegAt.split`).
* At side length 1 the sub-instance is the triangle (`NegAt.triangle`).
* The side lengths `⌈n/2⌉, ⌈⌈n/2⌉/2⌉, …, 1` that the search goes through (`halvingChain`) add up to
  at most `2n` (`sum_halvingChain_le`).
-/

@[expose] public section

namespace ThreeSumApsp.Spec

/-! ## Sub-instances -/

/-- The sub-instance on the vertices `a0 + a`, `b0 + b`, `c0 + c` with `a, b, c < h` has a negative
triangle. -/
def NegAt (n : ℕ) (AB BC AC : List ℤ) (a0 b0 c0 h : ℕ) : Prop :=
  ∃ a < h, ∃ b < h, ∃ c < h,
    entry n AB (a0 + a) (b0 + b) + entry n BC (b0 + b) (c0 + c) +
      entry n AC (a0 + a) (c0 + c) < 0

/-- A negative triangle of an instance read from three lists, with the vertices as numbers. -/
private theorem hasNegativeTriangle_triOf_iff (h : ℕ) (AB BC AC : List ℤ) :
    (triOf h AB BC AC).HasNegativeTriangle ↔ ∃ a < h, ∃ b < h, ∃ c < h,
      entry h AB a b + entry h BC b c + entry h AC a c < 0 :=
  ⟨fun ⟨a, b, c, hS⟩ => ⟨a, a.2, b, b.2, c, c.2, hS⟩,
    fun ⟨a, ha, b, hb, c, hc, hS⟩ => ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, hS⟩⟩

/-- The instance made of the three blocks has a negative triangle if and only if the sub-instance
has one. -/
theorem hasNegativeTriangle_subMat_iff (n : ℕ) (AB BC AC : List ℤ) (a0 b0 c0 h : ℕ) :
    (triOf h (subMat n h a0 b0 AB) (subMat n h b0 c0 BC)
      (subMat n h a0 c0 AC)).HasNegativeTriangle ↔ NegAt n AB BC AC a0 b0 c0 h := by
  rw [hasNegativeTriangle_triOf_iff, NegAt]
  constructor <;> rintro ⟨a, ha, b, hb, c, hc, hS⟩ <;> refine ⟨a, ha, b, hb, c, hc, ?_⟩ <;>
    simpa only [entry_subMat ha hb, entry_subMat hb hc, entry_subMat ha hc] using hS

/-- The whole instance is the sub-instance at the offsets 0 with side `n`. -/
theorem hasNegativeTriangle_iff_negAt (n : ℕ) (AB BC AC : List ℤ) :
    (triOf n AB BC AC).HasNegativeTriangle ↔ NegAt n AB BC AC 0 0 0 n := by
  simp only [hasNegativeTriangle_triOf_iff, NegAt, Nat.zero_add]

/-- A sub-instance of side 1 that has a negative triangle is a negative triangle. -/
theorem NegAt.triangle {n : ℕ} {AB BC AC : List ℤ} {a0 b0 c0 : ℕ}
    (h : NegAt n AB BC AC a0 b0 c0 1) (ha : a0 < n) (hb : b0 < n) (hc : c0 < n) :
    (triOf n AB BC AC).S ⟨a0, ha⟩ ⟨b0, hb⟩ ⟨c0, hc⟩ < 0 := by
  obtain ⟨a, ha', b, hb', c, hc', hS⟩ := h
  obtain rfl : a = 0 := by omega
  obtain rfl : b = 0 := by omega
  obtain rfl : c = 0 := by omega
  simpa only [TriangleInstance.S, triOf, Nat.add_zero] using hS

/-! ## The step of the search -/

/-- The eight triples of halves: 0 stands for the lower half of a range and 1 for the upper
half. -/
def octants : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]

/-- The entries of an octant are 0 or 1. -/
theorem le_one_of_mem_octants {t : ℕ × ℕ × ℕ} (ht : t ∈ octants) :
    t.1 ≤ 1 ∧ t.2.1 ≤ 1 ∧ t.2.2 ≤ 1 := by
  simp only [octants, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- A number below `h` lies in the lower or in the upper half of `[0, h)`. -/
private theorem exists_half {h h' a : ℕ} (ha : a < h) (hle : h' ≤ h) (hhalf : h ≤ 2 * h') :
    ∃ x a', (x = 0 ∨ x = 1) ∧ a' < h' ∧ a = x * (h - h') + a' := by
  by_cases hlow : a < h'
  · exact ⟨0, a, Or.inl rfl, hlow, by simp⟩
  · exact ⟨1, a - (h - h'), Or.inr rfl, by omega, by omega⟩

/-- **The step of the search.**  If the sub-instance of side `h` has a negative triangle and
`h/2 ≤ h' ≤ h`, then so has one of the eight sub-instances of side `h'` made of lower and upper
halves. -/
theorem NegAt.split {n : ℕ} {AB BC AC : List ℤ} {a0 b0 c0 h h' : ℕ}
    (hn : NegAt n AB BC AC a0 b0 c0 h) (hle : h' ≤ h) (hhalf : h ≤ 2 * h') :
    ∃ t ∈ octants, NegAt n AB BC AC (a0 + t.1 * (h - h')) (b0 + t.2.1 * (h - h'))
      (c0 + t.2.2 * (h - h')) h' := by
  obtain ⟨a, ha, b, hb, c, hc, hS⟩ := hn
  obtain ⟨x, a', hx, ha', rfl⟩ := exists_half ha hle hhalf
  obtain ⟨y, b', hy, hb', rfl⟩ := exists_half hb hle hhalf
  obtain ⟨z, c', hz, hc', rfl⟩ := exists_half hc hle hhalf
  refine ⟨(x, y, z), ?_, a', ha', b', hb', c', hc', ?_⟩
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      simp [octants]
  · simpa only [Nat.add_assoc] using hS

/-! ## The chain of side lengths -/

/-- The side lengths after `n`: `⌈n/2⌉`, then `⌈⌈n/2⌉/2⌉`, and so on down to 1.  Empty for `n ≤ 1`.
-/
def halvingChain (n : ℕ) : List ℕ :=
  if 2 ≤ n then (n + 1) / 2 :: halvingChain ((n + 1) / 2) else []
termination_by n
decreasing_by omega

/-- The chain is empty for `n ≤ 1`. -/
theorem halvingChain_of_lt {n : ℕ} (h : n < 2) : halvingChain n = [] := by
  rw [halvingChain, if_neg (by omega)]

/-- The chain starts with `⌈n/2⌉` for `n ≥ 2`. -/
theorem halvingChain_of_le {n : ℕ} (h : 2 ≤ n) :
    halvingChain n = (n + 1) / 2 :: halvingChain ((n + 1) / 2) := by
  rw [halvingChain, if_pos h]

/-- Every side length of the chain is at least 1 and smaller than `n`. -/
theorem bounds_of_mem_halvingChain {n h : ℕ} (hh : h ∈ halvingChain n) : 1 ≤ h ∧ h < n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : 2 ≤ n
    · rw [halvingChain_of_le hn, List.mem_cons] at hh
      rcases hh with rfl | hh
      · omega
      · have := ih _ (by omega) hh
        omega
    · rw [halvingChain_of_lt (by omega)] at hh
      exact absurd hh List.not_mem_nil

/-- The side lengths of the chain add up to at most `2n` (to at most `2n - 2`, for `n ≥ 1`). -/
theorem sum_halvingChain_le (n : ℕ) : (halvingChain n).sum ≤ 2 * n := by
  suffices h : ∀ n, 1 ≤ n → (halvingChain n).sum + 2 ≤ 2 * n by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [halvingChain_of_lt]
    · exact (Nat.le_add_right _ 2).trans (h n hn)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1
    by_cases hn : 2 ≤ n
    · -- With `m = ⌈n/2⌉` the sum is `m` plus at most `2m - 2`, and `3m ≤ 2n` for `n ≥ 2`.
      have hrest := ih ((n + 1) / 2) (by omega) (by omega)
      rw [halvingChain_of_le hn, List.sum_cons]
      omega
    · rw [halvingChain_of_lt (by omega), List.sum_nil]
      omega

end ThreeSumApsp.Spec

end
end

section

/-!
# The claim [VW13, Theorem 3.3] in the light language

The arithmetic that turns the time function of the host (`ntTime`, `isHost_nt`) into the bound
C · T(s, 6U) · log U of the claim. The host's own work, O(n² log U), is at most the time of the
solver, because a good time is at least n².
-/

public section

namespace Light.Sec3

open ThreeSumApsp

/-- The number of levels is O(log U). -/
theorem ntLevels_le {U : ℕ} (hU : 1 ≤ U) {u : ℝ} (hu : (U : ℝ) ≤ u) :
    (ntLevels U : ℝ) ≤ 10 * logU u := by
  have hshift : Nat.log 2 (6 * U) ≤ Nat.log 2 U + 3 := by
    calc Nat.log 2 (6 * U) ≤ Nat.log 2 (U * 2 * 2 * 2) := Nat.log_mono_right (by omega)
      _ = Nat.log 2 U + 3 := by
        rw [Nat.log_mul_base (by norm_num) (by omega), Nat.log_mul_base (by norm_num) (by omega),
          Nat.log_mul_base (by norm_num) (by omega)]
  have hfloor : (Nat.log 2 U : ℝ) ≤ Real.logb (2 : ℕ) U := Real.natLog_le_logb U 2
  have hU' : (1 : ℝ) ≤ U := by exact_mod_cast hU
  have hmono : Real.log U ≤ logU u :=
    (Real.log_le_log (by linarith) hu).trans (log_le_logU (by linarith))
  have hhalf := Real.one_half_lt_log_two
  have hbase : Real.logb (2 : ℕ) U ≤ 2 * Real.log U := by
    have hlog0 : 0 ≤ Real.log U := Real.log_nonneg hU'
    rw [Real.logb, Nat.cast_ofNat, div_le_iff₀ (by linarith)]
    nlinarith
  have htwo := log_two_le_logU u
  have hlevels : (ntLevels U : ℝ) ≤ (Nat.log 2 U : ℝ) + 4 := by
    unfold ntLevels
    exact_mod_cast (by omega : Nat.log 2 (6 * U) + 1 ≤ Nat.log 2 U + 4)
  -- `log₂ U + 4 ≤ 2 log U + 8 log 2 ≤ 10 log u`
  linarith

/-- [VW13, Theorem 3.3] for programs of the light language: Negative Triangle from Exact Triangle,
with c = 6. -/
theorem claim_VW13_Theorem_3_3 : Claim.VW13_Theorem_3_3 lightModel := by
  refine ⟨6, 4880, by norm_num, by norm_num, fun T hT hs =>
    isHost_nt.solvedIn hs fun Tn hTn n U u hn hU hu => ?_⟩
  have hτ : (Tn n (6 * U) : ℝ) ≤ T n (6 * u) :=
    hTn n (6 * U) (6 * u) hn (by omega) (by push_cast; linarith)
  have hg := hT.1 n (6 * u) hn
  have hl := logU_pos (6 * u)
  have hlu := logU_pos u
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hN : (n : ℝ) ^ 2 ≤ T n (6 * u) := by nlinarith
  have hL := ntLevels_le hU hu
  have hL1 : (1 : ℝ) ≤ ntLevels U := by
    unfold ntLevels
    exact_mod_cast Nat.le_add_left 1 _
  generalize T n (6 * u) = τ at *
  unfold ntTime
  push_cast
  generalize (ntLevels U : ℝ) = L at *
  generalize (Tn n (6 * U) : ℝ) = t at *
  have hτ0 : 0 ≤ τ := by linarith
  have hround : 154 * ((n : ℝ) * n) + 92 + 2 * t ≤ 248 * τ := by nlinarith
  calc 120 * ((n : ℝ) * n) + 120 + L * (154 * ((n : ℝ) * n) + 92 + 2 * t)
      ≤ 240 * τ + L * (248 * τ) := by
        have := mul_le_mul_of_nonneg_left hround (by linarith : (0 : ℝ) ≤ L)
        nlinarith
    _ ≤ 488 * (L * τ) := by nlinarith
    _ ≤ 488 * (10 * logU u * τ) := by
        have := mul_le_mul_of_nonneg_right hL hτ0
        linarith
    _ = 4880 * (τ * logU u) := by ring

end Light.Sec3

end
end

section

/-!
# The running time of brute force (the proof of Theorem 19)

The `100 n³ + 100` steps of brute are within the form `C n³ (1 + log u)` in which the running times
for Exact Triangle with weights of absolute value at most `u` are stated (`claim_bruteForce`).
-/

public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

/-- "Smaller instances are solved by brute force" (proof of Theorem 19): Exact Triangle is
solved in time `C n³ (1 + log u)`, where `u` bounds the absolute values of the weights.  The factor
`1 + log u` is not needed here; it belongs to the form of the running times for this problem. -/
theorem claim_bruteForce : Claim.BruteForce lightModel := by
  refine ⟨200, [bruteBody 1, scanBody], 0, fun n _ => tBrute n, bruteNeed, ⟨2, 1, fun n U => ?_⟩,
    brute_solves, fun n U u hn _ _ => ?_⟩
  · have hbound : polyBound 2 1 [n, U] = 4 * ((n + 1) * (U + 1)) := by simp [polyBound]
    have hU : U + 1 ≤ (n + 1) * (U + 1) := Nat.le_mul_of_pos_left _ (by omega)
    rw [hbound]
    simp only [bruteNeed]
    exact ⟨by omega, by omega, by omega⟩
  · have hlog : 0 ≤ logU u := Real.log_nonneg (le_trans (by norm_num) (le_max_right u 2))
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hn)
    calc ((tBrute n : ℕ) : ℝ) = 100 * (n : ℝ) ^ 3 + 100 := by rw [tBrute]; push_cast; rfl
      _ ≤ 200 * ((n : ℝ) ^ 3 * 1) := by linarith
      _ ≤ 200 * ((n : ℝ) ^ 3 * (1 + logU u)) := by gcongr; linarith

end Light.Sec3

end
end
