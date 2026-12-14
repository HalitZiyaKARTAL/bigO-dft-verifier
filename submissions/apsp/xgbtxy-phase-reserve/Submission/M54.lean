module

public import Submission.M34
public import Submission.M42
public import Submission.M43
public import Submission.M45
public import Submission.M50
public import Submission.M51
public import Submission.M55
public import Submission.M57

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
Parameter and numerical refinements (c) 2026 Joshua Wharton, QFEX.
Author of modifications: Joshua Wharton <joshua@qfex.com>
-/

section

/-!
# From running-time claims to programs: Theorem 5, Corollaries 15 and 16, Theorem 19

Let `M` be a reading of "is solved by a deterministic algorithm in time T".  If the running times of
`M` for a problem are realized on the word RAM (`RealizedWithin`), a claim about `M` with the bound
of an item of the paper gives that item as a statement about programs.  Each theorem asks only for
the problems that its item mentions.  The work is done by `exists_solves`, `exists_solves_pair` and
`solvedAt_of_realized`; what is left here is that the paper's bound is at least 1 on its domain
(`one_le_thinBound`, `add_one_le_splitBound`, `one_le_wantedBound`).
-/

@[expose] public section

open ThreeSumApsp.WordRam
open EndStatement (Instr)

namespace ThreeSumApsp.FromClaims

variable (M : DetTimeModel)

/-- **Theorem 5**, about programs, from the claim about `M`. -/
theorem Theorem5.of_claim
    (hR : ∀ T, M.thinProduct T → RealizedWithin (thinProduct []) (fun x => x.N) (fun x => x.U)
      (fun x => 1 ≤ x.D) fun x => T x.N x.D x.W.length x.U)
    (h : Claim.Theorem_5 M) : Items.Theorem_5 := by
  intro c
  obtain ⟨C, T, hT, hb⟩ := h (c : ℝ)
  refine exists_solves (hR T hT) c (C := C) ?_ ?_ ?_
  · rintro x ⟨-, h4, h18, -, hU⟩
    exact ⟨by omega, le_trans (Nat.one_le_pow _ _ (by omega)) h18, hU⟩
  · rintro x ⟨hk, h4, h18, hw, hU⟩
    exact hb x.N x.D x.W.length x.U hk h4 h18 hw (by rw [hU]; exact (cast_pow_eq _ _).le)
  · rintro x ⟨-, h4, h18, -, -⟩
    exact one_le_thinBound h4 h18

/-- The running times of `M` for the two lopsided triangle problems are realized on the word RAM, on
the instances with entries 0 and 1 and `D ≥ 1`. -/
structure LopRealized : Prop where
  /-- #Lop-AE-SparseTri. -/
  count : ∀ T, M.lopCount T → RealizedWithin lopCount (fun x => x.N) (fun x => x.U)
    (fun x => x.ZeroOne ∧ 1 ≤ x.D) fun x => T x.N x.D x.W.length
  /-- Lop-AE-SparseTri. -/
  detect : ∀ T, M.lopDetect T → RealizedWithin lopDetect (fun x => x.N) (fun x => x.U)
    (fun x => x.ZeroOne ∧ 1 ≤ x.D) fun x => T x.N x.D x.W.length

/-- The two lopsided triangle problems at once.  The entries are 0 and 1, so the magnitude is
`U = 1 = n^0`.  If the running times `Tc` and `Td` are both at most `C X`, where `X ≥ 1`, on the
instances in `dom`, then two programs solve these instances in `O(X)` steps. -/
private theorem exists_solves_lop (hR : LopRealized M) {Tc Td : ℕ → ℕ → ℕ → ℝ}
    (hTc : M.lopCount Tc) (hTd : M.lopDetect Td) {dom : ThinInstance → Prop}
    {X : ThinInstance → ℝ} {C : ℝ}
    (hdom : ∀ x, dom x → x.ZeroOne ∧ x.U = 1 ∧ 1 ≤ x.D ∧ x.D ^ 18 ≤ x.N)
    (hT : ∀ x, dom x → Tc x.N x.D x.W.length ≤ C * X x ∧ Td x.N x.D x.W.length ≤ C * X x)
    (hX : ∀ x, dom x → 1 ≤ X x) :
    ∃ (Pc Pd : List Instr) (b : ℕ) (K : ℝ),
      Solves lopCount Pc b dom (fun x => K * X x) ∧ Solves lopDetect Pd b dom fun x => K * X x := by
  have hdom' : ∀ x : ThinInstance, dom x → (x.ZeroOne ∧ 1 ≤ x.D) ∧ 1 ≤ x.N ∧ x.U = x.N ^ 0 := by
    intro x hx
    obtain ⟨hzero, hU, h1, h18⟩ := hdom x hx
    exact ⟨⟨hzero, h1⟩, le_trans (Nat.one_le_pow _ _ h1) h18, hU.trans (pow_zero _).symm⟩
  exact exists_solves_pair
    (exists_solves_nonneg (hR.count Tc hTc) 0 (C := C) hdom' (fun x hx => (hT x hx).1) hX)
    (exists_solves_nonneg (hR.detect Td hTd) 0 (C := C) hdom' (fun x hx => (hT x hx).2) hX) hX hX

/-- **Corollary 15**, about programs, from the claim about `M`. -/
theorem Corollary15.of_claim (hR : LopRealized M) (h : Claim.Corollary_15_general M) :
    Items.Corollary_15 := by
  obtain ⟨C, Tc, Td, -, hTc, hTd, hb⟩ := h
  refine exists_solves_lop M hR hTc hTd (C := C) ?_ ?_ ?_
  · rintro x ⟨hzero, hU, -, h4, h18⟩
    exact ⟨hzero, hU, by omega, h18⟩
  · rintro x ⟨-, -, hpow, h4, h18⟩
    exact hb x.N x.D x.W.length hpow h4 h18
  · rintro x ⟨-, -, -, h4, h18⟩
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (add_one_le_splitBound _ h4 h18)

/-- **Corollary 16**, about programs, from the claim about `M`. -/
theorem Corollary16.of_claim (hR : LopRealized M) (h : Claim.Corollary_16 M) :
    Items.Corollary_16 := by
  obtain ⟨C, Tc, Td, -, hTc, hTd, hb⟩ := h
  refine exists_solves_lop M hR hTc hTd (C := C) (fun _ hx => hx) ?_ ?_
  · rintro x ⟨-, -, h1, h18⟩
    exact hb x.N x.D x.W.length h1 h18
  · rintro x ⟨-, -, h1, h18⟩
    exact one_le_wantedBound h1 h18 _

/-- **Theorem 19**, about programs, from the two claims about `M`. -/
theorem Theorem19.of_claim
    (hR : ∀ T, M.exactTriangle T → Realized EndStatement.ExactTriangle T)
    (hfirst : Claim.Theorem_19_first M) (hsecond : Claim.Theorem_19_second M) :
    Items.Theorem_19 := by
  have hempty : ∀ x : EndStatement.ExactTriangle.Instance 0,
    EndStatement.ExactTriangle.input x = [] :=
    fun _ => rfl
  refine ⟨solvedInTime_of_one_le hempty fun κ hκ => ?_,
    solvedInTime_of_one_le hempty fun κ hκ => ?_,
    solvedInTime_of_one_le hempty fun κ hκ => ?_⟩
  · obtain ⟨C, T, hT, hb⟩ := hfirst κ (by exact_mod_cast hκ)
    exact solvedAt_of_realized T κ (hR T hT) hb
  · obtain ⟨C, T, hT, hb, -⟩ := hsecond κ (by exact_mod_cast hκ)
    exact solvedAt_of_realized T κ (hR T hT) (C := C) (by simpa only [pow_one] using hb)
  · obtain ⟨-, T, hT, -, C, hb⟩ := hsecond κ (by exact_mod_cast hκ)
    exact solvedAt_of_realized T κ (hR T hT) (C := C)
      (by simpa only [pow_zero, mul_one] using hb)

end ThreeSumApsp.FromClaims

end
end

section

/-!
# Corollaries 15 and 16 on the word RAM

The route, as in the paper.  The number of triangles through a query pair is an entry of the product
of the two biadjacency matrices, and detection follows from counting.  So Theorem 5 gives the first
case of Corollary 15; splitting the query pairs into pieces gives the general case; and the offline
form of Corollary 26 gives Corollary 16.  These are claims about programs of the light language
(`claim_corollary_15_first`, `claim_corollary_15`, `claim_corollary_16`).  The outermost procedures
for the input layout and the compiler (`Light.Sec3.realized_lopCount`,
`Light.Sec3.realized_lopDetect`, together `lopRealized`) carry them to the word RAM.
-/

public section

open ThreeSumApsp ThreeSumApsp.WordRam

namespace Light.Sec3

/-- Corollary 15, the case of at most `n²/√D` query pairs, for programs of the light language. -/
theorem claim_corollary_15_first : Claim.Corollary_15_first lightModel :=
  Corollary15.first_of_theorem_5 _ Sec2.claim_theorem_5
    claim_lopCountFromThinProduct claim_lopDetectFromCount

/-- Corollary 15, the general case, for programs of the light language. -/
theorem claim_corollary_15 : Claim.Corollary_15_general lightModel :=
  Corollary15.general_of_theorem_5 _ Sec2.claim_theorem_5
    claim_lopCountFromThinProduct claim_lopSplit claim_lopDetectFromCount

/-- Corollary 16 for programs of the light language. -/
theorem claim_corollary_16 : Claim.Corollary_16 lightModel :=
  Corollary16.of_corollary_26 _ Sec4.claim_corollary_26_wanted
    claim_lopCountFromThinProduct claim_lopDetectFromCount

/-- The outermost procedures and the compiler carry the running times of both problems to the word
RAM. -/
theorem lopRealized : FromClaims.LopRealized lightModel :=
  ⟨realized_lopCount, realized_lopDetect⟩

end Light.Sec3

namespace ThreeSumApsp

/-- **Corollary 15**, on the word RAM. -/
theorem wordRam_corollary_15 : Items.Corollary_15 :=
  FromClaims.Corollary15.of_claim _ Light.Sec3.lopRealized Light.Sec3.claim_corollary_15

/-- **Corollary 16**, on the word RAM. -/
theorem wordRam_corollary_16 : Items.Corollary_16 :=
  FromClaims.Corollary16.of_claim _ Light.Sec3.lopRealized Light.Sec3.claim_corollary_16

end ThreeSumApsp

end
end

section

/-!
# All-edges Exact Triangle in time `n^{3−0.00175}`, for all sizes

Theorem 19 with Corollary 16 for the all-edges host, and brute force below a threshold:
`claim_aeUniform : Claim.ExactTriangleUniform aeModel 0.00175 1`.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.Spec

variable {lim : Limits} {d : ℕ}

/-- chooseAE(n, U, ab, bc, ac, out, fr): calls p₁ if n < n₀, and p₂ if not. -/
def aeBySizeBody (n₀ p₁ p₂ : ℕ) : Stmt :=
  .ite (v 0 <' k n₀) (.call p₁ [v 0, v 1, v 2, v 3, v 4, v 5, v 6] 0)
    (.call p₂ [v 0, v 1, v 2, v 3, v 4, v 5, v 6] 0)

theorem aeBySize_spec {P₀ R : Program} {n₀ p₁ p₂ : ℕ} {T₁ T₂ : ℕ → ℕ → ℕ} {r₁ r₂ : ℕ → ℕ → Need}
    (h₁ : Solves aeTask P₀ p₁ T₁ r₁) (h₂ : Solves aeTask P₀ p₂ T₂ r₂) {x : AEInst} {μ : ℕ → ℤ}
    {fr : ℕ} (hpre : x.Pre μ fr) (hok : (bySizeNeed n₀ r₁ r₂ x.n x.U).Ok lim fr d) :
    Ends lim (P₀ ++ R) d (aeBySizeBody n₀ p₁ p₂) ⟨frame (aeTask.args x ++ [(fr : ℤ)]), μ⟩
      (bySizeTime n₀ T₁ T₂ x.n x.U + 2) fun σ' => aeTask.Post x μ fr (σ'.loc 0) σ'.mem := by
  have hword : ((n₀ + (r₁ x.n x.U).word + (r₂ x.n x.U).word : ℕ) : ℤ) ≤ lim.word := hok.word
  have hdep : d + (1 + (r₁ x.n x.U).depth + (r₂ x.n x.U).depth) ≤ lim.depth := hok.depth
  have hok₁ : (r₁ x.n x.U).Ok lim fr (d + 1) := hok.mono (by simp only [bySizeNeed]; omega)
    (by simp only [bySizeNeed]; omega) (by simp only [bySizeNeed]; omega)
  have hok₂ : (r₂ x.n x.U).Ok lim fr (d + 1) := hok.mono (by simp only [bySizeNeed]; omega)
    (by simp only [bySizeNeed]; omega) (by simp only [bySizeNeed]; omega)
  have hm₁ : Meets lim (P₀ ++ R) p₁ (d + 1) [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr] μ (T₁ x.n x.U)
      (aeTask.Post x μ fr) := h₁.meets R x fr hpre hok₁
  have hm₂ : Meets lim (P₀ ++ R) p₂ (d + 1) [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr] μ
      (T₂ x.n x.U) (aeTask.Post x μ fr) := h₂.meets R x fr hpre hok₂
  change Ends lim (P₀ ++ R) d (aeBySizeBody n₀ p₁ p₂)
    ⟨frame [x.n, x.U, x.ab, x.bc, x.ac, x.out, fr], μ⟩ _ _
  unfold bySizeTime
  refine Ends.iteLast (fun hc => ?_) (fun hc => ?_)
  · rw [if_pos (show x.n < n₀ by simp at hc; omega)]
    exact Ends.callTo hm₁ fun _ _ h => h
  · rw [if_neg (show ¬ x.n < n₀ by simp at hc; omega)]
    exact Ends.callTo hm₂ fun _ _ h => h

/-- **Two algorithms for all-edges Exact Triangle, chosen by the size of the instance.** -/
theorem closure_aeChooseBySize : Closure.ChooseBySize aeModel := by
  refine fun n₀ => ⟨14, fun T₁ T₂ hT₁ hT₂ => ?_⟩
  obtain ⟨Q₁, p₁, Tn₁, r₁, hr₁, hs₁, ht₁⟩ := hT₁
  obtain ⟨Q₂, p₂, Tn₂, r₂, hr₂, hs₂, ht₂⟩ := hT₂
  have g₁ : Solves aeTask (Program.behind Q₁ Q₂) p₁ Tn₁ r₁ := hs₁.append _
  have g₂ : Solves aeTask (Program.behind Q₁ Q₂) (p₂ + Q₁.length) Tn₂ r₂ :=
    ChooseHost.solves_behind hs₂ Q₁
  refine ⟨Program.behind Q₁ Q₂ ++ [aeBySizeBody n₀ p₁ (p₂ + Q₁.length)],
    (Program.behind Q₁ Q₂).length, fun n U => bySizeTime n₀ Tn₁ Tn₂ n U + 2,
    bySizeNeed n₀ r₁ r₂, ChooseHost.polyNeed_bySize n₀ hr₁ hr₂, ?_, fun n U u hn hU hu => ?_⟩
  · refine ⟨aeBySizeBody n₀ p₁ (p₂ + Q₁.length), by simp, fun R lim d x μ fr hpre hok => ?_⟩
    rw [List.append_assoc]
    exact aeBySize_spec g₁ g₂ hpre hok
  · simp only [bySizeTime]
    push_cast
    split_ifs
    · linarith [ht₁ n U u hn hU hu]
    · linarith [ht₂ n U u hn hU hu]

/-- A larger time. -/
theorem closure_aeMono : Closure.MonoExactTriangle aeModel :=
  fun _ _ hle hT => SolvedIn.mono hT hle

/-- Theorem 19 by Corollary 26, for the all-edges host. -/
theorem claim_ae_theorem_19 : Claim.Theorem_19_explicit aeModel 0.00175 1 :=
  Theorem19.explicit_of_theorem_17_corollary_16 _ claim_ae_theorem_17₂₆ claim_corollary_16

/-- **All-edges Exact Triangle in time `K s^{3−0.00175} (log s + 1) (1 + log u)²`.** -/
theorem claim_aeUniform : Claim.ExactTriangleUniform aeModel 0.00175 1 :=
  exactTriangleUniform_of_explicit _ 1 (by norm_num) (by norm_num) claim_ae_theorem_19
    claim_aeBruteForce closure_aeChooseBySize closure_aeMono

end Light.Sec3

end
end

section

/-!
# Theorem 19 on the word RAM

The route, as in the paper.  Theorem 17 reduces Exact Triangle to instances of the lopsided triangle
problem.  With the parameters `D` and `g` of Section 3.3 and Corollary 15 for the instances the
total is `O(n^{3−1/648} log² n)` (`claim_theorem_19_usingTheorem5`); with Corollary 16 it is
`O(n^{3−ε'} log n)`, `ε' = 0.00175` (`claim_theorem_19_usingCorollary26`).  Both are claims about
programs of the light language that keep the dependence on `κ`.  The outermost procedure for the
input layout and the compiler (`Light.Sec3.realized_exactTriangle`) carry them to the word RAM.
The third bound of the theorem, `O(n^{3−ε_T})`, follows from the second, so it rests on Corollary 16
and not on Corollary 15.

Section 3.4 needs the two bounds for all numbers of vertices and all bounds on the weights:
`claim_exactTriangleUniform_usingTheorem5`, `claim_exactTriangleUniform_usingCorollary26`.  They
combine the program with brute force below a threshold, as in the proof ("smaller instances are
solved by brute force").
-/

public section

open ThreeSumApsp ThreeSumApsp.WordRam

namespace Light.Sec3

/-- Theorem 19, the bound using Theorem 5, for programs of the light language. -/
theorem claim_theorem_19_usingTheorem5 : Claim.Theorem_19_explicit lightModel (1 / 648) 2 :=
  Theorem19.explicit_of_theorem_17_corollary_15 _ claim_theorem_17₅ claim_corollary_15_first

/-- Theorem 19, the bound using Corollary 26, for programs of the light language. -/
theorem claim_theorem_19_usingCorollary26 : Claim.Theorem_19_explicit lightModel 0.00175 1 :=
  Theorem19.explicit_of_theorem_17_corollary_16 _ claim_theorem_17₂₆ claim_corollary_16

/-- A program that solves Exact Triangle in time `T` solves it in every larger time. -/
private theorem closure_monoExactTriangle : Closure.MonoExactTriangle lightModel :=
  fun _ _ hle hT => SolvedIn.mono hT hle

/-- The bound using Theorem 5, for all numbers of vertices and all bounds on the weights. -/
theorem claim_exactTriangleUniform_usingTheorem5 :
    Claim.ExactTriangleUniform lightModel (1 / 648) 2 :=
  exactTriangleUniform_of_explicit _ 2 (by norm_num) (by norm_num) claim_theorem_19_usingTheorem5
    claim_bruteForce closure_chooseBySize closure_monoExactTriangle

/-- The bound using Corollary 26, for all numbers of vertices and all bounds on the weights. -/
theorem claim_exactTriangleUniform_usingCorollary26 :
    Claim.ExactTriangleUniform lightModel 0.00175 1 :=
  exactTriangleUniform_of_explicit _ 1 (by norm_num) (by norm_num) claim_theorem_19_usingCorollary26
    claim_bruteForce closure_chooseBySize closure_monoExactTriangle

end Light.Sec3

namespace ThreeSumApsp

/-- **Theorem 19**, on the word RAM. -/
theorem wordRam_theorem_19 : Items.Theorem_19 :=
  FromClaims.Theorem19.of_claim Light.lightModel Light.Sec3.realized_exactTriangle
    (Theorem19.first_of_explicit _ Light.Sec3.claim_theorem_19_usingTheorem5)
    (Theorem19.second_of_explicit _ Light.Sec3.claim_theorem_19_usingCorollary26)

/-- The third bound of the theorem, `O(n^{3−ε_T})`. -/
theorem WordRam.Items.Theorem_19.rounded (h : Items.Theorem_19) :
    SolvedInTime EndStatement.ExactTriangle (3 - 0.0017) 0 :=
  h.2.2

end ThreeSumApsp

end
end

section

/-!
# The (min,+)-product: from a solver of the task to a program for the layout of the end statement

The (min,+)-product (Theorem 22).  `realized_minPlusProduct`: if the task `mpTask` is
solved in time T, then `EndStatement.MinPlusProduct` is solved on the word RAM within a constant
times T.

The input is n in cell 0, the first matrix from cell 1 and the second from cell 1 + n².  The product
goes to the n² cells from 1 + 2n², and the free pointer is 1 + 3n² (`minPlusInst`).  The input meets
the task's precondition (`pre_minPlusProduct`).  A solver leaves the list `minPlusList` in the
output cells, and each of its entries is a minimum as `EndStatement.MinPlusProduct` asks for: it is
attained, and it is a lower bound (`post_minPlusProduct`).
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.WordRam ThreeSumApsp.Spec

/-- The input: the size and the two matrices, row by row. -/
theorem input_minPlusProduct (x : Bounded EndStatement.MinPlusProduct) :
    (ofEnd EndStatement.MinPlusProduct).input x =
      (x.n : ℤ) :: (rowMajor x.x.1 ++ rowMajor x.x.2) := by
  simp only [EndStatement.MinPlusProduct, rowByRow_eq]

/-- The input takes 1 + 2n² cells. -/
theorem length_input_minPlusProduct (x : Bounded EndStatement.MinPlusProduct) :
    ((ofEnd EndStatement.MinPlusProduct).input x).length = 1 + 2 * (x.n * x.n) := by
  rw [input_minPlusProduct, List.length_cons, List.length_append, length_rowMajor,
    length_rowMajor]
  omega

/-- The entries of the two matrices are within the bound. -/
theorem abs_le_of_mem_minPlusProduct (x : Bounded EndStatement.MinPlusProduct) {a : ℤ}
    (ha : a ∈ rowMajor x.x.1 ++ rowMajor x.x.2) : |a| ≤ (x.U : ℤ) :=
  Bounded.abs_le (by simpa only [EndStatement.MinPlusProduct, rowByRow_eq] using ha)

/-- The instance of the task: where the two matrices and the product stand. -/
def minPlusInst (x : Bounded EndStatement.MinPlusProduct) : mpTask.Inst :=
  ⟨x.n, x.U, 1, 1 + x.n * x.n, 1 + 2 * (x.n * x.n), rowMajor x.x.1, rowMajor x.x.2⟩

/-- The input of the end statement meets the precondition of the task. -/
theorem pre_minPlusProduct (x : Bounded EndStatement.MinPlusProduct) (hn : 1 ≤ x.n)
    (hU : 1 ≤ x.U) :
    mpTask.Pre (minPlusInst x) (memOf ((ofEnd EndStatement.MinPlusProduct).input x))
      (1 + 3 * (x.n * x.n)) := by
  have hA : (rowMajor x.x.1).length = x.n * x.n := length_rowMajor _
  rw [input_minPlusProduct]
  exact
  { n_pos := hn
    U_pos := hU
    lenA := hA
    lenB := length_rowMajor _
    segA := seg_first _ _ _
    segB := by
      have := seg_second (x.n : ℤ) (rowMajor x.x.1) (rowMajor x.x.2)
      rwa [hA] at this
    leA := fun a (ha : a ∈ rowMajor x.x.1) => abs_le_of_mem_minPlusProduct x (by simp [ha])
    leB := fun a (ha : a ∈ rowMajor x.x.2) => abs_le_of_mem_minPlusProduct x (by simp [ha])
    belowA := by simp only [minPlusInst]; omega
    belowB := by simp only [minPlusInst]; omega
    belowC := by simp only [minPlusInst]; omega
    apartA := Or.inl (by simp only [minPlusInst]; omega)
    apartB := Or.inl (by simp only [minPlusInst]; omega) }

/-- What the task leaves in the output cells is the (min,+)-product as the end statement asks for
it. -/
theorem post_minPlusProduct (x : Bounded EndStatement.MinPlusProduct) (r : ℤ) (μ' : ℕ → ℤ)
    (hn : 1 ≤ x.n)
    (h : mpTask.Post (minPlusInst x) (memOf ((ofEnd EndStatement.MinPlusProduct).input x))
      (1 + 3 * (x.n * x.n)) r μ') :
    (ofEnd EndStatement.MinPlusProduct).IsAnswer x (verdictOf false 1) fun i =>
      μ' (((ofEnd EndStatement.MinPlusProduct).input x).length + i) := by
  have hseg : Seg μ' (1 + 2 * (x.n * x.n)) (minPlusList x.n (rowMajor x.x.1) (rowMajor x.x.2)) :=
    h.1
  refine ⟨by simp [verdictOf, EndStatement.MinPlusProduct], fun i j => ?_⟩
  -- the output cell of the pair (i, j) holds the entry of the list
  have hcell : μ' (((ofEnd EndStatement.MinPlusProduct).input x).length +
      ((i : ℕ) * x.n + (j : ℕ))) = minPlusEntry x.n (rowMajor x.x.1) (rowMajor x.x.2) i j := by
    rw [length_input_minPlusProduct,
      hseg.getD (by rw [length_minPlusList]; exact Nat.mul_add_lt_mul i.isLt j.isLt) 0]
    exact entry_minPlusList _ _ i.isLt j.isLt
  obtain ⟨l, hl, hmin⟩ := exists_minPlusEntry_eq hn (rowMajor x.x.1) (rowMajor x.x.2) i j
  refine ⟨⟨⟨l, hl⟩, hcell.trans ?_⟩, fun l' => hcell.le.trans ?_⟩
  · -- the entry is attained
    rw [hmin, entry, entry, getD_rowMajor x.x.1 i ⟨l, hl⟩, getD_rowMajor x.x.2 ⟨l, hl⟩ j]
  · -- the entry is a lower bound
    have := minPlusEntry_le x.n (rowMajor x.x.1) (rowMajor x.x.2) i j l'.isLt
    rwa [entry, entry, getD_rowMajor x.x.1 i l', getD_rowMajor x.x.2 l' j] at this

/-- What connects the (min,+)-product in the layout of the end statement with the task.  The program
always accepts: the answer is in the output cells. -/
def wrapMinPlus : Wrap EndStatement.MinPlusProduct mpTask false where
  args := [v 1, v 2, k 1, k 1 +' v 3, k 1 +' k 2 *' v 3, k 1 +' k 3 *' v 3]
  inst := minPlusInst
  fr x := 1 + 3 * (x.n * x.n)
  size_eq _ := rfl
  bound_eq _ := rfl
  fr_pos x := by omega
  fr_le x := by omega
  vals x σ hn hU hnn := by simp [mpTask, minPlusInst, hn, hU, hnn]
  safe x lim σ _ _ hnn hw := safe_fourAddresses (by omega) hnn hw
  zero x hn _ := ⟨⟨fun _ => trivial, fun _ => rfl⟩, fun i => absurd i.isLt (by omega)⟩
  pre := pre_minPlusProduct
  post := post_minPlusProduct

/-- **The (min,+)-product**: if the task is solved in time T, then the product is computed on the
word RAM within a constant times T. -/
theorem realized_minPlusProduct (T : ℕ → ℝ → ℝ) (h : SolvedIn mpTask T) :
    Realized EndStatement.MinPlusProduct T :=
  wrapMinPlus.realized h

end Light.Sec3

end
end

section

/-!
# Theorem 22 on the word RAM

"Plug Theorem 19 into Theorem 21."  Each bound has three ingredients.

1. The paper's deduction between running times, proved for every reading `M` of the sentence "is
   solved by a deterministic algorithm in time T" (lemmas such as `threeSum_of_uniform_theorem_21a`;
   nothing is assumed about `M`).
2. The reading `lightModel`, in which the sentence means that a program of the light language solves
   the task within T steps.  For this reading the reductions that Theorem 21 cites are theorems,
   because they are written as programs that call an arbitrary solver (`Sec3.claim_…`); so
   Theorem 21 holds for it: `claim_theorem_21a` for 3SUM, `claim_theorem_21b_minPlus` and
   `claim_theorem_21b_apsp` for the (min,+)-product and APSP.
3. The way to the machine: a solver of a task, with one more procedure for the input layout,
   compiled, is a program of the word RAM that takes a constant times as many steps
   (`Sec3.realized_threeSum`, `realized_minPlusProduct`, `realized_apsp`).

From a bound `O(s^{3−δ} (log s)^e)` for Exact Triangle this gives

* 3SUM in `O(n^a)` time for every `a > 2 − δ/2` (`threeSum_of_uniform`);
* the (min,+)-product and APSP in `O(n^{3−δ/3} (log n)^{O(1)})` time (`minPlus_polylog_of_uniform`,
  `apsp_polylog_of_uniform`), and so in `O(n^a)` time for every `a > 3 − δ/3`
  (`SolvedInPolylogTime.solvedInTime`).

The theorem is the case `δ = 1/648` (using Theorem 5) and the case `δ = ε' = 0.00175` (using
Corollary 26).  For 3SUM the programs lose polylogarithmic factors only
(`Theorem22.threeSum_polylog`); the printed form with `n^{o(1)}` follows
(`SolvedInPolylogTime.solvedInLittleOTime`).
-/

public section

open ThreeSumApsp ThreeSumApsp.WordRam

namespace Light.Sec3

/-! ## Theorem 21 for programs of the light language -/

/-- Theorem 21(a): 3SUM from Exact Triangle, through Convolution-3SUM. -/
theorem claim_theorem_21a : Claim.Theorem_21a lightModel :=
  Theorem21a.of_CH20_VW13 _ ChanHe.claim_CH20_Theorem_5_1
    claim_VW13_Theorem_4_3

/-- Theorem 21(b): the (min,+)-product from Exact Triangle, through Negative Triangle. -/
theorem claim_theorem_21b_minPlus : Claim.Theorem_21b_minPlus lightModel :=
  Theorem21b.minPlus_of_VW13_VW18 _ claim_VW13_Theorem_3_3
    claim_VW18_Theorem_4_2

/-- Theorem 21(b): APSP from Exact Triangle, through the (min,+)-product. -/
theorem claim_theorem_21b_apsp : Claim.Theorem_21b_apsp lightModel :=
  Theorem21b.apsp_of_minPlus _ claim_theorem_21b_minPlus claim_apspFromMinPlus

/-! ## A bound for Exact Triangle, plugged into Theorem 21 -/

/-- 3SUM in `O(n^a)` time for every `a > 2 − δ/2`. -/
theorem threeSum_of_uniform {δ : ℝ} {e : ℕ} (hδ : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform lightModel δ e) {a : ℝ} (ha : 2 - δ / 2 < a) :
    SolvedInTime EndStatement.ThreeSum a 0 :=
  FromClaims.solvedInTime_of_claim realized_threeSum
    ((threeSum_of_uniform_theorem_21a _ e hδ hu claim_theorem_21a).mono
      fun _ hf => hf.upperBigOPow ha)

/-- The (min,+)-product in `O(n^{3−δ/3} (log n)^{O(1)})` time. -/
theorem minPlus_polylog_of_uniform {δ : ℝ} {e : ℕ} (hδ : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform lightModel δ e) :
    SolvedInPolylogTime EndStatement.MinPlusProduct (3 - δ / 3) :=
  FromClaims.solvedInPolylogTime_of_claim realized_minPlusProduct
    (minPlus_of_uniform_theorem_21b _ e hδ hu claim_theorem_21b_minPlus)

/-- APSP in `O(n^{3−δ/3} (log n)^{O(1)})` time. -/
theorem apsp_polylog_of_uniform {δ : ℝ} {e : ℕ} (hδ : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform lightModel δ e) :
    SolvedInPolylogTime EndStatement.APSP (3 - δ / 3) :=
  FromClaims.solvedInPolylogTime_of_claim realized_apsp
    (apsp_of_uniform_theorem_21b _ e hδ hu claim_theorem_21b_apsp)

end Light.Sec3

namespace ThreeSumApsp

/-- **Theorem 22**, on the word RAM: the bounds using Theorem 5. -/
theorem wordRam_theorem_22_first : Items.Theorem_22_first := by
  have hu := Light.Sec3.claim_exactTriangleUniform_usingTheorem5
  have hminPlus := Light.Sec3.minPlus_polylog_of_uniform (by norm_num) hu
  have hapsp := Light.Sec3.apsp_polylog_of_uniform (by norm_num) hu
  rw [show (3 : ℝ) - 1 / 648 / 3 = 3 - 1 / 1944 by norm_num] at hminPlus hapsp
  exact ⟨Light.Sec3.threeSum_of_uniform (by norm_num) hu (by norm_num), hminPlus, hapsp,
    hminPlus.solvedInTime (by norm_num), hapsp.solvedInTime (by norm_num)⟩

/-- **Theorem 22**, on the word RAM: the bounds using Corollary 26. -/
theorem wordRam_theorem_22_second : Items.Theorem_22_second :=
  have hu := Light.Sec3.claim_exactTriangleUniform_usingCorollary26
  have hminPlus := Light.Sec3.minPlus_polylog_of_uniform (by norm_num) hu
  have hapsp := Light.Sec3.apsp_polylog_of_uniform (by norm_num) hu
  ⟨Light.Sec3.threeSum_of_uniform (by norm_num) hu (by norm_num), hminPlus, hapsp,
    hminPlus.solvedInTime (by norm_num), hapsp.solvedInTime (by norm_num)⟩

/-- The bound for 3SUM using Corollary 26. -/
theorem WordRam.Items.Theorem_22_second.threeSum (h : Items.Theorem_22_second) :
    SolvedInTime EndStatement.ThreeSum 1.9992 0 :=
  h.1

/-- The bound for the (min,+)-product using Corollary 26. -/
theorem WordRam.Items.Theorem_22_second.minPlus (h : Items.Theorem_22_second) :
    SolvedInTime EndStatement.MinPlusProduct 2.99942 0 :=
  h.2.2.2.1

/-- The bound for APSP using Corollary 26. -/
theorem WordRam.Items.Theorem_22_second.apsp (h : Items.Theorem_22_second) :
    SolvedInTime EndStatement.APSP 2.99942 0 :=
  h.2.2.2.2

/-- Theorem 22, on the word RAM, with `(log n)^{O(1)}` in place of `n^{o(1)}`: 3SUM in
`O(n^{2−1/1296} (log n)^{O(1)})` and in `O(n^{2−ε'/2} (log n)^{O(1)})` time.

NOTE.  Theorem 22 has `n^{o(1)}` here.  The programs give `(log n)^{O(1)}`, and the printed form
follows (`wordRam_theorem_22_threeSum`). -/
theorem Theorem22.threeSum_polylog :
    SolvedInPolylogTime EndStatement.ThreeSum (2 - 1 / 1296) ∧
      SolvedInPolylogTime EndStatement.ThreeSum (2 - 0.00175 / 2) := by
  have hfirst := Light.Sec3.threeSum_solvedInPolylogTime (by norm_num)
    Light.Sec3.claim_exactTriangleUniform_usingTheorem5
  rw [show (2 : ℝ) - 1 / 648 / 2 = 2 - 1 / 1296 by norm_num] at hfirst
  exact ⟨hfirst, Light.Sec3.threeSum_solvedInPolylogTime (by norm_num)
    Light.Sec3.claim_exactTriangleUniform_usingCorollary26⟩

/-- **Theorem 22**, on the word RAM: 3SUM in `n^{2−1/1296+o(1)}` and in `n^{2−ε'/2+o(1)}`
time. -/
theorem wordRam_theorem_22_threeSum : Items.Theorem_22_threeSum :=
  ⟨Theorem22.threeSum_polylog.1.solvedInLittleOTime,
    Theorem22.threeSum_polylog.2.solvedInLittleOTime⟩

end ThreeSumApsp

end
end

section

/-!
# APSP from all-edges Exact Triangle

All pairs from all-edges Exact Triangle (`isHost_pa`), the (min,+)-product from all pairs
(`isHost_mp`), APSP by repeated squaring (`claim_apspFromMinPlus`).  From a time
`K s^{3−δ} (log s + 1)^e (1 + log u)²` for all-edges Exact Triangle this gives APSP in
`O(n^{3−δ} (log n)^{O(1)})` time on the word RAM (`apsp_polylog_of_aeUniform`): the whole saving
`δ` is kept.
-/

@[expose] public section

namespace Light.Sec3

open ThreeSumApsp ThreeSumApsp.WordRam

/-- **All pairs from all-edges Exact Triangle**, in time `O(T(n, 6u) log u)`. -/
theorem pairs_solvedIn {T : ℕ → ℝ → ℝ} (hT : SolvedIn aeTask T)
    (hsq : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → (n : ℝ) ^ 2 ≤ T n u) :
    SolvedIn pairsTask fun n u => 6000 * (T n (6 * u) * logU u) := by
  refine isHost_pa.solvedIn hT fun Tn hTn n U u hn hU hu => ?_
  have h6 : (Tn n (6 * U) : ℝ) ≤ T n (6 * u) :=
    hTn n (6 * U) (6 * u) hn (by omega) (by push_cast; linarith)
  have hL := ntLevels_le hU hu
  have hX := hsq n (6 * u) hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog := log_two_le_logU u
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  have hL0 : (0 : ℝ) ≤ ntLevels U := Nat.cast_nonneg _
  set X := T n (6 * u)
  set lg := logU u
  have hnn : (n : ℝ) * n ≤ X := by nlinarith
  have hX1 : 1 ≤ X := by nlinarith
  simp only [paTime]
  push_cast
  -- `250 n² + 400 ≤ 650 X ≤ 943 X lg` and `L (250 n² + 200 + 2 Tn) ≤ 10 lg · 452 X`
  have h1 : (250 * ((n : ℝ) * n) + 400) ≤ 943 * (X * lg) := by nlinarith
  have h2 : (ntLevels U : ℝ) * (250 * ((n : ℝ) * n) + 200 + 2 * (Tn n (6 * U) : ℝ)) ≤
      (10 * lg) * (452 * X) :=
    mul_le_mul hL (by nlinarith) (by positivity) (by linarith)
  nlinarith

/-- **The (min,+)-product from all-edges Exact Triangle**, in time `O(T(n, 36u) log² u)`. -/
theorem mp_solvedIn {T : ℕ → ℝ → ℝ} (hT : SolvedIn aeTask T)
    (hsq : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → (n : ℝ) ^ 2 ≤ T n u) :
    ∃ C : ℝ, 0 ≤ C ∧ SolvedIn mpTask fun n u =>
      C * (6000 * (T n (6 * (6 * u)) * logU (6 * u)) * logU u) := by
  obtain ⟨C₃, hC₃, hmp⟩ := MinPlusFromNeg.mpTime_dominated
  refine ⟨C₃, hC₃, isHost_mp.solvedIn (pairs_solvedIn hT hsq) fun Tn hTn n U u hn hU hu =>
    hmp ⟨_, Tn, n, U, u⟩ ⟨⟨hTn, hn, hU, hu⟩, fun u' => ?_⟩⟩
  have hX := hsq n (6 * u') hn
  have hlog := log_two_le_logU u'
  have hl2 : (0.69 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9
    linarith
  nlinarith [sq_nonneg (n : ℝ)]

/-- `(⌈log₂ n⌉ + 1) = O(log n)`, as an eventual bound. -/
private theorem isPowPolylog_clog : IsPowPolylog (fun n : ℕ => (Nat.clog 2 n : ℝ) + 1) 0 := by
  obtain ⟨C, hC, h⟩ := dominated_clog_add_one_log 2
  refine (isPowPolylog_log.const_mul C).mono_left_of_nonneg
    (.of_forall fun n => by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have := h n hn
  have hlog : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  exact this

/-- **APSP from all-edges Exact Triangle**: with exponent `3 − δ` for all-edges Exact Triangle,
APSP takes `O(n^{3−δ} (log n)^{O(1)})` time on the word RAM. -/
theorem apsp_polylog_of_aeUniform {δ : ℝ} {e : ℕ} (hδ : δ ≤ 1)
    (hu : Claim.ExactTriangleUniform aeModel δ e) :
    SolvedInPolylogTime EndStatement.APSP (3 - δ) := by
  obtain ⟨K, hK, hex⟩ := hu
  have hgood := goodTime_uniformTime e hK hδ
  have hsq : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → (n : ℝ) ^ 2 ≤ uniformTime K δ e n u := fun n u hn =>
    (le_mul_of_one_le_right (by positivity) (one_le_one_add_logU u)).trans (hgood.1 n u hn)
  obtain ⟨C, hC, hmp⟩ := mp_solvedIn hex hsq
  obtain ⟨ca, C₀, hca, hap⟩ := claim_apspFromMinPlus
  refine FromClaims.solvedInPolylogTime_of_claim realized_apsp fun κ hκ => ⟨_, hap _ hmp, ?_⟩
  -- every factor is of a known class along `u = n^κ`
  have hκ1 : (0 : ℝ) ≤ κ + 1 := by linarith
  have hmag : ∀ c : ℝ, 1 ≤ c → IsPowPolylog (fun n : ℕ => logU (c * (n : ℝ) ^ (κ + 1))) 0 :=
    fun c hc => isPowPolylog_logU_mul_rpow hc hκ1
  have huT : ∀ c : ℝ, 1 ≤ c →
      IsPowPolylog (fun n : ℕ => uniformTime K δ e n (c * (n : ℝ) ^ (κ + 1))) (3 - δ) :=
    fun c hc => (((isPowPolylog_rpow_mul_log_add_one_pow (3 - δ) e).mul
      (((isPowPolylog_const 1).add (hmag c hc)).pow 2)).const_mul K).mono
        (le_of_eq (by push_cast; ring))
  have h36 : (1 : ℝ) ≤ 6 * (6 * ca) := by linarith
  have h6 : (1 : ℝ) ≤ 6 * ca := by linarith
  have hprod : IsPowPolylog (fun n : ℕ => C * (6000 * (uniformTime K δ e n
      (6 * (6 * ca) * (n : ℝ) ^ (κ + 1)) * logU (6 * ca * (n : ℝ) ^ (κ + 1))) *
        logU (ca * (n : ℝ) ^ (κ + 1)))) (3 - δ) :=
    ((((huT _ h36).mul (hmag _ h6)).const_mul 6000).mul (hmag _ hca)).const_mul C |>.mono
      (le_of_eq (by ring))
  have hwrite : IsPowPolylog (fun n : ℕ => C₀ * ((n : ℝ) ^ 2 *
      (1 + logU (ca * (n : ℝ) ^ (κ + 1))))) (3 - δ) :=
    (((isBigOPow_natCast_pow 2).isPowPolylog.mul ((isPowPolylog_const 1).add (hmag _ hca))).const_mul
      C₀).mono (by push_cast; linarith)
  have htotal := (isPowPolylog_clog.mul (hprod.add hwrite)).mono (b := 3 - δ) (by linarith)
  refine htotal.upperPowPolylog.mono_left (Filter.eventually_atTop.2 ⟨1, fun n hn => le_of_eq ?_⟩)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpow : (n : ℝ) * (n : ℝ) ^ κ = (n : ℝ) ^ (κ + 1) := by
    rw [Real.rpow_add_one hn0.ne', mul_comm]
  simp only [← mul_assoc, hpow]

end Light.Sec3

end
end

section

/-!
# APSP from all-edges Exact Triangle, for an arbitrary time bound

`apsp_of_ae` generalizes `Light.Sec3.apsp_polylog_of_aeUniform`: from a solver of all-edges Exact
Triangle in time `T`, whose growth along `u = c n^{κ+1}` is `O(n^a (log n)^{O(1)})`, APSP takes
`O(n^a (log n)^{O(1)})` time on the word RAM.  `apsp_solvedInTime_299556071322466` is the final step to
the end statement with exponent `2.9955607132246595`.
-/

@[expose] public section

namespace Light.Filter2

open ThreeSumApsp ThreeSumApsp.WordRam Light.Sec3

/-- `(⌈log₂ n⌉ + 1) = O(log n)`, as an eventual bound. -/
private theorem isPowPolylog_clog' : IsPowPolylog (fun n : ℕ => (Nat.clog 2 n : ℝ) + 1) 0 := by
  obtain ⟨C, hC, h⟩ := dominated_clog_add_one_log 2
  refine (isPowPolylog_log.const_mul C).mono_left_of_nonneg
    (.of_forall fun n => by positivity) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  exact h n hn

/-- An eventual bound `0 ≤ f n ≤ C n^a` gives `f = Õ(n^a)`. -/
theorem isPowPolylog_of_eventually_le {f : ℕ → ℝ} {a C : ℝ}
    (h : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ f n ∧ f n ≤ C * (n : ℝ) ^ a) : IsPowPolylog f a :=
  ((isPowPolylog_rpow a).const_mul C).mono_left_of_nonneg (h.mono fun _ h => h.1)
    (h.mono fun _ h => h.2)

/-- **APSP from all-edges Exact Triangle in time `T`**: if `T n u ≥ n²` and `T` grows like
`n^a (log n)^{O(1)}` along `u = c n^{κ+1}` (for all `c ≥ 1`, `κ ≥ 0`), with `a ≥ 2`, then APSP takes
`O(n^a (log n)^{O(1)})` time on the word RAM. -/
theorem apsp_of_ae {T : ℕ → ℝ → ℝ} {a : ℝ} (ha : 2 ≤ a) (hT : SolvedIn aeTask T)
    (hsq : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → (n : ℝ) ^ 2 ≤ T n u)
    (hgrow : ∀ c κ : ℝ, 1 ≤ c → 0 ≤ κ →
      IsPowPolylog (fun n : ℕ => T n (c * (n : ℝ) ^ (κ + 1))) a) :
    SolvedInPolylogTime EndStatement.APSP a := by
  obtain ⟨C, hC, hmp⟩ := mp_solvedIn hT hsq
  obtain ⟨ca, C₀, hca, hap⟩ := claim_apspFromMinPlus
  refine FromClaims.solvedInPolylogTime_of_claim realized_apsp fun κ hκ => ⟨_, hap _ hmp, ?_⟩
  have hκ1 : (0 : ℝ) ≤ κ + 1 := by linarith
  have hmag : ∀ c : ℝ, 1 ≤ c → IsPowPolylog (fun n : ℕ => logU (c * (n : ℝ) ^ (κ + 1))) 0 :=
    fun c hc => isPowPolylog_logU_mul_rpow hc hκ1
  have h36 : (1 : ℝ) ≤ 6 * (6 * ca) := by linarith
  have h6 : (1 : ℝ) ≤ 6 * ca := by linarith
  have hprod : IsPowPolylog (fun n : ℕ => C * (6000 * (T n
      (6 * (6 * ca) * (n : ℝ) ^ (κ + 1)) * logU (6 * ca * (n : ℝ) ^ (κ + 1))) *
        logU (ca * (n : ℝ) ^ (κ + 1)))) a :=
    ((((hgrow _ κ h36 hκ).mul (hmag _ h6)).const_mul 6000).mul (hmag _ hca)).const_mul C |>.mono
      (le_of_eq (by ring))
  have hwrite : IsPowPolylog (fun n : ℕ => C₀ * ((n : ℝ) ^ 2 *
      (1 + logU (ca * (n : ℝ) ^ (κ + 1))))) a :=
    (((isBigOPow_natCast_pow 2).isPowPolylog.mul ((isPowPolylog_const 1).add (hmag _ hca))).const_mul
      C₀).mono (by push_cast; linarith)
  have htotal := (isPowPolylog_clog'.mul (hprod.add hwrite)).mono (b := a) (by linarith)
  refine htotal.upperPowPolylog.mono_left (Filter.eventually_atTop.2 ⟨1, fun n hn => le_of_eq ?_⟩)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hpow : (n : ℝ) * (n : ℝ) ^ κ = (n : ℝ) ^ (κ + 1) := by
    rw [Real.rpow_add_one hn0.ne', mul_comm]
  simp only [← mul_assoc, hpow]

/-- **The final step**: APSP in `O(n^a (log n)^{O(1)})` with `a < 2.9955607132246595` is APSP in
`O(n^{2.9955607132246595})`. -/
theorem apsp_solvedInTime_299556071322466 {a : ℝ} (h : SolvedInPolylogTime EndStatement.APSP a)
    (ha : a < 2.9955607132246595) : EndStatement.APSP.SolvedInTime (2.9955607132246595 : ℚ) :=
  (h.solvedInTime (a' := ((2.9955607132246595 : ℚ) : ℝ)) (by push_cast; linarith)).endStatement rfl
    (by norm_num)

/-- The two steps together. -/
theorem apsp_299556071322466_of_ae {T : ℕ → ℝ → ℝ} {a : ℝ} (ha : 2 ≤ a) (ha' : a < 2.9955607132246595)
    (hT : SolvedIn aeTask T) (hsq : ∀ (n : ℕ) (u : ℝ), 1 ≤ n → (n : ℝ) ^ 2 ≤ T n u)
    (hgrow : ∀ c κ : ℝ, 1 ≤ c → 0 ≤ κ →
      IsPowPolylog (fun n : ℕ => T n (c * (n : ℝ) ^ (κ + 1))) a) :
    EndStatement.APSP.SolvedInTime (2.9955607132246595 : ℚ) :=
  apsp_solvedInTime_299556071322466 (apsp_of_ae ha hT hsq hgrow) ha'

end Light.Filter2

end
end
