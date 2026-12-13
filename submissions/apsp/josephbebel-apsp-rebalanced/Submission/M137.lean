import Submission.M122
import Submission.M123
import Submission.M126
import Submission.M127
import Submission.M128
import Submission.M134
import Submission.M135
import Submission.M136
import Submission.M140
import Submission.M141
import Submission.M4
import Submission.M6
import Submission.M72
import Submission.M75
import Submission.M76
import Submission.M77
import Submission.M78
import Submission.M79
import Submission.M80
import Submission.M83

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A2: the math of the channel visitor
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

/-- The mask of strictly increasing coordinates below `S` is below `2^S`. -/
theorem wbA2_mask_lt (S nA : ℕ) (a : ℕ → ℕ) (hv : ∀ i < nA, a i < S)
    (hm : ∀ i i', i < i' → i' < nA → a i < a i') : wbChMask nA a < 2^S := by
  have key : ∀ n, n ≤ nA → 0 < n → wbChMask n a < 2^(a (n-1)+1) := by
    intro n
    induction n with
    | zero => intro _ h; omega
    | succ n ih =>
      intro hn _
      rw [wbb_mask_succ, Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp [wbChMask, pow_succ]
      · have h1 := ih (by omega) hn0
        have h2 : a (n-1) < a n := hm (n-1) n (by omega) (by omega)
        have h3 : 2^(a (n-1)+1) ≤ 2^(a n) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ]; omega
  rcases Nat.eq_zero_or_pos nA with rfl | h0
  · simp [wbChMask]
  · have h1 := key nA le_rfl h0
    have h2 : 2^(a (nA-1)+1) ≤ 2^S := Nat.pow_le_pow_right (by norm_num) (hv (nA-1) (by omega))
    omega

theorem wbA2_pre_lt {S cut j g : ℕ} (hj : j < cut) (hg : g < S.choose j) :
    l2wcPre S j+g < l2wcPre S cut := by
  have h1 : l2wcPre S (j+1) ≤ l2wcPre S cut := by
    unfold l2wcPre
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h2 : l2wcPre S (j+1) = l2wcPre S j+S.choose j := by
    unfold l2wcPre; rw [Finset.sum_range_succ]
  omega

/-- The rank of the `c`-th channel is below the copies. -/
theorem wbA2_rank_lt {c P sh u0 : ℕ} (hc : c < P) (hu : u0 < sh) : (c*sh+u0+1) ≤ P*sh := by
  have : (c+1)*sh ≤ P*sh := Nat.mul_le_mul_right _ hc
  nlinarith

/-- A finished channel `(a', g)`. -/
def wbA2Done (mem0 μ : ℕ → ℤ) (r : Set ℤ) (M k W cut sh u0 rb tbl : ℕ) (side : Bool) (a' g : ℕ) : Prop :=
  ∀ t < k, ∀ deg < cut, ∀ j ≤ wbChRem M a' (wbChCo (2*M) a' g)*W/k, ∀ q < W.choose j,
    ∀ u < wbE k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t,
      ((wbCell tbl k cut W ((l2wcPre (2*M) a'+g)*sh+u0) t
          (wbCode k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t u) deg (l2wcPre W j+q) : ℕ) : ℤ) ∈ r ∧
      μ (wbCell tbl k cut W ((l2wcPre (2*M) a'+g)*sh+u0) t
          (wbCode k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t u) deg (l2wcPre W j+q)) =
        wbVal k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t (wbChRem M a' (wbChCo (2*M) a' g))
          (wbJof W j q)
          (fun L => mem0 (rb+1+((L*4^M+wbChMask a' (wbChCo (2*M) a' g))*(2*M+1)+deg))) u

/-- The cells of a finished channel lie in its block. -/
theorem wbA2_cell_lt {M k W cut sh u0 tbl : ℕ} (side : Bool) {a' g : ℕ} (hk : 1 ≤ k) (hW : W ≤ k)
    (hMk : M+1 ≤ k) {t deg j q u : ℕ} (ht : t < k) (hd : deg < cut)
    (hj : j ≤ wbChRem M a' (wbChCo (2*M) a' g)*W/k) (hq : q < W.choose j)
    (hu : u < wbE k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t) :
    ((l2wcPre (2*M) a'+g)*sh+u0)*wbBlk k cut W+tbl ≤
      wbCell tbl k cut W ((l2wcPre (2*M) a'+g)*sh+u0) t
        (wbCode k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t u) deg (l2wcPre W j+q) ∧
    wbCell tbl k cut W ((l2wcPre (2*M) a'+g)*sh+u0) t
        (wbCode k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t u) deg (l2wcPre W j+q) <
      tbl+(((l2wcPre (2*M) a'+g)*sh+u0)+1)*wbBlk k cut W := by
  have hrem : wbChRem M a' (wbChCo (2*M) a' g) ≤ k := by
    have := wbm_rem_le M a' (wbChCo (2*M) a' g); omega
  have hjW : j ≤ W := hj.trans (wbb_ratio_le hk hrem)
  have hc := wbb_pre_lt hjW hq
  have hcode := (wbm_siteFacts_done (W := W) (wbChOpp M side a' (wbChCo (2*M) a' g)) t
    (fun _ => false) hk hW ht).2.2.1 u hu
  have := wbb_cell_lt (tbl := tbl) (k := k) (cut := cut) (W := W) (rank := (l2wcPre (2*M) a'+g)*sh+u0)
    (t := t) (code := wbCode k W (wbChOpp M side a' (wbChCo (2*M) a' g)) t u) (deg := deg)
    (c := l2wcPre W j+q) ht hc hd hcode
  unfold wbBlk
  constructor <;> omega

/-- A finished channel survives a write that keeps the cells below its block end. -/
theorem wbA2_done_keep {mem0 μ μ' : ℕ → ℤ} {r r' : Set ℤ} {M k W cut sh u0 rb tbl : ℕ} {side : Bool}
    {a' g : ℕ} (hk : 1 ≤ k) (hW : W ≤ k) (hMk : M+1 ≤ k) (hr : r ⊆ r')
    (hD : wbA2Done mem0 μ r M k W cut sh u0 rb tbl side a' g)
    (hz : ∀ z, z < tbl+(((l2wcPre (2*M) a'+g)*sh+u0)+1)*wbBlk k cut W → μ' z = μ z) :
    wbA2Done mem0 μ' r' M k W cut sh u0 rb tbl side a' g := by
  intro t ht deg hd j hj q hq u hu
  obtain ⟨h1, h2⟩ := hD t ht deg hd j hj q hq u hu
  have := wbA2_cell_lt (sh := sh) (u0 := u0) (tbl := tbl) side hk hW hMk ht hd hj hq hu
  exact ⟨hr h1, by rw [hz _ this.2]; exact h2⟩

/-- The value of a channel does not depend on the memory beyond the roots. -/
theorem wbA2_done_congr {mem0 mem1 : ℕ → ℤ} {M k W rb : ℕ} {opp : Bool} {t rem : ℕ}
    (hk : 1 ≤ k) (hW : W ≤ k) (ht : t < k) (J : ℕ → Bool) (mask deg u : ℕ)
    (h : ∀ L < 12^k, mem0 (rb+1+((L*4^M+mask)*(2*M+1)+deg)) = mem1 (rb+1+((L*4^M+mask)*(2*M+1)+deg))) :
    wbVal k W opp t rem J (fun L => mem0 (rb+1+((L*4^M+mask)*(2*M+1)+deg))) u =
      wbVal k W opp t rem J (fun L => mem1 (rb+1+((L*4^M+mask)*(2*M+1)+deg))) u := by
  obtain ⟨-, hF2, -⟩ := wbm_siteFacts_done (W := W) opp t J hk hW ht
  unfold wbVal
  dsimp only
  congr 1
  refine wbj_yates_congr _ _ _ _ _ _ _ fun j hj => ?_
  exact wbj_fill_congr _ _ _ _ _ _ _ _ _ _ _ _ _ (h _ (hF2 j hj))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A2: one channel of the visitor
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

/-- The hypotheses of the `WBAll` spec, bundled. -/
structure WBA2Ctx (lim : Limits) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
    (cx M k W cut sh u0 rb tbl aA Bd : ℕ) (side : Bool) : Prop where
  hSeg : Seg mem0 cx (wbCxList M k W cut sh u0 side rb tbl aA)
  hDense : oracleLightDenseSpan live0 cx 15
  hMat : WBMatAt mem0 live0 (cx+32)
  hM : 1 ≤ M
  hMk : M+1 ≤ k
  hW5 : 5*W ≤ k
  hcut1 : 1 ≤ cut
  hcut2 : cut ≤ 2*M+1
  hu0 : u0 < sh
  hroots : ∀ i < 12^k*4^M*(2*M+1), ((rb+1+i : ℕ) : ℤ) ∈ live0 ∧ |mem0 (rb+1+i)| ≤ Bd
  hrb : rb+1+12^k*4^M*(2*M+1) ≤ cx
  hcx : cx+128 ≤ tbl
  hblk : tbl+l2wcPre (2*M) cut*sh*wbBlk k cut W ≤ aA
  hsp : aA+wbArA M k W ≤ lim.space
  hsw : (lim.space : ℤ) ≤ lim.word
  hwd : ((wbWord k Bd : ℕ) : ℤ) ≤ lim.word

/-- The cost bound of the sizes (`wbLine` is twice the sum). -/
def wbA2Y (M k W cut j : ℕ) : ℕ :=
  k*cut*wbBall W ((M-j)/2*W/k)*(wbQ k W+1)*(2*k+1)

theorem wbA2_co_eq {S j : ℕ} (hj : j ≤ S) (g : ℕ) : wbChCo S j g = (selectorSubsetSequence hj g).coords := by
  unfold wbChCo; rw [dif_pos hj]

/-- The invariant of the inner loop, before channel `g` of size `j`. -/
def wbA2Inv (cx M k W cut sh u0 rb tbl aA : ℕ) (side : Bool) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
    (j : ℕ) (hj : j ≤ 2*M) (g : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∃ y10 : ℤ, σ.loc = frame (wbA2Fr cx cut sh u0 aA ((2*M : ℕ) : ℤ) ((aA+(2*M+4) : ℕ) : ℤ) j
      ((l2wcPre (2*M) j+g : ℕ) : ℤ) (if g < (2*M).choose j then 1 else 0) y10)) ∧
  (∀ i < j, σ.mem (aA+i) = (((selectorSubsetSequence hj g).coords i : ℕ) : ℤ)) ∧
  (∀ z, (z < tbl ∨ aA+wbArA M k W ≤ z) → σ.mem z = mem0 z) ∧ live0 ⊆ r ∧
  oracleLightDenseSpan r aA j ∧
  (∀ a'' < j, ∀ g'' < (2*M).choose a'', wbA2Done mem0 σ.mem r M k W cut sh u0 rb tbl side a'' g'') ∧
  (∀ g'' < g, wbA2Done mem0 σ.mem r M k W cut sh u0 rb tbl side j g'')

theorem wbA2_pre_mono {S a b : ℕ} (h : a ≤ b) : l2wcPre S a ≤ l2wcPre S b := by
  unfold l2wcPre
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem wbA2_ball_mono (W : ℕ) {a b : ℕ} (h : a ≤ b) : wbBall W a ≤ wbBall W b :=
  wbA2_pre_mono (by omega)

/-- The chain of the budgets. -/
theorem wbA2_Y_ge {M k W cut j rem : ℕ} (hk : 1 ≤ k) (hrem : rem ≤ (M-j)/2) :
    k*cut*wbBall W (rem*W/k)*(wbQ k W+1)*(2*k+1) ≤ wbA2Y M k W cut j := by
  unfold wbA2Y
  have h1 : rem*W/k ≤ (M-j)/2*W/k := Nat.div_le_div_right (Nat.mul_le_mul_right _ hrem)
  have h2 := wbA2_ball_mono W h1
  have h3 : k*cut*wbBall W (rem*W/k) ≤ k*cut*wbBall W ((M-j)/2*W/k) := Nat.mul_le_mul_left _ h2
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h3) le_rfl

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbA2_visit_iends (B : WBCh) {base : ℕ} (hB : Installed P (base+4) (B.lib (base+4)))
    (hSuffix : P[base+1]? = some selectorSubsetSuffixBody)
    (hPivot : P[base+2]? = some selectorSubsetPivotBody)
    (hStep : P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)))
    {mem0 : ℕ → ℤ} {live0 : Set ℤ} {cx M k W cut sh u0 rb tbl aA Bd : ℕ} {side : Bool}
    (hc : WBA2Ctx lim mem0 live0 cx M k W cut sh u0 rb tbl aA Bd side)
    (hdep : d + B.depth + 2 ≤ lim.depth) {j : ℕ} (hjc : j < cut) (hj : j ≤ 2*M)
    {g : ℕ} (hg : g < (2*M).choose j)
    {σ : State} {r : Set ℤ} (hI : wbA2Inv cx M k W cut sh u0 rb tbl aA side mem0 live0 j hj g σ r) :
    IEnds lim P d (wbA2Inner (base+3) (base+4+B.entry)) σ r
      (B.C*(wbA2Y M k W cut j+(M+1)^2)+60*(2*M)+200)
      (wbA2Inv cx M k W cut sh u0 rb tbl aA side mem0 live0 j hj (g+1)) := by
  obtain ⟨⟨y10, hloc⟩, hco, hmem, hlive, hdense, hdone1, hdone2⟩ := hI
  obtain ⟨loc, mem⟩ := σ
  simp only at hloc hco hmem hdone1 hdone2
  subst hloc
  have hsw := hc.hsw
  have hM := hc.hM
  have hMk := hc.hMk
  have hk : 1 ≤ k := by omega
  have hW : W ≤ k := by have := hc.hW5; omega
  have hspw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    (by exact_mod_cast hx : (x : ℤ) ≤ lim.space).trans hsw
  have hArA : aA+(2*M+4)+wbArC k W ≤ lim.space := by
    have := hc.hsp; unfold wbArA at this; omega
  have hPre := wbA2_pre_lt (S := 2*M) hjc hg
  have hcut_pre : l2wcPre (2*M) cut*sh*wbBlk k cut W ≤ aA-tbl := by have := hc.hblk; omega
  set c := l2wcPre (2*M) j+g with hcdef
  set rk := c*sh+u0 with hrk
  have hrk1 : rk+1 ≤ l2wcPre (2*M) cut*sh := wbA2_rank_lt hPre hc.hu0
  have hblk1 : tbl+(rk+1)*wbBlk k cut W ≤ aA := by
    have := Nat.mul_le_mul_right (wbBlk k cut W) hrk1
    have := hc.hblk
    nlinarith
  have hblkpos : 1 ≤ wbBlk k cut W := by
    unfold wbBlk
    have : 1 ≤ 4^(2*k) := Nat.one_le_pow _ _ (by norm_num)
    have : 1 ≤ 2^W := Nat.one_le_pow _ _ (by norm_num)
    have h1 : 1 ≤ k*4^(2*k) := Nat.mul_pos (by omega) (by omega)
    have h2 : 1 ≤ k*4^(2*k)*cut := Nat.mul_pos h1 (by have := hc.hcut1; omega)
    exact Nat.mul_pos h2 (by omega)
  have hrk_aA : rk+1 ≤ aA := by
    have : rk+1 ≤ (rk+1)*wbBlk k cut W := Nat.le_mul_of_pos_right _ hblkpos
    omega
  have hrkw : (rk : ℤ) ≤ lim.word := hspw rk (by omega)
  have hcrk : c ≤ rk := by
    have := hc.hu0
    have : c ≤ c*sh := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hc1w : ((l2wcPre (2*M) j+(g+1) : ℕ) : ℤ) ≤ lim.word := hspw _ (by omega)
  have hAw : ((aA+(2*M+4) : ℕ) : ℤ) ≤ lim.word := hspw _ (by omega)
  have haw : (aA : ℤ) ≤ lim.word := hspw _ (by omega)
  have hone : (1 : ℤ) ≤ lim.word := by
    have := hspw 128 (by have := hc.hcx; omega); push_cast at this; linarith
  have hw0 : (0 : ℤ) ≤ lim.word := by linarith
  -- the coordinates
  have hcoE : wbChCo (2*M) j g = (selectorSubsetSequence hj g).coords := wbA2_co_eq hj g
  have hav : ∀ i < j, (selectorSubsetSequence hj g).coords i < 2*M := fun i hi =>
    (selectorSubsetSequence hj g).coords_valid.1 i hi
  have hmono : ∀ i i', i < i' → i' < j → (selectorSubsetSequence hj g).coords i <
      (selectorSubsetSequence hj g).coords i' := fun i i' h1 h2 =>
    (selectorSubsetSequence hj g).coords_valid.2 i i' h1 h2
  have hmask : wbChMask j (wbChCo (2*M) j g) < 4^M := by
    rw [hcoE, show 4^M = 2^(2*M) by rw [pow_mul]; norm_num]
    exact wbA2_mask_lt (2*M) j _ hav hmono
  have hcoA : ∀ i < j, mem (aA+i) = ((wbChCo (2*M) j g i : ℕ) : ℤ) := by
    intro i hi; rw [hcoE]; exact hco i hi
  have hmem0 : ∀ z, z < tbl → mem z = mem0 z := fun z hz => hmem z (Or.inl hz)
  unfold wbA2Inner wbA2Fr
  -- the rank
  have hv8 : (((c : ℕ) : ℤ)*(sh : ℤ)+(u0 : ℤ)) = ((rk : ℕ) : ℤ) := by rw [hrk]; push_cast; ring
  d0set ((rk : ℕ) : ℤ)
  have hSeg' : Seg mem cx (wbCxList M k W cut sh u0 side rb tbl aA) := fun i hi => by
    rw [hmem0 (cx+i) (by have := hc.hcx; have : i < 15 := by simpa [wbCxList] using hi
                         omega)]
    exact hc.hSeg i hi
  have hDense' : oracleLightDenseSpan r cx 15 := fun i h0 h1 => hlive (hc.hDense i h0 h1)
  have hMat' : WBMatAt mem r (cx+32) := fun i hi => by
    refine ⟨?_, hlive (hc.hMat i hi).2⟩
    rw [hmem0 (cx+32+i) (by have := hc.hcx; omega)]
    exact (hc.hMat i hi).1
  have hroots' : ∀ i < 12^k*4^M*(2*M+1), ((rb+1+i : ℕ) : ℤ) ∈ r ∧ |mem (rb+1+i)| ≤ Bd := fun i hi => by
    obtain ⟨h1, h2⟩ := hc.hroots i hi
    refine ⟨hlive h1, ?_⟩
    rw [hmem0 (rb+1+i) (by have := hc.hrb; have := hc.hcx; omega)]
    exact h2
  have hco' : ∀ i < j, mem (aA+i) = ((wbChCo (2*M) j g i : ℕ) : ℤ) ∧ wbChCo (2*M) j g i < 2*M ∧
      ((aA+i : ℕ) : ℤ) ∈ r := fun i hi =>
    ⟨hcoA i hi, by rw [hcoE]; exact hav i hi, by simpa using hdense i (by omega) (by exact_mod_cast hi)⟩
  have hspB := B.spec (base+4) P hB lim (d+1) mem r cx aA j rk (aA+(2*M+4)) M k W cut sh u0 rb tbl aA Bd
    side (wbChCo (2*M) j g) hSeg' hDense' hMat' hc.hM hc.hMk hc.hW5 hc.hcut1 hc.hcut2 hroots' hc.hrb hc.hcx
    hblk1 hj hmask (by omega) hco' hArA (by omega) hsw hc.hwd
  have hTB : B.C*(k*cut*wbBall W (wbChRem M j (wbChCo (2*M) j g)*W/k)*(wbQ k W+1)*(2*k+1)+(M+1)^2) ≤
      B.C*(wbA2Y M k W cut j+(M+1)^2) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (wbA2_Y_ge hk (wbm_rem_le M j _)) _)
  refine IEnds.callToThen (hspB.mono hTB (fun _ _ _ h => h)) ⟨?_, ?_⟩ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> trivial
  · simp [Expr.val, frame, setLocal]
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret μ2 r2 ⟨hr12, hF2, hE2⟩
  have hprev : ∀ c'' < c, ∀ z, z < tbl+(c''*sh+u0+1)*wbBlk k cut W → μ2 z = mem z := by
    intro c'' hc'' z hz
    refine hF2 z (Or.inl ?_)
    have h1 : c''*sh+u0+1 ≤ rk := by
      have : (c''+1)*sh ≤ c*sh := Nat.mul_le_mul_right _ hc''
      have := hc.hu0
      rw [hrk]; nlinarith
    have := Nat.mul_le_mul_right (wbBlk k cut W) h1
    omega
  have hA2 : ∀ i < j, μ2 (aA+i) = (((selectorSubsetSequence hj g).coords i : ℕ) : ℤ) := by
    intro i hi
    rw [hF2 _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]
    exact hco i hi
  have hspan2 : oracleLightDenseSpan r2 (aA : ℤ) (j : ℤ) := fun i h0 h1 =>
    hr12 (hdense i h0 h1)
  d0set (((l2wcPre (2*M) j+(g+1) : ℕ)) : ℤ)
  have hS2 : aA+j ≤ lim.space := by have := hc.hsp; unfold wbArA at this; omega
  refine IEnds.callToThen (l2wc_step_imeets (d := d+1) (k := j) (n := 2*M) (ptr := aA) (μ := μ2) (r := r2)
    (fun i => (selectorSubsetSequence hj g).coords i) hStep hPivot hSuffix hA2 hav hj hS2
    (hspw _ (by omega)) hsw hone (by omega) hspan2) ⟨?_, ?_⟩ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl <;> trivial
  · simp [Expr.val, frame, setLocal]
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  rintro ret3 μ3 r3 ⟨hst, hr23, hd3⟩
  dsimp only at hst
  have hK3 : ∀ z, (z < aA ∨ aA+j ≤ z) → μ3 z = μ2 z := by
    intro z hz
    by_cases hq : selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j = 0
    · rw [if_pos hq] at hst; rw [hst.2]
    · rw [if_neg hq] at hst; exact hst.2.2 z (by simp only [Outside]; omega)
  have haS : ∀ i < j, (selectorSubsetSequence hj (g+1)).coords i =
      if selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j = 0 ∨
          i < selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j-1
        then (selectorSubsetSequence hj g).coords i
      else (selectorSubsetSequence hj g).coords (selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j-1)+1+
        (i-(selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j-1)) :=
    fun i hi => selectorSubsetSequence_step hj hg hi
  have haE : selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j = 0 ↔ ¬ g+1 < (2*M).choose j :=
    selectorSubsetSequence_stop hj hg
  have hret : ret3 = (if g+1 < (2*M).choose j then 1 else 0) := by
    by_cases hq : selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j = 0
    · rw [if_pos hq] at hst; rw [hst.1, if_neg (haE.1 hq)]
    · rw [if_neg hq] at hst; rw [hst.1, if_pos (by by_contra h; exact hq (haE.2 h))]
  have hcoord3 : ∀ i < j, μ3 (aA+i) = (((selectorSubsetSequence hj (g+1)).coords i : ℕ) : ℤ) := by
    intro i hi
    rw [haS i hi]
    by_cases hq : selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j = 0
    · rw [if_pos hq] at hst
      rw [hst.2, if_pos (Or.inl hq)]; exact hA2 i hi
    · rw [if_neg hq] at hst
      rw [hst.2.1 i hi]
      by_cases hi' : i < selectorSubsetPivot (selectorSubsetSequence hj g).coords (2*M) j j-1
      · simp [hq, hi']
      · simp [hq, hi']
  have hr3' : r ⊆ r3 := hr12.trans hr23
  have hr3 : live0 ⊆ r3 := hlive.trans hr3'
  have hlt_aA : ∀ c'', c'' < c → tbl+(c''*sh+u0+1)*wbBlk k cut W ≤ aA := by
    intro c'' hc''
    have h1 : c''*sh+u0+1 ≤ rk+1 := by
      have : (c''+1)*sh ≤ c*sh := Nat.mul_le_mul_right _ hc''
      have := hc.hu0
      rw [hrk]; nlinarith
    have := Nat.mul_le_mul_right (wbBlk k cut W) h1
    omega
  have hz3 : ∀ c'' < c, ∀ z, z < tbl+(c''*sh+u0+1)*wbBlk k cut W → μ3 z = mem z := by
    intro c'' hc'' z hz
    rw [hK3 z (Or.inl (by have := hlt_aA c'' hc''; omega)), hprev c'' hc'' z hz]
  refine IEnds.skip ⟨⟨ret, ?_⟩, hcoord3, ?_, hr3, hd3, ?_, ?_⟩
  · rw [hret]; simp [wbA2Fr, frame, setLocal]
  · intro z hz
    show μ3 z = mem0 z
    rcases hz with hz | hz
    · rw [hK3 z (Or.inl (by omega)), hF2 z (Or.inl (by omega)), hmem z (Or.inl hz)]
    · have h2 : aA+j ≤ z := by unfold wbArA wbArC at hz; omega
      rw [hK3 z (Or.inr h2), hF2 z (Or.inr (Or.inr (by unfold wbArA at hz; omega))), hmem z (Or.inr hz)]
  · intro a'' ha'' g'' hg''
    have hlt : l2wcPre (2*M) a''+g'' < c :=
      (wbA2_pre_lt (S := 2*M) (cut := j) ha'' hg'').trans_le (by
        rw [hcdef]; exact Nat.le_add_right _ _)
    exact wbA2_done_keep hk hW hMk hr3' (hdone1 a'' ha'' g'' hg'') (hz3 _ hlt)
  · intro g'' hg''
    by_cases hgg : g'' = g
    · rw [hgg]
      intro t ht deg hd j' hj' q hq u hu
      obtain ⟨hl2, hv2⟩ := hE2 t ht deg hd j' hj' q hq u hu
      have hcl := wbA2_cell_lt (sh := sh) (u0 := u0) (tbl := tbl) side hk hW hMk ht hd hj' hq hu
      refine ⟨hr23 hl2, ?_⟩
      dsimp only
      have hb2 : tbl+(((l2wcPre (2*M) j+g)*sh+u0)+1)*wbBlk k cut W ≤ aA := hblk1
      rw [hK3 _ (Or.inl (by have := hcl.2; omega)), hv2]
      refine wbA2_done_congr hk hW ht _ _ _ _ fun L hL => ?_
      have := wbb_data_lt (k := k) (M := M) (cut := cut) (mask := wbChMask j (wbChCo (2*M) j g))
        (deg := deg) hL hmask hd hc.hcut2
      rw [hmem0 _ (by have := hc.hrb; have := hc.hcx; omega)]
    · refine wbA2_done_keep hk hW hMk hr3' (hdone2 g'' (by omega)) (hz3 _ ?_)
      rw [hcdef]; omega

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A2: one size of the visitor
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

/-- The budget of one size. -/
def wbA2Tj (CB M k W cut j : ℕ) : ℕ :=
  (2*M).choose j*(CB*(wbA2Y M k W cut j+(M+1)^2)+60*(2*M)+210)+16*(2*M)+100

/-- The invariant of the outer loop, before size `j`. -/
def wbA2Out (cx M k W cut sh u0 rb tbl aA : ℕ) (side : Bool) (mem0 : ℕ → ℤ) (live0 : Set ℤ)
    (j : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  (∃ y9 y10 : ℤ, σ.loc = frame (wbA2Fr cx cut sh u0 aA ((2*M : ℕ) : ℤ) ((aA+(2*M+4) : ℕ) : ℤ) j
      ((l2wcPre (2*M) j : ℕ) : ℤ) y9 y10)) ∧
  (∀ z, (z < tbl ∨ aA+wbArA M k W ≤ z) → σ.mem z = mem0 z) ∧ live0 ⊆ r ∧
  (∀ a'' < j, ∀ g'' < (2*M).choose a'', wbA2Done mem0 σ.mem r M k W cut sh u0 rb tbl side a'' g'')

theorem wbA2_pre_succ (S j : ℕ) : l2wcPre S (j+1) = l2wcPre S j + S.choose j := by
  unfold l2wcPre; rw [Finset.sum_range_succ]

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbA2_inner_iends (B : WBCh) {base : ℕ} (hB : Installed P (base+4) (B.lib (base+4)))
    (hSuffix : P[base+1]? = some selectorSubsetSuffixBody)
    (hPivot : P[base+2]? = some selectorSubsetPivotBody)
    (hStep : P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)))
    {mem0 : ℕ → ℤ} {live0 : Set ℤ} {cx M k W cut sh u0 rb tbl aA Bd : ℕ} {side : Bool}
    (hc : WBA2Ctx lim mem0 live0 cx M k W cut sh u0 rb tbl aA Bd side)
    (hdep : d + B.depth + 2 ≤ lim.depth) {j : ℕ} (hjc : j < cut) (hj : j ≤ 2*M)
    {σ : State} {r : Set ℤ} (hI : wbA2Inv cx M k W cut sh u0 rb tbl aA side mem0 live0 j hj 0 σ r) :
    IEnds lim P d (.while (Light.k 0 <' v 9) (wbA2Inner (base+3) (base+4+B.entry))) σ r
      ((2*M).choose j*(B.C*(wbA2Y M k W cut j+(M+1)^2)+60*(2*M)+210)+4)
      (wbA2Inv cx M k W cut sh u0 rb tbl aA side mem0 live0 j hj ((2*M).choose j)) := by
  have hCpos : 0 < (2*M).choose j := Nat.choose_pos hj
  have hone : (1 : ℤ) ≤ lim.word := by
    have h := hc.hwd; unfold wbWord at h
    have : (1:ℤ) ≤ 16^(k+1)*((Bd:ℤ)+1) := by
      have h1 : (1:ℤ) ≤ 16^(k+1) := one_le_pow₀ (by norm_num)
      have h2 : (1:ℤ) ≤ (Bd:ℤ)+1 := by have : (0:ℤ) ≤ Bd := Nat.cast_nonneg _; omega
      nlinarith
    push_cast at h; nlinarith [(Nat.cast_nonneg (α := ℤ) k)]
  refine IEnds.mono (IEnds.while (c := Light.k 0 <' v 9)
    (wbA2Inv cx M k W cut sh u0 rb tbl aA side mem0 live0 j hj) ((2*M).choose j)
    (B.C*(wbA2Y M k W cut j+(M+1)^2)+60*(2*M)+200) hI ?_ ?_) ?_ (fun _ _ h => h)
  · intro i σ' r' hi hIi
    have hv9 : σ'.loc 9 = 1 := by
      obtain ⟨⟨y10, hl⟩, -⟩ := hIi
      rw [hl]; simp [wbA2Fr, frame, hi]
    refine ⟨⟨by simp [Expr.Safe]; omega, trivial⟩, ?_, ⟨trivial, trivial⟩, ?_⟩
    · simp [Cond.Holds, Expr.val, hv9]
    · exact wbA2_visit_iends B hB hSuffix hPivot hStep hc hdep hjc hj hi hIi
  · intro σ' r' hIn
    have hv9 : σ'.loc 9 = 0 := by
      obtain ⟨⟨y10, hl⟩, -⟩ := hIn
      rw [hl]; simp [wbA2Fr, frame]
    refine ⟨⟨by simp [Expr.Safe]; omega, trivial⟩, ?_, ⟨trivial, trivial⟩, hIn⟩
    simp [Cond.Holds, Expr.val, hv9]
  · have hc3 : (Light.k 0 <' v 9).cost = 3 := by decide
    rw [hc3]
    obtain ⟨Y, hY⟩ : ∃ Y, Y = B.C*(wbA2Y M k W cut j+(M+1)^2)+60*(2*M)+200 := ⟨_, rfl⟩
    have e1 : B.C*(wbA2Y M k W cut j+(M+1)^2)+60*(2*M)+210 = Y+10 := by omega
    rw [← hY, e1]
    have h1 : (2*M).choose j*(3+1+Y) ≤ (2*M).choose j*(Y+10) := Nat.mul_le_mul_left _ (by omega)
    omega

set_option maxHeartbeats 8000000 in
theorem wbA2_outer_iends (B : WBCh) {base : ℕ} (hB : Installed P (base+4) (B.lib (base+4)))
    (hSuffix : P[base+1]? = some selectorSubsetSuffixBody)
    (hPivot : P[base+2]? = some selectorSubsetPivotBody)
    (hStep : P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)))
    {mem0 : ℕ → ℤ} {live0 : Set ℤ} {cx M k W cut sh u0 rb tbl aA Bd : ℕ} {side : Bool}
    (hc : WBA2Ctx lim mem0 live0 cx M k W cut sh u0 rb tbl aA Bd side)
    (hdep : d + B.depth + 2 ≤ lim.depth) {j : ℕ} (hjc : j < cut)
    {σ : State} {r : Set ℤ} (hI : wbA2Out cx M k W cut sh u0 rb tbl aA side mem0 live0 j σ r) :
    IEnds lim P d (wbA2Outer (base+1) (base+3) (base+4+B.entry)) σ r
      (wbA2Tj B.C M k W cut j)
      (wbA2Out cx M k W cut sh u0 rb tbl aA side mem0 live0 (j+1)) := by
  obtain ⟨⟨y9, y10, hloc⟩, hmem, hlive, hdone⟩ := hI
  obtain ⟨loc, mem⟩ := σ
  simp only at hloc hmem hdone
  subst hloc
  have hj : j ≤ 2*M := by have := hc.hcut2; omega
  have hsw := hc.hsw
  have hArA := hc.hsp
  have hb0 := hc.hblk
  have hcx0 := hc.hcx
  unfold wbArA at hArA
  have hspw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    (by exact_mod_cast hx : (x : ℤ) ≤ lim.space).trans hsw
  have hone : (1 : ℤ) ≤ lim.word := by
    have := hspw 128 (by omega); push_cast at this; linarith
  have hw0 : (0 : ℤ) ≤ lim.word := by linarith
  have hjw : (j : ℤ) ≤ lim.word := by have := hspw j (by omega); exact_mod_cast this
  have hCpos : 0 < (2*M).choose j := Nat.choose_pos hj
  unfold wbA2Outer wbA2Fr wbA2Tj
  refine IEnds.callToThen (l2wc_suffix_imeets (d := d+1) (len := j) (ptr := aA) (first := 0)
    (μ := mem) (r := r) hSuffix (by omega) (by simpa using hjw) hsw hone) ⟨?_, ?_⟩ ?_ (by omega) ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl
    · trivial
    · trivial
    · simpa [Expr.Safe] using hw0
  · simp [Expr.val, frame, setLocal]
  · intro e he
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
    rcases he with rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  · simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  rintro ret μ1 r1 ⟨hv1, hso1, hr1, hd1⟩
  d0set (1 : ℤ)
  have hI0 : wbA2Inv cx M k W cut sh u0 rb tbl aA side mem0 live0 j hj 0
      ⟨frame [(cx : ℤ), cut, sh, u0, aA, ((2*M : ℕ) : ℤ), ((aA+(2*M+4) : ℕ) : ℤ), j,
        ((l2wcPre (2*M) j : ℕ) : ℤ), 1, ret], μ1⟩ r1 := by
    refine ⟨⟨ret, ?_⟩, ?_, ?_, hlive.trans hr1, hd1, ?_, fun g hg => absurd hg (by omega)⟩
    · simp [wbA2Fr, hCpos]
    · intro i hi
      show μ1 (aA+i) = _
      rw [hv1 i hi, selectorSubsetSequence_first hj i hi]; simp
    · intro z hz
      show μ1 z = mem0 z
      rw [hso1 z (by simp only [Outside]; rcases hz with h | h
                     · omega
                     · unfold wbArA at h; omega)]
      exact hmem z hz
    · intro a'' ha'' g'' hg''
      have hP : l2wcPre (2*M) a''+g'' < l2wcPre (2*M) cut := wbA2_pre_lt (by omega) hg''
      have h1 := wbA2_rank_lt hP hc.hu0
      have h2 := Nat.mul_le_mul_right (wbBlk k cut W) h1
      refine wbA2_done_keep (by have := hc.hMk; omega) (by have := hc.hW5; have := hc.hMk; omega)
        hc.hMk hr1 (hdone a'' ha'' g'' hg'') (fun z hz => hso1 z (Or.inl ?_))
      have h3 : l2wcPre (2*M) cut*sh*wbBlk k cut W = (l2wcPre (2*M) cut*sh)*wbBlk k cut W := rfl
      omega
  refine IEnds.seq ((2*M).choose j*(B.C*(wbA2Y M k W cut j+(M+1)^2)+60*(2*M)+210)+4)
    (wbA2_inner_iends B hB hSuffix hPivot hStep hc hdep hjc hj hI0) ?_
    (by simp only [Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega)
  rintro ⟨loc', mem'⟩ r' ⟨⟨y10', hl'⟩, hco', hmem', hlive', hdense', hdone1', hdone2'⟩
  simp only at hl' hmem' hdone1' hdone2'
  subst hl'
  unfold wbA2Fr
  d0set ((j+1 : ℕ) : ℤ)
  refine IEnds.skip ⟨⟨0, y10', ?_⟩, hmem', hlive', ?_⟩
  · rw [wbA2_pre_succ]; simp [wbA2Fr]
  · intro a'' ha'' g'' hg''
    by_cases hjj : a'' = j
    · subst hjj; exact hdone2' g'' hg''
    · exact hdone1' a'' (by omega) g'' hg''

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A2: the clock
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

theorem wbA2_line_eq (M k W cut : ℕ) :
    wbLine M k W cut = ∑ i ∈ range cut, 2*((2*M).choose i*wbA2Y M k W cut i) := by
  unfold wbLine
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  unfold wbA2Y
  ring

theorem wbA2_ball_pos (W cap : ℕ) : 1 ≤ wbBall W cap := by
  unfold wbBall l2wcPre
  calc 1 = W.choose 0 := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun i => W.choose i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.succ_pos _))

theorem wbA2_Y_facts {M k W cut j : ℕ} (hMk : M+1 ≤ k) (hcut1 : 1 ≤ cut) :
    k*(2*k+1) ≤ wbA2Y M k W cut j ∧ (M+1)^2 ≤ wbA2Y M k W cut j := by
  have hk : 1 ≤ k := by omega
  have hb := wbA2_ball_pos W ((M-j)/2*W/k)
  have hq : 1 ≤ wbQ k W+1 := Nat.succ_pos _
  have h1 : k*(2*k+1) ≤ wbA2Y M k W cut j := by
    unfold wbA2Y
    calc k*(2*k+1) = k*1*1*1*(2*k+1) := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl hcut1) hb) hq) le_rfl
  refine ⟨h1, ?_⟩
  have : (M+1)^2 ≤ k*(2*k+1) := by nlinarith
  omega

theorem wbA2_term {CB M k W cut j : ℕ} (hMk : M+1 ≤ k) (hcut1 : 1 ≤ cut) (hj : j ≤ 2*M) :
    3+1+wbA2Tj CB M k W cut j ≤ (CB+78)*(2*((2*M).choose j*wbA2Y M k W cut j)) := by
  obtain ⟨hY1, hY2⟩ := wbA2_Y_facts (W := W) (j := j) hMk hcut1
  have hk : 1 ≤ k := by omega
  have hch : 1 ≤ (2*M).choose j := Nat.choose_pos hj
  obtain ⟨Y, hY⟩ : ∃ Y, Y = wbA2Y M k W cut j := ⟨_, rfl⟩
  obtain ⟨ch, hch'⟩ : ∃ ch, ch = (2*M).choose j := ⟨_, rfl⟩
  rw [← hY] at hY1 hY2 ⊢
  rw [← hch'] at hch ⊢
  unfold wbA2Tj
  rw [← hY, ← hch']
  have h3k : 3*k ≤ k*(2*k+1) := by nlinarith
  have h1 : 120*M+210 ≤ 110*Y := by nlinarith
  have h2 : 32*M+104 ≤ 46*Y := by nlinarith
  have h4 : ch*(CB*(Y+(M+1)^2)+60*(2*M)+210) ≤ ch*(CB*(2*Y)+110*Y) := by
    apply Nat.mul_le_mul_left
    have : CB*(Y+(M+1)^2) ≤ CB*(2*Y) := Nat.mul_le_mul_left _ (by omega)
    omega
  have h5 : 46*Y ≤ ch*(46*Y) := Nat.le_mul_of_pos_left _ (by omega)
  have e : (CB+78)*(2*(ch*Y)) = ch*(CB*(2*Y)+110*Y)+ch*(46*Y) := by ring
  rw [e]
  omega

theorem wbA2_time (CB M k W cut : ℕ) (hMk : M+1 ≤ k) (hcut1 : 1 ≤ cut) (hcut2 : cut ≤ 2*M+1) :
    ∑ i ∈ range cut, (3+1+wbA2Tj CB M k W cut i)+(3+1)+100 ≤ (CB+200)*(wbLine M k W cut+1) := by
  have hsum : ∑ i ∈ range cut, (3+1+wbA2Tj CB M k W cut i) ≤ (CB+78)*wbLine M k W cut := by
    rw [wbA2_line_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi => wbA2_term hMk hcut1 (by have := Finset.mem_range.mp hi; omega)
  have hL : 1 ≤ wbLine M k W cut := by
    rw [wbA2_line_eq]
    have h0 : 0 ∈ range cut := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum (f := fun i => 2*((2*M).choose i*wbA2Y M k W cut i))
      (fun _ _ => Nat.zero_le _) h0
    have hY := (wbA2_Y_facts (W := W) (j := 0) hMk hcut1).1
    simp only [Nat.choose_zero_right, one_mul] at this
    have : 1 ≤ k*(2*k+1) := Nat.mul_pos (by omega) (by omega)
    omega
  have e : (CB+200)*(wbLine M k W cut+1) = (CB+200)*wbLine M k W cut+(CB+200) := by ring
  have : (CB+78)*wbLine M k W cut ≤ (CB+200)*wbLine M k W cut := Nat.mul_le_mul_right _ (by omega)
  omega

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A2: the whole visitor
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter ThreeSumApsp.WordRam Finset

noncomputable section

set_option hygiene false in
/-- One load of a context word. -/
macro "a2ld " i:term:max z:term:max hb:term:max : tactic =>
  `(tactic| (refine IEnds.setToThen $z (wbA2_ldi hc (l := _) (by gsimp [h00]) hmu0 subset_rfl (i := $i) (by omega) (by omega) $z (fun h => by simp [wbCxList]) $hb).1 (wbA2_ldi hc (l := _) (by gsimp [h00]) hmu0 subset_rfl (i := $i) (by omega) (by omega) $z (fun h => by simp [wbCxList]) $hb).2 (by simp [Expr.cost] <;> omega) ?_))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbA2_whileSum {σ : State} {r : Set ℤ} {c : Cond} {s : Stmt} {Q : State → Set ℤ → Prop}
    (I : ℕ → State → Set ℤ → Prop) (n : ℕ) (b : ℕ → ℕ) (hI : I 0 σ r)
    (hs : ∀ i σ r, i < n → I i σ r → c.Safe lim σ ∧ c.Holds σ ∧
      OracleNativeConditionReads σ r c ∧ IEnds lim P d s σ r (b i) (I (i+1)))
    (hn : ∀ σ r, I n σ r → c.Safe lim σ ∧ ¬ c.Holds σ ∧ OracleNativeConditionReads σ r c ∧
      Q σ r) :
    IEnds lim P d (.while c s) σ r ((∑ i ∈ Finset.range n, (c.cost+1+b i))+(c.cost+1)) Q := by
  have aux : ∀ j i σ r, i+j = n → I i σ r →
      IEnds lim P d (.while c s) σ r ((∑ q ∈ Finset.range j, (c.cost+1+b (i+q)))+(c.cost+1)) Q := by
    intro j
    induction j with
    | zero =>
      intro i σ r hij hi
      obtain rfl : i = n := by omega
      obtain ⟨h1, h2, h3, h4⟩ := hn σ r hi
      exact ⟨σ, _, r, .whileFalse h1 h2 h3, by rw [Finset.sum_range_zero]; omega, h4⟩
    | succ j ih =>
      intro i σ r hij hi
      obtain ⟨h1, h2, h3, σ', k₁, r', he₁, hk₁, hi'⟩ := hs i σ r (by omega) hi
      obtain ⟨σ'', k₂, r'', he₂, hk₂, hq⟩ := ih (i+1) σ' r' (by omega) hi'
      refine ⟨σ'', _, r'', .whileTrue h1 h2 h3 he₁ he₂, ?_, hq⟩
      rw [Finset.sum_range_succ', Finset.sum_congr rfl (fun q _ => by rw [show i+(q+1) = i+1+q by omega] :
        ∀ q ∈ Finset.range j, (c.cost+1+b (i+(q+1))) = (c.cost+1+b (i+1+q)))]
      simp only [Nat.add_zero]
      omega
  have := aux n 0 σ r (by omega) hI
  simpa only [Nat.zero_add] using this

/-- A load of a context word. -/
theorem wbA2_ldi {mem0 : ℕ → ℤ} {live0 : Set ℤ} {cx M k W cut sh u0 rb tbl aA Bd : ℕ} {side : Bool}
    (hc : WBA2Ctx lim mem0 live0 cx M k W cut sh u0 rb tbl aA Bd side) {l : List ℤ} {μ : ℕ → ℤ}
    {r : Set ℤ} (hl : frame l 0 = cx) (hmu : ∀ z < tbl, μ z = mem0 z) (hr : live0 ⊆ r) {i : ℕ}
    (hi : 1 ≤ i) (hi15 : i < 15) (zv : ℤ)
    (hzv : ∀ h : i < (wbCxList M k W cut sh u0 side rb tbl aA).length,
      (wbCxList M k W cut sh u0 side rb tbl aA)[i] = zv) (hw : |zv| ≤ lim.word) :
    (Light.M (v 0 +' Light.k i)).Gives lim ⟨frame l, μ⟩ zv ∧
      OracleNativeExpressionReads ⟨frame l, μ⟩ r (Light.M (v 0 +' Light.k i)) := by
  have hcx := hc.hcx
  have hb := hc.hblk
  have hsp := hc.hsp
  have hlen : i < (wbCxList M k W cut sh u0 side rb tbl aA).length := by simp [wbCxList]; omega
  refine wbb_ld (cx := cx) (i := i) hl (by unfold wbArA at hsp; omega) hc.hsw ?_ hw ?_
  · rw [hmu _ (by omega), hc.hSeg i hlen]; exact hzv hlen
  · have := hc.hDense i (by omega) (by omega)
    exact hr (by push_cast; exact_mod_cast this)

set_option maxHeartbeats 8000000 in
theorem wbA2_main_iends (B : WBCh) {base : ℕ} (hB : Installed P (base+4) (B.lib (base+4)))
    (hSuffix : P[base+1]? = some selectorSubsetSuffixBody)
    (hPivot : P[base+2]? = some selectorSubsetPivotBody)
    (hStep : P[base+3]? = some (selectorSubsetStepBody (base+2) (base+1)))
    {mem0 : ℕ → ℤ} {live0 : Set ℤ} {cx M k W cut sh u0 rb tbl aA Bd : ℕ} {side : Bool}
    (hc : WBA2Ctx lim mem0 live0 cx M k W cut sh u0 rb tbl aA Bd side)
    (hdep : d + B.depth + 2 ≤ lim.depth) :
    IEnds lim P d (wbA2Body (base+1) (base+3) (base+4+B.entry)) ⟨frame [(cx : ℤ)], mem0⟩ live0
      (∑ i ∈ range cut, (3+1+wbA2Tj B.C M k W cut i)+(3+1)+100)
      (fun σ' r' => live0 ⊆ r' ∧ (∀ z, (z < tbl ∨ aA+wbArA M k W ≤ z) → σ'.mem z = mem0 z) ∧
        ∀ a' < cut, ∀ g < (2*M).choose a', wbA2Done mem0 σ'.mem r' M k W cut sh u0 rb tbl side a' g) := by
  have hsw := hc.hsw
  have hcx := hc.hcx
  have hb0 := hc.hblk
  have hsp := hc.hsp
  have hcut1 := hc.hcut1
  have hcut2 := hc.hcut2
  have hu0 := hc.hu0
  have hArA : aA+(2*M+4) ≤ lim.space := by unfold wbArA at hsp; omega
  have hspw : ∀ x : ℕ, x ≤ lim.space → (x : ℤ) ≤ lim.word := fun x hx =>
    (by exact_mod_cast hx : (x : ℤ) ≤ lim.space).trans hsw
  have hv : ∀ x : ℕ, x ≤ lim.space → |(x : ℤ)| ≤ lim.word := fun x hx => by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact hspw x hx
  have hone : (1 : ℤ) ≤ lim.word := by
    have := hspw 128 (by omega); push_cast at this; linarith
  have hw0 : (0 : ℤ) ≤ lim.word := by linarith
  have hPpos : 1 ≤ l2wcPre (2*M) cut := by
    unfold l2wcPre
    calc 1 = (2*M).choose 0 := by simp
      _ ≤ _ := Finset.single_le_sum (f := fun i => (2*M).choose i) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
  have hblkpos : 1 ≤ wbBlk k cut W := by
    unfold wbBlk
    have : 1 ≤ 4^(2*k) := Nat.one_le_pow _ _ (by norm_num)
    have : 1 ≤ 2^W := Nat.one_le_pow _ _ (by norm_num)
    have h1 : 1 ≤ k*4^(2*k) := Nat.mul_pos (by have := hc.hMk; omega) (by omega)
    have h2 : 1 ≤ k*4^(2*k)*cut := Nat.mul_pos h1 (by omega)
    exact Nat.mul_pos h2 (by omega)
  have hsh : sh ≤ aA := by
    have h1 : 1 ≤ wbBlk k cut W := hblkpos
    have h2 : sh ≤ l2wcPre (2*M) cut*sh := Nat.le_mul_of_pos_left _ hPpos
    have h3 : l2wcPre (2*M) cut*sh ≤ l2wcPre (2*M) cut*sh*wbBlk k cut W := Nat.le_mul_of_pos_right _ h1
    omega
  have h00 : frame [(cx : ℤ)] 0 = cx := rfl
  have hmu0 : ∀ z < tbl, mem0 z = mem0 z := fun _ _ => rfl
  unfold wbA2Body
  a2ld 3 (cut : ℤ) (hv _ (by omega))
  a2ld 4 (sh : ℤ) (hv _ (by omega))
  a2ld 5 (u0 : ℤ) (hv _ (by omega))
  a2ld 9 (aA : ℤ) (hv _ (by omega))
  a2ld 14 ((2*M : ℕ) : ℤ) (hv _ (by omega))
  have hAw : ((aA+(2*M+4) : ℕ) : ℤ) ≤ lim.word := hspw _ hArA
  d0set ((aA+(2*M+4) : ℕ) : ℤ)
  d0set (0 : ℤ)
  d0set (0 : ℤ)
  have hO0 : wbA2Out cx M k W cut sh u0 rb tbl aA side mem0 live0 0
      ⟨frame [(cx : ℤ), cut, sh, u0, aA, ((2*M : ℕ) : ℤ), ((aA+(2*M+4) : ℕ) : ℤ), 0, 0], mem0⟩ live0 :=
    ⟨⟨0, 0, by
      simp [wbA2Fr, l2wcPre]
      first | exact frame_append_zeros _ 2 | exact (frame_append_zeros _ 2).symm⟩, fun z _ => rfl, subset_rfl, fun a ha => absurd ha (by omega)⟩
  have hc3 : (v 7 <' v 1).cost = 3 := by decide
  refine IEnds.seq (∑ i ∈ range cut, (3+1+wbA2Tj B.C M k W cut i)+(3+1))
    (IEnds.mono (wbA2_whileSum (c := v 7 <' v 1)
      (Q := wbA2Out cx M k W cut sh u0 rb tbl aA side mem0 live0 cut)
      (wbA2Out cx M k W cut sh u0 rb tbl aA side mem0 live0) cut (fun i => wbA2Tj B.C M k W cut i)
      hO0 ?_ ?_) ?_ (fun _ _ h => h)) ?_ ?_
  · intro i σ' r' hi hO
    have hv : σ'.loc 7 = i ∧ σ'.loc 1 = cut := by
      obtain ⟨⟨y9, y10, hl⟩, -⟩ := hO
      rw [hl]; simp [wbA2Fr, frame]
    refine ⟨⟨trivial, trivial⟩, ?_, by simp [OracleNativeConditionReads, OracleNativeExpressionReads], ?_⟩
    · simp only [Cond.Holds, Expr.val, hv.1, hv.2]
      exact_mod_cast hi
    · exact wbA2_outer_iends B hB hSuffix hPivot hStep hc hdep hi hO
  · intro σ' r' hO
    have hv : σ'.loc 7 = cut ∧ σ'.loc 1 = cut := by
      obtain ⟨⟨y9, y10, hl⟩, -⟩ := hO
      rw [hl]; simp [wbA2Fr, frame]
    refine ⟨⟨trivial, trivial⟩, ?_, by simp [OracleNativeConditionReads, OracleNativeExpressionReads], hO⟩
    simp only [Cond.Holds, Expr.val, hv.1, hv.2]
    exact lt_irrefl _
  · rw [hc3]
  · rintro ⟨loc', mem'⟩ r' ⟨⟨y9, y10, hl'⟩, hmem', hlive', hdone'⟩
    simp only at hl' hmem' hdone'
    subst hl'
    unfold wbA2Fr
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]) ?_
    exact ⟨hlive', hmem', fun a' ha' g hg => hdone' a' ha' g hg⟩
  · simp only [Expr.cost]
    omega

/-- (A2) The graded channel visitor. -/
theorem frontierL2WBVO_all_of_done : stub_pi% @frontierL2WBVO_all_of.stmt := by
  intro B
  refine ⟨{ lib := wbA2Lib B, entry := 0, C := B.C+200, depth := B.depth+2, spec := ?_ }⟩
  intro base P hInst lim d mem live cx M k W cut sh u0 rb tbl aA Bd side hSeg hDense hMat hM hMk hW5
    hcut1 hcut2 hu0 hroots hrb hcx hblk hsp hdep hsw hwd
  obtain ⟨hb0, hS1, hS2, hS3, hB⟩ := wbA2Lib_installed B hInst
  refine IMeets.of_body hb0 ?_
  have hc : WBA2Ctx lim mem live cx M k W cut sh u0 rb tbl aA Bd side :=
    ⟨hSeg, hDense, hMat, hM, hMk, hW5, hcut1, hcut2, hu0, hroots, hrb, hcx, hblk, hsp, hsw, hwd⟩
  refine IEnds.mono (wbA2_main_iends B hB hS1 hS2 hS3 hc (by omega)) ?_ (fun σ' r' h => h)
  have := wbA2_time B.C M k W cut hMk hcut1 hcut2
  have e : 3 + 1 + 100 = 104 := rfl
  omega

end

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A1: the Pascal rounds
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- Memory of the table after `t` cells of round `i` (registers `0 base, 1 W, 2 i, 3 j, 4 cur, 5 prev`). -/
def wbA1Row (base W i t : ℕ) (μ : ℕ → ℤ) : ℕ → ℤ := fun z =>
  if base ≤ z ∧ z < base+W+1 then
    (if z-base < t then (wbA1Ball (i+1) (z-base) : ℤ) else (wbA1Ball i (z-base) : ℤ))
  else μ z

/-- One cell of a round. -/
def wbA1PIn : Stmt :=
  .set 4 (M (v 0 +' v 3)) ;; .store (v 0 +' v 3) (v 4 +' v 5) ;; .set 5 (v 4)

/-- One round: the row `i ↦ i+1`. -/
def wbA1PRow : Stmt := Stmt.for 3 (v 1 +' k 1) wbA1PIn

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbA1_pin_iends {σ : State} {r : Set ℤ} {base W i j : ℕ} {μ0 : ℕ → ℤ}
    (hj : j < W+1) (hi : i < W) (l0 : σ.loc 0 = base) (l3 : σ.loc 3 = j)
    (l5 : σ.loc 5 = if j = 0 then 0 else (wbA1Ball i (j-1) : ℤ))
    (hm : σ.mem = wbA1Row base W i j μ0) (hL : ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r)
    (hsp : base+W+1 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h2 : ((2^W : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d wbA1PIn σ r 14 fun σ' r' =>
      σ'.loc 3 = σ.loc 3 ∧ (∀ x, x ≠ 4 → x ≠ 5 → σ'.loc x = σ.loc x) ∧
      σ'.loc 5 = (wbA1Ball i j : ℤ) ∧ σ'.mem = wbA1Row base W i (j+1) μ0 ∧ r' = r := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hAj : wbA1Ball i j ≤ 2^W := (wbA1Ball_le i j).trans (Nat.pow_le_pow_right (by norm_num) hi.le)
  have hAj' : wbA1Ball i (j-1) ≤ 2^W :=
    (wbA1Ball_le i _).trans (Nat.pow_le_pow_right (by norm_num) hi.le)
  have hAs : wbA1Ball (i+1) j ≤ 2^W :=
    (wbA1Ball_le (i+1) j).trans (Nat.pow_le_pow_right (by norm_num) hi)
  have hcell : σ.mem (base+j) = (wbA1Ball i j : ℤ) := by
    rw [hm]; simp [wbA1Row, show base ≤ base+j by omega, show base+j < base+W+1 by omega]
  have hAjW : (wbA1Ball i j : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hAj) h2
  have hAjW' : (wbA1Ball i (j-1) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hAj') h2
  have hAsW : (wbA1Ball (i+1) j : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hAs) h2
  have hbj : ((base+j : ℕ) : ℤ) ≤ lim.word := hW _ (by omega)
  have hprev : σ.loc 5 ≤ lim.word ∧ 0 ≤ σ.loc 5 := by
    rw [l5]; split_ifs
    · exact ⟨by simpa using le_trans (Int.natCast_nonneg _) hAjW, le_rfl⟩
    · exact ⟨hAjW', by positivity⟩
  have hb0 : (0:ℤ) ≤ base+j := by positivity
  have hbjZ : (base:ℤ)+j ≤ lim.word := by exact_mod_cast hbj
  have hbs : ((base:ℤ)+j) < lim.space := by exact_mod_cast (by omega : base+j < lim.space)
  have hmemj : ((base:ℤ)+j) ∈ r := by exact_mod_cast hL j (by omega)
  have hpv : (σ.loc 5) = (if j = 0 then 0 else (wbA1Ball i (j-1) : ℤ)) := l5
  have hnew : (if j = 0 then (0:ℤ) else (wbA1Ball i (j-1) : ℤ)) + (wbA1Ball i j : ℤ) =
      (wbA1Ball (i+1) j : ℤ) := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp [wbA1Ball_zero_right]
    · obtain ⟨j', rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      rw [wbA1Ball_succ]; push_cast; ring
  unfold wbA1PIn
  refine IEnds.setAtThen' (wbA1Ball i j : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
  · lp_side [l0, l3, hcell]
  · simp [Expr.val, l0, l3]; exact hcell
  · simp [OracleNativeExpressionReads, Expr.val, l0, l3]; exact hmemj
  obtain ⟨σ1, h1⟩ : ∃ σ1 : State, σ1 = ⟨Function.update σ.loc 4 (wbA1Ball i j : ℤ), σ.mem⟩ := ⟨_, rfl⟩
  rw [← h1]
  have m0 : σ1.loc 0 = base := by simp [h1, l0]
  have m3 : σ1.loc 3 = j := by simp [h1, l3]
  have m4 : σ1.loc 4 = (wbA1Ball i j : ℤ) := by simp [h1]
  have m5 : σ1.loc 5 = σ.loc 5 := by simp [h1]
  have mm : σ1.mem = σ.mem := by simp [h1]
  have hsum : (σ1.loc 4 + σ1.loc 5) = (wbA1Ball (i+1) j : ℤ) := by rw [m4, m5, hpv]; rw [add_comm]; exact hnew
  refine IEnds.storeThen (base+j) (wbA1Ball (i+1) j : ℤ) ?_ ?_ ?_ ?_ (by omega) ?_ ?_ (by simp [Expr.cost]) ?_
  · lp_side [m0, m3]
  · simp [Expr.val, Op.eval, m0, m3]
  · simp [Expr.Safe, Expr.val, Op.eval, m4, m5]
    have hs2 : (wbA1Ball i j : ℤ) + σ.loc 5 = (wbA1Ball (i+1) j : ℤ) := by simpa [m4, m5] using hsum
    rw [hs2, abs_of_nonneg (by positivity)]; exact hAsW
  · simp [Expr.val, Op.eval]; exact hsum
  · simp [OracleNativeExpressionReads]
  · simp [OracleNativeExpressionReads]
  refine IEnds.set (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads])
    (by simp [Expr.cost]) ?_
  have hins : insert (((base+j : ℕ)) : ℤ) r = r := Set.insert_eq_of_mem (hL j (by omega))
  rw [hins]
  refine ⟨?_, fun x hx4 hx5 => ?_, ?_, ?_, rfl⟩
  · simp [m3, l3]
  · simp [Function.update_apply, hx5, hx4, h1]
  · simp [m4]
  · funext z
    simp only [mm, hm, Function.update_apply, wbA1Row]
    by_cases hz : z = base+j
    · subst hz; simp; intro h; omega
    · rw [if_neg hz]
      by_cases hz2 : base ≤ z ∧ z < base+W+1
      · rw [if_pos hz2, if_pos hz2]
        have : (z-base < j) ↔ (z-base < j+1) := by omega
        by_cases hlt : z-base < j
        · rw [if_pos hlt, if_pos (by omega)]
        · rw [if_neg hlt, if_neg (by omega)]
      · rw [if_neg hz2, if_neg hz2]

theorem wbA1_row_iends {σ : State} {r : Set ℤ} {base W i : ℕ} {μ0 : ℕ → ℤ}
    (hi : i < W) (l0 : σ.loc 0 = base) (l1 : σ.loc 1 = W) (l5 : σ.loc 5 = 0)
    (hm : σ.mem = wbA1Row base W i 0 μ0) (hL : ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r)
    (hsp : base+W+1 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h2 : ((2^W : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d wbA1PRow σ r (24*(W+1)+8) fun σ' r' =>
      (∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → σ'.loc x = σ.loc x) ∧
      σ'.mem = wbA1Row base W i (W+1) μ0 ∧ r' = r := by
  have hW1 : ((W+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : W+1 ≤ lim.space)) hsw
  unfold wbA1PRow
  refine IEnds.for (σ := σ) (r := r) (i := 3) (hi := v 1 +' k 1) (body := wbA1PIn)
    (fun j σ1 r1 => σ1.loc 0 = base ∧ σ1.loc 1 = W ∧
      σ1.loc 5 = (if j = 0 then 0 else (wbA1Ball i (j-1) : ℤ)) ∧
      σ1.mem = wbA1Row base W i j μ0 ∧ r1 = r ∧ ∀ x, x ≠ 3 → x ≠ 4 → x ≠ 5 → σ1.loc x = σ.loc x)
    (W+1) 14 ?_ ?_ ?_ ?_ hW1 (by simp [Expr.cost]; omega)
  · refine ⟨by simp [l0], by simp [l1], by simp [l5], by simpa using hm, rfl, fun x hx _ _ => ?_⟩
    simp [Function.update_apply, hx]
  · rintro j σ1 r1 hj hl3 ⟨h0, h1, h5, hm1, rfl, hfr⟩
    refine (wbA1_pin_iends (σ := σ1) (r := r1) (base := base) (W := W) (i := i) (j := j) hj hi h0 hl3
      h5 hm1 hL hsp hsw h2).mono le_rfl ?_
    rintro σ' r' ⟨e3, hx, e5, em, rfl⟩
    refine ⟨by rw [e3, hl3], ?_, ?_, ?_, ?_, rfl, ?_⟩
    · simp [hx 0 (by norm_num) (by norm_num), h0]
    · simp [hx 1 (by norm_num) (by norm_num), h1]
    · simp [e5]
    · exact em
    · intro x hx3 hx4 hx5
      simp [Function.update_apply, hx3, hx x hx4 hx5, hfr x hx3 hx4 hx5]
  · rintro σ1 r1 hl3 ⟨h0, h1, h5, hm1, rfl, hfr⟩
    exact ⟨hfr, hm1, rfl⟩
  · rintro j σ1 r1 hj hl3 ⟨h0, h1, h5, hm1, rfl, hfr⟩
    refine ⟨?_, ?_, ⟨trivial, trivial⟩⟩
    · have hW1' : (W : ℤ)+1 ≤ lim.word := by exact_mod_cast hW1
      have h1w : (1 : ℤ) ≤ lim.word := by omega
      simp only [Expr.Safe, Expr.val, Op.eval, h1]
      refine ⟨trivial, ?_, ?_⟩
      · exact_mod_cast h1w
      · rw [abs_of_nonneg (by positivity)]; exact hW1'
    · simp [Expr.val, Op.eval, h1]

theorem wbA1Row_wrap (base W i : ℕ) (μ0 : ℕ → ℤ) :
    wbA1Row base W i (W+1) μ0 = wbA1Row base W (i+1) 0 μ0 := by
  funext z
  unfold wbA1Row
  by_cases hz : base ≤ z ∧ z < base+W+1
  · rw [if_pos hz, if_pos hz, if_pos (by omega), if_neg (by omega)]
  · rw [if_neg hz, if_neg hz]

end

/-- The Pascal procedure `[base, W]`: the table `j ↦ wbA1Ball W j` at `base`. -/
def wbA1PBody (pF : ℕ) : Stmt :=
  .call pF [v 0, v 1 +' k 1, k 1] 6 ;; Stmt.for 2 (v 1) (.set 5 (k 0) ;; wbA1PRow)

def wbA1PascalTime (W : ℕ) : ℕ := 24*W*W+55*W+32

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbA1_pascal_imeets {p pF base W : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hP : P[p]? = some (wbA1PBody pF)) (hF : P[pF]? = some fillBody) (hd : d < lim.depth)
    (hsp : base+W+1 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (h2 : ((2^W : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(base : ℤ), (W : ℤ)] μ r (wbA1PascalTime W) fun _ μ' r' =>
      (∀ q ≤ W, μ' (base+q) = (wbA1Ball W q : ℤ)) ∧
      (∀ z, (z < base ∨ base+W+1 ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
      ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r' := by
  refine IMeets.of_body hP ?_
  unfold wbA1PBody
  have hW1 : ((W+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : W+1 ≤ lim.space)) hsw
  have hbW : (base : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : base ≤ lim.space)) hsw
  have h1w : (1 : ℤ) ≤ lim.word := by omega
  refine IEnds.callThen (vals := [(base : ℤ), ((W+1 : ℕ) : ℤ), 1]) (T' := fillTime (W+1))
    (R := fun _ μ' r' => (∀ i < W+1, μ' (base+i) = 1) ∧ SameOutside μ μ' base (W+1) ∧ r ⊆ r' ∧
        oracleLightDenseSpan r' base (W+1)) ?_ ?_ ?_ ?_ hd ?_ ?_
  · exact fill_imeets hF hsw (by omega)
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · trivial
    · simp only [Expr.Safe, Expr.val, Op.eval, frame]
      refine ⟨trivial, ?_, ?_⟩
      · exact_mod_cast h1w
      · simp; rw [abs_of_nonneg (by positivity)]; exact_mod_cast hW1
    · simpa [Expr.Safe] using h1w
  · simp [Expr.val, frame]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp [OracleNativeExpressionReads]
  · simp [Expr.cost, wbA1PascalTime, fillTime]; nlinarith
  · rintro ret μ1 r1 ⟨hfill, hso, hr1, hspan⟩
    have hL : ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r1 := fun q hq => by
      have := hspan q (by positivity) (by push_cast; exact_mod_cast Nat.lt_succ_of_le hq)
      simpa using this
    have hm0 : μ1 = wbA1Row base W 0 0 μ1 := by
      funext z
      unfold wbA1Row
      by_cases hz : base ≤ z ∧ z < base+W+1
      · rw [if_pos hz, if_neg (by omega)]
        have := hfill (z-base) (by omega)
        rw [show base+(z-base) = z by omega] at this
        rw [this, wbA1Ball_zero_left]; simp
      · rw [if_neg hz]
    have hmid : ∀ (σ1 : State), σ1.loc 0 = base → σ1.loc 1 = W → σ1.mem = μ1 →
      IEnds lim P d (Stmt.for 2 (v 1) (.set 5 (k 0) ;; wbA1PRow)) σ1 r1
        (24*W*W+42*W+6) fun σ' r' =>
        (∀ q ≤ W, σ'.mem (base+q) = (wbA1Ball W q : ℤ)) ∧
        (∀ z, (z < base ∨ base+W+1 ≤ z) → σ'.mem z = μ1 z) ∧ r1 ⊆ r' ∧
        ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r' := by
      intro σ1 l0 l1 hmem
      have hWl : (W : ℤ) ≤ lim.word := by push_cast at hW1; omega
      refine IEnds.for (σ := σ1) (r := r1) (i := 2) (hi := v 1) (body := .set 5 (k 0) ;; wbA1PRow)
        (fun i σ r' => σ.loc 0 = base ∧ σ.loc 1 = W ∧ σ.mem = wbA1Row base W i 0 μ1 ∧ r' = r1)
        W (24*(W+1)+10) ?_ ?_ ?_ ?_ ?_ ?_
      · refine ⟨by simp [l0], by simp [l1], ?_, rfl⟩
        simp [hmem]; exact hm0
      · rintro i σ r' hi hl2 ⟨h0, h1, hm, hr⟩
        have hL' : ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r' := hr ▸ hL
        refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val])
          (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]) ?_
        refine (wbA1_row_iends (σ := ⟨Function.update σ.loc 5 0, σ.mem⟩) (r := r') (base := base) (W := W)
          (i := i) (μ0 := μ1) hi (by simpa using h0) (by simpa using h1) (by simp) (by simpa using hm)
          hL' hsp hsw h2).mono (by simp [Expr.cost]) ?_
        rintro σ' r'' ⟨hx, hmm, hr''⟩
        refine ⟨?_, ?_, ?_, ?_, hr''.trans hr⟩
        · have := hx 2 (by norm_num) (by norm_num) (by norm_num)
          simpa [hl2] using this
        · have := hx 0 (by norm_num) (by norm_num) (by norm_num)
          simpa [h0] using this
        · have := hx 1 (by norm_num) (by norm_num) (by norm_num)
          simpa [h1] using this
        · rw [hmm, wbA1Row_wrap]
      · rintro σ r' hl2 ⟨h0, h1, hm, hr⟩
        subst hr
        refine ⟨fun q hq => ?_, fun z hz => ?_, subset_rfl, hL⟩
        · rw [hm]; simp [wbA1Row, show base ≤ base+q by omega, show base+q < base+W+1 by omega]
        · have hz' : ¬ (base ≤ z ∧ z < base+W+1) := by omega
          rw [hm]; simp only [wbA1Row, if_neg hz']
      · rintro j σ r' hj hl2 ⟨h0, h1, hm, hr⟩
        refine ⟨by simp [Expr.Safe], by simp [Expr.val, h1], by simp [OracleNativeExpressionReads]⟩
      · exact hWl
      · simp [Expr.cost]; try nlinarith

    refine ((hmid ⟨Function.update (frame [(base : ℤ), (W : ℤ)]) 6 ret, μ1⟩ (by simp [frame])
      (by simp [frame]) rfl).mono ?_ ?_)
    · simp only [wbA1PascalTime, fillTime, List.map, List.sum_cons, List.sum_nil, Expr.cost]; omega
    · rintro σ' r' ⟨a, b, c, e⟩
      refine ⟨a, fun z hz => ?_, hr1.trans c, e⟩
      rw [b z hz]
      exact (hso z (by unfold Outside; omega))

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A1: the inner-size table `itab`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam Finset

noncomputable section

/-- Frame `[itab, base, M2, W, k]`; round: `cap := rem*W/k ; itab[rem] := table[cap]`. -/
def wbA1IBody (pDiv : ℕ) : Stmt :=
  Stmt.for 5 (v 2 +' k 1)
    (.call pDiv [v 5 *' v 3, v 4] 6 ;; .store (v 0 +' v 5) (M (v 1 +' v 6)))

/-- Memory of the itab after `j` entries. -/
def wbA1ITab (itab W k j : ℕ) (μ : ℕ → ℤ) : ℕ → ℤ := fun z =>
  if itab ≤ z ∧ z < itab+j then (wbA1Ball W ((z-itab)*W/k) : ℤ) else μ z

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbA1_iround {σ : State} {r : Set ℤ} {pDiv itab base M2 W k j : ℕ} {μ0 : ℕ → ℤ}
    (hD : P[pDiv]? = some l2wbvDivBody) (hd : d < lim.depth)
    (hj : j ≤ M2) (hM2 : M2 ≤ k) (hk : 0 < k) (hdis : itab+M2+1 ≤ base) (hsp : base+W+1 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((M2*W+k+1 : ℕ) : ℤ) ≤ lim.word)
    (l0 : σ.loc 0 = itab) (l1 : σ.loc 1 = base) (l3 : σ.loc 3 = W) (l4 : σ.loc 4 = k)
    (l5 : σ.loc 5 = j) (hm : σ.mem = wbA1ITab itab W k j μ0)
    (hB : ∀ q ≤ W, μ0 (base+q) = (wbA1Ball W q : ℤ))
    (hL : ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r) :
    IEnds lim P d (.call pDiv [v 5 *' v 3, v 4] 6 ;; .store (v 0 +' v 5) (M (v 1 +' v 6))) σ r
      (14*W+34) fun σ' r' =>
      (∀ x, x ≠ 6 → σ'.loc x = σ.loc x) ∧ σ'.mem = wbA1ITab itab W k (j+1) μ0 ∧
      r ⊆ r' ∧ ((itab+j : ℕ) : ℤ) ∈ r' ∧ r' = insert ((itab+j : ℕ) : ℤ) r := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hjW : j*W ≤ M2*W := Nat.mul_le_mul_right _ hj
  have hcap : j*W/k ≤ W := Nat.div_le_of_le_mul (by nlinarith)
  have hcw : (j*W+k+1 : ℕ) ≤ M2*W+k+1 := by omega
  have hw' : ((j*W+k+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hcw) hw
  have hdiv := l2wbv_div_imeets (lim := lim) (P := P) (d := d+1) hD (μ := σ.mem) (r := r)
    (a := j*W) (dv := k) hw'
  refine IEnds.callThen (vals := [((j*W : ℕ) : ℤ), (k : ℤ)]) (T' := l2wbvDivTime (j*W/k))
    (R := fun ret μ' r' => ret = ((j*W/k : ℕ) : ℤ) ∧ μ' = σ.mem ∧ r' = r) hdiv ?_ ?_ ?_ hd ?_ ?_
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    have hjw : ((j*W : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : j*W ≤ M2*W+k+1)) hw
    have hkw : (k : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : k ≤ M2*W+k+1)) hw
    rcases he with rfl | rfl
    · simp only [Expr.Safe, Expr.val, Op.eval, l3, l5]
      refine ⟨trivial, trivial, ?_⟩
      rw [abs_of_nonneg (by positivity)]; push_cast at hjw; exact hjw
    · trivial
  · simp [Expr.val, l3, l4, l5]
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> simp [OracleNativeExpressionReads]
  · simp [Expr.cost, l2wbvDivTime]; nlinarith
  · rintro ret μ1 r1 ⟨hret, hμ, hr⟩
    subst hret hμ
    rw [hr]
    set cp := j*W/k with hcp
    clear_value cp
    obtain ⟨σ1, h1⟩ : ∃ σ1 : State, σ1 = ⟨Function.update σ.loc 6 ((cp : ℕ) : ℤ), σ.mem⟩ := ⟨_, rfl⟩
    rw [← h1]
    have m0 : σ1.loc 0 = itab := by simp [h1, l0]
    have m1 : σ1.loc 1 = base := by simp [h1, l1]
    have m5 : σ1.loc 5 = j := by simp [h1, l5]
    have m6 : σ1.loc 6 = ((cp : ℕ) : ℤ) := by simp [h1]
    have mm : σ1.mem = σ.mem := by simp [h1]
    have hcell : σ.mem (base+cp) = (wbA1Ball W (cp) : ℤ) := by
      rw [hm]; unfold wbA1ITab; rw [if_neg (show ¬ (itab ≤ base+cp ∧ base+cp < itab+j) by omega)]; exact hB _ hcap
    have hit : ((itab+j : ℕ) : ℤ) ≤ lim.word := hW _ (by omega)
    have hbq : ((base+cp : ℕ) : ℤ) ≤ lim.word := hW _ (by omega)
    refine IEnds.mono (T := 8) (IEnds.store (a := v 0 +' v 5) (e := M (v 1 +' v 6))
      (Q := fun σ' r' => σ' = ⟨σ1.loc, Function.update σ1.mem (itab+j) (wbA1Ball W (cp) : ℤ)⟩ ∧
        r' = insert ((itab+j : ℕ) : ℤ) r) ?_ ?_ ?_ ?_ ?_ (by simp [Expr.cost]) ?_) ?_ ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, m0, m5]
      refine ⟨trivial, trivial, ?_⟩
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast hit
    · simp only [Expr.Safe, Expr.val, Op.eval, m1, m6, Limits.Addr]
      refine ⟨⟨trivial, trivial, ?_⟩, ?_⟩
      · rw [abs_of_nonneg (by positivity)]; exact_mod_cast hbq
      · constructor
        · positivity
        · exact_mod_cast (by omega : base+cp < lim.space)
    · simp only [Expr.val, Op.eval, m0, m5, Limits.Addr]
      exact ⟨by positivity, by exact_mod_cast (by omega : itab+j < lim.space)⟩
    · simp [OracleNativeExpressionReads]
    · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, m1, m6]
      refine ⟨⟨trivial, trivial⟩, ?_⟩
      have := hL (cp) hcap
      exact_mod_cast this
    · have e1 : ((itab : ℤ)+j).toNat = itab+j := by omega
      have e2 : ((base : ℤ)+(cp : ℤ)).toNat = base+cp := by omega
      simp only [Expr.val, Op.eval, m0, m1, m5, m6, mm, e1, e2, hcell]
      refine ⟨trivial, ?_⟩
      push_cast; rfl
    · simp [Expr.cost, l2wbvDivTime]; omega
    · rintro σ' r' ⟨rfl, rfl⟩
      have hins : insert ((itab+j : ℕ) : ℤ) r = r ∪ {((itab+j : ℕ) : ℤ)} := by
        ext; simp [or_comm]
      refine ⟨fun x hx => ?_, ?_, Set.subset_insert _ _, Set.mem_insert _ _, rfl⟩
      · simp [h1, Function.update_apply, hx]
      · funext z
        simp only [mm, hm, Function.update_apply, wbA1ITab]
        by_cases hz : z = itab+j
        · subst hz; simp [hcp]
        · rw [if_neg hz]
          by_cases hz2 : itab ≤ z ∧ z < itab+j
          · rw [if_pos hz2, if_pos (by omega)]
          · rw [if_neg hz2, if_neg (by omega)]

def wbA1ItabTime (M2 W : ℕ) : ℕ := (M2+1)*(14*W+44)+8

theorem wbA1_itab_imeets {p pDiv itab base M2 W k : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hP : P[p]? = some (wbA1IBody pDiv)) (hD : P[pDiv]? = some l2wbvDivBody) (hd : d < lim.depth)
    (hM2 : M2 ≤ k) (hk : 0 < k) (hdis : itab+M2+1 ≤ base) (hsp : base+W+1 ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((M2*W+k+1 : ℕ) : ℤ) ≤ lim.word)
    (hB : ∀ q ≤ W, μ (base+q) = (wbA1Ball W q : ℤ)) (hL : ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(itab : ℤ), (base : ℤ), (M2 : ℤ), (W : ℤ), (k : ℤ)] μ r (wbA1ItabTime M2 W)
      fun _ μ' r' => (∀ q ≤ M2, μ' (itab+q) = (wbA1Ball W (q*W/k) : ℤ)) ∧
        (∀ z, (z < itab ∨ itab+M2+1 ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
        ∀ q ≤ M2, ((itab+q : ℕ) : ℤ) ∈ r' := by
  refine IMeets.of_body hP ?_
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hM2w : ((M2+1 : ℕ) : ℤ) ≤ lim.word := hW _ (by omega)
  unfold wbA1IBody
  refine IEnds.for (σ := ⟨frame [(itab : ℤ), (base : ℤ), (M2 : ℤ), (W : ℤ), (k : ℤ)], μ⟩) (r := r)
    (i := 5) (hi := v 2 +' Light.k 1)
    (fun j σ r' => σ.loc 0 = itab ∧ σ.loc 1 = base ∧ σ.loc 2 = M2 ∧ σ.loc 3 = W ∧ σ.loc 4 = k ∧
      σ.mem = wbA1ITab itab W k j μ ∧ r ⊆ r' ∧ ∀ q < j, ((itab+q : ℕ) : ℤ) ∈ r')
    (M2+1) (14*W+34) ?_ ?_ ?_ ?_ hM2w (by simp only [Expr.cost, wbA1ItabTime]; nlinarith)
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame], ?_,
      subset_rfl, fun q hq => by omega⟩
    funext z; simp [wbA1ITab]
  · rintro j σ r' hj hl5 ⟨h0, h1, h2, h3, h4, hm, hr, hq⟩
    have hL' : ∀ q ≤ W, ((base+q : ℕ) : ℤ) ∈ r' := fun q hq => hr (hL q hq)
    have hB' : ∀ q ≤ W, μ (base+q) = (wbA1Ball W q : ℤ) := hB
    refine (wbA1_iround (σ := σ) (r := r') (pDiv := pDiv) (itab := itab) (base := base) (M2 := M2) (W := W)
      (k := k) (j := j) (μ0 := μ) hD hd (by omega) hM2 hk hdis hsp hsw hw h0 h1 h3 h4 hl5 hm hB hL').mono
      le_rfl ?_
    rintro σ' r'' ⟨hx, hmm, hsub, hmem, hins⟩
    refine ⟨by simpa [hl5] using hx 5 (by norm_num) , ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [h0] using hx 0 (by norm_num)
    · simpa [h1] using hx 1 (by norm_num)
    · simpa [h2] using hx 2 (by norm_num)
    · simpa [h3] using hx 3 (by norm_num)
    · simpa [h4] using hx 4 (by norm_num)
    · simpa using hmm
    · exact hr.trans hsub
    · intro q hqq
      by_cases hqj : q < j
      · exact hsub (hq q hqj)
      · obtain rfl : q = j := by omega
        exact hmem
  · rintro σ r' hl5 ⟨h0, h1, h2, h3, h4, hm, hr, hq⟩
    refine ⟨fun q hq' => ?_, fun z hz => ?_, hr, fun q hq' => hq q (by omega)⟩
    · rw [hm]; simp [wbA1ITab, hq', show q < M2+1 by omega]
    · rw [hm]; simp only [wbA1ITab]; rw [if_neg (by omega)]
  · rintro j σ r' hj hl5 ⟨h0, h1, h2, h3, h4, hm, hr, hq⟩
    refine ⟨?_, ?_, ⟨trivial, trivial⟩⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, h2]
      refine ⟨trivial, ?_, ?_⟩
      · exact_mod_cast (by omega : (1:ℤ) ≤ lim.word)
      · rw [abs_of_nonneg (by positivity)]; exact_mod_cast hM2w
    · simp [Expr.val, Op.eval, h2]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, outer tables, A1: the prelude body and library

Frame `[lay, rb, w, rank₀, e]`; registers: `5 hdr, 6 copies, 7 cut, 8 sites, 9 sh, 10 M, 11 kk,
12 k, 13/14 temps, 15 W, 16 q, 17 qs, 18 u0, 19 side, 20 2^W, 21 4k, 22 16^k, 23 4^M, 24 M/2,
25 itab, 26 t, 27 cx, 28 tbl, 29 k·16^k, 30 ·cut, 31 blk, 32 copies·blk, 33 aA, 34 2k+1,
35 (2k+1)16^k, 36 arena, 37 f, 38 -1, 39 mt, 40 scratch`.
-/

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Matrix words as atoms (`38` holds `-1`). -/
def wbA1MatEs : List Expr :=
  (List.range 96).map fun i => if wbMatList.getD i 0 = 0 then Light.k 0
    else if wbMatList.getD i 0 = 1 then Light.k 1 else v 38

/-- Entry, part 1: header read, sizes, powers, addresses. -/
def wbA1E1 (pDiv pCeil pPow : ℕ) : Stmt :=
  .set 5 (M (v 0 +' Light.k 1)) ;; .set 6 (M (v 5 +' Light.k 1)) ;; .set 7 (M (v 5 +' Light.k 2)) ;;
  .set 8 (M (v 5 +' Light.k 3)) ;; .set 9 (M (v 5 +' Light.k 4)) ;;
  .call pDiv [v 8, Light.k 2] 10 ;; .call pCeil [v 10] 11 ;; .set 12 (v 11 -' v 10) ;;
  .set 13 (Light.k 36 *' v 10) ;; .set 14 (v 13 +' Light.k 24) ;;
  .call pDiv [v 14, Light.k 25] 15 ;; .call pDiv [v 3, v 9] 16 ;;
  .set 17 (v 16 *' v 9) ;; .set 18 (v 3 -' v 17) ;;
  .ite (v 2 =' Light.k 1) (.set 19 (Light.k 1)) (.set 19 (Light.k 0)) ;;
  .call pPow [v 15] 20 ;; .set 21 (Light.k 4 *' v 12) ;; .call pPow [v 21] 22 ;;
  .call pPow [v 8] 23 ;; .call pDiv [v 10, Light.k 2] 24 ;;
  .set 25 (v 4 +' Light.k 7) ;; .set 26 (v 25 +' v 24) ;; .set 27 (v 26 +' Light.k 1) ;;
  .set 28 (v 27 +' Light.k 128) ;; .set 29 (v 12 *' v 22) ;; .set 30 (v 29 *' v 7) ;;
  .set 31 (v 30 *' v 20) ;; .set 32 (v 6 *' v 31) ;; .set 33 (v 28 +' v 32) ;;
  .set 34 (Light.k 2 *' v 12 +' Light.k 1) ;; .set 35 (v 34 *' v 22) ;;
  .set 36 (Light.k 2 *' v 10 +' Light.k 4 +' Light.k 2 *' v 15 +' Light.k 4 +' Light.k 70 *' v 12 +'
    Light.k 8 +' v 35) ;;
  .set 37 (v 33 +' v 36) ;; .set 38 (Light.k 0 -' Light.k 1) ;; .set 39 (v 27 +' Light.k 32)

/-- Entry, part 2: the Pascal table and the inner sizes. -/
def wbA1E2 (pPas pItab : ℕ) : Stmt :=
  .call pPas [v 33, v 15] 40 ;; .call pItab [v 25, v 33, v 24, v 15, v 12] 40

/-- Entry, part 3: the constant writes. -/
def wbA1E3 : Stmt :=
  wbA1St 4 [v 37, v 28, v 25, v 12, v 22, v 7, v 20] 0 ;;
  wbA1St 27 [v 10, v 12, v 15, v 7, v 9, v 18, v 19, v 1, v 28, v 33, v 22, v 20, v 23, v 24, v 8] 0 ;;
  wbA1St 39 wbA1MatEs 0 ;;
  .set 0 (v 27)

/-- The entry: `pDiv pCeil pPow pPas pItab` are procedure numbers. -/
def wbA1Entry (pDiv pCeil pPow pPas pItab : ℕ) : Stmt :=
  wbA1E1 pDiv pCeil pPow ;; wbA1E2 pPas pItab ;; wbA1E3

/-- The library: entry, ceil, pow2, div, fill, pascal, itab. -/
def wbA1Lib (b : ℕ) : Program :=
  [wbA1Entry (b+3) (b+1) (b+2) (b+5) (b+6), pcCeilBody, pcPow2Body, l2wbvDivBody, fillBody,
    wbA1PBody (b+4), wbA1IBody (b+3)]

theorem wbA1Lib_get {P : Program} {b : ℕ} (h : Installed P b (wbA1Lib b)) :
    P[b+0]? = some (wbA1Entry (b+3) (b+1) (b+2) (b+5) (b+6)) ∧ P[b+1]? = some pcCeilBody ∧
    P[b+2]? = some pcPow2Body ∧ P[b+3]? = some l2wbvDivBody ∧ P[b+4]? = some fillBody ∧
    P[b+5]? = some (wbA1PBody (b+4)) ∧ P[b+6]? = some (wbA1IBody (b+3)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> (rw [h _ (by simp [wbA1Lib])]; rfl)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light ThreeSumApsp.WordRam
noncomputable section
section
variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbA1_ld {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {c i b : ℕ} {z : ℤ} (hc : l.getD c 0 = (b : ℤ))
    (hb : b+i < lim.space) (hbw : ((b+i : ℕ) : ℤ) ≤ lim.word) (hz : μ (b+i) = z)
    (hr : ((b+i : ℕ) : ℤ) ∈ r) :
    (M (v c +' Light.k i)).Gives lim ⟨frame l, μ⟩ z ∧
      OracleNativeExpressionReads ⟨frame l, μ⟩ r (M (v c +' Light.k i)) := by
  have hc' : l[c]?.getD 0 = (b : ℤ) := by simpa [List.getD_eq_getElem?_getD] using hc
  have hv : (v c +' Light.k i).val ⟨frame l, μ⟩ = ((b+i : ℕ) : ℤ) := by
    simp [Expr.val, Op.eval, frame, hc', List.getD_eq_getElem?_getD]
  have hv' : (v c +' Light.k i).val ⟨frame l, μ⟩ = (b : ℤ) + i := by rw [hv]; push_cast; rfl
  refine ⟨⟨⟨⟨trivial, ?_, ?_⟩, ?_⟩, ?_⟩, ⟨trivial, trivial⟩, ?_⟩
  · simp only [Expr.Safe]; simp only [Expr.val] at hv'; push_cast at hbw; omega
  · simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_eq_getElem?_getD, hc']
    rw [abs_of_nonneg (by positivity)]; push_cast at hbw; exact hbw
  · rw [hv]; exact ⟨by positivity, by exact_mod_cast hb⟩
  · show μ ((v c +' Light.k i).val ⟨frame l, μ⟩).toNat = z
    rw [hv, Int.toNat_natCast]; exact hz
  · rw [hv]; exact hr

theorem wbA1_ldThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {c i b x T : ℕ} {z : ℤ} {s : Stmt}
    {Q : State → Set ℤ → Prop}
    (h : IEnds lim P d s ⟨frame (setLocal l x z), μ⟩ r (T-5) Q) (hc : l.getD c 0 = (b : ℤ))
    (hb : b+i < lim.space) (hbw : ((b+i : ℕ) : ℤ) ≤ lim.word) (hz : μ (b+i) = z)
    (hr : ((b+i : ℕ) : ℤ) ∈ r) (hT : 5 ≤ T) :
    IEnds lim P d (.set x (M (v c +' Light.k i)) ;; s) ⟨frame l, μ⟩ r T Q := by
  have := wbA1_ld (lim := lim) (r := r) hc hb hbw hz hr
  exact IEnds.setToThen z this.1 this.2 (by simp [Expr.cost]; omega) (by simpa [Expr.cost] using h)

macro "wset " z:term : tactic =>
  `(tactic| (refine IEnds.setToThen $z ⟨(by d0safe), (by d0val)⟩ (by d0reads) (by simp [Expr.cost, l2wbvDivTime] <;> omega) ?_
    <;> simp only [setLocal]))

set_option hygiene false in
macro "wldset " z:term:max b:term:max i:term:max : tactic =>
  `(tactic| (refine wbA1_ldThen (z := $z) (b := $b) (i := $i) ?_ ?_ ?_ ?_ ‹_› ‹_› ?_ <;>
    first | exact hsp _ (by omega) | exact hs _ (by omega) | omega | (simp only [setLocal]) | simp))

theorem wbA1_iteThen {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ} {s : Stmt} {Q : State → Set ℤ → Prop}
    (hw1 : (1 : ℤ) ≤ lim.word) (hT : 6 ≤ T)
    (h : ∀ sv : ℤ, sv = (if l.getD 2 0 = 1 then 1 else 0) →
      IEnds lim P d s ⟨frame (setLocal l 19 sv), μ⟩ r (T-6) Q) :
    IEnds lim P d (.ite (v 2 =' Light.k 1) (.set 19 (Light.k 1)) (.set 19 (Light.k 0)) ;; s)
      ⟨frame l, μ⟩ r T Q := by
  have h0 : (0 : ℤ) ≤ lim.word := by omega
  have hv2 : (v 2).val ⟨frame l, μ⟩ = l.getD 2 0 := rfl
  refine IEnds.seq (T₁ := 6) (Q₁ := fun σ' r' => σ' = ⟨frame (setLocal l 19 (if l.getD 2 0 = 1 then 1 else 0)), μ⟩ ∧ r' = r)
    ?_ ?_ hT
  · refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) (by simp [OracleNativeConditionReads, OracleNativeExpressionReads]) ?_ ?_ (by simp [Cond.cost, Expr.cost])
    · intro hc
      have : l.getD 2 0 = 1 := by simpa [Cond.Holds, Expr.val, hv2, frame] using hc
      refine IEnds.set (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads]) (by simp [Cond.cost, Expr.cost]) ?_
      have this' := this; simp only [List.getD_eq_getElem?_getD] at this'
      rw [← update_frame_setLocal]; simp [Expr.val, this']
    · intro hc
      have : ¬ l.getD 2 0 = 1 := by simpa [Cond.Holds, Expr.val, hv2, frame] using hc
      refine IEnds.set (by simp [Expr.Safe]; omega) (by simp [OracleNativeExpressionReads]) (by simp [Cond.cost, Expr.cost]) ?_
      have this' := this; simp only [List.getD_eq_getElem?_getD] at this'
      rw [← update_frame_setLocal]; simp [Expr.val, this']
  · rintro σ' r' ⟨rfl, rfl⟩
    exact (h _ rfl).mono (by omega) (fun _ _ h => h)

set_option maxHeartbeats 8000000 in
theorem wbA1_e1_iends {pDiv pCeil pPow lay rb rank0 e hdr copies cut Mm Kk Ko Wn qq u0 Xp Pw Aw Hh itab cx tbl
    b1 b2 blk cb aA pk arN f sh Bd : ℕ} {w : ℤ} {μ : ℕ → ℤ} {r r0 : Set ℤ} {T : ℕ}
    (hm1 : μ (lay+1) = hdr) (hm2 : μ (hdr+1) = copies) (hm3 : μ (hdr+2) = cut)
    (hm4 : μ (hdr+3) = 2*Mm) (hm5 : μ (hdr+4) = sh)
    (hl1 : ((lay+1 : ℕ) : ℤ) ∈ r) (hl2 : ((hdr+1 : ℕ) : ℤ) ∈ r) (hl3 : ((hdr+2 : ℕ) : ℤ) ∈ r)
    (hl4 : ((hdr+3 : ℕ) : ℤ) ∈ r) (hl5 : ((hdr+4 : ℕ) : ℤ) ∈ r) (hr0 : r0 ⊆ r)
    (hD : P[pDiv]? = some l2wbvDivBody) (hC : P[pCeil]? = some pcCeilBody)
    (hPo : P[pPow]? = some pcPow2Body) (hdp : d < lim.depth) (hBd : (Bd : ℤ) ≤ lim.word)
    (hsp : ∀ q, (q ≤ hdr+4 ∨ q ≤ lay+1) → q < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hKk : ∀ j, j < Kk ↔ 1000*j < 10107*Mm) (hKo : Ko+Mm = Kk) (hWn : (36*Mm+24)/25 = Wn)
    (hqq : rank0/sh = qq) (hu0 : u0+qq*sh = rank0) (hXp : 2^Wn = Xp) (hPw : 2^(4*Ko) = Pw)
    (hAw : 2^(2*Mm) = Aw) (hHh : Mm/2 = Hh) (hitab : itab = e+7) (hcx : cx = itab+Hh+1)
    (htbl : tbl = cx+128) (hb1 : b1 = Ko*Pw) (hb2 : b2 = b1*cut) (hblk : blk = b2*Xp)
    (hcb : cb = copies*blk) (haA : aA = tbl+cb) (hpk : pk = (2*Ko+1)*Pw)
    (harN : arN = 2*Mm+4+(2*Wn+4+(70*Ko+8+pk))) (hf : f = aA+arN)
    (hB1 : 10107*Mm+10107 ≤ Bd) (hB2 : 1000*Kk+1000 ≤ Bd) (hB3 : rank0+sh+1 ≤ Bd) (hB4 : f ≤ Bd)
    (hB5 : Xp ≤ Bd) (hB6 : Pw ≤ Bd) (hB7 : Aw ≤ Bd) (hB8 : b1 ≤ Bd) (hB9 : b2 ≤ Bd) (hB10 : blk ≤ Bd)
    (hB11 : 2 ≤ Bd) (hB12 : Mm ≤ Kk)
    (hT : 14*Mm+10*Kk+14*Wn+14*qq+12*Wn+48*Ko+24*Mm+14*Hh+3000 ≤ T) :
    IEnds lim P d (wbA1E1 pDiv pCeil pPow)
      ⟨frame [(lay : ℤ), (rb : ℤ), w, (rank0 : ℤ), (e : ℤ)], μ⟩ r T (fun σ' r' => r0 ⊆ r' ∧
        σ' = ⟨frame [(lay : ℤ), (rb : ℤ), w, (rank0 : ℤ), (e : ℤ), (hdr : ℤ), (copies : ℤ), (cut : ℤ),
          ((2*Mm : ℕ) : ℤ), (sh : ℤ), (Mm : ℤ), (Kk : ℤ), (Ko : ℤ), ((36*Mm : ℕ) : ℤ), ((36*Mm+24 : ℕ) : ℤ),
          (Wn : ℤ), (qq : ℤ), ((qq*sh : ℕ) : ℤ), (u0 : ℤ), (if w = 1 then 1 else 0), (Xp : ℤ), ((4*Ko : ℕ) : ℤ),
          (Pw : ℤ), (Aw : ℤ), (Hh : ℤ), (itab : ℤ), ((itab+Hh : ℕ) : ℤ), (cx : ℤ), (tbl : ℤ), (b1 : ℤ), (b2 : ℤ),
          (blk : ℤ), (cb : ℤ), (aA : ℤ), ((2*Ko+1 : ℕ) : ℤ), (pk : ℤ), (arN : ℤ), (f : ℤ), (0-1 : ℤ),
          ((cx+32 : ℕ) : ℤ)], μ⟩) := by
  unfold wbA1E1
  have hs : ∀ q, (q ≤ hdr+4 ∨ q ≤ lay+1) → ((q : ℕ) : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast (hsp q hq).le) hsw
  have hb1Z : (b1 : ℤ) = Ko*Pw := by exact_mod_cast hb1
  have hb2Z : (b2 : ℤ) = b1*cut := by exact_mod_cast hb2
  have hblkZ : (blk : ℤ) = b2*Xp := by exact_mod_cast hblk
  have hcbZ : (cb : ℤ) = copies*blk := by exact_mod_cast hcb
  have hpkZ : (pk : ℤ) = (2*Ko+1)*Pw := by exact_mod_cast hpk
  have hu0Z : (u0 : ℤ) = rank0 - qq*sh := by
    have : ((u0+qq*sh : ℕ) : ℤ) = rank0 := by exact_mod_cast hu0
    push_cast at this; omega
  wldset (hdr : ℤ) lay 1
  wldset (copies : ℤ) hdr 1
  wldset (cut : ℤ) hdr 2
  wldset ((2*Mm : ℕ) : ℤ) hdr 3
  wldset (sh : ℤ) hdr 4
  refine IEnds.callToThen (vals := [((2*Mm : ℕ) : ℤ), ((2 : ℕ) : ℤ)])
    (l2wbv_div_imeets (lim := lim) (P := P) (d := d+1) hD (a := 2*Mm) (dv := 2)
      (by push_cast; omega) |>.mono le_rfl (fun _ _ _ h => h))
    ⟨by d0safe, by d0val⟩ (by d0reads) hdp (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, rfl⟩
  rw [show 2*Mm/2 = Mm by omega]
  refine IEnds.callToThen (vals := [(Mm : ℤ)])
    (l2wbk_ceil_imeets (lim := lim) (P := P) (d := d+1) hC (M := Mm) (T := Kk)
      (B := Bd) hBd hKk hB2 (by omega) (by omega))
    ⟨by d0safe, by d0val⟩ (by d0reads) hdp (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, hsub⟩
  replace hr0 := hr0.trans hsub
  wset (Ko : ℤ)
  wset ((36*Mm : ℕ) : ℤ)
  wset ((36*Mm+24 : ℕ) : ℤ)
  refine IEnds.callToThen (vals := [((36*Mm+24 : ℕ) : ℤ), ((25 : ℕ) : ℤ)])
    (l2wbv_div_imeets (lim := lim) (P := P) (d := d+1) hD (a := 36*Mm+24) (dv := 25)
      (by push_cast; omega) |>.mono le_rfl (fun _ _ _ h => h))
    ⟨by d0safe, by d0val⟩ (by d0reads) hdp (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, rfl⟩
  rw [hWn]
  refine IEnds.callToThen (vals := [(rank0 : ℤ), (sh : ℤ)])
    (l2wbv_div_imeets (lim := lim) (P := P) (d := d+1) hD (a := rank0) (dv := sh)
      (by push_cast; omega) |>.mono le_rfl (fun _ _ _ h => h))
    ⟨by d0safe, by d0val⟩ (by d0reads) hdp (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, rfl⟩
  rw [hqq]
  wset ((qq*sh : ℕ) : ℤ)
  wset (u0 : ℤ)
  refine wbA1_iteThen (by omega) (by simp [l2wbvDivTime]; omega) ?_
  rintro sv hsv
  simp only [List.getD_cons_succ, List.getD_cons_zero, setLocal] at hsv
  rw [show sv = (if w = 1 then 1 else 0) by simpa using hsv]
  refine IEnds.callToThen (vals := [(Wn : ℤ)])
    (l2wp_pow2_imeets (lim := lim) (P := P) (d := d+1) hPo (e := Wn) (B := Bd) hBd
      (by omega) hB11)
    ⟨by d0safe, by d0val⟩ (by d0reads) hdp (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, hsub⟩
  replace hr0 := hr0.trans hsub
  rw [hXp]
  wset ((4*Ko : ℕ) : ℤ)
  refine IEnds.callToThen (vals := [((4*Ko : ℕ) : ℤ)])
    (l2wp_pow2_imeets (lim := lim) (P := P) (d := d+1) hPo (e := 4*Ko) (B := Bd) hBd
      (by omega) hB11)
    ⟨by d0safe, by d0val⟩ (by d0reads) hdp (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, hsub⟩
  replace hr0 := hr0.trans hsub
  rw [hPw]
  refine IEnds.callToThen (vals := [((2*Mm : ℕ) : ℤ)])
    (l2wp_pow2_imeets (lim := lim) (P := P) (d := d+1) hPo (e := 2*Mm) (B := Bd) hBd
      (by omega) hB11)
    ⟨by d0safe, by d0val⟩ (by d0reads) hdp (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, hsub⟩
  replace hr0 := hr0.trans hsub
  rw [hAw]
  refine IEnds.callToThen (vals := [(Mm : ℤ), ((2 : ℕ) : ℤ)])
    (l2wbv_div_imeets (lim := lim) (P := P) (d := d+1) hD (a := Mm) (dv := 2)
      (by push_cast; omega) |>.mono le_rfl (fun _ _ _ h => h))
    ⟨by d0safe, by d0val⟩ (by d0reads) hdp (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  rintro ret μ' r' ⟨rfl, rfl, rfl⟩
  rw [hHh]
  wset (itab : ℤ)
  wset ((itab+Hh : ℕ) : ℤ)
  wset (cx : ℤ)
  wset (tbl : ℤ)
  wset (b1 : ℤ)
  wset (b2 : ℤ)
  wset (blk : ℤ)
  wset (cb : ℤ)
  wset (aA : ℤ)
  wset ((2*Ko+1 : ℕ) : ℤ)
  wset (pk : ℤ)
  wset (arN : ℤ)
  wset (f : ℤ)
  wset (0-1 : ℤ)
  refine IEnds.setTo ((cx+32 : ℕ) : ℤ) ⟨(by d0safe), (by d0val)⟩ (by d0reads) (by simp [Expr.cost, l2wbvDivTime]; omega) ?_
  simp only [setLocal]
  exact ⟨hr0, trivial⟩

end
end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light ThreeSumApsp.WordRam
noncomputable section
section
variable {lim : Limits} {P : Program} {d : ℕ}

/-- The registers after part 1. -/
def wbA1Fr (lay rb rank0 e hdr copies cut Mm Kk Ko Wn qq u0 Xp Pw Aw Hh itab cx tbl b1 b2 blk cb aA pk arN f sh : ℕ)
    (w : ℤ) : List ℤ :=
  [(lay : ℤ), (rb : ℤ), w, (rank0 : ℤ), (e : ℤ), (hdr : ℤ), (copies : ℤ), (cut : ℤ),
    ((2*Mm : ℕ) : ℤ), (sh : ℤ), (Mm : ℤ), (Kk : ℤ), (Ko : ℤ), ((36*Mm : ℕ) : ℤ), ((36*Mm+24 : ℕ) : ℤ),
    (Wn : ℤ), (qq : ℤ), ((qq*sh : ℕ) : ℤ), (u0 : ℤ), (if w = 1 then 1 else 0), (Xp : ℤ), ((4*Ko : ℕ) : ℤ),
    (Pw : ℤ), (Aw : ℤ), (Hh : ℤ), (itab : ℤ), ((itab+Hh : ℕ) : ℤ), (cx : ℤ), (tbl : ℤ), (b1 : ℤ), (b2 : ℤ),
    (blk : ℤ), (cb : ℤ), (aA : ℤ), ((2*Ko+1 : ℕ) : ℤ), (pk : ℤ), (arN : ℤ), (f : ℤ), (0-1 : ℤ),
    ((cx+32 : ℕ) : ℤ)]

set_option maxHeartbeats 4000000 in
theorem wbA1_e2_iends {pPas pItab pF pDiv lay rb rank0 e hdr copies cut Mm Kk Ko Wn qq u0 Xp Pw Aw Hh itab cx tbl
    b1 b2 blk cb aA pk arN f sh : ℕ} {w : ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    (hPas : P[pPas]? = some (wbA1PBody pF)) (hF : P[pF]? = some fillBody)
    (hIt : P[pItab]? = some (wbA1IBody pDiv)) (hD : P[pDiv]? = some l2wbvDivBody)
    (hdp : d+1 < lim.depth) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hsp : aA+Wn+1 ≤ lim.space) (h2W : ((2^Wn : ℕ) : ℤ) ≤ lim.word)
    (hdis : itab+Hh+1 ≤ aA) (hHK : Hh ≤ Ko) (hK : 0 < Ko) (hw : ((Hh*Wn+Ko+1 : ℕ) : ℤ) ≤ lim.word)
    (hT : wbA1PascalTime Wn+wbA1ItabTime Hh Wn+200 ≤ T) :
    IEnds lim P d (wbA1E2 pPas pItab) ⟨frame (wbA1Fr lay rb rank0 e hdr copies cut Mm Kk Ko Wn qq u0 Xp Pw Aw Hh
      itab cx tbl b1 b2 blk cb aA pk arN f sh w), μ⟩ r T (fun σ' r' =>
      (∀ y, y ≠ 40 → σ'.loc y = frame (wbA1Fr lay rb rank0 e hdr copies cut Mm Kk Ko Wn qq u0 Xp Pw Aw Hh
      itab cx tbl b1 b2 blk cb aA pk arN f sh w) y) ∧ r ⊆ r' ∧
      (∀ q ≤ Wn, σ'.mem (aA+q) = (wbA1Ball Wn q : ℤ)) ∧
      (∀ q ≤ Hh, σ'.mem (itab+q) = (wbA1Ball Wn (q*Wn/Ko) : ℤ)) ∧
      (∀ z, (z < itab ∨ (itab+Hh+1 ≤ z ∧ z < aA) ∨ aA+Wn+1 ≤ z) → σ'.mem z = μ z) ∧
      (∀ q ≤ Wn, ((aA+q : ℕ) : ℤ) ∈ r') ∧ ∀ q ≤ Hh, ((itab+q : ℕ) : ℤ) ∈ r') := by
  unfold wbA1E2 wbA1Fr
  refine IEnds.callToThen (vals := [(aA : ℤ), (Wn : ℤ)])
    (wbA1_pascal_imeets (lim := lim) (P := P) (d := d+1) hPas hF hdp hsp hsw h2W)
    ⟨by d0safe, by d0val⟩ (by d0reads) (by omega) (by simp [Expr.cost]; omega) ?_
  rintro ret μ1 r1 ⟨hp1, hp2, hp3, hp4⟩
  refine IEnds.callTo (vals := [(itab : ℤ), (aA : ℤ), (Hh : ℤ), (Wn : ℤ), (Ko : ℤ)])
    (wbA1_itab_imeets (lim := lim) (P := P) (d := d+1) hIt hD hdp hHK hK hdis hsp hsw hw hp1 hp4)
    ⟨by d0safe, by d0val⟩ (by d0reads) (by omega) (by simp [Expr.cost]; omega) ?_
  rintro ret2 μ2 r2 ⟨i1, i2, i3, i4⟩
  dsimp only
  refine ⟨?_, hp3.trans i3, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    rw [← update_frame_setLocal, ← update_frame_setLocal]
    simp [Function.update_apply, hy]
  · intro q hq
    rw [i2 _ (by omega)]; exact hp1 q hq
  · exact i1
  · intro z hz
    rw [i2 z (by omega), hp2 z (by omega)]
  · intro q hq; exact i3 (hp4 q hq)
  · exact i4

end
end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light ThreeSumApsp.WordRam
noncomputable section
section
variable {lim : Limits} {P : Program} {d : ℕ}

theorem wbA1_matEs_atom : ∀ e ∈ wbA1MatEs, wbA1Atom e := by
  intro e he
  simp only [wbA1MatEs, List.mem_map, List.mem_range] at he
  obtain ⟨i, -, rfl⟩ := he
  split_ifs <;> simp [wbA1Atom]

theorem wbA1_matEs_len : wbA1MatEs.length = 96 := by simp [wbA1MatEs]

theorem wbA1_matEs_vals (σ : State) (h : σ.loc 38 = -1) :
    wbA1MatEs.map (·.val σ) = wbMatList := by
  have hc : ∀ i < 96, wbMatList.getD i 0 = 0 ∨ wbMatList.getD i 0 = 1 ∨ wbMatList.getD i 0 = -1 := by decide
  apply List.ext_getElem
  · simp [wbMatList, wbA1MatEs]
  · intro i h1 h2
    have hi : i < 96 := by simpa [wbA1MatEs] using h1
    have := hc i hi
    have hg : wbMatList.getD i 0 = wbMatList[i]'(by simpa [wbMatList] using hi) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    simp only [List.getElem_map, wbA1MatEs, List.getElem_range]
    rw [← hg]
    rcases this with h0 | h0 | h0 <;> (simp only [List.getD_eq_getElem?_getD] at h0; simp [h0, Expr.val, h])

set_option maxHeartbeats 4000000 in
theorem wbA1_e3_iends {σ : State} {r : Set ℤ} {T e f tbl itab Ko Pw cut Xp cx Mm Wn sh u0 rb aA Aw Hh : ℕ}
    {sv : ℤ}
    (l4 : σ.loc 4 = e) (l37 : σ.loc 37 = f) (l28 : σ.loc 28 = tbl) (l25 : σ.loc 25 = itab)
    (l12 : σ.loc 12 = Ko) (l22 : σ.loc 22 = Pw) (l7 : σ.loc 7 = cut) (l20 : σ.loc 20 = Xp)
    (l27 : σ.loc 27 = cx) (l10 : σ.loc 10 = Mm) (l15 : σ.loc 15 = Wn) (l9 : σ.loc 9 = sh)
    (l18 : σ.loc 18 = u0) (l19 : σ.loc 19 = sv) (l1 : σ.loc 1 = rb) (l33 : σ.loc 33 = aA)
    (l23 : σ.loc 23 = Aw) (l24 : σ.loc 24 = Hh) (l8 : σ.loc 8 = ((2*Mm : ℕ) : ℤ))
    (l38 : σ.loc 38 = -1) (l39 : σ.loc 39 = ((cx+32 : ℕ) : ℤ))
    (hd1 : e+7 ≤ cx) (hsp : cx+128 ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hT : 700 ≤ T) :
    IEnds lim P d wbA1E3 σ r T (fun σ' r' => σ'.loc 0 = cx ∧ r ⊆ r' ∧
      (∀ i < 7, σ'.mem (e+i) = [(f : ℤ), tbl, itab, Ko, Pw, cut, Xp].getD i 0) ∧
      (∀ i < 15, σ'.mem (cx+i) = [(Mm : ℤ), Ko, Wn, cut, sh, u0, sv, rb, tbl, aA, Pw, Xp, Aw, Hh,
        ((2*Mm : ℕ) : ℤ)].getD i 0) ∧
      (∀ i < 96, σ'.mem (cx+32+i) = wbMatList.getD i 0) ∧
      (∀ z, (z < e ∨ (e+7 ≤ z ∧ z < cx) ∨ (cx+15 ≤ z ∧ z < cx+32) ∨ cx+128 ≤ z) → σ'.mem z = σ.mem z) ∧
      (∀ i < 7, ((e+i : ℕ) : ℤ) ∈ r') ∧ (∀ i < 15, ((cx+i : ℕ) : ℤ) ∈ r') ∧
      ∀ i < 96, ((cx+32+i : ℕ) : ℤ) ∈ r') := by
  have hW : ∀ q : ℕ, q ≤ lim.space → (q : ℤ) ≤ lim.word := fun q hq =>
    le_trans (by exact_mod_cast hq) hsw
  have hw1 : (1 : ℤ) ≤ lim.word := by
    have := hW (cx+128) (by omega); push_cast at this; omega
  have hw0 : (0 : ℤ) ≤ lim.word := by omega
  have hsafeM : ∀ σ' : State, ∀ e' ∈ wbA1MatEs, e'.Safe lim σ' := by
    intro σ' e' he'
    simp only [wbA1MatEs, List.mem_map, List.mem_range] at he'
    obtain ⟨i, -, rfl⟩ := he'
    split_ifs <;> simp [Expr.Safe] <;> omega
  have h7 : ((0+7 : ℕ) : ℤ) ≤ lim.word := by simpa using hW 7 (by omega)
  have h15 : ((0+15 : ℕ) : ℤ) ≤ lim.word := by simpa using hW 15 (by omega)
  have h96 : ((0+96 : ℕ) : ℤ) ≤ lim.word := by simpa using hW 96 (by omega)
  unfold wbA1E3
  refine IEnds.seq (35 : ℕ) ((wbA1_st_iends (lim := lim) (P := P) (d := d) (c := 4) (b := e)
    [v 37, v 28, v 25, v 12, v 22, v 7, v 20] 0 σ r l4 (by simp [wbA1Atom]) (by simp [Expr.Safe])
    (by simp; omega) hsw (by simpa using h7)).mono (by simp) (fun _ _ h => h)) ?_ (by omega)
  rintro σ1 r1 ⟨hl1, hm1, hr1, hlv1⟩
  have k27 : σ1.loc 27 = cx := by rw [hl1]; exact l27
  refine IEnds.seq (75 : ℕ) ((wbA1_st_iends (lim := lim) (P := P) (d := d) (c := 27) (b := cx)
    [v 10, v 12, v 15, v 7, v 9, v 18, v 19, v 1, v 28, v 33, v 22, v 20, v 23, v 24, v 8] 0 σ1 r1 k27
    (by simp [wbA1Atom]) (by simp [Expr.Safe]) (by simp; omega) hsw (by simpa using h15)).mono
    (by simp) (fun _ _ h => h)) ?_ (by omega)
  rintro σ2 r2 ⟨hl2, hm2, hr2, hlv2⟩
  have k39 : σ2.loc 39 = ((cx+32 : ℕ) : ℤ) := by rw [hl2, hl1]; exact l39
  have k38 : σ2.loc 38 = -1 := by rw [hl2, hl1]; exact l38
  refine IEnds.seq (480 : ℕ) ((wbA1_st_iends (lim := lim) (P := P) (d := d) (c := 39) (b := cx+32)
    wbA1MatEs 0 σ2 r2 (by rw [k39]) wbA1_matEs_atom (hsafeM σ2) (by rw [wbA1_matEs_len]; omega)
    hsw (by rw [wbA1_matEs_len]; exact h96)).mono (by simp [wbA1_matEs_len]) (fun _ _ h => h)) ?_ (by omega)
  rintro σ3 r3 ⟨hl3, hm3, hr3, hlv3⟩
  have k27' : σ3.loc 27 = cx := by rw [hl3, hl2, hl1]; exact l27
  refine IEnds.set (by simp [Expr.Safe]) (by simp [OracleNativeExpressionReads]) (by simp [Expr.cost]; omega) ?_
  rw [wbA1_matEs_len] at hm3 hlv3
  have eq1 : σ1.loc = σ.loc := hl1
  have eq2 : σ2.loc = σ.loc := hl2.trans hl1
  have v1 : ([v 37, v 28, v 25, v 12, v 22, v 7, v 20] : List Expr).map (·.val σ) =
      [(f : ℤ), tbl, itab, Ko, Pw, cut, Xp] := by
    simp [Expr.val, l37, l28, l25, l12, l22, l7, l20]
  have v2 : ([v 10, v 12, v 15, v 7, v 9, v 18, v 19, v 1, v 28, v 33, v 22, v 20, v 23, v 24, v 8] :
      List Expr).map (·.val σ1) = [(Mm : ℤ), Ko, Wn, cut, sh, u0, sv, rb, tbl, aA, Pw, Xp, Aw, Hh,
        ((2*Mm : ℕ) : ℤ)] := by
    simp [Expr.val, eq1, l10, l12, l15, l7, l9, l18, l19, l1, l28, l33, l22, l20, l23, l24, l8]
  have v3 := wbA1_matEs_vals σ2 k38
  simp only [v1, List.length_cons, List.length_nil, Nat.add_zero] at hm1
  simp only [v2, List.length_cons, List.length_nil, Nat.add_zero] at hm2
  simp only [v3, Nat.add_zero] at hm3
  have hm3' : ∀ z, σ3.mem z = if cx+32 ≤ z ∧ z < cx+32+96 then wbMatList.getD (z-(cx+32)) 0 else σ2.mem z := by
    intro z; rw [hm3 z]; try simp [wbMatList]
  have hm2' : ∀ z, σ2.mem z = if cx ≤ z ∧ z < cx+15 then [(Mm : ℤ), Ko, Wn, cut, sh, u0, sv, rb, tbl, aA, Pw, Xp, Aw, Hh,
        ((2*Mm : ℕ) : ℤ)].getD (z-cx) 0 else σ1.mem z := by
    intro z; rw [hm2 z]; try simp
  have hm1' : ∀ z, σ1.mem z = if e ≤ z ∧ z < e+7 then [(f : ℤ), tbl, itab, Ko, Pw, cut, Xp].getD (z-e) 0 else σ.mem z := by
    intro z; rw [hm1 z]; try simp
  dsimp only
  refine ⟨by simp [k27', Function.update_apply], hr1.trans (hr2.trans hr3), fun i hi => ?_, fun i hi => ?_,
    fun i hi => ?_, fun z hz => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hm3', hm2', hm1', if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [hm3', hm2', hm1', if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [hm3', hm2', hm1', if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [hm3', hm2', hm1', if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · simpa using hr3 (hr2 (hlv1 i (by simpa using hi)))
  · simpa using hr3 (hlv2 i (by simpa using hi))
  · exact hlv3 i (by simpa using hi)

end
end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light ThreeSumApsp.WordRam
noncomputable section
section
variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 8000000 in
theorem wbA1_run {pDiv pCeil pPow pPas pItab pF lay rb rank0 e hdr copies cut Mm Kk Ko Wn qq u0 Xp Pw Aw Hh itab cx
    tbl b1 b2 blk cb aA pk arN f sh Bd : ℕ} {w : ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ}
    (hm1 : μ (lay+1) = hdr) (hm2 : μ (hdr+1) = copies) (hm3 : μ (hdr+2) = cut)
    (hm4 : μ (hdr+3) = 2*Mm) (hm5 : μ (hdr+4) = sh)
    (hl1 : ((lay+1 : ℕ) : ℤ) ∈ r) (hl2 : ((hdr+1 : ℕ) : ℤ) ∈ r) (hl3 : ((hdr+2 : ℕ) : ℤ) ∈ r)
    (hl4 : ((hdr+3 : ℕ) : ℤ) ∈ r) (hl5 : ((hdr+4 : ℕ) : ℤ) ∈ r)
    (hD : P[pDiv]? = some l2wbvDivBody) (hC : P[pCeil]? = some pcCeilBody)
    (hPo : P[pPow]? = some pcPow2Body) (hPas : P[pPas]? = some (wbA1PBody pF)) (hF : P[pF]? = some fillBody)
    (hIt : P[pItab]? = some (wbA1IBody pDiv))
    (hdp : d+1 < lim.depth) (hBd : (Bd : ℤ) ≤ lim.word)
    (hsp : ∀ q, (q ≤ hdr+4 ∨ q ≤ lay+1) → q < lim.space) (hsw : (lim.space : ℤ) ≤ lim.word)
    (hKk : ∀ j, j < Kk ↔ 1000*j < 10107*Mm) (hKo : Ko+Mm = Kk) (hWn : (36*Mm+24)/25 = Wn)
    (hqq : rank0/sh = qq) (hu0 : u0+qq*sh = rank0) (hXp : 2^Wn = Xp) (hPw : 2^(4*Ko) = Pw)
    (hAw : 2^(2*Mm) = Aw) (hHh : Mm/2 = Hh) (hitab : itab = e+7) (hcx : cx = itab+Hh+1)
    (htbl : tbl = cx+128) (hb1 : b1 = Ko*Pw) (hb2 : b2 = b1*cut) (hblk : blk = b2*Xp)
    (hcb : cb = copies*blk) (haA : aA = tbl+cb) (hpk : pk = (2*Ko+1)*Pw)
    (harN : arN = 2*Mm+4+(2*Wn+4+(70*Ko+8+pk))) (hf : f = aA+arN)
    (hB1 : 10107*Mm+10107 ≤ Bd) (hB2 : 1000*Kk+1000 ≤ Bd) (hB3 : rank0+sh+1 ≤ Bd) (hB4 : f ≤ Bd)
    (hB5 : Xp ≤ Bd) (hB6 : Pw ≤ Bd) (hB7 : Aw ≤ Bd) (hB8 : b1 ≤ Bd) (hB9 : b2 ≤ Bd) (hB10 : blk ≤ Bd)
    (hB11 : 2 ≤ Bd) (hB12 : Mm ≤ Kk) (hB13 : Hh*Wn+Ko+1 ≤ Bd) (hfsp : f ≤ lim.space)
    (hHK : Hh ≤ Ko) (hK : 0 < Ko)
    (hT : (14*Mm+10*Kk+14*Wn+14*qq+12*Wn+48*Ko+24*Mm+14*Hh+3000) +
      (wbA1PascalTime Wn+wbA1ItabTime Hh Wn+200) + 700 ≤ T) :
    IEnds lim P d (wbA1Entry pDiv pCeil pPow pPas pItab)
      ⟨frame [(lay : ℤ), (rb : ℤ), w, (rank0 : ℤ), (e : ℤ)], μ⟩ r T (fun σ' r' =>
      σ'.loc 0 = cx ∧ r ⊆ r' ∧
      (∀ i < 7, σ'.mem (e+i) = [(f : ℤ), tbl, itab, Ko, Pw, cut, Xp].getD i 0) ∧
      (∀ i < 15, σ'.mem (cx+i) = [(Mm : ℤ), Ko, Wn, cut, sh, u0, (if w = 1 then 1 else 0), rb, tbl, aA, Pw, Xp,
        Aw, Hh, ((2*Mm : ℕ) : ℤ)].getD i 0) ∧
      (∀ i < 96, σ'.mem (cx+32+i) = wbMatList.getD i 0) ∧
      (∀ q ≤ Hh, σ'.mem (itab+q) = (wbA1Ball Wn (q*Wn/Ko) : ℤ)) ∧
      (∀ z, (z < e ∨ f ≤ z) → σ'.mem z = μ z) ∧
      (∀ i < 7, ((e+i : ℕ) : ℤ) ∈ r') ∧ (∀ q ≤ Hh, ((itab+q : ℕ) : ℤ) ∈ r') ∧
      (∀ i < 15, ((cx+i : ℕ) : ℤ) ∈ r') ∧ ∀ i < 96, ((cx+32+i : ℕ) : ℤ) ∈ r') := by
  have hdp0 : d < lim.depth := by omega
  have hqq' : 0 ≤ qq := Nat.zero_le _
  unfold wbA1Entry
  refine IEnds.seq (T₁ := 14*Mm+10*Kk+14*Wn+14*qq+12*Wn+48*Ko+24*Mm+14*Hh+3000)
    (wbA1_e1_iends (lim := lim) (P := P) (d := d) (r0 := r) (pPow := pPow) (Bd := Bd) (T := _)
      hm1 hm2 hm3 hm4 hm5 hl1 hl2 hl3 hl4 hl5 subset_rfl hD hC hPo hdp0 hBd hsp hsw hKk hKo hWn hqq hu0 hXp hPw
      hAw hHh hitab hcx htbl hb1 hb2 hblk hcb haA hpk harN hf hB1 hB2 hB3 hB4 hB5 hB6 hB7 hB8 hB9 hB10 hB11 hB12
      le_rfl) ?_ (by omega)
  rintro σ1 r1 ⟨hr1, rfl⟩
  have hW1 : ((2^Wn : ℕ) : ℤ) ≤ lim.word := by rw [hXp]; exact le_trans (by exact_mod_cast hB5) hBd
  have hw2 : ((Hh*Wn+Ko+1 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hB13) hBd
  have hargN : 2*Wn+4 ≤ arN := by rw [harN]; omega
  have hcxA : cx+128 ≤ aA := by rw [haA, htbl]; omega
  refine IEnds.seq (T₁ := wbA1PascalTime Wn+wbA1ItabTime Hh Wn+200)
    (wbA1_e2_iends (lim := lim) (P := P) (d := d) (pPas := pPas) (pItab := pItab) (pF := pF) (pDiv := pDiv)
      (Aw := Aw) (Xp := Xp) hPas hF hIt hD hdp hsw (by omega) hW1 (by omega) hHK hK hw2 le_rfl) ?_ (by omega)
  rintro σ2 r2 ⟨hl, hr2, hp1, hi1, hout, hlp, hli⟩
  have gl : ∀ y, y ≠ 40 → σ2.loc y = (wbA1Fr lay rb rank0 e hdr copies cut Mm Kk Ko Wn qq u0 Xp Pw Aw Hh itab cx
      tbl b1 b2 blk cb aA pk arN f sh w).getD y 0 := by
    intro y hy; rw [hl y hy]; rfl
  have hE3 := wbA1_e3_iends (lim := lim) (P := P) (d := d) (σ := σ2) (r := r2) (T := 700) (e := e) (f := f)
    (tbl := tbl) (itab := itab) (Ko := Ko) (Pw := Pw) (cut := cut) (Xp := Xp) (cx := cx) (Mm := Mm) (Wn := Wn)
    (sh := sh) (u0 := u0) (rb := rb) (aA := aA) (Aw := Aw) (Hh := Hh) (sv := if w = 1 then 1 else 0)
    (by rw [gl 4 (by norm_num)]; rfl) (by rw [gl 37 (by norm_num)]; rfl) (by rw [gl 28 (by norm_num)]; rfl)
    (by rw [gl 25 (by norm_num)]; rfl) (by rw [gl 12 (by norm_num)]; rfl) (by rw [gl 22 (by norm_num)]; rfl)
    (by rw [gl 7 (by norm_num)]; rfl) (by rw [gl 20 (by norm_num)]; rfl) (by rw [gl 27 (by norm_num)]; rfl)
    (by rw [gl 10 (by norm_num)]; rfl) (by rw [gl 15 (by norm_num)]; rfl) (by rw [gl 9 (by norm_num)]; rfl)
    (by rw [gl 18 (by norm_num)]; rfl) (by rw [gl 19 (by norm_num)]; rfl) (by rw [gl 1 (by norm_num)]; rfl)
    (by rw [gl 33 (by norm_num)]; rfl) (by rw [gl 23 (by norm_num)]; rfl) (by rw [gl 24 (by norm_num)]; rfl)
    (by rw [gl 8 (by norm_num)]; rfl) (by rw [gl 38 (by norm_num)]; rfl) (by rw [gl 39 (by norm_num)]; rfl)
    (by omega) (by omega) hsw le_rfl
  refine hE3.mono (by omega) ?_
  rintro σ3 r3 ⟨h0, hr3, a1, a2, a3, a4, a5, a6, a7⟩
  refine ⟨h0, hr1.trans (hr2.trans hr3), a1, a2, a3, fun q hq => ?_, fun z hz => ?_, a5, fun q hq => ?_, a6, a7⟩
  · rw [a4 _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hi1 q hq
  · rw [a4 z (by omega), hout z (by omega)]
  · exact hr3 (hli q hq)
end
end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

theorem wbA1_time_le (M k W qq pre : ℕ) (hMk : M ≤ k) (hWk : W ≤ k) (hq : qq ≤ pre) :
    (14*M+10*(k+M)+14*W+14*qq+12*W+48*k+24*M+14*(M/2)+3000) +
      (wbA1PascalTime W+wbA1ItabTime (M/2) W+200) + 700 ≤ 5000*((k+1)^3+pre) := by
  unfold wbA1PascalTime wbA1ItabTime
  have h1 : M/2 ≤ k := by omega
  have h2 : W*W ≤ k*k := Nat.mul_le_mul hWk hWk
  have h3 : (M/2+1)*(14*W+44) ≤ (k+1)*(14*k+44) := Nat.mul_le_mul (by omega) (by omega)
  have h4 : (k+1)^3 = k*k*k+3*(k*k)+3*k+1 := by ring
  nlinarith [Nat.zero_le (k*k*k), Nat.zero_le (k*k)]

theorem wbA1_seg_of_getD {μ : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : ∀ i < l.length, μ (a+i) = l.getD i 0) :
    Seg μ a l := by
  intro i hi
  rw [h i hi, List.getD_eq_getElem _ _ hi]

theorem wbA1_span {r : Set ℤ} {b n : ℕ} (h : ∀ i < n, ((b+i : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r b n := by
  intro i hi0 hin
  have := h i.toNat (by omega)
  rwa [show (((b + i.toNat : ℕ)) : ℤ) = (b : ℤ) + i by push_cast; omega] at this

theorem wbA1_pre_spec (ps : PlanStage) (base : ℕ) (P : Program) (hI : Installed P base (wbA1Lib base))
    (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (source : ℕ → ℤ) (plan : Plan x hp) (gh : L2Ghost) (mem : ℕ → ℤ) (live : Set ℤ)
    (rb e rank₀ : ℕ) (w : ℤ)
    (hLaid : L2LaidAt ps lim x hp source plan gh mem live gh.lay) (hlay : gh.lay+11 ≤ e)
    (hrank : rank₀ < l2Copies x hp plan) (hout : 0 < outer x hp) (hd : d+4 ≤ lim.depth)
    (hscr : e+wbA1Scratch (foldedScratchOracleTask.pars x) ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IMeets lim P (base+0) d [(gh.lay : ℤ),(rb : ℤ),w,(rank₀ : ℤ),(e : ℤ)] mem live
      (5000*((outer x hp+1)^3+l2wcPre (2*mid x hp) (selectorLowFullFoldCutoff (mid x hp))))
      fun ret μ' live' => ∃ cx tbl aA : ℕ, ret = (cx : ℤ) ∧ live ⊆ live' ∧
        (∀ z, (z < e ∨ aA+wbArA (mid x hp) (outer x hp) (l2Win x hp) ≤ z) → μ' z = mem z) ∧
        Seg μ' e [((aA+wbArA (mid x hp) (outer x hp) (l2Win x hp) : ℕ) : ℤ),(tbl : ℤ),((e+7 : ℕ) : ℤ),
          (outer x hp : ℤ),((4^(2*outer x hp) : ℕ) : ℤ),(selectorLowFullFoldCutoff (mid x hp) : ℤ),
          ((2^l2Win x hp : ℕ) : ℤ)] ∧
        oracleLightDenseSpan live' e 7 ∧ oracleLightDenseSpan live' (e+7) (mid x hp/2+1) ∧
        (∀ rem ≤ mid x hp/2, μ' (e+7+rem) = (l2wbvInner x hp rem : ℤ)) ∧
        cx = e+7+(mid x hp/2+1) ∧
        Seg μ' cx (wbCxList (mid x hp) (outer x hp) (l2Win x hp) (selectorLowFullFoldCutoff (mid x hp))
          (plan.shiftsL.length*plan.shiftsR.length) (rank₀%(plan.shiftsL.length*plan.shiftsR.length))
          (decide (w = 1)) rb tbl aA) ∧
        oracleLightDenseSpan live' cx 15 ∧ WBMatAt μ' live' (cx+32) ∧ tbl = cx+128 ∧
        aA = tbl+l2Copies x hp plan*wbBlk (outer x hp) (selectorLowFullFoldCutoff (mid x hp)) (l2Win x hp) ∧
        aA+wbArA (mid x hp) (outer x hp) (l2Win x hp) ≤ e+wbA1Scratch (foldedScratchOracleTask.pars x) := by
  obtain ⟨⟨hIn,-,hGood,-⟩,hCtx,hCtxL,hStopLay,hLayL,hdr,ragged,lengths,h1,h2,h9,h10,-,-,-,-,-,hL⟩ := hLaid
  dsimp only [L2BLayout] at hL
  obtain ⟨-,-,-,-,-,a6,a7,-,-,-,a11,-,-,-⟩ := hL
  obtain ⟨hP0, hPc, hPp, hPd, hPf, hPpas, hPit⟩ := wbA1Lib_get hI
  set Mm := mid x hp with hMm
  set cut := selectorLowFullFoldCutoff Mm with hcut
  set sh := plan.shiftsL.length*plan.shiftsR.length with hsh
  have hcpsEq : l2Copies x hp plan = l2wcPre (2*Mm) cut*sh := l2wc_copies_eq
  have hh1 : mem (hdr+1) = ((l2Copies x hp plan : ℕ) : ℤ) := by
    simpa [oracleLightLowWorkspaceHeader] using a6 1 (by simp [oracleLightLowWorkspaceHeader])
  have hh2 : mem (hdr+2) = (cut : ℤ) := by
    simpa [oracleLightLowWorkspaceHeader] using a6 2 (by simp [oracleLightLowWorkspaceHeader])
  have hh3 : mem (hdr+3) = ((2*Mm : ℕ) : ℤ) := by
    rw [← l2wc_sites Mm]
    simpa [oracleLightLowWorkspaceHeader] using a6 3 (by simp [oracleLightLowWorkspaceHeader])
  have hh4 : mem (hdr+4) = (sh : ℤ) := by
    simpa [oracleLightLowWorkspaceHeader] using a6 4 (by simp [oracleLightLowWorkspaceHeader])
  have hhL (i : ℕ) (hi : i < 7) : ((hdr+i : ℕ) : ℤ) ∈ live := by
    have := a7 i (by omega) (by exact_mod_cast hi); push_cast; exact this
  have hlayL (i : ℕ) (hi : i < 11) : ((gh.lay+i : ℕ) : ℤ) ∈ live := by
    have := hLayL i (by omega) (by exact_mod_cast hi); push_cast; exact this
  have hsh0 : 0 < sh := by
    rcases Nat.eq_zero_or_pos sh with h0 | h0
    · rw [hcpsEq, h0] at hrank; simp at hrank
    · exact h0
  have hMk : Mm+1 ≤ outer x hp := by
    have := wbA1_ceil_ge Mm
    have h1 : 1 ≤ Mm := by
      by_contra h0
      have : Mm = 0 := by omega
      have hM0 : mid x hp = 0 := this
      simp only [outer] at hout
      rw [hM0] at hout; simp at hout
    show Mm+1 ≤ ⌈(10107/1000 : ℝ)*(Mm : ℝ)⌉₊ - Mm
    omega
  have hout' : Mm ≤ outer x hp := by omega
  have hKo10 : outer x hp ≤ 10*Mm := by
    have := l2wbrOut_le (foldedScratchOracleTask.pars x)
    rwa [l2wbrOut_eq, l2wbrMid_eq] at this
  have hceil := wbA1_ceil_ge Mm
  have hKoMm : outer x hp + Mm = ⌈(10107/1000 : ℝ)*(Mm : ℝ)⌉₊ := by
    show ⌈(10107/1000 : ℝ)*(Mm : ℝ)⌉₊ - Mm + Mm = _
    omega
  have hKk : ∀ j, j < outer x hp + Mm ↔ 1000*j < 10107*Mm := fun j => by
    rw [hKoMm]; exact wbA1_ceil_iff Mm j
  set Ko := outer x hp with hKo
  set Wn := l2Win x hp with hWn
  have hWle : Wn ≤ 2*Mm := wbA1_win_le Mm
  have hcutle : cut ≤ 2*Mm+1 := l2wc_cutoff_le Mm
  have hcut1 : 1 ≤ cut := by simp [hcut, selectorLowFullFoldCutoff]
  have hpre : l2wcPre (2*Mm) cut ≤ 4^Mm := wbA1_pre_le Mm cut hcutle
  have hpre1 : 1 ≤ l2wcPre (2*Mm) cut := by
    unfold l2wcPre
    obtain ⟨c, hc⟩ : ∃ c, cut = c+1 := ⟨cut-1, by omega⟩
    rw [hc, Finset.sum_range_succ']
    simp
  have hshle : sh ≤ 4^Mm := by
    have a1 := hGood.1
    have a2 := hGood.2.1
    calc sh ≤ 2^Mm*2^Mm := Nat.mul_le_mul a1 a2
      _ = 4^Mm := by rw [← mul_pow]; norm_num
  have hcp : l2Copies x hp plan ≤ 4^Mm*4^Mm := by
    rw [hcpsEq]; exact Nat.mul_le_mul hpre hshle
  have hshcp : sh ≤ l2Copies x hp plan := by
    rw [hcpsEq]; exact Nat.le_mul_of_pos_left _ hpre1
  have hWk : Wn ≤ Ko := by omega
  have hSc := wbA1_scratch_ok (foldedScratchOracleTask.pars x) Wn cut (l2Copies x hp plan)
    (by rw [l2wbrMid_eq, l2wbrOut_eq]; exact hMk) (by rw [l2wbrMid_eq]; exact hWle)
    (by rw [l2wbrMid_eq]; exact hcutle) (by rw [l2wbrMid_eq]; exact hcp)
  have hSc' : 7+(Mm/2+1)+128+l2Copies x hp plan*(Ko*16^Ko*cut*2^Wn)+wbArA Mm Ko Wn ≤
      wbA1Scratch (foldedScratchOracleTask.pars x) := hSc
  clear hSc
  obtain ⟨S, hSS⟩ : ∃ S, S = wbA1Scratch (foldedScratchOracleTask.pars x) := ⟨_, rfl⟩
  rw [← hSS] at hSc' hscr
  have hS17 : 2^17*(Ko+1) ≤ S := by
    rw [hSS]; exact Nat.le_add_left _ _
  have hBo := wbA1_bounds Mm Ko Wn cut (l2Copies x hp plan) sh e rank₀ S (by omega) hMk hWk hcut1 hrank hsh0 hshcp
    (by simpa using hSc') hS17
  obtain ⟨hb1', hb2', hb3', hb4', hb5', hb6', hb7', hb8', hb9', hb10', hb11', hb12', -⟩ := hBo
  have h416 : 4^(2*Ko) = 16^Ko := by rw [pow_mul]; norm_num
  have h416' : 2^(4*Ko) = 16^Ko := by rw [pow_mul]; norm_num
  have h44 : 2^(2*Mm) = 4^Mm := by rw [pow_mul]; norm_num
  have hqle : rank₀/sh < l2wcPre (2*Mm) cut := by
    rw [Nat.div_lt_iff_lt_mul hsh0]; rw [hcpsEq] at hrank; exact hrank
  have hTle := wbA1_time_le Mm Ko Wn (rank₀/sh) (l2wcPre (2*Mm) cut) (by omega) hWk hqle.le
  have hdep : d+1 < lim.depth := by omega
  have hBdw : ((e+S : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hscr) hsw
  have hspace : ∀ q, (q ≤ hdr+4 ∨ q ≤ gh.lay+1) → q < lim.space := by
    intro q hq; omega
  have hrun := wbA1_run (lim := lim) (P := P) (d := d) (pDiv := base+3) (pCeil := base+1) (pPow := base+2)
    (pPas := base+5) (pItab := base+6) (pF := base+4) (lay := gh.lay) (rb := rb) (rank0 := rank₀) (e := e)
    (hdr := hdr) (copies := l2Copies x hp plan) (cut := cut) (Mm := Mm) (Kk := Ko+Mm) (Ko := Ko) (Wn := Wn)
    (qq := rank₀/sh) (u0 := rank₀%sh) (Xp := 2^Wn) (Pw := 16^Ko) (Aw := 4^Mm) (Hh := Mm/2) (itab := e+7)
    (cx := e+7+Mm/2+1) (tbl := e+7+Mm/2+1+128) (b1 := Ko*16^Ko) (b2 := Ko*16^Ko*cut)
    (blk := Ko*16^Ko*cut*2^Wn) (cb := l2Copies x hp plan*(Ko*16^Ko*cut*2^Wn))
    (aA := e+7+Mm/2+1+128+l2Copies x hp plan*(Ko*16^Ko*cut*2^Wn))
    (pk := (2*Ko+1)*16^Ko) (arN := wbArA Mm Ko Wn) (sh := sh)
    (f := e+7+Mm/2+1+128+l2Copies x hp plan*(Ko*16^Ko*cut*2^Wn)+wbArA Mm Ko Wn) (Bd := e+S) (w := w)
    (μ := mem) (r := live) (T := 5000*((Ko+1)^3+l2wcPre (2*Mm) cut))
    h1 hh1 hh2 hh3 hh4 (by exact_mod_cast hlayL 1 (by omega)) (by exact_mod_cast hhL 1 (by omega))
    (by exact_mod_cast hhL 2 (by omega)) (by exact_mod_cast hhL 3 (by omega)) (by exact_mod_cast hhL 4 (by omega))
    hPd hPc hPp hPpas hPf hPit hdep hBdw hspace hsw hKk rfl rfl rfl (by simp [Nat.mod_add_div']) rfl h416' h44 rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl (by unfold wbArA wbArC wbArD; ring) rfl
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hTle
  rw [← hSS]
  refine ⟨wbA1Entry (base+3) (base+1) (base+2) (base+5) (base+6), hP0, ?_⟩
  refine hrun.mono le_rfl ?_
  rintro σ' r' ⟨h0, hr, g1, g2, g3, g4, g5, l1, l2, l3, l4⟩
  refine ⟨e+7+Mm/2+1, e+7+Mm/2+1+128, e+7+Mm/2+1+128+l2Copies x hp plan*(Ko*16^Ko*cut*2^Wn), h0, hr,
    fun z hz => g5 z (by rcases hz with hz | hz; exacts [Or.inl hz, Or.inr hz]), ?_, wbA1_span l1, wbA1_span (fun i hi => ?_), fun rem hrem => ?_, rfl, ?_,
    wbA1_span l3, fun i hi => ⟨?_, ?_⟩, rfl, ?_, by omega⟩
  · rw [h416]
    refine wbA1_seg_of_getD fun i hi => ?_
    simpa using g1 i (by simpa using hi)
  · change i < Mm/2+1 at hi; exact l2 i (by omega)
  · rw [g4 rem hrem]
    simp [l2wbvInner, l2wCapOf, wbA1Ball_eq_inner]
    rfl
  · refine wbA1_seg_of_getD fun i hi => ?_
    have := g2 i (by simpa [wbCxList] using hi)
    simp only [wbCxList]
    rw [h416]; simpa using this
  · exact g3 i hi
  · exact l4 i hi
  · unfold wbBlk; rw [h416]

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

set_option linter.unusedSimpArgs false
namespace APSPResearch
namespace Frontier
open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
noncomputable section

/-- (A1) The prelude. -/
theorem frontierL2WBVO_pre_done : stub_pi% @frontierL2WBVO_pre.stmt := fun ps =>
  ⟨{ lib := wbA1Lib, entry := 0, C := 5000, depth := 4, scratch := wbA1Scratch,
     scratch_poly := wbA1_scratch_poly, word := fun _ => 0,
     word_poly := ⟨0, 0, fun _ => Nat.zero_le _⟩,
     spec := fun base P hI lim d x _ hp source plan gh mem live rb e rank₀ w hLaid hlay hrank hout hd hscr hsw _ =>
       wbA1_pre_spec ps base P hI lim d x hp source plan gh mem live rb e rank₀ w hLaid hlay hrank hout hd hscr hsw }⟩


end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
The copies of `wbTab_vals` and `frontierL2WBVO_tables_of_parts` with the `_done` math and parts.
Only the prelude `frontierL2WBVO_pre` (A1) is a hypothesis.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

set_option maxHeartbeats 4000000 in
/-- (glue, math) The native values of the channel visitor are the stored entries `l2wbvoVal`. -/
theorem wbTabF_vals (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp) (side : Bool)
    (raw : AlignedRawHalf (mid x hp) (outer x hp) → ℤ) (rank₀ : ℕ) (mem μ₁ μ₂ : ℕ → ℤ)
    (live live₂ : Set ℤ) (rb e tbl : ℕ)
    (hRoots : L2WBVRootsAt x hp side raw mem live rb e) (hμ₁ : ∀ z < e, μ₁ z = mem z)
    (hrank₀ : rank₀ < l2Copies x hp plan)
    (hA2 : ∀ a' < selectorLowFullFoldCutoff (mid x hp), ∀ g < (2*mid x hp).choose a',
      ∀ t < outer x hp, ∀ deg < selectorLowFullFoldCutoff (mid x hp),
      ∀ j ≤ wbChRem (mid x hp) a' (wbChCo (2*mid x hp) a' g)*l2Win x hp/outer x hp,
      ∀ q < (l2Win x hp).choose j,
      ∀ u < wbE (outer x hp) (l2Win x hp) (wbChOpp (mid x hp) side a' (wbChCo (2*mid x hp) a' g)) t,
        ((wbCell tbl (outer x hp) (selectorLowFullFoldCutoff (mid x hp)) (l2Win x hp)
            ((l2wcPre (2*mid x hp) a'+g)*(plan.shiftsL.length*plan.shiftsR.length)+
              rank₀%(plan.shiftsL.length*plan.shiftsR.length)) t
            (wbCode (outer x hp) (l2Win x hp) (wbChOpp (mid x hp) side a' (wbChCo (2*mid x hp) a' g)) t u)
            deg (l2wcPre (l2Win x hp) j+q) : ℕ) : ℤ) ∈ live₂ ∧
        μ₂ (wbCell tbl (outer x hp) (selectorLowFullFoldCutoff (mid x hp)) (l2Win x hp)
            ((l2wcPre (2*mid x hp) a'+g)*(plan.shiftsL.length*plan.shiftsR.length)+
              rank₀%(plan.shiftsL.length*plan.shiftsR.length)) t
            (wbCode (outer x hp) (l2Win x hp) (wbChOpp (mid x hp) side a' (wbChCo (2*mid x hp) a' g)) t u)
            deg (l2wcPre (l2Win x hp) j+q)) =
          wbVal (outer x hp) (l2Win x hp) (wbChOpp (mid x hp) side a' (wbChCo (2*mid x hp) a' g)) t
            (wbChRem (mid x hp) a' (wbChCo (2*mid x hp) a' g)) (wbJof (l2Win x hp) j q)
            (fun L => μ₁ (rb+1+((L*4^(mid x hp)+wbChMask a' (wbChCo (2*mid x hp) a' g))*(2*mid x hp+1)+deg))) u) :
    ∀ (_ : NeZero (outer x hp)) (hW : l2Win x hp ≤ outer x hp) (rank : ℕ), rank < l2Copies x hp plan →
      rank%(plan.shiftsL.length*plan.shiftsR.length) = rank₀%(plan.shiftsL.length*plan.shiftsR.length) →
      ∀ G : L2WGroup (mid x hp) (outer x hp), G.start < outer x hp →
        G.opp = l2wbvoOpp x hp plan side rank → G.rem = l2wbvoRem x hp plan side rank →
        G.key = lowWindowMixedGroupAnchor (l2wInside x hp hW G)
          (lowWindowMixedGroupKey (l2wInside x hp hW G) G.key) →
        ∀ deg < selectorLowFullFoldCutoff (mid x hp), ∀ c < l2wInner x hp hW G,
          ((tbl+l2wbvoIdx (outer x hp) (4^(2*outer x hp)) (selectorLowFullFoldCutoff (mid x hp))
              (2^l2Win x hp) rank G.start (l2wKeyCode G.key) deg+c : ℕ) : ℤ) ∈ live₂ ∧
          μ₂ (tbl+l2wbvoIdx (outer x hp) (4^(2*outer x hp)) (selectorLowFullFoldCutoff (mid x hp))
              (2^l2Win x hp) rank G.start (l2wKeyCode G.key) deg+c) =
            l2wbvoVal x hp plan hW side raw rank G deg c := by
  intro inst hW rank hrank hrk G hst hopp hrem hanc deg hdeg c hc
  have hcut := l2wc_cutoff_le (mid x hp)
  -- the rank
  obtain ⟨a',ha',g,hg,u,hu,hrkE⟩ := l2wc_decomp (S := 2*mid x hp) (cut := selectorLowFullFoldCutoff (mid x hp))
    (T := plan.shiftsL.length*plan.shiftsR.length) (c := rank) (by rw [← l2wc_copies_eq]; exact hrank)
  have hu0 : u = rank₀%(plan.shiftsL.length*plan.shiftsR.length) := by
    rw [← hrk,hrkE,wbTab_mod hu]
  obtain ⟨hmask,hoppE,hremE⟩ := wbm_channel_done x hp plan side ha' hg hu
  rw [← hrkE] at hmask hoppE hremE
  -- the rare set
  have hcB : c < wbBall (l2Win x hp) (G.rem*l2Win x hp/outer x hp) := by
    rw [l2wInner_eq_bv] at hc; exact hc
  obtain ⟨j,hj,q,hq,rfl⟩ := wbm_decompC hcB
  -- the anchor
  have hκ : ∀ q' : Fin (outer x hp),
      (Sum.inl q' ∈ selectorLowMixedCyclicSites hW G.opp (l2wStart x hp G) → (G.key (.inl q')).2 = false) ∧
      (Sum.inr q' ∈ selectorLowMixedCyclicSites hW G.opp (l2wStart x hp G) → (G.key (.inr q')).1 = false) :=
    fun q' => wbm_anchorBits_done (l2wInside x hp hW G) G.key hanc q'
  obtain ⟨huE,hcode⟩ := wbm_anchor_done hW G.opp (l2wStart x hp G) G.key hκ
  have hstart : (l2wStart x hp G).val = G.start := Nat.mod_eq_of_lt hst
  rw [hstart] at huE hcode
  have hrem' : G.rem = wbChRem (mid x hp) a' (wbChCo (2*mid x hp) a' g) := hrem.trans hremE
  have hopp' : G.opp = wbChOpp (mid x hp) side a' (wbChCo (2*mid x hp) a' g) := hopp.trans hoppE
  have hj' : j ≤ wbChRem (mid x hp) a' (wbChCo (2*mid x hp) a' g)*l2Win x hp/outer x hp := by
    rw [← hrem']; exact hj
  have huE' : wbEmitIdx (outer x hp) (l2Win x hp) G.opp G.start G.key <
      wbE (outer x hp) (l2Win x hp) (wbChOpp (mid x hp) side a' (wbChCo (2*mid x hp) a' g)) G.start := by
    rw [← hopp']; exact huE
  obtain ⟨hlive,hval⟩ := hA2 a' ha' g hg G.start hst deg hdeg j hj' q hq _ huE'
  rw [← hopp',← hu0,← hrkE,hcode] at hlive hval
  rw [← hrem'] at hval
  unfold wbCell at hlive hval
  refine ⟨hlive,?_⟩
  rw [hval,frontierL2WBVO_value_done x hp plan hW side raw rank G deg _ hc]
  -- the contraction
  have hJ : ∀ i, i ∈ (l2wCoord x hp hW G ⟨_,hc⟩).val.map (Function.Embedding.subtype _) ↔
      i ∈ selectorLowMixedCyclicSites hW G.opp (l2wStart x hp G) ∧
        wbJof (l2Win x hp) j q (wbJx (outer x hp) (l2wStart x hp G).val (wbSiteP i)) = true := by
    intro i; rw [hstart]; exact wbm_coord_done x hp hW G hst hj hq hc i
  have hR : ∀ o : LowRunOuterLetters (outer x hp),
      (fun L => μ₁ (rb+1+((L*4^(mid x hp)+wbChMask a' (wbChCo (2*mid x hp) a' g))*(2*mid x hp+1)+deg)))
        (l2wbvOuterIdx o) = (lowRunChannelRoot side raw (l2wbvoChan x hp plan rank) o).coeff deg := by
    intro o
    obtain ⟨hR1,-,-,hR4⟩ := hRoots
    have hlt := wbTab_idx_lt (l2wbr_outerIdx_lt o) (l2wbr_chMask_lt (l2wbvoChan x hp plan rank))
      (show deg < 2*mid x hp+1 by omega)
    have hsz : l2wbvRootsSize x hp = 12^(outer x hp)*4^(mid x hp)*(2*mid x hp+1) := rfl
    simp only
    rw [← hmask,hμ₁ _ (by omega)]
    exact hR4 _ o deg (by omega)
  have := wbm_contr_done hW G.opp (l2wStart x hp G) G.rem _ (wbJof (l2Win x hp) j q) hJ G.key hκ
    (lowRunChannelRoot side raw (l2wbvoChan x hp plan rank)) deg
    (fun L => μ₁ (rb+1+((L*4^(mid x hp)+wbChMask a' (wbChCo (2*mid x hp) a' g))*(2*mid x hp+1)+deg))) hR
  rw [hstart] at this
  exact this


set_option maxHeartbeats 8000000 in
/-- (composition) The tables procedure from its parts. -/
theorem wbTabF_of_pre (pre : ∀ ps : PlanStage, Nonempty (WBPre ps)) (ps : PlanStage) (sR kR : ℕ) : Nonempty (L2WBVOTables ps sR kR) := by
  obtain ⟨A1⟩ := pre ps
  obtain ⟨D0⟩ := frontierL2WBVO_sites_done
  obtain ⟨D1⟩ := frontierL2WBVO_fill_done
  obtain ⟨D2⟩ := frontierL2WBVO_yates_done
  obtain ⟨D3⟩ := frontierL2WBVO_emit_done
  obtain ⟨Dj⟩ := frontierL2WBVO_J_of_done D0 D1 D2 D3
  obtain ⟨Ct⟩ := frontierL2WBVO_TD_of_done Dj
  obtain ⟨B⟩ := frontierL2WBVO_ch_of_done Ct
  obtain ⟨A2⟩ := frontierL2WBVO_all_of_done B
  refine ⟨{
    lib := wbTabLib A1 A2
    entry := 0
    C := 2*A1.C+A2.C+20
    depth := A1.depth+A2.depth+1
    scratch := A1.scratch
    scratch_poly := A1.scratch_poly
    word := fun pars => A1.word pars+wbWord (l2wbrOut pars) (polyBound sR kR pars)
    word_poly := wbTab_poly_add A1.word_poly (wbm_wordPoly_done sR kR)
    spec := ?_ }⟩
  intro base P hInst lim d x _ hp source plan gh mem live rb e rank₀ w raw hLaid hlayrb hRoots hbound
    hrank₀ hk hDep hSp hsw hWd
  obtain ⟨hb0,hI1,hI2⟩ := wbTabLib_installed A1 A2 hInst
  obtain ⟨hp1,hp2,hp3,hp4,hp5⟩ := wbm_params_done x hp hk
  have hDep' : d+(A1.depth+A2.depth+1) ≤ lim.depth := hDep
  have hd : d < lim.depth := by omega
  have hWd' : ((A1.word (foldedScratchOracleTask.pars x)+
      wbWord (outer x hp) (polyBound sR kR (foldedScratchOracleTask.pars x)) : ℕ) : ℤ) ≤ lim.word := by
    have : l2wbrOut (foldedScratchOracleTask.pars x) = outer x hp := l2wbrOut_eq x hp
    rw [← this]; exact_mod_cast hWd
  have hW1 : ((A1.word (foldedScratchOracleTask.pars x) : ℕ) : ℤ) ≤ lim.word := by
    have : ((A1.word (foldedScratchOracleTask.pars x) : ℕ) : ℤ) ≤
        ((A1.word (foldedScratchOracleTask.pars x)+
          wbWord (outer x hp) (polyBound sR kR (foldedScratchOracleTask.pars x)) : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_add_right _ _
    omega
  have hW2 : ((wbWord (outer x hp) (polyBound sR kR (foldedScratchOracleTask.pars x)) : ℕ) : ℤ) ≤
      lim.word := by
    have : ((wbWord (outer x hp) (polyBound sR kR (foldedScratchOracleTask.pars x)) : ℕ) : ℤ) ≤
        ((A1.word (foldedScratchOracleTask.pars x)+
          wbWord (outer x hp) (polyBound sR kR (foldedScratchOracleTask.pars x)) : ℕ) : ℤ) := by
      exact_mod_cast Nat.le_add_left _ _
    omega
  -- the roots
  have hR1 := hRoots.1
  have hsz : l2wbvRootsSize x hp = 12^(outer x hp)*4^(mid x hp)*(2*mid x hp+1) := rfl
  rw [hsz] at hR1
  have hle : gh.lay+11 ≤ e := by omega
  have hRB := wbm_rootsBound_done hRoots hbound
  -- the copies
  have hcop : l2Copies x hp plan = l2wcPre (2*mid x hp) (selectorLowFullFoldCutoff (mid x hp))*
      (plan.shiftsL.length*plan.shiftsR.length) := l2wc_copies_eq
  have hsh : 0 < plan.shiftsL.length*plan.shiftsR.length := by
    rcases Nat.eq_zero_or_pos (plan.shiftsL.length*plan.shiftsR.length) with h|h
    · rw [hcop,h,Nat.mul_zero] at hrank₀; omega
    · exact h
  -- the clock
  have hge := wbm_line_ge_done (M := mid x hp) (k := outer x hp) (W := l2Win x hp)
    (cut := selectorLowFullFoldCutoff (mid x hp)) (by omega) (by omega) hp4
  rw [wbm_line x hp] at hge
  obtain ⟨hc1,hc2,hc3⟩ := wbTab_clock (C1 := A1.C) (C2 := A2.C) hge (wbm_line x hp)
  refine IMeets.of_body hb0 ?_
  unfold wbEntryBody
  -- the prelude
  have hA1 := A1.spec (base+1) P hI1 lim (d+1) x hp source plan gh mem live rb e rank₀ w hLaid hle
    hrank₀ hk (by omega) hSp hsw hW1
  refine IEnds.callToThen hA1 ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; exact hc1) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl <;> simp [Expr.Safe]
  · simp [Expr.val,frame]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl|rfl <;> simp [OracleNativeExpressionReads]
  rintro ret₁ μ₁ live₁ ⟨cx,tbl,aA,rfl,hL1,hF1,hHdr,hHdrL,hItL,hIt,hcx,hCx,hCxL,hMat,htbl,haA,hfS⟩
  have hμ₁ : ∀ z < e, μ₁ z = mem z := fun z hz => hF1 z (Or.inl hz)
  -- the channels
  have hRB₁ : ∀ i < 12^(outer x hp)*4^(mid x hp)*(2*mid x hp+1), ((rb+1+i : ℕ) : ℤ) ∈ live₁ ∧
      |μ₁ (rb+1+i)| ≤ (polyBound sR kR (foldedScratchOracleTask.pars x) : ℤ) := by
    intro i hi
    obtain ⟨a1,a2⟩ := hRB i hi
    exact ⟨hL1 a1,by rw [hμ₁ _ (by omega)]; exact a2⟩
  have hA2 := A2.spec (base+1+(A1.lib (base+1)).length) P hI2 lim (d+1) μ₁ live₁ cx (mid x hp) (outer x hp)
    (l2Win x hp) (selectorLowFullFoldCutoff (mid x hp)) (plan.shiftsL.length*plan.shiftsR.length)
    (rank₀%(plan.shiftsL.length*plan.shiftsR.length)) rb tbl aA
    (polyBound sR kR (foldedScratchOracleTask.pars x)) (decide (w = 1)) hCx hCxL hMat hp1 hp2 hp3 hp4 hp5
    (Nat.mod_lt _ hsh) hRB₁ (by omega) (by omega) (by rw [haA,hcop]) (by omega) (by omega) hsw hW2
  refine IEnds.callToThen hA2 ⟨?_,?_⟩ ?_ hd
    (by simp only [Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; exact hc2) ?_
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl; simp [Expr.Safe]
  · simp [Expr.val,frame,setLocal]
  · intro y hy
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hy
    rcases hy with rfl; simp [OracleNativeExpressionReads]
  rintro ret₂ μ₂ live₂ ⟨hL2,hF2,hV2⟩
  -- return `e`
  refine IEnds.setTo (e : ℤ) ⟨by simp [Expr.Safe],by simp [Expr.val,frame,setLocal]⟩
    (by simp [OracleNativeExpressionReads]) (by simp only [Expr.cost]; exact hc3) ?_
  dsimp only
  have hF : ∀ z, (z < e ∨ aA+wbArA (mid x hp) (outer x hp) (l2Win x hp) ≤ z) → μ₂ z = mem z := by
    intro z hz
    rcases hz with hz|hz
    · rw [hF2 z (Or.inl (by omega))]; exact hF1 z (Or.inl hz)
    · rw [hF2 z (Or.inr hz)]; exact hF1 z (Or.inr hz)
  have hF2' : ∀ z < tbl, μ₂ z = μ₁ z := fun z hz => hF2 z (Or.inl hz)
  refine ⟨e,aA+wbArA (mid x hp) (outer x hp) (l2Win x hp),by simp [frame,setLocal],le_rfl,by omega,hfS,
    hL1.trans hL2,fun z hz => hF z hz,?_⟩
  refine ⟨tbl,e+7,fun i hi => ?_,fun i a b => hL2 (hHdrL i a b),by omega,by omega,
    fun i a b => hL2 (hItL i a b),fun rem hrem => ?_,?_,?_⟩
  · have : i < 7 := by simpa using hi
    rw [hF2' _ (by omega)]; exact hHdr i hi
  · rw [hF2' _ (by omega)]; exact hIt rem hrem
  · rw [haA]; unfold wbBlk; simp only [Nat.mul_assoc]; omega
  · exact wbTabF_vals x hp plan (decide (w = 1)) raw rank₀ mem μ₁ μ₂ live live₂ rb e tbl hRoots hμ₁ hrank₀ hV2


/-- The outer tables stage. -/
theorem frontierL2WBVO_tables_done : stub_pi% @frontierL2WBVO_tables.stmt :=
  fun ps sR kR => wbTabF_of_pre frontierL2WBVO_pre_done ps sR kR

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block P: the prefetch of the prep header and the state addresses
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- `13 = W`, `14..19 = M(pr..pr+5)` (`16` unused), `20, 21, 22 = st+W, st+2W, st+3W`. -/
def lfPBlock : Stmt :=
  .set 13 (v 1 +' v 2) ;;
  .set 14 (M (v 11)) ;; .set 15 (M (v 11 +' k 1)) ;; .set 17 (M (v 11 +' k 3)) ;;
  .set 18 (M (v 11 +' k 4)) ;; .set 19 (M (v 11 +' k 5)) ;;
  .set 20 (v 12 +' v 13) ;; .set 21 (v 12 +' v 13 +' v 13) ;; .set 22 (v 12 +' v 13 +' v 13 +' v 13)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfPBlock_iends {σ : State} {r : Set ℤ} {M k pr st p2 pn sv rg nR : ℕ}
    (l1 : σ.loc 1 = M) (l2 : σ.loc 2 = k) (l11 : σ.loc 11 = pr) (l12 : σ.loc 12 = st)
    (hp0 : σ.mem pr = p2) (hp1 : σ.mem (pr+1) = pn) (hp3 : σ.mem (pr+3) = sv)
    (hp4 : σ.mem (pr+4) = rg) (hp5 : σ.mem (pr+5) = nR)
    (hlp : ∀ i < 6, ((pr+i : ℕ) : ℤ) ∈ r) (hsp : pr+6 ≤ lim.space)
    (hst : st+3*(M+k) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hp2w : (p2 : ℤ) ≤ lim.word) (hpnw : (pn : ℤ) ≤ lim.word) (hsvw : (sv : ℤ) ≤ lim.word)
    (hrgw : (rg : ℤ) ≤ lim.word) (hnRw : (nR : ℤ) ≤ lim.word) (hMk : ((M+k : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d lfPBlock σ r 100 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 13 = ((M+k : ℕ) : ℤ) ∧ σ'.loc 14 = p2 ∧ σ'.loc 15 = pn ∧
      σ'.loc 17 = sv ∧ σ'.loc 18 = rg ∧ σ'.loc 19 = nR ∧ σ'.loc 20 = ((st+(M+k) : ℕ) : ℤ) ∧
      σ'.loc 21 = ((st+2*(M+k) : ℕ) : ℤ) ∧ σ'.loc 22 = ((st+3*(M+k) : ℕ) : ℤ) ∧
      ∀ y, (y < 13 ∨ 23 ≤ y ∨ y = 16) → σ'.loc y = σ.loc y := by
  have hMk0 : (0:ℤ) ≤ ((M+k : ℕ) : ℤ) := by positivity
  have hst0 : (0:ℤ) ≤ st := by positivity
  have hstw : ((st+3*(M+k) : ℕ) : ℤ) ≤ lim.word := by
    have : ((st+3*(M+k) : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hst
    linarith
  unfold lfPBlock
  refine IEnds.setAtThen' ((M+k : ℕ) : ℤ) ?_ (by simp [Expr.val, Op.eval, l1, l2])
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l1, l2, abs_le, true_and]
    push_cast at hMk ⊢
    and_intros <;> linarith
  refine IEnds.loadReg (x := 14) (a := 11) pr (by simp [Function.update_apply, l11]) (by omega)
    (by simpa using hlp 0 (by norm_num)) (by simp [Expr.cost]) ?_
  refine IEnds.loadAddK (x := 15) (a := 11) (c := 1) (pr+1) (by simp [Function.update_apply, l11])
    (by omega) hsw (by simpa using hlp 1 (by norm_num)) (by norm_num; omega) (by simp [Expr.cost]) ?_
  refine IEnds.loadAddK (x := 17) (a := 11) (c := 3) (pr+3) (by simp [Function.update_apply, l11])
    (by omega) hsw (by simpa using hlp 3 (by norm_num)) (by norm_num; omega) (by simp [Expr.cost]) ?_
  refine IEnds.loadAddK (x := 18) (a := 11) (c := 4) (pr+4) (by simp [Function.update_apply, l11])
    (by omega) hsw (by simpa using hlp 4 (by norm_num)) (by norm_num; omega) (by simp [Expr.cost]) ?_
  refine IEnds.loadAddK (x := 19) (a := 11) (c := 5) (pr+5) (by simp [Function.update_apply, l11])
    (by omega) hsw (by simpa using hlp 5 (by norm_num)) (by norm_num; omega) (by simp [Expr.cost]) ?_
  rw [hp0, hp1, hp3, hp4, hp5]
  refine IEnds.setAtThen' ((st+(M+k) : ℕ) : ℤ) ?_
    (by simp [Expr.val, Op.eval, Function.update_apply, l12] <;> (push_cast; ring))
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    simp [Function.update_apply, l12]
    push_cast at hstw ⊢
    and_intros <;> linarith
  refine IEnds.setAtThen' ((st+2*(M+k) : ℕ) : ℤ) ?_
    (by simp [Expr.val, Op.eval, Function.update_apply, l12] <;> (push_cast; ring))
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    simp [Function.update_apply, l12]
    push_cast at hstw ⊢
    and_intros <;> linarith
  refine IEnds.set (e := v 12 +' v 13 +' v 13 +' v 13) (x := 22) ?_ (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
    simp [Function.update_apply, l12]
    push_cast at hstw ⊢
    and_intros <;> linarith
  refine ⟨by simp, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun y hy => ?_⟩
  all_goals try (simp [Function.update_apply, l12]; done)
  all_goals try (simp [Function.update_apply, l12]; push_cast; ring; done)
  all_goals try (simp only [Function.update_apply]; split_ifs <;> first | omega | rfl)

end
end
end Frontier
end APSPResearch
end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf, block E (scan): the normal bits of the private block's outer sites

The outer sites of the private block `Q` are its complement, listed in descending site order
(`retainedIndices`). The scan walks the sites `t = W-1-u` downwards and counts the letters `< 2`
(the non-private ones); a letter `1` adds `2^count`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- Registers `13 = W`, `14 = p2`, `20 = sN`; `50 = nb`, `52 = count`; `51` loop; `53`, `54` temps. -/
def lfEBody2 : Stmt :=
  .set 53 (v 13 -' v 51 -' k 1) ;; .set 54 (M (v 20 +' v 53)) ;; .set 53 (M (v 14 +' v 52)) ;;
  .ite (v 54 =' k 1) (.set 50 (v 50 +' v 53)) .skip ;;
  .ite (v 54 <' k 2) (.set 52 (v 52 +' k 1)) .skip

def lfEBlock2 : Stmt :=
  .set 50 (k 0) ;; .set 52 (k 0) ;; Stmt.for 51 (v 13) lfEBody2 ;;
  .ite (v 52 =' v 2) .skip (.set 30 (k 0))

/-- The scan state after `u` sites: `(count, nb)`. -/
def lfNbRec (μ : ℕ → ℤ) (sN W : ℕ) : ℕ → ℕ × ℤ
  | 0 => (0, 0)
  | u+1 =>
    ((lfNbRec μ sN W u).1 + (if μ (sN+(W-1-u)) < 2 then 1 else 0),
      (lfNbRec μ sN W u).2 + (if μ (sN+(W-1-u)) = 1 then ((2^(lfNbRec μ sN W u).1 : ℕ) : ℤ) else 0))

theorem lfNbRec_bounds (μ : ℕ → ℤ) (sN W : ℕ) (u : ℕ) :
    (lfNbRec μ sN W u).1 ≤ u ∧ 0 ≤ (lfNbRec μ sN W u).2 ∧
      (lfNbRec μ sN W u).2 ≤ ((2^(lfNbRec μ sN W u).1 : ℕ) : ℤ) - 1 := by
  induction u with
  | zero => simp [lfNbRec]
  | succ u ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hp : (0:ℤ) < ((2^(lfNbRec μ sN W u).1 : ℕ) : ℤ) := by positivity
    simp only [lfNbRec]
    by_cases hv : μ (sN+(W-1-u)) = 1
    · have hl : μ (sN+(W-1-u)) < 2 := by omega
      rw [if_pos hl, if_pos hv]
      refine ⟨by omega, by positivity, ?_⟩
      rw [pow_succ]; push_cast at h3 hp ⊢; linarith
    · by_cases hl : μ (sN+(W-1-u)) < 2
      · rw [if_pos hl, if_neg hv]
        refine ⟨by omega, by simpa using h2, ?_⟩
        rw [pow_succ]; push_cast at h3 hp ⊢; linarith
      · rw [if_neg hl, if_neg hv]
        exact ⟨by omega, by simpa using h2, by simpa using h3⟩

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfEBody2_iends {σ : State} {r : Set ℤ} {W p2 sN j : ℕ}
    (l13 : σ.loc 13 = W) (l14 : σ.loc 14 = p2) (l20 : σ.loc 20 = sN) (l51 : σ.loc 51 = j)
    (hj : j < W) (hmem : ∀ t < W, ∃ a : ℤ, a < 4 ∧ σ.mem (sN+t) = a)
    (hlN : ((sN+(W-1-j) : ℕ) : ℤ) ∈ r) (hsN : sN+(W-1-j) < lim.space)
    (hP2 : ∀ t ≤ W, σ.mem (p2+t) = ((2^t : ℕ) : ℤ))
    (hlP : ∀ t ≤ W, ((p2+t : ℕ) : ℤ) ∈ r) (hsP : ∀ t ≤ W, p2+t < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^W : ℕ) : ℤ) ≤ lim.word)
    {c : ℕ} {n : ℤ} (l52 : σ.loc 52 = c) (l50 : σ.loc 50 = n)
    (hc : c = (lfNbRec σ.mem sN W j).1) (hn : n = (lfNbRec σ.mem sN W j).2) :
    IEnds lim P d lfEBody2 σ r 120 fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 51 = j ∧
      σ'.loc 52 = ((lfNbRec σ.mem sN W (j+1)).1 : ℕ) ∧ σ'.loc 50 = (lfNbRec σ.mem sN W (j+1)).2 ∧
      ∀ y, (y < 50 ∨ 55 ≤ y) → σ'.loc y = σ.loc y := by
  obtain ⟨hb1, hb2, hb3⟩ := lfNbRec_bounds σ.mem sN W j
  rw [← hc] at hb1 hb3
  rw [← hn] at hb2 hb3
  have hb2W : (2:ℤ)^W ≤ lim.word := by exact_mod_cast hbig
  have hcW : c < W := by omega
  have h2c : ((2^c : ℕ) : ℤ) + ((2^c : ℕ) : ℤ) ≤ 2^W := by
    have : 2^(c+1) ≤ 2^W := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : ((2^(c+1) : ℕ) : ℤ) ≤ ((2^W : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this ⊢; linarith [pow_succ (2:ℤ) c]
  push_cast at hb3
  have hpc : (0:ℤ) < 2^c := by positivity
  have hWw : (W : ℤ) ≤ lim.word := by
    have : W < 2^W := Nat.lt_two_pow_self
    have : (W : ℤ) ≤ 2^W := by exact_mod_cast this.le
    linarith
  obtain ⟨a, ha4, ha⟩ := hmem (W-1-j) (by omega)
  refine IEnds.setAtThen' (((W-1-j : ℕ) : ℤ)) ?_ (by simp [Expr.val, Op.eval, l13, l51]; omega)
    (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l13, l51, abs_le, true_and]
    and_intros <;> omega
  refine IEnds.loadSum (x := 54) (a := 20) (b := 53) (sN+(W-1-j))
    (by simp [Function.update_apply, l20] <;> (push_cast; ring)) hsN hsw hlN (by simp [Expr.cost]) ?_
  rw [ha]
  refine IEnds.loadSum (x := 53) (a := 14) (b := 52) (p2+c)
    (by simp [Function.update_apply, l14, l52]) (hsP c hcW.le) hsw (hlP c hcW.le) (by simp [Expr.cost]) ?_
  rw [hP2 c hcW.le]
  have hstep1 : (lfNbRec σ.mem sN W (j+1)).1 = c + (if a < 2 then 1 else 0) := by
    simp only [lfNbRec, ha, hc]
  have hstep2 : (lfNbRec σ.mem sN W (j+1)).2 =
      n + (if a = 1 then ((2^c : ℕ) : ℤ) else 0) := by
    simp only [lfNbRec, ha, hc, hn]
  rw [hstep1, hstep2]
  refine IEnds.seq 40 (Q₁ := fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
      σ'.loc 50 = n + (if a = 1 then ((2^c : ℕ) : ℤ) else 0) ∧ σ'.loc 52 = c ∧ σ'.loc 51 = j ∧
      σ'.loc 54 = a ∧ ∀ y, (y < 50 ∨ 55 ≤ y) → σ'.loc y = σ.loc y) ?_ ?_ (by simp [Expr.cost])
  · refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost])
    · intro hh
      have h1 : a = 1 := by simpa [Cond.Holds, Expr.val, Function.update_apply] using hh
      refine IEnds.set (by
        simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and]
        simp [Function.update_apply, l50, l52]
        push_cast at h2c ⊢
        and_intros <;> linarith) (reads_reg rfl)
        (by simp [Expr.cost]) ?_
      refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, fun y hy => ?_⟩
      · simp [Function.update_apply, l50, h1]
      · simp [Function.update_apply, l52]
      · simp [Function.update_apply, l51]
      · simp [Function.update_apply]
      · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
    · intro hh
      have h1 : a ≠ 1 := fun h => hh (by simp [Cond.Holds, Expr.val, Function.update_apply, h])
      refine IEnds.skip ⟨rfl, rfl, ?_, ?_, ?_, ?_, fun y hy => ?_⟩
      · simp [Function.update_apply, l50, h1]
      · simp [Function.update_apply, l52]
      · simp [Function.update_apply, l51]
      · simp [Function.update_apply]
      · simp only [Function.update_apply]; split_ifs <;> first | omega | rfl
  · rintro σ1 r1 ⟨hm1, hr1, h50, h52, h51, h54, hfr⟩
    subst hr1
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; omega) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost])
    · intro hh
      have h1 : a < 2 := by simpa [Cond.Holds, Expr.val, h54] using hh
      refine IEnds.set (by
        simp only [Expr.Safe, Expr.val, Op.eval, abs_le, true_and, h52]
        push_cast; and_intros <;> linarith) (reads_reg rfl) (by simp [Expr.cost]) ?_
      refine ⟨hm1, rfl, by simp [h51], ?_, ?_, fun y hy => ?_⟩
      · simp [h52, h1]
      · simp [Function.update_apply, h50, h1]
      · simp only [Function.update_apply]; split_ifs with hy2
        · omega
        · exact hfr y hy
    · intro hh
      have h1 : ¬ a < 2 := fun h => hh (by simp [Cond.Holds, Expr.val, h54, h])
      refine IEnds.skip ⟨hm1, rfl, h51, ?_, ?_, hfr⟩
      · simp [h52, h1]
      · simp [h50, h1]

theorem lfEBlock2_iends {σ : State} {r : Set ℤ} {W k p2 sN : ℕ}
    (l2 : σ.loc 2 = k) (l13 : σ.loc 13 = W) (l14 : σ.loc 14 = p2) (l20 : σ.loc 20 = sN)
    (hmem : ∀ t < W, ∃ a : ℤ, a < 4 ∧ σ.mem (sN+t) = a)
    (hlN : ∀ t < W, ((sN+t : ℕ) : ℤ) ∈ r) (hsN : ∀ t < W, sN+t < lim.space)
    (hP2 : ∀ t ≤ W, σ.mem (p2+t) = ((2^t : ℕ) : ℤ))
    (hlP : ∀ t ≤ W, ((p2+t : ℕ) : ℤ) ∈ r) (hsP : ∀ t ≤ W, p2+t < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw64 : 64 ≤ lim.word)
    (hbig : ((2^W : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d lfEBlock2 σ r (140*W+80) fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 50 = (lfNbRec σ.mem sN W W).2 ∧
      σ'.loc 52 = ((lfNbRec σ.mem sN W W).1 : ℕ) ∧
      σ'.loc 30 = (if ((lfNbRec σ.mem sN W W).1 : ℤ) = (k : ℤ) then σ.loc 30 else 0) ∧
      ∀ y, ((y < 50 ∨ 55 ≤ y) ∧ y ≠ 30) → σ'.loc y = σ.loc y := by
  have hWw : (W : ℤ) ≤ lim.word := by
    have : W < 2^W := Nat.lt_two_pow_self
    have : (W : ℤ) ≤ ((2^W : ℕ) : ℤ) := by exact_mod_cast this.le
    linarith
  unfold lfEBlock2
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
    (by simp [Expr.cost]) ?_
  refine IEnds.seq (W*(1+120+7)+6) (Q₁ := fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧
    σ'.loc 50 = (lfNbRec σ.mem sN W W).2 ∧ σ'.loc 52 = ((lfNbRec σ.mem sN W W).1 : ℕ) ∧
    ∀ y, (y < 50 ∨ 55 ≤ y) → σ'.loc y = σ.loc y) ?_ ?_ (by simp [Expr.cost]; omega)
  · have key := IEnds.readLoop (lim := lim) (P := P) (d := d)
      (σ := ⟨Function.update (Function.update σ.loc 50 0) 52 0, σ.mem⟩)
      (r := r) (i := 51) (kr := 13) (body := lfEBody2) (n := W) (Tb := 120) (T := W*(1+120+7)+6)
      (fun j L => L 50 = (lfNbRec σ.mem sN W j).2 ∧ L 52 = ((lfNbRec σ.mem sN W j).1 : ℕ) ∧
        ∀ y, (y < 50 ∨ 55 ≤ y) → L y = σ.loc y)
      (by norm_num) ?_ ?_ ?_ hWw ?_ (le_refl _)
    · refine key.mono (le_refl _) ?_
      rintro σ' r' ⟨hm, hr, hi, h50, h52, hfr⟩
      exact ⟨hm, hr, h50, h52, hfr⟩
    · rintro j L v ⟨h1, h2, h4⟩
      refine ⟨by simpa using h1, by simpa using h2, fun y hy => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      · omega
      · exact h4 y hy
    · rintro j L ⟨-, -, h4⟩
      rw [h4 13 (by omega), l13]
    · simp [lfNbRec]
      intro y hy
      simp only [Function.update_apply]
      split_ifs <;> first | omega | rfl
    · intro j hj σ' hm hj51 ⟨h1, h2, h4⟩
      have e13 : σ'.loc 13 = W := by rw [h4 13 (by omega), l13]
      have e14 : σ'.loc 14 = p2 := by rw [h4 14 (by omega), l14]
      have e20 : σ'.loc 20 = sN := by rw [h4 20 (by omega), l20]
      have hm' : σ'.mem = σ.mem := hm
      have := lfEBody2_iends (P := P) (d := d) (σ := σ') (r := r) (W := W) (p2 := p2) (sN := sN)
        (j := j) e13 e14 e20 hj51 hj (by rw [hm']; exact hmem)
        (by have := hlN (W-1-j) (by omega); rwa [show sN+(W-1-j) = sN+(W-1-j) from rfl] at this)
        (hsN _ (by omega)) (by rw [hm']; exact hP2) hlP hsP hsw hw64 hbig
        (c := (lfNbRec σ.mem sN W j).1) (n := (lfNbRec σ.mem sN W j).2) (by rw [h2]) (by rw [h1])
        (by rw [hm']) (by rw [hm'])
      refine this.mono (by omega) ?_
      rintro σ'' r'' ⟨hm'', hr'', hj'', h52', h50', hfr'⟩
      refine ⟨by rw [hm'', hm'], hr'', hj'', by rw [h50', hm'], by rw [h52', hm'], fun y hy => ?_⟩
      rw [hfr' y hy, h4 y hy]
  · rintro σ1 r1 ⟨hm1, hr1, h50, h52, hfr⟩
    subst hr1
    have h2' : σ1.loc 2 = k := by rw [hfr 2 (by omega), l2]
    have h30 : σ1.loc 30 = σ.loc 30 := hfr 30 (by omega)
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost] <;> omega)
    · intro hh
      have h1 : ((lfNbRec σ.mem sN W W).1 : ℤ) = k := by
        simpa [Cond.Holds, Expr.val, h52, h2'] using hh
      refine IEnds.skip ⟨hm1, rfl, h50, h52, ?_, fun y hy => hfr y hy.1⟩
      rw [if_pos h1, h30]
    · intro hh
      have h1 : ¬ ((lfNbRec σ.mem sN W W).1 : ℤ) = k := fun h => hh (by simp [Cond.Holds, Expr.val, h52, h2', h])
      refine IEnds.set (by simp [Expr.Safe]; omega) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
      refine ⟨hm1, rfl, by simp [Function.update_apply, h50], by simp [Function.update_apply, h52],
        by simp [Function.update_apply, h1], fun y hy => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      · omega
      · exact hfr y hy.1

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf run: the memory facts and the sequencing helper
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Sequencing with times that add. -/
theorem IEnds.seqM {σ : State} {r : Set ℤ} {s₁ s₂ : Stmt} {Q : State → Set ℤ → Prop}
    (T₁ T₂ : ℕ) {Q₁ : State → Set ℤ → Prop} (h₁ : IEnds lim P d s₁ σ r T₁ Q₁)
    (h₂ : ∀ σ' r', Q₁ σ' r' → IEnds lim P d s₂ σ' r' T₂ Q) :
    IEnds lim P d (s₁ ;; s₂) σ r (T₁+T₂) Q :=
  IEnds.seq T₁ h₁ (fun σ' r' h => (h₂ σ' r' h).mono (by omega) (fun _ _ h => h)) (by omega)

end

/-- The memory facts the leaf program reads, with `W = M+k`, state at `st`, prep tables `p2`, `sv`,
`rg`, sorted masks at `sc`, gates at `gt`, bands at `bt`. -/
structure LfFacts (lim : Limits) (mem : ℕ → ℤ) (r : Set ℤ)
    (M k W sc B bt gt pr st p2 sv rg nR : ℕ) : Prop where
  hW : M+k = W
  hsw : (lim.space : ℤ) ≤ lim.word
  hw64 : 64 ≤ lim.word
  hbig : ((4^(W+1) : ℕ) : ℤ) ≤ lim.word
  hdr0 : ∃ pn : ℕ, (pn : ℤ) ≤ lim.word ∧ mem pr = p2 ∧ mem (pr+1) = pn ∧ mem (pr+3) = sv ∧ mem (pr+4) = rg ∧ mem (pr+5) = nR
  hlpr : ∀ z, pr ≤ z → z < pr+6 → (z : ℤ) ∈ r
  hspr : pr+6 ≤ lim.space
  hP2 : ∀ t ≤ W, mem (p2+t) = ((2^t : ℕ) : ℤ)
  hlP2 : ∀ z, p2 ≤ z → z < p2+W+1 → (z : ℤ) ∈ r
  hsP2 : p2+W < lim.space
  hlSt : ∀ z, st ≤ z → z < st+4*W+M → (z : ℤ) ∈ r
  hsSt : st+4*W+M ≤ lim.space
  hNa : ∀ t < W, ∃ a : ℤ, a < 4 ∧ mem (st+W+t) = a
  hbits : ∀ q < W+M, mem (st+3*W+q) = 0 ∨ mem (st+3*W+q) = 1
  hsvb : ∀ q < M, (mem (sv+q) = 0 ∨ mem (sv+q) = 1) ∧ (mem (sv+M+q) = 0 ∨ mem (sv+M+q) = 1)
  hlSv : ∀ z, sv ≤ z → z < sv+2*M → (z : ℤ) ∈ r
  hsSv : sv+2*M ≤ lim.space
  hlR : ∀ z, rg ≤ z → z < rg+nR*(W+2) → (z : ℤ) ∈ r
  hsR : rg+nR*(W+2) ≤ lim.space
  hlS : ∀ j < B, ((sc+j : ℕ) : ℤ) ∈ r
  hsS : sc+B ≤ lim.space
  hBlt : B < 2^(W+1)
  hmono : ∀ i j, i < j → j < B → mem (sc+i) < mem (sc+j)
  hGl : ∀ c < B*2^M, ((gt+1+c : ℕ) : ℤ) ∈ r
  hGs : gt+1+B*2^M ≤ lim.space
  hGb : ∀ c < B*2^M, mem (gt+1+c) = 0 ∨ mem (gt+1+c) = 1
  hBl : ∀ c < B*(2^k*2^k*(2^M*2^M)), ((bt+1+c : ℕ) : ℤ) ∈ r
  hBs : bt+1+B*(2^k*2^k*(2^M*2^M)) ≤ lim.space
  hBb : ∀ c < B*(2^k*2^k*(2^M*2^M)), |mem (bt+1+c)| ≤ ((2^k : ℕ) : ℤ)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf run, stage 1: prefetch, rare counts, crop test, run test, catalog search
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 8000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- The state after stage 1. -/
def LfS1 (σ0 σ' : State) (r r' : Set ℤ) (sc B st p2 sv rg nR W : ℕ) (w run : ℤ) : Prop :=
  σ'.mem = σ0.mem ∧ r' = r ∧ (∀ y, y < 13 → σ'.loc y = σ0.loc y) ∧
  σ'.loc 13 = W ∧ σ'.loc 14 = p2 ∧ σ'.loc 17 = sv ∧ σ'.loc 20 = ((st+W : ℕ) : ℤ) ∧
  σ'.loc 22 = ((st+3*W : ℕ) : ℤ) ∧
  σ'.loc 23 = lfASumN σ0.mem (st+W) W ∧ σ'.loc 24 = lfASumO σ0.mem (st+2*W) W ∧
  σ'.loc 25 = lfASumM σ0.mem (st+W) W ∧
  ∃ cnt ≤ B, (∀ j < cnt, σ0.mem (sc+j) ≤ lfASumM σ0.mem (st+W) W) ∧
    (∀ j, cnt ≤ j → j < B → lfASumM σ0.mem (st+W) W < σ0.mem (sc+j)) ∧
    σ'.loc 48 = (cnt : ℤ) - 1 ∧
    σ'.loc 30 = (if lfBOk σ0.mem rg W (st+W) (st+2*W) nR ∧
      (if w = 1 then lfASumN σ0.mem (st+W) W - lfASumO σ0.mem (st+2*W) W
        else lfASumO σ0.mem (st+2*W) W - lfASumN σ0.mem (st+W) W) + W = run ∧
      (1 ≤ cnt ∧ σ0.mem (sc+(cnt-1)) = lfASumM σ0.mem (st+W) W) then 1 else 0)

/-- The time of stage 1. -/
def lfT1 (W nR : ℕ) : ℕ := 100+((70*W+60)+((nR*(100*W+208)+20)+(60+(200*W+400))))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfRun1 {σ : State} {r : Set ℤ} {M k W sc B bt gt pr st p2 sv rg nR : ℕ} {w run : ℤ}
    (F : LfFacts lim σ.mem r M k W sc B bt gt pr st p2 sv rg nR)
    (l1 : σ.loc 1 = M) (l2 : σ.loc 2 = k) (l3 : σ.loc 3 = sc) (l4 : σ.loc 4 = B)
    (l7 : σ.loc 7 = w) (l8 : σ.loc 8 = run) (l11 : σ.loc 11 = pr) (l12 : σ.loc 12 = st) :
    IEnds lim P d (lfPBlock ;; lfABlock ;; lfBBlock ;; lfCBlock ;; lfDBlock) σ r (lfT1 W nR)
      fun σ' r' => LfS1 σ σ' r r' sc B st p2 sv rg nR W w run := by
  obtain ⟨pn, hpnw, h0, h1, h3, h4, h5⟩ := F.hdr0
  have hW := F.hW
  have hW0 : (W : ℤ) ≤ lim.word := by
    have : W < 4^(W+1) := lt_of_lt_of_le Nat.lt_two_pow_self
      (by rw [show 4 = 2^2 by rfl, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
    have : (W : ℤ) ≤ ((4^(W+1) : ℕ) : ℤ) := by exact_mod_cast this.le
    linarith [F.hbig]
  have h2W : 2*(W : ℤ) ≤ lim.word := by
    have : 2*W < 4^(W+1) := by
      have : 2*W < 2^(W+1) := by
        have := @Nat.lt_two_pow_self W; rw [pow_succ]; omega
      exact lt_of_lt_of_le this (Nat.pow_le_pow_left (by norm_num) _)
    have : (2*W : ℤ) ≤ ((4^(W+1) : ℕ) : ℤ) := by exact_mod_cast this.le
    linarith [F.hbig]
  have hMk : ((M+k : ℕ) : ℤ) ≤ lim.word := by rw [hW]; exact hW0
  have hp2w : (p2 : ℤ) ≤ lim.word := by
    have : (p2 : ℤ) ≤ lim.space := by exact_mod_cast (by have := F.hsP2; omega : p2 ≤ lim.space)
    linarith [F.hsw]
  have hrgw : (rg : ℤ) ≤ lim.word := by
    have : (rg : ℤ) ≤ lim.space := by exact_mod_cast (by have := F.hsR; omega : rg ≤ lim.space)
    linarith [F.hsw]
  have hnRw : (nR : ℤ) ≤ lim.word := by
    have : nR ≤ rg+nR*(W+2) := by nlinarith
    have : (nR : ℤ) ≤ lim.space := by exact_mod_cast (by have := F.hsR; omega : nR ≤ lim.space)
    linarith [F.hsw]
  have hsvw : (sv : ℤ) ≤ lim.word := by
    have : (sv : ℤ) ≤ lim.space := by exact_mod_cast (by have := F.hsSv; omega : sv ≤ lim.space)
    linarith [F.hsw]
  have hSN : ∀ t < W, st+W+t < lim.space := fun t ht => by have := F.hsSt; omega
  have hSO : ∀ t < W, st+2*W+t < lim.space := fun t ht => by have := F.hsSt; omega
  have hLN : ∀ t < W, ((st+W : ℕ) : ℤ) + (t : ℤ) ∈ r := fun t ht => by
    have := F.hlSt (st+W+t) (by omega) (by omega); push_cast at this ⊢; exact this
  have hLO : ∀ t < W, ((st+2*W : ℕ) : ℤ) + (t : ℤ) ∈ r := fun t ht => by
    have := F.hlSt (st+2*W+t) (by omega) (by omega); push_cast at this ⊢; exact this
  have hLP : ∀ t < W, ((p2 : ℤ) + (t : ℤ)) ∈ r := fun t ht => by
    have := F.hlP2 (p2+t) (by omega) (by omega); push_cast at this ⊢; exact this
  have hmaskw : ((2^W : ℕ) : ℤ) ≤ lim.word := by
    have : 2^W ≤ 4^(W+1) := le_trans (Nat.pow_le_pow_left (by norm_num) W)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have : ((2^W : ℕ) : ℤ) ≤ ((4^(W+1) : ℕ) : ℤ) := by exact_mod_cast this
    linarith [F.hbig]
  have hP := lfPBlock_iends (P := P) (d := d) (σ := σ) (r := r) (M := M) (k := k) (pr := pr)
    (st := st) (p2 := p2) (pn := pn) (sv := sv) (rg := rg) (nR := nR) l1 l2 l11 l12 h0 h1 h3 h4 h5
    (fun i hi => by have := F.hlpr (pr+i) (by omega) (by omega); simpa using this) F.hspr
    (by rw [hW]; have := F.hsSt; omega) F.hsw F.hw64 (by simpa using hp2w) hpnw hsvw hrgw hnRw hMk
  unfold lfT1
  refine IEnds.seqM 100 _ hP ?_
  rintro σ1 r1 ⟨hm1, hr1, e13, e14, e15, e17, e18, e19, e20, e21, e22, hfr1⟩
  subst r1
  rw [hW] at e13 e20 e21 e22
  have hP2' : ∀ t < W, σ1.mem (p2+t) = ((2^t : ℕ) : ℤ) := fun t ht => by
    rw [hm1]; exact F.hP2 t ht.le
  have hSP : ∀ t < W, p2+t < lim.space := fun t ht => by have := F.hsP2; omega
  refine IEnds.seqM _ _ (lfABlock_iends (P := P) (d := d) (σ := σ1) (r := r) (W := W)
    (sN := st+W) (sO := st+2*W) (p2 := p2) e13 e14 e20 e21 hP2' hLN hLO hLP hSN hSO hSP F.hsw
    hW0 F.hw64 hmaskw) ?_
  rintro σ2 r2 ⟨hm2, hr2, a23, a24, a25, hfr2⟩
  subst r2
  rw [hm1] at a23 a24 a25
  have g13 : σ2.loc 13 = W := by rw [hfr2 13 (by omega), e13]
  have g14 : σ2.loc 14 = p2 := by rw [hfr2 14 (by omega), e14]
  have g17 : σ2.loc 17 = sv := by rw [hfr2 17 (by omega), e17]
  have g18 : σ2.loc 18 = rg := by rw [hfr2 18 (by omega), e18]
  have g19 : σ2.loc 19 = nR := by rw [hfr2 19 (by omega), e19]
  have g20 : σ2.loc 20 = ((st+W : ℕ) : ℤ) := by rw [hfr2 20 (by omega), e20]
  have g21 : σ2.loc 21 = ((st+2*W : ℕ) : ℤ) := by rw [hfr2 21 (by omega), e21]
  have g22 : σ2.loc 22 = ((st+3*W : ℕ) : ℤ) := by rw [hfr2 22 (by omega), e22]
  have hHdr : ∀ y, y < 13 → σ2.loc y = σ.loc y := fun y hy => by
    rw [hfr2 y (by omega), hfr1 y (Or.inl hy)]
  refine IEnds.seqM _ _ (lfBBlock_iends (P := P) (d := d) (σ := σ2) (r := r) (W := W) (rg := rg)
    (sN := st+W) (sO := st+2*W) (nR := nR) g13 g18 g19 g20 g21 F.hlR F.hsR hLN hLO hSN hSO F.hsw
    F.hw64) ?_
  rintro σ3 r3 ⟨hm3, hr3, b30, hfr3⟩
  subst r3
  rw [hm2, hm1] at b30
  have c13 : σ3.loc 13 = W := by rw [hfr3 13 (by omega), g13]
  have c14 : σ3.loc 14 = p2 := by rw [hfr3 14 (by omega), g14]
  have c17 : σ3.loc 17 = sv := by rw [hfr3 17 (by omega), g17]
  have c20 : σ3.loc 20 = ((st+W : ℕ) : ℤ) := by rw [hfr3 20 (by omega), g20]
  have c22 : σ3.loc 22 = ((st+3*W : ℕ) : ℤ) := by rw [hfr3 22 (by omega), g22]
  have c23 : σ3.loc 23 = lfASumN σ.mem (st+W) W := by rw [hfr3 23 (by omega), a23]
  have c24 : σ3.loc 24 = lfASumO σ.mem (st+2*W) W := by rw [hfr3 24 (by omega), a24]
  have c25 : σ3.loc 25 = lfASumM σ.mem (st+W) W := by rw [hfr3 25 (by omega), a25]
  have c3 : σ3.loc 3 = sc := by rw [hfr3 3 (by omega), hHdr 3 (by omega), l3]
  have c4 : σ3.loc 4 = B := by rw [hfr3 4 (by omega), hHdr 4 (by omega), l4]
  have c7 : σ3.loc 7 = w := by rw [hfr3 7 (by omega), hHdr 7 (by omega), l7]
  have c8 : σ3.loc 8 = run := by rw [hfr3 8 (by omega), hHdr 8 (by omega), l8]
  have hHdr3 : ∀ y, y < 13 → σ3.loc y = σ.loc y := fun y hy => by
    rw [hfr3 y (by omega), hHdr y hy]
  refine IEnds.seqM _ _ (lfCBlock_iends (P := P) (d := d) (σ := σ3) (r := r) (W := W)
    (nr := lfASumN σ.mem (st+W) W) (orr := lfASumO σ.mem (st+2*W) W) (w := w) (run := run)
    c7 c8 c13 c23 c24 (lfASumN_nonneg _ _ _) (lfASumN_le _ _ _) (lfASumO_nonneg _ _ _)
    (lfASumO_le _ _ _) hW0 h2W F.hw64) ?_
  rintro σ4 r4 ⟨hm4, hr4, d30, hfr4⟩
  subst r4
  have h13 : σ4.loc 13 = W := by rw [hfr4 13 (by omega), c13]
  have h14 : σ4.loc 14 = p2 := by rw [hfr4 14 (by omega), c14]
  have h17 : σ4.loc 17 = sv := by rw [hfr4 17 (by omega), c17]
  have h20 : σ4.loc 20 = ((st+W : ℕ) : ℤ) := by rw [hfr4 20 (by omega), c20]
  have h22 : σ4.loc 22 = ((st+3*W : ℕ) : ℤ) := by rw [hfr4 22 (by omega), c22]
  have h23 : σ4.loc 23 = lfASumN σ.mem (st+W) W := by rw [hfr4 23 (by omega), c23]
  have h24 : σ4.loc 24 = lfASumO σ.mem (st+2*W) W := by rw [hfr4 24 (by omega), c24]
  have h25 : σ4.loc 25 = lfASumM σ.mem (st+W) W := by rw [hfr4 25 (by omega), c25]
  have h3 : σ4.loc 3 = sc := by rw [hfr4 3 (by omega), c3]
  have h4 : σ4.loc 4 = B := by rw [hfr4 4 (by omega), c4]
  have hHdr4 : ∀ y, y < 13 → σ4.loc y = σ.loc y := fun y hy => by
    rw [hfr4 y (by omega), hHdr3 y hy]
  have hS : ∀ j < B, ((sc+j : ℕ) : ℤ) ∈ r := F.hlS
  have hP2'' : ∀ t ≤ W, σ4.mem (p2+t) = ((2^t : ℕ) : ℤ) := fun t ht => by
    rw [hm4, hm3, hm2, hm1]; exact F.hP2 t ht
  have hbig2 : ((2^(W+2) : ℕ) : ℤ) ≤ lim.word := by
    have : 2^(W+2) ≤ 4^(W+1) := by
      rw [show 4 = 2^2 by rfl, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have : ((2^(W+2) : ℕ) : ℤ) ≤ ((4^(W+1) : ℕ) : ℤ) := by exact_mod_cast this
    linarith [F.hbig]
  have hmask1 : lfASumM σ.mem (st+W) W + 1 ≤ lim.word := by
    have := lfASumM_le σ.mem (st+W) W
    have h : ((2^W : ℕ) : ℤ) ≤ lim.word := hmaskw
    linarith
  refine (lfDBlock_iends (P := P) (d := d) (σ := σ4) (r := r) (W := W) (sc := sc) (B := B)
    (p2 := p2) (mask := lfASumM σ.mem (st+W) W) h3 h4 h13 h14 h25 (lfASumM_nonneg _ _ _) hP2''
    (fun t ht => by have := F.hlP2 (p2+t) (by omega) (by omega); simpa using this)
    (by have := F.hsP2; omega) F.hlS F.hsS F.hBlt (fun i j hij hj => by
      rw [hm4, hm3, hm2, hm1]; exact F.hmono i j hij hj) F.hsw F.hw64 hbig2 hmask1).mono
    (by omega) ?_
  rintro σ5 r5 ⟨hm5, hr5, cnt, hcB, hlow, hhigh, e30, e48, hfr5⟩
  refine ⟨?_, hr5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cnt, hcB, ?_, ?_, e48, ?_⟩
  · exact hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  · intro y hy; rw [hfr5 y (by omega), hHdr4 y hy]
  · rw [hfr5 13 (by omega), h13]
  · rw [hfr5 14 (by omega), h14]
  · rw [hfr5 17 (by omega), h17]
  · rw [hfr5 20 (by omega), h20]
  · rw [hfr5 22 (by omega), h22]
  · rw [hfr5 23 (by omega), h23]
  · rw [hfr5 24 (by omega), h24]
  · rw [hfr5 25 (by omega), h25]
  · intro j hj; have := hlow j hj; rwa [hm4, hm3, hm2, hm1] at this
  · intro j hj hjB; have := hhigh j hj hjB; rwa [hm4, hm3, hm2, hm1] at this
  · have hmem : σ4.mem = σ.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    rw [hmem] at e30
    rw [e30, d30, b30]
    by_cases ha : lfBOk σ.mem rg W (st+W) (st+2*W) nR <;>
    by_cases hb : (if w = 1 then lfASumN σ.mem (st+W) W - lfASumO σ.mem (st+2*W) W
        else lfASumO σ.mem (st+2*W) W - lfASumN σ.mem (st+W) W) + W = run <;>
    by_cases hc : 1 ≤ cnt ∧ σ.mem (sc+(cnt-1)) = lfASumM σ.mem (st+W) W <;>
    simp [ha, hb, hc]


end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf run, stage 2: the outer bits, the middle indices, the frequency, the table reads
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 8000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- The catalog rank test is a partition point: the last entry `≤ mask` equals `mask` iff `mask`
is in the table. -/
theorem lf_exists_iff {B cnt : ℕ} {s : ℕ → ℤ} {mask : ℤ} (hlow : ∀ j < cnt, s j ≤ mask)
    (hhigh : ∀ j, cnt ≤ j → j < B → mask < s j) (hcB : cnt ≤ B)
    (hmono : ∀ i j, i < j → j < B → s i < s j) :
    (1 ≤ cnt ∧ s (cnt-1) = mask) ↔ ∃ ρ < B, s ρ = mask := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨cnt-1, by omega, h2⟩
  · rintro ⟨ρ, hρ, hs⟩
    by_cases h : ρ < cnt
    · have h1 : 1 ≤ cnt := by omega
      refine ⟨h1, ?_⟩
      by_cases h2 : ρ = cnt-1
      · rw [← h2]; exact hs
      · have := hmono ρ (cnt-1) (by omega) (by omega)
        have := hlow (cnt-1) (by omega)
        omega
    · have := hhigh ρ (by omega) hρ
      omega

theorem lfFSum1_bounds (μ : ℕ → ℤ) (side : Bool) (sB sv M : ℕ)
    (hbits : ∀ q' < M, (μ (sB+q') = 0 ∨ μ (sB+q') = 1) ∧ (μ (sB+M+q') = 0 ∨ μ (sB+M+q') = 1) ∧
      (μ (sv+q') = 0 ∨ μ (sv+q') = 1) ∧ (μ (sv+M+q') = 0 ∨ μ (sv+M+q') = 1)) :
    (0 ≤ lfFSum1 μ side sB sv M M ∧ lfFSum1 μ side sB sv M M ≤ ((2^M : ℕ) : ℤ) - 1) ∧
    (0 ≤ lfFSum2 μ side sB sv M M ∧ lfFSum2 μ side sB sv M M ≤ ((2^M : ℕ) : ℤ) - 1) ∧
    (0 ≤ lfFSumG μ sB M ∧ lfFSumG μ sB M ≤ ((2^M : ℕ) : ℤ) - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact lfF_bounds (f := fun q' => lfXor (if side then μ (sB+M+q') else μ (sB+q')) (μ (sv+q'))) M
      (fun q' hq' => by
        obtain ⟨a1, a2, a3, a4⟩ := hbits q' hq'
        exact lfXor_bit (by split <;> assumption) a3)
  · exact lfF_bounds (f := fun q' => lfXor (if side then μ (sB+q') else μ (sB+M+q')) (μ (sv+M+q'))) M
      (fun q' hq' => by
        obtain ⟨a1, a2, a3, a4⟩ := hbits q' hq'
        exact lfXor_bit (by split <;> assumption) a4)
  · exact lfF_bounds (f := fun q' => μ (sB+q')) M (fun q' hq' => (hbits q' hq').1)

theorem lf_Q_bounds (μ : ℕ → ℤ) (base k : ℕ) (hbits : ∀ q' < k, μ (base+q') = 0 ∨ μ (base+q') = 1) :
    0 ≤ lfFSumG μ base k ∧ lfFSumG μ base k ≤ ((2^k : ℕ) : ℤ) - 1 :=
  lfF_bounds (f := fun q' => μ (base+q')) k hbits

/-- The natural-number parts of the register values. -/
def lfNr (μ : ℕ → ℤ) (st W : ℕ) : ℕ := (lfASumN μ (st+W) W).toNat
def lfNb (μ : ℕ → ℤ) (st W : ℕ) : ℕ := (lfNbRec μ (st+W) W W).2.toNat
def lfWa (μ : ℕ → ℤ) (side : Bool) (st W sv M : ℕ) : ℕ := (lfFSum1 μ side (st+3*W) sv M M).toNat
def lfWb (μ : ℕ → ℤ) (side : Bool) (st W sv M : ℕ) : ℕ := (lfFSum2 μ side (st+3*W) sv M M).toNat
def lfWg (μ : ℕ → ℤ) (st W M : ℕ) : ℕ := (lfFSumG μ (st+3*W) M).toNat
def lfFq (μ : ℕ → ℤ) (st W M k : ℕ) : ℕ := (lfFSumG μ (st+3*W+M+M) k).toNat

/-- The leaf value at rank `ρ`. -/
def lfLeafVal (μ : ℕ → ℤ) (gt bt M k ρ nr nb fq wa wb wg : ℕ) : ℤ :=
  μ (gt+1+(ρ*2^M+wg)) * ((2^nr : ℕ) : ℤ) *
    μ (bt+1+(((ρ*2^k+nb)*2^k+fq)*(2^M*2^M)+(wa+2^M*wb)))

/-- The accepted case of the leaf. -/
def LfAcc (μ : ℕ → ℤ) (rg W st sc B nR k : ℕ) (w run : ℤ) : Prop :=
  lfBOk μ rg W (st+W) (st+2*W) nR ∧
  (if w = 1 then lfASumN μ (st+W) W - lfASumO μ (st+2*W) W
    else lfASumO μ (st+2*W) W - lfASumN μ (st+W) W) + W = run ∧
  (∃ ρ < B, μ (sc+ρ) = lfASumM μ (st+W) W) ∧ ((lfNbRec μ (st+W) W W).1 : ℤ) = k

/-- The time of stage 2. -/
def lfT2 (W M k : ℕ) : ℕ := (140*W+80)+((250*M+60)+((70*k+40)+300))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfRun2 {σ0 σ1 : State} {r : Set ℤ} {M k W sc B bt gt pr st p2 sv rg nR : ℕ} {w run : ℤ}
    (F : LfFacts lim σ0.mem r M k W sc B bt gt pr st p2 sv rg nR)
    (hS : LfS1 σ0 σ1 r r sc B st p2 sv rg nR W w run)
    (l1 : σ0.loc 1 = M) (l2 : σ0.loc 2 = k) (l5 : σ0.loc 5 = bt) (l6 : σ0.loc 6 = gt)
    (l7 : σ0.loc 7 = w) :
    IEnds lim P d (lfEBlock2 ;; lfFBlock ;; lfQBlock ;; lfGBlock) σ1 r (lfT2 W M k)
      fun σ' r' => σ'.mem = σ0.mem ∧ r' = r ∧ |σ'.loc 0| ≤ ((4^W : ℕ) : ℤ) ∧
        (LfAcc σ0.mem rg W st sc B nR k w run →
          ∃ ρ < B, σ0.mem (sc+ρ) = lfASumM σ0.mem (st+W) W ∧
            σ'.loc 0 = lfLeafVal σ0.mem gt bt M k ρ (lfNr σ0.mem st W) (lfNb σ0.mem st W)
              (lfFq σ0.mem st W M k) (lfWa σ0.mem (decide (w = 1)) st W sv M)
              (lfWb σ0.mem (decide (w = 1)) st W sv M) (lfWg σ0.mem st W M)) ∧
        (¬ LfAcc σ0.mem rg W st sc B nR k w run → σ'.loc 0 = 0) := by
  obtain ⟨hm1, hr1, hf1, s13, s14, s17, s20, s22, s23, s24, s25, cnt, hcB, hlow, hhigh, s48, s30⟩ := hS
  have hW := F.hW
  have hWw : (W : ℤ) ≤ lim.word := by
    have : W < 4^(W+1) := lt_of_lt_of_le Nat.lt_two_pow_self
      (by rw [show 4 = 2^2 by rfl, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
    have : (W : ℤ) ≤ ((4^(W+1) : ℕ) : ℤ) := by exact_mod_cast this.le
    linarith [F.hbig]
  have hp2W : ∀ n, n ≤ W + 1 → ((2^n : ℕ) : ℤ) ≤ lim.word := fun n hn => by
    have : 2^n ≤ 4^(W+1) := le_trans (Nat.pow_le_pow_left (by norm_num) n)
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    have : ((2^n : ℕ) : ℤ) ≤ ((4^(W+1) : ℕ) : ℤ) := by exact_mod_cast this
    linarith [F.hbig]
  have h4W : ((4^W : ℕ) : ℤ) ≤ lim.word := by
    have : 4^W ≤ 4^(W+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : ((4^W : ℕ) : ℤ) ≤ ((4^(W+1) : ℕ) : ℤ) := by exact_mod_cast this
    linarith [F.hbig]
  have hSN : ∀ t < W, st+W+t < lim.space := fun t ht => by have := F.hsSt; omega
  have hLN : ∀ t < W, ((st+W+t : ℕ) : ℤ) ∈ r := fun t ht => F.hlSt (st+W+t) (by omega) (by omega)
  have hLP : ∀ t ≤ W, ((p2+t : ℕ) : ℤ) ∈ r := fun t ht => F.hlP2 (p2+t) (by omega) (by omega)
  have hSP : ∀ t ≤ W, p2+t < lim.space := fun t ht => by have := F.hsP2; omega
  have hmem0 : ∀ t < W, ∃ a : ℤ, a < 4 ∧ σ1.mem (st+W+t) = a := fun t ht => by
    rw [hm1]; exact F.hNa t ht
  have e2 : σ1.loc 2 = k := by rw [hf1 2 (by omega), l2]
  have e1 : σ1.loc 1 = M := by rw [hf1 1 (by omega), l1]
  have e5 : σ1.loc 5 = bt := by rw [hf1 5 (by omega), l5]
  have e6 : σ1.loc 6 = gt := by rw [hf1 6 (by omega), l6]
  have e7 : σ1.loc 7 = w := by rw [hf1 7 (by omega), l7]
  unfold lfT2
  refine IEnds.seqM _ _ (lfEBlock2_iends (P := P) (d := d) (σ := σ1) (r := r) (W := W) (k := k)
    (p2 := p2) (sN := st+W) e2 s13 s14 s20 hmem0 hLN hSN (fun t ht => by rw [hm1]; exact F.hP2 t ht)
    hLP hSP F.hsw F.hw64 (hp2W W (by omega))) ?_
  rintro σ2 r2 ⟨hm2, hr2, n50, n52, n30, hfr2⟩
  subst r2
  have g1 : σ2.loc 1 = M := by rw [hfr2 1 ⟨by omega, by omega⟩, e1]
  have g7 : σ2.loc 7 = w := by rw [hfr2 7 ⟨by omega, by omega⟩, e7]
  have g14 : σ2.loc 14 = p2 := by rw [hfr2 14 ⟨by omega, by omega⟩, s14]
  have g17 : σ2.loc 17 = sv := by rw [hfr2 17 ⟨by omega, by omega⟩, s17]
  have g22 : σ2.loc 22 = ((st+3*W : ℕ) : ℤ) := by rw [hfr2 22 ⟨by omega, by omega⟩, s22]
  have g2 : σ2.loc 2 = k := by rw [hfr2 2 ⟨by omega, by omega⟩, e2]
  have g5 : σ2.loc 5 = bt := by rw [hfr2 5 ⟨by omega, by omega⟩, e5]
  have g6 : σ2.loc 6 = gt := by rw [hfr2 6 ⟨by omega, by omega⟩, e6]
  have g23 : σ2.loc 23 = lfASumN σ0.mem (st+W) W := by rw [hfr2 23 ⟨by omega, by omega⟩, s23]
  have g48 : σ2.loc 48 = (cnt : ℤ) - 1 := by rw [hfr2 48 ⟨by omega, by omega⟩, s48]
  have hmem2 : σ2.mem = σ0.mem := hm2.trans hm1
  rw [hm1] at n50 n52 n30
  have hbitsF : ∀ q' < M, (σ2.mem (st+3*W+q') = 0 ∨ σ2.mem (st+3*W+q') = 1) ∧
      (σ2.mem (st+3*W+M+q') = 0 ∨ σ2.mem (st+3*W+M+q') = 1) ∧
      (σ2.mem (sv+q') = 0 ∨ σ2.mem (sv+q') = 1) ∧
      (σ2.mem (sv+M+q') = 0 ∨ σ2.mem (sv+M+q') = 1) := fun q' hq' => by
    rw [hmem2]
    refine ⟨F.hbits q' (by omega), ?_, (F.hsvb q' hq').1, (F.hsvb q' hq').2⟩
    have := F.hbits (M+q') (by omega)
    rwa [← add_assoc] at this
  have hlSt' : ∀ q, q < 4*W+M → ((st+q : ℕ) : ℤ) ∈ r := fun q hq => F.hlSt (st+q) (by omega) (by omega)
  have hF := lfFBlock_iends (P := P) (d := d) (σ := σ2) (r := r) (M := M) (p2 := p2) (sv := sv)
    (sB := st+3*W) (w := w) g1 g7 g14 g17 g22 hbitsF (fun q hq => by rw [hmem2]; exact F.hP2 q (by omega))
    (fun q hq => by have := hlSt' (3*W+q) (by omega); rwa [← add_assoc] at this)
    (fun q hq => by have := hlSt' (3*W+M+q) (by omega); simpa [add_assoc] using this)
    (fun q hq => F.hlSv (sv+q) (by omega) (by omega))
    (fun q hq => F.hlSv (sv+M+q) (by omega) (by omega))
    (fun q hq => F.hlP2 (p2+q) (by omega) (by omega))
    (fun q hq => by have := F.hsSt; omega) (fun q hq => by have := F.hsSt; omega)
    (fun q hq => by have := F.hsSv; omega) (fun q hq => by have := F.hsSv; omega)
    (fun q hq => by have := F.hsP2; omega) (by have := F.hsSt; omega)
    (by have := F.hsSv; omega) F.hsw F.hw64 (hp2W M (by omega))
  refine IEnds.seqM _ _ hF ?_
  rintro σ3 r3 ⟨hm3, hr3, f55, f56, f57, hfr3⟩
  subst r3
  have h1 : σ3.loc 1 = M := by rw [hfr3 1 (by omega), g1]
  have h2 : σ3.loc 2 = k := by rw [hfr3 2 (by omega), g2]
  have h5 : σ3.loc 5 = bt := by rw [hfr3 5 (by omega), g5]
  have h6 : σ3.loc 6 = gt := by rw [hfr3 6 (by omega), g6]
  have h14 : σ3.loc 14 = p2 := by rw [hfr3 14 (by omega), g14]
  have h22 : σ3.loc 22 = ((st+3*W : ℕ) : ℤ) := by rw [hfr3 22 (by omega), g22]
  have h23 : σ3.loc 23 = lfASumN σ0.mem (st+W) W := by rw [hfr3 23 (by omega), g23]
  have h30 : σ3.loc 30 = σ2.loc 30 := hfr3 30 (by omega)
  have h48 : σ3.loc 48 = (cnt : ℤ) - 1 := by rw [hfr3 48 (by omega), g48]
  have h50 : σ3.loc 50 = (lfNbRec σ0.mem (st+W) W W).2 := by rw [hfr3 50 (by omega), n50]
  have hmem3 : σ3.mem = σ0.mem := hm3.trans hmem2
  rw [hmem2] at f55 f56 f57
  have hbitsQ : ∀ q' < k, σ3.mem (st+3*W+M+M+q') = 0 ∨ σ3.mem (st+3*W+M+M+q') = 1 := fun q' hq' => by
    rw [hmem3]
    have := F.hbits (M+M+q') (by omega)
    simpa [add_assoc] using this
  refine IEnds.seqM _ _ (lfQBlock_iends (P := P) (d := d) (σ := σ3) (r := r) (W := W) (M := M)
    (k := k) (p2 := p2) (sB := st+3*W) h1 h2 h14 h22 (by omega) (by have := F.hsSt; omega) hbitsQ
    (fun q hq => by rw [hmem3]; exact F.hP2 q hq.le)
    (fun q hq => by have := hlSt' (3*W+M+M+q) (by omega); simpa [add_assoc] using this)
    (fun q hq => F.hlP2 (p2+q) (by omega) (by omega))
    (fun q hq => by have := F.hsSt; omega) (fun q hq => by have := F.hsP2; omega)
    F.hsw F.hw64 (hp2W W (by omega))) ?_
  rintro σ4 r4 ⟨hm4, hr4, q72, hfr4⟩
  subst r4
  have hmem4 : σ4.mem = σ0.mem := hm4.trans hmem3
  have i1 : σ4.loc 1 = M := by rw [hfr4 1 (by omega), h1]
  have i2 : σ4.loc 2 = k := by rw [hfr4 2 (by omega), h2]
  have i5 : σ4.loc 5 = bt := by rw [hfr4 5 (by omega), h5]
  have i6 : σ4.loc 6 = gt := by rw [hfr4 6 (by omega), h6]
  have i14 : σ4.loc 14 = p2 := by rw [hfr4 14 (by omega), h14]
  have i23 : σ4.loc 23 = lfASumN σ0.mem (st+W) W := by rw [hfr4 23 (by omega), h23]
  have i30 : σ4.loc 30 = σ2.loc 30 := by rw [hfr4 30 (by omega), h30]
  have i48 : σ4.loc 48 = (cnt : ℤ) - 1 := by rw [hfr4 48 (by omega), h48]
  have i50 : σ4.loc 50 = (lfNbRec σ0.mem (st+W) W W).2 := by rw [hfr4 50 (by omega), h50]
  have i55 : σ4.loc 55 = lfFSum1 σ0.mem (decide (w = 1)) (st+3*W) sv M M := by
    rw [hfr4 55 (by omega), f55]
  have i56 : σ4.loc 56 = lfFSum2 σ0.mem (decide (w = 1)) (st+3*W) sv M M := by
    rw [hfr4 56 (by omega), f56]
  have i57 : σ4.loc 57 = lfFSumG σ0.mem (st+3*W) M := by rw [hfr4 57 (by omega), f57]
  have q72' : σ4.loc 72 = lfFSumG σ0.mem (st+3*W+M+M) k := by rw [q72, hmem3]
  have hFb := lfFSum1_bounds σ0.mem (decide (w = 1)) (st+3*W) sv M (fun q' hq' => by
    have := hbitsF q' hq'; rwa [hmem2] at this)
  obtain ⟨⟨a0, a1⟩, ⟨b0, b1⟩, ⟨g0, g1'⟩⟩ := hFb
  have hQb := lf_Q_bounds σ0.mem (st+3*W+M+M) k (fun q' hq' => by
    have := hbitsQ q' hq'; rwa [hmem3] at this)
  have hNb := lfNbRec_bounds σ0.mem (st+W) W W
  obtain ⟨hN1, hN2, hN3⟩ := hNb
  have hnr := lfASumN_nonneg σ0.mem (st+W) W
  have hnr' := lfASumN_le σ0.mem (st+W) W
  have hex := lf_exists_iff (B := B) (cnt := cnt) (s := fun j => σ0.mem (sc+j))
    (mask := lfASumM σ0.mem (st+W) W) hlow hhigh hcB (fun i j hij hj => F.hmono i j hij hj)
  beta_reduce at hex
  have hk : σ4.loc 30 = 1 ↔ LfAcc σ0.mem rg W st sc B nR k w run := by
    rw [i30, n30, s30]
    unfold LfAcc
    rw [← hex]
    by_cases a : lfBOk σ0.mem rg W (st+W) (st+2*W) nR <;>
    by_cases b : (if w = 1 then lfASumN σ0.mem (st+W) W - lfASumO σ0.mem (st+2*W) W
        else lfASumO σ0.mem (st+2*W) W - lfASumN σ0.mem (st+W) W) + W = run <;>
    by_cases c : 1 ≤ cnt ∧ σ0.mem (sc+(cnt-1)) = lfASumM σ0.mem (st+W) W <;>
    by_cases e : ((lfNbRec σ0.mem (st+W) W W).1 : ℤ) = k <;>
    simp [a, b, c, e]
  have eNr : ((lfNr σ0.mem st W : ℕ) : ℤ) = lfASumN σ0.mem (st+W) W := Int.toNat_of_nonneg hnr
  have eNb : ((lfNb σ0.mem st W : ℕ) : ℤ) = (lfNbRec σ0.mem (st+W) W W).2 := Int.toNat_of_nonneg hN2
  have eWa : ((lfWa σ0.mem (decide (w = 1)) st W sv M : ℕ) : ℤ) =
      lfFSum1 σ0.mem (decide (w = 1)) (st+3*W) sv M M := Int.toNat_of_nonneg a0
  have eWb : ((lfWb σ0.mem (decide (w = 1)) st W sv M : ℕ) : ℤ) =
      lfFSum2 σ0.mem (decide (w = 1)) (st+3*W) sv M M := Int.toNat_of_nonneg b0
  have eWg : ((lfWg σ0.mem st W M : ℕ) : ℤ) = lfFSumG σ0.mem (st+3*W) M := Int.toNat_of_nonneg g0
  have eFq : ((lfFq σ0.mem st W M k : ℕ) : ℤ) = lfFSumG σ0.mem (st+3*W+M+M) k :=
    Int.toNat_of_nonneg hQb.1
  have lWa : lfWa σ0.mem (decide (w = 1)) st W sv M < 2^M := by
    have : ((lfWa σ0.mem (decide (w = 1)) st W sv M : ℕ) : ℤ) < ((2^M : ℕ) : ℤ) := by
      rw [eWa]; linarith
    exact_mod_cast this
  have lWb : lfWb σ0.mem (decide (w = 1)) st W sv M < 2^M := by
    have : ((lfWb σ0.mem (decide (w = 1)) st W sv M : ℕ) : ℤ) < ((2^M : ℕ) : ℤ) := by
      rw [eWb]; linarith
    exact_mod_cast this
  have lWg : lfWg σ0.mem st W M < 2^M := by
    have : ((lfWg σ0.mem st W M : ℕ) : ℤ) < ((2^M : ℕ) : ℤ) := by rw [eWg]; linarith
    exact_mod_cast this
  have lFq : lfFq σ0.mem st W M k < 2^k := by
    have : ((lfFq σ0.mem st W M k : ℕ) : ℤ) < ((2^k : ℕ) : ℤ) := by rw [eFq]; linarith [hQb.2]
    exact_mod_cast this
  have lNr : lfNr σ0.mem st W ≤ W := by
    have : ((lfNr σ0.mem st W : ℕ) : ℤ) ≤ (W : ℤ) := by rw [eNr]; exact hnr'
    exact_mod_cast this
  have lNb : σ4.loc 30 = 1 → lfNb σ0.mem st W < 2^k := fun h30' => by
    have hacc := (hk.1 h30').2.2.2
    have : ((lfNb σ0.mem st W : ℕ) : ℤ) < ((2^k : ℕ) : ℤ) := by
      rw [eNb]
      have := hN3
      have hc1 : (lfNbRec σ0.mem (st+W) W W).1 = k := by exact_mod_cast hacc
      rw [hc1] at this
      push_cast at this ⊢
      linarith
    exact_mod_cast this
  have hρ : σ4.loc 30 = 1 → ∃ ρ : ℕ, σ4.loc 48 = ρ ∧ ρ < B := fun h30' => by
    have hc := hex.2 (hk.1 h30').2.2.1
    refine ⟨cnt-1, ?_, by omega⟩
    rw [i48]; have := hc.1; push_cast [Nat.cast_sub this]; ring
  refine (lfGBlock_iends (P := P) (d := d) (σ := σ4) (r := r) (W := W) (M := M) (k := k) (bt := bt)
    (gt := gt) (p2 := p2) (nr := lfNr σ0.mem st W) (B := B) (nb := lfNb σ0.mem st W)
    (fq := lfFq σ0.mem st W M k) (wa := lfWa σ0.mem (decide (w = 1)) st W sv M)
    (wb := lfWb σ0.mem (decide (w = 1)) st W sv M) (wg := lfWg σ0.mem st W M)
    i1 i2 i5 i6 i14 (by rw [i23, eNr]) (by rw [i50, eNb]) (by rw [q72', eFq]) (by rw [i55, eWa])
    (by rw [i56, eWb]) (by rw [i57, eWg]) (by omega) (by omega) lNr lNb lFq lWa lWb lWg hρ
    (fun t ht => by rw [hmem4]; exact F.hP2 t ht)
    (fun t ht => hLP t ht) (by have := F.hsP2; omega)
    (fun c hc => F.hGl c hc) F.hGs (fun c hc => by rw [hmem4]; exact F.hGb c hc)
    (fun c hc => F.hBl c hc) F.hBs (fun c hc => by rw [hmem4]; exact F.hBb c hc) F.hsw F.hw64
    h4W).mono (by omega) ?_
  rintro σ5 r5 ⟨hm5, hr5, hA, hB', hbd⟩
  refine ⟨hm5.trans hmem4, hr5, hbd, fun hacc => ?_, fun hn => hB' (fun h => hn (hk.1 h))⟩
  obtain ⟨ρ, hρB, h48, hval⟩ := hA (hk.2 hacc)
  have hc := hex.2 hacc.2.2.1
  have hρe : ρ = cnt-1 := by
    rw [i48] at h48
    have := hc.1
    have : ((ρ : ℕ) : ℤ) = ((cnt-1 : ℕ) : ℤ) := by
      rw [← h48]; push_cast [Nat.cast_sub this]; ring
    exact_mod_cast this
  subst hρe
  refine ⟨cnt-1, hρB, hc.2, ?_⟩
  rw [hval, hmem4]
  rfl

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf run: the whole leaf program
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 8000000

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

/-- The leaf program body. -/
def lfLeafBody : Stmt :=
  (lfPBlock ;; lfABlock ;; lfBBlock ;; lfCBlock ;; lfDBlock) ;;
  (lfEBlock2 ;; lfFBlock ;; lfQBlock ;; lfGBlock)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem lfRun {σ : State} {r : Set ℤ} {M k W sc B bt gt pr st p2 sv rg nR : ℕ} {w run : ℤ}
    (F : LfFacts lim σ.mem r M k W sc B bt gt pr st p2 sv rg nR)
    (l1 : σ.loc 1 = M) (l2 : σ.loc 2 = k) (l3 : σ.loc 3 = sc) (l4 : σ.loc 4 = B)
    (l5 : σ.loc 5 = bt) (l6 : σ.loc 6 = gt)
    (l7 : σ.loc 7 = w) (l8 : σ.loc 8 = run) (l11 : σ.loc 11 = pr) (l12 : σ.loc 12 = st) :
    IEnds lim P d lfLeafBody σ r (lfT1 W nR+lfT2 W M k)
      fun σ' r' => σ'.mem = σ.mem ∧ r' = r ∧ |σ'.loc 0| ≤ ((4^W : ℕ) : ℤ) ∧
        (LfAcc σ.mem rg W st sc B nR k w run →
          ∃ ρ < B, σ.mem (sc+ρ) = lfASumM σ.mem (st+W) W ∧
            σ'.loc 0 = lfLeafVal σ.mem gt bt M k ρ (lfNr σ.mem st W) (lfNb σ.mem st W)
              (lfFq σ.mem st W M k) (lfWa σ.mem (decide (w = 1)) st W sv M)
              (lfWb σ.mem (decide (w = 1)) st W sv M) (lfWg σ.mem st W M)) ∧
        (¬ LfAcc σ.mem rg W st sc B nR k w run → σ'.loc 0 = 0) := by
  unfold lfLeafBody
  refine IEnds.seqM _ _ (lfRun1 (P := P) (d := d) F l1 l2 l3 l4 l7 l8 l11 l12) ?_
  intro σ1 r1 hS
  have hr : r1 = r := hS.2.1
  subst r1
  refine (lfRun2 (P := P) (d := d) F hS l1 l2 l5 l6 l7).mono le_rfl ?_
  rintro σ' r' ⟨hm, hr', hb, h1, h2⟩
  exact ⟨hm, hr', hb, h1, h2⟩

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf link A: counts, masks and the crop test as `Finset` quantities
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- A count of the sites whose stored letter is `a`. -/
theorem lf_count {n : ℕ} (μ : ℕ → ℤ) (s : ℕ) (f : Fin n → ℕ) (a : ℤ)
    (hf : ∀ t : Fin n, μ (s+t.val) = (f t : ℤ)) :
    ∑ t ∈ Finset.range n, (if μ (s+t) = a then (1 : ℤ) else 0) =
      ((Finset.univ.filter fun t : Fin n => (f t : ℤ) = a).card : ℤ) := by
  rw [Finset.card_filter, Finset.sum_range (fun t => if μ (s+t) = a then (1 : ℤ) else 0)]
  push_cast
  exact Finset.sum_congr rfl fun t _ => by rw [hf t]

theorem lfASumN_eq {n : ℕ} (μ : ℕ → ℤ) (sN : ℕ) (N : Fin n → Fin 4)
    (hN : ∀ t : Fin n, μ (sN+t.val) = ((N t).val : ℤ)) :
    lfASumN μ sN n = ((alignedNormalRare N).card : ℤ) := by
  unfold lfASumN alignedNormalRare
  rw [lf_count μ sN (fun t => (N t).val) 3 hN]
  congr 2
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact Fin.ext (by exact_mod_cast h)
  · intro h; rw [h]; rfl

theorem lfASumO_eq {n : ℕ} (μ : ℕ → ℤ) (sO : ℕ) (O : Fin n → Fin 3)
    (hO : ∀ t : Fin n, μ (sO+t.val) = ((O t).val : ℤ)) :
    lfASumO μ sO n = ((alignedOppositeRare O).card : ℤ) := by
  unfold lfASumO alignedOppositeRare
  rw [lf_count μ sO (fun t => (O t).val) 2 hO]
  congr 2
  ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h; exact Fin.ext (by exact_mod_cast h)
  · intro h; rw [h]; rfl

theorem lfASumM_eq {n : ℕ} (μ : ℕ → ℤ) (sN : ℕ) (N : Fin n → Fin 4)
    (hN : ∀ t : Fin n, μ (sN+t.val) = ((N t).val : ℤ)) :
    lfASumM μ sN n = ((siteMask (alignedNormalPrivate N) : ℕ) : ℤ) := by
  unfold lfASumM siteMask alignedNormalPrivate
  rw [Finset.sum_range (fun t => if μ (sN+t) = 3 ∨ μ (sN+t) = 2 then ((2^t : ℕ) : ℤ) else 0)]
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hN t]
  have : ((N t).val : ℤ) = 3 ∨ ((N t).val : ℤ) = 2 ↔ N t = 2 ∨ N t = 3 := by
    constructor
    · rintro (h | h)
      · right; exact Fin.ext (by exact_mod_cast h)
      · left; exact Fin.ext (by exact_mod_cast h)
    · rintro (h | h) <;> rw [h] <;> simp
  simp only [this]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf link B: the crop test and the catalog membership
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem lfBCN_eq {n : ℕ} (μ : ℕ → ℤ) (row sN : ℕ) (N : Fin n → Fin 4) (S : Finset (Fin n))
    (hrow : ∀ t : Fin n, μ (row+t.val) = if t ∈ S then 1 else 0)
    (hN : ∀ t : Fin n, μ (sN+t.val) = ((N t).val : ℤ)) :
    lfBCN μ row sN n = ((alignedNormalRare N ∩ S).card : ℤ) := by
  unfold lfBCN alignedNormalRare
  rw [Finset.sum_range (fun t => if μ (row+t) = 1 ∧ μ (sN+t) = 3 then (1 : ℤ) else 0)]
  have : (Finset.univ.filter fun i => N i = 3) ∩ S =
      Finset.univ.filter fun t : Fin n => μ (row+t.val) = 1 ∧ μ (sN+t.val) = 3 := by
    ext t
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, hrow t, hN t]
    by_cases ht : t ∈ S
    · simp only [ht, if_true, and_true]
      constructor
      · intro h; simp [h]
      · rintro ⟨-, h⟩; exact Fin.ext (by exact_mod_cast h)
    · simp [ht]
  rw [this, Finset.card_filter]
  push_cast
  rfl

theorem lfBCO_eq {n : ℕ} (μ : ℕ → ℤ) (row sO : ℕ) (O : Fin n → Fin 3) (S : Finset (Fin n))
    (hrow : ∀ t : Fin n, μ (row+t.val) = if t ∈ S then 1 else 0)
    (hO : ∀ t : Fin n, μ (sO+t.val) = ((O t).val : ℤ)) :
    lfBCO μ row sO n = ((alignedOppositeRare O ∩ S).card : ℤ) := by
  unfold lfBCO alignedOppositeRare
  rw [Finset.sum_range (fun t => if μ (row+t) = 1 ∧ μ (sO+t) = 2 then (1 : ℤ) else 0)]
  have : (Finset.univ.filter fun i => O i = 2) ∩ S =
      Finset.univ.filter fun t : Fin n => μ (row+t.val) = 1 ∧ μ (sO+t.val) = 2 := by
    ext t
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, hrow t, hO t]
    by_cases ht : t ∈ S
    · simp only [ht, if_true, and_true]
      constructor
      · intro h; simp [h]
      · rintro ⟨-, h⟩; exact Fin.ext (by exact_mod_cast h)
    · simp [ht]
  rw [this, Finset.card_filter]
  push_cast
  rfl

theorem lfBOk_iff {n : ℕ} (μ : ℕ → ℤ) (rg sN sO nR : ℕ) (N : Fin n → Fin 4) (O : Fin n → Fin 3)
    (S : ℕ → Finset (Fin n)) (capN capO : ℕ → ℕ)
    (hN : ∀ t : Fin n, μ (sN+t.val) = ((N t).val : ℤ))
    (hO : ∀ t : Fin n, μ (sO+t.val) = ((O t).val : ℤ))
    (hrow : ∀ r < nR, ∀ t : Fin n, μ (rg+r*(n+2)+t.val) = if t ∈ S r then 1 else 0)
    (hcN : ∀ r < nR, μ (rg+r*(n+2)+n) = (capN r : ℤ))
    (hcO : ∀ r < nR, μ (rg+r*(n+2)+n+1) = (capO r : ℤ)) :
    lfBOk μ rg n sN sO nR ↔ ∀ r < nR, (alignedNormalRare N ∩ S r).card ≤ capN r ∧
      (alignedOppositeRare O ∩ S r).card ≤ capO r := by
  unfold lfBOk
  refine forall_congr' fun r => forall_congr' fun hr => ?_
  rw [lfBCN_eq μ _ sN N (S r) (hrow r hr) hN, lfBCO_eq μ _ sO O (S r) (hrow r hr) hO,
    hcN r hr, hcO r hr]
  exact and_congr (by exact_mod_cast Iff.rfl) (by exact_mod_cast Iff.rfl)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf link C: the sorted table, word indices
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem walshWordIndex_val (n : ℕ) (b : Fin n → Bool) :
    ((walshWordIndex n b).val : ℕ) = ∑ i : Fin n, (if b i then 1 else 0) * 2^i.val := by
  unfold walshWordIndex
  simp only [Equiv.trans_apply, Equiv.arrowCongr_apply, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : b i <;> simp [finTwoEquiv, h]

/-- A mask of the table is a mask of a good block. -/
theorem lf_mask_mem (x : OracleInst) (hp : 0 < x.p) (μ : ℕ → ℤ) (sc : ℕ)
    (hlen : (l2wSorted x hp).length = pcB x hp)
    (hval : ∀ j < pcB x hp, μ (sc+j) = (((l2wSorted x hp)[j]?.getD 0 : ℕ) : ℤ))
    (P : Finset (Fin (mid x hp+outer x hp))) :
    (∃ ρ < pcB x hp, μ (sc+ρ) = ((siteMask P : ℕ) : ℤ)) ↔
      ∃ hc : P.card = mid x hp,
        (⟨P, hc⟩ : WalshBandBlock (mid x hp) (outer x hp)) ∈
          selectorPhysicalGoodCatalog (mid x hp) (outer x hp) := by
  constructor
  · rintro ⟨ρ, hρ, hμ⟩
    have hl : ρ < (l2wSorted x hp).length := by omega
    rw [hval ρ hρ, List.getElem?_eq_getElem hl] at hμ
    simp only [Option.getD_some] at hμ
    have hmem := List.getElem_mem hl
    unfold l2wSorted at hmem
    rw [Finset.mem_sort] at hmem
    obtain ⟨Q, hQ, hQe⟩ := Finset.mem_map.mp hmem
    have h1 : siteMask Q.val = siteMask P := by
      rw [← l2wpm_goodMask]
      have : selectorPhysicalGoodMask Q = (l2wSorted x hp)[ρ] := hQe
      rw [this]; exact_mod_cast hμ
    have h2 : Q.val = P := siteMask_inj h1
    refine ⟨h2 ▸ Q.property, ?_⟩
    have : (⟨P, h2 ▸ Q.property⟩ : WalshBandBlock (mid x hp) (outer x hp)) = Q :=
      Subtype.ext h2.symm
    rw [this]; exact hQ
  · rintro ⟨hc, hQ⟩
    have hmem : selectorPhysicalGoodMask (⟨P, hc⟩ : WalshBandBlock (mid x hp) (outer x hp)) ∈
        l2wSorted x hp := by
      unfold l2wSorted
      rw [Finset.mem_sort]
      exact Finset.mem_map_of_mem _ hQ
    obtain ⟨ρ, hρ⟩ := List.mem_iff_getElem?.mp hmem
    have hl : ρ < (l2wSorted x hp).length := (List.getElem?_eq_some_iff.mp hρ).1
    refine ⟨ρ, by omega, ?_⟩
    rw [hval ρ (by omega), hρ, l2wpm_goodMask]
    rfl

/-- The rank found in the table points at the block's mask. -/
theorem lf_mask_rank (x : OracleInst) (hp : 0 < x.p) (μ : ℕ → ℤ) (sc : ℕ)
    (hlen : (l2wSorted x hp).length = pcB x hp)
    (hval : ∀ j < pcB x hp, μ (sc+j) = (((l2wSorted x hp)[j]?.getD 0 : ℕ) : ℤ))
    (P : Finset (Fin (mid x hp+outer x hp))) (hc : P.card = mid x hp) (ρ : ℕ) (hρ : ρ < pcB x hp)
    (hμ : μ (sc+ρ) = ((siteMask P : ℕ) : ℤ)) :
    (l2wSorted x hp)[ρ]? = some (selectorPhysicalGoodMask
      (⟨P, hc⟩ : WalshBandBlock (mid x hp) (outer x hp))) := by
  have hl : ρ < (l2wSorted x hp).length := by omega
  rw [hval ρ hρ, List.getElem?_eq_getElem hl] at hμ
  simp only [Option.getD_some] at hμ
  rw [List.getElem?_eq_getElem hl, l2wpm_goodMask]
  congr 1
  exact_mod_cast hμ

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf link D: the outer-site scan is the normal bit word of the private block
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem lf_loc_inr (M k : ℕ) (Q : WalshBandBlock M k) (j : Fin k) :
    ((binaryLocatorIndex M k Q (.inr j)) : Fin (M+k)) =
      (retainedIndices Q.valᶜ).get ⟨j.val, by
        rw [retainedIndices_length]; simp [Finset.card_compl, Q.property]⟩ := by
  rfl

theorem lf_range_rev (n : ℕ) : (List.range n).map (fun i => n-1-i) = (List.range n).reverse := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [List.getElem_reverse]

/-- The descending list of the sites below `u` steps whose letter is `< 2`. -/
def lfLdown (μ : ℕ → ℤ) (sN W u : ℕ) : List ℕ :=
  ((List.range u).map (fun i => W-1-i)).filter (fun t => decide (μ (sN+t) < 2))

theorem lfLdown_succ (μ : ℕ → ℤ) (sN W u : ℕ) :
    lfLdown μ sN W (u+1) =
      lfLdown μ sN W u ++ (if μ (sN+(W-1-u)) < 2 then [W-1-u] else []) := by
  unfold lfLdown
  rw [List.range_succ, List.map_append, List.filter_append]
  congr 1
  by_cases h : μ (sN+(W-1-u)) < 2 <;> simp [h] <;> omega

theorem lfNbRec_eq (μ : ℕ → ℤ) (sN W : ℕ) : ∀ u,
    (lfNbRec μ sN W u).1 = (lfLdown μ sN W u).length ∧
    (lfNbRec μ sN W u).2 = ∑ jj ∈ Finset.range (lfLdown μ sN W u).length,
      (if μ (sN+(lfLdown μ sN W u).getD jj 0) = 1 then ((2^jj : ℕ) : ℤ) else 0)
  | 0 => by simp [lfNbRec, lfLdown]
  | u+1 => by
    obtain ⟨h1, h2⟩ := lfNbRec_eq μ sN W u
    rw [lfLdown_succ]
    simp only [lfNbRec]
    by_cases h : μ (sN+(W-1-u)) < 2
    · simp only [h, if_true, List.length_append, List.length_singleton]
      refine ⟨by rw [h1], ?_⟩
      rw [Finset.sum_range_succ, h2, h1]
      congr 1
      · refine Finset.sum_congr rfl fun jj hjj => ?_
        rw [List.getD_append _ _ _ _ (by simpa using hjj)]
      · rw [List.getD_append_right _ _ _ _ (le_refl _)]
        simp
    · simp only [h, if_false, List.append_nil, add_zero]
      have : ¬ μ (sN+(W-1-u)) = 1 := fun e => h (by omega)
      simp [this, h1, h2]

theorem lfLdown_eq (M k : ℕ) (μ : ℕ → ℤ) (sN : ℕ) (N : Fin (M+k) → Fin 4)
    (hN : ∀ t : Fin (M+k), μ (sN+t.val) = ((N t).val : ℤ)) (Q : WalshBandBlock M k)
    (hQ : Q.val = alignedNormalPrivate N) :
    lfLdown μ sN (M+k) (M+k) = (retainedIndices Q.valᶜ).map Fin.val := by
  unfold lfLdown retainedIndices
  rw [lf_range_rev, List.filter_reverse, List.map_reverse]
  congr 1
  rw [← List.map_coe_finRange_eq_range, List.filter_map]
  congr 1
  refine List.filter_congr fun j _ => ?_
  simp only [Function.comp, hN j, hQ, alignedNormalPrivate, Finset.mem_compl, Finset.mem_filter,
    Finset.mem_univ, true_and, decide_eq_decide]
  constructor
  · intro h
    rintro (h2 | h2) <;> rw [h2] at h <;> simp at h
  · intro h
    have : (N j).val < 2 := by
      by_contra hc
      apply h
      have h4 : (N j).val < 4 := (N j).isLt
      have : (N j).val = 2 ∨ (N j).val = 3 := by omega
      rcases this with e | e
      · left; exact Fin.ext e
      · right; exact Fin.ext e
    exact_mod_cast this

theorem lfNb_link (M k : ℕ) (μ : ℕ → ℤ) (sN : ℕ) (N : Fin (M+k) → Fin 4)
    (hN : ∀ t : Fin (M+k), μ (sN+t.val) = ((N t).val : ℤ)) (Q : WalshBandBlock M k)
    (hQ : Q.val = alignedNormalPrivate N) :
    (lfNbRec μ sN (M+k) (M+k)).1 = k ∧
    (lfNbRec μ sN (M+k) (M+k)).2 = ((walshWordIndex k
      (fun jj : Fin k => decide (N (binaryLocatorIndex M k Q (.inr jj)) = 1))).val : ℤ) := by
  obtain ⟨h1, h2⟩ := lfNbRec_eq μ sN (M+k) (M+k)
  rw [lfLdown_eq M k μ sN N hN Q hQ] at h1 h2
  have hlen : (retainedIndices Q.valᶜ).length = k := by
    rw [retainedIndices_length]; simp [Finset.card_compl, Q.property]
  simp only [List.length_map, hlen] at h1 h2
  refine ⟨h1, ?_⟩
  rw [h2, walshWordIndex_val]
  push_cast
  rw [← Fin.sum_univ_eq_sum_range (fun jj => (if μ (sN+((retainedIndices Q.valᶜ).map Fin.val).getD jj 0) = 1
    then (2:ℤ)^jj else 0)) k]
  refine Finset.sum_congr rfl fun jj _ => ?_
  rw [lf_loc_inr M k Q jj]
  have hjj : jj.val < (retainedIndices Q.valᶜ).length := by rw [hlen]; exact jj.isLt
  have : ((retainedIndices Q.valᶜ).map Fin.val).getD jj.val 0 =
      ((retainedIndices Q.valᶜ).get ⟨jj.val, hjj⟩).val := by
    rw [List.getD_eq_getElem _ _ (by simpa using hjj)]
    simp
  rw [this, hN]
  generalize (retainedIndices Q.valᶜ).get ⟨jj.val, hjj⟩ = g
  by_cases h : N g = 1
  · simp [h]
  · have : ¬ (((N g).val : ℤ) = 1) := fun e => h (Fin.ext (by exact_mod_cast e))
    simp [h, this]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf link E: the register words are word indices; the leaf value is the leaf formula
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem lf_shift_apply {M : ℕ} (s : Fin M → ZMod 2) (h : Fin M → Bool) (q : Fin M) :
    (walshMiddleShift s).symm h q = decide ((if h q then (1 : ZMod 2) else 0) + -s q = 1) := by
  rfl

theorem lf_xor_bit {M : ℕ} (s : Fin M → ZMod 2) (h : Fin M → Bool) (q : Fin M) :
    l2wbvBit ((walshMiddleShift s).symm h q) = lfXor (l2wbvBit (h q)) ((s q).val : ℤ) := by
  rw [lf_shift_apply]
  generalize s q = a
  generalize h q = b
  cases b <;> fin_cases a <;> decide

/-- A sum of weighted bits is the word index. -/
theorem lf_wi_eq {M : ℕ} (f : ℕ → ℤ) (b : Fin M → Bool) (hb : ∀ q : Fin M, f q.val = l2wbvBit (b q)) :
    ∑ q ∈ Finset.range M, f q * ((2^q : ℕ) : ℤ) = ((walshWordIndex M b).val : ℤ) := by
  rw [walshWordIndex_val, Finset.sum_range (fun q => f q * ((2^q : ℕ) : ℤ))]
  push_cast
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hb q]

/-- The shifted middle word of the first half. -/
theorem lfFSum1_eq {M : ℕ} (μ : ℕ → ℤ) (side : Bool) (sB sv : ℕ) (m1 m2 : Fin M → Bool)
    (s : Fin M → ZMod 2)
    (hm1 : ∀ q : Fin M, μ (sB+q.val) = l2wbvBit (m1 q))
    (hm2 : ∀ q : Fin M, μ (sB+M+q.val) = l2wbvBit (m2 q))
    (hs : ∀ q : Fin M, μ (sv+q.val) = ((s q).val : ℤ)) :
    lfFSum1 μ side sB sv M M =
      ((walshWordIndex M ((walshMiddleShift s).symm (if side then m2 else m1))).val : ℤ) := by
  unfold lfFSum1
  refine lf_wi_eq (fun q => lfXor (if side then μ (sB+M+q) else μ (sB+q)) (μ (sv+q))) _ ?_
  intro q
  rw [lf_xor_bit, hs q]
  cases side <;> simp [hm1 q, hm2 q]

theorem lfFSum2_eq {M : ℕ} (μ : ℕ → ℤ) (side : Bool) (sB sv : ℕ) (m1 m2 : Fin M → Bool)
    (s : Fin M → ZMod 2)
    (hm1 : ∀ q : Fin M, μ (sB+q.val) = l2wbvBit (m1 q))
    (hm2 : ∀ q : Fin M, μ (sB+M+q.val) = l2wbvBit (m2 q))
    (hs : ∀ q : Fin M, μ (sv+M+q.val) = ((s q).val : ℤ)) :
    lfFSum2 μ side sB sv M M =
      ((walshWordIndex M ((walshMiddleShift s).symm (if side then m1 else m2))).val : ℤ) := by
  unfold lfFSum2
  refine lf_wi_eq (fun q => lfXor (if side then μ (sB+q) else μ (sB+M+q)) (μ (sv+M+q))) _ ?_
  intro q
  rw [lf_xor_bit, hs q]
  cases side <;> simp [hm1 q, hm2 q]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf link F: the leaf value is `l2wbvLeafF`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 8000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem lf_pow4 (M : ℕ) : 4^M = 2^M*2^M := by rw [← mul_pow]; norm_num

theorem lf_leaf_math (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)
    (band : WalshBandTransform ℤ (mid x hp) (outer x hp)) (w : ℤ) (side : Bool)
    (hside : side = decide (w = 1)) (run i j : ℕ)
    (N : Fin (mid x hp+outer x hp) → Fin 4) (O : Fin (mid x hp+outer x hp) → Fin 3)
    (μ : ℕ → ℤ) (st sc gt bt rg nR sv : ℕ)
    (hN : ∀ t : Fin (mid x hp+outer x hp), μ (st+(mid x hp+outer x hp)+t.val) = ((N t).val : ℤ))
    (hO : ∀ t : Fin (mid x hp+outer x hp), μ (st+2*(mid x hp+outer x hp)+t.val) = ((O t).val : ℤ))
    (hm1 : ∀ q : Fin (mid x hp), μ (st+3*(mid x hp+outer x hp)+q.val) =
      l2wbvBit (walshRawAddress (pcΓ x hp).1 N 3 q))
    (hm2 : ∀ q : Fin (mid x hp), μ (st+3*(mid x hp+outer x hp)+mid x hp+q.val) =
      l2wbvBit (walshRawAddress (pcΓ x hp).1 O 2 q))
    (hf : ∀ q : Fin (outer x hp), μ (st+3*(mid x hp+outer x hp)+mid x hp+mid x hp+q.val) =
      l2wbvBit (walshRawAddress (pcΓ x hp).2 O 1 q))
    (hsL : ∀ q : Fin (mid x hp), μ (sv+q.val) = ((plan.shiftsL.getD i 0 q).val : ℤ))
    (hsR : ∀ q : Fin (mid x hp), μ (sv+mid x hp+q.val) = ((plan.shiftsR.getD j 0 q).val : ℤ))
    (hreg : plan.regions = Finset.range nR)
    (hrow : ∀ r < nR, ∀ t : Fin (mid x hp+outer x hp),
      μ (rg+r*(mid x hp+outer x hp+2)+t.val) = if t ∈ plan.sites r then 1 else 0)
    (hcN : ∀ r < nR, μ (rg+r*(mid x hp+outer x hp+2)+(mid x hp+outer x hp)) =
      ((if side then plan.capR r else plan.capL r : ℕ) : ℤ))
    (hcO : ∀ r < nR, μ (rg+r*(mid x hp+outer x hp+2)+(mid x hp+outer x hp)+1) =
      ((if side then plan.capL r else plan.capR r : ℕ) : ℤ))
    (hlen : (l2wSorted x hp).length = pcB x hp)
    (hval : ∀ j < pcB x hp, μ (sc+j) = (((l2wSorted x hp)[j]?.getD 0 : ℕ) : ℤ))
    (hgate : ∀ Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp), ∀ ρ < pcB x hp,
      (l2wSorted x hp)[ρ]? = some (selectorPhysicalGoodMask Q) →
      ∀ h : Fin (mid x hp) → Bool, μ (gt+1+(ρ*2^mid x hp+l2wbvWI h)) =
        if l2wbvGate x hp plan side (if side then j else i) Q h then 1 else 0)
    (hband : ∀ Q ∈ selectorPhysicalGoodCatalog (mid x hp) (outer x hp), ∀ ρ < pcB x hp,
      (l2wSorted x hp)[ρ]? = some (selectorPhysicalGoodMask Q) →
      ∀ (nb fq : Fin (outer x hp) → Bool) (h : FoldMiddle (mid x hp)),
        μ (bt+1+l2wbvBandIdx ρ nb fq h) = walshTransformBand band Q nb fq h)
    (ret : ℤ)
    (hacc : LfAcc μ rg (mid x hp+outer x hp) st sc (pcB x hp) nR (outer x hp) w (run : ℤ) →
      ∃ ρ < pcB x hp, μ (sc+ρ) = lfASumM μ (st+(mid x hp+outer x hp)) (mid x hp+outer x hp) ∧
        ret = lfLeafVal μ gt bt (mid x hp) (outer x hp) ρ (lfNr μ st (mid x hp+outer x hp))
          (lfNb μ st (mid x hp+outer x hp)) (lfFq μ st (mid x hp+outer x hp) (mid x hp) (outer x hp))
          (lfWa μ side st (mid x hp+outer x hp) sv (mid x hp))
          (lfWb μ side st (mid x hp+outer x hp) sv (mid x hp))
          (lfWg μ st (mid x hp+outer x hp) (mid x hp)))
    (hrej : ¬ LfAcc μ rg (mid x hp+outer x hp) st sc (pcB x hp) nR (outer x hp) w (run : ℤ) →
      ret = 0) :
    ret = l2wbvLeafF x hp plan band side run i j N O := by
  have eNr : lfASumN μ (st+(mid x hp+outer x hp)) (mid x hp+outer x hp) = ((alignedNormalRare N).card : ℤ) := lfASumN_eq μ _ N hN
  have eOr : lfASumO μ (st+2*(mid x hp+outer x hp)) (mid x hp+outer x hp) = ((alignedOppositeRare O).card : ℤ) := lfASumO_eq μ _ O hO
  have eMs : lfASumM μ (st+(mid x hp+outer x hp)) (mid x hp+outer x hp) = ((siteMask (alignedNormalPrivate N) : ℕ) : ℤ) :=
    lfASumM_eq μ _ N hN
  have eCrop : lfBOk μ rg (mid x hp+outer x hp) (st+(mid x hp+outer x hp)) (st+2*(mid x hp+outer x hp)) nR ↔
      ∀ r ∈ plan.regions, (alignedNormalRare N ∩ plan.sites r).card ≤
          (if side then plan.capR r else plan.capL r) ∧
        (alignedOppositeRare O ∩ plan.sites r).card ≤
          (if side then plan.capL r else plan.capR r) := by
    rw [lfBOk_iff μ rg _ _ nR N O plan.sites _ _ hN hO hrow hcN hcO, hreg]
    simp only [Finset.mem_range]
  have eRun : ((if w = 1 then lfASumN μ (st+(mid x hp+outer x hp)) (mid x hp+outer x hp) -
        lfASumO μ (st+2*(mid x hp+outer x hp)) (mid x hp+outer x hp)
      else lfASumO μ (st+2*(mid x hp+outer x hp)) (mid x hp+outer x hp) -
        lfASumN μ (st+(mid x hp+outer x hp)) (mid x hp+outer x hp)) +
        ((mid x hp+outer x hp : ℕ) : ℤ) = (run : ℤ)) ↔
      ((if side then ((alignedNormalRare N).card : ℤ) - (alignedOppositeRare O).card
        else ((alignedOppositeRare O).card : ℤ) - (alignedNormalRare N).card) =
        (run : ℤ) - ((mid x hp+outer x hp : ℕ) : ℤ)) := by
    rw [eNr, eOr]
    subst hside
    by_cases h : w = 1 <;> simp [h] <;> constructor <;> intro h' <;> linarith
  have eMem := lf_mask_mem x hp μ sc hlen hval (alignedNormalPrivate N)
  rw [← eMs] at eMem
  unfold l2wbvLeafF
  dsimp only
  have eCap : ∀ r, (if side then plan.capR else plan.capL) r = if side then plan.capR r else plan.capL r :=
    fun r => by cases side <;> rfl
  have eCap' : ∀ r, (if side then plan.capL else plan.capR) r = if side then plan.capL r else plan.capR r :=
    fun r => by cases side <;> rfl
  by_cases hcr : (∀ r ∈ plan.regions, (alignedNormalRare N ∩ plan.sites r).card ≤
        (if side then plan.capR else plan.capL) r ∧
        (alignedOppositeRare O ∩ plan.sites r).card ≤ (if side then plan.capL else plan.capR) r) ∧
      (if side then ((alignedNormalRare N).card : ℤ) - (alignedOppositeRare O).card
        else ((alignedOppositeRare O).card : ℤ) - (alignedNormalRare N).card) =
        (run : ℤ) - ((mid x hp+outer x hp : ℕ) : ℤ)
  · rw [if_pos hcr]
    by_cases hc : (alignedNormalPrivate N).card = mid x hp
    · rw [dif_pos hc]
      by_cases hQ : (⟨alignedNormalPrivate N, hc⟩ : WalshBandBlock (mid x hp) (outer x hp)) ∈
          selectorPhysicalGoodCatalog (mid x hp) (outer x hp)
      · rw [if_pos hQ]
        have hnb := lfNb_link (mid x hp) (outer x hp) μ (st+(mid x hp+outer x hp)) N hN
          ⟨alignedNormalPrivate N, hc⟩ rfl
        have hA : LfAcc μ rg (mid x hp+outer x hp) st sc (pcB x hp) nR (outer x hp) w (run : ℤ) := by
          refine ⟨eCrop.mpr (by simpa only [eCap, eCap'] using hcr.1), eRun.mpr hcr.2,
            eMem.mpr ⟨hc, hQ⟩, by exact_mod_cast hnb.1⟩
        obtain ⟨ρ, hρ, hμρ, hret⟩ := hacc hA
        rw [hret]
        have hrank := lf_mask_rank x hp μ sc hlen hval (alignedNormalPrivate N) hc ρ hρ
          (by rw [← eMs]; exact hμρ)
        have eNr' : lfNr μ st (mid x hp+outer x hp) = (alignedNormalRare N).card := by
          unfold lfNr; rw [eNr]; simp
        have eWg : lfWg μ st (mid x hp+outer x hp) (mid x hp) =
            l2wbvWI (walshRawAddress (pcΓ x hp).1 N 3) := by
          unfold lfWg
          have := lf_wi_eq (fun q => μ (st+3*(mid x hp+outer x hp)+q)) _ hm1
          unfold lfFSumG
          rw [this]; simp [l2wbvWI]
        have eFq : lfFq μ st (mid x hp+outer x hp) (mid x hp) (outer x hp) =
            l2wbvWI (walshRawAddress (pcΓ x hp).2 O 1) := by
          unfold lfFq
          have := lf_wi_eq (fun q => μ (st+3*(mid x hp+outer x hp)+mid x hp+mid x hp+q)) _ hf
          unfold lfFSumG
          rw [show st+3*(mid x hp+outer x hp)+mid x hp+mid x hp = st+3*(mid x hp+outer x hp)+mid x hp+mid x hp from rfl]
          rw [show (∑ q ∈ Finset.range (outer x hp), μ (st+3*(mid x hp+outer x hp)+mid x hp+mid x hp+q) *
            ((2^q : ℕ) : ℤ)) = _ from this]
          simp [l2wbvWI]
        have eNb : lfNb μ st (mid x hp+outer x hp) =
            l2wbvWI (fun jj : Fin (outer x hp) =>
              decide (N (binaryLocatorIndex (mid x hp) (outer x hp) ⟨alignedNormalPrivate N, hc⟩
                (.inr jj)) = 1)) := by
          unfold lfNb; rw [hnb.2]; simp [l2wbvWI]
        have eWa : lfWa μ side st (mid x hp+outer x hp) sv (mid x hp) =
            l2wbvWI ((walshMiddleShift (plan.shiftsL.getD i 0)).symm
              (if side then walshRawAddress (pcΓ x hp).1 O 2 else walshRawAddress (pcΓ x hp).1 N 3)) := by
          unfold lfWa
          rw [lfFSum1_eq μ side (st+3*(mid x hp+outer x hp)) sv _ _ _ hm1 hm2 hsL]
          simp [l2wbvWI]
        have eWb : lfWb μ side st (mid x hp+outer x hp) sv (mid x hp) =
            l2wbvWI ((walshMiddleShift (plan.shiftsR.getD j 0)).symm
              (if side then walshRawAddress (pcΓ x hp).1 N 3 else walshRawAddress (pcΓ x hp).1 O 2)) := by
          unfold lfWb
          rw [lfFSum2_eq μ side (st+3*(mid x hp+outer x hp)) sv _ _ _ hm1 hm2 hsR]
          simp [l2wbvWI]
        have g := hgate _ hQ ρ hρ hrank (walshRawAddress (pcΓ x hp).1 N 3)
        have hh : (if side then (walshRawAddress (pcΓ x hp).1 O 2, walshRawAddress (pcΓ x hp).1 N 3)
            else (walshRawAddress (pcΓ x hp).1 N 3, walshRawAddress (pcΓ x hp).1 O 2)) =
            ((if side then walshRawAddress (pcΓ x hp).1 O 2 else walshRawAddress (pcΓ x hp).1 N 3),
             (if side then walshRawAddress (pcΓ x hp).1 N 3 else walshRawAddress (pcΓ x hp).1 O 2)) := by
          cases side <;> rfl
        have b := hband _ hQ ρ hρ hrank (fun jj : Fin (outer x hp) =>
              decide (N (binaryLocatorIndex (mid x hp) (outer x hp) ⟨alignedNormalPrivate N, hc⟩
                (.inr jj)) = 1)) (walshRawAddress (pcΓ x hp).2 O 1)
          (((walshMiddleShift (plan.shiftsL.getD i 0)).symm
              (if side then walshRawAddress (pcΓ x hp).1 O 2 else walshRawAddress (pcΓ x hp).1 N 3)),
            ((walshMiddleShift (plan.shiftsR.getD j 0)).symm
              (if side then walshRawAddress (pcΓ x hp).1 N 3 else walshRawAddress (pcΓ x hp).1 O 2)))
        unfold l2wbvBandIdx at b
        rw [lf_pow4] at b
        unfold lfLeafVal
        rw [eNr', eWg, eFq, eNb, eWa, eWb, g, hh]
        simp only [] at b ⊢
        rw [b]
        by_cases hg : l2wbvGate x hp plan side (if side then j else i) ⟨alignedNormalPrivate N, hc⟩
            (walshRawAddress (pcΓ x hp).1 N 3) = true <;> simp [hg, l2wbvBit]
      · rw [if_neg hQ]
        refine hrej fun hA => hQ ?_
        exact (eMem.mp hA.2.2.1).2
    · rw [dif_neg hc]
      refine hrej fun hA => hc ?_
      exact (eMem.mp hA.2.2.1).1
  · rw [if_neg hcr]
    refine hrej fun hA => hcr ?_
    exact ⟨by simpa only [eCap, eCap'] using eCrop.mp hA.1, eRun.mp hA.2.1⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf link G: size and monotonicity of the sorted table
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem lf_pcB_le (x : OracleInst) (hp : 0 < x.p) : pcB x hp ≤ 2^(mid x hp+outer x hp) := by
  unfold pcB
  have : ((selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).map selectorPhysicalGoodMask).card ≤
      (Finset.range (2^(mid x hp+outer x hp))).card := by
    refine Finset.card_le_card fun m hm => ?_
    obtain ⟨Q, _, rfl⟩ := Finset.mem_map.mp hm
    rw [Finset.mem_range]
    exact (walshWordIndex (mid x hp+outer x hp) (fun i => decide (i ∈ Q.val))).isLt
  simpa using this

theorem lf_sorted_mono (x : OracleInst) (hp : 0 < x.p) (μ : ℕ → ℤ) (sc : ℕ)
    (hlen : (l2wSorted x hp).length = pcB x hp)
    (hval : ∀ j < pcB x hp, μ (sc+j) = (((l2wSorted x hp)[j]?.getD 0 : ℕ) : ℤ)) :
    ∀ i j, i < j → j < pcB x hp → μ (sc+i) < μ (sc+j) := by
  intro i j hij hj
  have hs : (l2wSorted x hp).SortedLT := Finset.sortedLT_sort _
  have hi' : i < (l2wSorted x hp).length := by omega
  have hj' : j < (l2wSorted x hp).length := by omega
  rw [hval i (by omega), hval j hj, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj']
  simp only [Option.getD_some]
  exact_mod_cast hs.strictMono_get (show (⟨i, hi'⟩ : Fin _) < ⟨j, hj'⟩ from hij)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf: the size bound `4^W ≤ polyBound 24 11`
-/

set_option linter.unusedSimpArgs false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wbvf_outer_le (x : OracleInst) (hp : 0 < x.p) : outer x hp ≤ 10*mid x hp+1 := by
  have := l2wb_ceil_le (mid x hp)
  unfold outer; omega

theorem l2wbvf_pow_W_le (x : OracleInst) (hp : 0 < x.p) (pars : List ℕ)
    (hpars : pars = foldedScratchOracleTask.pars x) :
    4^(mid x hp+outer x hp) ≤ polyBound 24 11 pars := by
  subst hpars
  have h1 := l2wb_pow_mid_le x hp
  have hprod := l2wb_pars_prod x
  have hPi : 4*(x.s*x.p)+1 ≤ 4*((foldedScratchOracleTask.pars x).map (·+1)).prod := by
    rw [hprod]
    have h3 : x.s*x.p+1 ≤ (x.s+1)*(x.p+1) := by nlinarith [Nat.zero_le x.s, Nat.zero_le x.p]
    have h4 : (x.s+1)*(x.p+1) ≤ (x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))) := by
      have : 1 ≤ (x.n+1)*(x.U+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc (x.s+1)*(x.p+1) = 1*((x.s+1)*(x.p+1)) := by ring
        _ ≤ ((x.n+1)*(x.U+1))*((x.s+1)*(x.p+1)) := Nat.mul_le_mul_right _ this
        _ = _ := by ring
    omega
  have hW : mid x hp+outer x hp ≤ 11*mid x hp+1 := by have := l2wbvf_outer_le x hp; omega
  calc 4^(mid x hp+outer x hp) ≤ 4^(11*mid x hp+1) := Nat.pow_le_pow_right (by norm_num) hW
    _ = 4*(4^(mid x hp))^11 := by rw [pow_succ, ← pow_mul, mul_comm 11]; ring
    _ ≤ 4*(4*((foldedScratchOracleTask.pars x).map (·+1)).prod)^11 := by
        gcongr; omega
    _ = polyBound 24 11 (foldedScratchOracleTask.pars x) := by
        unfold polyBound; rw [mul_pow]; norm_num; ring

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Raw fill leaf: the packaged procedure `frontierL2WBV_fillLeaf_done`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxHeartbeats 8000000

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def lfLeafLib (_ : ℕ) : Program := [lfLeafBody]

theorem lf_span_nat {live : Set ℤ} {a : ℕ} {n : ℤ} (h : oracleLightDenseSpan live (a : ℤ) n)
    (z : ℕ) (h1 : a ≤ z) (h2 : (z : ℤ) < a+n) : (z : ℤ) ∈ live := by
  have := h ((z : ℤ)-a) (by omega) (by omega)
  simpa using this

theorem lf_poly_ge (pars : List ℕ) : 2^28 ≤ polyBound 28 11 pars := by
  unfold polyBound
  have : 0 < ((pars.map (· + 1)).prod) :=
    List.prod_pos (fun a ha => by
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha; omega)
  have h1 : 1 ≤ ((pars.map (· + 1)).prod)^11 := Nat.one_le_pow _ _ this
  nlinarith

theorem lf_big (x : OracleInst) (hp : 0 < x.p) :
    4^(mid x hp+outer x hp+1) ≤ polyBound 28 11 (foldedScratchOracleTask.pars x) := by
  have h := l2wbvf_pow_W_le x hp _ rfl
  unfold polyBound at h ⊢
  rw [pow_succ]
  generalize ((foldedScratchOracleTask.pars x).map (· + 1)).prod ^ 11 = Q at h ⊢
  have : 2^28 = 2^24*16 := by norm_num
  rw [this]
  nlinarith

theorem lf_time (W M k nR pairC : ℕ) (hM : M ≤ W) (hk : k ≤ W) (hn : nR ≤ pairC) :
    lfT1 W nR+lfT2 W M k ≤ (300*pairC+2000)*(W+1) := by
  unfold lfT1 lfT2
  have : nR*(100*W+208) ≤ pairC*(100*W+208) := Nat.mul_le_mul_right _ hn
  nlinarith

theorem frontierL2WBV_fillLeaf_done : stub_pi% @frontierL2WBV_fillLeaf.stmt := by
  intro ps
  refine ⟨{ lib := lfLeafLib, entry := 0, C := 300*ps.pairC+2000, depth := 0,
            word := fun pars => polyBound 28 11 pars, word_poly := ⟨28, 11, fun _ => le_rfl⟩, spec := ?_ }⟩
  intro base P hInst lim d x _ hp source plan gh mem live band sc top bt fb gt fg pr fp st w run i j
    mL mR c hLaid hSorted hBand hGate hPrep hState hi hj htop hfb hfg hfp hst hdep hsw hw
  have hb0 : P[base+0]? = some lfLeafBody := by
    rw [hInst 0 (by simp [lfLeafLib])]; simp [lfLeafLib]
  refine IMeets.of_body hb0 ?_
  obtain ⟨hlen, hval, hscB, hscL⟩ := hSorted
  obtain ⟨hbs, hbt0, hbL, hbb, hbtab⟩ := hBand
  obtain ⟨hgs, hgt0, hgL, hgb, hgtab⟩ := hGate
  obtain ⟨p2, pn, po, sv, rg, nR, hseg, hprL, hpr1, hpr2, hpr3, hpr4, hpr5, hp2L, hpnL, hpoL, hsvL,
    hrgL, hP2, hpnT, hpoT, hpnB, hsvT, hreg, hrow⟩ := hPrep
  obtain ⟨hstL, hdig, hNa, hOa, hbits, hstB⟩ := hState
  have hnR : nR ≤ ps.pairC := by
    have := hLaid.1.2.2.1.2.2.2.2.2.1
    rw [hrow.1] at this
    simpa using this
  have hbigW := lf_big x hp
  have hge := lf_poly_ge (foldedScratchOracleTask.pars x)
  have hgeZ : (((2^28 : ℕ)) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hge) hw
  have hbigZ : (((4^(mid x hp+outer x hp+1) : ℕ)) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast hbigW) hw
  have hspS : p2+(mid x hp+outer x hp+1) ≤ fp := by omega
  have hsp : ∀ {a n : ℕ}, oracleLightDenseSpan live (a : ℤ) (n : ℤ) →
      ∀ z : ℕ, a ≤ z → z < a+n → (z : ℤ) ∈ live := fun h z h1 h2 => lf_span_nat h z h1 (by omega)
  have e44 : 2^(outer x hp)*2^(outer x hp)*(2^(mid x hp)*2^(mid x hp)) = 4^(outer x hp)*4^(mid x hp) := by
    rw [← lf_pow4, ← lf_pow4]
  have hpair := (hseg 0 (by simp))
  have hpair1 := (hseg 1 (by simp))
  have hpair3 := (hseg 3 (by simp))
  have hpair4 := (hseg 4 (by simp))
  have hpair5 := (hseg 5 (by simp))
  simp at hpair hpair1 hpair3 hpair4 hpair5
  have hF : LfFacts lim mem live (mid x hp) (outer x hp) (mid x hp+outer x hp) sc (pcB x hp) bt gt pr st
      p2 sv rg nR := by
    refine ⟨rfl, hsw, ?hw64, ?hbig, ⟨pn, ?hpn, hpair, hpair1, hpair3, hpair4, hpair5⟩,
      ?hlpr, ?hspr, ?hP2, ?hlP2, ?hsP2, ?hlSt, ?hsSt, ?hNa, ?hbits, ?hsvb, ?hlSv, ?hsSv, ?hlR, ?hsR, ?hlS, ?hsS, ?hBlt, ?hmono, ?hGl, ?hGs, ?hGb, ?hBl, ?hBs, ?hBb⟩
    case hw64 => norm_num at hgeZ; linarith
    case hbig => exact hbigZ
    case hpn => 
      have : (pn : ℤ) ≤ lim.space := by exact_mod_cast (by omega : pn ≤ lim.space)
      linarith
    case hlpr => exact fun z h1 h2 => hsp hprL z h1 (by omega)
    case hspr => omega
    case hP2 => exact hpnT
    case hlP2 => exact fun z h1 h2 => hsp hpnL z h1 (by push_cast; omega)
    case hsP2 => omega
    case hlSt => exact fun z h1 h2 => hsp hstL z h1 (by unfold l2wbvStateSize; omega)
    case hsSt => unfold l2wbvStateSize at hst; omega
    case hNa => exact hNa
    case hbits => exact hbits
    case hsvb =>
      intro q hq
      have a1 := (hreg ⟨q, hq⟩).1
      have a2 := (hreg ⟨q, hq⟩).2
      have b1 := ZMod.val_lt (plan.shiftsL.getD i 0 ⟨q, hq⟩)
      have b2 := ZMod.val_lt (plan.shiftsR.getD j 0 ⟨q, hq⟩)
      simp only at a1 a2
      constructor
      · rw [a1]; omega
      · rw [a2]; omega
    case hlSv => exact fun z h1 h2 => hsp hrgL z h1 (by push_cast; omega)
    case hsSv => omega
    case hlR => exact fun z h1 h2 => hsp hP2 z h1 (by push_cast; exact_mod_cast h2)
    case hsR => omega
    case hlS => exact fun j hj => hsp hscL (sc+j) (by omega) (by omega)
    case hsS => omega
    case hBlt =>
      have := lf_pcB_le x hp
      calc pcB x hp ≤ 2^(mid x hp+outer x hp) := this
        _ < 2^(mid x hp+outer x hp+1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    case hmono => exact lf_sorted_mono x hp mem sc hlen hval
    case hGl => exact fun c hc => hsp hgL (gt+1+c) (by omega) (by push_cast; exact_mod_cast (by omega : gt+1+c < gt+(1+pcB x hp*2^mid x hp)))
    case hGs => omega
    case hGb => exact hgb
    case hBl => 
      intro c hc
      rw [e44] at hc
      exact hsp hbL (bt+1+c) (by omega) (by unfold l2wbvBandSize; push_cast; exact_mod_cast (by omega))
    case hBs => rw [e44]; unfold l2wbvBandSize at hbs; omega
    case hBb => 
      intro c hc
      rw [e44] at hc
      exact hbb c hc
  have R := lfRun (P := P) (d := d) (σ := ⟨frame [(gh.lay : ℤ), (mid x hp : ℤ), (outer x hp : ℤ), (sc : ℤ),
    (pcB x hp : ℤ), (bt : ℤ), (gt : ℤ), w, (run : ℤ), (i : ℤ), (j : ℤ), (pr : ℤ), (st : ℤ)], mem⟩)
    (r := live) (w := w) (run := run) hF (by simp [frame]) (by simp [frame]) (by simp [frame])
    (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame]) (by simp [frame])
    (by simp [frame]) (by simp [frame])
  refine R.mono ?_ ?_
  · exact lf_time _ _ _ _ _ (by omega) (by omega) hnR
  rintro σ' r' ⟨hm, hr, hb, hacc, hrej⟩
  refine ⟨hm, hr, hb, ?_⟩
  intro blockL blockR hmL hmR
  have hb' := hstB blockL blockR hmL hmR
  dsimp only at hb'
  obtain ⟨hNO, hGO, hXi⟩ := hb'
  simp only [decide_eq_true_eq] at hNO hGO hXi
  have e3 : (if decide (w = 1) = true then j else i) = (if w = 1 then j else i) := by simp
  have hrows := hrow.2
  refine lf_leaf_math x hp plan band w (decide (w = 1)) rfl run i j _ _ mem st sc gt bt rg nR sv
    (fun t => (hNO t).1) (fun t => (hNO t).2) (fun q => (hGO q).1) (fun q => (hGO q).2)
    (fun q => by simpa [add_assoc, two_mul] using hXi q)
    (fun q => (hreg q).1.trans (by simp)) (fun q => (hreg q).2.trans (by simp)) hrow.1
    (fun r hr t => (hrows r hr).1 t) (fun r hr => (hrows r hr).2.1) (fun r hr => (hrows r hr).2.2)
    hlen hval ?_ hbtab _ ?_ ?_
  · intro Q hQ ρ hρ hρQ h
    rw [e3]; exact hgtab Q hQ ρ hρ hρQ h
  · exact hacc
  · exact hrej


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # F4 math: digits of `c+1`, and the state depends on the digits only -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wf4_dig_succ (c p : ℕ) :
    l2wbvDig (c+1) p = if p < l2wbvCarry c then 0 else if p = l2wbvCarry c then l2wbvDig c p+1
      else l2wbvDig c p := by
  induction p generalizing c with
  | zero =>
    rw [l2wbvCarry_eq]
    unfold l2wbvDig
    by_cases h : c%12 = 11
    · simp [h]; omega
    · simp [h]; omega
  | succ p ih =>
    rw [l2wbvCarry_eq]
    unfold l2wbvDig at ih ⊢
    by_cases h : c%12 = 11
    · have e1 : (c+1)/12 = c/12+1 := by omega
      have := ih (c/12)
      simp only [h, ite_true]
      have e2 : (c+1)/12^(p+1) = (c/12+1)/12^p := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, e1]
      have e3 : c/12^(p+1) = (c/12)/12^p := by rw [pow_succ', ← Nat.div_div_eq_div_mul]
      rw [e2, e3]
      rw [this]
      by_cases hp : p < l2wbvCarry (c/12)
      · simp [hp] <;> omega
      · by_cases hp2 : p = l2wbvCarry (c/12)
        · simp [hp2]
        · simp [hp, hp2] <;> omega
    · have e1 : (c+1)/12 = c/12 := by omega
      have e2 : (c+1)/12^(p+1) = (c/12)/12^p := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul, e1]
      have e3 : c/12^(p+1) = (c/12)/12^p := by rw [pow_succ', ← Nat.div_div_eq_div_mul]
      rw [e2, e3]; simp only [h, ite_false, Nat.not_lt_zero, Nat.succ_ne_zero]

theorem l2wf4_dig_lt (c p : ℕ) : l2wbvDig c p < 12 := by unfold l2wbvDig; omega

theorem l2wf4_carry_dig (c : ℕ) : ∀ p < l2wbvCarry c, l2wbvDig c p = 11 := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro p hp
    rw [l2wbvCarry_eq] at hp
    by_cases h : c%12 = 11
    · simp only [h, ite_true] at hp
      cases p with
      | zero => unfold l2wbvDig; simpa using h
      | succ p =>
        have := ih (c/12) (by omega) p (by omega)
        unfold l2wbvDig at this ⊢
        rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact this
    · simp [h] at hp

theorem l2wf4_carry_ne (c : ℕ) : l2wbvDig c (l2wbvCarry c) ≠ 11 := by
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    rw [l2wbvCarry_eq]
    by_cases h : c%12 = 11
    · simp only [h, ite_true]
      have := ih (c/12) (by omega)
      unfold l2wbvDig at this ⊢
      rw [pow_succ', ← Nat.div_div_eq_div_mul]; exact this
    · simp only [h]; unfold l2wbvDig; simpa using h

theorem l2wf4_carry_lt (W c : ℕ) (h : c+1 < 12^W) : l2wbvCarry c < W := by
  by_contra hc
  push Not at hc
  have h1 := l2wbvDig_sum c W
  have h2 : ∀ i ∈ Finset.range W, l2wbvDig c i = 11 := fun i hi =>
    l2wf4_carry_dig c i (by have := Finset.mem_range.mp hi; omega)
  have h3 : ∑ i ∈ Finset.range W, l2wbvDig c i*12^i = ∑ i ∈ Finset.range W, 11*12^i :=
    Finset.sum_congr rfl fun i hi => by rw [h2 i hi]
  have h4 : ∀ n, ∑ i ∈ Finset.range n, 11*12^i + 1 = 12^n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have h5 := h4 W
  rw [h3] at h1
  have h6 : c % 12^W ≤ c := Nat.mod_le _ _
  have : c % 12^W = c := by
    have : c < 12^W := by omega
    exact Nat.mod_eq_of_lt this
  omega

/-- The state depends on the digits below `W` only. -/
theorem l2wf4_state_congr {x : OracleInst} {hp : 0 < x.p} {side : Bool} {mL mR c c' : ℕ}
    {mem : ℕ → ℤ} {live : Set ℤ} {st : ℕ}
    (hd : ∀ p < mid x hp+outer x hp, l2wbvDig c p = l2wbvDig c' p)
    (h : L2WBVFillStateAt x hp side mL mR c mem live st) :
    L2WBVFillStateAt x hp side mL mR c' mem live st := by
  have hL : ∀ b : WalshBandBlock (mid x hp) (outer x hp), ∀ t,
      l2wbvLetN c b t = l2wbvLetN c' b t ∧ l2wbvLetO c b t = l2wbvLetO c' b t := by
    intro b t
    have hlt := (finSumFinEquiv (m := mid x hp) (n := outer x hp)
      ((binaryLocatorIndex (mid x hp) (outer x hp) b).symm t)).isLt
    have := hd _ hlt
    constructor <;> apply Fin.ext <;> simp [l2wbvLetN, l2wbvLetO, l2wbvRawOf, this]
  obtain ⟨hsp,hdg,hn,ho,hb,hex⟩ := h
  refine ⟨hsp, fun p hp' => by rw [← hd p hp']; exact hdg p hp', hn, ho, hb, fun bL bR h1 h2 => ?_⟩
  obtain ⟨e1,e2,e3⟩ := hex bL bR h1 h2
  have k1 : ∀ t, (l2wbvLetN c (if side then bR else bL) t) = l2wbvLetN c' (if side then bR else bL) t :=
    fun t => (hL _ t).1
  have k2 : ∀ t, (l2wbvLetO c (if side then bL else bR) t) = l2wbvLetO c' (if side then bL else bR) t :=
    fun t => (hL _ t).2
  have kN : l2wbvLetN c (if side then bR else bL) = l2wbvLetN c' (if side then bR else bL) :=
    funext k1
  have kO : l2wbvLetO c (if side then bL else bR) = l2wbvLetO c' (if side then bL else bR) :=
    funext k2
  simp only [kN, kO] at e1 e2 e3
  exact ⟨e1, e2, e3⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # F4 math: toggling one letter xors a column of `Γ` into the address vector -/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Matrix

noncomputable section

/-- Xor of `u` with `f·g` on `0/1` integers. -/
def l2wf4Xor (u g f : ℤ) : ℤ := u+f*g-2*u*(f*g)

theorem l2wf4_zmod_val (a b : ZMod 2) : ((a+b).val : ℤ) = a.val+b.val-2*a.val*b.val := by
  fin_cases a <;> fin_cases b <;> decide

theorem l2wf4_bit_val {d : ℕ} (v : Fin d → ZMod 2) (q : Fin d) :
    l2wbvBit ((walshVectorEquiv d).symm v q) = ((v q).val : ℤ) := by
  have h : (walshVectorEquiv d).symm v q = decide (v q = 1) := rfl
  rw [h]
  unfold l2wbvBit
  generalize v q = z
  fin_cases z <;> decide

theorem l2wf4_mul_val (a b : ZMod 2) : ((a*b).val : ℤ) = a.val*b.val := by
  fin_cases a <;> fin_cases b <;> decide

theorem l2wf4_bit_toggle {M k d l : ℕ} (Γ : Matrix (Fin d) (Fin (M+k)) (ZMod 2))
    (N N' : Fin (M+k) → Fin l) (a : Fin l) (t : Fin (M+k)) (hN : ∀ t', t' ≠ t → N' t' = N t')
    (q : Fin d) :
    l2wbvBit (walshRawAddress Γ N' a q) = l2wf4Xor (l2wbvBit (walshRawAddress Γ N a q))
      ((Γ q t).val : ℤ) (if decide (N t = a) = decide (N' t = a) then 0 else 1) := by
  unfold walshRawAddress
  rw [l2wf4_bit_val, l2wf4_bit_val]
  set ind : Fin (M+k) → ZMod 2 := fun i => walshBitEquiv (decide (N i = a)) with hind
  set ind' : Fin (M+k) → ZMod 2 := fun i => walshBitEquiv (decide (N' i = a)) with hind'
  have e : ind' = ind + Pi.single t (ind' t - ind t) := by
    funext i
    by_cases hi : i = t
    · subst hi; simp
    · simp [Pi.single_apply, hi, hind, hind', hN i hi]
  have key : (Γ *ᵥ ind') q = (Γ *ᵥ ind) q + Γ q t * (ind' t - ind t) := by
    conv_lhs => rw [e]
    rw [Matrix.mulVec_add]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [key, l2wf4_zmod_val, l2wf4_mul_val]
  unfold l2wf4Xor
  have hf : ((ind' t - ind t).val : ℤ) = if decide (N t = a) = decide (N' t = a) then 0 else 1 := by
    simp only [hind, hind', walshBitEquiv, Equiv.coe_fn_mk]
    by_cases h1 : N t = a <;> by_cases h2 : N' t = a <;> simp [h1, h2] <;> decide
  rw [hf]
  ring

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-! # F4 math: the state after one digit step -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Matrix

noncomputable section

/-- The digit after the step. -/
def l2wf4Nd (d : ℕ) : ℕ := if d = 11 then 0 else d+1

theorem l2wf4_Nd_lt {d : ℕ} (h : d < 12) : l2wf4Nd d < 12 := by unfold l2wf4Nd; split_ifs <;> omega

/-- Letters of the new index agree with the old ones except at the block's image of `p`. -/
theorem l2wf4_letters {M k c c' p dn : ℕ} (b : WalshBandBlock M k) (hpW : p < M+k)
    (hdig : ∀ p' < M+k, l2wbvDig c' p' = if p' = p then dn else l2wbvDig c p') (hdn : dn < 12) :
    (∀ t, t ≠ binaryLocatorIndex M k b (finSumFinEquiv.symm ⟨p,hpW⟩) →
      l2wbvLetN c' b t = l2wbvLetN c b t ∧ l2wbvLetO c' b t = l2wbvLetO c b t) ∧
    (l2wbvLetN c' b (binaryLocatorIndex M k b (finSumFinEquiv.symm ⟨p,hpW⟩))).val = dn/3 ∧
    (l2wbvLetO c' b (binaryLocatorIndex M k b (finSumFinEquiv.symm ⟨p,hpW⟩))).val = dn%3 ∧
    (l2wbvLetN c b (binaryLocatorIndex M k b (finSumFinEquiv.symm ⟨p,hpW⟩))).val = l2wbvDig c p/3 ∧
    (l2wbvLetO c b (binaryLocatorIndex M k b (finSumFinEquiv.symm ⟨p,hpW⟩))).val = l2wbvDig c p%3 := by
  refine ⟨fun t ht => ?_, ?_, ?_, ?_, ?_⟩
  · have hne : (finSumFinEquiv ((binaryLocatorIndex M k b).symm t)).val ≠ p := by
      intro h
      apply ht
      have : (binaryLocatorIndex M k b).symm t = finSumFinEquiv.symm ⟨p,hpW⟩ := by
        apply finSumFinEquiv.injective; simp; exact Fin.ext h
      rw [← this]; simp
    have hlt := (finSumFinEquiv ((binaryLocatorIndex M k b).symm t)).isLt
    have := hdig _ hlt
    rw [if_neg hne] at this
    constructor <;> apply Fin.ext <;> simp [l2wbvLetN, l2wbvLetO, l2wbvRawOf, this]
  · have := hdig p hpW
    simp [l2wbvLetN, l2wbvRawOf, this]
  · have := hdig p hpW
    simp [l2wbvLetO, l2wbvRawOf, this]
  · simp [l2wbvLetN, l2wbvRawOf]
  · simp [l2wbvLetO, l2wbvRawOf]

theorem l2wf4_xor01 {u g f : ℤ} (hu : u = 0 ∨ u = 1) (hg : g = 0 ∨ g = 1) (hf : f = 0 ∨ f = 1) :
    l2wf4Xor u g f = 0 ∨ l2wf4Xor u g f = 1 := by
  unfold l2wf4Xor; rcases hu with rfl|rfl <;> rcases hg with rfl|rfl <;> rcases hf with rfl|rfl <;> simp

theorem l2wf4_zmod01 (z : ZMod 2) : (z.val : ℤ) = 0 ∨ (z.val : ℤ) = 1 := by
  fin_cases z <;> decide

theorem l2wf4_fN (d dn : ℕ) (hd : d < 12) (h : dn = if d = 11 then 0 else d+1) :
    (if d = 8 ∨ d = 11 then (1:ℤ) else 0) = if decide (d/3 = 3) = decide (dn/3 = 3) then 0 else 1 := by
  subst h; interval_cases d <;> decide

theorem l2wf4_fO2 (d dn : ℕ) (hd : d < 12) (h : dn = if d = 11 then 0 else d+1) :
    (if d%3 ≠ 0 then (1:ℤ) else 0) = if decide (d%3 = 2) = decide (dn%3 = 2) then 0 else 1 := by
  subst h; interval_cases d <;> decide

theorem l2wf4_fO1 (d dn : ℕ) (hd : d < 12) (h : dn = if d = 11 then 0 else d+1) :
    (if d%3 ≠ 2 then (1:ℤ) else 0) = if decide (d%3 = 1) = decide (dn%3 = 1) then 0 else 1 := by
  subst h; interval_cases d <;> decide

/-- The state after one digit step. -/
theorem l2wf4_step_state {x : OracleInst} {hp : 0 < x.p} {side : Bool} {mL mR c c' : ℕ}
    {mem mem' : ℕ → ℤ} {live : Set ℤ} {st g1 g2 top pn po p T S : ℕ}
    (hG1 : L2WGamma1At x hp mem live g1 top) (hG2 : L2WGammaAt x hp mem live g2 top)
    (hSt : L2WBVFillStateAt x hp side mL mR c mem live st)
    (hpW : p < mid x hp+outer x hp)
    (hT : mem (pn+p) = (T : ℤ)) (hTW : T < mid x hp+outer x hp)
    (hS : mem (po+p) = (S : ℤ)) (hSW : S < mid x hp+outer x hp)
    (hex : ∀ blockL blockR : WalshBandBlock (mid x hp) (outer x hp),
      siteMask blockL.val = mL → siteMask blockR.val = mR → ∀ p : Fin (mid x hp+outer x hp),
        mem (pn+p.val) =
          ((binaryLocatorIndex (mid x hp) (outer x hp) (if side then blockR else blockL)
            (finSumFinEquiv.symm p)).val : ℤ) ∧
        mem (po+p.val) =
          ((binaryLocatorIndex (mid x hp) (outer x hp) (if side then blockL else blockR)
            (finSumFinEquiv.symm p)).val : ℤ))
    (hdig : ∀ p' < mid x hp+outer x hp,
      l2wbvDig c' p' = if p' = p then l2wf4Nd (l2wbvDig c p) else l2wbvDig c p')
    (w1 : mem' (st+p) = ((l2wf4Nd (l2wbvDig c p) : ℕ) : ℤ))
    (w2 : mem' (st+(mid x hp+outer x hp)+T) = ((l2wf4Nd (l2wbvDig c p)/3 : ℕ) : ℤ))
    (w3 : mem' (st+2*(mid x hp+outer x hp)+S) = ((l2wf4Nd (l2wbvDig c p)%3 : ℕ) : ℤ))
    (w4 : ∀ q < mid x hp, mem' (st+3*(mid x hp+outer x hp)+q) =
      l2wf4Xor (mem (st+3*(mid x hp+outer x hp)+q))
        (mem (g1+q*(mid x hp+outer x hp)+T))
        (if l2wbvDig c p = 8 ∨ l2wbvDig c p = 11 then 1 else 0))
    (w5 : ∀ q < mid x hp, mem' (st+3*(mid x hp+outer x hp)+mid x hp+q) =
      l2wf4Xor (mem (st+3*(mid x hp+outer x hp)+mid x hp+q))
        (mem (g1+q*(mid x hp+outer x hp)+S))
        (if l2wbvDig c p%3 ≠ 0 then 1 else 0))
    (w6 : ∀ q < outer x hp, mem' (st+3*(mid x hp+outer x hp)+2*mid x hp+q) =
      l2wf4Xor (mem (st+3*(mid x hp+outer x hp)+2*mid x hp+q))
        (mem (g2+q*(mid x hp+outer x hp)+S))
        (if l2wbvDig c p%3 ≠ 2 then 1 else 0))
    (w7 : ∀ z, z < st+3*(mid x hp+outer x hp) → z ≠ st+p → z ≠ st+(mid x hp+outer x hp)+T →
      z ≠ st+2*(mid x hp+outer x hp)+S → mem' z = mem z)
    (w8 : ∀ z, st+4*(mid x hp+outer x hp)+mid x hp ≤ z → mem' z = mem z) :
    L2WBVFillStateAt x hp side mL mR c' mem' live st := by
  obtain ⟨hsp,hdg,hn,ho,hb,hex0⟩ := hSt
  obtain ⟨hG1a,-,-⟩ := hG1
  obtain ⟨hG2a,-,-⟩ := hG2
  set W := mid x hp+outer x hp with hWd
  have hWdef : pcW x hp = mid x hp+outer x hp := rfl
  have hdlt : l2wbvDig c p < 12 := l2wf4_dig_lt c p
  have hnd := l2wf4_Nd_lt hdlt
  generalize hdd : l2wbvDig c p = d at *
  generalize hnn : l2wf4Nd d = dn at *
  have hg1 : ∀ q < mid x hp, ∀ t < W, mem (g1+q*W+t) = 0 ∨ mem (g1+q*W+t) = 1 := by
    intro q hq t ht
    have := hG1a ⟨q,hq⟩ ⟨t,by omega⟩
    simp only [hWdef] at this
    rw [this]; exact l2wf4_zmod01 _
  have hg2 : ∀ q < outer x hp, ∀ t < W, mem (g2+q*W+t) = 0 ∨ mem (g2+q*W+t) = 1 := by
    intro q hq t ht
    have := hG2a ⟨q,hq⟩ ⟨t,by omega⟩
    simp only [hWdef] at this
    rw [this]; exact l2wf4_zmod01 _
  refine ⟨hsp, fun p' hp' => ?_, fun t ht => ?_, fun t ht => ?_, fun q hq => ?_, fun bL bR h1 h2 => ?_⟩
  · have := hdig p' hp'
    by_cases hpp : p' = p
    · subst hpp; rw [w1, this]; simp
    · rw [w7 _ (by omega) (by omega) (by omega) (by omega), hdg p' hp', this]; simp [hpp]
  · by_cases htT : t = T
    · subst htT; rw [w2]; exact ⟨dn/3, by omega, by simp⟩
    · rw [w7 _ (by omega) (by omega) (by omega) (by omega)]; exact hn t ht
  · by_cases htT : t = S
    · subst htT; rw [w3]; exact ⟨dn%3, by omega, by simp⟩
    · rw [w7 _ (by omega) (by omega) (by omega) (by omega)]; exact ho t ht
  · have hbq := hb q hq
    by_cases h1 : q < mid x hp
    · have e : st+3*W+q = st+3*W+q := rfl
      rw [w4 q h1]
      exact l2wf4_xor01 hbq (hg1 q h1 T hTW) (by split_ifs <;> simp)
    · by_cases h2 : q < 2*mid x hp
      · have e : st+3*W+q = st+3*W+mid x hp+(q-mid x hp) := by omega
        rw [e, w5 (q-mid x hp) (by omega)]
        rw [← e]
        exact l2wf4_xor01 hbq (hg1 _ (by omega) S hSW) (by split_ifs <;> simp)
      · have e : st+3*W+q = st+3*W+2*mid x hp+(q-2*mid x hp) := by omega
        rw [e, w6 (q-2*mid x hp) (by omega)]
        rw [← e]
        exact l2wf4_xor01 hbq (hg2 _ (by omega) S hSW) (by split_ifs <;> simp)
  · obtain ⟨e1,e2,e3⟩ := hex0 bL bR h1 h2
    have hpf : p < W := hpW
    obtain ⟨hpn,-⟩ := hex bL bR h1 h2 ⟨p,hpf⟩
    obtain ⟨-,hpo⟩ := hex bL bR h1 h2 ⟨p,hpf⟩
    rw [hT] at hpn; rw [hS] at hpo
    have hTf : T = (binaryLocatorIndex (mid x hp) (outer x hp) (if side then bR else bL)
        (finSumFinEquiv.symm ⟨p,hpf⟩)).val := by exact_mod_cast hpn
    have hSf : S = (binaryLocatorIndex (mid x hp) (outer x hp) (if side then bL else bR)
        (finSumFinEquiv.symm ⟨p,hpf⟩)).val := by exact_mod_cast hpo
    obtain ⟨La,Lb,Lc,Ld,Le⟩ := l2wf4_letters (if side then bR else bL) hpf hdig hnd
    obtain ⟨Ma,Mb,Mc,Md,Me⟩ := l2wf4_letters (if side then bL else bR) hpf hdig hnd
    subst hTf hSf
    generalize hTfd : binaryLocatorIndex (mid x hp) (outer x hp) (if side then bR else bL)
        (finSumFinEquiv.symm ⟨p,hpf⟩) = Tf at *
    generalize hSfd : binaryLocatorIndex (mid x hp) (outer x hp) (if side then bL else bR)
        (finSumFinEquiv.symm ⟨p,hpf⟩) = Sf at *
    rw [hdd] at Ld Le Md Me
    have hNd : dn = if d = 11 then 0 else d+1 := by rw [← hnn]; rfl
    have fN : (if d = 8 ∨ d = 11 then (1:ℤ) else 0) = if decide (l2wbvLetN c (if side then bR else bL) Tf = 3) = decide (l2wbvLetN c' (if side then bR else bL) Tf = 3) then 0 else 1 := by
      rw [l2wf4_fN d dn hdlt hNd]
      have i1 : l2wbvLetN c (if side then bR else bL) Tf = 3 ↔ d/3 = 3 := by
        rw [Fin.ext_iff, Ld]; exact Iff.rfl
      have i2 : l2wbvLetN c' (if side then bR else bL) Tf = 3 ↔ dn/3 = 3 := by
        rw [Fin.ext_iff, Lb]; exact Iff.rfl
      simp only [decide_eq_decide.mpr i1, decide_eq_decide.mpr i2]
    have fO2 : (if d%3 ≠ 0 then (1:ℤ) else 0) = if decide (l2wbvLetO c (if side then bL else bR) Sf = 2) = decide (l2wbvLetO c' (if side then bL else bR) Sf = 2) then 0 else 1 := by
      rw [l2wf4_fO2 d dn hdlt hNd]
      have i1 : l2wbvLetO c (if side then bL else bR) Sf = 2 ↔ d%3 = 2 := by
        rw [Fin.ext_iff, Me]; exact Iff.rfl
      have i2 : l2wbvLetO c' (if side then bL else bR) Sf = 2 ↔ dn%3 = 2 := by
        rw [Fin.ext_iff, Mc]; exact Iff.rfl
      simp only [decide_eq_decide.mpr i1, decide_eq_decide.mpr i2]
    have fO1 : (if d%3 ≠ 2 then (1:ℤ) else 0) = if decide (l2wbvLetO c (if side then bL else bR) Sf = 1) = decide (l2wbvLetO c' (if side then bL else bR) Sf = 1) then 0 else 1 := by
      rw [l2wf4_fO1 d dn hdlt hNd]
      have i1 : l2wbvLetO c (if side then bL else bR) Sf = 1 ↔ d%3 = 1 := by
        rw [Fin.ext_iff, Me]; exact Iff.rfl
      have i2 : l2wbvLetO c' (if side then bL else bR) Sf = 1 ↔ dn%3 = 1 := by
        rw [Fin.ext_iff, Mc]; exact Iff.rfl
      simp only [decide_eq_decide.mpr i1, decide_eq_decide.mpr i2]
    refine ⟨fun t => ?_, fun q => ?_, fun q => ?_⟩
    · have htl := t.isLt
      refine ⟨?_, ?_⟩
      · by_cases ht : t = Tf
        · subst ht; rw [w2, Lb]
        · have hne : st+W+t.val ≠ st+W+Tf.val := fun h => ht (Fin.ext (by omega))
          rw [w7 _ (by omega) (by omega) hne (by omega), (e1 t).1, (La t ht).1]
      · by_cases ht : t = Sf
        · subst ht; rw [w3, Mc]
        · have hne : st+2*W+t.val ≠ st+2*W+Sf.val := fun h => ht (Fin.ext (by omega))
          rw [w7 _ (by omega) (by omega) (by omega) hne, (e1 t).2, (Ma t ht).2]
    · have hq' := q.isLt
      refine ⟨?_, ?_⟩
      · rw [w4 q hq', (e2 q).1]
        have hg : mem (g1+q.val*W+Tf.val) = (((pcΓ x hp).1 q Tf).val : ℤ) := hG1a q ⟨Tf.val,hTW⟩
        rw [hg, fN]
        exact (l2wf4_bit_toggle (pcΓ x hp).1 _ _ 3 Tf (fun t' h => (La t' h).1) q).symm
      · rw [w5 q hq', (e2 q).2]
        have hg : mem (g1+q.val*W+Sf.val) = (((pcΓ x hp).1 q Sf).val : ℤ) := hG1a q ⟨Sf.val,hSW⟩
        rw [hg, fO2]
        exact (l2wf4_bit_toggle (pcΓ x hp).1 _ _ 2 Sf (fun t' h => (Ma t' h).2) q).symm
    · have hq' := q.isLt
      rw [w6 q hq', e3 q]
      have hg : mem (g2+q.val*W+Sf.val) = (((pcΓ x hp).2 q Sf).val : ℤ) := hG2a q ⟨Sf.val,hSW⟩
      rw [hg, fO1]
      exact (l2wf4_bit_toggle (pcΓ x hp).2 _ _ 1 Sf (fun t' h => (Ma t' h).2) q).symm

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F4 native: the xor loop and small tools

`l2wf4Xl`: for `q < n`, `M(vec+q) := M(vec+q) xor (f·M(g+q·W+t))`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.l2wf4Set {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (z : ℤ) (he : e.Safe lim σ) (hev : e.val σ = z)
    (hre : OracleNativeExpressionReads σ r e) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x z, σ.mem⟩ r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.set (Q := fun σ' r' => σ' = ⟨Function.update σ.loc x z, σ.mem⟩ ∧ r' = r)
    he hre le_rfl ⟨by rw [hev], rfl⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

theorem IEnds.l2wf4Store {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (A : ℕ) (z : ℤ)
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hav : a.val σ = A) (hev : e.val σ = z)
    (hA : A < lim.space) (hra : OracleNativeExpressionReads σ r a)
    (hre : OracleNativeExpressionReads σ r e) (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨σ.loc, Function.update σ.mem A z⟩ (insert (A : ℤ) r)
      (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.seq _ (IEnds.store (Q := fun σ' r' => σ' = ⟨σ.loc, Function.update σ.mem A z⟩ ∧
      r' = insert (A : ℤ) r) ha he (by rw [hav]; exact ⟨by omega, by exact_mod_cast hA⟩) hra hre
    le_rfl ⟨by rw [hav, hev, Int.toNat_natCast], by rw [hav]⟩) (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT

theorem IEnds.l2wf4Load {σ : State} {r : Set ℤ} {T x : ℕ} {a : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} (A : ℕ) (hav : a.val σ = A) (hsafe : a.Safe lim σ)
    (hA : A < lim.space) (hra : OracleNativeExpressionReads σ r a) (hl : (A : ℤ) ∈ r)
    (hT : a.cost+1+1 ≤ T)
    (h : IEnds lim P d s ⟨Function.update σ.loc x (σ.mem A), σ.mem⟩ r (T-(a.cost+1+1)) Q) :
    IEnds lim P d (.set x (.load a) ;; s) σ r T Q :=
  IEnds.l2wf4Set (σ.mem A) ⟨hsafe, by rw [hav]; exact ⟨by positivity, by exact_mod_cast hA⟩⟩
    (by simp [Expr.val, hav]) ⟨hra, by rw [hav]; exact hl⟩ hT h

end

/-! ## The xor loop -/

def l2wf4Xl (vec gb wr tr fr nr : ℕ) : Stmt :=
  .for 22 (.var nr)
    (.set 23 (.op .mul (.var fr) (.load (.op .add (.op .add (.var gb) (.op .mul (.var 22) (.var wr))) (.var tr)))) ;;
     .store (.op .add (.var vec) (.var 22))
       (.op .sub (.op .add (.load (.op .add (.var vec) (.var 22))) (.var 23))
         (.op .mul (.op .mul (.const 2) (.load (.op .add (.var vec) (.var 22)))) (.var 23))))

section

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 1600000 in
theorem l2wf4Xl_iends {σ : State} {r : Set ℤ} {vec gb wr tr fr nr n vecA gA W t f : ℕ}
    (hreg : vec < 22 ∧ gb < 22 ∧ wr < 22 ∧ tr < 22 ∧ fr < 22 ∧ nr < 22)
    (lvec : σ.loc vec = vecA) (lgb : σ.loc gb = gA) (lwr : σ.loc wr = W) (ltr : σ.loc tr = t)
    (lfr : σ.loc fr = f) (lnr : σ.loc nr = n) (hf : f ≤ 1)
    (hspace : vecA+n ≤ lim.space) (hgl : ∀ q < n, gA+q*W+t < vecA)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h3 : 3 ≤ lim.word)
    (hlive : ∀ q < n, ((vecA+q : ℕ) : ℤ) ∈ r ∧ ((gA+q*W+t : ℕ) : ℤ) ∈ r)
    (hbits : ∀ q < n, (σ.mem (vecA+q) = 0 ∨ σ.mem (vecA+q) = 1) ∧
      (σ.mem (gA+q*W+t) = 0 ∨ σ.mem (gA+q*W+t) = 1)) :
    IEnds lim P d (l2wf4Xl vec gb wr tr fr nr) σ r (n*80+20) fun σ' r' =>
      r' = r ∧ (∀ y, y ≠ 22 → y ≠ 23 → σ'.loc y = σ.loc y) ∧
      (∀ q < n, σ'.mem (vecA+q) = l2wf4Xor (σ.mem (vecA+q)) (σ.mem (gA+q*W+t)) (f : ℤ)) ∧
      ∀ z, (z < vecA ∨ vecA+n ≤ z) → σ'.mem z = σ.mem z := by
  obtain ⟨h1,h2,h3',h4,h5,h6⟩ := hreg
  have hnw : (n : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : n ≤ lim.space)) hsw
  unfold l2wf4Xl
  refine IEnds.for (hi := .var nr) (i := 22)
    (fun j σj rj => rj = r ∧ (∀ y, y ≠ 22 → y ≠ 23 → σj.loc y = σ.loc y) ∧
      (∀ q < j, σj.mem (vecA+q) = l2wf4Xor (σ.mem (vecA+q)) (σ.mem (gA+q*W+t)) (f : ℤ)) ∧
      ∀ z, (z < vecA ∨ vecA+j ≤ z) → σj.mem z = σ.mem z) n 72 ?_ ?_ ?_ ?_ hnw (by simp [Expr.cost])
  · refine ⟨rfl, fun y hy1 hy2 => by simp [Function.update_apply, hy1], fun q hq => absurd hq (by omega),
      fun z _ => rfl⟩
  · rintro j σj rj hj hl22 ⟨rfl, hloc, hdone, hrest⟩
    have rvec : σj.loc vec = vecA := by rw [hloc vec (by omega) (by omega), lvec]
    have rgb : σj.loc gb = gA := by rw [hloc gb (by omega) (by omega), lgb]
    have rwr : σj.loc wr = W := by rw [hloc wr (by omega) (by omega), lwr]
    have rtr : σj.loc tr = t := by rw [hloc tr (by omega) (by omega), ltr]
    have rfr : σj.loc fr = f := by rw [hloc fr (by omega) (by omega), lfr]
    have hA1 := hgl j hj
    have hlj := hlive j hj
    have hbj := hbits j hj
    have hG : σj.mem (gA+j*W+t) = σ.mem (gA+j*W+t) := hrest _ (Or.inl hA1)
    have hU : σj.mem (vecA+j) = σ.mem (vecA+j) := hrest _ (Or.inr (le_refl _))
    have hfz : (f : ℤ) = 0 ∨ (f : ℤ) = 1 := by omega
    have hjn : j < n := hj
    clear hlive hbits hgl
    generalize hJW : j*W = JW at *
    have hJw : (JW : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (by omega : JW ≤ lim.space)) hsw
    have hspz : (vecA : ℤ)+n ≤ lim.space := by exact_mod_cast hspace
    have hAz : (gA : ℤ)+JW+t < vecA := by exact_mod_cast hA1
    have hJWz : (j:ℤ)*(W:ℤ) = JW := by exact_mod_cast hJW
    have hAd : (gA : ℤ)+JW+t = ((gA+JW+t : ℕ) : ℤ) := by push_cast; ring
    have hbG := hbj.2
    have hbU := hbj.1
    refine IEnds.l2wf4Set ((f:ℤ)*σ.mem (gA+JW+t)) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, rfr, rgb, rwr, rtr, hl22, hJWz, hAd, Int.toNat_natCast, hG, Limits.Addr, abs_le]
      have hbz : (σ.mem (gA+JW+t) = 0 ∨ σ.mem (gA+JW+t) = 1) := hbG
      have hLw : (vecA : ℤ) ≤ lim.space := by exact_mod_cast (by omega : vecA ≤ lim.space)
      have hn0 : (0:ℤ) ≤ gA+JW+t := by positivity
      rcases hbz with h|h <;> rw [h] <;> and_intros <;> first | trivial | (push_cast; omega)
    · simp only [Expr.val, Op.eval, rfr, rgb, rwr, rtr, hl22, hJWz, hAd, Int.toNat_natCast, hG]
    · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, rgb, rwr, rtr, hl22, hJWz, hAd, true_and]
      exact hlj.2
    · set z0 : ℤ := (f:ℤ)*σ.mem (gA+JW+t) with hz0
      have hz01 : z0 = 0 ∨ z0 = 1 := by
        rcases hfz with h|h <;> rcases hbG with h'|h' <;> simp [hz0, h, h']
      have l22 : (Function.update σj.loc 23 z0) 22 = j := by simp [hl22]
      have l23 : (Function.update σj.loc 23 z0) 23 = z0 := by simp
      have lvec' : (Function.update σj.loc 23 z0) vec = vecA := by
        rw [Function.update_of_ne (by omega)]; exact rvec
      have hSv : (vecA : ℤ)+j < lim.space := by exact_mod_cast (by omega : vecA+j < lim.space)
      have hAv : (vecA : ℤ)+j = ((vecA+j : ℕ) : ℤ) := by push_cast; ring
      have hev : (Expr.op .sub (.op .add (.load (.op .add (.var vec) (.var 22))) (.var 23))
         (.op .mul (.op .mul (.const 2) (.load (.op .add (.var vec) (.var 22)))) (.var 23))).val
          ⟨Function.update σj.loc 23 z0, σj.mem⟩ = l2wf4Xor (σ.mem (vecA+j)) (σ.mem (gA+JW+t)) (f:ℤ) := by
        simp only [Expr.val, Op.eval, lvec', l22, l23, hAv, Int.toNat_natCast, hU]
        unfold l2wf4Xor; rw [hz0]; ring
      have haval : (Expr.op .add (.var vec) (.var 22)).val ⟨Function.update σj.loc 23 z0, σj.mem⟩ = ((vecA+j : ℕ) : ℤ) := by
        simp only [Expr.val, Op.eval, lvec', l22, hAv]
      refine IEnds.store (a := .op .add (.var vec) (.var 22)) ?_ ?_ ?_ ?_ ?_ (by simp [Expr.cost]) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, lvec', l22, abs_le]
        and_intros <;> first | trivial | (push_cast; omega)
      · simp only [Expr.Safe, Expr.val, Op.eval, lvec', l22, l23, hAv, Int.toNat_natCast, hU, abs_le, Limits.Addr]
        rcases hbU with h|h <;> rcases hz01 with h'|h' <;> rw [h, h'] <;> and_intros <;>
          first | trivial | (push_cast; omega)
      · rw [haval]; exact ⟨by omega, by exact_mod_cast (by omega : vecA+j < lim.space)⟩
      · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, lvec', l22, true_and]
      · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, lvec', l22, hAv, true_and]
        exact ⟨⟨hlj.1, trivial⟩, hlj.1, trivial⟩
      · rw [haval, hev]
        simp only [Int.toNat_natCast]
        refine ⟨by simp [hl22], Set.insert_eq_of_mem hlj.1, fun y h1 h2 => ?_, fun q hq => ?_, fun z hz => ?_⟩
        · simp [Function.update_apply, h1, h2, hloc y h1 h2]
        · by_cases hqj : q = j
          · subst hqj; rw [hJW]; simp
          · have hq' : q < j := by omega
            simp [Function.update_apply, hqj, hdone q hq']
        · have : z ≠ vecA+j := by omega
          simp [Function.update_apply, hrest z (by omega)]
          intro h; omega
  · rintro σj rj hl22 ⟨rfl, hloc, hdone, hrest⟩
    exact ⟨rfl, hloc, hdone, fun z hz => hrest z hz⟩
  · rintro j σj rj hj hl22 ⟨rfl, hloc, hdone, hrest⟩
    refine ⟨trivial, ?_, trivial⟩
    simp [Expr.val, hloc nr (by omega) (by omega), lnr]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F4 native: the decode chain

`l2wf4Chain 0` reads the digit `d` in register 9 and sets `dn`, `dn/3`, `dn%3`, the three toggle
flags and the carry flag in registers 16, 17, 18, 19, 20, 21, 8.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def l2wf4F1 (d : ℕ) : ℕ := if d = 8 ∨ d = 11 then 1 else 0
def l2wf4F2 (d : ℕ) : ℕ := if d%3 ≠ 0 then 1 else 0
def l2wf4F3 (d : ℕ) : ℕ := if d%3 ≠ 2 then 1 else 0
def l2wf4Cont (d : ℕ) : ℕ := if d = 11 then 1 else 0

def l2wf4Dec (d : ℕ) : Stmt :=
  .set 16 (.const (l2wf4Nd d)) ;; .set 17 (.const (l2wf4Nd d/3)) ;;
  .set 18 (.const (l2wf4Nd d%3)) ;; .set 19 (.const (l2wf4F1 d)) ;;
  .set 20 (.const (l2wf4F2 d)) ;; .set 21 (.const (l2wf4F3 d)) ;; .set 8 (.const (l2wf4Cont d))

def l2wf4Chain : ℕ → Stmt
  | m => if m < 11 then .ite (.eq (.var 9) (.const m)) (l2wf4Dec m) (l2wf4Chain (m+1)) else l2wf4Dec 11
termination_by m => 11 - m

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wf4Dec_iends {σ : State} {r : Set ℤ} {T e : ℕ} (he : e < 12)
    (hw : 12 ≤ lim.word) (hT : 14 ≤ T) :
    IEnds lim P d (l2wf4Dec e) σ r T fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 16 = (l2wf4Nd e : ℕ) ∧ σ'.loc 17 = (l2wf4Nd e/3 : ℕ) ∧
      σ'.loc 18 = (l2wf4Nd e%3 : ℕ) ∧ σ'.loc 19 = (l2wf4F1 e : ℕ) ∧ σ'.loc 20 = (l2wf4F2 e : ℕ) ∧
      σ'.loc 21 = (l2wf4F3 e : ℕ) ∧ σ'.loc 8 = (l2wf4Cont e : ℕ) ∧
      ∀ y, y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 8 → σ'.loc y = σ.loc y := by
  have hnd := l2wf4_Nd_lt he
  have b1 : l2wf4F1 e ≤ 1 := by unfold l2wf4F1; split_ifs <;> omega
  have b2 : l2wf4F2 e ≤ 1 := by unfold l2wf4F2; split_ifs <;> omega
  have b3 : l2wf4F3 e ≤ 1 := by unfold l2wf4F3; split_ifs <;> omega
  have b4 : l2wf4Cont e ≤ 1 := by unfold l2wf4Cont; split_ifs <;> omega
  have hd3 : l2wf4Nd e/3 < 12 := by omega
  have hd4 : l2wf4Nd e%3 < 12 := by omega
  unfold l2wf4Dec
  have hs : ∀ (n : ℕ), n < 12 → ((n : ℕ) : ℤ) ≤ lim.word := fun n hn => by
    have : (n : ℤ) ≤ 12 := by exact_mod_cast hn.le
    omega
  refine IEnds.l2wf4Set (((l2wf4Nd e : ℕ) : ℤ)) (by simp [Expr.Safe]; exact hs _ hnd) (by simp [Expr.val]) trivial
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.l2wf4Set (((l2wf4Nd e/3 : ℕ) : ℤ)) (by simp [Expr.Safe]; exact hs _ hd3) (by simp [Expr.val]) trivial
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.l2wf4Set (((l2wf4Nd e%3 : ℕ) : ℤ)) (by simp [Expr.Safe]; exact hs _ hd4) (by simp [Expr.val]) trivial
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.l2wf4Set (((l2wf4F1 e : ℕ) : ℤ)) (by simp [Expr.Safe]; exact hs _ (by omega)) (by simp [Expr.val]) trivial
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.l2wf4Set (((l2wf4F2 e : ℕ) : ℤ)) (by simp [Expr.Safe]; exact hs _ (by omega)) (by simp [Expr.val]) trivial
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.l2wf4Set (((l2wf4F3 e : ℕ) : ℤ)) (by simp [Expr.Safe]; exact hs _ (by omega)) (by simp [Expr.val]) trivial
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.set (by simp [Expr.Safe]; exact hs _ (by omega)) trivial (by simp [Expr.cost]; omega) ?_
  refine ⟨rfl, rfl, ?_⟩
  simp [Function.update_apply]
  intro y h1 h2 h3 h4 h5 h6 h7
  simp [h1, h2, h3, h4, h5, h6, h7]

theorem l2wf4Chain_iends {σ : State} {r : Set ℤ} {e : ℕ} (he : e < 12)
    (hw : 12 ≤ lim.word) (l9 : σ.loc 9 = e) :
    ∀ n m T : ℕ, 11 - m = n → m ≤ e → 14+4*n ≤ T →
    IEnds lim P d (l2wf4Chain m) σ r T fun σ' r' =>
      σ'.mem = σ.mem ∧ r' = r ∧ σ'.loc 16 = (l2wf4Nd e : ℕ) ∧ σ'.loc 17 = (l2wf4Nd e/3 : ℕ) ∧
      σ'.loc 18 = (l2wf4Nd e%3 : ℕ) ∧ σ'.loc 19 = (l2wf4F1 e : ℕ) ∧ σ'.loc 20 = (l2wf4F2 e : ℕ) ∧
      σ'.loc 21 = (l2wf4F3 e : ℕ) ∧ σ'.loc 8 = (l2wf4Cont e : ℕ) ∧
      ∀ y, y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 8 → σ'.loc y = σ.loc y := by
  intro n
  induction n with
  | zero =>
    intro m T hm hme hT
    have : m = 11 := by omega
    subst this
    have : e = 11 := by omega
    subst this
    rw [l2wf4Chain]; simp only [lt_irrefl, if_false]
    exact l2wf4Dec_iends he hw (by omega)
  | succ n ih =>
    intro m T hm hme hT
    have hm11 : m < 11 := by omega
    rw [l2wf4Chain]; simp only [hm11, if_true]
    have hmw : ((m : ℕ) : ℤ) ≤ lim.word := by
      have : (m : ℤ) ≤ 12 := by exact_mod_cast (by omega : m ≤ 12)
      omega
    refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]; exact hmw) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
      (by simp [Cond.cost]; omega)
    · intro hc
      have : e = m := by simpa [Cond.Holds, Expr.val, l9] using hc
      subst this
      exact l2wf4Dec_iends he hw (by simp [Cond.cost]; omega)
    · intro hc
      have : e ≠ m := fun h => hc (by simp [Cond.Holds, Expr.val, l9, h])
      exact (ih (m+1) _ (by omega) (by omega) (by simp only [Cond.cost, Expr.cost]; omega)).mono le_rfl (fun _ _ h => h)

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F4 native: the vector part of a round

Three xor loops and the position increment.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def l2wf4Vec : Stmt :=
  .set 10 (.op .add (.var 5) (.op .mul (.const 3) (.var 6))) ;;
  l2wf4Xl 10 2 6 14 19 0 ;;
  .set 10 (.op .add (.var 10) (.var 0)) ;;
  l2wf4Xl 10 2 6 15 20 0 ;;
  .set 10 (.op .add (.var 10) (.var 0)) ;;
  l2wf4Xl 10 3 6 15 21 1 ;;
  .set 7 (.op .add (.var 7) (.const 1))

theorem l2wf4_gt {q M W T : ℕ} (hq : q < M) (hT : T < W) : q*W+T < M*W := by
  have : (q+1)*W ≤ M*W := Nat.mul_le_mul_right _ hq
  nlinarith

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wf4Vec_iends {σ : State} {r : Set ℤ} {M k g1 g2 st p T S F1 F2 F3 : ℕ}
    (l0 : σ.loc 0 = M) (l1 : σ.loc 1 = k) (l2 : σ.loc 2 = g1) (l3 : σ.loc 3 = g2)
    (l5 : σ.loc 5 = st) (l6 : σ.loc 6 = ((M+k : ℕ) : ℤ)) (l7 : σ.loc 7 = p)
    (l14 : σ.loc 14 = T) (l15 : σ.loc 15 = S) (l19 : σ.loc 19 = F1) (l20 : σ.loc 20 = F2)
    (l21 : σ.loc 21 = F3) (f1 : F1 ≤ 1) (f2 : F2 ≤ 1) (f3 : F3 ≤ 1)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h3 : 3 ≤ lim.word) (hpw : ((p+1 : ℕ) : ℤ) ≤ lim.word)
    (hspace : st+4*(M+k)+M ≤ lim.space)
    (hg1 : g1+M*(M+k) ≤ st) (hg2 : g2+k*(M+k) ≤ st) (hT : T < M+k) (hS : S < M+k)
    (vec : ∀ q < M+k+M, ((st+3*(M+k)+q : ℕ) : ℤ) ∈ r ∧
      (σ.mem (st+3*(M+k)+q) = 0 ∨ σ.mem (st+3*(M+k)+q) = 1))
    (gT : ∀ q < M, ((g1+q*(M+k)+T : ℕ) : ℤ) ∈ r ∧ (σ.mem (g1+q*(M+k)+T) = 0 ∨ σ.mem (g1+q*(M+k)+T) = 1))
    (gS : ∀ q < M, ((g1+q*(M+k)+S : ℕ) : ℤ) ∈ r ∧ (σ.mem (g1+q*(M+k)+S) = 0 ∨ σ.mem (g1+q*(M+k)+S) = 1))
    (gS2 : ∀ q < k, ((g2+q*(M+k)+S : ℕ) : ℤ) ∈ r ∧ (σ.mem (g2+q*(M+k)+S) = 0 ∨ σ.mem (g2+q*(M+k)+S) = 1)) :
    IEnds lim P d l2wf4Vec σ r (160*(M+k)+250) fun σ' r' =>
      r' = r ∧ (∀ y, y ≠ 7 → y ≠ 10 → y ≠ 22 → y ≠ 23 → σ'.loc y = σ.loc y) ∧ σ'.loc 7 = ((p+1 : ℕ) : ℤ) ∧
      (∀ q < M, σ'.mem (st+3*(M+k)+q) =
        l2wf4Xor (σ.mem (st+3*(M+k)+q)) (σ.mem (g1+q*(M+k)+T)) (F1 : ℤ)) ∧
      (∀ q < M, σ'.mem (st+3*(M+k)+M+q) =
        l2wf4Xor (σ.mem (st+3*(M+k)+M+q)) (σ.mem (g1+q*(M+k)+S)) (F2 : ℤ)) ∧
      (∀ q < k, σ'.mem (st+3*(M+k)+2*M+q) =
        l2wf4Xor (σ.mem (st+3*(M+k)+2*M+q)) (σ.mem (g2+q*(M+k)+S)) (F3 : ℤ)) ∧
      (∀ z, z < st+3*(M+k) → σ'.mem z = σ.mem z) ∧
      (∀ z, st+4*(M+k)+M ≤ z → σ'.mem z = σ.mem z) := by
  have hgt : ∀ q t, q < M → t < M+k → g1+q*(M+k)+t < st := fun q t hq ht => by
    have := l2wf4_gt hq ht; omega
  have hgt2 : ∀ q t, q < k → t < M+k → g2+q*(M+k)+t < st := fun q t hq ht => by
    have := l2wf4_gt hq ht; omega
  have hvz : (st+3*(M+k) : ℕ) ≤ lim.space := by omega
  have hvz' : (((st+3*(M+k) : ℕ) : ℤ)) ≤ lim.space := by exact_mod_cast hvz
  have hfz : ∀ F : ℕ, F ≤ 1 → (F : ℤ) ≤ 1 := fun F h => by exact_mod_cast h
  unfold l2wf4Vec
  -- set 10 := st+3W
  refine IEnds.l2wf4Set (((st+3*(M+k) : ℕ) : ℤ)) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l5, l6, abs_le]
    push_cast at hvz'
    and_intros <;> first | trivial | (push_cast; omega)
  · simp only [Expr.val, Op.eval, l5, l6]; push_cast; ring
  -- first xor loop
  have hvecm : ∀ q, q < M+k+M → ((st+3*(M+k)+q : ℕ) : ℤ) ∈ r := fun q hq => (vec q hq).1
  have hX1 := l2wf4Xl_iends (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update σ.loc 10 (((st+3*(M+k) : ℕ) : ℤ)), σ.mem⟩) (r := r)
    (vec := 10) (gb := 2) (wr := 6) (tr := 14) (fr := 19) (nr := 0) (n := M)
    (vecA := st+3*(M+k)) (gA := g1) (W := M+k) (t := T) (f := F1)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    (by simp) (by simp [l2]) (by simp [l6]) (by simp [l14]) (by simp [l20, l19]) (by simp [l0]) f1
    (by omega) (fun q hq => by have := hgt q T hq hT; omega) hsw h3
    (fun q hq => ⟨hvecm q (by omega), (gT q hq).1⟩)
    (fun q hq => ⟨(vec q (by omega)).2, (gT q hq).2⟩)
  refine IEnds.seq (M*80+20) hX1 ?_ (by simp only [Expr.cost]; omega)
  rintro σa ra ⟨hra, hla, hxa, hza⟩
  subst hra
  have ha' : ∀ y, y ≠ 10 → y ≠ 22 → y ≠ 23 → σa.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [hla y h2 h3]; simp [Function.update_apply, h1]
  have a10 : σa.loc 10 = ((st+3*(M+k) : ℕ) : ℤ) := by rw [hla 10 (by decide) (by decide)]; simp
  have hvz2 : (((st+3*(M+k)+M : ℕ) : ℤ)) ≤ lim.space := by
    have : st+3*(M+k)+M ≤ lim.space := by omega
    exact_mod_cast this
  push_cast at hvz2
  refine IEnds.l2wf4Set (((st+3*(M+k)+M : ℕ) : ℤ)) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, a10, ha' 0 (by decide) (by decide) (by decide), l0, abs_le]
    and_intros <;> first | trivial | (push_cast; omega)
  · simp only [Expr.val, Op.eval, a10, ha' 0 (by decide) (by decide) (by decide), l0]; push_cast; ring
  have hX2 := l2wf4Xl_iends (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update σa.loc 10 (((st+3*(M+k)+M : ℕ) : ℤ)), σa.mem⟩) (r := ra)
    (vec := 10) (gb := 2) (wr := 6) (tr := 15) (fr := 20) (nr := 0) (n := M)
    (vecA := st+3*(M+k)+M) (gA := g1) (W := M+k) (t := S) (f := F2)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    (by simp) (by simp [ha' 2 (by decide) (by decide) (by decide), l2])
    (by simp [ha' 6 (by decide) (by decide) (by decide), l6])
    (by simp [ha' 15 (by decide) (by decide) (by decide), l15])
    (by simp [ha' 20 (by decide) (by decide) (by decide), l20])
    (by simp [ha' 0 (by decide) (by decide) (by decide), l0]) f2
    (by omega) (fun q hq => by have := hgt q S hq hS; omega) hsw h3
    (fun q hq => ⟨hvecm (M+q) (by omega) |> fun h => by
        have e : st+3*(M+k)+M+q = st+3*(M+k)+(M+q) := by ring
        rw [e]; exact h, (gS q hq).1⟩)
    (fun q hq => ⟨by
        rw [hza _ (Or.inr (by omega))]
        have e : st+3*(M+k)+M+q = st+3*(M+k)+(M+q) := by ring
        rw [e]; exact (vec (M+q) (by omega)).2, by
        rw [hza _ (Or.inl (by have := hgt q S hq hS; omega))]; exact (gS q hq).2⟩)
  refine IEnds.seq (M*80+20) hX2 ?_ (by simp only [Expr.cost]; omega)
  rintro σb rb ⟨hrb, hlb, hxb, hzb⟩
  subst hrb
  have hb' : ∀ y, y ≠ 10 → y ≠ 22 → y ≠ 23 → σb.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [hlb y h2 h3]; simp [Function.update_apply, h1, ha' y h1 h2 h3]
  have b10 : σb.loc 10 = ((st+3*(M+k)+M : ℕ) : ℤ) := by rw [hlb 10 (by decide) (by decide)]; simp
  have hvz3 : (((st+3*(M+k)+2*M : ℕ) : ℤ)) ≤ lim.space := by
    have : st+3*(M+k)+2*M ≤ lim.space := by omega
    exact_mod_cast this
  push_cast at hvz3
  refine IEnds.l2wf4Set (((st+3*(M+k)+2*M : ℕ) : ℤ)) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, b10, hb' 0 (by decide) (by decide) (by decide), l0, abs_le]
    and_intros <;> first | trivial | (push_cast; omega)
  · simp only [Expr.val, Op.eval, b10, hb' 0 (by decide) (by decide) (by decide), l0]; push_cast; ring
  have hX3 := l2wf4Xl_iends (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update σb.loc 10 (((st+3*(M+k)+2*M : ℕ) : ℤ)), σb.mem⟩) (r := rb)
    (vec := 10) (gb := 3) (wr := 6) (tr := 15) (fr := 21) (nr := 1) (n := k)
    (vecA := st+3*(M+k)+2*M) (gA := g2) (W := M+k) (t := S) (f := F3)
    ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
    (by simp) (by simp [hb' 3 (by decide) (by decide) (by decide), l3])
    (by simp [hb' 6 (by decide) (by decide) (by decide), l6])
    (by simp [hb' 15 (by decide) (by decide) (by decide), l15])
    (by simp [hb' 21 (by decide) (by decide) (by decide), l21])
    (by simp [hb' 1 (by decide) (by decide) (by decide), l1]) f3
    (by omega) (fun q hq => by have := hgt2 q S hq hS; omega) hsw h3
    (fun q hq => ⟨by
        have e : st+3*(M+k)+2*M+q = st+3*(M+k)+(2*M+q) := by ring
        rw [e]; exact (vec (2*M+q) (by omega)).1, (gS2 q hq).1⟩)
    (fun q hq => ⟨by
        rw [hzb _ (Or.inr (by omega)), hza _ (Or.inr (by omega))]
        have e : st+3*(M+k)+2*M+q = st+3*(M+k)+(2*M+q) := by ring
        rw [e]; exact (vec (2*M+q) (by omega)).2, by
        rw [hzb _ (Or.inl (by have := hgt2 q S hq hS; omega)), hza _ (Or.inl (by have := hgt2 q S hq hS; omega))]
        exact (gS2 q hq).2⟩)
  refine IEnds.seq (k*80+20) hX3 ?_ (by simp only [Expr.cost]; omega)
  rintro σc rc ⟨hrc, hlc, hxc, hzc⟩
  subst hrc
  have hc' : ∀ y, y ≠ 10 → y ≠ 22 → y ≠ 23 → σc.loc y = σ.loc y := fun y h1 h2 h3 => by
    rw [hlc y h2 h3]; simp [Function.update_apply, h1, hb' y h1 h2 h3]
  have c7 : σc.loc 7 = p := by rw [hc' 7 (by decide) (by decide) (by decide), l7]
  have hv3 : ∀ z, z < st+3*(M+k) → σc.mem z = σ.mem z := fun z hz => by
    rw [hzc z (Or.inl (by omega)), hzb z (Or.inl (by omega))]; exact hza z (Or.inl hz)
  have hv4 : ∀ z, st+4*(M+k)+M ≤ z → σc.mem z = σ.mem z := fun z hz => by
    rw [hzc z (Or.inr (by omega)), hzb z (Or.inr (by omega))]; exact hza z (Or.inr (by omega))
  refine IEnds.set ?_ (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, c7, abs_le]
    and_intros <;> first | trivial | (push_cast at hpw ⊢; omega)
  refine ⟨rfl, fun y h7 h10 h22 h23 => ?_, by simp [Expr.val, Op.eval, c7], fun q hq => ?_,
    fun q hq => ?_, fun q hq => ?_, hv3, hv4⟩
  · simp [Function.update_apply, h7, hc' y h10 h22 h23]
  · show σc.mem (st+3*(M+k)+q) = _
    rw [hzc _ (Or.inl (by omega)), hzb _ (Or.inl (by omega))]
    exact hxa q hq
  · show σc.mem (st+3*(M+k)+M+q) = _
    rw [hzc _ (Or.inl (by omega)), hxb q hq, hza _ (Or.inr (by omega)),
      hza _ (Or.inl (by have := hgt q S hq hS; omega))]
  · show σc.mem (st+3*(M+k)+2*M+q) = _
    rw [hxc q hq, hzb _ (Or.inr (by omega)), hza _ (Or.inr (by omega)),
      hzb _ (Or.inl (by have := hgt2 q S hq hS; omega)),
      hza _ (Or.inl (by have := hgt2 q S hq hS; omega))]
end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F4 native: one digit round

`l2wf4Round` handles the digit at position `p` (register 7): it reads `d`, decodes, writes the new
digit and letters, and xors the three vectors.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- Registers: `0 M, 1 k, 2 g1, 3 g2, 4 pr, 5 st, 6 W, 7 p, 8 cont, 9 d, 10 vec, 12 pn, 13 po,
14 T, 15 S, 16.. decode`. -/
def l2wf4Round : Stmt :=
  .set 9 (.load (.op .add (.var 5) (.var 7))) ;;
  l2wf4Chain 0 ;;
  .store (.op .add (.var 5) (.var 7)) (.var 16) ;;
  .set 14 (.load (.op .add (.var 12) (.var 7))) ;;
  .set 15 (.load (.op .add (.var 13) (.var 7))) ;;
  .store (.op .add (.op .add (.var 5) (.var 6)) (.var 14)) (.var 17) ;;
  .store (.op .add (.op .add (.var 5) (.op .mul (.const 2) (.var 6))) (.var 15)) (.var 18) ;;
  l2wf4Vec

/-- The facts about memory and live set that a round needs. -/
structure L2f4Env (lim : Limits) (μ : ℕ → ℤ) (r : Set ℤ) (M k g1 g2 pr st p pn po T S d : ℕ) : Prop where
  hsw : (lim.space : ℤ) ≤ lim.word
  h16 : 16 ≤ lim.word
  hp : p < M+k
  hspace : st+4*(M+k)+M ≤ lim.space
  hg1 : g1+M*(M+k) ≤ st
  hg2 : g2+k*(M+k) ≤ st
  hpr : pr+3 ≤ lim.space
  lpn : μ (pr+1) = pn
  lpo : μ (pr+2) = po
  rpn : ((pr+1 : ℕ) : ℤ) ∈ r
  rpo : ((pr+2 : ℕ) : ℤ) ∈ r
  hpns : pn+(M+k) ≤ st
  hpos : po+(M+k) ≤ st
  rpnp : ((pn+p : ℕ) : ℤ) ∈ r
  rpop : ((po+p : ℕ) : ℤ) ∈ r
  lT : μ (pn+p) = T
  lS : μ (po+p) = S
  hT : T < M+k
  hS : S < M+k
  ld : μ (st+p) = d
  hd : d < 12
  rd : ((st+p : ℕ) : ℤ) ∈ r
  rN : ((st+(M+k)+T : ℕ) : ℤ) ∈ r
  rO : ((st+2*(M+k)+S : ℕ) : ℤ) ∈ r
  vec : ∀ q < M+k+M, ((st+3*(M+k)+q : ℕ) : ℤ) ∈ r ∧
    (μ (st+3*(M+k)+q) = 0 ∨ μ (st+3*(M+k)+q) = 1)
  gT : ∀ q < M, ((g1+q*(M+k)+T : ℕ) : ℤ) ∈ r ∧ (μ (g1+q*(M+k)+T) = 0 ∨ μ (g1+q*(M+k)+T) = 1)
  gS : ∀ q < M, ((g1+q*(M+k)+S : ℕ) : ℤ) ∈ r ∧ (μ (g1+q*(M+k)+S) = 0 ∨ μ (g1+q*(M+k)+S) = 1)
  gS2 : ∀ q < k, ((g2+q*(M+k)+S : ℕ) : ℤ) ∈ r ∧ (μ (g2+q*(M+k)+S) = 0 ∨ μ (g2+q*(M+k)+S) = 1)

/-- The persistent registers of a round. -/
def L2f4Regs (loc : ℕ → ℤ) (M k g1 g2 pr st p pn po : ℕ) : Prop :=
  loc 0 = M ∧ loc 1 = k ∧ loc 2 = g1 ∧ loc 3 = g2 ∧ loc 4 = pr ∧ loc 5 = st ∧ loc 6 = ((M+k : ℕ) : ℤ) ∧
  loc 7 = p ∧ loc 12 = pn ∧ loc 13 = po

theorem L2f4Regs.upd {loc : ℕ → ℤ} {M k g1 g2 pr st p pn po x : ℕ} {z : ℤ}
    (h : L2f4Regs loc M k g1 g2 pr st p pn po) (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) (h3 : x ≠ 3)
    (h4 : x ≠ 4) (h5 : x ≠ 5) (h6 : x ≠ 6) (h7 : x ≠ 7) (h12 : x ≠ 12) (h13 : x ≠ 13) :
    L2f4Regs (Function.update loc x z) M k g1 g2 pr st p pn po := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a12,a13⟩ := h
  simp only [L2f4Regs, Function.update_apply, if_neg (Ne.symm h0), if_neg (Ne.symm h1),
    if_neg (Ne.symm h2), if_neg (Ne.symm h3), if_neg (Ne.symm h4), if_neg (Ne.symm h5),
    if_neg (Ne.symm h6), if_neg (Ne.symm h7), if_neg (Ne.symm h12), if_neg (Ne.symm h13)]
  exact ⟨a0,a1,a2,a3,a4,a5,a6,a7,a12,a13⟩

theorem L2f4Regs.same {loc loc' : ℕ → ℤ} {M k g1 g2 pr st p pn po : ℕ}
    (h : L2f4Regs loc M k g1 g2 pr st p pn po)
    (hl : ∀ y, y ≠ 16 → y ≠ 17 → y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → y ≠ 8 → loc' y = loc y) :
    L2f4Regs loc' M k g1 g2 pr st p pn po := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a12,a13⟩ := h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> rw [hl _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)] <;> assumption

/-- What a round writes. -/
def L2f4Writes (μ μ' : ℕ → ℤ) (M k g1 g2 st p T S dg : ℕ) : Prop :=
  μ' (st+p) = ((l2wf4Nd dg : ℕ) : ℤ) ∧
  μ' (st+(M+k)+T) = ((l2wf4Nd dg/3 : ℕ) : ℤ) ∧
  μ' (st+2*(M+k)+S) = ((l2wf4Nd dg%3 : ℕ) : ℤ) ∧
  (∀ q < M, μ' (st+3*(M+k)+q) =
    l2wf4Xor (μ (st+3*(M+k)+q)) (μ (g1+q*(M+k)+T)) ((l2wf4F1 dg : ℕ) : ℤ)) ∧
  (∀ q < M, μ' (st+3*(M+k)+M+q) =
    l2wf4Xor (μ (st+3*(M+k)+M+q)) (μ (g1+q*(M+k)+S)) ((l2wf4F2 dg : ℕ) : ℤ)) ∧
  (∀ q < k, μ' (st+3*(M+k)+2*M+q) =
    l2wf4Xor (μ (st+3*(M+k)+2*M+q)) (μ (g2+q*(M+k)+S)) ((l2wf4F3 dg : ℕ) : ℤ)) ∧
  (∀ z, z < st+3*(M+k) → z ≠ st+p → z ≠ st+(M+k)+T → z ≠ st+2*(M+k)+S → μ' z = μ z) ∧
  (∀ z, st+4*(M+k)+M ≤ z → μ' z = μ z)

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wf4Round_iends {σ : State} {r : Set ℤ} {M k g1 g2 pr st p pn po T S dg : ℕ}
    (E : L2f4Env lim σ.mem r M k g1 g2 pr st p pn po T S dg)
    (R : L2f4Regs σ.loc M k g1 g2 pr st p pn po) :
    IEnds lim P d l2wf4Round σ r (160*(M+k)+400) fun σ' r' =>
      r' = r ∧ L2f4Regs σ'.loc M k g1 g2 pr st (p+1) pn po ∧ σ'.loc 8 = ((l2wf4Cont dg : ℕ) : ℤ) ∧
      L2f4Writes σ.mem σ'.mem M k g1 g2 st p T S dg := by
  obtain ⟨l0,l1,l2,l3,l4,l5,l6,l7,l12,l13⟩ := R
  have hsw := E.hsw
  have h16 := E.h16
  have hspace := E.hspace
  unfold l2wf4Round
  -- step 1: d := M(st+p)
  have hstp : st+p < lim.space := by have := E.hp; omega
  have hvA : (σ.loc 5 + σ.loc 7 : ℤ) = ((st+p : ℕ) : ℤ) := by rw [l5, l7]; push_cast; ring
  refine IEnds.l2wf4Load (st+p) (by simp [Expr.val, Op.eval, l5, l7]) ?_ hstp ?_ E.rd ?_ ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, l5, l7, abs_le]
    have : ((st+p : ℕ) : ℤ) < lim.space := by exact_mod_cast hstp
    push_cast at this
    and_intros <;> first | trivial | omega
  · simp [OracleNativeExpressionReads]
  · simp [Expr.cost]
  have hpn_lt : pn+p < st := by have := E.hp; have := E.hpns; omega
  have hpo_lt : po+p < st := by have := E.hp; have := E.hpos; omega
  have hW12 : 12 ≤ lim.word := by omega
  have hdl := E.hd
  have hnd := l2wf4_Nd_lt hdl
  have hch := l2wf4Chain_iends (lim := lim) (P := P) (d := d) (r := r)
    (σ := ⟨Function.update σ.loc 9 (σ.mem (st+p)), σ.mem⟩) (e := dg) hdl hW12
    (by simp [E.ld]) 11 0 58 rfl (by omega) (by omega)
  refine IEnds.seq 58 hch ?_ (by simp only [Expr.cost]; omega)
  rintro σ2 r2 ⟨hm2, hr2, a16, a17, a18, a19, a20, a21, a8, hoth⟩
  subst hr2
  have hmem2 : σ2.mem = σ.mem := hm2
  have R1 : L2f4Regs (Function.update σ.loc 9 (σ.mem (st+p))) M k g1 g2 pr st p pn po :=
    L2f4Regs.upd ⟨l0,l1,l2,l3,l4,l5,l6,l7,l12,l13⟩ (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have R2 : L2f4Regs σ2.loc M k g1 g2 pr st p pn po := R1.same hoth
  obtain ⟨m0,m1,m2,m3,m4,m5,m6,m7,m12,m13⟩ := R2
  have hWp : (M+k : ℕ) ≤ lim.space := by omega
  -- store the digit
  have hspz : ((st+p : ℕ) : ℤ) < lim.space := by exact_mod_cast hstp
  refine IEnds.l2wf4Store (st+p) ((l2wf4Nd dg : ℕ) : ℤ) ?_ (by simp [Expr.Safe]) ?_ (by simp [Expr.val, a16]) hstp
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, m5, m7, abs_le]
    push_cast at hspz
    and_intros <;> first | trivial | (push_cast; omega)
  · simp only [Expr.val, Op.eval, m5, m7]; push_cast; ring
  rw [Set.insert_eq_of_mem E.rd]
  have hTc : (T : ℤ) = ((T : ℕ) : ℤ) := rfl
  -- T := M(pn+p)
  have hpnz : ((pn+p : ℕ) : ℤ) < lim.space := by
    have : pn+p < lim.space := by omega
    exact_mod_cast this
  push_cast at hpnz
  refine IEnds.l2wf4Set (T : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, m12, m7, abs_le, Limits.Addr]
    and_intros <;> first | trivial | (push_cast; omega)
  · simp only [Expr.val, Op.eval, m12, m7]
    have e1 : ((pn : ℤ)+(p : ℤ)).toNat = pn+p := by omega
    rw [e1, Function.update_of_ne (by omega), hmem2, E.lT]
  · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, m12, m7, true_and]
    have e1 : ((pn : ℤ)+(p : ℤ)) = ((pn+p : ℕ) : ℤ) := by push_cast; ring
    rw [e1]; exact E.rpnp
  have hpoz : ((po+p : ℕ) : ℤ) < lim.space := by
    have : po+p < lim.space := by omega
    exact_mod_cast this
  push_cast at hpoz
  have n13 : (Function.update σ2.loc 14 (T:ℤ)) 13 = po := by simp [m13]
  have n7 : (Function.update σ2.loc 14 (T:ℤ)) 7 = p := by simp [m7]
  refine IEnds.l2wf4Set (S : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, n13, n7, abs_le, Limits.Addr]
    and_intros <;> first | trivial | (push_cast; omega)
  · simp only [Expr.val, Op.eval, n13, n7]
    have e1 : ((po : ℤ)+(p : ℤ)).toNat = po+p := by omega
    rw [e1, Function.update_of_ne (by omega), hmem2, E.lS]
  · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, n13, n7, true_and]
    have e1 : ((po : ℤ)+(p : ℤ)) = ((po+p : ℕ) : ℤ) := by push_cast; ring
    rw [e1]; exact E.rpop
  have k5 : (Function.update (Function.update σ2.loc 14 (T:ℤ)) 15 (S:ℤ)) 5 = st := by simp [m5]
  have k6 : (Function.update (Function.update σ2.loc 14 (T:ℤ)) 15 (S:ℤ)) 6 = ((M+k : ℕ) : ℤ) := by simp [m6]
  have k14 : (Function.update (Function.update σ2.loc 14 (T:ℤ)) 15 (S:ℤ)) 14 = T := by simp
  have k15 : (Function.update (Function.update σ2.loc 14 (T:ℤ)) 15 (S:ℤ)) 15 = S := by simp
  have k17 : (Function.update (Function.update σ2.loc 14 (T:ℤ)) 15 (S:ℤ)) 17 = ((l2wf4Nd dg/3 : ℕ) : ℤ) := by
    simp [a17]
  have k18 : (Function.update (Function.update σ2.loc 14 (T:ℤ)) 15 (S:ℤ)) 18 = ((l2wf4Nd dg%3 : ℕ) : ℤ) := by
    simp [a18]
  have hT := E.hT
  have hS := E.hS
  have hNz : ((st+(M+k)+T : ℕ) : ℤ) < lim.space := by
    have : st+(M+k)+T < lim.space := by omega
    exact_mod_cast this
  have hOz : ((st+2*(M+k)+S : ℕ) : ℤ) < lim.space := by
    have : st+2*(M+k)+S < lim.space := by omega
    exact_mod_cast this
  push_cast at hNz hOz
  refine IEnds.l2wf4Store (st+(M+k)+T) ((l2wf4Nd dg/3 : ℕ) : ℤ) ?_ (by simp [Expr.Safe]) ?_ ?_ (by omega)
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, k5, k6, k14, abs_le]
    and_intros <;> first | trivial | (push_cast; omega)
  · simp only [Expr.val, Op.eval, k5, k6, k14]; push_cast; ring
  · simp only [Expr.val, k17]
  rw [Set.insert_eq_of_mem E.rN]
  refine IEnds.l2wf4Store (st+2*(M+k)+S) ((l2wf4Nd dg%3 : ℕ) : ℤ) ?_ (by simp [Expr.Safe]) ?_ ?_ (by omega)
    (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, k5, k6, k15, abs_le]
    and_intros <;> first | trivial | (push_cast; omega)
  · simp only [Expr.val, Op.eval, k5, k6, k15]; push_cast; ring
  · simp only [Expr.val, k18]
  rw [Set.insert_eq_of_mem E.rO]
  have hpW := E.hp
  set μ4 : ℕ → ℤ := Function.update (Function.update (Function.update σ2.mem (st+p) ((l2wf4Nd dg : ℕ) : ℤ))
    (st+(M+k)+T) ((l2wf4Nd dg/3 : ℕ) : ℤ)) (st+2*(M+k)+S) ((l2wf4Nd dg%3 : ℕ) : ℤ) with hμ4
  have hμo : ∀ z, z ≠ st+p → z ≠ st+(M+k)+T → z ≠ st+2*(M+k)+S → μ4 z = σ.mem z := by
    intro z h1 h2 h3
    simp [hμ4, Function.update_apply, h1, h2, h3, hmem2]
  have hμ1 : μ4 (st+p) = ((l2wf4Nd dg : ℕ) : ℤ) := by
    have : st+p ≠ st+(M+k)+T := by omega
    have : st+p ≠ st+2*(M+k)+S := by omega
    simp [hμ4, Function.update_apply, *]
  have hμ2 : μ4 (st+(M+k)+T) = ((l2wf4Nd dg/3 : ℕ) : ℤ) := by
    have : st+(M+k)+T ≠ st+2*(M+k)+S := by omega
    simp [hμ4, Function.update_apply, *]
  have hμ3 : μ4 (st+2*(M+k)+S) = ((l2wf4Nd dg%3 : ℕ) : ℤ) := by simp [hμ4]
  have hg1T : ∀ q < M, g1+q*(M+k)+T < st := fun q hq => by have := l2wf4_gt hq hT; have := E.hg1; omega
  have hg1S : ∀ q < M, g1+q*(M+k)+S < st := fun q hq => by have := l2wf4_gt hq hS; have := E.hg1; omega
  have hg2S : ∀ q < k, g2+q*(M+k)+S < st := fun q hq => by have := l2wf4_gt hq hS; have := E.hg2; omega
  have hμg1T : ∀ q < M, μ4 (g1+q*(M+k)+T) = σ.mem (g1+q*(M+k)+T) := fun q hq =>
    hμo _ (by have := hg1T q hq; omega) (by have := hg1T q hq; omega) (by have := hg1T q hq; omega)
  have hμg1S : ∀ q < M, μ4 (g1+q*(M+k)+S) = σ.mem (g1+q*(M+k)+S) := fun q hq =>
    hμo _ (by have := hg1S q hq; omega) (by have := hg1S q hq; omega) (by have := hg1S q hq; omega)
  have hμg2S : ∀ q < k, μ4 (g2+q*(M+k)+S) = σ.mem (g2+q*(M+k)+S) := fun q hq =>
    hμo _ (by have := hg2S q hq; omega) (by have := hg2S q hq; omega) (by have := hg2S q hq; omega)
  have hμv : ∀ q, μ4 (st+3*(M+k)+q) = σ.mem (st+3*(M+k)+q) := fun q =>
    hμo _ (by omega) (by omega) (by omega)
  have hF1 : l2wf4F1 dg ≤ 1 := by unfold l2wf4F1; split_ifs <;> omega
  have hF2 : l2wf4F2 dg ≤ 1 := by unfold l2wf4F2; split_ifs <;> omega
  have hF3 : l2wf4F3 dg ≤ 1 := by unfold l2wf4F3; split_ifs <;> omega
  have hp1 : ((p+1 : ℕ) : ℤ) ≤ lim.word := by
    have : ((p+1 : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast (by have := E.hp; omega : p+1 ≤ lim.space)
    omega
  have loc4 : ∀ y, y ≠ 14 → y ≠ 15 → (Function.update (Function.update σ2.loc 14 (T:ℤ)) 15 (S:ℤ)) y = σ2.loc y :=
    fun y h1 h2 => by simp [Function.update_apply, h1, h2]
  refine IEnds.mono (l2wf4Vec_iends (lim := lim) (P := P) (d := d) (M := M) (k := k) (g1 := g1) (g2 := g2)
    (st := st) (p := p) (T := T) (S := S) (F1 := l2wf4F1 dg) (F2 := l2wf4F2 dg) (F3 := l2wf4F3 dg)
    (r := r2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hF1 hF2 hF3 hsw (by omega) hp1 hspace E.hg1 E.hg2 hT hS
    ?_ ?_ ?_ ?_) (by simp [Expr.cost]) ?_
  · simp [loc4 0 (by decide) (by decide), m0]
  · simp [loc4 1 (by decide) (by decide), m1]
  · simp [loc4 2 (by decide) (by decide), m2]
  · simp [loc4 3 (by decide) (by decide), m3]
  · simp [loc4 5 (by decide) (by decide), m5]
  · simp [loc4 6 (by decide) (by decide), m6]
  · simp [loc4 7 (by decide) (by decide), m7]
  · simp
  · simp
  · simp [loc4 19 (by decide) (by decide), a19]
  · simp [loc4 20 (by decide) (by decide), a20]
  · simp [loc4 21 (by decide) (by decide), a21]
  · intro q hq
    refine ⟨(E.vec q hq).1, ?_⟩
    show μ4 (st+3*(M+k)+q) = 0 ∨ μ4 (st+3*(M+k)+q) = 1
    rw [hμv]; exact (E.vec q hq).2
  · intro q hq
    refine ⟨(E.gT q hq).1, ?_⟩
    show μ4 (g1+q*(M+k)+T) = 0 ∨ μ4 (g1+q*(M+k)+T) = 1
    rw [hμg1T q hq]; exact (E.gT q hq).2
  · intro q hq
    refine ⟨(E.gS q hq).1, ?_⟩
    show μ4 (g1+q*(M+k)+S) = 0 ∨ μ4 (g1+q*(M+k)+S) = 1
    rw [hμg1S q hq]; exact (E.gS q hq).2
  · intro q hq
    refine ⟨(E.gS2 q hq).1, ?_⟩
    show μ4 (g2+q*(M+k)+S) = 0 ∨ μ4 (g2+q*(M+k)+S) = 1
    rw [hμg2S q hq]; exact (E.gS2 q hq).2
  rintro σ' r' ⟨hr, hl, h7, v4, v5, v6, vlow, vhigh⟩
  dsimp only at v4 v5 v6 vlow vhigh
  have hl' : ∀ y, y ≠ 7 → y ≠ 10 → y ≠ 14 → y ≠ 15 → y ≠ 22 → y ≠ 23 → σ'.loc y = σ2.loc y :=
    fun y h1 h2 h3 h4 h5 h6 => by
      rw [hl y h1 h2 h5 h6]
      simp [Function.update_apply, h3, h4]
  refine ⟨hr, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, h7, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hl' 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m0]
  · rw [hl' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m1]
  · rw [hl' 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m2]
  · rw [hl' 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m3]
  · rw [hl' 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m4]
  · rw [hl' 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m5]
  · rw [hl' 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m6]
  · rw [hl' 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m12]
  · rw [hl' 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), m13]
  · rw [hl' 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), a8]
  · rw [vlow _ (by omega)]; exact hμ1
  · rw [vlow _ (by omega)]; exact hμ2
  · rw [vlow _ (by omega)]; exact hμ3
  · intro q hq
    rw [v4 q hq, hμv, hμg1T q hq]
  · intro q hq
    have e : st+3*(M+k)+M+q = st+3*(M+k)+(M+q) := by ring
    rw [v5 q hq, e, hμv, ← e, hμg1S q hq]
  · intro q hq
    have e : st+3*(M+k)+2*M+q = st+3*(M+k)+(2*M+q) := by ring
    rw [v6 q hq, e, hμv, ← e, hμg2S q hq]
  · intro z h1 h2 h3 h4
    rw [vlow z h1]; exact hμo z h2 h3 h4
  · intro z hz
    rw [vhigh z hz]; exact hμo z (by omega) (by omega) (by omega)

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F4: the loop invariant and the round's math
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wf4_trunc_dig (c j p : ℕ) :
    l2wbvDig (c/12^j*12^j) p = if p < j then 0 else l2wbvDig c p := by
  unfold l2wbvDig
  obtain ⟨q, hq⟩ : ∃ q, q = c/12^j := ⟨_, rfl⟩
  rw [← hq]
  by_cases h : p < j
  · rw [if_pos h]
    obtain ⟨e, he⟩ : ∃ e, j = p+e+1 := ⟨j-p-1, by omega⟩
    subst he
    have h1 : q*12^(p+e+1)/12^p = q*12^(e+1) := by
      rw [show 12^(p+e+1) = 12^p*12^(e+1) by ring, mul_comm (12^p) (12^(e+1)), ← mul_assoc,
        Nat.mul_div_cancel _ (by positivity)]
    rw [h1, pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_mod_left _ _
  · rw [if_neg h]
    obtain ⟨e, he⟩ : ∃ e, p = j+e := ⟨p-j, by omega⟩
    subst he
    have h1 : q*12^j/12^(j+e) = c/12^(j+e) := by
      rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.mul_div_cancel _ (pow_pos (by norm_num) j), hq]
    rw [h1]

theorem l2wf4_span {live : Set ℤ} {b n j : ℕ} (h : oracleLightDenseSpan live (b:ℤ) (n:ℤ)) (hj : j < n) :
    ((b+j : ℕ) : ℤ) ∈ live := by
  have := h j (by positivity) (by exact_mod_cast hj)
  push_cast; exact this

theorem l2wf4_F1 (d : ℕ) : ((l2wf4F1 d : ℕ) : ℤ) = if d = 8 ∨ d = 11 then 1 else 0 := by
  unfold l2wf4F1; split_ifs <;> simp
theorem l2wf4_F2 (d : ℕ) : ((l2wf4F2 d : ℕ) : ℤ) = if d%3 ≠ 0 then 1 else 0 := by
  unfold l2wf4F2; split_ifs <;> simp
theorem l2wf4_F3 (d : ℕ) : ((l2wf4F3 d : ℕ) : ℤ) = if d%3 ≠ 2 then 1 else 0 := by
  unfold l2wf4F3; split_ifs <;> simp

theorem l2wf4_round_math {lim : Limits} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}
    {side : Bool} {si sj mL mR : ℕ} {μ : ℕ → ℤ} {live : Set ℤ} {pr fp st g1 g2 top c ci pn po n : ℕ}
    (hG1 : L2WGamma1At x hp μ live g1 top) (hG2 : L2WGammaAt x hp μ live g2 top)
    (hPr : L2WBVFillPrepAt x hp plan side si sj mL mR μ live pr fp)
    (hSt : L2WBVFillStateAt x hp side mL mR ci μ live st)
    (htop : top ≤ st) (hfp : fp ≤ st) (hsp : st+l2wbvStateSize x hp ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h16 : 16 ≤ lim.word)
    (hpn1 : μ (pr+1) = pn) (hpo1 : μ (pr+2) = po)
    (hn : n < mid x hp+outer x hp)
    (hdigs : ∀ p' < mid x hp+outer x hp, l2wbvDig ci p' = if p' < n then 0 else l2wbvDig c p') :
    ∃ T S, L2f4Env lim μ live (mid x hp) (outer x hp) g1 g2 pr st n pn po T S (l2wbvDig c n) ∧
      ∀ μ', L2f4Writes μ μ' (mid x hp) (outer x hp) g1 g2 st n T S (l2wbvDig c n) →
        ∀ ci', (∀ p' < mid x hp+outer x hp,
          l2wbvDig ci' p' = if p' = n then l2wf4Nd (l2wbvDig c n) else l2wbvDig ci p') →
        L2WBVFillStateAt x hp side mL mR ci' μ' live st := by
  have hWdef : pcW x hp = mid x hp+outer x hp := rfl
  obtain ⟨p2,pn',po',sv,rg,nR,hSeg,hSp,o1,o2,o3,o4,o5,o6,s1,s2,s3,s4,s5,h2,hpnT,hpoT,hex,hsv,hreg,hrow⟩ := hPr
  have e1 : μ (pr+1) = (pn' : ℤ) := by have := hSeg 1 (by simp); simpa using this
  have e2 : μ (pr+2) = (po' : ℤ) := by have := hSeg 2 (by simp); simpa using this
  have hpn' : pn' = pn := by rw [hpn1] at e1; exact_mod_cast e1.symm
  have hpo' : po' = po := by rw [hpo1] at e2; exact_mod_cast e2.symm
  subst hpn' hpo'
  obtain ⟨T, hTW, hT⟩ := hpnT n hn
  obtain ⟨S, hSW, hS⟩ := hpoT n hn
  have hSt0 := hSt
  obtain ⟨hsp0,hdg,hN4,hO3,hbit,hex0⟩ := hSt
  have hdn := hdigs n hn
  rw [if_neg (lt_irrefl n)] at hdn
  have hzn := Nat.zero_le (nR*(mid x hp+outer x hp+2))
  have hsz : l2wbvStateSize x hp = 4*(mid x hp+outer x hp)+mid x hp := rfl
  have hspan : ∀ j, j < 4*(mid x hp+outer x hp)+mid x hp → ((st+j : ℕ) : ℤ) ∈ live := fun j hj =>
    l2wf4_span (by rw [hsz] at hsp0; exact_mod_cast hsp0) hj
  have hg1 := hG1.2.1
  have hg2 := hG2.2.1
  rw [hWdef] at hg1 hg2
  have hsp' : st+4*(mid x hp+outer x hp)+mid x hp ≤ lim.space := by rw [hsz] at hsp; omega
  have hgc1 : ∀ q t, q < mid x hp → t < mid x hp+outer x hp →
      ((g1+q*(mid x hp+outer x hp)+t : ℕ) : ℤ) ∈ live ∧
      (μ (g1+q*(mid x hp+outer x hp)+t) = 0 ∨ μ (g1+q*(mid x hp+outer x hp)+t) = 1) := by
    intro q t hq ht
    have hv := hG1.1 ⟨q,hq⟩ ⟨t,ht⟩
    simp only [hWdef] at hv
    refine ⟨?_, by rw [hv]; exact l2wf4_zmod01 _⟩
    have := l2wf4_span (live := live) (b := g1) (n := mid x hp*(mid x hp+outer x hp)) (j := q*(mid x hp+outer x hp)+t)
      (by have := hG1.2.2; rw [hWdef] at this; exact_mod_cast this) (l2wf4_gt hq ht)
    rwa [← Nat.add_assoc] at this
  have hgc2 : ∀ q t, q < outer x hp → t < mid x hp+outer x hp →
      ((g2+q*(mid x hp+outer x hp)+t : ℕ) : ℤ) ∈ live ∧
      (μ (g2+q*(mid x hp+outer x hp)+t) = 0 ∨ μ (g2+q*(mid x hp+outer x hp)+t) = 1) := by
    intro q t hq ht
    have hv := hG2.1 ⟨q,hq⟩ ⟨t,ht⟩
    simp only [hWdef] at hv
    refine ⟨?_, by rw [hv]; exact l2wf4_zmod01 _⟩
    have := l2wf4_span (live := live) (b := g2) (n := outer x hp*(mid x hp+outer x hp)) (j := q*(mid x hp+outer x hp)+t)
      (by have := hG2.2.2; rw [hWdef] at this; exact_mod_cast this) (l2wf4_gt hq ht)
    rwa [← Nat.add_assoc] at this
  refine ⟨T, S, ?_, ?_⟩
  · exact ⟨hsw, h16, hn, hsp', (by omega), (by omega), (by omega), hpn1, hpo1,
      l2wf4_span (b := pr) (n := 6) (j := 1) (by exact_mod_cast hSp) (by norm_num),
      l2wf4_span (b := pr) (n := 6) (j := 2) (by exact_mod_cast hSp) (by norm_num),
      (by omega), (by omega),
      l2wf4_span (b := pn') (n := mid x hp+outer x hp) (j := n) (by exact_mod_cast s2) hn,
      l2wf4_span (b := po') (n := mid x hp+outer x hp) (j := n) (by exact_mod_cast s3) hn,
      hT, hS, hTW, hSW,
      (by rw [hdg n hn, hdn]),
      l2wf4_dig_lt c n,
      hspan n (by omega),
      (by have := hspan ((mid x hp+outer x hp)+T) (by omega); rwa [← Nat.add_assoc] at this),
      (by have := hspan (2*(mid x hp+outer x hp)+S) (by omega); rwa [← Nat.add_assoc] at this),
      fun q hq => ⟨by have := hspan (3*(mid x hp+outer x hp)+q) (by omega); rwa [← Nat.add_assoc] at this,
        hbit q (by omega)⟩,
      fun q hq => hgc1 q T hq hTW, fun q hq => hgc1 q S hq hSW, fun q hq => hgc2 q S hq hSW⟩
  · intro μ' hW ci' hrel
    obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8⟩ := hW
    refine l2wf4_step_state (c := ci) (c' := ci') (pn := pn') (po := po') (p := n) (T := T) (S := S)
      hG1 hG2 hSt0 hn hT hTW hS hSW hex (fun p' hp' => by rw [hrel p' hp', hdn])
      (by rw [hdn]; exact w1) (by rw [hdn]; exact w2) (by rw [hdn]; exact w3)
      (fun q hq => by rw [hdn]; have := w4 q hq; rwa [l2wf4_F1] at this)
      (fun q hq => by rw [hdn]; have := w5 q hq; rwa [l2wf4_F2] at this)
      (fun q hq => by rw [hdn]; have := w6 q hq; rwa [l2wf4_F3] at this) w7 w8
end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F4: the carry loop invariant and one iteration
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The loop invariant after `n` rounds. -/
def L2f4Inv (x : OracleInst) (hp : 0 < x.p) (side : Bool) (mL mR c : ℕ) (mem : ℕ → ℤ) (live : Set ℤ)
    (st g1 g2 pr pn po n : ℕ) (σ : State) (r : Set ℤ) : Prop :=
  r = live ∧ L2f4Regs σ.loc (mid x hp) (outer x hp) g1 g2 pr st n pn po ∧
  σ.loc 8 = (if n ≤ l2wbvCarry c then 1 else 0) ∧
  (∀ z, (z < st ∨ st+l2wbvStateSize x hp ≤ z) → σ.mem z = mem z) ∧
  ∃ ci, (∀ p' < mid x hp+outer x hp, l2wbvDig ci p' =
      if n ≤ l2wbvCarry c then (if p' < n then 0 else l2wbvDig c p') else l2wbvDig (c+1) p') ∧
    L2WBVFillStateAt x hp side mL mR ci σ.mem live st

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wf4_loop_step {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp} {side : Bool}
    {si sj mL mR : ℕ} {mem : ℕ → ℤ} {live : Set ℤ} {pr fp st g1 g2 top c pn po n : ℕ} {σ : State} {r : Set ℤ}
    (hG1 : L2WGamma1At x hp mem live g1 top) (hG2 : L2WGammaAt x hp mem live g2 top)
    (hPr : L2WBVFillPrepAt x hp plan side si sj mL mR mem live pr fp)
    (htop : top ≤ st) (hfp : fp ≤ st) (hsp : st+l2wbvStateSize x hp ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (h16 : 16 ≤ lim.word)
    (hpn1 : mem (pr+1) = pn) (hpo1 : mem (pr+2) = po)
    (hc : c+1 < 12^(mid x hp+outer x hp))
    (hn : n ≤ l2wbvCarry c)
    (hI : L2f4Inv x hp side mL mR c mem live st g1 g2 pr pn po n σ r) :
    IEnds lim P d l2wf4Round σ r (160*(mid x hp+outer x hp)+400)
      (L2f4Inv x hp side mL mR c mem live st g1 g2 pr pn po (n+1)) := by
  obtain ⟨hr, hreg, hl8, hout, ci, hdigs, hSt⟩ := hI
  subst hr
  have hcl := l2wf4_carry_lt _ c hc
  have hnW : n < mid x hp+outer x hp := by omega
  have hdig' : ∀ p' < mid x hp+outer x hp, l2wbvDig ci p' = if p' < n then 0 else l2wbvDig c p' := by
    intro p' hp'; rw [hdigs p' hp']; simp [hn]
  have hlow : ∀ z, z < st → σ.mem z = mem z := fun z hz => hout z (Or.inl hz)
  have hG1' := l2wbvG1_mono hG1 (fun z hz => hlow z (by omega)) (Set.Subset.refl r)
  have hG2' := l2wbvG2_mono hG2 (fun z hz => hlow z (by omega)) (Set.Subset.refl r)
  have hPr' := l2wbvPrep_mono hPr (fun z hz => hlow z (by omega)) (Set.Subset.refl r)
  have hpn1' : σ.mem (pr+1) = pn := by
    rw [hlow _ (by obtain ⟨p2,pn',po',sv,rg,nR,-,-,o1,o2,o3,o4,o5,o6,-⟩ := hPr; have := Nat.zero_le (nR*(mid x hp+outer x hp+2)); omega)]
    exact hpn1
  have hpo1' : σ.mem (pr+2) = po := by
    rw [hlow _ (by obtain ⟨p2,pn',po',sv,rg,nR,-,-,o1,o2,o3,o4,o5,o6,-⟩ := hPr; have := Nat.zero_le (nR*(mid x hp+outer x hp+2)); omega)]
    exact hpo1
  obtain ⟨T, S, E, hpost⟩ := l2wf4_round_math (lim := lim) (c := c) (ci := ci) (n := n) (pn := pn) (po := po)
    hG1' hG2' hPr' hSt htop hfp hsp hsw h16 hpn1' hpo1' hnW hdig'
  refine (l2wf4Round_iends (lim := lim) (P := P) (d := d) E hreg).mono le_rfl ?_
  rintro σ' r' ⟨hr', hreg', hl8', hW⟩
  have hcont : ((l2wf4Cont (l2wbvDig c n) : ℕ) : ℤ) = if n+1 ≤ l2wbvCarry c then 1 else 0 := by
    unfold l2wf4Cont
    by_cases h : n < l2wbvCarry c
    · rw [l2wf4_carry_dig c n h]; simp <;> omega
    · have : n = l2wbvCarry c := by omega
      have h2 := l2wf4_carry_ne c
      rw [this]; simp [h2] <;> omega
  refine ⟨hr'.symm ▸ rfl, hreg', by rw [hl8', hcont], ?_, ?_⟩
  · intro z hz
    have hw := hW
    obtain ⟨w1,w2,w3,w4,w5,w6,w7,w8⟩ := hw
    have hsz : l2wbvStateSize x hp = 4*(mid x hp+outer x hp)+mid x hp := rfl
    rcases hz with h | h
    · rw [w7 z (by omega) (by omega) (by omega) (by omega)]; exact hlow z h
    · rw [hsz] at h
      rw [w8 z (by omega)]; exact hout z (Or.inr (by rw [hsz]; exact h))
  · by_cases hlt : n < l2wbvCarry c
    · refine ⟨c/12^(n+1)*12^(n+1), fun p' hp' => ?_, hpost σ'.mem hW _ (fun p' hp' => ?_)⟩
      · rw [l2wf4_trunc_dig]; simp [show n+1 ≤ l2wbvCarry c by omega]
      · rw [l2wf4_trunc_dig, hdig' p' hp', l2wf4_carry_dig c n hlt]
        by_cases h1 : p' = n
        · subst h1; simp [l2wf4Nd]
        · by_cases h2 : p' < n
          · simp [h1, h2, show p' < n+1 by omega]
          · simp [h1, h2, show ¬ p' < n+1 by omega]
    · have hne : n = l2wbvCarry c := by omega
      refine ⟨c+1, fun p' hp' => ?_, hpost σ'.mem hW _ (fun p' hp' => ?_)⟩
      · simp [show ¬ n+1 ≤ l2wbvCarry c by omega]
      · rw [l2wf4_dig_succ, hdig' p' hp', ← hne]
        have h3 := l2wf4_carry_ne c
        rw [← hne] at h3
        by_cases h1 : p' = n
        · subst h1; simp [l2wf4Nd, h3]
        · by_cases h2 : p' < n
          · simp [h1, h2]
          · simp [h1, h2, show ¬ p' = n from h1]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F4: the fill step, native part

`frontierL2WBV_fillStep_done`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def l2wf4Body : Stmt :=
  .set 6 (.op .add (.var 0) (.var 1)) ;; .set 7 (.const 0) ;; .set 8 (.const 1) ;;
  .set 12 (.load (.op .add (.var 4) (.const 1))) ;; .set 13 (.load (.op .add (.var 4) (.const 2))) ;;
  .while (.eq (.var 8) (.const 1)) l2wf4Round ;; .set 0 (.const 0)

def l2wf4Lib (_ : ℕ) : Program := [l2wf4Body]

theorem frontierL2WBV_fillStep_done : stub_pi% @frontierL2WBV_fillStep.stmt := by
  refine fun ps => ⟨{ lib := l2wf4Lib, entry := 0, C := 600, depth := 0, word := (fun _ => 16), word_poly := ?_, spec := ?_ }⟩
  · exact ⟨4, 0, fun pars => by simp [polyBound]⟩
  intro base P hInst lim d x _ hp plan mem live g1 g2 top pr fp st side si sj mL mR c hG1 hG2 hPr hSt hc
    htop hfp htops hfps hsts hdep hsw hword
  have hb0 : P[base+0]? = some l2wf4Body := by
    rw [hInst 0 (by simp [l2wf4Lib])]; simp [l2wf4Lib]
  refine IMeets.of_body hb0 ?_
  unfold l2wf4Body
  have hPr0 := hPr
  obtain ⟨p2,pn,po,sv,rg,nR,hSeg,hSp,o1,o2,o3,o4,o5,o6,-⟩ := hPr
  have hzn := Nat.zero_le (nR*(mid x hp+outer x hp+2))
  have hpn1 : mem (pr+1) = (pn : ℤ) := by have := hSeg 1 (by simp); simpa using this
  have hpo1 : mem (pr+2) = (po : ℤ) := by have := hSeg 2 (by simp); simpa using this
  have rpn : ((pr+1 : ℕ) : ℤ) ∈ live := l2wf4_span (b := pr) (n := 6) (j := 1) (by exact_mod_cast hSp) (by norm_num)
  have rpo : ((pr+2 : ℕ) : ℤ) ∈ live := l2wf4_span (b := pr) (n := 6) (j := 2) (by exact_mod_cast hSp) (by norm_num)
  have hsz : l2wbvStateSize x hp = 4*(mid x hp+outer x hp)+mid x hp := rfl
  have h16 : (16 : ℤ) ≤ lim.word := by exact_mod_cast hword
  have hcl := l2wf4_carry_lt _ c hc
  have hsp' : st+4*(mid x hp+outer x hp)+mid x hp ≤ lim.space := by rw [hsz] at hsts; omega
  have hprst : pr+6 ≤ st := by omega
  have hMk : mid x hp+outer x hp ≤ lim.space := by omega
  have hMkz : ((mid x hp+outer x hp : ℕ) : ℤ) ≤ lim.word := by
    have : ((mid x hp+outer x hp : ℕ) : ℤ) ≤ lim.space := by exact_mod_cast hMk
    omega
  have hsw1 : (1 : ℤ) ≤ lim.word := by omega
  have hsw0 : (0 : ℤ) ≤ lim.word := by omega
  have hTt : 600 ≤ 600*(mid x hp+outer x hp+1)*(l2wbvCarry c+1) := by
    have := Nat.zero_le ((mid x hp+outer x hp)*l2wbvCarry c)
    nlinarith
  have hTt2 : (l2wbvCarry c+1)*(160*(mid x hp+outer x hp)+404)+24 ≤
      600*(mid x hp+outer x hp+1)*(l2wbvCarry c+1) := by
    have := Nat.zero_le ((mid x hp+outer x hp)*l2wbvCarry c)
    nlinarith
  show IEnds lim P d _ _ _ (600*(mid x hp+outer x hp+1)*(l2wbvCarry c+1)) _
  generalize 600*(mid x hp+outer x hp+1)*(l2wbvCarry c+1) = Ttot at hTt hTt2 ⊢
  -- W, p, cont
  refine IEnds.l2wf4Set (((mid x hp+outer x hp : ℕ) : ℤ)) ?_ ?_ (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, frame, abs_le]
    push_cast at hMkz
    and_intros <;> omega
  · simp [Expr.val, Op.eval, frame]
  refine IEnds.l2wf4Set (0 : ℤ) (by simp [Expr.Safe]; omega) (by simp [Expr.val]) trivial (by simp [Expr.cost]; omega) ?_
  refine IEnds.l2wf4Set (1 : ℤ) (by simp [Expr.Safe]; omega) (by simp [Expr.val]) trivial (by simp [Expr.cost]; omega) ?_
  have hpr1 : pr+1 < lim.space := by omega
  have hpr2 : pr+2 < lim.space := by omega
  have hpr1z : ((pr+1 : ℕ) : ℤ) < lim.space := by exact_mod_cast hpr1
  have hpr2z : ((pr+2 : ℕ) : ℤ) < lim.space := by exact_mod_cast hpr2
  push_cast at hpr1z hpr2z
  have e1 : ((pr : ℤ)+1).toNat = pr+1 := by omega
  have e2 : ((pr : ℤ)+2).toNat = pr+2 := by omega
  refine IEnds.l2wf4Set (pn : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, frame, abs_le, Limits.Addr, Function.update_apply]
    and_intros <;> first | trivial | omega
  · simp [Expr.val, Op.eval, frame, Function.update_apply, e1, hpn1]
  · simp [OracleNativeExpressionReads, Expr.val, Op.eval, frame, Function.update_apply]
    have : ((pr : ℤ)+1) = ((pr+1 : ℕ) : ℤ) := by push_cast; ring
    rw [this]; exact rpn
  refine IEnds.l2wf4Set (po : ℤ) ?_ ?_ ?_ (by simp [Expr.cost]; omega) ?_
  · simp [Expr.Safe, Expr.val, Op.eval, frame, abs_le, Limits.Addr, Function.update_apply]
    and_intros <;> first | trivial | omega
  · simp [Expr.val, Op.eval, frame, Function.update_apply, e2, hpo1]
  · simp [OracleNativeExpressionReads, Expr.val, Op.eval, frame, Function.update_apply]
    have : ((pr : ℤ)+2) = ((pr+2 : ℕ) : ℤ) := by push_cast; ring
    rw [this]; exact rpo
  have hI0 : ∀ σ : State, σ.mem = mem → L2f4Regs σ.loc (mid x hp) (outer x hp) g1 g2 pr st 0 pn po →
      σ.loc 8 = 1 → L2f4Inv x hp side mL mR c mem live st g1 g2 pr pn po 0 σ live := by
    intro σ hm hreg h8
    refine ⟨rfl, hreg, by simp [h8], fun z _ => by rw [hm], c, fun p' hp' => by simp, ?_⟩
    rw [hm]; exact hSt
  have hword' : 16 ≤ lim.word := h16
  have hcc : (Cond.eq (.var 8) (.const 1)).cost = 3 := rfl
  refine IEnds.seq (Q₁ := fun σ r => L2f4Inv x hp side mL mR c mem live st g1 g2 pr pn po (l2wbvCarry c+1) σ r)
      ((l2wbvCarry c+1)*((Cond.eq (.var 8) (.const 1)).cost+1+(160*(mid x hp+outer x hp)+400))
      +((Cond.eq (.var 8) (.const 1)).cost+1)) ?_ ?_
    (by rw [hcc, show (l2wbvCarry c+1)*(3+1+(160*(mid x hp+outer x hp)+400))+(3+1) =
          (l2wbvCarry c+1)*(160*(mid x hp+outer x hp)+404)+4 by ring]
        simp only [Expr.cost]
        generalize (l2wbvCarry c+1)*(160*(mid x hp+outer x hp)+404) = Z at hTt2 ⊢
        omega)
  · refine IEnds.while (c := Cond.eq (.var 8) (.const 1)) (s := l2wf4Round)
      (Q := fun σ r => L2f4Inv x hp side mL mR c mem live st g1 g2 pr pn po (l2wbvCarry c+1) σ r)
      (fun n σ r => L2f4Inv x hp side mL mR c mem live st g1 g2 pr pn po n σ r)
      (l2wbvCarry c+1) (160*(mid x hp+outer x hp)+400) ?_ ?_ ?_
    · refine hI0 _ rfl ?_ ?_
      · simp [L2f4Regs, frame, Function.update_apply]
      · simp [frame, Function.update_apply]
    · intro n σ r hn hInv
      have hle : n ≤ l2wbvCarry c := by omega
      have h8 := hInv.2.2.1
      rw [if_pos hle] at h8
      refine ⟨⟨trivial, by simp [Expr.Safe]; omega⟩, by simp [Cond.Holds, Expr.val, h8],
        ⟨reads_reg rfl, reads_reg rfl⟩, ?_⟩
      exact l2wf4_loop_step hG1 hG2 hPr0 htop hfp hsts hsw h16 hpn1 hpo1 hc hle hInv
    · intro σ r hInv
      have h8 := hInv.2.2.1
      rw [if_neg (by omega)] at h8
      refine ⟨⟨trivial, by simp [Expr.Safe]; omega⟩, by simp [Cond.Holds, Expr.val, h8],
        ⟨reads_reg rfl, reads_reg rfl⟩, hInv⟩
  · rintro σ r hInv
    obtain ⟨hr, hreg, hl8, hout, ci, hdigs, hSt'⟩ := hInv
    subst hr
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by
      rw [hcc, show (l2wbvCarry c+1)*(3+1+(160*(mid x hp+outer x hp)+400))+(3+1) =
          (l2wbvCarry c+1)*(160*(mid x hp+outer x hp)+404)+4 by ring]
      simp only [Expr.cost]
      generalize (l2wbvCarry c+1)*(160*(mid x hp+outer x hp)+404) = Z at hTt2 ⊢
      omega) ?_
    refine ⟨rfl, hout, ?_⟩
    refine l2wf4_state_congr (c := ci) (fun p' hp' => ?_) hSt'
    rw [hdigs p' hp', if_neg (by omega)]

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the prep tables, code

Library (relative to `base`): `0 main, 1 pw, 2 bits, 3 cmp, 4 rows`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- `[nv, pw, dst, W, M]`: for `nv < 2^W` (else nothing): the set bits of `nv` below `W`
(descending) at `dst[0..M)`, the clear ones at `dst[M..W)`; both capped; `dst[0..W)` is zeroed
first. `pw` holds `2^t` for `t ≤ W`. -/
def l2f2CmpBody : Stmt :=
  Stmt.for 7 (v 3) (.store (v 2 +' v 7) (k 0)) ;;
  .set 5 (k 0) ;;
  .set 6 (v 4) ;;
  .ite (v 0 <' M (v 1 +' v 3))
    (Stmt.for 7 (v 3) (
      .set 8 (v 3 -' v 7 -' k 1) ;;
      .set 9 (M (v 1 +' v 8)) ;;
      .ite (v 0 <' v 9)
        (.ite (v 6 <' v 3) (.store (v 2 +' v 6) (v 8) ;; .set 6 (v 6 +' k 1)) .skip)
        (.set 0 (v 0 -' v 9) ;;
          .ite (v 5 <' v 4) (.store (v 2 +' v 5) (v 8) ;; .set 5 (v 5 +' k 1)) .skip)))
    .skip ;;
  .set 0 (k 0)

/-- `[rp, rc, rg, W, pw, cn, co]`: the region rows `[sites bits, capN, capO]`. -/
def l2f2RowsBody (pBits : ℕ) : Stmt :=
  Stmt.for 7 (v 1) (
    .set 8 (v 2 +' v 7 *' (v 3 +' k 2)) ;;
    .set 9 (M (v 0 +' k 3 *' v 7)) ;;
    .call pBits [v 9, v 4, v 8, v 3] 10 ;;
    .store (v 8 +' v 3) (M (v 0 +' k 3 *' v 7 +' v 5)) ;;
    .store (v 8 +' v 3 +' k 1) (M (v 0 +' k 3 *' v 7 +' v 6))) ;;
  .set 0 (k 0)

/-- `[lay, M, k, w, i, j, mL, mR, g] ↦ g`. -/
def l2f2MainBody (pPw pBits pCmp pRows : ℕ) : Stmt :=
  .set 9 (v 1 +' v 2) ;;
  .set 10 (M (v 0 +' k 10)) ;;
  .set 11 (M (v 10 +' k 12)) ;;
  .set 12 (M (v 11 +' k 2)) ;;
  .set 13 (M (v 11 +' k 3)) ;;
  .set 14 (M (v 11 +' k 4)) ;;
  .set 15 (M (v 11 +' k 5)) ;;
  .set 16 (v 8 +' k 6) ;;
  .set 17 (v 16 +' v 9 +' k 1) ;;
  .set 18 (v 17 +' v 9) ;;
  .set 19 (v 18 +' v 9) ;;
  .set 20 (v 19 +' v 1 +' v 1) ;;
  .call pPw [v 16, v 9] 30 ;;
  .ite (v 3 =' k 1)
    (.set 21 (v 7) ;; .set 22 (v 6) ;; .set 23 (k 2) ;; .set 24 (k 1))
    (.set 21 (v 6) ;; .set 22 (v 7) ;; .set 23 (k 1) ;; .set 24 (k 2)) ;;
  .call pCmp [v 21, v 16, v 17, v 9, v 1] 30 ;;
  .call pCmp [v 22, v 16, v 18, v 9, v 1] 30 ;;
  .call pBits [M (v 12 +' v 4), v 16, v 19, v 1] 30 ;;
  .call pBits [M (v 13 +' v 5), v 16, v 19 +' v 1, v 1] 30 ;;
  .call pRows [v 15, v 14, v 20, v 9, v 16, v 23, v 24] 30 ;;
  .store (v 8) (v 16) ;;
  .store (v 8 +' k 1) (v 17) ;;
  .store (v 8 +' k 2) (v 18) ;;
  .store (v 8 +' k 3) (v 19) ;;
  .store (v 8 +' k 4) (v 20) ;;
  .store (v 8 +' k 5) (v 14) ;;
  .set 0 (v 8)

/-- The library at `base`. -/
def l2f2Lib (base : ℕ) : Program :=
  [l2f2MainBody (base+1) (base+2) (base+3) (base+4), l2gPwBody, l2gBitsBody, l2f2CmpBody,
    l2f2RowsBody (base+2)]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the region rows `rows`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The rows `[0, j)` of the region table are written. -/
def L2f2RowsAt (μ μ' : ℕ → ℤ) (r r' : Set ℤ) (rg W j : ℕ) (mask cN cO : ℕ → ℕ) : Prop :=
  (∀ z, (z < rg ∨ rg+j*(W+2) ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
  ∀ q < j, (∀ t < W, μ' (rg+q*(W+2)+t) = ((l2gBit (mask q) t : ℕ) : ℤ) ∧ ((rg+q*(W+2)+t : ℕ) : ℤ) ∈ r') ∧
    (μ' (rg+q*(W+2)+W) = ((cN q : ℕ) : ℤ) ∧ ((rg+q*(W+2)+W : ℕ) : ℤ) ∈ r') ∧
    (μ' (rg+q*(W+2)+W+1) = ((cO q : ℕ) : ℤ) ∧ ((rg+q*(W+2)+W+1 : ℕ) : ℤ) ∈ r')

theorem l2f2_rows_step {μ μ2 μ1 μ3 μ4 : ℕ → ℤ} {r r2 r1 : Set ℤ} {rg W j : ℕ} {mask cN cO : ℕ → ℕ}
    (hRow : L2f2RowsAt μ μ2 r r2 rg W j mask cN cO)
    (hR : GWr μ2 μ1 r2 r1 (rg+j*(W+2)) W (fun t => ((l2gBit (mask j) t : ℕ) : ℤ)))
    (h3 : μ3 (rg+j*(W+2)+W) = ((cN j : ℕ) : ℤ)) (o3 : ∀ y, y ≠ rg+j*(W+2)+W → μ3 y = μ1 y)
    (h4 : μ4 (rg+j*(W+2)+W+1) = ((cO j : ℕ) : ℤ)) (o4 : ∀ y, y ≠ rg+j*(W+2)+W+1 → μ4 y = μ3 y) :
    L2f2RowsAt μ μ4 r (insert ((rg+j*(W+2)+W+1 : ℕ) : ℤ) (insert ((rg+j*(W+2)+W : ℕ) : ℤ) r1)) rg W (j+1)
      mask cN cO := by
  obtain ⟨a1,a2,a3⟩ := hRow
  obtain ⟨b1,b2,b3,b4⟩ := hR
  have hsub : r ⊆ insert ((rg+j*(W+2)+W+1 : ℕ) : ℤ) (insert ((rg+j*(W+2)+W : ℕ) : ℤ) r1) :=
    (a2.trans b3).trans ((Set.subset_insert _ _).trans (Set.subset_insert _ _))
  have hmono : ∀ x : ℤ, x ∈ r1 → x ∈ insert ((rg+j*(W+2)+W+1 : ℕ) : ℤ) (insert ((rg+j*(W+2)+W : ℕ) : ℤ) r1) :=
    fun x hx => Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx)
  have hmono2 : ∀ x : ℤ, x ∈ r2 → x ∈ insert ((rg+j*(W+2)+W+1 : ℕ) : ℤ) (insert ((rg+j*(W+2)+W : ℕ) : ℤ) r1) :=
    fun x hx => hmono x (b3 hx)
  have hj1 : (j+1)*(W+2) = j*(W+2)+(W+2) := by ring
  refine ⟨fun z hz => ?_, hsub, fun q hq => ?_⟩
  · rw [hj1] at hz
    rw [o4 z (by omega), o3 z (by omega), b2 z (by omega)]
    exact a1 z (by omega)
  · by_cases hqj : q = j
    · subst hqj
      refine ⟨fun t ht => ⟨?_,hmono _ (b4 t ht)⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
      · rw [o4 _ (by omega), o3 _ (by omega)]; exact b1 t ht
      · rw [o4 _ (by omega)]; exact h3
      · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · exact h4
      · exact Set.mem_insert _ _
    · have hqj' : q < j := by omega
      obtain ⟨c1,c2,c3⟩ := a3 q hqj'
      have e1 : (q+1)*(W+2) ≤ j*(W+2) := Nat.mul_le_mul_right _ hqj'
      have e2 : (q+1)*(W+2) = q*(W+2)+(W+2) := by ring
      refine ⟨fun t ht => ?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
      · obtain ⟨d1,d2⟩ := c1 t ht
        refine ⟨?_,hmono2 _ d2⟩
        rw [o4 _ (by omega), o3 _ (by omega), b2 _ (by omega)]; exact d1
      · rw [o4 _ (by omega), o3 _ (by omega), b2 _ (by omega)]; exact c2.1
      · exact hmono2 _ c2.2
      · rw [o4 _ (by omega), o3 _ (by omega), b2 _ (by omega)]; exact c3.1
      · exact hmono2 _ c3.2

set_option maxHeartbeats 8000000 in
theorem l2f2Rows_imeets {lim : Limits} {P : Program} {d p pB : ℕ} (hP : P[p]? = some (l2f2RowsBody pB))
    (hB : P[pB]? = some l2gBitsBody) (hd : d < lim.depth)
    {μ : ℕ → ℤ} {r : Set ℤ} {rp rc rg W pw cn co : ℕ} {mask cN cO : ℕ → ℕ}
    (hmask : ∀ q < rc, μ (rp+3*q) = ((mask q : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ r)
    (hmask2 : ∀ q, mask q < 2^W)
    (hcN : ∀ q < rc, μ (rp+3*q+cn) = ((cN q : ℕ) : ℤ) ∧ ((rp+3*q+cn : ℕ) : ℤ) ∈ r)
    (hcO : ∀ q < rc, μ (rp+3*q+co) = ((cO q : ℕ) : ℤ) ∧ ((rp+3*q+co : ℕ) : ℤ) ∈ r)
    (hcn : cn ≤ 2) (hco : co ≤ 2)
    (hpw : GRd μ r pw W (fun t => ((2^t : ℕ) : ℤ)))
    (hpwd : pw+W ≤ rg ∨ rg+rc*(W+2) ≤ pw) (hpws : pw+W ≤ lim.space) (l1 : rp+3*rc+2 ≤ rg) (l3 : rg+rc*(W+2) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^W : ℕ) : ℤ) ≤ lim.word) (h3 : (3 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(rp : ℤ),(rc : ℤ),(rg : ℤ),(W : ℤ),(pw : ℤ),(cn : ℤ),(co : ℤ)] μ r
      (rc*(32*W+100)+20)
      fun _ μ' r' => L2f2RowsAt μ μ' r r' rg W rc mask cN cO := by
  refine IMeets.of_body hP ?_
  unfold l2f2RowsBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have h3' : ((3 : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast h3
  have h2' : ((2 : ℕ) : ℤ) ≤ lim.word := by have : (2:ℤ) ≤ 3 := by norm_num
                                            exact_mod_cast this.trans h3
  have h1' : ((1 : ℕ) : ℤ) ≤ lim.word := by have : (1:ℤ) ≤ 3 := by norm_num
                                            exact_mod_cast this.trans h3
  set σ0 : State := ⟨frame [(rp : ℤ),(rc : ℤ),(rg : ℤ),(W : ℤ),(pw : ℤ),(cn : ℤ),(co : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = rp := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = rc := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = rg := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = W := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = pw := by simp [hσ0,frame]
  have f5 : σ0.loc 5 = cn := by simp [hσ0,frame]
  have f6 : σ0.loc 6 = co := by simp [hσ0,frame]
  refine IEnds.l2vsSeq (T₁ := rc*(32*W+100)+10) (Q₁ := fun σ' r' => L2f2RowsAt μ σ'.mem r r' rg W rc mask cN cO)
    ?_ ?_ (by omega)
  · refine IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = rp ∧ σ'.loc 1 = rc ∧ σ'.loc 2 = rg ∧ σ'.loc 3 = W ∧
        σ'.loc 4 = pw ∧ σ'.loc 5 = cn ∧ σ'.loc 6 = co ∧ L2f2RowsAt μ σ'.mem r r' rg W j mask cN cO) rc
      (fun _ => 32*W+90) ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨by simpa [Function.update_apply] using f0,by simpa [Function.update_apply] using f1,
        by simpa [Function.update_apply] using f2,by simpa [Function.update_apply] using f3,
        by simpa [Function.update_apply] using f4,by simpa [Function.update_apply] using f5,
        by simpa [Function.update_apply] using f6,fun z _ => rfl,subset_rfl,fun q hq => absurd hq (by omega)⟩
    · rintro j σ2 r2 hj h7 ⟨i0,i1,i2,i3,i4,i5,i6,hRow⟩
      have hjW : (j+1)*(W+2) ≤ rc*(W+2) := Nat.mul_le_mul_right _ (by omega)
      have hj1 : (j+1)*(W+2) = j*(W+2)+(W+2) := by ring
      obtain ⟨hr1,hr2,hr3⟩ := hRow
      refine IEnds.setG (x := 8) (z := ((rg+j*(W+2) : ℕ) : ℤ))
        (ESR.addN (ESR.var i2) (ESR.mulN (ESR.var h7) (ESR.addN (ESR.var i3) (ESR.const (n := 2) h2')
          (hW _ (by omega))) (hW _ (by omega))) (hW _ (by omega))) (by simp only [Expr.cost]; omega)
        fun σ3 h8 hl3 hm3 => ?_
      have m0 : σ3.loc 0 = rp := by rw [hl3 0 (by omega)]; exact i0
      have m2 : σ3.loc 2 = rg := by rw [hl3 2 (by omega)]; exact i2
      have m3 : σ3.loc 3 = W := by rw [hl3 3 (by omega)]; exact i3
      have m4 : σ3.loc 4 = pw := by rw [hl3 4 (by omega)]; exact i4
      have m5 : σ3.loc 5 = cn := by rw [hl3 5 (by omega)]; exact i5
      have m6 : σ3.loc 6 = co := by rw [hl3 6 (by omega)]; exact i6
      have m7 : σ3.loc 7 = j := by rw [hl3 7 (by omega)]; exact h7
      have hm3' : σ3.mem = σ2.mem := hm3
      have hlow : ∀ z, z < rg → σ2.mem z = μ z := fun z hz => hr1 z (Or.inl hz)
      have hmj := hmask j hj
      have hmem9 : σ3.mem (rp+3*j) = ((mask j : ℕ) : ℤ) := by rw [hm3', hlow _ (by omega)]; exact hmj.1
      have hlive9 : ((rp+3*j : ℕ) : ℤ) ∈ r2 := hr2 hmj.2
      refine IEnds.setG (x := 9) (z := ((mask j : ℕ) : ℤ))
        (ESR.load (ESR.addN (ESR.var m0) (ESR.mulN (ESR.const (n := 3) h3') (ESR.var m7) (hW _ (by omega)))
          (hW _ (by omega))) (by omega) hmem9 hlive9) (by simp only [Expr.cost]; omega)
        fun σ4 h9 hl4 hm4 => ?_
      have n0 : σ4.loc 0 = rp := by rw [hl4 0 (by omega)]; exact m0
      have n2 : σ4.loc 2 = rg := by rw [hl4 2 (by omega)]; exact m2
      have n3 : σ4.loc 3 = W := by rw [hl4 3 (by omega)]; exact m3
      have n4 : σ4.loc 4 = pw := by rw [hl4 4 (by omega)]; exact m4
      have n5 : σ4.loc 5 = cn := by rw [hl4 5 (by omega)]; exact m5
      have n6 : σ4.loc 6 = co := by rw [hl4 6 (by omega)]; exact m6
      have n7 : σ4.loc 7 = j := by rw [hl4 7 (by omega)]; exact m7
      have n8 : σ4.loc 8 = ((rg+j*(W+2) : ℕ) : ℤ) := by rw [hl4 8 (by omega)]; exact h8
      have hm4' : σ4.mem = σ2.mem := hm4.trans hm3'
      have hpw2 : GRd σ4.mem r2 pw W (fun t => ((2^t : ℕ) : ℤ)) := by
        intro t ht
        have := hpw t ht
        rw [hm4']
        have hz : pw+t < rg ∨ rg+rc*(W+2) ≤ pw+t := by omega
        refine ⟨?_,hr2 this.2⟩
        rw [hr1 _ (by omega)]; exact this.1
      have hA : ESR lim σ4 r2 (v 9) ((mask j : ℕ) : ℤ) := ESR.var h9
      have hrow : ((rg+j*(W+2) : ℕ) : ℤ) = ((rg+j*(W+2) : ℕ) : ℤ) := rfl
      refine IEnds.l2gCallS (x := 10) (vals := [((mask j : ℕ) : ℤ),(pw : ℤ),((rg+j*(W+2) : ℕ) : ℤ),(W : ℤ)])
        (T' := 32*W+6) (R := fun _ μ' r' => GWr σ4.mem μ' r2 r' (rg+j*(W+2)) W
          (fun t => ((l2gBit (mask j) t : ℕ) : ℤ)))
        (l2gBits_imeets hB (hmask2 j) hpw2 (by omega) (by omega) (by omega) hsw hw)
        (.cons hA (.cons (ESR.var n4) (.cons (ESR.var n8) (.cons (ESR.var n3) .nil)))) hd
        (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) ?_
      rintro ret μ1 r1 hR
      have q0 : (Function.update σ4.loc 10 ret) 0 = rp := by simp [Function.update_apply, n0]
      have i1' : σ4.loc 1 = rc := by rw [hl4 1 (by omega), hl3 1 (by omega)]; exact i1
      have q2 : (Function.update σ4.loc 10 ret) 2 = rg := by simp [Function.update_apply, n2]
      have q3 : (Function.update σ4.loc 10 ret) 3 = W := by simp [Function.update_apply, n3]
      have q4 : (Function.update σ4.loc 10 ret) 4 = pw := by simp [Function.update_apply, n4]
      have q5 : (Function.update σ4.loc 10 ret) 5 = cn := by simp [Function.update_apply, n5]
      have q6 : (Function.update σ4.loc 10 ret) 6 = co := by simp [Function.update_apply, n6]
      have q7 : (Function.update σ4.loc 10 ret) 7 = j := by simp [Function.update_apply, n7]
      have q8 : (Function.update σ4.loc 10 ret) 8 = ((rg+j*(W+2) : ℕ) : ℤ) := by
        simp [Function.update_apply, n8]
      have hRn : GWr σ2.mem μ1 r2 r1 (rg+j*(W+2)) W (fun t => ((l2gBit (mask j) t : ℕ) : ℤ)) := by
        rw [← hm4']; exact hR
      have hcn' := hcN j hj
      have hco' := hcO j hj
      have e1 : μ1 (rp+3*j+cn) = ((cN j : ℕ) : ℤ) := by
        rw [hRn.2.1 _ (Or.inl (by omega)), hlow _ (by omega)]; exact hcn'.1
      have e2 : μ1 (rp+3*j+co) = ((cO j : ℕ) : ℤ) := by
        rw [hRn.2.1 _ (Or.inl (by omega)), hlow _ (by omega)]; exact hco'.1
      have l1' : ((rp+3*j+cn : ℕ) : ℤ) ∈ r1 := hRn.2.2.1 (hr2 hcn'.2)
      have l2' : ((rp+3*j+co : ℕ) : ℤ) ∈ r1 := hRn.2.2.1 (hr2 hco'.2)
      refine IEnds.storeG (b := rg+j*(W+2)+W)
        (ESR.addN (za := rg+j*(W+2)) (zb := W) (ESR.var q8) (ESR.var q3) (hW _ (by omega)))
        (ESR.load (ESR.addN (za := rp+3*j) (zb := cn)
          (ESR.addN (za := rp) (zb := 3*j) (ESR.var q0)
            (ESR.mulN (za := 3) (zb := j) (ESR.const (n := 3) h3') (ESR.var q7) (hW _ (by omega)))
            (hW _ (by omega))) (ESR.var q5) (hW _ (by omega))) (by omega) e1 l1')
        (by omega) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ6 hl6 hm6 ho6 => ?_
      refine IEnds.l2vsStoreL (b := rg+j*(W+2)+W+1)
        (ESR.addN (za := rg+j*(W+2)+W) (zb := 1)
          (ESR.addN (za := rg+j*(W+2)) (zb := W) (ESR.var (by rw [hl6]; exact q8)) (ESR.var (by rw [hl6]; exact q3))
            (hW _ (by omega))) (ESR.const (n := 1) h1') (hW _ (by omega)))
        (ESR.load (ESR.addN (za := rp+3*j) (zb := co)
          (ESR.addN (za := rp) (zb := 3*j) (ESR.var (by rw [hl6]; exact q0))
            (ESR.mulN (za := 3) (zb := j) (ESR.const (n := 3) h3') (ESR.var (by rw [hl6]; exact q7))
              (hW _ (by omega))) (hW _ (by omega))) (ESR.var (by rw [hl6]; exact q6)) (hW _ (by omega)))
          (by omega) (show σ6.mem (rp+3*j+co) = ((cO j : ℕ) : ℤ) by rw [ho6 _ (by omega)]; exact e2) (Set.mem_insert_of_mem _ l2'))
        (by omega) (by simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost]; omega) fun σ7 hl7 hm7 ho7 => ?_
      refine ⟨by rw [hl7, hl6]; exact q7, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · show (Function.update σ7.loc 7 ((j : ℤ)+1)) 0 = _
        rw [Function.update_of_ne (by omega), hl7, hl6]; exact q0
      · show (Function.update σ7.loc 7 ((j : ℤ)+1)) 1 = _
        rw [Function.update_of_ne (by omega), hl7, hl6]; simp [Function.update_apply, i1']
      · show (Function.update σ7.loc 7 ((j : ℤ)+1)) 2 = _
        rw [Function.update_of_ne (by omega), hl7, hl6]; exact q2
      · show (Function.update σ7.loc 7 ((j : ℤ)+1)) 3 = _
        rw [Function.update_of_ne (by omega), hl7, hl6]; exact q3
      · show (Function.update σ7.loc 7 ((j : ℤ)+1)) 4 = _
        rw [Function.update_of_ne (by omega), hl7, hl6]; exact q4
      · show (Function.update σ7.loc 7 ((j : ℤ)+1)) 5 = _
        rw [Function.update_of_ne (by omega), hl7, hl6]; exact q5
      · show (Function.update σ7.loc 7 ((j : ℤ)+1)) 6 = _
        rw [Function.update_of_ne (by omega), hl7, hl6]; exact q6
      · show L2f2RowsAt μ σ7.mem r _ rg W (j+1) mask cN cO
        exact l2f2_rows_step (μ2 := σ2.mem) (μ1 := μ1) (μ3 := σ6.mem) (μ4 := σ7.mem) ⟨hr1,hr2,hr3⟩ hRn hm6
          (fun y hy => ho6 y hy) hm7 (fun y hy => ho7 y hy)
    · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i5,i6,hRow⟩
      exact hRow
    · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,i4,i5,i6,hRow⟩
      exact ⟨trivial,by simpa using i1,trivial⟩
    · exact hW _ (by omega)
    · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have := Nat.mul_le_mul_left rc (show 1+(32*W+90)+7 ≤ 32*W+100 by omega)
      omega
  · rintro σ' r' hq
    refine IEnds.l2vsSetL (x := 0) (z := 0) (ESR.const (n := 0) (by omega)) (by simp only [Expr.cost]; omega) ?_
    intro σ'' h0 hl hm'
    rw [hm']; exact hq

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the prep tables, math facts
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem l2wf2_bit_eq (nv c : ℕ) : l2gBit nv c = if nv.testBit c then 1 else 0 := by
  unfold l2gBit
  have h : nv.testBit c = decide (nv / 2^c % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  have h1 : nv / 2^c % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases hb : nv.testBit c = true
  · rw [hb] at h ⊢
    have : nv / 2^c % 2 = 1 := by simpa using h.symm
    simp [this]
  · have hb' : nv.testBit c = false := by simpa using hb
    rw [hb'] at h ⊢
    have : ¬ nv / 2^c % 2 = 1 := by simpa using h.symm
    simp; omega

/-- The set bits of `nv` below `W`, descending. -/
def l2wf2Ones (nv W : ℕ) : List ℕ := (List.range W).reverse.filter fun c => nv.testBit c
/-- The clear bits of `nv` below `W`, descending. -/
def l2wf2Zeros (nv W : ℕ) : List ℕ := (List.range W).reverse.filter fun c => !nv.testBit c

theorem l2wf2_ones {M k : ℕ} (Q : WalshBandBlock M k) :
    l2wf2Ones (siteMask Q.val) (M+k) = (retainedIndices Q.val).map Fin.val := by
  unfold l2wf2Ones retainedIndices
  rw [List.map_reverse,List.filter_reverse,← List.map_coe_finRange_eq_range,List.filter_map]
  congr 2
  refine List.filter_congr fun j _ => ?_
  simp only [Function.comp,l2wpm_testBit]
  by_cases h : j ∈ Q.val <;> simp [h]

theorem l2wf2_zeros {M k : ℕ} (Q : WalshBandBlock M k) :
    l2wf2Zeros (siteMask Q.val) (M+k) = (retainedIndices Q.valᶜ).map Fin.val := by
  unfold l2wf2Zeros retainedIndices
  rw [List.map_reverse,List.filter_reverse,← List.map_coe_finRange_eq_range,List.filter_map]
  congr 2
  refine List.filter_congr fun j _ => ?_
  simp only [Function.comp,l2wpm_testBit,Finset.mem_compl]
  by_cases h : j ∈ Q.val <;> simp [h]

theorem l2wf2_ones_length {M k : ℕ} (Q : WalshBandBlock M k) :
    (l2wf2Ones (siteMask Q.val) (M+k)).length = M := by
  rw [l2wf2_ones, List.length_map, retainedIndices_length, Q.property]


theorem l2wf2_loc_inl {M k : ℕ} (Q : WalshBandBlock M k) (j : Fin M) :
    (binaryLocatorIndex M k Q (.inl j)).val = (l2wf2Ones (siteMask Q.val) (M+k)).getD j.val 0 := by
  have hl : j.val < (retainedIndices Q.val).length := by
    rw [retainedIndices_length, Q.property]; exact j.2
  rw [l2wf2_ones, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl]
  rfl

theorem l2wf2_loc_inr {M k : ℕ} (Q : WalshBandBlock M k) (j : Fin k) :
    (binaryLocatorIndex M k Q (.inr j)).val = (l2wf2Zeros (siteMask Q.val) (M+k)).getD j.val 0 := by
  have hl : j.val < (retainedIndices Q.valᶜ).length := by
    rw [retainedIndices_length, Finset.card_compl, Fintype.card_fin, Q.property]; have := j.2; omega
  rw [l2wf2_zeros, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl]
  rfl

theorem l2wf2_siteMask_wwi {N : ℕ} (s : Finset (Fin N)) :
    siteMask s = (walshWordIndex N (fun i => decide (i ∈ s))).val := by
  rw [l2wpm_siteMask_eq]
  simp only [walshWordIndex,Equiv.trans_apply,Equiv.arrowCongr_apply,finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ s <;> simp [h] <;> rfl

theorem l2wf2_siteBit {N : ℕ} (s : Finset (Fin N)) (t : Fin N) :
    l2gBit (siteMask s) t.val = if t ∈ s then 1 else 0 := by
  rw [l2wf2_bit_eq, l2wf2_siteMask_wwi, walshWordIndex_testBit]
  by_cases h : t ∈ s <;> simp [h]

theorem l2wf2_shiftBit {M : ℕ} (v : Fin M → ZMod 2) (q : Fin M) :
    l2gBit (shiftRank M v) q.val = (v q).val := by
  unfold shiftRank
  rw [l2wf2_bit_eq, walshWordIndex_testBit]
  have hv : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hv (v q) with h | h
  · simp [h, walshBitEquiv]
  · simp [h, walshBitEquiv]; rfl

theorem l2wf2_shiftRank_lt {M : ℕ} (v : Fin M → ZMod 2) : shiftRank M v < 2^M :=
  (walshWordIndex M _).isLt

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the prefix lists of the compaction scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

/-- The first `j` positions of the descending scan. -/
def l2f2Scan (W j : ℕ) : List ℕ := (List.range W).reverse.take j

theorem l2f2Scan_succ (W j : ℕ) (hj : j < W) : l2f2Scan W (j+1) = l2f2Scan W j ++ [W-1-j] := by
  unfold l2f2Scan
  rw [List.take_add_one]
  have : (List.range W).reverse[j]? = some (W-1-j) := by
    rw [List.getElem?_reverse (by simpa using hj)]
    simp [List.getElem?_range, show W-1-j < W by omega]
  rw [this]; rfl


theorem l2f2Scan_full (W : ℕ) : l2f2Scan W W = (List.range W).reverse := by
  unfold l2f2Scan; exact List.take_of_length_le (by simp)

/-- The set bits among the first `j` scanned. -/
def l2f2P1 (bt : ℕ → Bool) (W j : ℕ) : List ℕ := (l2f2Scan W j).filter fun c => bt c
def l2f2P0 (bt : ℕ → Bool) (W j : ℕ) : List ℕ := (l2f2Scan W j).filter fun c => !bt c

theorem l2f2P1_succ (bt : ℕ → Bool) (W j : ℕ) (hj : j < W) :
    l2f2P1 bt W (j+1) = l2f2P1 bt W j ++ (if bt (W-1-j) then [W-1-j] else []) := by
  unfold l2f2P1; rw [l2f2Scan_succ W j hj, List.filter_append]
  by_cases h : bt (W-1-j) <;> simp [h]

theorem l2f2P0_succ (bt : ℕ → Bool) (W j : ℕ) (hj : j < W) :
    l2f2P0 bt W (j+1) = l2f2P0 bt W j ++ (if bt (W-1-j) then [] else [W-1-j]) := by
  unfold l2f2P0; rw [l2f2Scan_succ W j hj, List.filter_append]
  by_cases h : bt (W-1-j) <;> simp [h]

theorem l2f2P1_full (bt : ℕ → Bool) (W : ℕ) :
    l2f2P1 bt W W = (List.range W).reverse.filter fun c => bt c := by
  unfold l2f2P1; rw [l2f2Scan_full]

theorem l2f2P0_full (bt : ℕ → Bool) (W : ℕ) :
    l2f2P0 bt W W = (List.range W).reverse.filter fun c => !bt c := by
  unfold l2f2P0; rw [l2f2Scan_full]

theorem l2f2P1_nv (nv W : ℕ) (bt : ℕ → Bool) (h : ∀ c < W, bt c = nv.testBit c) :
    l2f2P1 bt W W = l2wf2Ones nv W := by
  rw [l2f2P1_full]; unfold l2wf2Ones
  exact List.filter_congr fun c hc => by simpa using h c (by simpa using hc)

theorem l2f2P0_nv (nv W : ℕ) (bt : ℕ → Bool) (h : ∀ c < W, bt c = nv.testBit c) :
    l2f2P0 bt W W = l2wf2Zeros nv W := by
  rw [l2f2P0_full]; unfold l2wf2Zeros
  exact List.filter_congr fun c hc => by simp [h c (by simpa using hc)]

theorem l2f2P_length (bt : ℕ → Bool) (W j : ℕ) (hj : j ≤ W) : (l2f2P1 bt W j).length + (l2f2P0 bt W j).length = j := by
  induction j with
  | zero => simp [l2f2P1, l2f2P0, l2f2Scan]
  | succ j ih =>
    rw [l2f2P1_succ bt W j (by omega), l2f2P0_succ bt W j (by omega)]
    have := ih (by omega)
    by_cases h : bt (W-1-j) <;> simp [h] <;> omega



end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the invariant of the compaction scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

/-- After `j` scan steps: counters `a` (ones) and `s` (zeros slot), and the content `S`. -/
def L2f2I (bt : ℕ → Bool) (W M j a s : ℕ) (S : ℕ → ℕ) : Prop :=
  a = min (l2f2P1 bt W j).length M ∧ s = min (M + (l2f2P0 bt W j).length) W ∧
  (∀ t < W, S t < W) ∧ (∀ t < a, S t = (l2f2P1 bt W j).getD t 0) ∧
  (∀ t, M+t < s → S (M+t) = (l2f2P0 bt W j).getD t 0)

theorem l2f2I_init (bt : ℕ → Bool) (W M : ℕ) (hM : M ≤ W) : L2f2I bt W M 0 0 M (fun _ => 0) := by
  refine ⟨?_,?_,fun t ht => by show 0 < W; omega,fun t ht => by omega,fun t ht => by omega⟩
  · simp [l2f2P1, l2f2Scan]
  · simp [l2f2P0, l2f2Scan]; omega

theorem l2f2I_0w {bt : ℕ → Bool} {W M j a s ii : ℕ} {S : ℕ → ℕ} (hM : M ≤ W) (hj : j < W) (h : L2f2I bt W M j a s S)
    (hii : ii = W-1-j) (hb : bt (W-1-j) = false) (hs : s < W) :
    L2f2I bt W M (j+1) a (s+1) (fun t => if t = s then ii else S t) := by
  subst hii
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have e1 : l2f2P1 bt W (j+1) = l2f2P1 bt W j := by rw [l2f2P1_succ bt W j hj]; simp [hb]
  have e0 : l2f2P0 bt W (j+1) = l2f2P0 bt W j ++ [W-1-j] := by rw [l2f2P0_succ bt W j hj]; simp [hb]
  have hsM : M + (l2f2P0 bt W j).length = s := by omega
  unfold L2f2I
  rw [e1, e0]
  refine ⟨h1,?_,fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
  · simp; omega
  · by_cases h : t = s <;> simp [h] <;> first | omega | exact h3 t ht
  · have : t ≠ s := by omega
    simp [this]; exact h4 t ht
  · by_cases h : M+t = s
    · have ht' : t = (l2f2P0 bt W j).length := by omega
      subst ht'
      simp only [if_pos h]
      simp [List.getD_eq_getElem?_getD]
    · have hlt : M+t < s := by omega
      simp only [if_neg h]
      rw [h5 t hlt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by
          have : t < (l2f2P0 bt W j).length := by omega
          exact this)]

theorem l2f2I_0n {bt : ℕ → Bool} {W M j a s : ℕ} {S : ℕ → ℕ} (hM : M ≤ W) (hj : j < W) (h : L2f2I bt W M j a s S)
    (hb : bt (W-1-j) = false) (hs : ¬ s < W) :
    L2f2I bt W M (j+1) a s S := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have e1 : l2f2P1 bt W (j+1) = l2f2P1 bt W j := by rw [l2f2P1_succ bt W j hj]; simp [hb]
  have e0 : l2f2P0 bt W (j+1) = l2f2P0 bt W j ++ [W-1-j] := by rw [l2f2P0_succ bt W j hj]; simp [hb]
  unfold L2f2I
  rw [e1, e0]
  refine ⟨h1,?_,h3,h4,fun t ht => ?_⟩
  · simp; omega
  · rw [h5 t ht, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]

theorem l2f2I_1w {bt : ℕ → Bool} {W M j a s ii : ℕ} {S : ℕ → ℕ} (hM : M ≤ W) (hj : j < W) (h : L2f2I bt W M j a s S)
    (hii : ii = W-1-j) (hb : bt (W-1-j) = true) (ha : a < M) :
    L2f2I bt W M (j+1) (a+1) s (fun t => if t = a then ii else S t) := by
  subst hii
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have e1 : l2f2P1 bt W (j+1) = l2f2P1 bt W j ++ [W-1-j] := by rw [l2f2P1_succ bt W j hj]; simp [hb]
  have e0 : l2f2P0 bt W (j+1) = l2f2P0 bt W j := by rw [l2f2P0_succ bt W j hj]; simp [hb]
  have haM : (l2f2P1 bt W j).length = a := by omega
  unfold L2f2I
  rw [e1, e0]
  refine ⟨?_,h2,fun t ht => ?_,fun t ht => ?_,fun t ht => ?_⟩
  · simp; omega
  · by_cases h : t = a <;> simp [h] <;> first | omega | exact h3 t ht
  · by_cases h : t = a
    · subst h; simp [List.getD_eq_getElem?_getD, haM]
    · have hlt : t < a := by omega
      simp only [if_neg h]
      rw [h4 t hlt, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega)]
  · have : M+t ≠ a := by omega
    simp only [if_neg this]
    exact h5 t ht

theorem l2f2I_1n {bt : ℕ → Bool} {W M j a s : ℕ} {S : ℕ → ℕ} (hM : M ≤ W) (hj : j < W) (h : L2f2I bt W M j a s S)
    (hb : bt (W-1-j) = true) (ha : ¬ a < M) :
    L2f2I bt W M (j+1) a s S := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have e1 : l2f2P1 bt W (j+1) = l2f2P1 bt W j ++ [W-1-j] := by rw [l2f2P1_succ bt W j hj]; simp [hb]
  have e0 : l2f2P0 bt W (j+1) = l2f2P0 bt W j := by rw [l2f2P0_succ bt W j hj]; simp [hb]
  unfold L2f2I
  rw [e1, e0]
  refine ⟨?_,h2,h3,fun t ht => ?_,h5⟩
  · simp; omega
  · rw [h4 t ht, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]

/-- The final state: exact content when the counts match. -/
theorem l2f2I_final {bt : ℕ → Bool} {W M a s : ℕ} {S : ℕ → ℕ} (h : L2f2I bt W M W a s S)
    (hM : (l2f2P1 bt W W).length = M) (hW : M ≤ W) :
    (∀ t < W, S t < W) ∧ (∀ t < M, S t = (l2f2P1 bt W W).getD t 0) ∧
      ∀ t, M+t < W → S (M+t) = (l2f2P0 bt W W).getD t 0 := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have hl := l2f2P_length bt W W le_rfl
  refine ⟨h3,fun t ht => h4 t (by omega),fun t ht => h5 t (by omega)⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the running remainder of the compaction scan
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

noncomputable section

/-- The register `0` before scan step `j`. -/
def l2f2U (nv W : ℕ) : ℕ → ℕ
  | 0 => nv
  | j+1 => if l2f2U nv W j < 2^(W-1-j) then l2f2U nv W j else l2f2U nv W j - 2^(W-1-j)

/-- The bit tested at position `c`. -/
def l2f2Bt (nv W : ℕ) (c : ℕ) : Bool := !decide (l2f2U nv W (W-1-c) < 2^c)

theorem l2f2U_mod (nv W : ℕ) (hv : nv < 2^W) : ∀ j ≤ W, l2f2U nv W j = nv % 2^(W-j) := by
  intro j
  induction j with
  | zero => intro _; simp [l2f2U, Nat.mod_eq_of_lt hv]
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    obtain ⟨ii, hii⟩ : ∃ ii, ii = W-1-j := ⟨_, rfl⟩
    have e1 : W-j = ii+1 := by omega
    have e2 : W-(j+1) = ii := by omega
    obtain ⟨b1,b2,b3⟩ := l2g_bit_step nv ii
    simp only [l2f2U, h, e1, e2, ← hii]
    by_cases hlt : nv % 2^(ii+1) < 2^ii
    · rw [if_pos hlt]; exact b2 (b1.mp hlt)
    · rw [if_neg hlt]
      have h2 : nv / 2^ii % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have : nv / 2^ii % 2 = 1 := by
        have := (not_congr b1).mp hlt; omega
      exact b3 this

theorem l2f2Bt_eq (nv W : ℕ) (hv : nv < 2^W) : ∀ c < W, l2f2Bt nv W c = nv.testBit c := by
  intro c hc
  unfold l2f2Bt
  rw [l2f2U_mod nv W hv _ (by omega), show W-(W-1-c) = c+1 by omega]
  obtain ⟨b1,-,-⟩ := l2g_bit_step nv c
  have h : nv.testBit c = decide (nv / 2^c % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  rw [h]
  have h2 : nv / 2^c % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases h3 : nv % 2^(c+1) < 2^c
  · have := b1.mp h3; simp [h3, this]
  · have : ¬ nv / 2^c % 2 = 0 := fun h4 => h3 (b1.mpr h4)
    simp [h3]; omega

theorem l2f2U_le (nv W : ℕ) : ∀ j, l2f2U nv W j ≤ nv := by
  intro j
  induction j with
  | zero => simp [l2f2U]
  | succ j ih =>
    simp only [l2f2U]
    split_ifs
    · exact ih
    · exact (Nat.sub_le _ _).trans ih

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the compaction procedure `cmp`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem l2f2_gwr_snoc {μ μ2 μ3 : ℕ → ℤ} {r r2 : Set ℤ} {p m : ℕ} {f : ℕ → ℤ}
    (h : GWr μ μ2 r r2 p m f) (hb : μ3 (p+m) = f m) (ho : ∀ z, z ≠ p+m → μ3 z = μ2 z) :
    GWr μ μ3 r (insert ((p+m : ℕ) : ℤ) r2) p (m+1) f := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨fun t ht => ?_,fun z hz => ?_,h3.trans (Set.subset_insert _ _),fun t ht => ?_⟩
  · by_cases htm : t = m
    · subst htm; exact hb
    · rw [ho _ (by omega)]; exact h1 t (by omega)
  · rw [ho z (by omega)]; exact h2 z (by omega)
  · by_cases htm : t = m
    · subst htm; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (h4 t (by omega))

theorem l2f2_gwr_upd {μ μ2 μ3 : ℕ → ℤ} {r r2 : Set ℤ} {p W : ℕ} {S : ℕ → ℕ} {t0 z : ℕ}
    (h : GWr μ μ2 r r2 p W (fun t => ((S t : ℕ) : ℤ))) (ht0 : t0 < W) (hb : μ3 (p+t0) = (z : ℤ))
    (ho : ∀ y, y ≠ p+t0 → μ3 y = μ2 y) :
    GWr μ μ3 r (insert ((p+t0 : ℕ) : ℤ) r2) p W (fun t => (((if t = t0 then z else S t : ℕ) : ℕ) : ℤ)) := by
  obtain ⟨h1,h2,h3,h4⟩ := h
  refine ⟨fun t ht => ?_,fun y hy => ?_,h3.trans (Set.subset_insert _ _),fun t ht => ?_⟩
  · by_cases htm : t = t0
    · subst htm; simpa using hb
    · simp only [if_neg htm]; rw [ho _ (by omega)]; exact h1 t ht
  · rw [ho y (by omega)]; exact h2 y hy
  · exact Set.mem_insert_of_mem _ (h4 t ht)

/-- The invariant of the scan loop. -/
def L2f2CmpI (μ : ℕ → ℤ) (r : Set ℤ) (nv pw dst W M j : ℕ) (σ : State) (r' : Set ℤ) : Prop :=
  σ.loc 0 = ((l2f2U nv W j : ℕ) : ℤ) ∧ σ.loc 1 = pw ∧ σ.loc 2 = dst ∧ σ.loc 3 = W ∧ σ.loc 4 = M ∧
  ∃ (a s : ℕ) (S : ℕ → ℕ), σ.loc 5 = a ∧ σ.loc 6 = s ∧ L2f2I (l2f2Bt nv W) W M j a s S ∧
    GWr μ σ.mem r r' dst W (fun t => ((S t : ℕ) : ℤ))

theorem l2f2Cmp_fin {μ : ℕ → ℤ} {r : Set ℤ} {nv pw dst W M j : ℕ} {σf : State} {rf : Set ℤ}
    {S' : ℕ → ℕ} {a s : ℕ} (hf0 : σf.loc 0 = ((l2f2U nv W (j+1) : ℕ) : ℤ))
    (hf1 : σf.loc 1 = pw) (hf2 : σf.loc 2 = dst) (hf3 : σf.loc 3 = W) (hf4 : σf.loc 4 = M)
    (hf5 : σf.loc 5 = a) (hf6 : σf.loc 6 = s) (hf7 : σf.loc 7 = j)
    (hI : L2f2I (l2f2Bt nv W) W M (j+1) a s S') (hG : GWr μ σf.mem r rf dst W (fun t => ((S' t : ℕ) : ℤ))) :
    σf.loc 7 = j ∧ L2f2CmpI μ r nv pw dst W M (j+1) { σf with loc := Function.update σf.loc 7 ((j : ℤ)+1) } rf := by
  refine ⟨hf7, ?_, ?_, ?_, ?_, ?_, a, s, S', ?_, ?_, hI, hG⟩ <;>
    simp [Function.update_apply, hf0, hf1, hf2, hf3, hf4, hf5, hf6]

theorem l2f2Cmp_imeets {lim : Limits} {P : Program} {d p : ℕ} (hP : P[p]? = some l2f2CmpBody)
    {μ : ℕ → ℤ} {r : Set ℤ} {nv pw dst W M : ℕ} (hM : M ≤ W)
    (hpw : GRd μ r pw (W+1) (fun t => ((2^t : ℕ) : ℤ))) (hdst : dst+W ≤ lim.space)
    (hdis : dst+W ≤ pw ∨ pw+(W+1) ≤ dst) (hpwS : pw+W < lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(nv : ℤ),(pw : ℤ),(dst : ℤ),(W : ℤ),(M : ℤ)] μ r (120*W+60)
      fun _ μ' r' => ∃ S : ℕ → ℕ, GWr μ μ' r r' dst W (fun t => ((S t : ℕ) : ℤ)) ∧ (∀ t < W, S t < W) ∧
        (nv < 2^W → (l2wf2Ones nv W).length = M →
          (∀ t < M, S t = (l2wf2Ones nv W).getD t 0) ∧
          ∀ t, M+t < W → S (M+t) = (l2wf2Zeros nv W).getD t 0) := by
  refine IMeets.of_body hP ?_
  unfold l2f2CmpBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hWn : ∀ z : ℕ, z ≤ 2^(W+1) → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hw
  have hW2 : W < 2^(W+1) := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  set σ0 : State := ⟨frame [(nv : ℤ),(pw : ℤ),(dst : ℤ),(W : ℤ),(M : ℤ)],μ⟩ with hσ0
  have f0 : σ0.loc 0 = nv := by simp [hσ0,frame]
  have f1 : σ0.loc 1 = pw := by simp [hσ0,frame]
  have f2 : σ0.loc 2 = dst := by simp [hσ0,frame]
  have f3 : σ0.loc 3 = W := by simp [hσ0,frame]
  have f4 : σ0.loc 4 = M := by simp [hσ0,frame]
  -- phase 1: zero fill
  refine IEnds.l2vsSeq (T₁ := 20*W+6) (Q₁ := fun σ' r' => σ'.loc 0 = nv ∧ σ'.loc 1 = pw ∧ σ'.loc 2 = dst ∧
      σ'.loc 3 = W ∧ σ'.loc 4 = M ∧ GWr μ σ'.mem r r' dst W (fun _ => 0)) ?_ ?_ (by omega)
  · refine IEnds.forVar (I := fun j σ' r' => σ'.loc 0 = nv ∧ σ'.loc 1 = pw ∧ σ'.loc 2 = dst ∧ σ'.loc 3 = W ∧
        σ'.loc 4 = M ∧ GWr μ σ'.mem r r' dst j (fun _ => 0)) W (fun _ => 12) ?_ ?_ ?_ ?_ ?_ ?_
    · refine ⟨by simpa using f0,by simpa using f1,by simpa using f2,by simpa using f3,by simpa using f4,
        fun t ht => absurd ht (by omega),fun z _ => rfl,subset_rfl,fun t ht => absurd ht (by omega)⟩
    · rintro j σ2 r2 hj h7 ⟨i0,i1,i2,i3,i4,i5⟩
      refine IEnds.l2vsStoreL (b := dst+j) (ESR.addN (ESR.var i2) (ESR.var h7) (hW _ (by omega)))
        (ESR.const (n := 0) (by omega)) (by omega) (by simp only [Expr.cost]; omega) ?_
      intro σ3 hl3 hm3 ho3
      refine ⟨by rw [hl3]; exact h7,by rw [hl3]; exact i0,by rw [hl3]; exact i1,by rw [hl3]; exact i2,
        by rw [hl3]; exact i3,by rw [hl3]; exact i4,?_⟩
      exact l2f2_gwr_snoc (m := j) i5 (by simpa using hm3) (fun z hz => ho3 z hz)
    · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,i5⟩
      exact ⟨i0,i1,i2,i3,i4,i5⟩
    · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,i4,i5⟩
      exact ⟨trivial,by simpa using i3,trivial⟩
    · exact hW _ (by omega)
    · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
  rintro σ1 r1 ⟨g0,g1,g2,g3,g4,hz⟩
  refine IEnds.setG (x := 5) (z := 0) (ESR.const (n := 0) (by omega)) (by simp only [Expr.cost]; omega)
    fun σ2 h5 hl2 hm2 => ?_
  have j0 : σ2.loc 0 = nv := by rw [hl2 0 (by omega)]; exact g0
  have j1 : σ2.loc 1 = pw := by rw [hl2 1 (by omega)]; exact g1
  have j2 : σ2.loc 2 = dst := by rw [hl2 2 (by omega)]; exact g2
  have j3 : σ2.loc 3 = W := by rw [hl2 3 (by omega)]; exact g3
  have j4 : σ2.loc 4 = M := by rw [hl2 4 (by omega)]; exact g4
  refine IEnds.setG (x := 6) (z := M) (ESR.var j4) (by simp only [Expr.cost]; omega) fun σ3 h6 hl3 hm3 => ?_
  have k0 : σ3.loc 0 = nv := by rw [hl3 0 (by omega)]; exact j0
  have k1 : σ3.loc 1 = pw := by rw [hl3 1 (by omega)]; exact j1
  have k2 : σ3.loc 2 = dst := by rw [hl3 2 (by omega)]; exact j2
  have k3 : σ3.loc 3 = W := by rw [hl3 3 (by omega)]; exact j3
  have k4 : σ3.loc 4 = M := by rw [hl3 4 (by omega)]; exact j4
  have k5 : σ3.loc 5 = 0 := by rw [hl3 5 (by omega)]; exact h5
  have hm : σ3.mem = σ1.mem := by rw [hm3, hm2]
  have hz3 : GWr μ σ3.mem r r1 dst W (fun _ => 0) := by rw [hm]; exact hz
  have hpwW : GRd σ3.mem r1 pw (W+1) (fun t => ((2^t : ℕ) : ℤ)) := by
    rw [hm]; exact GRd.of_wr hpw hz hdis.symm
  refine IEnds.l2vsSeq (T₁ := 90*W+30) (Q₁ := fun σ' r' => ∃ S : ℕ → ℕ,
      GWr μ σ'.mem r r' dst W (fun t => ((S t : ℕ) : ℤ)) ∧ (∀ t < W, S t < W) ∧
        (nv < 2^W → (l2wf2Ones nv W).length = M →
          (∀ t < M, S t = (l2wf2Ones nv W).getD t 0) ∧
          ∀ t, M+t < W → S (M+t) = (l2wf2Zeros nv W).getD t 0)) ?_ ?_ (by simp only [Expr.cost]; omega)
  · have hpwl : σ3.mem (pw+W) = ((2^W : ℕ) : ℤ) ∧ ((pw+W : ℕ) : ℤ) ∈ r1 := hpwW W (by omega)
    refine IEnds.l2vsIteLt (ESR.var k0) (ESR.load (ESR.addN (ESR.var k1) (ESR.var k3) (hW _ (by omega)))
      hpwS hpwl.1 (by simpa using hpwl.2)) (fun hlt => ?_) (fun hge => ?_) (by simp only [Expr.cost]; omega)
    · have hnv : nv < 2^W := by exact_mod_cast hlt
      have hUle : ∀ j, ((l2f2U nv W j : ℕ) : ℤ) ≤ lim.word := fun j =>
        le_trans (by exact_mod_cast (l2f2U_le nv W j).trans (le_of_lt (lt_of_lt_of_le hnv
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ W))))) hw
      refine IEnds.forVar (I := fun j σ' r' => L2f2CmpI μ r nv pw dst W M j σ' r') W (fun _ => 60)
        ?_ ?_ ?_ ?_ ?_ ?_
      · refine ⟨by simpa [l2f2U, Function.update_apply] using k0, by simpa [Function.update_apply] using k1,
          by simpa [Function.update_apply] using k2, by simpa [Function.update_apply] using k3,
          by simpa [Function.update_apply] using k4, 0, M, fun _ => 0,
          by simpa [Function.update_apply] using k5, by simpa [Function.update_apply] using h6,
          l2f2I_init _ W M hM, by simpa using hz3⟩
      · rintro j σ2 r2 hj h7 ⟨i0,i1,i2,i3,i4,a,s,S,i5,i6,hI,hG⟩
        obtain ⟨ii,hii⟩ : ∃ ii, ii = W-j-1 := ⟨_,rfl⟩
        have hii' : W-1-j = ii := by omega
        have hnj : W-j = ii+1 := by omega
        refine IEnds.setG (x := 8) (z := (ii : ℤ)) ?_ (by simp only [Expr.cost]; omega) fun σ4 h8 hl4 hm4 => ?_
        · rw [hii]
          exact ESR.subN (ESR.subN (ESR.var i3) (ESR.var h7) (by omega) (hW _ (by omega)))
            (ESR.const (n := 1) (hWn 1 Nat.one_le_two_pow)) (by omega) (hW _ (by omega))
        have m0 : σ4.loc 0 = ((l2f2U nv W j : ℕ) : ℤ) := by rw [hl4 0 (by omega)]; exact i0
        have m1 : σ4.loc 1 = pw := by rw [hl4 1 (by omega)]; exact i1
        have m2 : σ4.loc 2 = dst := by rw [hl4 2 (by omega)]; exact i2
        have m3 : σ4.loc 3 = W := by rw [hl4 3 (by omega)]; exact i3
        have m4 : σ4.loc 4 = M := by rw [hl4 4 (by omega)]; exact i4
        have m5 : σ4.loc 5 = a := by rw [hl4 5 (by omega)]; exact i5
        have m6 : σ4.loc 6 = s := by rw [hl4 6 (by omega)]; exact i6
        have m7 : σ4.loc 7 = j := by rw [hl4 7 (by omega)]; exact h7
        have hm4' : σ4.mem = σ2.mem := hm4
        have hpw2 := GRd.of_wr hpw hG hdis.symm
        have hp8 := hpw2 ii (by omega)
        refine IEnds.setG (x := 9) (z := ((2^ii : ℕ) : ℤ))
          (ESR.load (ESR.addN (ESR.var m1) (ESR.var h8) (hW _ (by omega))) (by omega)
            (by rw [hm4']; exact hp8.1) (by simpa using hp8.2)) (by simp only [Expr.cost]; omega)
          fun σ5 h9 hl5 hm5 => ?_
        have n0 : σ5.loc 0 = ((l2f2U nv W j : ℕ) : ℤ) := by rw [hl5 0 (by omega)]; exact m0
        have n1 : σ5.loc 1 = pw := by rw [hl5 1 (by omega)]; exact m1
        have n2 : σ5.loc 2 = dst := by rw [hl5 2 (by omega)]; exact m2
        have n3 : σ5.loc 3 = W := by rw [hl5 3 (by omega)]; exact m3
        have n4 : σ5.loc 4 = M := by rw [hl5 4 (by omega)]; exact m4
        have n5 : σ5.loc 5 = a := by rw [hl5 5 (by omega)]; exact m5
        have n6 : σ5.loc 6 = s := by rw [hl5 6 (by omega)]; exact m6
        have n7 : σ5.loc 7 = j := by rw [hl5 7 (by omega)]; exact m7
        have n8 : σ5.loc 8 = ii := by rw [hl5 8 (by omega)]; exact h8
        have hm5' : σ5.mem = σ2.mem := hm5.trans hm4'
        refine IEnds.l2vsIteLt (ESR.var n0) (ESR.var h9) (fun hlt => ?_) (fun hge => ?_)
          (by simp only [Expr.cost]; omega)
        · have hlt' : l2f2U nv W j < 2^ii := by exact_mod_cast hlt
          have hb : l2f2Bt nv W ii = false := by
            unfold l2f2Bt; rw [show W-1-ii = j by omega]; simp [hlt']
          have hU1 : l2f2U nv W (j+1) = l2f2U nv W j := by simp [l2f2U, hii', hlt']
          refine IEnds.l2vsIteLt (ESR.var n6) (ESR.var n3) (fun hs => ?_) (fun hs => ?_)
            (by simp only [Expr.cost]; omega)
          · have hs' : s < W := by exact_mod_cast hs
            refine IEnds.storeG (b := dst+s) (ESR.addN (ESR.var n2) (ESR.var n6) (hW _ (by omega)))
              (ESR.var n8) (by omega) (by simp only [Expr.cost]; omega) fun σ6 hl6 hm6 ho6 => ?_
            refine IEnds.l2vsSetL (x := 6) (z := ((s+1 : ℕ) : ℤ))
              (ESR.addN (za := s) (zb := 1) (ESR.var (by rw [hl6]; exact n6))
                (ESR.const (n := 1) (hWn 1 Nat.one_le_two_pow)) (hW _ (by omega)))
              (by simp only [Expr.cost]; omega) fun σ7 h6' hl7 hm7 => ?_
            refine l2f2Cmp_fin (S' := fun t => if t = s then ii else S t) (a := a) (s := s+1)
              (by rw [hl7 0 (by omega), hl6, n0, hU1]) (by rw [hl7 1 (by omega), hl6]; exact n1)
              (by rw [hl7 2 (by omega), hl6]; exact n2) (by rw [hl7 3 (by omega), hl6]; exact n3)
              (by rw [hl7 4 (by omega), hl6]; exact n4) (by rw [hl7 5 (by omega), hl6]; exact n5)
              h6' (by rw [hl7 7 (by omega), hl6]; exact n7) (l2f2I_0w hM hj hI (by omega) (by rw [hii']; exact hb) hs') ?_
            exact l2f2_gwr_upd hG hs' (by rw [hm7]; exact hm6) (fun y hy => by rw [hm7, ho6 y hy, hm5'])
          · have hs' : ¬ s < W := by intro h; apply hs; exact_mod_cast h
            refine IEnds.skip (l2f2Cmp_fin (S' := S) (a := a) (s := s) (by rw [n0, hU1]) n1 n2 n3 n4 n5 n6 n7
              (l2f2I_0n hM hj hI (by rw [hii']; exact hb) hs') (by rw [hm5']; exact hG))
        · have hge' : 2^ii ≤ l2f2U nv W j := by
            have : ¬ ((l2f2U nv W j : ℕ) : ℤ) < ((2^ii : ℕ) : ℤ) := hge
            omega
          have hb : l2f2Bt nv W ii = true := by
            unfold l2f2Bt; rw [show W-1-ii = j by omega]; simp; omega
          have hU1 : l2f2U nv W (j+1) = l2f2U nv W j - 2^ii := by
            simp [l2f2U, hii', show ¬ l2f2U nv W j < 2^ii by omega]
          refine IEnds.setG (x := 0) (z := ((l2f2U nv W j - 2^ii : ℕ) : ℤ))
            (ESR.subN (ESR.var n0) (ESR.var h9) hge' (hUle j)) (by simp only [Expr.cost]; omega)
            fun σ6 h0' hl6 hm6 => ?_
          have p1 : σ6.loc 1 = pw := by rw [hl6 1 (by omega)]; exact n1
          have p2 : σ6.loc 2 = dst := by rw [hl6 2 (by omega)]; exact n2
          have p3 : σ6.loc 3 = W := by rw [hl6 3 (by omega)]; exact n3
          have p4 : σ6.loc 4 = M := by rw [hl6 4 (by omega)]; exact n4
          have p5 : σ6.loc 5 = a := by rw [hl6 5 (by omega)]; exact n5
          have p6 : σ6.loc 6 = s := by rw [hl6 6 (by omega)]; exact n6
          have p7 : σ6.loc 7 = j := by rw [hl6 7 (by omega)]; exact n7
          have p8 : σ6.loc 8 = ii := by rw [hl6 8 (by omega)]; exact n8
          have hm6' : σ6.mem = σ2.mem := hm6.trans hm5'
          refine IEnds.l2vsIteLt (ESR.var p5) (ESR.var p4) (fun ha => ?_) (fun ha => ?_)
            (by simp only [Expr.cost]; omega)
          · have ha' : a < M := by exact_mod_cast ha
            refine IEnds.storeG (b := dst+a) (ESR.addN (ESR.var p2) (ESR.var p5) (hW _ (by omega)))
              (ESR.var p8) (by omega) (by simp only [Expr.cost]; omega) fun σ7 hl7 hm7 ho7 => ?_
            refine IEnds.l2vsSetL (x := 5) (z := ((a+1 : ℕ) : ℤ))
              (ESR.addN (za := a) (zb := 1) (ESR.var (by rw [hl7]; exact p5))
                (ESR.const (n := 1) (hWn 1 Nat.one_le_two_pow)) (hW _ (by omega)))
              (by simp only [Expr.cost]; omega) fun σ8 h5' hl8 hm8 => ?_
            refine l2f2Cmp_fin (S' := fun t => if t = a then ii else S t) (a := a+1) (s := s)
              (by rw [hl8 0 (by omega), hl7, h0', hU1]) (by rw [hl8 1 (by omega), hl7]; exact p1)
              (by rw [hl8 2 (by omega), hl7]; exact p2) (by rw [hl8 3 (by omega), hl7]; exact p3)
              (by rw [hl8 4 (by omega), hl7]; exact p4) h5'
              (by rw [hl8 6 (by omega), hl7]; exact p6) (by rw [hl8 7 (by omega), hl7]; exact p7)
              (l2f2I_1w hM hj hI (by omega) (by rw [hii']; exact hb) ha') ?_
            exact l2f2_gwr_upd hG (by omega) (by rw [hm8]; exact hm7)
              (fun y hy => by rw [hm8, ho7 y hy, hm6'])
          · have ha' : ¬ a < M := by intro h; apply ha; exact_mod_cast h
            refine IEnds.skip (l2f2Cmp_fin (S' := S) (a := a) (s := s) (by rw [h0', hU1]) p1 p2 p3 p4 p5 p6 p7
              (l2f2I_1n hM hj hI (by rw [hii']; exact hb) ha') (by rw [hm6']; exact hG))
      · rintro σ' r' hl ⟨i0,i1,i2,i3,i4,a,s,S,i5,i6,hI,hG⟩
        refine ⟨S, hG, hI.2.2.1, fun hv hlen => ?_⟩
        have hbt := l2f2Bt_eq nv W hv
        have := l2f2I_final hI (by rw [l2f2P1_nv nv W _ hbt]; exact hlen) hM
        rw [l2f2P1_nv nv W _ hbt, l2f2P0_nv nv W _ hbt] at this
        exact ⟨this.2.1, this.2.2⟩
      · rintro j σ' r' hj hl ⟨i0,i1,i2,i3,i4,a,s,S,i5,i6,hI,hG⟩
        exact ⟨trivial,by simpa using i3,trivial⟩
      · exact hW _ (by omega)
      · simp only [Expr.cost, Finset.sum_const, Finset.card_range, smul_eq_mul]; omega
    · refine IEnds.skip ⟨fun _ => 0, ?_, fun t ht => by show 0 < W; omega, fun h => absurd h (by
        have : ¬ nv < 2^W := by
          intro hh; apply hge; exact_mod_cast hh
        exact this)⟩
      simpa using hz3
  · rintro σ' r' hq
    refine IEnds.l2vsSetL (x := 0) (z := 0) (ESR.const (n := 0) (by omega)) (by simp only [Expr.cost]; omega) ?_
    intro σ'' h0 hl hm'
    obtain ⟨S, hS1, hS2, hS3⟩ := hq
    exact ⟨S, by rw [hm']; exact hS1, hS2, hS3⟩

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the memory facts left by `main`, and the explicit-state store rules
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The compaction table of a mask at `pn`. -/
def L2f2Tab (μ' : ℕ → ℤ) (r' : Set ℤ) (pn W M mN : ℕ) : Prop :=
  ∃ S : ℕ → ℕ, (∀ p < W, μ' (pn+p) = ((S p : ℕ) : ℤ) ∧ ((pn+p : ℕ) : ℤ) ∈ r') ∧ (∀ p < W, S p < W) ∧
    (mN < 2^W → (l2wf2Ones mN W).length = M →
      (∀ p < M, S p = (l2wf2Ones mN W).getD p 0) ∧
      ∀ p, M+p < W → S (M+p) = (l2wf2Zeros mN W).getD p 0)

/-- What `main` leaves behind. -/
def L2f2Post (μ μ' : ℕ → ℤ) (r r' : Set ℤ) (g M W rc mN mO sL sR : ℕ) (mask cN cO : ℕ → ℕ) : Prop :=
  (∀ z, (z < g ∨ g+6+(W+1)+W+W+2*M+rc*(W+2) ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧
  (μ' g = ((g+6 : ℕ) : ℤ) ∧ ((g : ℕ) : ℤ) ∈ r') ∧
  (μ' (g+1) = ((g+6+(W+1) : ℕ) : ℤ) ∧ ((g+1 : ℕ) : ℤ) ∈ r') ∧
  (μ' (g+2) = ((g+6+(W+1)+W : ℕ) : ℤ) ∧ ((g+2 : ℕ) : ℤ) ∈ r') ∧
  (μ' (g+3) = ((g+6+(W+1)+W+W : ℕ) : ℤ) ∧ ((g+3 : ℕ) : ℤ) ∈ r') ∧
  (μ' (g+4) = ((g+6+(W+1)+W+W+2*M : ℕ) : ℤ) ∧ ((g+4 : ℕ) : ℤ) ∈ r') ∧
  (μ' (g+5) = (rc : ℤ) ∧ ((g+5 : ℕ) : ℤ) ∈ r') ∧
  (∀ t ≤ W, μ' (g+6+t) = ((2^t : ℕ) : ℤ) ∧ ((g+6+t : ℕ) : ℤ) ∈ r') ∧
  L2f2Tab μ' r' (g+6+(W+1)) W M mN ∧ L2f2Tab μ' r' (g+6+(W+1)+W) W M mO ∧
  (∀ q < M, μ' (g+6+(W+1)+W+W+q) = ((l2gBit sL q : ℕ) : ℤ) ∧ ((g+6+(W+1)+W+W+q : ℕ) : ℤ) ∈ r') ∧
  (∀ q < M, μ' (g+6+(W+1)+W+W+M+q) = ((l2gBit sR q : ℕ) : ℤ) ∧ ((g+6+(W+1)+W+W+M+q : ℕ) : ℤ) ∈ r') ∧
  (∀ q < rc, (∀ t < W, μ' (g+6+(W+1)+W+W+2*M+q*(W+2)+t) = ((l2gBit (mask q) t : ℕ) : ℤ) ∧
        ((g+6+(W+1)+W+W+2*M+q*(W+2)+t : ℕ) : ℤ) ∈ r') ∧
      (μ' (g+6+(W+1)+W+W+2*M+q*(W+2)+W) = ((cN q : ℕ) : ℤ) ∧
        ((g+6+(W+1)+W+W+2*M+q*(W+2)+W : ℕ) : ℤ) ∈ r') ∧
      (μ' (g+6+(W+1)+W+W+2*M+q*(W+2)+W+1) = ((cO q : ℕ) : ℤ) ∧
        ((g+6+(W+1)+W+W+2*M+q*(W+2)+W+1 : ℕ) : ℤ) ∈ r'))

theorem l2f2_state_ext {σ' σ : State} {b : ℕ} {z : ℤ} (hl : σ'.loc = σ.loc) (hm : σ'.mem b = z)
    (ho : ∀ y, y ≠ b → σ'.mem y = σ.mem y) : σ' = ⟨σ.loc, Function.update σ.mem b z⟩ := by
  cases σ' with
  | mk l m =>
    simp only at hl hm ho
    subst hl
    congr 1
    funext y
    by_cases hy : y = b
    · subst hy; simpa using hm
    · rw [Function.update_of_ne hy]; exact ho y hy

theorem IEnds.l2f2StoreS {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr}
    {s : Stmt} {Q : State → Set ℤ → Prop} {b : ℕ} {z : ℤ} (ha : ESR lim σ r a (b : ℤ)) (he : ESR lim σ r e z)
    (hb : b < lim.space) (hT : a.cost+e.cost+1 ≤ T)
    (h : IEnds lim P d s ⟨σ.loc, Function.update σ.mem b z⟩ (insert (b : ℤ) r) (T-(a.cost+e.cost+1)) Q) :
    IEnds lim P d (.store a e ;; s) σ r T Q :=
  IEnds.storeG ha he hb hT fun σ' hl hm ho => by rw [l2f2_state_ext hl hm ho]; exact h


end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: assembling the memory facts after the header stores
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The memory after the six header stores. -/
def l2f2Hdr (m : ℕ → ℤ) (g : ℕ) (a b c d e f : ℤ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update m (g+0) a) (g+1) b) (g+2) c) (g+3) d) (g+4) e) (g+5) f

/-- The live set after the six header stores. -/
def l2f2HdrR (r : Set ℤ) (g : ℕ) : Set ℤ :=
  insert ((g+5 : ℕ) : ℤ) (insert ((g+4 : ℕ) : ℤ) (insert ((g+3 : ℕ) : ℤ) (insert ((g+2 : ℕ) : ℤ)
    (insert ((g+1 : ℕ) : ℤ) (insert ((g+0 : ℕ) : ℤ) r)))))

theorem l2f2Hdr_out (m : ℕ → ℤ) (g : ℕ) (a b c d e f : ℤ) (z : ℕ) (hz : z < g ∨ g+6 ≤ z) :
    l2f2Hdr m g a b c d e f z = m z := by
  unfold l2f2Hdr
  simp only [Function.update_apply]
  rcases hz with h | h
  all_goals
    repeat rw [if_neg (by omega)]

theorem l2f2Hdr_cell (m : ℕ → ℤ) (g : ℕ) (a b c d e f : ℤ) :
    l2f2Hdr m g a b c d e f g = a ∧ l2f2Hdr m g a b c d e f (g+1) = b ∧ l2f2Hdr m g a b c d e f (g+2) = c ∧
    l2f2Hdr m g a b c d e f (g+3) = d ∧ l2f2Hdr m g a b c d e f (g+4) = e ∧ l2f2Hdr m g a b c d e f (g+5) = f := by
  unfold l2f2Hdr
  simp only [Function.update_apply]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> simp

theorem l2f2HdrR_mono (r : Set ℤ) (g : ℕ) : r ⊆ l2f2HdrR r g := fun x hx => by
  unfold l2f2HdrR; simp [hx]

theorem l2f2HdrR_cell (r : Set ℤ) (g t : ℕ) (ht : t < 6) : ((g+t : ℕ) : ℤ) ∈ l2f2HdrR r g := by
  unfold l2f2HdrR
  interval_cases t <;> simp

theorem l2f2_post_of {μ μ6 : ℕ → ℤ} {r r6 : Set ℤ} {g M W rc pn po sv rg mN mO sL sR : ℕ}
    {mask cN cO SN SO : ℕ → ℕ}
    (hpn : pn = g+6+(W+1)) (hpo : po = pn+W) (hsv : sv = po+W) (hrg : rg = sv+2*M)
    (hb6 : ∀ z, (z < g ∨ g+6+(W+1)+W+W+2*M+rc*(W+2) ≤ z) → μ6 z = μ z) (hs6 : r ⊆ r6)
    (hpw6 : GRd μ6 r6 (g+6) (W+1) (fun t => ((2^t : ℕ) : ℤ)))
    (hSN6 : GRd μ6 r6 pn W (fun t => ((SN t : ℕ) : ℤ))) (hSNr : ∀ t < W, SN t < W)
    (hSNe : mN < 2^W → (l2wf2Ones mN W).length = M →
      (∀ t < M, SN t = (l2wf2Ones mN W).getD t 0) ∧
      ∀ t, M+t < W → SN (M+t) = (l2wf2Zeros mN W).getD t 0)
    (hSO6 : GRd μ6 r6 po W (fun t => ((SO t : ℕ) : ℤ))) (hSOr : ∀ t < W, SO t < W)
    (hSOe : mO < 2^W → (l2wf2Ones mO W).length = M →
      (∀ t < M, SO t = (l2wf2Ones mO W).getD t 0) ∧
      ∀ t, M+t < W → SO (M+t) = (l2wf2Zeros mO W).getD t 0)
    (hSL6 : GRd μ6 r6 sv M (fun t => ((l2gBit sL t : ℕ) : ℤ)))
    (hSR6 : GRd μ6 r6 (sv+M) M (fun t => ((l2gBit sR t : ℕ) : ℤ)))
    (hrows : ∀ q < rc, (∀ t < W, μ6 (rg+q*(W+2)+t) = ((l2gBit (mask q) t : ℕ) : ℤ) ∧
        ((rg+q*(W+2)+t : ℕ) : ℤ) ∈ r6) ∧
      (μ6 (rg+q*(W+2)+W) = ((cN q : ℕ) : ℤ) ∧ ((rg+q*(W+2)+W : ℕ) : ℤ) ∈ r6) ∧
      (μ6 (rg+q*(W+2)+W+1) = ((cO q : ℕ) : ℤ) ∧ ((rg+q*(W+2)+W+1 : ℕ) : ℤ) ∈ r6)) :
    L2f2Post μ (l2f2Hdr μ6 g ((g+6 : ℕ) : ℤ) (pn : ℤ) (po : ℤ) (sv : ℤ) (rg : ℤ) (rc : ℤ)) r
      (l2f2HdrR r6 g) g M W rc mN mO sL sR mask cN cO := by
  have hm := l2f2HdrR_mono r6 g
  have hc := l2f2Hdr_cell μ6 g ((g+6 : ℕ) : ℤ) (pn : ℤ) (po : ℤ) (sv : ℤ) (rg : ℤ) (rc : ℤ)
  have hout := l2f2Hdr_out μ6 g ((g+6 : ℕ) : ℤ) (pn : ℤ) (po : ℤ) (sv : ℤ) (rg : ℤ) (rc : ℤ)
  obtain ⟨c0,c1,c2,c3,c4,c5⟩ := hc
  subst hrg hsv hpo hpn
  refine ⟨fun z hz => ?_, hs6.trans hm, ⟨c0, by simpa using l2f2HdrR_cell r6 g 0 (by norm_num)⟩,
    ⟨c1, l2f2HdrR_cell r6 g 1 (by norm_num)⟩, ⟨c2, l2f2HdrR_cell r6 g 2 (by norm_num)⟩,
    ⟨c3, l2f2HdrR_cell r6 g 3 (by norm_num)⟩, ⟨c4, l2f2HdrR_cell r6 g 4 (by norm_num)⟩,
    ⟨c5, l2f2HdrR_cell r6 g 5 (by norm_num)⟩, fun t ht => ?_, ⟨SN, fun p hp => ?_, hSNr, hSNe⟩,
    ⟨SO, fun p hp => ?_, hSOr, hSOe⟩, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rw [hout z (by omega)]; exact hb6 z hz
  · have := hpw6 t (by omega)
    exact ⟨by rw [hout _ (by omega)]; exact this.1, hm this.2⟩
  · have := hSN6 p hp
    exact ⟨by rw [hout _ (by omega)]; exact this.1, hm this.2⟩
  · have := hSO6 p hp
    exact ⟨by rw [hout _ (by omega)]; exact this.1, hm this.2⟩
  · have := hSL6 q hq
    exact ⟨by rw [hout _ (by omega)]; exact this.1, hm this.2⟩
  · have := hSR6 q hq
    refine ⟨by rw [show g+6+(W+1)+W+W+M+q = g+6+(W+1)+W+W+M+q from rfl, hout _ (by omega)]; exact this.1, hm this.2⟩
  · obtain ⟨a1,a2,a3⟩ := hrows q hq
    refine ⟨fun t ht => ?_,⟨?_,?_⟩,⟨?_,?_⟩⟩
    · have := a1 t ht
      exact ⟨by rw [hout _ (by omega)]; exact this.1, hm this.2⟩
    · rw [hout _ (by omega)]; exact a2.1
    · exact hm a2.2
    · rw [hout _ (by omega)]; exact a3.1
    · exact hm a3.2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the main procedure
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

/-- The time of `main`. -/
def l2f2MainTime (W rc : ℕ) : ℕ := rc*(32*W+100)+400*W+1000

macro "l2f2tm" : tactic => `(tactic| (simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,l2f2MainTime]; omega))

/-- The side selection of `main`. -/
theorem IEnds.l2f2Sel {lim : Limits} {P : Program} {d : ℕ} {σ : State} {r : Set ℤ} {T : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} {w : ℤ} {mL mR mN mO cn co : ℕ}
    (h3 : σ.loc 3 = w) (h6 : σ.loc 6 = mL) (h7 : σ.loc 7 = mR)
    (hsel : (w = 1 ∧ mN = mR ∧ mO = mL ∧ cn = 2 ∧ co = 1) ∨ (w ≠ 1 ∧ mN = mL ∧ mO = mR ∧ cn = 1 ∧ co = 2))
    (hk : (2 : ℤ) ≤ lim.word) (hT : 40 ≤ T)
    (h : IEnds lim P d s ⟨Function.update (Function.update (Function.update (Function.update σ.loc 21 mN) 22 mO)
      23 cn) 24 co,σ.mem⟩ r (T-40) Q) :
    IEnds lim P d (.ite (v 3 =' k 1)
      (.set 21 (v 7) ;; .set 22 (v 6) ;; .set 23 (k 2) ;; .set 24 (k 1))
      (.set 21 (v 6) ;; .set 22 (v 7) ;; .set 23 (k 1) ;; .set 24 (k 2)) ;; s) σ r T Q := by
  have hk1 : (1 : ℤ) ≤ lim.word := by linarith
  have hk2 : ((2 : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast hk
  have hk1' : ((1 : ℕ) : ℤ) ≤ lim.word := by exact_mod_cast hk1
  refine IEnds.l2vsSeq (T₁ := 40) (Q₁ := fun σ' r' => σ' = ⟨Function.update (Function.update (Function.update
    (Function.update σ.loc 21 mN) 22 mO) 23 cn) 24 co,σ.mem⟩ ∧ r' = r) ?_ ?_ hT
  · refine IEnds.l2vsIteEq (ESR.var h3) (ESR.const (n := 1) hk1') (fun heq => ?_) (fun hne => ?_)
      (by l2f2tm)
    · have heq' : w = 1 := by simpa using heq
      rcases hsel with ⟨_,e1,e2,e3,e4⟩ | ⟨hne,_⟩
      · subst e1 e2 e3 e4
        refine IEnds.l2gSetS (z := (mN : ℤ)) (ESR.var h7) (by l2f2tm) ?_
        refine IEnds.l2gSetS (z := (mO : ℤ)) (ESR.var (by simpa [Function.update_apply] using h6))
          (by l2f2tm) ?_
        refine IEnds.l2gSetS (z := ((2 : ℕ) : ℤ)) (ESR.const (n := 2) hk2) (by l2f2tm) ?_
        refine IEnds.l2gSetL (z := ((1 : ℕ) : ℤ)) (ESR.const (n := 1) hk1') (by l2f2tm) ?_
        exact ⟨rfl,rfl⟩
      · exact absurd heq' hne
    · have hne' : w ≠ 1 := by
        intro h1; apply hne; rw [h1]; rfl
      rcases hsel with ⟨h1,_⟩ | ⟨_,e1,e2,e3,e4⟩
      · exact absurd h1 hne'
      · subst e1 e2 e3 e4
        refine IEnds.l2gSetS (z := (mN : ℤ)) (ESR.var h6) (by l2f2tm) ?_
        refine IEnds.l2gSetS (z := (mO : ℤ)) (ESR.var (by simpa [Function.update_apply] using h7))
          (by l2f2tm) ?_
        refine IEnds.l2gSetS (z := ((1 : ℕ) : ℤ)) (ESR.const (n := 1) hk1') (by l2f2tm) ?_
        refine IEnds.l2gSetL (z := ((2 : ℕ) : ℤ)) (ESR.const (n := 2) hk2) (by l2f2tm) ?_
        exact ⟨rfl,rfl⟩
  · rintro σ' r' ⟨rfl,rfl⟩
    exact h

theorem ESR.l2f2To {lim : Limits} {σ : State} {r : Set ℤ} {e : Expr} {z z' : ℤ} (h : ESR lim σ r e z)
    (hz : z = z') : ESR lim σ r e z' := hz ▸ h

set_option maxHeartbeats 16000000 in
theorem l2f2Main_imeets {lim : Limits} {P : Program} {d p pPw pB pC pR : ℕ}
    (hP : P[p]? = some (l2f2MainBody pPw pB pC pR)) (hPw : P[pPw]? = some l2gPwBody)
    (hB : P[pB]? = some l2gBitsBody) (hC : P[pC]? = some l2f2CmpBody)
    (hR : P[pR]? = some (l2f2RowsBody pB)) (hd : d+1 < lim.depth)
    {μ : ℕ → ℤ} {r : Set ℤ} {lay M k i j mL mR g : ℕ} {w : ℤ}
    {W stop fb lp rpp rc rp sL sR mN mO cn co : ℕ} {mask cN cO : ℕ → ℕ}
    (hWdef : W = M+k)
    (hstop : μ (lay+10) = stop ∧ ((lay+10 : ℕ) : ℤ) ∈ r) (hfb : μ (stop+12) = fb ∧ ((stop+12 : ℕ) : ℤ) ∈ r)
    (hlp : μ (fb+2) = lp ∧ ((fb+2 : ℕ) : ℤ) ∈ r) (hrpp : μ (fb+3) = rpp ∧ ((fb+3 : ℕ) : ℤ) ∈ r)
    (hrc : μ (fb+4) = rc ∧ ((fb+4 : ℕ) : ℤ) ∈ r) (hrp : μ (fb+5) = rp ∧ ((fb+5 : ℕ) : ℤ) ∈ r)
    (hsL : μ (lp+i) = sL ∧ ((lp+i : ℕ) : ℤ) ∈ r) (hsR : μ (rpp+j) = sR ∧ ((rpp+j : ℕ) : ℤ) ∈ r)
    (hsL2 : sL < 2^M) (hsR2 : sR < 2^M)
    (hmask : ∀ q < rc, μ (rp+3*q) = ((mask q : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ r) (hmask2 : ∀ q, mask q < 2^W)
    (hcN : ∀ q < rc, μ (rp+3*q+cn) = ((cN q : ℕ) : ℤ) ∧ ((rp+3*q+cn : ℕ) : ℤ) ∈ r)
    (hcO : ∀ q < rc, μ (rp+3*q+co) = ((cO q : ℕ) : ℤ) ∧ ((rp+3*q+co : ℕ) : ℤ) ∈ r)
    (hsel : (w = 1 ∧ mN = mR ∧ mO = mL ∧ cn = 2 ∧ co = 1) ∨ (w ≠ 1 ∧ mN = mL ∧ mO = mR ∧ cn = 1 ∧ co = 2))
    (l1 : lay+10 < g) (l2 : stop+12 < g) (l3 : fb+5 < g) (l4 : lp+i < g) (l5 : rpp+j < g)
    (l6 : rp+3*rc+2 ≤ g)
    (hspace : g+6+(W+1)+W+W+2*M+rc*(W+2) ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hw : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word) (h16 : (16 : ℤ) ≤ lim.word) :
    IMeets lim P p d [(lay : ℤ),(M : ℤ),(k : ℤ),w,(i : ℤ),(j : ℤ),(mL : ℤ),(mR : ℤ),(g : ℤ)] μ r
      (l2f2MainTime W rc)
      fun ret μ' r' => ret = (g : ℤ) ∧ L2f2Post μ μ' r r' g M W rc mN mO sL sR mask cN cO := by
  refine IMeets.of_body hP ?_
  unfold l2f2MainBody
  have hW : ∀ z : ℕ, z ≤ lim.space → (z : ℤ) ≤ lim.word := fun z hz => le_trans (by exact_mod_cast hz) hsw
  have hk : ∀ n : ℕ, n ≤ 16 → (n : ℤ) ≤ lim.word := fun n hn => le_trans (by exact_mod_cast hn) h16
  have hd0 : d < lim.depth := by omega
  have hWg : W+1 ≤ lim.space := by omega
  have hMW : M ≤ W := by omega
  set σ0 : State := ⟨frame [(lay : ℤ),(M : ℤ),(k : ℤ),w,(i : ℤ),(j : ℤ),(mL : ℤ),(mR : ℤ),(g : ℤ)],μ⟩ with hσ0
  obtain ⟨pn,hpn⟩ : ∃ pn, pn = g+6+(W+1) := ⟨_,rfl⟩
  obtain ⟨po,hpo⟩ : ∃ po, po = pn+W := ⟨_,rfl⟩
  obtain ⟨sv,hsv⟩ : ∃ sv, sv = po+W := ⟨_,rfl⟩
  obtain ⟨rg,hrg⟩ : ∃ rg, rg = sv+2*M := ⟨_,rfl⟩
  have hmax : rg+rc*(W+2) ≤ lim.space := by omega
  refine IEnds.l2gSetS (z := (W : ℤ)) (ESR.l2f2To (ESR.addN (za := M) (zb := k) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hWdef])) (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (stop : ℤ)) (ESR.load (ESR.addN (za := lay) (zb := 10) (ESR.var (by simp [hσ0,frame]))
    (ESR.const (n := 10) (hk 10 (by omega))) (hW _ (by omega))) (by omega) hstop.1 hstop.2)
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (fb : ℤ)) (ESR.load (ESR.addN (za := stop) (zb := 12) (ESR.var (by simp [hσ0,frame]))
    (ESR.const (n := 12) (hk 12 (by omega))) (hW _ (by omega))) (by omega) hfb.1 hfb.2)
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (lp : ℤ)) (ESR.load (ESR.addN (za := fb) (zb := 2) (ESR.var (by simp [hσ0,frame]))
    (ESR.const (n := 2) (hk 2 (by omega))) (hW _ (by omega))) (by omega) hlp.1 hlp.2)
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (rpp : ℤ)) (ESR.load (ESR.addN (za := fb) (zb := 3) (ESR.var (by simp [hσ0,frame]))
    (ESR.const (n := 3) (hk 3 (by omega))) (hW _ (by omega))) (by omega) hrpp.1 hrpp.2)
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (rc : ℤ)) (ESR.load (ESR.addN (za := fb) (zb := 4) (ESR.var (by simp [hσ0,frame]))
    (ESR.const (n := 4) (hk 4 (by omega))) (hW _ (by omega))) (by omega) hrc.1 hrc.2)
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (rp : ℤ)) (ESR.load (ESR.addN (za := fb) (zb := 5) (ESR.var (by simp [hσ0,frame]))
    (ESR.const (n := 5) (hk 5 (by omega))) (hW _ (by omega))) (by omega) hrp.1 hrp.2)
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := ((g+6 : ℕ) : ℤ)) (ESR.addN (za := g) (zb := 6) (ESR.var (by simp [hσ0,frame]))
    (ESR.const (n := 6) (hk 6 (by omega))) (hW _ (by omega))) (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (pn : ℤ)) (ESR.l2f2To (ESR.addN (za := g+6+W) (zb := 1)
    (ESR.addN (za := g+6) (zb := W) (ESR.var (by simp [hσ0,frame])) (ESR.var (by simp [hσ0,frame])) (hW _ (by omega)))
    (ESR.const (n := 1) (hk 1 (by omega))) (hW _ (by omega))) (by rw [hpn]; push_cast; ring))
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (po : ℤ)) (ESR.l2f2To (ESR.addN (za := pn) (zb := W) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hpo]))
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (sv : ℤ)) (ESR.l2f2To (ESR.addN (za := po) (zb := W) (ESR.var (by simp [hσ0,frame]))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hsv]))
    (by l2f2tm) ?_
  refine IEnds.l2gSetS (z := (rg : ℤ)) (ESR.l2f2To (ESR.addN (za := sv+M) (zb := M)
    (ESR.addN (za := sv) (zb := M) (ESR.var (by simp [hσ0,frame])) (ESR.var (by simp [hσ0,frame])) (hW _ (by omega)))
    (ESR.var (by simp [hσ0,frame])) (hW _ (by omega))) (by rw [hrg]; push_cast; ring))
    (by l2f2tm) ?_
  refine IEnds.l2gCallS (x := 30) (T' := 23*W+9) (vals := [((g+6 : ℕ) : ℤ),(W : ℤ)])
    (R := fun _ μ' r' => GWr μ μ' r r' (g+6) (W+1) (fun t => ((2^t : ℕ) : ℤ))) ?hp ?hargs hd0 ?hT ?cont
  case hp => exact l2gPw_imeets hPw (by omega) hw hsw
  case hargs => exact .cons (ESR.var (by simp [hσ0,frame])) (.cons (ESR.var (by simp [hσ0,frame])) .nil)
  case hT => simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Expr.cost,l2f2MainTime]; omega
  case cont =>
  rintro ret μ1 r1 hR1
  have hb1 : ∀ z, (z < g ∨ rg+rc*(W+2) ≤ z) → μ1 z = μ z := fun z hz => hR1.2.1 z (by omega)
  have hs1 : r ⊆ r1 := hR1.2.2.1
  have hpw1 : GRd μ1 r1 (g+6) (W+1) (fun t => ((2^t : ℕ) : ℤ)) := hR1.rd
  refine IEnds.l2f2Sel (w := w) (mL := mL) (mR := mR) (mN := mN) (mO := mO) (cn := cn) (co := co)
    (by simp [hσ0,frame,Function.update_apply]) (by simp [hσ0,frame,Function.update_apply])
    (by simp [hσ0,frame,Function.update_apply]) hsel (hk 2 (by omega)) (by l2f2tm) ?_
  refine IEnds.l2gCallS (x := 30) (T' := 120*W+60) (vals := [(mN : ℤ),((g+6 : ℕ) : ℤ),(pn : ℤ),(W : ℤ),(M : ℤ)])
    (R := fun _ μ' r' => ∃ S : ℕ → ℕ, GWr μ1 μ' r1 r' pn W (fun t => ((S t : ℕ) : ℤ)) ∧ (∀ t < W, S t < W) ∧
        (mN < 2^W → (l2wf2Ones mN W).length = M →
          (∀ t < M, S t = (l2wf2Ones mN W).getD t 0) ∧
          ∀ t, M+t < W → S (M+t) = (l2wf2Zeros mN W).getD t 0)) ?hp ?hargs hd0 ?hT ?cont
  case hp =>
    exact l2f2Cmp_imeets hC hMW (by simpa [hpn] using hpw1) (by omega) (Or.inr (by omega)) (by omega) hsw hw
  case hargs =>
    exact .cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply]))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply]))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) .nil))))
  case hT => l2f2tm
  case cont =>
  rintro ret2 μ2 r2 ⟨SN,hRN,hSN1,hSN2⟩
  have hb2 : ∀ z, (z < g ∨ rg+rc*(W+2) ≤ z) → μ2 z = μ z := fun z hz => by rw [hRN.2.1 z (by omega), hb1 z hz]
  have hs2 : r ⊆ r2 := hs1.trans hRN.2.2.1
  have hpw2 : GRd μ2 r2 (g+6) (W+1) (fun t => ((2^t : ℕ) : ℤ)) := GRd.of_wr hpw1 hRN (Or.inl (by omega))
  have hSNr : GRd μ2 r2 pn W (fun t => ((SN t : ℕ) : ℤ)) := hRN.rd
  refine IEnds.l2gCallS (x := 30) (T' := 120*W+60) (vals := [(mO : ℤ),((g+6 : ℕ) : ℤ),(po : ℤ),(W : ℤ),(M : ℤ)])
    (R := fun _ μ' r' => ∃ S : ℕ → ℕ, GWr μ2 μ' r2 r' po W (fun t => ((S t : ℕ) : ℤ)) ∧ (∀ t < W, S t < W) ∧
        (mO < 2^W → (l2wf2Ones mO W).length = M →
          (∀ t < M, S t = (l2wf2Ones mO W).getD t 0) ∧
          ∀ t, M+t < W → S (M+t) = (l2wf2Zeros mO W).getD t 0)) ?hp ?hargs hd0 ?hT ?cont
  case hp =>
    exact l2f2Cmp_imeets hC hMW hpw2 (by omega) (Or.inr (by omega)) (by omega) hsw hw
  case hargs =>
    exact .cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply]))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply]))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) .nil))))
  case hT => l2f2tm
  case cont =>
  rintro ret3 μ3 r3 ⟨SO,hRO,hSO1,hSO2⟩
  have hb3 : ∀ z, (z < g ∨ rg+rc*(W+2) ≤ z) → μ3 z = μ z := fun z hz => by rw [hRO.2.1 z (by omega), hb2 z hz]
  have hs3 : r ⊆ r3 := hs2.trans hRO.2.2.1
  have hpw3 : GRd μ3 r3 (g+6) (W+1) (fun t => ((2^t : ℕ) : ℤ)) := GRd.of_wr hpw2 hRO (Or.inl (by omega))
  have hSN3 : GRd μ3 r3 pn W (fun t => ((SN t : ℕ) : ℤ)) := GRd.of_wr hSNr hRO (Or.inl (by omega))
  have hSOr : GRd μ3 r3 po W (fun t => ((SO t : ℕ) : ℤ)) := hRO.rd
  have h2M : 2^M ≤ 2^(W+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2W : 2^W ≤ 2^(W+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hwM : ((2^M : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2M) hw
  have hwW : ((2^W : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2W) hw
  have hLp : μ3 (lp+i) = (sL : ℤ) := by rw [hb3 _ (Or.inl l4)]; exact hsL.1
  have hRp : μ3 (rpp+j) = (sR : ℤ) := by rw [hb3 _ (Or.inl l5)]; exact hsR.1
  refine IEnds.l2gCallS (x := 30) (T' := 32*M+6) (vals := [(sL : ℤ),((g+6 : ℕ) : ℤ),(sv : ℤ),(M : ℤ)])
    (R := fun _ μ' r' => GWr μ3 μ' r3 r' sv M (fun t => ((l2gBit sL t : ℕ) : ℤ))) ?hp ?hargs hd0 ?hT ?cont
  case hp =>
    exact l2gBits_imeets hB hsL2 (hpw3.mono subset_rfl (by omega)) (by omega) (by omega) (Or.inr (by omega)) hsw hwM
  case hargs =>
    exact .cons (ESR.load (ESR.addN (za := lp) (zb := i) (ESR.var (by simp [hσ0,frame,Function.update_apply]))
        (ESR.var (by simp [hσ0,frame,Function.update_apply])) (hW _ (by omega))) (by omega) hLp (hs3 hsL.2))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply]))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) .nil)))
  case hT => l2f2tm
  case cont =>
  rintro ret4 μ4 r4 hRL
  have hb4 : ∀ z, (z < g ∨ rg+rc*(W+2) ≤ z) → μ4 z = μ z := fun z hz => by rw [hRL.2.1 z (by omega), hb3 z hz]
  have hs4 : r ⊆ r4 := hs3.trans hRL.2.2.1
  have hpw4 : GRd μ4 r4 (g+6) (W+1) (fun t => ((2^t : ℕ) : ℤ)) := GRd.of_wr hpw3 hRL (Or.inl (by omega))
  have hSN4 : GRd μ4 r4 pn W (fun t => ((SN t : ℕ) : ℤ)) := GRd.of_wr hSN3 hRL (Or.inl (by omega))
  have hSO4 : GRd μ4 r4 po W (fun t => ((SO t : ℕ) : ℤ)) := GRd.of_wr hSOr hRL (Or.inl (by omega))
  have hRp4 : μ4 (rpp+j) = (sR : ℤ) := by rw [hb4 _ (Or.inl l5)]; exact hsR.1
  refine IEnds.l2gCallS (x := 30) (T' := 32*M+6) (vals := [(sR : ℤ),((g+6 : ℕ) : ℤ),((sv+M : ℕ) : ℤ),(M : ℤ)])
    (R := fun _ μ' r' => GWr μ4 μ' r4 r' (sv+M) M (fun t => ((l2gBit sR t : ℕ) : ℤ))) ?hp ?hargs hd0 ?hT ?cont
  case hp =>
    exact l2gBits_imeets hB hsR2 (hpw4.mono subset_rfl (by omega)) (by omega) (by omega) (Or.inr (by omega)) hsw hwM
  case hargs =>
    exact .cons (ESR.load (ESR.addN (za := rpp) (zb := j) (ESR.var (by simp [hσ0,frame,Function.update_apply]))
        (ESR.var (by simp [hσ0,frame,Function.update_apply])) (hW _ (by omega))) (by omega) hRp4 (hs4 hsR.2))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.addN (za := sv) (zb := M)
        (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.var (by simp [hσ0,frame,Function.update_apply]))
        (hW _ (by omega)))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) .nil)))
  case hT => l2f2tm
  case cont =>
  rintro ret5 μ5 r5 hRR
  have hb5 : ∀ z, (z < g ∨ rg+rc*(W+2) ≤ z) → μ5 z = μ z := fun z hz => by rw [hRR.2.1 z (by omega), hb4 z hz]
  have hs5 : r ⊆ r5 := hs4.trans hRR.2.2.1
  have hpw5 : GRd μ5 r5 (g+6) (W+1) (fun t => ((2^t : ℕ) : ℤ)) := GRd.of_wr hpw4 hRR (Or.inl (by omega))
  have hSN5 : GRd μ5 r5 pn W (fun t => ((SN t : ℕ) : ℤ)) := GRd.of_wr hSN4 hRR (Or.inl (by omega))
  have hSO5 : GRd μ5 r5 po W (fun t => ((SO t : ℕ) : ℤ)) := GRd.of_wr hSO4 hRR (Or.inl (by omega))
  have hSL5 : GRd μ5 r5 sv M (fun t => ((l2gBit sL t : ℕ) : ℤ)) :=
    GRd.of_wr (GWr.rd hRL) hRR (Or.inl (by omega))
  have hSR5 : GRd μ5 r5 (sv+M) M (fun t => ((l2gBit sR t : ℕ) : ℤ)) := hRR.rd
  have hmask5 : ∀ q < rc, μ5 (rp+3*q) = ((mask q : ℕ) : ℤ) ∧ ((rp+3*q : ℕ) : ℤ) ∈ r5 := fun q hq =>
    ⟨by rw [hb5 _ (Or.inl (by omega))]; exact (hmask q hq).1, hs5 (hmask q hq).2⟩
  have hcN5 : ∀ q < rc, μ5 (rp+3*q+cn) = ((cN q : ℕ) : ℤ) ∧ ((rp+3*q+cn : ℕ) : ℤ) ∈ r5 := fun q hq =>
    ⟨by rw [hb5 _ (Or.inl (by rcases hsel with ⟨_,_,_,e,_⟩ | ⟨_,_,_,e,_⟩ <;> omega))]; exact (hcN q hq).1, hs5 (hcN q hq).2⟩
  have hcO5 : ∀ q < rc, μ5 (rp+3*q+co) = ((cO q : ℕ) : ℤ) ∧ ((rp+3*q+co : ℕ) : ℤ) ∈ r5 := fun q hq =>
    ⟨by rw [hb5 _ (Or.inl (by rcases hsel with ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ <;> omega))]; exact (hcO q hq).1, hs5 (hcO q hq).2⟩
  have hcn2 : cn ≤ 2 := by rcases hsel with ⟨_,_,_,e,_⟩ | ⟨_,_,_,e,_⟩ <;> omega
  have hco2 : co ≤ 2 := by rcases hsel with ⟨_,_,_,_,e⟩ | ⟨_,_,_,_,e⟩ <;> omega
  have h3w : (3 : ℤ) ≤ lim.word := by have := hk 3 (by omega); exact_mod_cast this
  refine IEnds.l2gCallS (x := 30) (T' := rc*(32*W+100)+20)
    (vals := [(rp : ℤ),(rc : ℤ),(rg : ℤ),(W : ℤ),((g+6 : ℕ) : ℤ),(cn : ℤ),(co : ℤ)])
    (R := fun _ μ' r' => L2f2RowsAt μ5 μ' r5 r' rg W rc mask cN cO) ?hp ?hargs hd0 ?hT ?cont
  case hp =>
    exact l2f2Rows_imeets hR hB (by omega) hmask5 hmask2 hcN5 hcO5 hcn2 hco2 (hpw5.mono subset_rfl (by omega))
      (Or.inl (by omega)) (by omega) (by omega) (by omega) hsw hwW h3w
  case hargs =>
    exact .cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply]))
      (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) (.cons (ESR.var (by simp [hσ0,frame,Function.update_apply])) .nil))))))
  case hT => l2f2tm
  case cont =>
  rintro ret6 μ6 r6 hRW
  have hb6 : ∀ z, (z < g ∨ rg+rc*(W+2) ≤ z) → μ6 z = μ z := fun z hz => by rw [hRW.1 z (by omega), hb5 z hz]
  have hs6 : r ⊆ r6 := hs5.trans hRW.2.1
  have tr6 : ∀ (q m : ℕ) (f : ℕ → ℤ), GRd μ5 r5 q m f → q+m ≤ rg → GRd μ6 r6 q m f := fun q m f h hq t ht =>
    ⟨by rw [hRW.1 _ (Or.inl (by omega))]; exact (h t ht).1, hRW.2.1 (h t ht).2⟩
  have hpw6 := tr6 _ _ _ hpw5 (by omega)
  have hSN6 := tr6 _ _ _ hSN5 (by omega)
  have hSO6 := tr6 _ _ _ hSO5 (by omega)
  have hSL6 := tr6 _ _ _ hSL5 (by omega)
  have hSR6 := tr6 _ _ _ hSR5 (by omega)
  refine IEnds.l2f2StoreS (b := g+0) (z := ((g+6 : ℕ) : ℤ)) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega) (by l2f2tm) ?_
  refine IEnds.l2f2StoreS (b := g+1) (z := (pn : ℤ)) (ESR.addN (za := g) (zb := 1) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 1) (hk 1 (by omega))) (hW _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega) (by l2f2tm) ?_
  refine IEnds.l2f2StoreS (b := g+2) (z := (po : ℤ)) (ESR.addN (za := g) (zb := 2) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 2) (hk 2 (by omega))) (hW _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega) (by l2f2tm) ?_
  refine IEnds.l2f2StoreS (b := g+3) (z := (sv : ℤ)) (ESR.addN (za := g) (zb := 3) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 3) (hk 3 (by omega))) (hW _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega) (by l2f2tm) ?_
  refine IEnds.l2f2StoreS (b := g+4) (z := (rg : ℤ)) (ESR.addN (za := g) (zb := 4) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 4) (hk 4 (by omega))) (hW _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega) (by l2f2tm) ?_
  refine IEnds.l2f2StoreS (b := g+5) (z := (rc : ℤ)) (ESR.addN (za := g) (zb := 5) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (ESR.const (n := 5) (hk 5 (by omega))) (hW _ (by omega))) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by omega) (by l2f2tm) ?_
  refine IEnds.l2gSetL (z := (g : ℤ)) (ESR.var (by simp [hσ0,frame,Function.update_apply])) (by l2f2tm) ?_
  dsimp only
  refine ⟨by simp, ?_⟩
  exact l2f2_post_of (mN := mN) (mO := mO) (SN := SN) (SO := SO) hpn hpo hsv hrg (fun z hz => hb6 z (by omega)) hs6 hpw6 hSN6 hSN1 hSN2
    hSO6 hSO1 hSO2 hSL6 hSR6 hRW.2.2

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: from the memory facts to `L2WBVFillPrepAt`
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem l2f2_span {r : Set ℤ} {a n : ℕ} (h : ∀ t < n, ((a+t : ℕ) : ℤ) ∈ r) :
    oracleLightDenseSpan r (a : ℤ) (n : ℤ) := by
  intro i h0 h1
  lift i to ℕ using h0
  have := h i (by exact_mod_cast h1)
  simpa using this

theorem l2f2_tab_loc {M k : ℕ} (Q : WalshBandBlock M k) {S : ℕ → ℕ}
    (hex : (∀ t < M, S t = (l2wf2Ones (siteMask Q.val) (M+k)).getD t 0) ∧
      ∀ t, M+t < M+k → S (M+t) = (l2wf2Zeros (siteMask Q.val) (M+k)).getD t 0) (p : Fin (M+k)) :
    (S p.val : ℤ) = ((binaryLocatorIndex M k Q (finSumFinEquiv.symm p)).val : ℤ) := by
  by_cases hpM : p.val < M
  · have e : finSumFinEquiv.symm p = Sum.inl ⟨p.val, hpM⟩ := by
      conv_lhs => rw [show p = Fin.castAdd k ⟨p.val, hpM⟩ from by ext; simp]
      exact finSumFinEquiv_symm_apply_castAdd _
    rw [e]
    rw [l2wf2_loc_inl, hex.1 _ hpM]
  · have hk : p.val - M < k := by have := p.2; omega
    have e : finSumFinEquiv.symm p = Sum.inr ⟨p.val - M, hk⟩ := by
      conv_lhs => rw [show p = Fin.natAdd M ⟨p.val - M, hk⟩ from by ext; simp; omega]
      exact finSumFinEquiv_symm_apply_natAdd _
    rw [e, l2wf2_loc_inr]
    have := hex.2 (p.val - M) (by have := p.2; omega)
    rw [show M + (p.val - M) = p.val by omega] at this
    simp [this]

theorem l2f2_prepAt_of {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp} {side : Bool}
    {i j mL mR : ℕ} {μ μ' : ℕ → ℤ} {r r' : Set ℤ} {g rc mN mO sL sR : ℕ} {mask cN cO : ℕ → ℕ}
    (hreg : plan.regions = Finset.range rc)
    (hsL : sL = shiftRank (mid x hp) (plan.shiftsL.getD i 0))
    (hsR : sR = shiftRank (mid x hp) (plan.shiftsR.getD j 0))
    (hmN : mN = if side then mR else mL) (hmO : mO = if side then mL else mR)
    (hcN : ∀ q, cN q = if side then plan.capR q else plan.capL q)
    (hcO : ∀ q, cO q = if side then plan.capL q else plan.capR q)
    (hmask : ∀ q, mask q = siteMask (plan.sites q))
    (hP : L2f2Post μ μ' r r' g (mid x hp) (mid x hp+outer x hp) rc mN mO sL sR mask cN cO) :
    L2WBVFillPrepAt x hp plan side i j mL mR μ' r' g
      (g+6+(mid x hp+outer x hp+1)+(mid x hp+outer x hp)+(mid x hp+outer x hp)+2*mid x hp+
        rc*(mid x hp+outer x hp+2)) := by
  obtain ⟨hout,hsub,h0,h1,h2,h3,h4,h5,hp2,hTN,hTO,hsvL,hsvR,hrows⟩ := hP
  dsimp only [L2WBVFillPrepAt]
  refine ⟨g+6, g+6+(mid x hp+outer x hp+1), g+6+(mid x hp+outer x hp+1)+(mid x hp+outer x hp),
    g+6+(mid x hp+outer x hp+1)+(mid x hp+outer x hp)+(mid x hp+outer x hp),
    g+6+(mid x hp+outer x hp+1)+(mid x hp+outer x hp)+(mid x hp+outer x hp)+2*mid x hp, rc, ?_, ?_, by omega,
    by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    simp only [List.length_cons, List.length_nil] at ht
    interval_cases t
    · exact h0.1
    · exact h1.1
    · exact h2.1
    · exact h3.1
    · exact h4.1
    · exact h5.1
  · apply l2f2_span
    intro t ht
    simp only [] at ht
    interval_cases t
    · exact h0.2
    · exact h1.2
    · exact h2.2
    · exact h3.2
    · exact h4.2
    · exact h5.2
  · apply l2f2_span; intro t ht; exact (hp2 t (Nat.lt_succ_iff.mp ht)).2
  · obtain ⟨SN,hc,-,-⟩ := hTN
    apply l2f2_span; intro t ht; exact (hc t ht).2
  · obtain ⟨SO,hc,-,-⟩ := hTO
    apply l2f2_span; intro t ht; exact (hc t ht).2
  · apply l2f2_span; intro t ht
    by_cases htM : t < mid x hp
    · exact (hsvL t htM).2
    · have := (hsvR (t-mid x hp) (Nat.sub_lt_left_of_lt_add (not_lt.mp htM) (by rw [← two_mul]; exact ht))).2
      rwa [show g+6+(mid x hp+outer x hp+1)+(mid x hp+outer x hp)+(mid x hp+outer x hp)+mid x hp+(t-mid x hp) =
        g+6+(mid x hp+outer x hp+1)+(mid x hp+outer x hp)+(mid x hp+outer x hp)+t by omega] at this
  · apply l2f2_span; intro t ht
    have hW2 : 0 < mid x hp+outer x hp+2 := by omega
    have hq : t/(mid x hp+outer x hp+2) < rc := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht)
    have hc : t%(mid x hp+outer x hp+2) < mid x hp+outer x hp+2 := Nat.mod_lt _ hW2
    have ht' : t = t/(mid x hp+outer x hp+2)*(mid x hp+outer x hp+2)+t%(mid x hp+outer x hp+2) := by
      rw [Nat.div_add_mod' ]
    obtain ⟨a1,a2,a3⟩ := hrows _ hq
    generalize t/(mid x hp+outer x hp+2) = q at *
    generalize t%(mid x hp+outer x hp+2) = c at *
    subst ht'
    by_cases hcW : c < mid x hp+outer x hp
    · have := (a1 c hcW).2; (convert this using 2; push_cast; ring)
    · by_cases hcW2 : c = mid x hp+outer x hp
      · subst hcW2; have := a2.2; (convert this using 2; push_cast; ring)
      · have e : c = mid x hp+outer x hp+1 := by omega
        subst e; have := a3.2; (convert this using 2; push_cast; ring)
  · intro t ht; exact (hp2 t ht).1
  · obtain ⟨SN,hc,hr,-⟩ := hTN
    intro p hp'; exact ⟨SN p, hr p hp', (hc p hp').1⟩
  · obtain ⟨SO,hc,hr,-⟩ := hTO
    intro p hp'; exact ⟨SO p, hr p hp', (hc p hp').1⟩
  · intro blockL blockR hL hR p
    have key : ∀ (Q : WalshBandBlock (mid x hp) (outer x hp)) (m : ℕ) (S : ℕ → ℕ) (b : ℕ),
        siteMask Q.val = m →
        (∀ t < mid x hp+outer x hp, μ' (b+t) = ((S t : ℕ) : ℤ)) →
        (m < 2^(mid x hp+outer x hp) → (l2wf2Ones m (mid x hp+outer x hp)).length = mid x hp →
          (∀ t < mid x hp, S t = (l2wf2Ones m (mid x hp+outer x hp)).getD t 0) ∧
          ∀ t, mid x hp+t < mid x hp+outer x hp → S (mid x hp+t) = (l2wf2Zeros m (mid x hp+outer x hp)).getD t 0) →
        μ' (b+p.val) = ((binaryLocatorIndex (mid x hp) (outer x hp) Q (finSumFinEquiv.symm p)).val : ℤ) := by
      intro Q m S b hQ hc hex
      subst hQ
      rw [hc p.val p.2]
      exact l2f2_tab_loc Q (hex (siteMask_lt' _) (l2wf2_ones_length Q)) p
    obtain ⟨SN,hcN',-,hexN⟩ := hTN
    obtain ⟨SO,hcO',-,hexO⟩ := hTO
    cases side
    · simp only [Bool.false_eq_true, if_false] at hmN hmO ⊢
      exact ⟨key blockL mN SN _ (by rw [hmN]; exact hL) (fun t ht => (hcN' t ht).1) hexN,
        key blockR mO SO _ (by rw [hmO]; exact hR) (fun t ht => (hcO' t ht).1) hexO⟩
    · simp only [if_true] at hmN hmO ⊢
      exact ⟨key blockR mN SN _ (by rw [hmN]; exact hR) (fun t ht => (hcN' t ht).1) hexN,
        key blockL mO SO _ (by rw [hmO]; exact hL) (fun t ht => (hcO' t ht).1) hexO⟩
  · intro q
    refine ⟨?_, ?_⟩
    · have := (hsvL q.val q.2).1
      rw [this, hsL, l2wf2_shiftBit]
    · have := (hsvR q.val q.2).1
      rw [show g+6+(mid x hp+outer x hp+1)+(mid x hp+outer x hp)+(mid x hp+outer x hp)+mid x hp+q.val =
        g+6+(mid x hp+outer x hp+1)+(mid x hp+outer x hp)+(mid x hp+outer x hp)+mid x hp+q.val from rfl]
      rw [this, hsR, l2wf2_shiftBit]
  · exact hreg
  · intro q hq
    obtain ⟨a1,a2,a3⟩ := hrows q hq
    refine ⟨fun t => ?_, ?_, ?_⟩
    · have := (a1 t.val t.2).1
      rw [this, hmask, l2wf2_siteBit]
      by_cases h : t ∈ plan.sites q <;> simp [h]
    · rw [a2.1, hcN]
    · rw [a3.1, hcO]

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# F2: the fill preparation, native part

`frontierL2WBV_fillPrep_done`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

theorem l2f2_clock (W rc c0 : ℕ) (hrc : rc ≤ c0) :
    l2f2MainTime W rc ≤ 1100*(1+c0)*(12^W*(2*W+1)) := by
  unfold l2f2MainTime
  have h1 : 1 ≤ 12^W := Nat.one_le_pow _ _ (by norm_num)
  have h2 : rc*(32*W+100) ≤ c0*(100*(2*W+1)) := Nat.mul_le_mul hrc (by omega)
  have h3 : 100*(2*W+1)*c0 ≤ 100*(2*W+1)*c0*12^W := Nat.le_mul_of_pos_right _ h1
  have h4 : (400*W+1000)*1 ≤ (400*W+1000)*12^W := Nat.mul_le_mul_left _ h1
  have h5 : 1100*(1+c0)*(12^W*(2*W+1)) = 1100*(2*W+1)*12^W + 1100*(2*W+1)*c0*12^W := by ring
  nlinarith

set_option maxHeartbeats 1600000 in
theorem frontierL2WBV_fillPrep_done : stub_pi% @frontierL2WBV_fillPrep.stmt := by
  intro ps
  obtain ⟨s0,k0,hpoly⟩ := frontierL2WBV_rawPoly_done
  refine ⟨⟨l2f2Lib, 0, 1100*(1+ps.pairC), 2,
    fun pars => polyBound (2*ps.pairC+20) 0 pars*polyBound s0 k0 pars,
    ⟨(2*ps.pairC+20)+s0,0+k0,fun pars => by rw [l2wbv_polyBound_mul]⟩,
    fun pars => polyBound 5 0 pars*polyBound s0 k0 pars,
    ⟨5+s0,0+k0,fun pars => by rw [l2wbv_polyBound_mul]⟩,?_⟩⟩
  intro base P hI lim d x _ hp source plan gh mem live g w i j mL mR hLaid hg hi hj hdep hsp hsw hword
  obtain ⟨Ly⟩ := l2gLay_of_laid hLaid
  have hq : 16^(mid x hp+outer x hp) ≤ polyBound s0 k0 (foldedScratchOracleTask.pars x) := hpoly x hp
  have e0 : ∀ s pars, polyBound s 0 pars = 2^s := fun s pars => by unfold polyBound; simp
  simp only [e0] at hsp hword ⊢
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = polyBound s0 k0 (foldedScratchOracleTask.pars x) := ⟨_,rfl⟩
  rw [← hZ] at hq hsp hword ⊢
  obtain ⟨W,hW⟩ : ∃ W, W = mid x hp+outer x hp := ⟨_,rfl⟩
  obtain ⟨q,hqd⟩ : ∃ q, q = 16^W := ⟨_,rfl⟩
  rw [← hW] at hq
  rw [← hqd] at hq
  have hqW : W < q := by
    rw [hqd]
    calc W < 2^W := Nat.lt_two_pow_self
      _ ≤ 16^W := Nat.pow_le_pow_left (by norm_num) _
  have hMW : mid x hp ≤ W := by omega
  have hrcC := Ly.hrcC
  have hS : 2*ps.pairC+20 ≤ 2^(2*ps.pairC+20) := Nat.lt_two_pow_self.le
  have h1 : (2*ps.pairC+20)*q ≤ 2^(2*ps.pairC+20)*Z := Nat.mul_le_mul hS hq
  have hfsz : 6+(W+1)+W+W+2*mid x hp+Ly.rc*(W+2) ≤ 2^(2*ps.pairC+20)*Z := by
    have h2 : Ly.rc*(W+2) ≤ ps.pairC*(q+1) := Nat.mul_le_mul hrcC (by omega)
    have h3 : (2*ps.pairC+20)*q = 2*ps.pairC*q+20*q := by ring
    have h4 : ps.pairC*(q+1) ≤ 2*ps.pairC*q := by nlinarith [Nat.zero_le ps.pairC]
    omega
  have hsp' : g+(6+(W+1)+W+W+2*mid x hp+Ly.rc*(W+2)) ≤ lim.space := by omega
  have h2W : 2^(W+1) ≤ 2^5*Z := by
    have h' : 2^W ≤ q := by rw [hqd]; exact Nat.pow_le_pow_left (by norm_num) _
    have : 2^(W+1) ≤ 2*q := by rw [pow_succ]; omega
    nlinarith
  have hqpos : 1 ≤ q := by omega
  have hw : ((2^(W+1) : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2W) hword
  have h16 : (16 : ℤ) ≤ lim.word := le_trans (by
    have : 16 ≤ 2^5*Z := by nlinarith
    exact_mod_cast this) hword
  have hI0 : P[base+0]? = some (l2f2MainBody (base+1) (base+2) (base+3) (base+4)) := by
    rw [hI 0 (by simp [l2f2Lib])]; simp [l2f2Lib]
  have hPw : P[base+1]? = some l2gPwBody := by rw [hI 1 (by simp [l2f2Lib])]; simp [l2f2Lib]
  have hB : P[base+2]? = some l2gBitsBody := by rw [hI 2 (by simp [l2f2Lib])]; simp [l2f2Lib]
  have hC : P[base+3]? = some l2f2CmpBody := by rw [hI 3 (by simp [l2f2Lib])]; simp [l2f2Lib]
  have hR : P[base+4]? = some (l2f2RowsBody (base+2)) := by rw [hI 4 (by simp [l2f2Lib])]; simp [l2f2Lib]
  have hspace : g+6+(W+1)+W+W+2*mid x hp+Ly.rc*(W+2) ≤ lim.space := by omega
  have hspace' : g+6+(W+1)+W+W+2*(mid x hp)+Ly.rc*(W+2) ≤ lim.space := hspace
  have hclk := l2f2_clock W Ly.rc ps.pairC hrcC
  have hclk' : l2f2MainTime W Ly.rc ≤ 1100*(1+ps.pairC)*l2wbvRootLine x hp := by
    unfold l2wbvRootLine; rw [← hW]; exact hclk
  have hsel : ∀ c1 c2 : ℕ, ∀ hs : (w = 1 ∧ (if decide (w=1) then mR else mL) = mR ∧
        (if decide (w=1) then mL else mR) = mL ∧ c1 = 2 ∧ c2 = 1) ∨
      (w ≠ 1 ∧ (if decide (w=1) then mR else mL) = mL ∧ (if decide (w=1) then mL else mR) = mR ∧ c1 = 1 ∧ c2 = 2),
      (∀ q < Ly.rc, mem (Ly.rp+3*q+c1) = (((if decide (w=1) then plan.capR q else plan.capL q : ℕ)) : ℤ) ∧
        ((Ly.rp+3*q+c1 : ℕ) : ℤ) ∈ live) →
      (∀ q < Ly.rc, mem (Ly.rp+3*q+c2) = (((if decide (w=1) then plan.capL q else plan.capR q : ℕ)) : ℤ) ∧
        ((Ly.rp+3*q+c2 : ℕ) : ℤ) ∈ live) →
      IMeets lim P (base+0) d [(gh.lay : ℤ),(mid x hp : ℤ),(outer x hp : ℤ),w,(i : ℤ),(j : ℤ),(mL : ℤ),(mR : ℤ),(g : ℤ)]
        mem live (1100*(1+ps.pairC)*l2wbvRootLine x hp)
        fun ret μ' live' => ∃ pr f : ℕ, ret = (pr : ℤ) ∧ g ≤ pr ∧ pr ≤ f ∧
          f ≤ g+2^(2*ps.pairC+20)*Z ∧ live ⊆ live' ∧
          (∀ z, (z < g ∨ f ≤ z) → μ' z = mem z) ∧
          L2WBVFillPrepAt x hp plan (decide (w = 1)) i j mL mR μ' live' pr f := by
    intro c1 c2 hs hc1 hc2
    have hM := l2f2Main_imeets (P := P) (p := base+0) (pPw := base+1) (pB := base+2) (pC := base+3) (pR := base+4)
      hI0 hPw hB hC hR (by omega : d+1 < lim.depth) (lay := gh.lay) (M := mid x hp) (k := outer x hp) (i := i) (j := j) (mL := mL) (mR := mR)
      (g := g) (w := w) (W := W) (stop := Ly.stop) (fb := Ly.fb) (lp := Ly.lp) (rpp := Ly.rpp) (rc := Ly.rc) (rp := Ly.rp)
      (sL := shiftRank (mid x hp) (plan.shiftsL.getD i 0)) (sR := shiftRank (mid x hp) (plan.shiftsR.getD j 0))
      (mN := if decide (w=1) then mR else mL) (mO := if decide (w=1) then mL else mR) (cn := c1) (co := c2)
      (mask := fun q => siteMask (plan.sites q))
      (cN := fun q => if decide (w=1) then plan.capR q else plan.capL q)
      (cO := fun q => if decide (w=1) then plan.capL q else plan.capR q)
      hW Ly.hstop Ly.hfb Ly.hlp Ly.hrpp Ly.hrc Ly.hrp
      ⟨(Ly.hSL i hi).1, (Ly.hSL i hi).2⟩ ⟨(Ly.hSR j hj).1, (Ly.hSR j hj).2⟩
      (l2wf2_shiftRank_lt _) (l2wf2_shiftRank_lt _) Ly.hmask (fun q => by rw [hW]; exact siteMask_lt' _)
      hc1 hc2 (by
        rcases hs with ⟨a,b,c,d',e⟩ | ⟨a,b,c,d',e⟩
        · exact Or.inl ⟨a,by simpa [a] using b, by simpa [a] using c,d',e⟩
        · exact Or.inr ⟨a,by simpa [a] using b, by simpa [a] using c,d',e⟩)
      (by have := Ly.b1; omega) (by have := Ly.b1; have := Ly.b3; omega) (by have := Ly.b1; have := Ly.b3; omega)
      (by have := Ly.b4; have := Ly.b1; omega) (by have := Ly.b5; have := Ly.b1; omega)
      (by have := Ly.b6; have := Ly.b1; omega) hspace
      hsw hw h16
    refine hM.mono hclk' ?_
    rintro ret μ' r' ⟨hret, hPost⟩
    have hAt := l2f2_prepAt_of (side := decide (w=1)) (i := i) (j := j) (mL := mL) (mR := mR)
      (mN := if decide (w=1) then mR else mL) (mO := if decide (w=1) then mL else mR)
      (sL := shiftRank (mid x hp) (plan.shiftsL.getD i 0)) (sR := shiftRank (mid x hp) (plan.shiftsR.getD j 0))
      (mask := fun q => siteMask (plan.sites q))
      (cN := fun q => if decide (w=1) then plan.capR q else plan.capL q)
      (cO := fun q => if decide (w=1) then plan.capL q else plan.capR q)
      Ly.hreg rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (by rw [hW] at hPost; exact hPost)
    exact ⟨g, g+6+(W+1)+W+W+2*mid x hp+Ly.rc*(W+2), hret, le_refl _, by omega, by omega,
      hPost.2.1, hPost.1, by rw [hW] at hPost ⊢; exact hAt⟩
  by_cases hw1 : w = 1
  · exact hsel 2 1 (Or.inl ⟨hw1, by simp [hw1], by simp [hw1], rfl, rfl⟩)
      (fun q hq => by simpa [hw1] using Ly.hcR q hq) (fun q hq => by simpa [hw1] using Ly.hcL q hq)
  · exact hsel 1 2 (Or.inr ⟨hw1, by simp [hw1], by simp [hw1], rfl, rfl⟩)
      (fun q hq => by simpa [hw1] using Ly.hcL q hq) (fun q hq => by simpa [hw1] using Ly.hcR q hq)

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The raw fill, assembled from the three native parts
-/

namespace APSPResearch
namespace Frontier

theorem frontierL2WBV_rawFill_final : stub_pi% @frontierL2WBV_rawFill.stmt := fun ps =>
  frontierL2WBV_rawFill_of ps (frontierL2WBV_fillPrep_done ps) (frontierL2WBV_fillLeaf_done ps)
    (frontierL2WBV_fillStep_done ps)

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

/-- The low vec raw stage, from the proved parts. -/
theorem frontierL2WBV_raw_final : stub_pi% @frontierL2WBV_raw.stmt := fun ps =>
  frontierL2WBV_raw_of ps (frontierL2WBV_rawBands_done ps) (frontierL2WBV_rawGates_done ps)
    (frontierL2WBV_rawFill_final ps) frontierL2WBV_rawPoly_done frontierL2WBV_rawKey_done

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section



end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots: the copy procedure (stage `0`)

Body (frame `[src, out, N, D]`):
```
v4 := N·D ; for v5 < v4: M(out+v5) := 0 ; for v5 < N: M(out+v5·D) := M(src+v5) ; v0 := 0
```
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

def l2wbrCopyZero : Stmt := Stmt.for 5 (v 4) (.store (v 1 +' v 5) (k 0))

def l2wbrCopyPut : Stmt := Stmt.for 5 (v 2) (.store (v 1 +' v 5 *' v 3) (M (v 0 +' v 5)))

def l2wbrCopyBody : Stmt :=
  .set 4 (v 2 *' v 3) ;; l2wbrCopyZero ;; l2wbrCopyPut ;; .set 0 (k 0)

def l2wbrCopyLib (_ : ℕ) : Program := [l2wbrCopyBody]

section

variable {lim : Limits} {P : Program} {d : ℕ}

/-- The zero loop. -/
theorem l2wbrCopyZero_iends {σ : State} {r0 : Set ℤ} {src out M : ℕ}
    (h0 : σ.loc 0 = src) (h1 : σ.loc 1 = out) (h4 : σ.loc 4 = (M : ℤ))
    (hS : out+M ≤ lim.space) (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d l2wbrCopyZero σ r0 (16*M+6) fun σ' r' =>
      (∀ y, y ≠ 5 → σ'.loc y = σ.loc y) ∧
      (∀ z, σ'.mem z = if out ≤ z ∧ z < out+M then 0 else σ.mem z) ∧ r0 ⊆ r' ∧
      ∀ i < M, ((out+i : ℕ) : ℤ) ∈ r' := by
  have hW : (M : ℤ) ≤ lim.word := by
    have : (M : ℤ) ≤ lim.space := by exact_mod_cast (by omega : M ≤ lim.space)
    omega
  have hS' : (out : ℤ)+M ≤ lim.space := by exact_mod_cast hS
  refine IEnds.for (i := 5) (hi := v 4)
    (fun j σ' r' => (∀ y, y ≠ 5 → σ'.loc y = σ.loc y) ∧
      (∀ z, σ'.mem z = if out ≤ z ∧ z < out+j then 0 else σ.mem z) ∧ r0 ⊆ r' ∧
      ∀ i < j, ((out+i : ℕ) : ℤ) ∈ r') M 5 ?_ ?_ (fun _ _ _ h => h) ?_ hW (by simp [Expr.cost]; omega)
  · refine ⟨fun y hy => by simp [Function.update_apply, hy], fun z => ?_, le_rfl,
      fun i hi => absurd hi (by omega)⟩
    simp
  · rintro j σ' r' hj hc ⟨gl, gM, gK, gL⟩
    have g1 : σ'.loc 1 = out := by rw [gl 1 (by omega), h1]
    have ea : (v 1 +' v 5).val σ' = ((out+j : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, g1, hc]; push_cast; ring
    refine IEnds.store ?_ ?_ ?_ (reads_reg rfl) (reads_reg rfl) (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, g1, hc, abs_le, true_and]; push_cast; omega
    · simp only [Expr.Safe]; omega
    · rw [ea]; simp only [Limits.Addr]; push_cast; omega
    rw [ea, Int.toNat_natCast]
    refine ⟨by simp [hc], fun y hy => ?_, fun z => ?_, ?_, fun i hi => ?_⟩
    · simp [Function.update_apply, hy, gl y hy]
    · simp only [Expr.val]
      by_cases hz : z = out+j
      · subst hz; simp
      · rw [Function.update_of_ne hz, gM z]
        by_cases h : out ≤ z ∧ z < out+j
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
    · exact gK.trans (by intro x hx; exact Set.mem_insert_of_mem _ hx)
    · by_cases hij : i = j
      · subst hij; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (gL i (by omega))
  · rintro j σ' r' hj hc ⟨gl, -⟩
    exact ⟨trivial, by simp [Expr.val, gl 4 (by omega), h4], reads_reg rfl⟩

/-- The put loop. -/
theorem l2wbrCopyPut_iends {σ : State} {r0 : Set ℤ} {src out N D : ℕ}
    (h0 : σ.loc 0 = src) (h1 : σ.loc 1 = out) (h2 : σ.loc 2 = N) (h3 : σ.loc 3 = D)
    (hD : 1 ≤ D) (hsrc : src+N ≤ out) (hS : out+N*D ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) (hl : ∀ i < N, ((src+i : ℕ) : ℤ) ∈ r0) :
    IEnds lim P d l2wbrCopyPut σ r0 (30*N+6) fun σ' r' =>
      (∀ i < N, σ'.mem (out+i*D) = σ.mem (src+i)) ∧
      (∀ z, (∀ i < N, z ≠ out+i*D) → σ'.mem z = σ.mem z) ∧ r0 ⊆ r' ∧
      ∀ i < N, ((out+i*D : ℕ) : ℤ) ∈ r' := by
  have hND : N ≤ N*D := Nat.le_mul_of_pos_right N hD
  have hW : (N : ℤ) ≤ lim.word := by
    have : (N : ℤ) ≤ lim.space := by exact_mod_cast (by omega : N ≤ lim.space)
    omega
  have hjD : ∀ j < N, j*D+D ≤ N*D := fun j hj => by
    have := Nat.mul_le_mul_right D (show j+1 ≤ N by omega)
    rw [Nat.succ_mul] at this; exact this
  refine IEnds.for (i := 5) (hi := v 2)
    (fun j σ' r' => σ'.loc 0 = src ∧ σ'.loc 1 = out ∧ σ'.loc 2 = N ∧ σ'.loc 3 = D ∧
      (∀ i < j, σ'.mem (out+i*D) = σ.mem (src+i)) ∧
      (∀ z, (∀ i < j, z ≠ out+i*D) → σ'.mem z = σ.mem z) ∧ r0 ⊆ r' ∧
      ∀ i < j, ((out+i*D : ℕ) : ℤ) ∈ r') N 20 ?_ ?_ (fun _ _ _ h => ⟨h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩) ?_ hW
    (by simp [Expr.cost]; omega)
  · exact ⟨by simpa using h0, by simpa using h1, by simpa using h2, by simpa using h3,
      fun i hi => absurd hi (by omega), fun z _ => rfl, le_rfl, fun i hi => absurd hi (by omega)⟩
  · rintro j σ' r' hj hc ⟨g0, g1, g2, g3, gA, gM, gK, gL⟩
    have hjd := hjD j hj
    have ea : (v 1 +' v 5 *' v 3).val σ' = ((out+j*D : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, g1, g3, hc]; push_cast; ring
    have hSz : (out : ℤ)+(N : ℤ)*(D : ℤ) ≤ lim.space := by exact_mod_cast hS
    have hjDz : (j : ℤ)*(D : ℤ)+(D : ℤ) ≤ (N : ℤ)*(D : ℤ) := by exact_mod_cast hjd
    have hsrcz : (src : ℤ)+(N : ℤ) ≤ out := by exact_mod_cast hsrc
    have hne : ∀ i < j, src+j ≠ out+i*D := fun i hi => by
      have : i*D ≥ 0 := Nat.zero_le _
      omega
    have hmv : σ'.mem (src+j) = σ.mem (src+j) := gM _ (fun i hi => hne i hi)
    have ee : (M (v 0 +' v 5)).val σ' = σ.mem (src+j) := by
      simp only [Expr.val, Op.eval, g0, hc]
      rw [show ((src : ℤ)+(j : ℤ)).toNat = src+j by omega, hmv]
    have hd0 : (0 : ℤ) ≤ D := by positivity
    refine IEnds.store ?_ ?_ ?_ (reads_reg rfl) ⟨reads_reg rfl, ?_⟩ (by simp [Expr.cost]) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, g1, g3, hc, abs_le, true_and]
      have : (0 : ℤ) ≤ (j : ℤ)*(D : ℤ) := by positivity
      refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, g0, hc, abs_le, true_and, Limits.Addr]
      refine ⟨⟨by omega, by omega⟩, by omega, by omega⟩
    · rw [ea]; simp only [Limits.Addr]; push_cast; omega
    · simp only [Expr.val, Op.eval, g0, hc]
      have := hl j hj
      push_cast at this ⊢; exact gK this
    rw [ea, ee, Int.toNat_natCast]
    refine ⟨by simp [hc], ?_, ?_, ?_, ?_, ?_, fun z hz => ?_, ?_, fun i hi => ?_⟩
    · simp [g0]
    · simp [g1]
    · simp [g2]
    · simp [g3]
    · intro i hi
      simp only
      by_cases hij : i = j
      · subst hij; simp
      · rw [Function.update_of_ne (by
          intro h
          have h2 : i*D = j*D := by omega
          have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < D) h2
          omega)]
        rw [gA i (by omega)]
    · simp only
      rw [Function.update_of_ne (hz j (by omega))]
      exact gM z (fun i hi => hz i (by omega))
    · exact gK.trans (by intro x hx; exact Set.mem_insert_of_mem _ hx)
    · by_cases hij : i = j
      · subst hij; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (gL i (by omega))
  · rintro j σ' r' hj hc ⟨g0, g1, g2, -⟩
    exact ⟨trivial, by simp [Expr.val, g2], reads_reg rfl⟩

theorem frontierL2WBR_copy_done : stub_pi% @frontierL2WBR_copy.stmt := by
  refine ⟨{ lib := l2wbrCopyLib, entry := 0, C := 60, depth := 0, spec := ?_ }⟩
  intro base P hInst lim d mem live src out N D hlive hsrc hout hD hdep hsw hw
  have hb0 : P[base+0]? = some l2wbrCopyBody := by
    rw [hInst 0 (by simp [l2wbrCopyLib])]; simp [l2wbrCopyLib]
  refine IMeets.of_body hb0 ?_
  unfold l2wbrCopyBody
  have hND : N ≤ N*D := Nat.le_mul_of_pos_right N hD
  have hSz : ((N*D : ℕ) : ℤ) ≤ lim.space := by
    have : N*D ≤ lim.space := by omega
    exact_mod_cast this
  have hset : (v 2 *' v 3).Safe lim ⟨frame [(src : ℤ),(out : ℤ),(N : ℤ),(D : ℤ)], mem⟩ := by
    simp only [Expr.Safe, Expr.val, Op.eval, frame, List.getD_cons_succ, List.getD_cons_zero,
      abs_le, true_and]
    push_cast at hSz
    refine ⟨?_, ?_⟩ <;> nlinarith [Int.natCast_nonneg N, Int.natCast_nonneg D]
  refine IEnds.seq 4 (IEnds.set (Q := fun σ' r' => σ' = ⟨Function.update
      (frame [(src : ℤ),(out : ℤ),(N : ℤ),(D : ℤ)]) 4 ((N*D : ℕ) : ℤ), mem⟩ ∧ r' = live)
      hset (reads_reg rfl) (by simp [Expr.cost]) ⟨?_, rfl⟩) ?_ (by omega)
  · simp only [Expr.val, Op.eval, frame]; simp
  rintro σ1 r1 ⟨rfl, rfl⟩
  have z1 := l2wbrCopyZero_iends (lim := lim) (P := P) (d := d)
    (σ := ⟨Function.update (frame [(src : ℤ),(out : ℤ),(N : ℤ),(D : ℤ)]) 4 ((N*D : ℕ) : ℤ), mem⟩)
    (r0 := r1) (src := src) (out := out) (M := N*D) (by simp [frame]) (by simp [frame])
    (by simp) (by omega) hsw
  refine IEnds.seq (16*(N*D)+6) z1 ?_ (by omega)
  rintro σ2 r2 ⟨aloc, aM, aK, aL⟩
  have hl2 : ∀ i < N, ((src+i : ℕ) : ℤ) ∈ r2 := fun i hi => by
    apply aK; have := hlive i (by positivity) (by exact_mod_cast hi); push_cast; exact this
  have z2 := l2wbrCopyPut_iends (lim := lim) (P := P) (d := d) (σ := σ2) (r0 := r2)
    (src := src) (out := out) (N := N) (D := D) (by rw [aloc 0 (by omega)]; simp [frame])
    (by rw [aloc 1 (by omega)]; simp [frame]) (by rw [aloc 2 (by omega)]; simp [frame])
    (by rw [aloc 3 (by omega)]; simp [frame]) hD hsrc (by omega) hsw hl2
  refine IEnds.seq (30*N+6) z2 ?_ (by omega)
  rintro σ3 r3 ⟨pA, pM, pK, pL⟩
  refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]; omega) ?_
  have hsub : ∀ i < N, i*D+D ≤ N*D := fun i hi => by
    have := Nat.mul_le_mul_right D (show i+1 ≤ N by omega)
    rw [Nat.succ_mul] at this; exact this
  have hmem2 : ∀ z, σ2.mem z = if out ≤ z ∧ z < out+N*D then 0 else mem z := fun z => aM z
  refine ⟨aK.trans pK, fun z hz => ?_, fun i h0 hi => ?_, fun j hj => ?_⟩
  · show σ3.mem z = mem z
    rw [pM z (fun i hi => by have := hsub i hi; omega), hmem2 z, if_neg (by omega)]
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = (t : ℤ) := ⟨i.toNat, by omega⟩
    have ht : t < N*D := by exact_mod_cast hi
    have := pK (aL t ht)
    push_cast at this ⊢; exact this
  · show σ3.mem (out+j) = if j % D = 0 then mem (src+j/D) else 0
    by_cases hj0 : j % D = 0
    · rw [if_pos hj0]
      have hjq : j = (j/D)*D := by
        have := Nat.div_add_mod j D; rw [hj0, Nat.mul_comm D] at this; omega
      have hq : j/D < N := by
        by_contra h
        have : N*D ≤ (j/D)*D := Nat.mul_le_mul_right D (by omega)
        omega
      have := pA (j/D) hq
      rw [← hjq] at this
      rw [this, hmem2, if_neg (by omega)]
    · rw [if_neg hj0, pM _ (fun i hi h => hj0 (by
        have : j = i*D := by omega
        rw [this]; exact Nat.mul_mod_left i D)), hmem2, if_pos (by omega)]

end

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots, stage: the digit split

`l2wbrFlag vi fl lo`: `fl := (vi ≥ P)`, `lo := vi mod P`, for `vi < 2P`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light ThreeSumApsp.WordRam

noncomputable section

def l2wbrFlag (vi fl lo : ℕ) : Stmt :=
  .ite (v vi <' v 3) (.set fl (k 0) ;; .set lo (v vi)) (.set fl (k 1) ;; .set lo (v vi -' v 3))

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wbrFlag_iends {σ : State} {r : Set ℤ} {vi fl lo a Pn : ℕ} (h3 : σ.loc 3 = Pn)
    (hv : σ.loc vi = a) (ha : a < 2*Pn) (hP : (Pn : ℤ) ≤ lim.word) (hw1 : 1 ≤ lim.word)
    (hfl3 : fl ≠ 3) (hflv : fl ≠ vi) (hlof : lo ≠ fl) (hlo3 : lo ≠ 3) :
    IEnds lim P d (l2wbrFlag vi fl lo) σ r 20 fun σ' r' =>
      σ'.loc fl = (if Pn ≤ a then 1 else 0) ∧ σ'.loc lo = ((a % Pn : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧
      r' = r ∧ ∀ y, y ≠ fl → y ≠ lo → σ'.loc y = σ.loc y := by
  refine IEnds.ite (by simp [Cond.Safe, Expr.Safe]) ⟨reads_reg rfl, reads_reg rfl⟩ ?_ ?_
    (by simp [Cond.cost])
  · intro hc
    have haP : a < Pn := by simpa [Cond.Holds, Expr.val, h3, hv] using hc
    refine IEnds.setAtThen' 0 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
      (by simp [Expr.cost]) (IEnds.set (by simp [Expr.Safe]) (reads_reg rfl) (by simp [Expr.cost]) ?_)
    refine ⟨?_, ?_, rfl, rfl, fun y h1 h2 => ?_⟩
    · show Function.update (Function.update σ.loc fl 0) lo _ fl = _
      rw [Function.update_of_ne hlof.symm, Function.update_self, if_neg (Nat.not_le.mpr haP)]
    · show Function.update (Function.update σ.loc fl 0) lo _ lo = _
      rw [Function.update_self]
      simp only [Expr.val]
      rw [Function.update_of_ne hflv.symm, hv, Nat.mod_eq_of_lt haP]
    · simp [Function.update_apply, h1, h2]
  · intro hc
    have haP : Pn ≤ a := by
      by_contra hn
      exact hc (by simp [Cond.Holds, Expr.val, h3, hv]; omega)
    have hm : a % Pn = a - Pn := by
      have : a - Pn < Pn := by omega
      rw [Nat.mod_eq_sub_mod haP, Nat.mod_eq_of_lt this]
    refine IEnds.setAtThen' 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) (reads_reg rfl)
      (by simp [Expr.cost]) (IEnds.set ?_ (reads_reg rfl) (by simp [Expr.cost]) ?_)
    · simp only [Expr.Safe, Expr.val, Op.eval]
      rw [Function.update_of_ne hflv.symm, Function.update_of_ne hfl3.symm, h3, hv]
      simp only [abs_le, and_true, true_and]; omega
    · refine ⟨?_, ?_, rfl, rfl, fun y h1 h2 => ?_⟩
      · show Function.update (Function.update σ.loc fl 1) lo _ fl = _
        rw [Function.update_of_ne hlof.symm, Function.update_self, if_pos haP]
      · show Function.update (Function.update σ.loc fl 1) lo _ lo = _
        rw [Function.update_self]
        simp only [Expr.val, Op.eval]
        rw [Function.update_of_ne hflv.symm, Function.update_of_ne hfl3.symm, h3, hv, hm]
        push_cast [Nat.cast_sub haP]; ring
      · simp [Function.update_apply, h1, h2]

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots, stage: the generic writing loop

`for i < n` whose round `j` fills the window `[outB+ob+j·len, outB+ob+(j+1)·len)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

section

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wbrLoopWr {σ : State} {r : Set ℤ} {i k : ℕ} {body : Stmt} {outB ob n len Tb T : ℕ}
    {F : ℕ → ℤ} (keep : ℕ → Prop) (hik : i ≠ k) (hkeepk : keep k)
    (lk : σ.loc k = n) (hn : (n : ℤ) ≤ lim.word)
    (round : ∀ j < n, ∀ (σ' : State) (r' : Set ℤ), σ'.loc i = j →
      (∀ y, keep y → y ≠ i → σ'.loc y = σ.loc y) →
      (∀ z, (z < outB+ob ∨ outB+ob+j*len ≤ z) → σ'.mem z = σ.mem z) → r ⊆ r' →
      IEnds lim P d body σ' r' Tb fun σ'' r'' =>
        WrR outB F (ob+j*len) len σ'.mem σ''.mem r' r'' ∧ σ''.loc i = σ'.loc i ∧
        ∀ y, keep y → y ≠ i → σ''.loc y = σ'.loc y)
    (hT : n*(1+Tb+7)+6 ≤ T) :
    IEnds lim P d (Stmt.for i (v k) body) σ r T fun σ' r' =>
      (∀ y, keep y → y ≠ i → σ'.loc y = σ.loc y) ∧ WrR outB F ob (n*len) σ.mem σ'.mem r r' := by
  refine IEnds.for (i := i) (hi := v k)
    (fun j σ' r' => (∀ y, keep y → y ≠ i → σ'.loc y = σ.loc y) ∧
      WrR outB F ob (j*len) σ.mem σ'.mem r r') n Tb ?_ ?_ (fun _ _ _ h => h) ?_ hn
    (by simp [Expr.cost]; omega)
  · exact ⟨fun y hy hyi => by simp [Function.update_apply, hyi], by simpa using WrR.zero⟩
  · rintro j σ' r' hj hc ⟨gl, gW⟩
    have := round j hj σ' r' hc gl (fun z hz => gW.1 z (by omega)) gW.2.2.1
    refine this.mono le_rfl ?_
    rintro σ'' r'' ⟨hw, hi, hl⟩
    refine ⟨hi.trans hc, fun y hy hyi => ?_, ?_⟩
    · simp [Function.update_apply, hyi, hl y hy hyi, gl y hy hyi]
    · show WrR outB F ob ((j+1)*len) σ.mem σ''.mem r r''
      rw [Nat.succ_mul]; exact gW.trans hw
  · rintro j σ' r' hj hc ⟨gl, -⟩
    exact ⟨trivial, by simp [Expr.val, gl k hkeepk (Ne.symm hik), lk], reads_reg rfl⟩

end

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The low index stage

`frontierL2W_index` from the five proved index stages.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

theorem frontierL2W_index_final : stub_pi% @APSPResearch.Frontier.frontierL2W_index.stmt := fun ps => by
  obtain ⟨S₁⟩ := frontierL2WI_setup_done ps
  obtain ⟨S₂⟩ := frontierL2WI_pairs_done ps
  obtain ⟨S₃⟩ := frontierL2WI_cols_done ps
  obtain ⟨S₄⟩ := frontierL2WI_buckets_done ps
  obtain ⟨S₅⟩ := frontierL2WI_jobs_done ps
  exact ⟨(S₁.seq (S₂.seq (S₃.seq (S₄.seq S₅)))).mapPost
    fun _ _ _ _ _ _ _ _ _ _ _ _ h => l2wIOut_indexed h⟩

end Frontier
end APSPResearch

end
