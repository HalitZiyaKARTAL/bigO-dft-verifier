import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.RingNF
import Submission.M4
import Submission.M41
import Submission.M6
import Submission.M70
import Submission.M71
import Submission.M72
import Submission.M73
import Submission.M75

set_option autoImplicit true
set_option maxHeartbeats 800000

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 builder, B1 code: the layout stage body and its callee bridges

Frame `[0,stop,stop+14]`. The body loads `s,p`, the slab width `E = hi-lo` and the shift counts
from the pass context and the plan header, computes `M = clog₄(s·p)` (`pcClog4Body`), the cutoff
and `copies = Σ_{k<cut} C(2M,k)·#L·#R` (Pascal rows, `binomBody`), lays out

```
pas = stop+14 (2M+2) | lengths (jobs) | ragged (2·cut·jobs) | hdr (7) | lay (11)
```

writes the channel cards into `lengths[0,copies)` (`selectorLowChannelCardinalityBody`), turns
them into `cut-card`, replicates them over the endpoints, zero-fills the ragged region, writes the
header (`oracleLightLowWorkspaceHeaderBody`) and the record, and returns `lay`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam Light.Sec2

noncomputable section

/-! ## Code -/

/-- `cut := ⌊2M·c/10¹⁷⌋+1` into register 11, from `M` in register 9. -/
def l2LayCutLoop : Stmt :=
  .set 11 (k 0) ;;
  .while (k 100000000000000000 *' (v 11 +' k 1) <' k 16049728942921248 *' v 9 +' k 1)
    (.set 11 (v 11 +' k 1)) ;;
  .set 11 (v 11 +' k 1)

/-- `copies := (Σ_{k<cut} C(sites,k))·tr` into register 12 (Pascal workspace at `v 2`). -/
def l2LayCopiesLoop (b : ℕ) : Stmt :=
  .set 12 (k 0) ;;
  .for 23 (v 11) (.call (b+4) [v 10,v 23,v 2] 24 ;; .set 12 (v 12 +' v 24)) ;;
  .set 12 (v 12 *' v 8)

/-- The layout registers `13..20`. -/
def l2LayAddrs : Stmt :=
  .set 13 (v 6 *' v 12) ;;
  .set 14 (v 2) ;;
  .set 15 (v 14 +' (v 10 +' k 2)) ;;
  .set 16 (v 15 +' v 13) ;;
  .set 17 ((v 11 +' v 11) *' v 13) ;;
  .set 18 (v 16 +' v 17) ;;
  .set 19 (v 18 +' k 7) ;;
  .set 20 (v 19 +' k 11)

/-- Loads and register-only layout values. -/
def l2LayLoads (b : ℕ) : Stmt :=
  .set 4 (M (v 1 +' k 5)) ;;
  .set 5 (M (v 1 +' k 6)) ;;
  .set 6 (M (v 1 +' k 10) -' M (v 1 +' k 9)) ;;
  .set 7 (M (v 1 +' k 12)) ;;
  .set 8 (M (v 7) *' M (v 7 +' k 1)) ;;
  .call (b+1) [v 4,v 5] 9 ;;
  .set 10 (v 9 +' v 9)

def l2LayPre (b : ℕ) : Stmt :=
  l2LayLoads b ;; l2LayCutLoop ;; l2LayCopiesLoop b ;; l2LayAddrs

/-- `lengths[i] := cut - lengths[i]` for `i < copies`. -/
def l2LayTrans : Stmt :=
  .for 21 (v 12) (.store (v 15 +' v 21) (v 11 -' M (v 15 +' v 21)))

/-- `lengths[copies+i] := lengths[i]` for `i < jobs-copies`. -/
def l2LayRepl : Stmt :=
  .for 22 (v 13 -' v 12) (.store ((v 15 +' v 12) +' v 22) (M (v 15 +' v 22)))

def l2LayRecExprs : List Expr :=
  [v 20,v 18,v 16,k 0,k 0,k 0,k 0,k 0,k 0,v 15,v 1]

def l2LayPost (b : ℕ) : Stmt :=
  .call (b+3) [v 15,v 10,v 11,v 8,v 14] 21 ;;
  l2LayTrans ;;
  l2LayRepl ;;
  .call (b+5) [v 16,v 17,k 0] 21 ;;
  .call (b+6) [v 18,v 6,v 12,v 11,v 10,v 8,v 16,v 15] 21 ;;
  selectorArenaEmit (v 19) 0 l2LayRecExprs ;;
  .set 0 (v 19)

def l2LayBody (b : ℕ) : Stmt := l2LayPre b ;; l2LayPost b

/-- The library: entry `0`. -/
def l2LayLib (b : ℕ) : Program :=
  [l2LayBody b,pcClog4Body,pcChooseBody,selectorLowChannelCardinalityBody (b+4) (b+5),
    binomBody,fillBody,oracleLightLowWorkspaceHeaderBody]

theorem l2LayLib_get {P : Program} {b : ℕ} (h : Installed P b (l2LayLib b)) :
    P[b+0]? = some (l2LayBody b) ∧ P[b+1]? = some pcClog4Body ∧
    P[b+3]? = some (selectorLowChannelCardinalityBody (b+4) (b+5)) ∧
    P[b+4]? = some binomBody ∧ P[b+5]? = some fillBody ∧
    P[b+6]? = some oracleLightLowWorkspaceHeaderBody := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
  · rw [h _ (by simp [l2LayLib])]; rfl

/-! ## Callee bridges -/

section Bridges

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2_clog_imeets {p s q B : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[p]? = some pcClog4Body)
    (hB : (B : ℤ) ≤ lim.word) (hB4 : 4^Nat.clog 4 (s*q) ≤ B) (hB1 : 4 ≤ B) :
    IMeets lim P p d [(s : ℤ),q] μ r (12*Nat.clog 4 (s*q)+20)
      (fun ret μ' r' => ret = (Nat.clog 4 (s*q) : ℤ) ∧ μ' = μ ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(s : ℤ),q] μ (12*Nat.clog 4 (s*q)+20)
      (fun ret μ' => ret = (Nat.clog 4 (s*q) : ℤ) ∧ μ' = μ) :=
    ⟨_,hP,pcClog4_ends hB hB4 hB1⟩
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
  intro body out t hb he
  rw [hP,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',h⟩ := oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) he
    (by intro p b h; simp at h) pcLayout_noHeap.1 r
  exact ⟨r',h,h.keeps⟩

theorem l2_binom_imeets {p L m pas : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[p]? = some binomBody)
    (std : Std lim) (hPas : pas+(L+2) ≤ lim.space) (hm : m ≤ L) (hW : ((2^L : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(L : ℤ),m,pas] μ r (30*(L+1)^2)
      (fun ret μ' r' => ret = (L.choose m : ℤ) ∧ SameOutside μ μ' pas (L+2) ∧ r ⊆ r') := by
  have hM : Meets lim P p d [(L : ℤ),m,pas] μ (30*(L+1)^2)
      (fun ret μ' => ret = (L.choose m : ℤ) ∧ SameOutside μ μ' pas (L+2)) :=
    ⟨_,hP,binom_spec std hPas hm hW⟩
  refine (IMeets.of_meets (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.1,h.1.2,h.2⟩)
  intro body out t hb he
  rw [hP,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',h,_⟩ := oracleLightBinom_initialized (ready := r) he
    (by simp [frame]) (by simp [frame]; exact_mod_cast hm)
  exact ⟨r',h,h.keeps⟩

theorem l2_card_imeets {p pB pF dst M cutoff shiftsL shiftsR pas : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hP : P[p]? = some (selectorLowChannelCardinalityBody pB pF))
    (hb : P[pB]? = some binomBody) (hf : P[pF]? = some fillBody)
    (std : Std lim) (hDepth : d < lim.depth) (hCut : cutoff ≤ Fintype.card (LowRunSite M)+1)
    (hOut : dst+selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff ≤ lim.space)
    (hPas : pas+(Fintype.card (LowRunSite M)+2) ≤ lim.space)
    (hShift : ((shiftsL*shiftsR : ℕ) : ℤ) ≤ lim.word)
    (hApart : Apart dst (selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff)
      pas (Fintype.card (LowRunSite M)+2))
    (hPow : ((2^Fintype.card (LowRunSite M) : ℕ) : ℤ) ≤ lim.word) :
    IMeets lim P p d [(dst : ℤ),(Fintype.card (LowRunSite M) : ℕ),cutoff,(shiftsL*shiftsR : ℕ),pas] μ r
      (selectorLowChannelCardinalityTime (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff)
      (fun _ μ' r' =>
        oracleLightDenseSpan r' dst
          (selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff) ∧
        (∀ c : Fin (selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff),
          μ' (dst+c.val) = (((selectorLowGradedCopyRank M cutoff shiftsL shiftsR).symm c).1.val.card : ℤ)) ∧
        SameOutside2 μ μ' dst
          (selectorLowChannelCardPrefix (Fintype.card (LowRunSite M)) (shiftsL*shiftsR) cutoff)
          pas (Fintype.card (LowRunSite M)+2) ∧ r ⊆ r') := by
  obtain ⟨out,t,final,ht,hE,hSpan,hVal,hSame⟩ :=
    oracleLightSelectorLowGradedCopyCardinality_ends (μ := μ) (ready := r) (M := M)
      (shiftsL := shiftsL) (shiftsR := shiftsR) hP hb hf std hDepth hCut hOut hPas hShift hApart hPow
  exact ⟨_,hP,out,t,final,hE,ht,hSpan,hVal,hSame,hE.keeps⟩

theorem l2_header_imeets {p free endpoints copies width sites translations ragged lengths : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (hP : P[p]? = some oracleLightLowWorkspaceHeaderBody)
    (hFit : free+7 ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hArgs : ∀ i ∈ [endpoints,copies,width,sites,translations,ragged,lengths], (i : ℤ) ≤ lim.word) :
    IMeets lim P p d [(free : ℤ),endpoints,copies,width,sites,translations,ragged,lengths] μ r 37
      (fun _ μ' r' =>
        Seg μ' free (oracleLightLowWorkspaceHeader endpoints copies width sites translations ragged lengths) ∧
        oracleLightDenseSpan r' free 7 ∧ SameOutside μ μ' free 7 ∧ r ⊆ r') := by
  obtain ⟨out,t,final,ht,hE,hSeg,hSpan,hSame⟩ :=
    oracleLightLowWorkspaceHeader_ends (P := P) (d := d) (μ := μ) (ready := r) hFit hSpace hArgs
  exact ⟨_,hP,out,t,final,hE,ht,hSeg,hSpan,hSame,hE.keeps⟩

end Bridges

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2 roots: sub-skeleton of `frontierL2WBV_roots`

* **copy** `[src, out, N, D] ↦ ·` (native S). It writes stage `0`: `out+j` gets `mem (src+j/D)` if
  `j % D = 0`, else `0`, for `j < N·D`. Time `C·(N·D+1)`.
* **stage** `[inB, outB, H, 2^t, D, rf] ↦ ·` (native M). Stage `t → t+1`: `outB+j` gets
  `l2wbrStep right D t W j` for `j < H·4^{t+1}·D`, where `W` is the stage-`t` table at `inB`
  (`12H·4^t·D` words). It is one flat loop with an odometer `(h, b', a', g)`. Each output uses
  four or five loads (`l2wbr_prog_eq`). Time `C·(H·4^{t+1}·D+1)`.

Driver body (frame `[lay, tb, w, e]`):
```
stop := M(lay+10) ; Mi := call clog4 [M(stop+5), M(stop+6)] ; T := call ceil [Mi] ; k := T-Mi ;
D := 2Mi+1 ; K := 12^k ; P12 := 12^Mi ; rf := (w = 1) ; N := K·P12 ;
call copy [tb+1, e+1, N, D] ; cur := e+1 ; H := N ; P := 1 ;
for t < Mi : (q := 12^(Mi-t-1) ; H' := K·q ; nxt := cur+H·P·P·D+1 ;
             call stage [cur, nxt, H', P, D, rf] ; cur := nxt ; H := H' ; P := 2P) ;
mem[cur-1] := cur+H·P·P·D ; return cur-1
```
Every stage leaves one free cell before its data, so the last free cell becomes the header `rb`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## The procedures -/

/-- Stage `0`: the raw table with a degree axis, `[src, out, N, D]`. -/
structure L2WBRCopy where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (src out N D : ℕ),
    oracleLightDenseSpan live src N → src+N ≤ out → out+N*D ≤ lim.space → 1 ≤ D →
    d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word → 1 ≤ lim.word →
    IMeets lim P (base+entry) d [(src : ℤ),(out : ℤ),(N : ℤ),(D : ℤ)] mem live (C*(N*D+1))
      fun _ μ' live' => live ⊆ live' ∧ (∀ z, (z < out ∨ out+N*D ≤ z) → μ' z = mem z) ∧
        oracleLightDenseSpan live' out (N*D) ∧
        ∀ j < N*D, μ' (out+j) = if j % D = 0 then mem (src+j/D) else 0

/-- One Yates stage `t → t+1`, `[inB, outB, H, 2^t, D, rf]`. -/
structure L2WBRStage where
  lib : ℕ → Program
  entry : ℕ
  C : ℕ
  depth : ℕ
  spec : ∀ (base : ℕ) (P : Program), Installed P base (lib base) →
    ∀ (lim : Limits) (d : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) (right : Bool) (t H D inB outB : ℕ)
      (W : ℕ → ℤ),
    (∀ j < 12*H*4^t*D, mem (inB+j) = W j) → oracleLightDenseSpan live inB (12*H*4^t*D) →
    (∀ j < 12*H*4^t*D, 8*|W j| ≤ lim.word) →
    inB+12*H*4^t*D ≤ outB → outB+H*4^(t+1)*D ≤ lim.space → 1 ≤ D →
    d+depth ≤ lim.depth → (lim.space : ℤ) ≤ lim.word → 64 ≤ lim.word →
    IMeets lim P (base+entry) d [(inB : ℤ),(outB : ℤ),(H : ℤ),((2^t : ℕ) : ℤ),(D : ℤ),
        (if right then 1 else 0)] mem live (C*(H*4^(t+1)*D+1))
      fun _ μ' live' => live ⊆ live' ∧ (∀ z, (z < outB ∨ outB+H*4^(t+1)*D ≤ z) → μ' z = mem z) ∧
        oracleLightDenseSpan live' outB (H*4^(t+1)*D) ∧
        ∀ j < H*4^(t+1)*D, μ' (outB+j) = l2wbrStep right D t W j

/-! ## The parts -/

set_option linter.unusedVariables false in
/-- (copy, native S) -/
def frontierL2WBR_copy.stmt (_ : Nonempty L2WBRCopy) :
    Prop := True

set_option linter.unusedVariables false in
/-- (stage, native M) -/
def frontierL2WBR_stage.stmt (_ : Nonempty L2WBRStage) :
    Prop := True

/-! ## Glue -/

/-- `M` from the parameters `[n, U, s, p]`. -/
def l2wbrMid (pars : List ℕ) : ℕ := Nat.clog 4 (parS pars*parP pars)

/-- `k` from the parameters. -/
def l2wbrOut (pars : List ℕ) : ℕ := ⌈(10107/1000 : ℝ)*((l2wbrMid pars : ℕ) : ℝ)⌉₊-l2wbrMid pars

theorem l2wbrMid_eq (x : OracleInst) (hp : 0 < x.p) : l2wbrMid (foldedScratchOracleTask.pars x) = mid x hp := rfl
theorem l2wbrOut_eq (x : OracleInst) (hp : 0 < x.p) :
    l2wbrOut (foldedScratchOracleTask.pars x) = outer x hp := rfl

def l2wbrDriver (pClog pCeil pCopy pStage : ℕ) : Stmt :=
  .set 4 (M (v 0 +' k 10)) ;;
  .call pClog [M (v 4 +' k 5), M (v 4 +' k 6)] 5 ;;
  .call pCeil [v 5] 6 ;; .set 6 (v 6 -' v 5) ;;
  .set 7 (v 5 +' v 5 +' k 1) ;;
  .set 8 (k 1) ;; Stmt.for 9 (v 6) (.set 8 (v 8 *' k 12)) ;;
  .set 10 (k 1) ;; Stmt.for 9 (v 5) (.set 10 (v 10 *' k 12)) ;;
  .ite (v 2 =' k 1) (.set 11 (k 1)) (.set 11 (k 0)) ;;
  .set 12 (v 8 *' v 10) ;;
  .call pCopy [v 1 +' k 1, v 3 +' k 1, v 12, v 7] 13 ;;
  .set 14 (v 3 +' k 1) ;; .set 15 (v 12) ;; .set 16 (k 1) ;;
  Stmt.for 17 (v 5)
    (.set 18 (k 1) ;; Stmt.for 19 (v 5 -' v 17 -' k 1) (.set 18 (v 18 *' k 12)) ;;
     .set 18 (v 8 *' v 18) ;;
     .set 20 (v 14 +' v 15 *' v 16 *' v 16 *' v 7 +' k 1) ;;
     .call pStage [v 14, v 20, v 18, v 16, v 7, v 11] 13 ;;
     .set 14 (v 20) ;; .set 15 (v 18) ;; .set 16 (v 16 +' v 16)) ;;
  .store (v 14 -' k 1) (v 14 +' v 15 *' v 16 *' v 16 *' v 7) ;;
  .set 0 (v 14 -' k 1)

set_option linter.unusedVariables false in
/-- (glue) The roots procedure from copy and stage. -/
def frontierL2WBV_roots_of.stmt (ps : PlanStage) (hC : Nonempty L2WBRCopy) (hS : Nonempty L2WBRStage) (_ :
    Nonempty (L2WBVRoots ps)) :
    Prop := True


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, buckets: the code loop and the break scan
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem ESR.args {lim : Limits} {σ : State} {r : Set ℤ} {es : List Expr} {zs : List ℤ}
    (h : List.Forall₂ (ESR lim σ r) es zs) :
    (∀ e ∈ es, e.Safe lim σ) ∧ es.map (·.val σ) = zs ∧
      ∀ e ∈ es, OracleNativeExpressionReads σ r e := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨a1,a2,a3⟩ := ih
    refine ⟨?_,?_,?_⟩
    · intro e he; simp only [List.mem_cons] at he; rcases he with rfl|he; exact h.1; exact a1 e he
    · simp only [List.map_cons,h.2.1,a2]
    · intro e he; simp only [List.mem_cons] at he; rcases he with rfl|he; exact h.2.2; exact a3 e he

namespace L2wbkCfg

variable (c : L2wbkCfg)

/-- The bits of the code of pair `q` in round `τ`. -/
def word (μ : ℕ → ℤ) (τ q : ℕ) : Fin c.T → Bool :=
  (walshWordIndex c.T).symm ⟨c.cd μ τ q % 2^c.T,Nat.mod_lt _ (by positivity)⟩

theorem word_index {μ : ℕ → ℤ} {live : Set ℤ} (h : c.TabOk μ live) {τ q : ℕ} (hτ : τ < 4*c.k)
    (hq : q < c.N) : (walshWordIndex c.T (c.word μ τ q)).val = c.cd μ τ q := by
  simp only [word,Equiv.apply_symm_apply]
  exact Nat.mod_eq_of_lt (c.cd_lt h hτ hq)


/-- Layout facts. -/
theorem lay_facts {lim : Limits} (ok : c.Ok lim) :
    c.bt = c.fr+c.T ∧ c.dig = c.bt+12*c.k ∧ c.P0 = c.dig+c.N*c.T ∧ c.Z = 3*c.N+4 ∧
    c.top = c.P0+4*c.k*c.Z ∧ c.top+8 ≤ lim.space ∧ (lim.space : ℤ) ≤ lim.word ∧
    c.S = 4+4*c.k ∧ c.T = 80*c.b ∧ c.N = c.n*c.n :=
  ⟨rfl,rfl,rfl,rfl,rfl,ok.room,ok.space,rfl,rfl,rfl⟩

theorem word_le {lim : Limits} (ok : c.Ok lim) {z : ℕ} (hz : z ≤ lim.space) : (z : ℤ) ≤ lim.word := by
  have : (z : ℤ) ≤ lim.space := by exact_mod_cast hz
  have := ok.space
  omega

end L2wbkCfg

section Codes

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wbkCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

/-- The invariant of the code loop. -/
def L2wbkCodesInv (c : L2wbkCfg) (μ0 : ℕ → ℤ) (τ : ℕ) (σ0 : State) (r0 : Set ℤ) (j : ℕ) (σ : State)
    (r : Set ℤ) : Prop :=
  (∀ y, y ≠ 18 → y ≠ 19 → σ.loc y = σ0.loc y) ∧
  (∀ z, (z < c.dig ∨ c.dig+c.N*c.T ≤ z) → σ.mem z = σ0.mem z) ∧
  (∀ q < j, ∀ i : Fin c.T, σ.mem (c.dig+q*c.T+i.val) = (if c.word μ0 τ q i then 1 else 0) ∧
    ((c.dig+q*c.T+i.val : ℕ) : ℤ) ∈ r) ∧ r0 ⊆ r

theorem l2wbkCE_cost (qe : Expr) : (l2wbkCE qe).cost = 5*qe.cost+49 := by
  simp only [l2wbkCE,l2wbkRow,Expr.cost]; ring

set_option maxHeartbeats 4000000 in
theorem l2wbkCodes_iends {base τ : ℕ} {σ : State} {r : Set ℤ} (ok : c.Ok lim)
    (tab : c.TabOk μ0 live0) (hR : c.Regs σ) (h17 : σ.loc 17 = τ) (hτ : τ < 4*c.k)
    (hBits : P[base+3]? = some walshPackedSelectorBitsBody) (hd : d < lim.depth)
    (hmem : ∀ z < c.fr, σ.mem z = μ0 z) (hlive : live0 ⊆ r)
    (hpow : ∀ i < c.T, σ.mem (c.fr+i) = ((2^i : ℕ) : ℤ))
    (hpowL : OracleWalshInitializedRange r c.fr c.T) :
    IEnds lim P d (l2wbkCodes base) σ r (c.N*(75*c.T+100)+10)
      (fun σ' r' => L2wbkCodesInv c μ0 τ σ r c.N σ' r') := by
  obtain ⟨hbt,hdg,hP0,hZ,htop,hroom,hsw,hS,hT,hN⟩ := c.lay_facts ok
  have hNT : c.dig+c.N*c.T ≤ c.top := by omega
  have hTw : ((2^c.T : ℕ) : ℤ) ≤ lim.word := ok.pow
  have hTlt : c.T < 2^c.T := Nat.lt_two_pow_self
  have hTw' : (c.T : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hTlt.le) hTw
  have hNle : c.N ≤ c.N*c.T := Nat.le_mul_of_pos_right _ (by have := ok.b1; omega)
  unfold l2wbkCodes
  refine IEnds.forVar (L2wbkCodesInv c μ0 τ σ r) c.N (fun _ => 75*c.T+90) ?_ ?_
    (fun σ' r' _ h => h) ?_ (c.word_le ok (by omega)) ?_
  · refine ⟨fun y h1 _ => by simp [Function.update_apply,h1],fun z _ => rfl,
      fun q hq => absurd hq (Nat.not_lt_zero _),le_rfl⟩
  · intro j σ' r' hj h18 hI
    obtain ⟨i1,i2,i3,i4⟩ := hI
    have hR' : c.Regs σ' := hR.of_loc fun y hy => by
      simp only [L2wbkCfg.regSet,List.mem_cons,List.not_mem_nil,or_false] at hy
      exact i1 y (by omega) (by omega)
    have h17' : σ'.loc 17 = τ := by rw [i1 17 (by omega) (by omega)]; exact h17
    have hmem' : ∀ z < c.fr, σ'.mem z = μ0 z := fun z hz => by
      rw [i2 z (Or.inl (by omega))]; exact hmem z hz
    have hjN := Nat.mul_le_mul_right c.T (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at hjN
    have hq : ESR lim σ' r' (v 18) (j : ℤ) := ESR.var h18
    have hCE := l2wbkCE_esr hR' h17' hτ hq hj ok tab hmem' (hlive.trans i4)
    have hIdx := c.word_index tab hτ hj
    have hdst : ESR lim σ' r' (v 27 +' v 18 *' v 13) ((c.dig+j*c.T : ℕ) : ℤ) :=
      ESR.addN (ESR.var hR'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2) (ESR.mulN hq
        (ESR.var hR'.2.2.2.2.2.2.2.2.2.2.2.1) (c.word_le ok (by omega))) (c.word_le ok (by omega))
    have hargs := ESR.args (List.Forall₂.cons (hIdx ▸ hCE : ESR lim σ' r' (l2wbkCE (v 18))
        ((walshWordIndex c.T (c.word μ0 τ j)).val : ℤ))
      (List.Forall₂.cons (ESR.var hR'.2.1 : ESR lim σ' r' (v 2) (c.fr : ℤ))
      (List.Forall₂.cons hdst (List.Forall₂.cons
        (ESR.var hR'.2.2.2.2.2.2.2.2.2.2.2.1 : ESR lim σ' r' (v 13) (c.T : ℤ)) List.Forall₂.nil))))
    have hpow' : ∀ i < c.T, σ'.mem (c.fr+i) = ((2^i : ℕ) : ℤ) := fun i hi => by
      rw [i2 _ (Or.inl (by omega))]; exact hpow i hi
    refine IEnds.call (x := 19) (l2wbk_bits_imeets (d := d+1) (r := r') (c.word μ0 τ j) hBits hpow'
      (hpowL.mono i4) (by omega) (by omega) (Or.inl (by omega)) hsw (by have := ok.big; omega) hTw)
      hargs.1 hargs.2.1 hargs.2.2 hd ?_ ?_
    · simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,l2wbkCE_cost,Expr.cost,
        walshPackedSelectorBitsTime]
      omega
    · rintro ret μ' r'' ⟨w1,w2,w3,w4⟩
      refine ⟨by simp [Function.update_apply,h18],?_,?_,?_,i4.trans w3⟩
      · intro y h1 h2
        simp only [Function.update_apply]
        rw [if_neg h1,if_neg h2]
        exact i1 y h1 h2
      · intro z hz
        change μ' z = σ.mem z
        rw [w2 z (by rcases hz with hz|hz <;> [exact Or.inl (by omega); exact Or.inr (by omega)])]
        exact i2 z hz
      · intro q hq i
        change μ' _ = _ ∧ _
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq|rfl
        · have hqT := Nat.mul_le_mul_right c.T (Nat.succ_le_of_lt hq)
          rw [Nat.succ_mul] at hqT
          rw [w2 _ (Or.inl (by have := i.isLt; omega))]
          exact ⟨(i3 q hq i).1,w3 (i3 q hq i).2⟩
        · refine ⟨?_,?_⟩
          · rw [w1 i]; simp [walshLocatorBitWord]
          · have := w4 i.val (by omega) (by exact_mod_cast i.isLt)
            push_cast; exact this
  · rintro j σ' r' hj h18 ⟨i1,-,-,-⟩
    refine ⟨trivial,?_,trivial⟩
    simp only [Expr.val]; rw [i1 6 (by omega) (by omega)]; exact hR.2.2.2.2.2.1
  · simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Expr.cost]
    have : c.N*(1+(75*c.T+90)+7) ≤ c.N*(75*c.T+100) := Nat.mul_le_mul_left _ (by omega)
    omega

end Codes

end
end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section Scan

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wbkCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

/-- The sorted codes of round `τ`. -/
def l2wbkF (c : L2wbkCfg) (μ0 : ℕ → ℤ) (τ : ℕ) (π : List ℕ) (i : ℕ) : ℕ := c.cd μ0 τ (π.getD i 0)

/-- The invariant of the scan loop. -/
def L2wbkScanInv (c : L2wbkCfg) (f : ℕ → ℕ) (op : ℕ) (σ0 : State) (r0 : Set ℤ) (j : ℕ) (σ : State)
    (r : Set ℤ) : Prop :=
  (∀ y, y ≠ 24 → y ≠ 25 → σ.loc y = σ0.loc y) ∧ σ.loc 24 = ((l2wBrk f j).length : ℤ) ∧
  (∀ z, (z < op ∨ op+c.N+1 ≤ z) → σ.mem z = σ0.mem z) ∧
  (∀ b (h : b < (l2wBrk f j).length), σ.mem (op+b) = ((l2wBrk f j)[b] : ℤ) ∧
    ((op+b : ℕ) : ℤ) ∈ r) ∧ r0 ⊆ r

theorem l2wbk_permload_esr {σ : State} {r : Set ℤ} {pp i : ℕ} {π : List ℕ} {e : Expr}
    (he : ESR lim σ r e ((pp+i : ℕ) : ℤ)) (hi : i < π.length) (hseg : SegN σ.mem pp π)
    (hL : OracleWalshInitializedRange r pp π.length) (hsp : pp+π.length ≤ lim.space) :
    ESR lim σ r (M e) ((π.getD i 0 : ℕ) : ℤ) := by
  refine ESR.load he (by omega) ?_ ?_
  · rw [List.getD_eq_getElem _ _ hi]; exact hseg.getElem hi
  · have := hL i (by omega) (by exact_mod_cast hi); push_cast; exact this

set_option maxHeartbeats 8000000 in
theorem l2wbkScan_iends {τ : ℕ} {π : List ℕ} {σ : State} {r : Set ℤ} (ok : c.Ok lim)
    (tab : c.TabOk μ0 live0) (hR : c.Regs σ) (h17 : σ.loc 17 = τ) (hτ : τ < 4*c.k)
    (h20 : σ.loc 20 = c.perm τ) (h23 : σ.loc 23 = c.off τ)
    (hmem : ∀ z < c.fr, σ.mem z = μ0 z) (hlive : live0 ⊆ r)
    (hlen : π.length = c.N) (hlt : ∀ i ∈ π, i < c.N) (hseg : SegN σ.mem (c.perm τ) π)
    (hpl : OracleWalshInitializedRange r (c.perm τ) c.N) :
    IEnds lim P d l2wbkScan σ r (c.N*200+40) (fun σ' r' =>
      (∀ y, y ≠ 24 → y ≠ 25 → σ'.loc y = σ.loc y) ∧
      σ'.loc 24 = ((l2wBrk (l2wbkF c μ0 τ π) (c.N-1)).length : ℤ) ∧
      (∀ z, (z < c.off τ ∨ c.off τ+c.N+1 ≤ z) → σ'.mem z = σ.mem z) ∧
      (∀ b ≤ (l2wBrk (l2wbkF c μ0 τ π) (c.N-1)).length,
        σ'.mem (c.off τ+b) = (l2wOff (l2wBrk (l2wbkF c μ0 τ π) (c.N-1)) c.N b : ℤ) ∧
        ((c.off τ+b : ℕ) : ℤ) ∈ r') ∧ r ⊆ r') := by
  obtain ⟨hbt,hdg,hP0,hZ,htop,hroom,hsw,hS,hT,hN⟩ := c.lay_facts ok
  have hN1 : 1 ≤ c.N := by have := ok.n1; rw [hN]; nlinarith
  have hτZ : (τ+1)*c.Z ≤ 4*c.k*c.Z := Nat.mul_le_mul_right _ (by omega)
  have hpp : c.perm τ = c.P0+τ*c.Z := rfl
  have hopp : c.off τ = c.perm τ+2*c.N+3 := rfl
  have hopE : c.off τ+c.N+1 ≤ c.top := by rw [Nat.succ_mul] at hτZ; omega
  have hfr : c.fr ≤ c.perm τ := by omega
  have hbig := ok.big
  have hBrkLen : ∀ j, (l2wBrk (l2wbkF c μ0 τ π) j).length ≤ j+1 := l2wBrk_length_le
  have hW : ∀ z ≤ lim.space, (z : ℤ) ≤ lim.word := fun z hz => c.word_le ok hz
  have hk1 : ESR lim σ r (k 1) ((1 : ℕ) : ℤ) := ESR.const (hW 1 (by omega))
  unfold l2wbkScan
  -- off[0] := 0
  refine IEnds.storeThen (c.off τ) 0 trivial (by simp [Expr.val,h23]) (by simp [Expr.Safe]; omega)
    (by simp [Expr.val]) (by omega) trivial trivial (by simp [Expr.cost]) ?_
  refine IEnds.setThen 1 (by simp [Expr.Safe]; omega) (by simp [Expr.val]) trivial
    (by simp [Expr.cost]) ?_
  set σ1 : State := { loc := Function.update σ.loc 24 1, mem := Function.update σ.mem (c.off τ) 0 }
    with hσ1
  have hσ1l : ∀ y, y ≠ 24 → σ1.loc y = σ.loc y := fun y hy => by
    rw [hσ1]; exact Function.update_of_ne hy _ _
  have hσ1m : ∀ z, z ≠ c.off τ → σ1.mem z = σ.mem z := fun z hz => by
    rw [hσ1]; exact Function.update_of_ne hz _ _
  refine IEnds.seq (Q₁ := L2wbkScanInv c (l2wbkF c μ0 τ π) (c.off τ) σ1 (insert ((c.off τ : ℕ) : ℤ) r)
    (c.N-1)) ((c.N-1)*175+8) ?_ ?_ (by simp only [Expr.cost]; omega)
  · refine IEnds.forVar (L2wbkScanInv c (l2wbkF c μ0 τ π) (c.off τ) σ1
      (insert ((c.off τ : ℕ) : ℤ) r)) (c.N-1) (fun _ => 165) ?_ ?_ (fun σ' r' _ h => h) ?_
      (hW _ (by omega)) ?_
    · refine ⟨fun y h1 h2 => Function.update_of_ne h2 _ _,?_,fun z _ => rfl,?_,le_rfl⟩
      · show Function.update σ1.loc 25 0 24 = _
        rw [Function.update_of_ne (by omega),hσ1]; simp [l2wBrk]
      · intro b hb
        simp only [l2wBrk,List.length_singleton] at hb
        obtain rfl : b = 0 := by omega
        show σ1.mem (c.off τ+0) = _ ∧ _
        rw [hσ1]; simp [l2wBrk]
    · intro j σ' r' hj h25 hI
      obtain ⟨i1,i24,i2,i3,i4⟩ := hI
      have hloc : ∀ y, y ≠ 24 → y ≠ 25 → σ'.loc y = σ.loc y := fun y h1 h2 => by
        rw [i1 y h1 h2,hσ1l y h1]
      have hR' : c.Regs σ' := hR.of_loc fun y hy => by
        simp only [L2wbkCfg.regSet,List.mem_cons,List.not_mem_nil,or_false] at hy
        exact hloc y (by omega) (by omega)
      have h17' : σ'.loc 17 = τ := by rw [hloc 17 (by omega) (by omega)]; exact h17
      have h20' : σ'.loc 20 = c.perm τ := by rw [hloc 20 (by omega) (by omega)]; exact h20
      have h23' : σ'.loc 23 = c.off τ := by rw [hloc 23 (by omega) (by omega)]; exact h23
      have hmemσ : ∀ z, z < c.off τ → σ'.mem z = σ.mem z := fun z hz => by
        rw [i2 z (Or.inl hz),hσ1m z (by omega)]
      have hmem' : ∀ z < c.fr, σ'.mem z = μ0 z := fun z hz => by
        rw [hmemσ z (by omega)]; exact hmem z hz
      have hseg' : SegN σ'.mem (c.perm τ) π := fun i hi => by
        have : i < c.N := by simpa [hlen] using hi
        rw [hmemσ _ (by omega)]; exact hseg i hi
      have hr' : r ⊆ r' := (Set.subset_insert _ _).trans i4
      have hpl' : OracleWalshInitializedRange r' (c.perm τ) π.length := by
        rw [hlen]; exact hpl.mono hr'
      have hsp : c.perm τ+π.length ≤ lim.space := by omega
      have hj1 : j+1 < π.length := by omega
      have hk1' : ESR lim σ' r' (k 1) ((1 : ℕ) : ℤ) := ESR.const (hW 1 (by omega))
      have hA1 : ESR lim σ' r' (v 20 +' v 25 +' k 1) ((c.perm τ+(j+1) : ℕ) : ℤ) :=
        ESR.addN (za := c.perm τ+j) (zb := 1)
          (ESR.addN (za := c.perm τ) (zb := j) (ESR.var h20') (ESR.var h25) (hW _ (by omega))) hk1'
          (hW _ (by omega))
      have hA0 : ESR lim σ' r' (v 20 +' v 25) ((c.perm τ+j : ℕ) : ℤ) :=
        ESR.addN (za := c.perm τ) (zb := j) (ESR.var h20') (ESR.var h25) (hW _ (by omega))
      have hq1 := l2wbk_permload_esr hA1 hj1 hseg' hpl' hsp
      have hq0 := l2wbk_permload_esr hA0 (by omega) hseg' hpl' hsp
      have hgl : ∀ i < π.length, π.getD i 0 < c.N := fun i hi => by
        rw [List.getD_eq_getElem _ _ hi]; exact hlt _ (List.getElem_mem hi)
      have hC1 := l2wbkCE_esr hR' h17' hτ hq1 (hgl _ hj1) ok tab hmem' (hlive.trans hr')
      have hC0 := l2wbkCE_esr hR' h17' hτ hq0 (hgl _ (by omega)) ok tab hmem' (hlive.trans hr')
      have hc1c : (l2wbkCE (M (v 20 +' v 25 +' k 1))).cost = 79 := by
        simp only [l2wbkCE_cost,Expr.cost]
      have hc0c : (l2wbkCE (M (v 20 +' v 25))).cost = 69 := by
        simp only [l2wbkCE_cost,Expr.cost]
      have hLj := hBrkLen j
      unfold l2wbkScanStep
      refine IEnds.ite ⟨hC1.1,hC0.1⟩ ⟨hC1.2.2,hC0.2.2⟩ ?_ ?_
        (by simp only [Cond.cost,hc1c,hc0c]; omega)
      · intro hc
        have hfe : l2wbkF c μ0 τ π (j+1) = l2wbkF c μ0 τ π j := by
          have : (c.cd μ0 τ (π.getD (j+1) 0) : ℤ) = c.cd μ0 τ (π.getD j 0) := by
            have := hc; simp only [Cond.Holds] at this; rw [hC1.2.1,hC0.2.1] at this; exact this
          exact_mod_cast this
        have hB : l2wBrk (l2wbkF c μ0 τ π) (j+1) = l2wBrk (l2wbkF c μ0 τ π) j := by
          rw [l2wBrk_succ,if_pos hfe,List.append_nil]
        refine IEnds.skip ⟨h25,?_⟩
        simp only [L2wbkScanInv]
        rw [hB]
        refine ⟨fun y h1 h2 => ?_,?_,i2,i3,i4⟩
        · show Function.update σ'.loc 25 _ y = _
          rw [Function.update_of_ne h2]; exact i1 y h1 h2
        · show Function.update σ'.loc 25 _ 24 = _
          rw [Function.update_of_ne (by omega)]; exact i24
      · intro hc
        have hfe : ¬ l2wbkF c μ0 τ π (j+1) = l2wbkF c μ0 τ π j := by
          intro h; apply hc; simp only [Cond.Holds]; rw [hC1.2.1,hC0.2.1]; exact_mod_cast h
        have hB : l2wBrk (l2wbkF c μ0 τ π) (j+1) = l2wBrk (l2wbkF c μ0 τ π) j ++ [j+1] := by
          rw [l2wBrk_succ,if_neg hfe]
        generalize hL : l2wBrk (l2wbkF c μ0 τ π) j = L at i24 i3 hB hLj
        have hS1 : ESR lim σ' r' (v 23 +' v 24) ((c.off τ+L.length : ℕ) : ℤ) :=
          ESR.addN (ESR.var h23') (ESR.var i24) (hW _ (by omega))
        have hS2 : ESR lim σ' r' (v 25 +' k 1) ((j+1 : ℕ) : ℤ) :=
          ESR.addN (ESR.var h25) hk1' (hW _ (by omega))
        refine IEnds.storeThen (c.off τ+L.length) ((j+1 : ℕ) : ℤ) hS1.1 hS1.2.1 hS2.1 hS2.2.1
          (by omega) hS1.2.2 hS2.2.2 (by simp only [Cond.cost,hc1c,hc0c,Expr.cost]; omega) ?_
        have hS3 : ESR lim { σ' with mem := Function.update σ'.mem (c.off τ+L.length) ((j+1 : ℕ) : ℤ) }
            (insert ((c.off τ+L.length : ℕ) : ℤ) r') (v 24 +' k 1) ((L.length+1 : ℕ) : ℤ) :=
          ESR.addN (ESR.var i24) (ESR.const (hW 1 (by omega))) (hW _ (by omega))
        refine IEnds.set hS3.1 hS3.2.2 (by simp only [Cond.cost,hc1c,hc0c,Expr.cost]; omega) ?_
        rw [hS3.2.1]
        refine ⟨(Function.update_of_ne (show (25:ℕ) ≠ 24 by omega) (((L.length+1 : ℕ) : ℤ))
          σ'.loc).trans h25,?_⟩
        simp only [L2wbkScanInv]
        rw [hB]
        refine ⟨fun y h1 h2 => ?_,?_,fun z hz => ?_,fun b hb => ?_,
          i4.trans (Set.subset_insert _ _)⟩
        · exact (Function.update_of_ne h2 _ _).trans ((Function.update_of_ne h1 _ _).trans (i1 y h1 h2))
        · refine (Function.update_of_ne (show (24:ℕ) ≠ 25 by omega) _ _).trans
            ((Function.update_self _ _ _).trans ?_)
          simp
        · exact (Function.update_of_ne (by omega) _ _).trans (i2 z hz)
        · simp only [List.length_append,List.length_singleton] at hb
          rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hb|rfl
          · refine ⟨(Function.update_of_ne (by omega) _ _).trans ?_,
              Set.mem_insert_of_mem _ (i3 b hb).2⟩
            rw [List.getElem_append_left hb]; exact (i3 b hb).1
          · refine ⟨(Function.update_self _ _ _).trans ?_,Set.mem_insert _ _⟩
            simp
    · rintro j σ' r' hj h25 ⟨i1,-⟩
      have h6 : σ'.loc 6 = ((c.N : ℕ) : ℤ) := by
        rw [i1 6 (by omega) (by omega),hσ1l 6 (by omega)]; exact hR.2.2.2.2.2.1
      have := ESR.subN (r := r') (ESR.var h6) (ESR.const (hW 1 (by omega))) hN1 (hW _ (by omega))
      exact ⟨this.1,this.2.1,this.2.2⟩
    · simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Expr.cost]
      have : (c.N-1)*(3+165+7) = (c.N-1)*175 := by ring
      omega
  · rintro σ' r' ⟨i1,i24,i2,i3,i4⟩
    have hloc : ∀ y, y ≠ 24 → y ≠ 25 → σ'.loc y = σ.loc y := fun y h1 h2 => by
      rw [i1 y h1 h2,hσ1l y h1]
    have h23' : σ'.loc 23 = c.off τ := by rw [hloc 23 (by omega) (by omega)]; exact h23
    have h6 : σ'.loc 6 = ((c.N : ℕ) : ℤ) := by
      rw [hloc 6 (by omega) (by omega)]; exact hR.2.2.2.2.2.1
    have hLl := hBrkLen (c.N-1)
    generalize hL : l2wBrk (l2wbkF c μ0 τ π) (c.N-1) = L at i24 i3 hLl ⊢
    have hS1 : ESR lim σ' r' (v 23 +' v 24) ((c.off τ+L.length : ℕ) : ℤ) :=
      ESR.addN (ESR.var h23') (ESR.var i24) (hW _ (by omega))
    refine IEnds.store hS1.1 trivial ?_ hS1.2.2 trivial (by simp only [Expr.cost]; omega) ?_
    · rw [hS1.2.1]; exact ⟨by positivity,by exact_mod_cast (show c.off τ+L.length < lim.space by omega)⟩
    rw [hS1.2.1]
    simp only [Expr.val,h6,Int.toNat_natCast]
    refine ⟨fun y h1 h2 => hloc y h1 h2,i24,fun z hz => ?_,fun b hb => ?_,
      (Set.subset_insert _ _).trans (i4.trans (Set.subset_insert _ _))⟩
    · rw [Function.update_of_ne (by omega),i2 z hz,hσ1m z (by omega)]
    · rcases Nat.lt_or_ge b L.length with hb'|hb'
      · rw [Function.update_of_ne (by omega),l2wOff_lt_of hb']
        exact ⟨(i3 b hb').1,Set.mem_insert_of_mem _ (i3 b hb').2⟩
      · obtain rfl : b = L.length := by omega
        simp [l2wOff_len]

end Scan

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, buckets: one round and the round loop
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The facts of round `τ` in memory: the sorted permutation at `perm τ`, the offsets at
`off τ`, the header at `bt+3τ`. -/
def L2wbkHdrOk (c : L2wbkCfg) (μ0 : ℕ → ℤ) (τ : ℕ) (mem : ℕ → ℤ) (live : Set ℤ) : Prop :=
  ∃ π : List ℕ, π.Perm (List.range c.N) ∧ SegN mem (c.perm τ) π ∧
    (π.map (c.cd μ0 τ)).Pairwise (· ≤ ·) ∧ OracleWalshInitializedRange live (c.perm τ) c.N ∧
    mem (c.bt+3*τ) = (c.perm τ : ℤ) ∧
    mem (c.bt+3*τ+1) = ((l2wBrk (l2wbkF c μ0 τ π) (c.N-1)).length : ℤ) ∧
    mem (c.bt+3*τ+2) = (c.off τ : ℤ) ∧
    (∀ i < 3, ((c.bt+3*τ+i : ℕ) : ℤ) ∈ live) ∧
    ∀ b ≤ (l2wBrk (l2wbkF c μ0 τ π) (c.N-1)).length,
      mem (c.off τ+b) = (l2wOff (l2wBrk (l2wbkF c μ0 τ π) (c.N-1)) c.N b : ℤ) ∧
      ((c.off τ+b : ℕ) : ℤ) ∈ live

theorem l2wbk_brk_len_le {c : L2wbkCfg} (f : ℕ → ℕ) (hN : 1 ≤ c.N) :
    (l2wBrk f (c.N-1)).length ≤ c.N := by
  have := l2wBrk_length_le (f := f) (c.N-1); omega

theorem L2wbkHdrOk.transport {c : L2wbkCfg} {μ0 : ℕ → ℤ} {τ : ℕ} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} (h : L2wbkHdrOk c μ0 τ mem live) (hN : 1 ≤ c.N)
    (hh : ∀ i < 3, mem' (c.bt+3*τ+i) = mem (c.bt+3*τ+i))
    (hz : ∀ z, c.perm τ ≤ z → z < c.perm τ+c.Z → mem' z = mem z) (hl : live ⊆ live') :
    L2wbkHdrOk c μ0 τ mem' live' := by
  obtain ⟨π,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  have hlen : π.length = c.N := by simpa using h1.length_eq
  have hLl := l2wbk_brk_len_le (c := c) (l2wbkF c μ0 τ π) hN
  have hZ : c.Z = 3*c.N+4 := rfl
  have hoff : c.off τ = c.perm τ+2*c.N+3 := rfl
  refine ⟨π,h1,fun i hi => ?_,h3,h4.mono hl,?_,?_,?_,fun i hi => hl (h8 i hi),fun b hb => ?_⟩
  · have : i < c.N := by simpa [hlen] using hi
    rw [hz _ (by omega) (by omega)]; exact h2 i hi
  · have := hh 0 (by omega); simp only [Nat.add_zero] at this; rw [this]; exact h5
  · rw [hh 1 (by omega)]; exact h6
  · rw [hh 2 (by omega)]; exact h7
  · rw [hz _ (by omega) (by omega)]; exact ⟨(h9 b hb).1,hl (h9 b hb).2⟩

/-- The invariant of the round loop. -/
def L2wbkTauInv (c : L2wbkCfg) (μ0 : ℕ → ℤ) (live0 : Set ℤ) (σ0 : State) (τ : ℕ) (σ : State)
    (r : Set ℤ) : Prop :=
  c.Regs σ ∧ (∀ y < 17, σ.loc y = σ0.loc y) ∧
  (∀ i < c.T, σ.mem (c.fr+i) = ((2^i : ℕ) : ℤ)) ∧
  OracleWalshInitializedRange r c.fr c.T ∧ (∀ z < c.fr, σ.mem z = μ0 z) ∧ live0 ⊆ r ∧
  (∀ τ' < τ, L2wbkHdrOk c μ0 τ' σ.mem r)

/-- The time of one round. -/
def l2wbkRoundTime (c : L2wbkCfg) : ℕ := c.N*(160*c.T+400)+220*c.T+400

section Round

variable {lim : Limits} {P : Program} {d : ℕ} {c : L2wbkCfg} {μ0 : ℕ → ℤ} {live0 : Set ℤ}

theorem IEnds.storeVB {σ : State} {r : Set ℤ} {T : ℕ} {a e : Expr} {Q : State → Set ℤ → Prop}
    (b : ℕ) (z : ℤ) (ha : a.Safe lim σ) (hav : a.val σ = b) (he : e.Safe lim σ) (hev : e.val σ = z)
    (hb : b < lim.space) (hra : OracleNativeExpressionReads σ r a)
    (hre : OracleNativeExpressionReads σ r e) (hT : a.cost+e.cost+1 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem b z } (insert (b : ℤ) r)) :
    IEnds lim P d (.store a e) σ r T Q := by
  refine IEnds.store ha he ?_ hra hre hT ?_
  · rw [hav]; exact ⟨Int.natCast_nonneg b,by exact_mod_cast hb⟩
  · rw [hav,hev,Int.toNat_natCast]; exact h

set_option maxHeartbeats 16000000 in
theorem l2wbkRound_iends {base τ : ℕ} {σ0 σ : State} {r : Set ℤ} (ok : c.Ok lim)
    (tab : c.TabOk μ0 live0) (hτ : τ < 4*c.k)
    (hBits : P[base+3]? = some walshPackedSelectorBitsBody)
    (hRadix : P[base+4]? = some (selectorGoodCatalogRadixBody (base+5) (base+6)))
    (hCount : P[base+5]? = some countSortBody) (hCopy : P[base+6]? = some copyBody)
    (hd : d+1 < lim.depth) (h17 : σ.loc 17 = τ) (hI : L2wbkTauInv c μ0 live0 σ0 τ σ r) :
    IEnds lim P d (l2wbkRound base) σ r (l2wbkRoundTime c) (fun σ' r' =>
      σ'.loc 17 = τ ∧ L2wbkTauInv c μ0 live0 σ0 (τ+1)
        { σ' with loc := Function.update σ'.loc 17 ((τ : ℤ)+1) } r') := by
  obtain ⟨hR,hlo,hpow,hpowL,hmem,hlive,hhdr⟩ := hI
  obtain ⟨hbt,hdg,hP0,hZ,htop,hroom,hsw,hS,hT,hN⟩ := c.lay_facts ok
  have hN1 : 1 ≤ c.N := by have := ok.n1; rw [hN]; nlinarith
  have hb1 := ok.b1
  have hτZ : (τ+1)*c.Z ≤ 4*c.k*c.Z := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at hτZ
  have hpp : c.perm τ = c.P0+τ*c.Z := rfl
  have hop : c.off τ = c.perm τ+2*c.N+3 := rfl
  have hNT : c.N ≤ c.N*c.T := Nat.le_mul_of_pos_right _ (by omega)
  have hTw : ((2^c.T : ℕ) : ℤ) ≤ lim.word := ok.pow
  have hTlt : c.T < 2^c.T := Nat.lt_two_pow_self
  have hbig := ok.big
  have e160 : c.N*(160*c.T+400) = 160*(c.N*c.T)+400*c.N := by ring
  have e75 : c.N*(75*c.T+100) = 75*(c.N*c.T)+100*c.N := by ring
  have eRad : selectorGoodCatalogRadixTime c.N c.T = 24*c.N+84*(c.N*c.T)+220*c.T+60 := by
    unfold selectorGoodCatalogRadixTime; ring
  unfold l2wbkRound l2wbkRoundTime
  rw [e160]
  -- the codes
  refine IEnds.seq (c.N*(75*c.T+100)+10)
    (l2wbkCodes_iends (d := d) ok tab hR h17 hτ hBits (by omega) hmem hlive hpow hpowL) ?_
    (by rw [e75]; omega)
  rintro σ1 r1 ⟨a1,a2,a3,a4⟩
  have hR1 : c.Regs σ1 := hR.of_loc fun y hy => by
    simp only [L2wbkCfg.regSet,List.mem_cons,List.not_mem_nil,or_false] at hy
    exact a1 y (by omega) (by omega)
  have h17' : σ1.loc 17 = τ := by rw [a1 17 (by omega) (by omega)]; exact h17
  -- perm
  have hP : ESR lim σ1 r1 (v 21 +' v 17 *' v 22) ((c.perm τ : ℕ) : ℤ) :=
    ESR.addN (ESR.var hR1.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (ESR.mulN (ESR.var h17')
      (ESR.var hR1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (c.word_le ok (by omega)))
      (c.word_le ok (by omega))
  refine IEnds.setThen _ hP.1 hP.2.1 hP.2.2 (by simp only [Expr.cost,e75,eRad,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  set σ2 : State := { σ1 with loc := Function.update σ1.loc 20 ((c.perm τ : ℕ) : ℤ) }
  have hR2 : c.Regs σ2 := hR1.update (by decide) _
  have h20 : σ2.loc 20 = c.perm τ := by simp [σ2]
  have hargs := ESR.args (List.Forall₂.cons
      (ESR.var hR2.2.2.2.2.2.1 : ESR lim σ2 r1 (v 6) (c.N : ℤ))
    (List.Forall₂.cons (ESR.var hR2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 : ESR lim σ2 r1 (v 27) (c.dig : ℤ))
    (List.Forall₂.cons (ESR.var hR2.2.2.2.2.2.2.2.2.2.2.2.1 : ESR lim σ2 r1 (v 13) (c.T : ℤ))
    (List.Forall₂.cons (ESR.addN (ESR.addN (ESR.var h20) (ESR.var hR2.2.2.2.2.2.1)
        (c.word_le ok (by omega))) (ESR.var hR2.2.2.2.2.2.1) (c.word_le ok (by omega)) :
        ESR lim σ2 r1 (v 20 +' v 6 +' v 6) ((c.perm τ+c.N+c.N : ℕ) : ℤ))
    (List.Forall₂.cons (ESR.const (by omega) : ESR lim σ2 r1 (k 0) ((0 : ℕ) : ℤ))
    (List.Forall₂.cons (ESR.var h20) List.Forall₂.nil))))))
  have hData : ∀ i < c.N, ∀ j : Fin c.T, σ2.mem (c.dig+i*c.T+j.val) =
      if c.word μ0 τ i j then 1 else 0 := fun i hi j => (a3 i hi j).1
  have hDLive : ∀ i < c.N, ∀ j : Fin c.T, ((c.dig+i*c.T+j.val : ℕ) : ℤ) ∈ r1 :=
    fun i hi j => (a3 i hi j).2
  refine IEnds.callThen (x := 19) (l2wbk_radix_imeets (d := d+1) (r := r1) (n := c.N) (digits := c.dig)
    (bits := c.T) (cnt := c.perm τ+c.N+c.N) (perm := c.perm τ) (c.word μ0 τ) hRadix hCount hCopy
    (by omega) hsw (by omega) (le_trans (by exact_mod_cast hTlt.le) hTw) (by omega) (by omega)
    (by omega) hData hDLive) hargs.1 (by simpa using hargs.2.1) hargs.2.2 (by omega)
    (by simp only [eRad,e75,Expr.cost,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  rintro ret μ3 r3 ⟨⟨π,hπ,hseg,hsort⟩,hkeep,hr3,hpl⟩
  have hπlen : π.length = c.N := by simpa using hπ.length_eq
  have hπlt : ∀ i ∈ π, i < c.N := fun i hi => List.mem_range.mp (hπ.mem_iff.mp hi)
  have hsort' : (π.map (c.cd μ0 τ)).Pairwise (· ≤ ·) := by
    have e : ∀ i ∈ π, (walshWordIndex c.T (c.word μ0 τ i)).val = c.cd μ0 τ i :=
      fun i hi => c.word_index tab hτ (hπlt i hi)
    rw [List.map_congr_left e] at hsort
    exact hsort
  set σ3 : State := ⟨Function.update σ2.loc 19 ret,μ3⟩
  have hR3 : c.Regs σ3 := hR2.update (by decide) _
  have h20' : σ3.loc 20 = c.perm τ := by simp [σ3,σ2]
  have h17'' : σ3.loc 17 = τ := by simp [σ3,σ2,h17']
  have hO : ESR lim σ3 r3 (v 20 +' v 6 +' v 6 +' k 3) ((c.off τ : ℕ) : ℤ) := by
    have := ESR.addN (ESR.addN (ESR.addN (ESR.var h20') (ESR.var hR3.2.2.2.2.2.1)
      (c.word_le ok (by omega))) (ESR.var hR3.2.2.2.2.2.1) (c.word_le ok (by omega)))
      (ESR.const (by omega) : ESR lim σ3 r3 (k 3) ((3 : ℕ) : ℤ)) (c.word_le ok (by omega))
    rwa [show c.perm τ+c.N+c.N+3 = c.off τ by omega] at this
  refine IEnds.setThen _ hO.1 hO.2.1 hO.2.2 (by simp only [Expr.cost,e75,eRad,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  set σ4 : State := { σ3 with loc := Function.update σ3.loc 23 ((c.off τ : ℕ) : ℤ) }
  have hR4 : c.Regs σ4 := hR3.update (by decide) _
  have hmem4 : ∀ z < c.fr, σ4.mem z = μ0 z := fun z hz => by
    change μ3 z = _
    rw [hkeep z (by omega)]
    change σ1.mem z = _
    rw [a2 z (Or.inl (by omega))]; exact hmem z hz
  refine IEnds.seq (c.N*200+40) (l2wbkScan_iends (d := d) (π := π) ok tab hR4 (by simp [σ4,h17''])
    hτ (by simp [σ4,h20']) (by simp [σ4]) hmem4 (hlive.trans (a4.trans hr3)) hπlen hπlt
    (by simpa [σ4,σ3] using hseg) (by simpa [σ4,σ3] using hpl)) ?_ (by simp only [Expr.cost,e75,eRad,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega)
  rintro σ5 r5 ⟨s1,s24,s2,s3,s4⟩
  have hR5 : c.Regs σ5 := hR4.of_loc fun y hy => by
    simp only [L2wbkCfg.regSet,List.mem_cons,List.not_mem_nil,or_false] at hy
    exact s1 y (by omega) (by omega)
  have h17_5 : σ5.loc 17 = τ := by rw [s1 17 (by omega) (by omega)]; simp [σ4,h17'']
  have h20_5 : σ5.loc 20 = c.perm τ := by rw [s1 20 (by omega) (by omega)]; simp [σ4,h20']
  have h23_5 : σ5.loc 23 = c.off τ := by rw [s1 23 (by omega) (by omega)]; simp [σ4]
  set L := l2wBrk (l2wbkF c μ0 τ π) (c.N-1)
  have hLl : L.length ≤ c.N := l2wbk_brk_len_le _ hN1
  -- header
  have hH : ∀ i < 3, ESR lim σ5 r5 (v 26 +' k 3 *' v 17 +' k i) ((c.bt+3*τ+i : ℕ) : ℤ) := by
    intro i hi
    exact ESR.addN (ESR.addN (ESR.var hR5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (ESR.mulN (ESR.const (by omega)) (ESR.var h17_5) (c.word_le ok (by omega)))
      (c.word_le ok (by omega))) (ESR.const (by omega)) (c.word_le ok (by omega))
  have hH0 : ESR lim σ5 r5 (v 26 +' k 3 *' v 17) ((c.bt+3*τ : ℕ) : ℤ) :=
    ESR.addN (ESR.var hR5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (ESR.mulN (ESR.const (by omega)) (ESR.var h17_5) (c.word_le ok (by omega)))
      (c.word_le ok (by omega))
  unfold l2wbkHdr
  refine IEnds.storeThen (c.bt+3*τ) (c.perm τ : ℤ) hH0.1 hH0.2.1 trivial h20_5 (by omega) hH0.2.2
    trivial (by simp only [Expr.cost,e75,eRad,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  have hH1 := hH 1 (by omega)
  refine IEnds.storeThen (c.bt+3*τ+1) (L.length : ℤ) hH1.1 hH1.2.1 trivial s24 (by omega)
    hH1.2.2 trivial (by simp only [Expr.cost,e75,eRad,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  have hH2 := hH 2 (by omega)
  refine IEnds.storeVB (c.bt+3*τ+2) (c.off τ : ℤ) hH2.1 hH2.2.1 trivial h23_5 (by omega) hH2.2.2
    trivial (by simp only [Expr.cost,e75,eRad,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega) ?_
  -- the new invariant
  set mem6 := Function.update (Function.update (Function.update σ5.mem (c.bt+3*τ) (c.perm τ : ℤ))
    (c.bt+3*τ+1) (L.length : ℤ)) (c.bt+3*τ+2) (c.off τ : ℤ)
  have hmem6 : ∀ z, z ≠ c.bt+3*τ → z ≠ c.bt+3*τ+1 → z ≠ c.bt+3*τ+2 → mem6 z = σ5.mem z := by
    intro z h1 h2 h3
    simp only [mem6,Function.update_apply,if_neg h1,if_neg h2,if_neg h3]
  -- σ5.mem vs σ.mem
  have hm5 : ∀ z, z < c.perm τ → (z < c.dig ∨ c.dig+c.N*c.T ≤ z) → σ5.mem z = σ.mem z := by
    intro z hz hz'
    rw [s2 z (Or.inl (by omega))]
    change μ3 z = _
    rw [hkeep z hz]
    exact a2 z hz'
  refine ⟨by simp [Function.update_apply,h17_5],?_⟩
  refine ⟨hR5.update (by decide) _,fun y hy => ?_,fun i hi => ?_,?_,fun z hz => ?_,
    hlive.trans (a4.trans (hr3.trans (s4.trans ((Set.subset_insert _ _).trans
      ((Set.subset_insert _ _).trans (Set.subset_insert _ _)))))),fun τ' hτ' => ?_⟩
  · simp only [Function.update_apply,if_neg (show y ≠ 17 by omega)]
    rw [s1 y (by omega) (by omega)]
    simp only [σ4,σ3,σ2,Function.update_apply,if_neg (show y ≠ 23 by omega),
      if_neg (show y ≠ 19 by omega),if_neg (show y ≠ 20 by omega)]
    rw [a1 y (by omega) (by omega)]
    exact hlo y hy
  · change mem6 _ = _
    rw [hmem6 _ (by omega) (by omega) (by omega),hm5 _ (by omega) (Or.inl (by omega))]
    exact hpow i hi
  · exact hpowL.mono (a4.trans (hr3.trans (s4.trans ((Set.subset_insert _ _).trans
      ((Set.subset_insert _ _).trans (Set.subset_insert _ _))))))
  · change mem6 _ = _
    rw [hmem6 _ (by omega) (by omega) (by omega),hm5 _ (by omega) (Or.inl (by omega))]
    exact hmem z hz
  · set r6 := insert ((c.bt+3*τ+2 : ℕ) : ℤ) (insert ((c.bt+3*τ+1 : ℕ) : ℤ)
      (insert ((c.bt+3*τ : ℕ) : ℤ) r5))
    have hr56 : r5 ⊆ r6 := (Set.subset_insert _ _).trans ((Set.subset_insert _ _).trans
      (Set.subset_insert _ _))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hτ' with hτ'|rfl
    · -- an old round
      have hτ'Z : (τ'+1)*c.Z ≤ τ*c.Z := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at hτ'Z
      have hpp' : c.perm τ' = c.P0+τ'*c.Z := rfl
      refine (hhdr τ' hτ').transport hN1 (fun i hi => ?_) (fun z hz1 hz2 => ?_)
        (a4.trans (hr3.trans (s4.trans hr56)))
      · change mem6 _ = _
        rw [hmem6 _ (by omega) (by omega) (by omega),hm5 _ (by omega) (Or.inl (by omega))]
      · change mem6 _ = _
        rw [hmem6 _ (by omega) (by omega) (by omega),hm5 _ (by omega) (Or.inr (by omega))]
    · -- the new round
      refine ⟨π,hπ,fun i hi => ?_,hsort',?_,?_,?_,?_,?_,fun b hb => ?_⟩
      · have : i < c.N := by simpa [hπlen] using hi
        change mem6 _ = _
        rw [hmem6 _ (by omega) (by omega) (by omega),s2 _ (Or.inl (by omega))]
        exact hseg i hi
      · intro i h1 h2
        exact hr56 (s4 (hpl i h1 h2))
      · simp [mem6]
      · simp [mem6,Function.update_apply,L]
      · simp [mem6,Function.update_apply]
      · intro i hi
        have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases this with rfl|rfl|rfl <;> simp [r6]
      · obtain ⟨t1,t2⟩ := s3 b hb
        change mem6 _ = _ ∧ _
        rw [hmem6 _ (by omega) (by omega) (by omega)]
        exact ⟨t1,hr56 t2⟩

end Round

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, buckets: the prelude
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section Pre

variable {lim : Limits} {P : Program} {d : ℕ}

theorem IEnds.setE {σ : State} {r : Set ℤ} {T x : ℕ} {e : Expr} {s : Stmt}
    {Q : State → Set ℤ → Prop} {z : ℤ} (he : ESR lim σ r e z) (hT : e.cost+1 ≤ T)
    (h : IEnds lim P d s { σ with loc := Function.update σ.loc x z } r (T-(e.cost+1)) Q) :
    IEnds lim P d (.set x e ;; s) σ r T Q :=
  IEnds.setThen z he.1 he.2.1 he.2.2 hT h

/-- The doubling loop: `v 11 = 2^b ≥ 2n`, `v 12 = b = clog₂(2n)`. -/
theorem l2wbk_double_iends {σ : State} {r : Set ℤ} {n : ℕ} (hn : 1 ≤ n) (h5 : σ.loc 5 = n)
    (h11 : σ.loc 11 = 1) (h12 : σ.loc 12 = 0) (hw : ((4*n : ℕ) : ℤ) ≤ lim.word) :
    IEnds lim P d (.while (v 11 <' v 5 +' v 5) (.set 11 (v 11 +' v 11) ;; .set 12 (v 12 +' k 1)))
      σ r (Nat.clog 2 (2*n)*14+6) (fun σ' r' =>
        σ'.loc 11 = ((2^Nat.clog 2 (2*n) : ℕ) : ℤ) ∧ σ'.loc 12 = (Nat.clog 2 (2*n) : ℤ) ∧
        (∀ y, y ≠ 11 → y ≠ 12 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) := by
  set m := Nat.clog 2 (2*n)
  have hlt : ∀ i < m, 2^i < 2*n := fun i hi => (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hi
  have hge : 2*n ≤ 2^m := Nat.le_pow_clog (by norm_num) _
  have hm4 : ∀ i ≤ m, 2^i ≤ 4*n := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl|hi0
    · simp; omega
    · have := hlt (i-1) (by omega)
      have e : 2^i = 2*2^(i-1) := by rw [← pow_succ']; congr 1; omega
      omega
  have hmn : m ≤ 4*n := le_trans (Nat.lt_two_pow_self).le (hm4 m le_rfl)
  have hW : ∀ v ≤ 4*n, (v : ℤ) ≤ lim.word := fun v hv => le_trans (by exact_mod_cast hv) hw
  have hcost : (v 11 <' v 5 +' v 5).cost = 5 := by simp [Cond.cost,Expr.cost]
  have := IEnds.while (lim := lim) (P := P) (d := d) (c := v 11 <' v 5 +' v 5)
    (s := .set 11 (v 11 +' v 11) ;; .set 12 (v 12 +' k 1)) (σ := σ) (r := r)
    (Q := fun σ' r' => σ'.loc 11 = ((2^m : ℕ) : ℤ) ∧ σ'.loc 12 = (m : ℤ) ∧
        (∀ y, y ≠ 11 → y ≠ 12 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r)
    (fun i σ' r' => σ'.loc 11 = ((2^i : ℕ) : ℤ) ∧ σ'.loc 12 = (i : ℤ) ∧
        (∀ y, y ≠ 11 → y ≠ 12 → σ'.loc y = σ.loc y) ∧ σ'.mem = σ.mem ∧ r' = r) m 8
    ⟨by simp [h11],by simp [h12],fun _ _ _ => rfl,rfl,rfl⟩ ?_ ?_
  · rw [hcost] at this; exact this
  · rintro i σ' r' hi ⟨a11,a12,ay,am,rfl⟩
    have h5' : σ'.loc 5 = n := by rw [ay 5 (by omega) (by omega)]; exact h5
    have h2i := hlt i hi
    have h2i1 := hm4 (i+1) hi
    have hc := ESR.addN (r := r') (ESR.var (lim := lim) h5') (ESR.var h5') (hW (n+n) (by omega))
    refine ⟨⟨trivial,hc.1⟩,?_,⟨trivial,hc.2.2⟩,?_⟩
    · show σ'.loc 11 < (v 5 +' v 5).val σ'
      rw [hc.2.1,a11]; exact_mod_cast (show 2^i < n+n by omega)
    have hd := ESR.addN (r := r') (ESR.var (lim := lim) a11) (ESR.var a11) (hW _ (by omega))
    refine IEnds.setE hd (by simp [Expr.cost]) ?_
    have a12' : ({ σ' with loc := Function.update σ'.loc 11 ((2^i+2^i : ℕ) : ℤ) } : State).loc 12 = i := by
      simp [Function.update_apply,a12]
    have he := ESR.addN (r := r') (ESR.var (lim := lim) a12') (ESR.const (hW 1 (by omega)))
      (hW (i+1) (by have := (Nat.lt_two_pow_self (n := i+1)); omega))
    refine IEnds.set he.1 he.2.2 (by simp [Expr.cost]) ⟨?_,?_,?_,am,rfl⟩
    · simp [Function.update_apply]; rw [pow_succ]; push_cast; ring
    · rw [he.2.1]; simp [Function.update_apply]
    · intro y h1 h2; simp [Function.update_apply,h1,h2,ay y h1 h2]
  · rintro σ' r' ⟨a11,a12,ay,am,rfl⟩
    have h5' : σ'.loc 5 = n := by rw [ay 5 (by omega) (by omega)]; exact h5
    have hc := ESR.addN (r := r') (ESR.var (lim := lim) h5') (ESR.var h5') (hW (n+n) (by omega))
    refine ⟨⟨trivial,hc.1⟩,?_,⟨trivial,hc.2.2⟩,a11,a12,ay,am,rfl⟩
    show ¬ σ'.loc 11 < (v 5 +' v 5).val σ'
    rw [hc.2.1,a11]; exact_mod_cast (show ¬ 2^m < n+n by omega)

/-- The powers loop: `pow[j] = 2^j` for `j < T`. -/
theorem l2wbk_powers_iends {σ : State} {r : Set ℤ} {fr T : ℕ} (h2 : σ.loc 2 = fr) (h13 : σ.loc 13 = T)
    (h14 : σ.loc 14 = 1) (hw : ((2^T : ℕ) : ℤ) ≤ lim.word) (hsp : fr+T ≤ lim.space)
    (hsw : (lim.space : ℤ) ≤ lim.word) :
    IEnds lim P d (Stmt.for 15 (v 13) (.store (v 2 +' v 15) (v 14) ;; .set 14 (v 14 +' v 14)))
      σ r (T*18+6) (fun σ' r' =>
        (∀ y, y ≠ 14 → y ≠ 15 → σ'.loc y = σ.loc y) ∧
        (∀ i < T, σ'.mem (fr+i) = ((2^i : ℕ) : ℤ)) ∧
        (∀ z, (z < fr ∨ fr+T ≤ z) → σ'.mem z = σ.mem z) ∧
        OracleWalshInitializedRange r' fr T ∧ r ⊆ r') := by
  have hW : ∀ i ≤ T, ((2^i : ℕ) : ℤ) ≤ lim.word := fun i hi =>
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hi) hw
  have hTw : (T : ℤ) ≤ lim.word := le_trans (by exact_mod_cast (Nat.lt_two_pow_self).le) hw
  refine IEnds.forVar (fun j σ' r' => σ'.loc 14 = ((2^j : ℕ) : ℤ) ∧
      (∀ y, y ≠ 14 → y ≠ 15 → σ'.loc y = σ.loc y) ∧
      (∀ i < j, σ'.mem (fr+i) = ((2^i : ℕ) : ℤ) ∧ ((fr+i : ℕ) : ℤ) ∈ r') ∧
      (∀ z, (z < fr ∨ fr+j ≤ z) → σ'.mem z = σ.mem z) ∧ r ⊆ r') T (fun _ => 10) ?_ ?_ ?_ ?_ hTw ?_
  · exact ⟨by simp [Function.update_apply,h14],fun y h1 h2 => by simp [Function.update_apply,h2],
      fun i hi => absurd hi (Nat.not_lt_zero _),fun z _ => rfl,le_rfl⟩
  · rintro j σ' r' hj h15 ⟨a14,ay,ai,az,ar⟩
    have h2' : σ'.loc 2 = fr := by rw [ay 2 (by omega) (by omega)]; exact h2
    have hA := ESR.addN (lim := lim) (r := r') (ESR.var h2') (ESR.var h15)
      (le_trans (by exact_mod_cast (show fr+j ≤ lim.space by omega)) hsw)
    refine IEnds.storeThen (fr+j) ((2^j : ℕ) : ℤ) hA.1 hA.2.1 trivial a14 (by omega) hA.2.2 trivial
      (by simp [Expr.cost]) ?_
    refine IEnds.set ⟨trivial,trivial,?_⟩ ⟨trivial,trivial⟩ (by simp [Expr.cost]) ⟨?_,?_,?_,?_,?_,?_⟩
    · simp only [Expr.val,Op.eval,a14]
      rw [abs_of_nonneg (by positivity)]
      have := hW (j+1) hj; push_cast at this ⊢; rw [pow_succ] at this; linarith
    · simp [Function.update_apply,h15]
    · simp [Function.update_apply,Expr.val,Op.eval,a14,pow_succ]; ring
    · intro y h1 h2; simp [Function.update_apply,h1,h2,ay y h1 h2]
    · intro i hi
      change Function.update σ'.mem (fr+j) _ (fr+i) = _ ∧ _
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
      · rw [Function.update_of_ne (by omega)]; exact ⟨(ai i hi).1,Set.mem_insert_of_mem _ (ai i hi).2⟩
      · simp
    · intro z hz
      change Function.update σ'.mem (fr+j) _ z = _
      rw [Function.update_of_ne (by omega)]; exact az z (by omega)
    · exact ar.trans (Set.subset_insert _ _)
  · rintro σ' r' h15 ⟨a14,ay,ai,az,ar⟩
    refine ⟨ay,fun i hi => (ai i hi).1,az,fun i h1 h2 => ?_,ar⟩
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
    have := (ai j (by omega)).2
    push_cast at this; exact this
  · rintro j σ' r' hj h15 ⟨a14,ay,-⟩
    exact ⟨trivial,by simp [Expr.val,ay 13 (by omega) (by omega),h13],trivial⟩
  · simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,Expr.cost]; omega

end Pre

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 index stage, buckets: from the round facts to `L2WBucketsAt`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam ThreeSumApsp

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem l2wTau_surj {k τ : ℕ} (hτ : τ < 4*k) :
    ∃ side opp start, start < k ∧ l2wTau k side opp start = τ := by
  unfold l2wTau
  by_cases h1 : τ < k
  · exact ⟨false,false,τ,h1,by simp⟩
  by_cases h2 : τ < 2*k
  · exact ⟨false,true,τ-k,by omega,by simp; omega⟩
  by_cases h3 : τ < 3*k
  · exact ⟨true,false,τ-2*k,by omega,by simp; omega⟩
  · exact ⟨true,true,τ-3*k,by omega,by simp; omega⟩

section Tab

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}

/-- The pair table gives the table facts and the codes of the signatures. -/
theorem l2wbk_tab_of {mem : ℕ → ℤ} {live : Set ℤ} {top : ℕ} (c : L2wbkCfg)
    (hk : c.k = outer x hp) (hN : c.N = x.n*x.n)
    (hR1 : x.n*x.p ≤ c.R) (hR2 : 2^(mid x hp+outer x hp) ≤ c.R) (hR3 : 4^(outer x hp+outer x hp) ≤ c.R)
    (h : L2WPairTabAt x hp hn source mem live c.pt top) :
    c.TabOk mem live ∧ (∀ q < c.N, ∀ (side opp : Bool) (start : ℕ), start < c.k →
      c.cd mem (l2wTau c.k side opp start) q = l2wSigCode c.R (l2wPairSig x hp hn source q side opp start)) ∧
    c.pt+c.N*c.S ≤ top := by
  obtain ⟨h1,h2,h3⟩ := h
  have hS : l2wPairStride x hp = c.S := by simp only [l2wPairStride,L2wbkCfg.S,hk]
  rw [hS] at h1 h2 h3
  have hlt := l2wPairSig_lt (hn := hn) (source := source) hR1 hR2 hR3
  have hSS : c.S = 4+4*c.k := rfl
  -- the word cells
  have hw : ∀ q < c.N, ∀ i < 4, ∃ w : ℕ, w < c.R ∧ mem (c.pt+q*c.S+i) = w ∧
      (∀ side opp start, i = 0 → w = (l2wPairSig x hp hn source q side opp start).1.1) ∧
      (∀ side opp start, i = 1 → w = (l2wPairSig x hp hn source q side opp start).1.2.1) ∧
      (∀ side opp start, i = 2 → w = (l2wPairSig x hp hn source q side opp start).1.2.2.1) ∧
      (∀ side opp start, i = 3 → w = (l2wPairSig x hp hn source q side opp start).1.2.2.2) := by
    intro q hq i hi
    obtain ⟨hseg,-⟩ := h1 q (by rw [← hN]; exact hq)
    have l0 := hlt q false false 0
    interval_cases i
    · exact ⟨_,l0.1,hseg 0 (by simp),fun _ _ _ _ => rfl,fun _ _ _ h => by omega,
        fun _ _ _ h => by omega,fun _ _ _ h => by omega⟩
    · exact ⟨_,l0.2.1,hseg 1 (by simp),fun _ _ _ h => by omega,fun _ _ _ _ => rfl,
        fun _ _ _ h => by omega,fun _ _ _ h => by omega⟩
    · exact ⟨_,l0.2.2.1,hseg 2 (by simp),fun _ _ _ h => by omega,fun _ _ _ h => by omega,
        fun _ _ _ _ => rfl,fun _ _ _ h => by omega⟩
    · exact ⟨_,l0.2.2.2.1,hseg 3 (by simp),fun _ _ _ h => by omega,fun _ _ _ h => by omega,
        fun _ _ _ h => by omega,fun _ _ _ _ => rfl⟩
  have hkey : ∀ q < c.N, ∀ (side opp : Bool) (start : ℕ), start < c.k →
      mem (c.pt+q*c.S+(4+l2wTau c.k side opp start)) =
        ((l2wPairSig x hp hn source q side opp start).2 : ℤ) := by
    intro q hq side opp start hs
    have := (h1 q (by rw [← hN]; exact hq)).2 side opp start (by rw [← hk]; exact hs)
    rw [hk,← Nat.add_assoc]; exact this
  refine ⟨fun q hq j hj => ?_,fun q hq side opp start hs => ?_,by rw [hN]; exact h2⟩
  · have hlive : ((c.pt+q*c.S+j : ℕ) : ℤ) ∈ live := by
      have hqS := Nat.mul_le_mul_right c.S (Nat.succ_le_of_lt hq)
      rw [Nat.succ_mul] at hqS
      have hlt' : q*c.S+j < c.N*c.S := by omega
      rw [hN] at hlt'
      have := h3 ((q*c.S+j : ℕ) : ℤ) (by positivity) (by exact_mod_cast hlt')
      push_cast at this ⊢; rw [← add_assoc] at this; exact this
    by_cases hj4 : j < 4
    · obtain ⟨w,hwR,hm,-⟩ := hw q hq j hj4
      rw [hm]; exact ⟨by positivity,by exact_mod_cast hwR,hlive⟩
    · obtain ⟨side,opp,start,hs,hτ⟩ := l2wTau_surj (k := c.k) (τ := j-4) (by omega)
      have e := hkey q hq side opp start hs
      rw [hτ,show 4+(j-4) = j by omega] at e
      rw [e]
      exact ⟨by positivity,by exact_mod_cast (hlt q side opp start).2.2.2.2,hlive⟩
  · unfold L2wbkCfg.cd L2wbkCfg.wd
    obtain ⟨w0,-,m0,e0,-⟩ := hw q hq 0 (by omega)
    obtain ⟨w1,-,m1,-,e1,-⟩ := hw q hq 1 (by omega)
    obtain ⟨w2,-,m2,-,-,e2,-⟩ := hw q hq 2 (by omega)
    obtain ⟨w3,-,m3,-,-,-,e3⟩ := hw q hq 3 (by omega)
    rw [m0,m1,m2,m3,hkey q hq side opp start hs]
    simp only [Int.toNat_natCast]
    rw [e0 side opp start rfl,e1 side opp start rfl,e2 side opp start rfl,e3 side opp start rfl]

end Tab

section Buckets

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}

theorem l2wOff_le_N {f : ℕ → ℕ} {N b : ℕ} (hN : 0 < N) : l2wOff (l2wBrk f (N-1)) N b ≤ N := by
  unfold l2wOff
  rcases Nat.lt_or_ge b (l2wBrk f (N-1)).length with hb|hb
  · rw [List.getD_eq_getElem _ _ hb]
    have := l2wBrk_le (List.getElem_mem hb); omega
  · rw [List.getD_eq_default _ _ hb]

/-- The round facts give the bucket format. -/
theorem l2wbk_bucketsAt {mem : ℕ → ℤ} {live : Set ℤ} {top : ℕ} (c : L2wbkCfg) (μ0 : ℕ → ℤ)
    (hk : c.k = outer x hp) (hN : c.N = x.n*x.n) (hN1 : 1 ≤ c.N)
    (hcode : ∀ q < c.N, ∀ (side opp : Bool) (start : ℕ), start < c.k →
      c.cd μ0 (l2wTau c.k side opp start) q = l2wSigCode c.R (l2wPairSig x hp hn source q side opp start))
    (hlt : ∀ q side opp start, L2wSigLt c.R (l2wPairSig x hp hn source q side opp start))
    (hall : ∀ τ < 4*c.k, L2wbkHdrOk c μ0 τ mem live) (htop : c.top ≤ top) :
    L2WBucketsAt x hp hn source mem live c.bt top := by
  have hdg : c.dig = c.bt+12*c.k := rfl
  have hP0 : c.P0 = c.dig+c.N*c.T := rfl
  have htp : c.top = c.P0+4*c.k*c.Z := rfl
  have hZ : c.Z = 3*c.N+4 := rfl
  unfold L2WBucketsAt
  rw [← hk]
  refine ⟨by omega,fun i h0 h1 => ?_,fun side opp start hs => ?_⟩
  · -- the headers are live
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
    have hj : j < 12*c.k := by omega
    obtain ⟨-,-,-,-,-,-,-,-,hl,-⟩ := hall (j/3) (by omega)
    have := hl (j%3) (Nat.mod_lt _ (by norm_num))
    rw [show c.bt+3*(j/3)+j%3 = c.bt+j by omega] at this
    push_cast at this; exact this
  set τ := l2wTau c.k side opp start with hτdef
  have hτ : τ < 4*c.k := l2wTau_lt side opp hs
  obtain ⟨π,hπ,hseg,hsort,hpl,h5,h6,h7,-,hoff⟩ := hall τ hτ
  have hπlen : π.length = c.N := by simpa using hπ.length_eq
  have hnd : π.Nodup := hπ.nodup_iff.mpr (List.nodup_range)
  have hπlt : ∀ i ∈ π, i < c.N := fun i hi => List.mem_range.mp (hπ.mem_iff.mp hi)
  set f := l2wbkF c μ0 τ π with hf
  set L := l2wBrk f (c.N-1) with hL
  have hNpos : 0 < c.N := by omega
  obtain ⟨o0,oN,oinc,oconst⟩ := l2wBrk_facts (f := f) hNpos
  have hLl : L.length ≤ c.N := by
    have := l2wBrk_length_le (f := f) (c.N-1); rw [← hL] at this; omega
  have hgd : ∀ i (hi : i < c.N), π.getD i 0 = π[i]'(by rw [hπlen]; exact hi) := fun i hi =>
    List.getD_eq_getElem _ _ _
  have hgl : ∀ i < c.N, π.getD i 0 < c.N := fun i hi => by
    rw [hgd i hi]; exact hπlt _ (List.getElem_mem _)
  have hfcode : ∀ i < c.N, f i = l2wSigCode c.R (l2wPairSig x hp hn source (π.getD i 0) side opp start) :=
    fun i hi => hcode _ (hgl i hi) side opp start hs
  have hmono : ∀ i j, i ≤ j → j < c.N → f i ≤ f j := by
    intro i j hij hj
    rcases Nat.lt_or_eq_of_le hij with hij|rfl
    · have := List.pairwise_iff_getElem.mp hsort i j (by simp; omega) (by simp; omega) hij
      simp only [List.getElem_map] at this
      simp only [hf,l2wbkF]; rw [hgd i (by omega),hgd j hj]; exact this
    · exact le_rfl
  have hoffN : ∀ b, l2wOff L c.N b ≤ c.N := fun b => l2wOff_le_N hNpos
  rw [hN] at hNpos
  refine ⟨c.perm τ,L.length,c.off τ,fun i => π.getD i 0,l2wOff L c.N,?_,?_,?_,?_,o0,?_,?_,?_,?_,?_,?_,
    ?_,?_⟩
  · intro i hi
    simp only [List.length_cons,List.length_nil] at hi
    interval_cases i
    · simpa using h5
    · simpa using h6
    · simpa using h7
  · intro i hi
    rw [← hN] at hi
    refine ⟨?_,by rw [← hN]; exact hgl i hi⟩
    have := hseg i (by rw [List.length_map,hπlen]; exact hi)
    simp only [List.getElem_map] at this
    show _ = ((π.getD i 0 : ℕ) : ℤ)
    rw [this,hgd i hi]
  · intro i hi j hj e
    rw [← hN] at hi hj
    change π.getD i 0 = π.getD j 0 at e
    rw [hgd i hi,hgd j hj] at e
    exact (hnd.getElem_inj_iff).mp e
  · intro b hb; exact (hoff b hb).1
  · rw [oN,hN]
  · exact oinc
  · intro b hb i h1 h2
    have hi : i < c.N := lt_of_lt_of_le h2 (hoffN _)
    have hb' : l2wOff L c.N b < c.N := lt_of_le_of_lt h1 hi
    have e := oconst b hb i h1 h2
    rw [hfcode i hi,hfcode _ hb'] at e
    exact l2wSigCode_inj (hlt _ _ _ _) (hlt _ _ _ _) e
  · intro b hb b' hb' hne e
    have hb1 : l2wOff L c.N b < c.N := lt_of_lt_of_le (oinc b hb) (hoffN _)
    have hb1' : l2wOff L c.N b' < c.N := lt_of_lt_of_le (oinc b' hb') (hoffN _)
    apply l2wBrk_distinct (f := f) (by omega) hmono hb hb' hne
    rw [hfcode _ hb1,hfcode _ hb1',e]
  · have : (τ+1)*c.Z ≤ 4*c.k*c.Z := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    have : c.perm τ = c.P0+τ*c.Z := rfl
    rw [← hN]; omega
  · have : (τ+1)*c.Z ≤ 4*c.k*c.Z := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    have : c.off τ = c.P0+τ*c.Z+2*c.N+3 := rfl
    omega
  · intro i h0 h1
    have := hpl i h0 (by rw [hN] at *; exact h1)
    exact this
  · intro i h0 h1
    obtain ⟨j,rfl⟩ : ∃ j : ℕ, i = j := ⟨i.toNat,by omega⟩
    have := (hoff j (by omega)).2
    push_cast at this; exact this

end Buckets

end
end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, cols part: the code

The library `l2wcLib` of `frontierL2WI_cols` (all frames are lists of naturals):

| # | procedure | frame | content |
|---|---|---|---|
| 0 | `l2wcEntry` | `[0, r, fr]` | read the context, call the parts, write the record |
| 1 | `l2wcCeilBody` | `[a, b]` | `⌈a/b⌉` by counting |
| 2 | `l2wcTablesBody` | `[cut, sites, cb, M, H, tab0, tab1, T]` | for every size `j < cut`: `chan` |
| 3 | `l2wcChanBody` | `[j, sites, cb, M, H, tab0, tab1, T, g]` | visit the size-`j` subsets of `Fin sites` in lexicographic order |
| 4 | `l2wcVisitBody` | `[j, cb, M, H, tab0, tab1, T, g]` | count the low coordinates, write the two class codes of the `T` copies of channel `g` |
| 5 | `l2wcClassesBody` | `[ct, lp, H, slabs, copies, tab0, tab1, lengths]` | for every class `κ < 4H`: header and list |
| 6 | `l2wcClassBody` | `[lp, cnt, slabs, copies, codes, lengths, κ]` | for every slab: `slab` |
| 7 | `l2wcSlabBody` | `[lp, cnt, slab, copies, codes, lengths, κ]` | for every copy with code `κ`: `copy` |
| 8 | `l2wcCopyBody` | `[lp, cnt, slab, c, len]` | the triples `(slab, c, deg)`, `deg < len` |
| 9 | `fillBody` | | |
| 10 | `selectorSubsetSuffixBody` | | |
| 11 | `selectorSubsetPivotBody` | | |
| 12 | `selectorSubsetStepBody` | | |
-/

namespace APSPResearch
namespace Frontier

open Light

noncomputable section

/-! ## Code -/

/-- `q := 0; while q·b < a: q := q+1`; returns `⌈a/b⌉`. -/
def l2wcCeilBody : Stmt :=
  .set 2 (k 0) ;;
  .while (v 2 *' v 1 <' v 0) (.set 2 (v 2 +' k 1)) ;;
  .set 0 (v 2)

/-- One subset (frame `[j, cb, M, H, tab0, tab1, T, o]`): `A = #{i < j | cb[i] < M}`,
`B = j-A`, `rem = (H-1)-max(A,B)` (truncated), then fill `T` cells at `tab0+o` with
`rem+H·[A<B]` and at `tab1+o` with `rem+H·(2+[B<A])`. -/
def l2wcVisitBody (pFill : ℕ) : Stmt :=
  .set 8 (k 0) ;;
  Stmt.for 9 (v 0) (.ite (M (v 1 +' v 9) <' v 2) (.set 8 (v 8 +' k 1)) .skip) ;;
  .set 10 (v 0 -' v 8) ;;
  .set 11 (v 8) ;;
  .ite (v 8 <' v 10) (.set 11 (v 10)) .skip ;;
  .set 12 (k 0) ;;
  .ite (v 11 <' v 3) (.set 12 (v 3 -' k 1 -' v 11)) .skip ;;
  .set 13 (v 12) ;;
  .ite (v 8 <' v 10) (.set 13 (v 12 +' v 3)) .skip ;;
  .set 14 (v 12 +' v 3 +' v 3) ;;
  .ite (v 10 <' v 8) (.set 14 (v 14 +' v 3)) .skip ;;
  .call pFill [v 4 +' v 7, v 6, v 13] 15 ;;
  .call pFill [v 5 +' v 7, v 6, v 14] 15 ;;
  .set 0 (k 0)

/-- All size-`j` subsets (frame `[j, sites, cb, M, H, tab0, tab1, T, o]`), from the table offset
`o = g·T`; returns `(g+C(sites, j))·T`. -/
def l2wcChanBody (pSuffix pStep pVisit : ℕ) : Stmt :=
  .call pSuffix [v 0, v 2, k 0] 9 ;;
  .set 9 (k 1) ;;
  .while (k 0 <' v 9)
    (.call pVisit [v 0, v 2, v 3, v 4, v 5, v 6, v 7, v 8] 10 ;;
     .set 8 (v 8 +' v 7) ;;
     .call pStep [v 0, v 1, v 2] 9) ;;
  .set 0 (v 8)

/-- All sizes `j < cut` (frame `[cut, sites, cb, M, H, tab0, tab1, T]`). -/
def l2wcTablesBody (pChan : ℕ) : Stmt :=
  .set 8 (k 0) ;;
  Stmt.for 9 (v 0) (.call pChan [v 9, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8] 8) ;;
  .set 0 (v 8)

/-- The triples of one copy (frame `[lp, cnt, slab, c, len]`); returns `cnt+len`. -/
def l2wcCopyBody : Stmt :=
  Stmt.for 5 (v 4) (
    .set 6 (v 0 +' k 3 *' v 1) ;;
    .store (v 6) (v 2) ;;
    .store (v 6 +' k 1) (v 3) ;;
    .store (v 6 +' k 2) (v 5) ;;
    .set 1 (v 1 +' k 1)) ;;
  .set 0 (v 1)

/-- One slab of a class (frame `[lp, cnt, slab, copies, codes, lengths, κ]`). -/
def l2wcSlabBody (pCopy : ℕ) : Stmt :=
  Stmt.for 7 (v 3) (.ite (M (v 4 +' v 7) =' v 6)
    (.call pCopy [v 0, v 1, v 2, v 7, M (v 5 +' v 7)] 1) .skip) ;;
  .set 0 (v 1)

/-- One class (frame `[lp, cnt, slabs, copies, codes, lengths, κ]`). -/
def l2wcClassBody (pSlab : ℕ) : Stmt :=
  Stmt.for 7 (v 2) (.call pSlab [v 0, v 1, v 7, v 3, v 4, v 5, v 6] 1) ;;
  .set 0 (v 1)

/-- All classes (frame `[ct, lp, H, slabs, copies, tab0, tab1, lengths]`): class `κ < 4H` uses
`tab0` if `κ < 2H` and `tab1` otherwise; header `[lp+3·cnt, len]` at `ct+2κ`. Returns the total
count. -/
def l2wcClassesBody (pClass : ℕ) : Stmt :=
  .set 8 (k 0) ;;
  Stmt.for 9 (k 4 *' v 2) (
    .set 10 (v 5) ;;
    .ite (v 9 <' k 2 *' v 2) .skip (.set 10 (v 6)) ;;
    .store (v 0 +' k 2 *' v 9) (v 1 +' k 3 *' v 8) ;;
    .call pClass [v 1, v 8, v 3, v 4, v 10, v 7, v 9] 11 ;;
    .store (v 0 +' k 2 *' v 9 +' k 1) (v 11 -' v 8) ;;
    .set 8 (v 11)) ;;
  .set 0 (v 8)

/-- The arguments of the tables call. -/
def l2wcTablesArgs : List Expr := [v 8, v 9, v 2, v 11, v 12, v 14, v 15, v 10]

/-- The arguments of the classes call. -/
def l2wcClassesArgs : List Expr := [v 16, v 17, v 12, v 13, v 7, v 14, v 15, v 6]

/-- The entry (frame `[0, r, fr]`). -/
def l2wcEntry (pCeil pTables pClasses : ℕ) : Stmt :=
  .set 3 (M (v 1 +' k 3)) ;;
  .set 4 (M (v 3 +' k 10)) ;;
  .set 5 (M (v 3 +' k 1)) ;;
  .set 6 (M (v 3 +' k 9)) ;;
  .set 7 (M (v 5 +' k 1)) ;;
  .set 8 (M (v 5 +' k 2)) ;;
  .set 9 (M (v 5 +' k 3)) ;;
  .set 10 (M (v 5 +' k 4)) ;;
  .call pCeil [v 9, k 2] 11 ;;
  .call pCeil [v 11 +' k 1, k 2] 12 ;;
  .call pCeil [M (v 4 +' k 0), M (v 4 +' k 5)] 13 ;;
  .set 14 (v 2 +' v 9) ;;
  .set 15 (v 14 +' v 7) ;;
  .set 16 (v 15 +' v 7) ;;
  .set 17 (v 16 +' k 8 *' v 12) ;;
  .call pTables l2wcTablesArgs 18 ;;
  .call pClasses l2wcClassesArgs 18 ;;
  .set 19 (v 17 +' k 3 *' v 18) ;;
  .store (v 19) (v 19 +' k 7) ;;
  .store (v 19 +' k 1) (M (v 1 +' k 1)) ;;
  .store (v 19 +' k 2) (M (v 1 +' k 2)) ;;
  .store (v 19 +' k 3) (v 3) ;;
  .store (v 19 +' k 4) (M (v 1 +' k 4)) ;;
  .store (v 19 +' k 5) (M (v 1 +' k 5)) ;;
  .store (v 19 +' k 6) (v 16) ;;
  .set 0 (v 19)

/-- The library. -/
def l2wcLib (base : ℕ) : Program :=
  [l2wcEntry (base+1) (base+2) (base+5),
   l2wcCeilBody,
   l2wcTablesBody (base+3),
   l2wcChanBody (base+10) (base+12) (base+4),
   l2wcVisitBody (base+9),
   l2wcClassesBody (base+6),
   l2wcClassBody (base+7),
   l2wcSlabBody (base+8),
   l2wcCopyBody,
   fillBody,
   selectorSubsetSuffixBody,
   selectorSubsetPivotBody,
   selectorSubsetStepBody (base+11) (base+10)]

theorem l2wcLib_get {P : Program} {base : ℕ} (h : Installed P base (l2wcLib base)) :
    P[base]? = some (l2wcEntry (base+1) (base+2) (base+5)) ∧
    P[base+1]? = some l2wcCeilBody ∧
    P[base+2]? = some (l2wcTablesBody (base+3)) ∧
    P[base+3]? = some (l2wcChanBody (base+10) (base+12) (base+4)) ∧
    P[base+4]? = some (l2wcVisitBody (base+9)) ∧
    P[base+5]? = some (l2wcClassesBody (base+6)) ∧
    P[base+6]? = some (l2wcClassBody (base+7)) ∧
    P[base+7]? = some (l2wcSlabBody (base+8)) ∧
    P[base+8]? = some l2wcCopyBody ∧
    P[base+9]? = some fillBody ∧
    P[base+10]? = some selectorSubsetSuffixBody ∧
    P[base+11]? = some selectorSubsetPivotBody ∧
    P[base+12]? = some (selectorSubsetStepBody (base+11) (base+10)) := by
  have g := fun i (hi : i < 13) => h i (by simp [l2wcLib]; omega)
  refine ⟨by simpa [l2wcLib] using g 0 (by omega),by simpa [l2wcLib] using g 1 (by omega),
    by simpa [l2wcLib] using g 2 (by omega),by simpa [l2wcLib] using g 3 (by omega),
    by simpa [l2wcLib] using g 4 (by omega),by simpa [l2wcLib] using g 5 (by omega),
    by simpa [l2wcLib] using g 6 (by omega),by simpa [l2wcLib] using g 7 (by omega),
    by simpa [l2wcLib] using g 8 (by omega),by simpa [l2wcLib] using g 9 (by omega),
    by simpa [l2wcLib] using g 10 (by omega),by simpa [l2wcLib] using g 11 (by omega),
    by simpa [l2wcLib] using g 12 (by omega)⟩

/-! ## Bridges for the subset procedures -/

section Bridges

variable {lim : Limits} {P : Program} {d : ℕ}

theorem l2wc_suffix_imeets {p len ptr first : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some selectorSubsetSuffixBody) (hptr : ptr+len ≤ lim.space)
    (hfit : ((first+len : ℕ) : ℤ) ≤ lim.word) (hw : (lim.space : ℤ) ≤ lim.word)
    (hone : 1 ≤ lim.word) :
    IMeets lim P p d [(len : ℤ),(ptr : ℤ),(first : ℤ)] μ r (16*len+15) fun _ μ' r' =>
      (∀ j < len, μ' (ptr+j) = ((first+j : ℕ) : ℤ)) ∧ SameOutside μ μ' ptr len ∧ r ⊆ r' ∧
      oracleLightDenseSpan r' ptr len := by
  refine (IMeets.of_meets (r := r) (Rl := fun _ r' => r ⊆ r' ∧ oracleLightDenseSpan r' ptr len)
    (selectorSubsetSuffix_meets (d := d) (μ := μ) hp hptr hfit hw hone) ?_).mono le_rfl
    (fun _ _ _ h => ⟨h.1.2.1,h.1.2.2,h.2⟩)
  intro body out t hb he
  rw [hp,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',hI,hw'⟩ := oracleLightGoodCatalogSubsetSuffix_initialized (ready := r) he
  exact ⟨r',hI,hI.keeps,by simpa [frame] using hw'⟩

theorem l2wc_step_imeets {p pPivot pSuffix k n ptr : ℕ} {μ : ℕ → ℤ} {r : Set ℤ} (a : ℕ → ℕ)
    (hp : P[p]? = some (selectorSubsetStepBody pPivot pSuffix))
    (hPivot : P[pPivot]? = some selectorSubsetPivotBody)
    (hSuffix : P[pSuffix]? = some selectorSubsetSuffixBody)
    (ha : ∀ j < k, μ (ptr+j) = (a j : ℤ)) (haFit : ∀ j < k, a j < n)
    (hk : k ≤ n) (hptr : ptr+k ≤ lim.space) (hn : (n : ℤ) ≤ lim.word)
    (hw : (lim.space : ℤ) ≤ lim.word) (hone : 1 ≤ lim.word) (hdepth : d < lim.depth)
    (hSpan : oracleLightDenseSpan r ptr k) :
    IMeets lim P p d [(k : ℤ),(n : ℤ),(ptr : ℤ)] μ r (60*k+95) fun ret μ' r' =>
      (let q := selectorSubsetPivot a n k k
       if q = 0 then ret = 0 ∧ μ' = μ else
        ret = 1 ∧
        (∀ j < k, μ' (ptr+j) = ((if j < q-1 then a j else a (q-1)+1+(j-(q-1)) : ℕ) : ℤ)) ∧
        SameOutside μ μ' ptr k) ∧ r ⊆ r' ∧ oracleLightDenseSpan r' ptr k := by
  refine (IMeets.of_meets (r := r) (Rl := fun _ r' => r ⊆ r' ∧ oracleLightDenseSpan r' ptr k)
    (selectorSubsetStep_meets (d := d) (μ := μ) a hp hPivot hSuffix ha haFit hk hptr hn hw hone
      hdepth) ?_).mono le_rfl (fun _ _ _ h => ⟨h.1,h.2⟩)
  intro body out t hb he
  rw [hp,Option.some.injEq] at hb
  subst hb
  obtain ⟨r',hI,hw'⟩ := oracleLightGoodCatalogSubsetStep_initialized (ready := r) a hPivot hSuffix
    ha haFit hk hptr hn hw hone hSpan he
  exact ⟨r',hI,hI.keeps,hw'⟩

end Bridges

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, index stage, cols part: the math

* `l2wcPre S j = Σ_{i<j} C(S,i)`: the graded channel index of the first size-`j` channel.
* `l2wcLow S M j t`: the number of coordinates `< M` of the `t`-th size-`j` subset of `Fin S` in
  lexicographic order (`selectorSubsetSequence`), i.e. the number of left sites of the channel.
* `l2wcCode H side a b`: the class index `l2wKappa` of a copy whose channel has `a` left and `b`
  right sites (`opp = [a<b]` on the left side, `[b<a]` on the right side, `rem = M/2-max a b`).
* `l2wcList`: the list the class writer emits for the class `κ`.

Facts: `l2wc_copies_eq` (`copies = Σ_{j<cut} C(2M,j)·T`), `l2wc_decomp` (every rank below
`pre·T` is `(pre j+t)·T+u`), `l2wc_codeOf_eq` (the class code of copy `(pre j+t)·T+u` from the
counts of the `t`-th size-`j` subset), `l2wc_list_eq` (the emitted list of `κ = l2wKappa side opp
rem` is `l2wColsOf side opp rem`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-! ## Definitions -/

/-- `Σ_{i<j} C(S,i)`. -/
def l2wcPre (S j : ℕ) : ℕ := ∑ i ∈ Finset.range j, S.choose i

/-- The number of coordinates `< M` of the `t`-th size-`j` subset of `Fin S`. -/
def l2wcLow (S M j t : ℕ) : ℕ :=
  if hj : j ≤ S then
    ((Finset.range j).filter fun i => (selectorSubsetSequence hj t).coords i < M).card
  else 0

/-- The class code from the counts `a` (left sites) and `b` (right sites). -/
def l2wcCode (H : ℕ) (side : Bool) (a b : ℕ) : ℕ :=
  (H-1-max a b)+H*((if side then (if b < a then 1 else 0) else (if a < b then 1 else 0))+
    2*(if side then 1 else 0))

section Classes

variable (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (plan : Plan x hp)

/-- The class index of copy rank `c` on side `side`. -/
def l2wcCodeOf (side : Bool) (c : ℕ) : ℕ :=
  l2wKappa x hp side (l2wOppOf x hp plan side c) (l2wRemOf x hp plan side c)

end Classes

/-- The triples of one copy. -/
def l2wcCopyList (slab c len : ℕ) : List (ℕ × ℕ × ℕ) := (List.range len).map fun deg => (slab,c,deg)

/-- The triples of one slab of the class `κ`. -/
def l2wcSlabList (slab copies : ℕ) (code act : ℕ → ℕ) (κ : ℕ) : List (ℕ × ℕ × ℕ) :=
  ((List.range copies).filter fun c => code c == κ).flatMap fun c => l2wcCopyList slab c (act c)

/-- The list the class writer emits for the class `κ`. -/
def l2wcList (slabs copies : ℕ) (code act : ℕ → ℕ) (κ : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range slabs).flatMap fun slab => l2wcSlabList slab copies code act κ

/-- The code table of the class `κ`: `code0` below `2H`, `code1` above. -/
def l2wcCodeAt (H : ℕ) (code0 code1 : ℕ → ℕ) (κ : ℕ) : ℕ → ℕ :=
  if κ < 2*H then code0 else code1

/-- The list of the class `κ` of the class writer. -/
def l2wcClassList (H slabs copies : ℕ) (code0 code1 act : ℕ → ℕ) (κ : ℕ) : List (ℕ × ℕ × ℕ) :=
  l2wcList slabs copies (l2wcCodeAt H code0 code1 κ) act κ

/-- The offset of the class `κ`: the total length of the classes before it. -/
def l2wcOff (H slabs copies : ℕ) (code0 code1 act : ℕ → ℕ) (κ : ℕ) : ℕ :=
  ∑ i ∈ Finset.range κ, (l2wcClassList H slabs copies code0 code1 act i).length

/-! ## Statements -/

theorem l2wc_cutoff_le (M : ℕ) : selectorLowFullFoldCutoff M ≤ 2*M+1 := by
  unfold selectorLowFullFoldCutoff
  have : 2*M*8024864471460624/10^17 ≤ 2*M :=
    Nat.div_le_of_le_mul (by nlinarith)
  omega

theorem l2wc_rank_val {M cutoff sL sR : ℕ}
    (g : Fin cutoff) (k : Fin ((Fintype.card (LowRunSite M)).choose g.val))
    (l : Fin sL) (r : Fin sR) :
    (selectorLowGradedCopyRank M cutoff sL sR (selectorLowGradedChannel M cutoff ⟨g,k⟩,l,r)).val =
      ((∑ j ∈ Finset.range g.val, (Fintype.card (LowRunSite M)).choose j)+k.val)*(sL*sR)+
        (finProdFinEquiv (l,r)).val := by
  let n := Fintype.card (LowRunSite M)
  let W := sL*sR
  let v := (finProdFinEquiv (l,r)).val
  change v+W*(finSigmaFinEquiv ((selectorLowGradedChannel M cutoff).symm
    (selectorLowGradedChannel M cutoff ⟨g,k⟩))).val = _
  rw [Equiv.symm_apply_apply,finSigmaFinEquiv_apply]
  change v+W*((∑ j : Fin g.val, n.choose j.val)+k.val) = _
  rw [Fin.sum_univ_eq_sum_range]
  ring

theorem l2wc_siteRank_inl {M : ℕ} (m : Fin (Fintype.card (LowRunSite M))) (q : Fin M) :
    (selectorLowGradedSiteRank M).symm m = Sum.inl q ↔ m.val = q.val := by
  rw [Equiv.symm_apply_eq]
  simp [selectorLowGradedSiteRank,Fin.ext_iff]

theorem l2wc_siteRank_inr {M : ℕ} (m : Fin (Fintype.card (LowRunSite M))) (q : Fin M) :
    (selectorLowGradedSiteRank M).symm m = Sum.inr q ↔ m.val = M+q.val := by
  rw [Equiv.symm_apply_eq]
  simp [selectorLowGradedSiteRank,Fin.ext_iff]
  omega

theorem l2wc_seq_congr {n n' j : ℕ} (h : n = n') (hj : j ≤ n) (hj' : j ≤ n') (t : ℕ) :
    (selectorSubsetSequence hj t).coords = (selectorSubsetSequence hj' t).coords := by
  subst h; rfl

theorem l2wc_inj {j : ℕ} {a : ℕ → ℕ} (hmono : ∀ i i', i < i' → i' < j → a i < a i')
    {i i' : ℕ} (hi : i < j) (hi' : i' < j) (h : a i = a i') : i = i' := by
  rcases lt_trichotomy i i' with h'|h'|h'
  · have := hmono i i' h' hi'; omega
  · exact h'
  · have := hmono i' i h' hi; omega

theorem l2wc_count_left {M j : ℕ} (a : ℕ → ℕ) (hmono : ∀ i i', i < i' → i' < j → a i < a i')
    (ch : Finset (Fin M ⊕ Fin M)) (hl : ∀ q : Fin M, Sum.inl q ∈ ch ↔ ∃ i < j, a i = q.val) :
    (Finset.univ.filter fun q : Fin M => Sum.inl q ∈ ch).card =
      ((Finset.range j).filter fun i => a i < M).card := by
  symm
  refine Finset.card_bij (fun i hi => (⟨a i,(Finset.mem_filter.1 hi).2⟩ : Fin M)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter,Finset.mem_range] at hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (hl _).2 ⟨i,hi.1,rfl⟩
  · intro i hi i' hi' h
    simp only [Finset.mem_filter,Finset.mem_range] at hi hi'
    exact l2wc_inj hmono hi.1 hi'.1 (congrArg Fin.val h)
  · intro q hq
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hq
    obtain ⟨i,hi,he⟩ := (hl q).1 hq
    exact ⟨i,by simp [hi,he,q.isLt],Fin.ext he⟩

theorem l2wc_count_right {M j : ℕ} (a : ℕ → ℕ) (hmono : ∀ i i', i < i' → i' < j → a i < a i')
    (ha : ∀ i < j, a i < M+M)
    (ch : Finset (Fin M ⊕ Fin M)) (hr : ∀ q : Fin M, Sum.inr q ∈ ch ↔ ∃ i < j, a i = M+q.val) :
    (Finset.univ.filter fun q : Fin M => Sum.inr q ∈ ch).card =
      ((Finset.range j).filter fun i => ¬ a i < M).card := by
  symm
  refine Finset.card_bij (fun i hi => (⟨a i-M,by
      have := ha i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
      omega⟩ : Fin M)) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter,Finset.mem_range] at hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (hr _).2 ⟨i,hi.1,by simp only; omega⟩
  · intro i hi i' hi' h
    simp only [Finset.mem_filter,Finset.mem_range] at hi hi'
    have h' := congrArg Fin.val h
    simp only at h'
    exact l2wc_inj hmono hi.1 hi'.1 (by omega)
  · intro q hq
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hq
    obtain ⟨i,hi,he⟩ := (hr q).1 hq
    exact ⟨i,by simp [hi,he],Fin.ext (by simp only; omega)⟩

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp}

theorem l2wc_sites (M : ℕ) : Fintype.card (LowRunSite M) = 2*M := by
  simp [LowRunSite]; ring

/-- (math) The copy count in graded form. -/
theorem l2wc_copies_eq :
    l2Copies x hp plan = l2wcPre (2*mid x hp) (selectorLowFullFoldCutoff (mid x hp))*
      (plan.shiftsL.length*plan.shiftsR.length) := by
  unfold l2Copies selectorLowChannelCardPrefix l2wcPre
  rw [l2wc_sites]

/-- (math) Every rank below `pre S cut·T` is `(pre j+t)·T+u`. -/
theorem l2wc_decomp {S cut T c : ℕ} (hc : c < l2wcPre S cut*T) :
    ∃ j < cut, ∃ t < S.choose j, ∃ u < T, c = (l2wcPre S j+t)*T+u := by
  have hT : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h|h
    · subst h; simp at hc
    · exact h
  have hg : c/T < l2wcPre S cut := by
    rw [Nat.div_lt_iff_lt_mul hT]; exact hc
  have key : ∀ m g, g < l2wcPre S m → ∃ j < m, ∃ t < S.choose j, g = l2wcPre S j+t := by
    intro m
    induction m with
    | zero => intro g hg; simp [l2wcPre] at hg
    | succ m ih =>
      intro g hg
      have e : l2wcPre S (m+1) = l2wcPre S m+S.choose m := by
        unfold l2wcPre; rw [Finset.sum_range_succ]
      by_cases h : g < l2wcPre S m
      · obtain ⟨j,hj,t,ht,rfl⟩ := ih g h
        exact ⟨j,by omega,t,ht,rfl⟩
      · exact ⟨m,by omega,g-l2wcPre S m,by omega,by omega⟩
  obtain ⟨j,hj,t,ht,he⟩ := key cut (c/T) hg
  refine ⟨j,hj,t,ht,c%T,Nat.mod_lt _ hT,?_⟩
  rw [← he]
  exact (Nat.div_add_mod' c T).symm

/-- (math) The class code of copy `(pre j+t)·T+u`. -/
theorem l2wc_codeOf_eq (side : Bool) {j t u : ℕ} (hj : j < selectorLowFullFoldCutoff (mid x hp))
    (ht : t < (2*mid x hp).choose j) (hu : u < plan.shiftsL.length*plan.shiftsR.length) :
    l2wcCodeOf x hp plan side ((l2wcPre (2*mid x hp) j+t)*(plan.shiftsL.length*plan.shiftsR.length)+u) =
      l2wcCode (mid x hp/2+1) side (l2wcLow (2*mid x hp) (mid x hp) j t)
        (j-l2wcLow (2*mid x hp) (mid x hp) j t) := by
  set M := mid x hp with hM
  set cut := selectorLowFullFoldCutoff M with hcut
  set T := plan.shiftsL.length*plan.shiftsR.length with hT
  have hS := l2wc_sites M
  have hj2 : j ≤ 2*M := by have := l2wc_cutoff_le M; omega
  have hjS : j ≤ Fintype.card (LowRunSite M) := by rw [hS]; exact hj2
  have ht' : t < (Fintype.card (LowRunSite M)).choose j := by rw [hS]; exact ht
  -- the copy rank
  let lr := (finProdFinEquiv (m := plan.shiftsL.length) (n := plan.shiftsR.length)).symm ⟨u,hu⟩
  let e : ↥(lowRunChannels M cut) × Fin plan.shiftsL.length × Fin plan.shiftsR.length :=
    (selectorLowGradedChannel M cut ⟨⟨j,hj⟩,⟨t,ht'⟩⟩,lr.1,lr.2)
  have hRank : ((l2Rank x hp plan) e).val = (l2wcPre (2*M) j+t)*T+u := by
    have h1 : (finProdFinEquiv (lr.1,lr.2)).val = u := by
      simp only [lr,Prod.mk.eta,Equiv.apply_symm_apply]
    have h2 := l2wc_rank_val (M := M) (cutoff := cut) (sL := plan.shiftsL.length)
      (sR := plan.shiftsR.length) ⟨j,hj⟩ ⟨t,ht'⟩ lr.1 lr.2
    rw [h1] at h2
    change ((selectorLowGradedCopyRank M cut plan.shiftsL.length plan.shiftsR.length) e).val = _
    rw [h2]
    unfold l2wcPre
    simp only [hS]
    rfl
  have hc : (l2wcPre (2*M) j+t)*T+u < l2Copies x hp plan := hRank ▸ ((l2Rank x hp plan) e).isLt
  have hsymm : (l2Rank x hp plan).symm ⟨_,hc⟩ = e := by
    rw [Equiv.symm_apply_eq]; exact Fin.ext hRank.symm
  -- the channel
  let sites : Fin (Fintype.card (LowRunSite M)) ≃ ↥(Finset.univ : Finset (LowRunSite M)) :=
    (selectorLowGradedSiteRank M).symm.trans
      (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)).symm
  set ch := ((l2Rank x hp plan).symm ⟨_,hc⟩).1.val with hch
  have hch' : ch = (selectorSubsetPackedRoute sites j ⟨t,ht'⟩).val := by
    rw [hch,hsymm]; rfl
  set a := (selectorSubsetSequence hjS t).coords with ha
  have hav := (selectorSubsetSequence hjS t).coords_valid
  have hmem : ∀ s, s ∈ ch ↔ ∃ i : Fin j, (selectorLowGradedSiteRank M).symm
      ⟨a i.val,hav.1 i.val i.isLt⟩ = s := by
    intro s
    rw [hch',selectorSubsetPackedRoute_mem_coords sites hjS ⟨t,ht'⟩ s]
    rfl
  have hl : ∀ q : Fin M, Sum.inl q ∈ ch ↔ ∃ i < j, a i = q.val := by
    intro q
    rw [hmem]
    simp only [l2wc_siteRank_inl]
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.isLt,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  have hr : ∀ q : Fin M, Sum.inr q ∈ ch ↔ ∃ i < j, a i = M+q.val := by
    intro q
    rw [hmem]
    simp only [l2wc_siteRank_inr]
    exact ⟨fun ⟨i,h⟩ => ⟨i.val,i.isLt,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩
  have hmono : ∀ i i', i < i' → i' < j → a i < a i' := hav.2
  have haS : ∀ i < j, a i < M+M := fun i hi => by
    have := hav.1 i hi; change a i < Fintype.card (LowRunSite M) at this; omega
  have hA : l2wcLow (2*M) M j t = ((Finset.range j).filter fun i => a i < M).card := by
    unfold l2wcLow
    rw [dif_pos hj2,← l2wc_seq_congr hS hjS hj2]
  have hcnt : ((Finset.range j).filter fun i => a i < M).card +
      ((Finset.range j).filter fun i => ¬ a i < M).card = j := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range j) (fun i => a i < M)
    rwa [Finset.card_range] at this
  have hL := l2wc_count_left a hmono ch hl
  have hR := l2wc_count_right a hmono haS ch hr
  rw [← hA] at hL hcnt
  set A := l2wcLow (2*M) M j t with hAdef
  have hRc : (Finset.univ.filter fun q : Fin M => Sum.inr q ∈ ch).card = j-A := by rw [hR]; exact Nat.eq_sub_of_add_eq' hcnt
  have hu0 : selectorLowChannelAxisUsed false false ch = A := by
    unfold selectorLowChannelAxisUsed; simpa [selectorLowCyclicAxis] using hL
  have hu1 : selectorLowChannelAxisUsed false true ch = j-A := by
    unfold selectorLowChannelAxisUsed; simpa [selectorLowCyclicAxis] using hRc
  have hu2 : selectorLowChannelAxisUsed true false ch = j-A := by
    unfold selectorLowChannelAxisUsed; simpa [selectorLowCyclicAxis] using hRc
  have hu3 : selectorLowChannelAxisUsed true true ch = A := by
    unfold selectorLowChannelAxisUsed; simpa [selectorLowCyclicAxis] using hL
  have hopp : ∀ side, l2wOppOf x hp plan side ((l2wcPre (2*M) j+t)*T+u) =
      selectorLowCyclicChannelAxis side ch := by
    intro side; unfold l2wOppOf; rw [dif_pos hc]
  have hrem : ∀ side, l2wRemOf x hp plan side ((l2wcPre (2*M) j+t)*T+u) =
      M/2-selectorLowChannelAxisUsed side (selectorLowCyclicChannelAxis side ch) ch := by
    intro side; unfold l2wRemOf; rw [dif_pos hc,hopp]
  clear hsymm
  clear hch' hmem hl hr hmono haS hcnt hL hR hRc hRank
  unfold l2wcCodeOf l2wKappa l2wcCode
  rw [hopp,hrem]
  unfold selectorLowCyclicChannelAxis
  cases side
  · rw [hu0,hu1]
    by_cases h : A < j-A
    · simp [h,hu1]; omega
    · simp [h,hu0]; omega
  · rw [hu2,hu3]
    by_cases h : j-A < A
    · simp [h,hu3]; omega
    · simp [h,hu2]; omega

/-- (math) The class index is below `4H`, and below `2H` exactly on the left side. -/
theorem l2wc_kappa_lt (side opp : Bool) {rem : ℕ} (hrem : rem ≤ mid x hp/2) :
    l2wKappa x hp side opp rem < 4*(mid x hp/2+1) ∧
      (l2wKappa x hp side opp rem < 2*(mid x hp/2+1) ↔ side = false) := by
  unfold l2wKappa
  cases side <;> cases opp <;> simp <;> constructor <;> nlinarith

/-- (math) The emitted list of `κ = l2wKappa side opp rem` is the class list. -/
theorem l2wc_list_eq (side opp : Bool) {rem : ℕ} (hrem : rem ≤ mid x hp/2) :
    l2wcList (l2wSlabs x) (l2Copies x hp plan) (l2wcCodeOf x hp plan side) (l2Active x hp plan)
      (l2wKappa x hp side opp rem) = l2wColsOf x hp plan side opp rem := by
  have key : ∀ c, (l2wcCodeOf x hp plan side c == l2wKappa x hp side opp rem) =
      (l2wOppOf x hp plan side c == opp && l2wRemOf x hp plan side c == rem) := by
    intro c
    have hr' : l2wRemOf x hp plan side c ≤ mid x hp/2 := by
      unfold l2wRemOf; split_ifs <;> omega
    unfold l2wcCodeOf l2wKappa
    generalize l2wRemOf x hp plan side c = q at hr' ⊢
    generalize l2wOppOf x hp plan side c = o
    cases side <;> cases opp <;> cases o <;> simp <;> omega
  unfold l2wcList l2wcSlabList l2wcCopyList l2wColsOf
  congr 1
  funext slab
  congr 1
  exact List.filter_congr fun c _ => key c

theorem l2wc_flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (m : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ m) : (l.flatMap f).length ≤ l.length*m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have h1 := h a (by simp)
    have h2 := ih (fun b hb => h b (by simp [hb]))
    omega

/-- (math) The length of an emitted list. -/
theorem l2wc_list_length_le (slabs copies : ℕ) (code act : ℕ → ℕ) (κ cut : ℕ)
    (hact : ∀ c < copies, act c ≤ cut) :
    (l2wcList slabs copies code act κ).length ≤ slabs*(copies*cut) := by
  have hs : ∀ slab, (l2wcSlabList slab copies code act κ).length ≤ copies*cut := by
    intro slab
    unfold l2wcSlabList
    refine (l2wc_flatMap_length_le _ _ cut fun c hc => ?_).trans
      (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans (by simp)))
    simp only [List.mem_filter,List.mem_range] at hc
    simpa [l2wcCopyList] using hact c hc.1
  unfold l2wcList
  exact (l2wc_flatMap_length_le _ _ _ fun slab _ => hs slab).trans (by simp)

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: `l2wb_sizePoly`

The request count `outer·l2Packed` and the crude panel side `Q^{W+1}` are polynomial in `pars`.
With `P = (n+1)(U+1)(s+1)(p+1)` and `M = mid = clog₄(sp)`, `4^M ≤ 4sp+1 ≤ 4P`. Then:
* `outer·l2Packed ≤ outer·l2WidthMax ≤ 294840·pairC·P^9` (`frontierL2P_packed_done`).
* `Q^{W+1} ≤ (2^{262t})^{M+1} ≤ (16P)^{131t}` (`W+1 ≤ 2M+2`, `Q = 2^{131t}`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wb_pars_prod (x : OracleInst) :
    ((foldedScratchOracleTask.pars x).map (·+1)).prod = (x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))) := rfl

theorem l2wb_mid_eq (x : OracleInst) (hp : 0 < x.p) : mid x hp = Nat.clog 4 (x.s*x.p) := rfl

theorem l2wb_pow_mid_le (x : OracleInst) (hp : 0 < x.p) : 4^(mid x hp) ≤ 4*(x.s*x.p)+1 := by
  rw [l2wb_mid_eq]
  rcases Nat.lt_or_ge 1 (x.s*x.p) with h|h
  · have h1 := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 4) h
    have hc : 0 < Nat.clog 4 (x.s*x.p) := Nat.clog_pos (by norm_num) h
    have e : 4^(Nat.clog 4 (x.s*x.p)) = 4*4^(Nat.clog 4 (x.s*x.p)).pred := by
      rw [← pow_succ',Nat.pred_eq_sub_one,Nat.sub_add_cancel hc]
    rw [e]
    have := Nat.mul_le_mul_left 4 h1.le
    omega
  · rw [Nat.clog_of_right_le_one h]; simp

theorem l2wb_ceil_le (M : ℕ) : ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊ ≤ 11*M+1 := by
  apply Nat.ceil_le.mpr
  push_cast
  have : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith

theorem l2wb_log_le (n : ℕ) : Nat.log 2 n+1 ≤ n+1 := by
  have := Nat.log_le_self 2 n
  omega

theorem l2wb_cutoff_le (M : ℕ) : selectorLowFullFoldCutoff M ≤ 2*M+1 := by
  unfold selectorLowFullFoldCutoff
  have : 2*M*8024864471460624/10^17 ≤ 2*M :=
    Nat.div_le_of_le_mul (by nlinarith)
  omega

theorem l2wb_h2Mid (x : OracleInst) (hp : 0 < x.p) :
    h2Mid (foldedScratchOracleTask.pars x) = mid x hp := by rw [l2wb_mid_eq]; rfl

theorem l2wb_parN (x : OracleInst) : parN (foldedScratchOracleTask.pars x) = x.n := rfl
theorem l2wb_parS (x : OracleInst) : parS (foldedScratchOracleTask.pars x) = x.s := rfl

theorem l2wb_channelCount_le (M : ℕ) : lowChannelCount M ≤ 4^M := by
  unfold lowChannelCount
  have hsub : Finset.range (selectorLowFullFoldCutoff M) ⊆ Finset.range (2*M+1) :=
    fun y hy => Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hy; have := l2wb_cutoff_le M; omega)
  calc ∑ k ∈ Finset.range (selectorLowFullFoldCutoff M), (2*M).choose k
      ≤ ∑ k ∈ Finset.range (2*M+1), (2*M).choose k := Finset.sum_le_sum_of_subset hsub
    _ = 2^(2*M) := Nat.sum_range_choose (2*M)
    _ = 4^M := by rw [pow_mul]; norm_num

set_option maxHeartbeats 2000000 in
/-- (size) The request count and the crude panel side are polynomial. -/
theorem l2wb_sizePoly_done (pairC : ℕ) : ∃ s k : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (plan : Plan x hp), PlanGood x hp plan pairC →
    outer x hp*l2Packed x hp plan ≤ polyBound s k (foldedScratchOracleTask.pars x) ∧
    (l2wAction.rows*l2wAction.inner*l2wAction.cols)^(l2Win x hp+1) ≤
      polyBound s k (foldedScratchOracleTask.pars x) := by
  obtain ⟨t,ht,hr,hi,hc,-⟩ := l2wAction_spec
  refine ⟨524*t+19+pairC,131*t+9,fun x _ hp plan hG => ?_⟩
  set P := (x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))) with hP
  have hpb : polyBound (524*t+19+pairC) (131*t+9) (foldedScratchOracleTask.pars x) =
      2^(524*t+19+pairC)*P^(131*t+9) := by
    unfold polyBound; rw [l2wb_pars_prod]
  rw [hpb]
  set M := mid x hp with hM
  have h4 := l2wb_pow_mid_le x hp
  rw [← hM] at h4
  have hP1 : 0 < P := by rw [hP]; positivity
  have hR : (x.s+1)*(x.p+1) ≤ P := by
    rw [hP,mul_one]
    calc (x.s+1)*(x.p+1) ≤ (x.U+1)*((x.s+1)*(x.p+1)) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ (x.n+1)*((x.U+1)*((x.s+1)*(x.p+1))) := Nat.le_mul_of_pos_left _ (by omega)
  have hNS : (x.n+1)*(x.s+1) ≤ P := by
    rw [hP,mul_one]
    apply Nat.mul_le_mul_left
    calc x.s+1 ≤ (x.s+1)*(x.p+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ (x.U+1)*((x.s+1)*(x.p+1)) := Nat.le_mul_of_pos_left _ (by omega)
  have hPn : x.n+1 ≤ P := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hNS
  have hPs : x.n+x.s ≤ P := by
    have : (x.n+1)*(x.s+1) = x.n*x.s+x.n+x.s+1 := by ring
    omega
  have hPsp : 4*(x.s*x.p)+1 ≤ 4*P := by
    have : (x.s+1)*(x.p+1) = x.s*x.p+x.s+x.p+1 := by ring
    omega
  have h4P : 4^M ≤ 4*P := h4.trans hPsp
  have hMP : M ≤ 4*P := (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans h4P
  clear_value P
  have hPk : P^9 ≤ P^(131*t+9) := Nat.pow_le_pow_right hP1 (by omega)
  have h2s : 2^(19+pairC) ≤ 2^(524*t+19+pairC) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpc : pairC < 2^pairC := Nat.lt_two_pow_self
  constructor
  · -- the request count
    have hPk' := frontierL2P_packed_done pairC x hp plan hG
    have hC := l2wb_ceil_le M
    have hO : outer x hp ≤ 45*P := by
      have e : outer x hp = ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M := rfl
      omega
    have hH : h2WidthMax (foldedScratchOracleTask.pars x) ≤ P*(P*P)*(91*P) := by
      unfold h2WidthMax
      rw [l2wb_h2Mid x hp,l2wb_parN,l2wb_parS]
      have a1 : (x.n+x.s-1)/x.s ≤ P := (Nat.div_le_self _ _).trans (by omega)
      have a2 : x.n*x.n ≤ P*P := Nat.mul_le_mul (by omega) (by omega)
      have a3 : 2*(M+(⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M))+1 ≤ 91*P := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
    have hCh : lowChannelCount M ≤ 4*P := (l2wb_channelCount_le M).trans h4P
    have hLg : (Nat.log 2 x.n+1)^2 ≤ P^2 := Nat.pow_le_pow_left ((l2wb_log_le x.n).trans hPn) 2
    have hCu : selectorLowFullFoldCutoff M ≤ 9*P := by have := l2wb_cutoff_le M; omega
    have hWM : l2WidthMax pairC (foldedScratchOracleTask.pars x) ≤
        2*((P*(P*P)*(91*P))*((4*P)*(pairC*P^2)))*(9*P) := by
      unfold l2WidthMax
      rw [l2wb_h2Mid x hp,l2wb_parN]
      gcongr
    calc outer x hp*l2Packed x hp plan
        ≤ (45*P)*(2*((P*(P*P)*(91*P))*((4*P)*(pairC*P^2)))*(9*P)) :=
          Nat.mul_le_mul hO (hPk'.trans hWM)
      _ = (294840*pairC)*P^9 := by ring
      _ ≤ 2^(19+pairC)*P^9 := by
          gcongr
          rw [pow_add]
          exact Nat.mul_le_mul (by norm_num) hpc.le
      _ ≤ 2^(524*t+19+pairC)*P^(131*t+9) := Nat.mul_le_mul h2s hPk
  · -- the crude panel side
    have hW : l2Win x hp+1 ≤ 2*M+2 := by unfold l2Win; omega
    have hQ : l2wAction.rows*l2wAction.inner*l2wAction.cols = 2^(131*t) := by
      rw [hr,hi,hc,← mul_pow,← mul_pow,← pow_add,← pow_add,← pow_mul]
    have e1 : (2^(131*t))^(2*M+2) = 2^(2*(M+1)*(131*t)) := by
      rw [← pow_mul]; congr 1; ring
    have e2 : (4*4^M)^(131*t) = 2^(2*(M+1)*(131*t)) := by
      rw [← pow_succ',show (4 : ℕ)^(M+1) = 2^(2*(M+1)) by rw [pow_mul]; norm_num,← pow_mul]
    calc (l2wAction.rows*l2wAction.inner*l2wAction.cols)^(l2Win x hp+1)
        ≤ (2^(131*t))^(2*M+2) := by rw [hQ]; exact Nat.pow_le_pow_right (by positivity) hW
      _ = (4*4^M)^(131*t) := by rw [e1,e2]
      _ ≤ (16*P)^(131*t) := Nat.pow_le_pow_left (by omega) _
      _ = 2^(524*t)*P^(131*t) := by
          rw [mul_pow,show (16 : ℕ) = 2^4 by norm_num,← pow_mul,show 4*(131*t) = 524*t by ring]
      _ ≤ 2^(524*t+19+pairC)*P^(131*t+9) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
            (Nat.pow_le_pow_right hP1 (by omega))

end

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer: towards `frontierL2W_bankFits` (the root-line exponent)

The B2 count `l2wBankWork` has two terms, `cells·good²·(root+yates)`.

**Root term.** Use `bands·|good| ≤ n·side/4^k+|good|` and `width = |good|·4^k`. The term splits into
* `A = (n·side)²·(n/s)·12^M·(3/4)^k·polylog`;
* `B = |good|²·12^{M+k}·(n/s)·polylog`.

With `k ≥ (c-1)M`, `4^M ≥ sp` and `γ := log₄12+(c-1)·log₄(3/4) < 0`, term A is at most
`n^{3+b(γ-1)+φ(1+γ)}`, against the read slot `n^{3-b+(b+φ)·reads}`. The exponent gap is
`R(φ) = b(reads-γ)-φ(1+γ-reads)`. It is linear in `φ` and positive on `[0, b+10⁻¹⁴]`:
`R(b) = 3.98·10⁻⁵`. Term B has the same gap at `φ = b`.

**Yates term.** Through `frontierL2P_levelStartup_done` it is at most `n^{3+φ/2-3b/2+(b+φ)ψ}`.
The gap is `(b-φ)/2+(b+φ)(reads-ψ) ≥ 9·10⁻¹⁰` with the provable `reads ≥ 0.40305471`.

This file proves the exponent facts: `l2w_logb_two_three_le`, `l2w_gamma_le` and
`l2w_root_gap`.
-/

namespace APSPResearch
namespace Frontier

/-- `log₂3 ≤ 485/306`, from `3^306 ≤ 2^485`. -/
theorem l2w_logb_two_three_le : Real.logb 2 3 ≤ 485/306 := by
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num)]
  have h : (3 : ℝ)^(306 : ℕ) ≤ ((2 : ℝ)^((485/306 : ℝ)))^(306 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ)^((485/306 : ℝ))),← Real.rpow_mul (by norm_num)]
    norm_num
    have : (3 : ℕ)^306 ≤ 2^485 := by decide
    exact_mod_cast this
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h

/-- The root rate: `γ = log₄12+(c-1)·log₄(3/4) ≤ -0.09736`. The true value is `-0.097392`. -/
theorem l2w_gamma_le :
    Real.logb 4 12+(9107/1000 : ℝ)*Real.logb 4 (3/4) ≤ -9736/100000 := by
  have h4 : Real.logb 4 = fun y => Real.logb 2 y/2 := by
    funext y
    rw [show (4 : ℝ) = 2^(2 : ℕ) by norm_num,Real.logb,Real.logb,Real.log_pow]
    push_cast; ring
  have h12 : Real.logb 2 12 = 2+Real.logb 2 3 := by
    rw [show (12 : ℝ) = 2^(2 : ℕ)*3 by norm_num,Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_pow]
    simp [Real.logb_self_eq_one]
  have h34 : Real.logb 2 (3/4) = Real.logb 2 3-2 := by
    rw [Real.logb_div (by norm_num) (by norm_num),show (4 : ℝ) = 2^(2 : ℕ) by norm_num,
      Real.logb_pow]
    simp [Real.logb_self_eq_one]
  have h3 := l2w_logb_two_three_le
  simp only [h4,h12,h34]
  nlinarith

/-- (root gap) For every phase `0 ≤ φ ≤ b+10⁻¹⁴`, with `γ ≤ -0.09736` and the provable
`reads ≥ 0.40305471`, the root exponent sits below the read slot by `10⁻⁵`:
`b(γ-1)+φ(1+γ)+10⁻⁵ ≤ -b+(b+φ)·reads`. -/
theorem l2w_root_gap {γ reads φ : ℝ} (hγ : γ ≤ -9736/100000) 
    (hreads : 40305471/10^8 ≤ reads) (hφ : 0 ≤ φ)
    (hφb : φ ≤ fullFoldWitnessBlockExponent+1/10^14) :
    fullFoldWitnessBlockExponent*(γ-1)+φ*(1+γ)+1/10^5 ≤
      -fullFoldWitnessBlockExponent+(fullFoldWitnessBlockExponent+φ)*reads := by
  unfold fullFoldWitnessBlockExponent at *
  nlinarith

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2-bank prep: the generalized startup lemma (B4-math)

`frontierL2P_levelStartup_done : type_of% @frontierL2P_levelStartup`, with `M₀ = 100`.

Proof (all exponents base 2, `W = ⌊(36M+24)/25⌋`, `k = ⌈10.107M⌉-M`, `A = cutoff-1 = ⌊2vM⌋`,
`t = A-a`, `r = rem·W/k`):
* discrete tangent for binomials: `C(2M,a)·8^t ≤ C(2M,A)` since `9A ≤ 2M`;
* `C(2M,A) ≤ lowChannelCount M` (one summand);
* geometric ball bound at `x = 1/20`: `ball(W,r) ≤ 2^{(9/125)W+(13/3)r}`;
* `r ≤ 0.047·W+t/2`, from `2rem ≤ (M-A)+t`, `1000(M-A) ≤ 94k` (`M ≥ 61`) and `W ≤ k`;
* exponent: `M+1.1((9/125)W+(13/3)r)-3t ≤ W` since `25W ≥ 36M`:
  the `W` coefficient is `25/36+0.0792+0.22403 = 0.99768 ≤ 1` and the `t` coefficient is
  `1.1·(13/3)/2-3 = -0.617 ≤ 0`.
-/

namespace APSPResearch
namespace Frontier

open APSP.PriceCertificate

/-- Discrete tangent line of the binomial row below `n/9`. -/
theorem l2s_choose_chain {n A : ℕ} (hA : 9*A ≤ n) :
    ∀ d a, a+d ≤ A → n.choose a*8^d ≤ n.choose (a+d) := by
  intro d
  induction d with
  | zero => intro a _; simp
  | succ d ih =>
    intro a h
    have h1 := ih a (by omega)
    have h2 := Nat.choose_succ_right_eq n (a+d)
    have h3 : 8*(a+d+1) ≤ n-(a+d) := by omega
    have h4 : n.choose (a+d)*8 ≤ n.choose (a+d+1) := by
      have : n.choose (a+d)*8*(a+d+1) ≤ n.choose (a+d+1)*(a+d+1) := by
        rw [h2,mul_assoc]; exact Nat.mul_le_mul_left _ h3
      exact Nat.le_of_mul_le_mul_right this (by omega)
    calc n.choose a*8^(d+1) = n.choose a*8^d*8 := by ring
      _ ≤ n.choose (a+d)*8 := Nat.mul_le_mul_right _ h1
      _ ≤ _ := by rw [show a+(d+1) = a+d+1 by omega]; exact h4

/-- The geometric ball bound at `x = 1/20`, in base 2. -/
theorem l2s_ball_le (size cap : ℕ) :
    (binaryBallVolume size cap : ℝ) ≤ (2 : ℝ)^((9/125 : ℝ)*size+(13/3 : ℝ)*cap) := by
  have hA : (21/20 : ℝ) ≤ (2 : ℝ)^(9/125 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 21/20)
      (by positivity : (0 : ℝ) ≤ 2^(9/125 : ℝ)) (by decide : (125 : ℕ) ≠ 0)).mp
    simp only [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [show (9/125 : ℝ)*((125 : ℕ) : ℝ) = (9 : ℕ) by norm_num, Real.rpow_natCast]
  have hB : (20 : ℝ) ≤ (2 : ℝ)^(13/3 : ℝ) := by
    apply (pow_le_pow_iff_left₀ (by norm_num : (0 : ℝ) ≤ 20)
      (by positivity : (0 : ℝ) ≤ 2^(13/3 : ℝ)) (by decide : (3 : ℕ) ≠ 0)).mp
    simp only [← Real.rpow_natCast]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [show (13/3 : ℝ)*((3 : ℕ) : ℝ) = (13 : ℕ) by norm_num, Real.rpow_natCast]
  have hG := selectorLowBinaryBall_geometric_le size cap (1/20) (by norm_num) (by norm_num)
  rw [one_div,inv_pow,mul_inv_le_iff₀ (by positivity : 0 < (20 : ℝ)^cap),
    show (1+(20 : ℝ)⁻¹ : ℝ) = 21/20 by norm_num] at hG
  refine hG.trans ?_
  calc
    _ ≤ ((2 : ℝ)^(9/125 : ℝ))^size*((2 : ℝ)^(13/3 : ℝ))^cap :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hA _) (pow_le_pow_left₀ (by positivity) hB _)
        (by positivity) (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

theorem frontierL2P_levelStartup_done : stub_pi% @frontierL2P_levelStartup.stmt := by
  refine ⟨100,?_⟩
  intro M hM a ha rem harem
  -- names
  set W : ℕ := (36*M+24)/25 with hWdef
  set K : ℕ := ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M with hKdef
  set r : ℕ := rem*W/K with hrdef
  set A : ℕ := 2*M*8024864471460624/10^17 with hAdef
  have hcut : selectorLowFullFoldCutoff M = A+1 := rfl
  rw [hcut] at ha
  have haA : a ≤ A := by omega
  -- arithmetic facts on `A`
  have hZ : A*10^17 ≤ 2*M*8024864471460624 := Nat.div_mul_le_self _ _
  have hZ' : 2*M*8024864471460624 < (A+1)*10^17 := by
    have := Nat.lt_mul_div_succ (2*M*8024864471460624) (show 0 < 10^17 by norm_num)
    rw [← hAdef] at this
    linarith
  have hAR : (16049728942921248 : ℝ)*M < ((A : ℝ)+1)*100000000000000000 := by
    have h : ((2*M*8024864471460624 : ℕ) : ℝ) < (((A+1)*10^17 : ℕ) : ℝ) := by exact_mod_cast hZ'
    push_cast at h
    linarith
  norm_num at hZ hZ'
  have h9A : 9*A ≤ 2*M := by omega
  have hAM : A ≤ M := by omega
  -- `W`
  have hW25 : 36*M ≤ 25*W := by omega
  have hW25' : 25*W ≤ 36*M+24 := by omega
  have hWR : (36 : ℝ)*M ≤ 25*W := by exact_mod_cast hW25
  have hWR' : (25 : ℝ)*W ≤ 36*M+24 := by exact_mod_cast hW25'
  -- `K`
  have hMR : (100 : ℝ) ≤ M := by exact_mod_cast hM
  have hCeil : (10107/1000 : ℝ)*M ≤ (⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
  have hMC : M ≤ ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ := by
    have : (M : ℝ) ≤ (⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ : ℝ) := by linarith
    exact_mod_cast this
  have hKR : (9107/1000 : ℝ)*M ≤ (K : ℝ) := by
    rw [hKdef,Nat.cast_sub hMC]; linarith
  have hKpos : (0 : ℝ) < K := by linarith
  have hWK : (W : ℝ) ≤ K := by linarith
  have hMA : (1000 : ℝ)*((M : ℝ)-A) ≤ 94*K := by linarith
  -- `r ≤ 0.047 W + t/2`
  have hrem : (2 : ℝ)*rem ≤ (M : ℝ)-A+((A : ℝ)-a) := by
    have : 2*rem ≤ M-a := by omega
    have h' : ((2*rem : ℕ) : ℝ) ≤ ((M-a : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_sub (by omega)] at h'
    push_cast at h'
    linarith
  have hr : (r : ℝ) ≤ (47/1000 : ℝ)*W+((A : ℝ)-a)/2 := by
    have h1 : (r : ℝ) ≤ ((rem*W : ℕ) : ℝ)/(K : ℝ) := Nat.cast_div_le
    push_cast at h1
    set q : ℝ := (W : ℝ)/K with hq
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := (div_le_one hKpos).mpr hWK
    have hKq : (K : ℝ)*q = W := by rw [hq]; field_simp
    have h2 : (rem : ℝ)*W/K = rem*q := by rw [hq,mul_div_assoc]
    rw [h2] at h1
    have hta : (0 : ℝ) ≤ (A : ℝ)-a := by
      have : (a : ℝ) ≤ A := by exact_mod_cast haA
      linarith
    have h3 : (2 : ℝ)*rem*q ≤ ((M : ℝ)-A)*q+((A : ℝ)-a)*q := by
      have := mul_le_mul_of_nonneg_right hrem hq0
      linarith
    have h4 : (1000 : ℝ)*((M : ℝ)-A)*q ≤ 94*W := by
      have := mul_le_mul_of_nonneg_right hMA hq0
      rw [mul_assoc (94 : ℝ),hKq] at this
      linarith
    have h5 : ((A : ℝ)-a)*q ≤ (A : ℝ)-a := mul_le_of_le_one_right hta hq1
    linarith
  -- the three bounds
  have hChoose : ((2*M).choose a : ℝ)*(2 : ℝ)^((3 : ℝ)*((A : ℝ)-a)) ≤ ((2*M).choose A : ℝ) := by
    have h := l2s_choose_chain h9A (A-a) a (by omega)
    rw [show a+(A-a) = A by omega] at h
    have h' : ((2*M).choose a : ℝ)*(8 : ℝ)^(A-a) ≤ ((2*M).choose A : ℝ) := by exact_mod_cast h
    have h8 : (8 : ℝ)^(A-a) = (2 : ℝ)^((3 : ℝ)*((A : ℝ)-a)) := by
      rw [← Nat.cast_sub haA, show (8 : ℝ) = (2 : ℝ)^(3 : ℝ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
    rw [h8] at h'
    exact h'
  have hCount : ((2*M).choose A : ℝ) ≤ (lowChannelCount M : ℝ) := by
    have : (2*M).choose A ≤ lowChannelCount M := by
      unfold lowChannelCount
      rw [hcut]
      exact Finset.single_le_sum (f := fun k => (2*M).choose k) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_self A))
    exact_mod_cast this
  have hFour : ((4 : ℝ)^M)^(1/2 : ℝ) = (2 : ℝ)^(M : ℝ) := by
    rw [show (4 : ℝ)^M = (2 : ℝ)^((2 : ℝ)*M) by
        rw [show (4 : ℝ) = (2 : ℝ)^(2 : ℝ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)],
      ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  have hBall : (binaryBallVolume W r : ℝ)^(11/10 : ℝ) ≤
      (2 : ℝ)^((11/10 : ℝ)*((9/125 : ℝ)*W+(13/3 : ℝ)*r)) := by
    rw [mul_comm (11/10 : ℝ),Real.rpow_mul (by norm_num)]
    exact Real.rpow_le_rpow (by positivity) (l2s_ball_le W r) (by norm_num)
  have hTwoW : (2 : ℝ)^W = (2 : ℝ)^(W : ℝ) := (Real.rpow_natCast _ _).symm
  -- the exponent
  have hExp : (M : ℝ)+(11/10 : ℝ)*((9/125 : ℝ)*W+(13/3 : ℝ)*r) ≤ (3 : ℝ)*((A : ℝ)-a)+W := by
    have hta : (0 : ℝ) ≤ (A : ℝ)-a := by
      have : (a : ℝ) ≤ A := by exact_mod_cast haA
      linarith
    have hW0 : (0 : ℝ) ≤ W := by positivity
    linarith
  rw [hFour,hTwoW]
  calc ((2*M).choose a : ℝ)*((2 : ℝ)^(M : ℝ)*(binaryBallVolume W r : ℝ)^(11/10 : ℝ))
      ≤ ((2*M).choose a : ℝ)*((2 : ℝ)^(M : ℝ)*
          (2 : ℝ)^((11/10 : ℝ)*((9/125 : ℝ)*W+(13/3 : ℝ)*r))) := by gcongr
    _ = ((2*M).choose a : ℝ)*(2 : ℝ)^((M : ℝ)+(11/10 : ℝ)*((9/125 : ℝ)*W+(13/3 : ℝ)*r)) := by
      rw [Real.rpow_add (by norm_num)]
    _ ≤ ((2*M).choose a : ℝ)*(2 : ℝ)^((3 : ℝ)*((A : ℝ)-a)+W) := by
      gcongr
      · norm_num
    _ = ((2*M).choose a : ℝ)*(2 : ℝ)^((3 : ℝ)*((A : ℝ)-a))*(2 : ℝ)^(W : ℝ) := by
      rw [Real.rpow_add (by norm_num),mul_assoc]
    _ ≤ ((2*M).choose A : ℝ)*(2 : ℝ)^(W : ℝ) := by gcongr
    _ ≤ (lowChannelCount M : ℝ)*(2 : ℝ)^(W : ℝ) := by gcongr

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer: `frontierL2W_bankFits` (proof)

`l2wBankWork = (bands·good)²·slabs·runs·shifts·2·(root+yates)`. With the band fit
`width ≤ n·side` (`selectorPhysicalBands_witnessFit_rounded`, for `n ≥ N`):
`(bands·good)²·16^k ≤ 4(n·side)² ≤ 16n²p`. Then
* root: `12^{M+k}/16^k ≤ (4^M)^γ ≤ n^{(b+φ)γ}` with `γ ≤ -0.09736` (`l2w_twelve_le`);
* yates: `Σ_a C(2M,a)·ball ≤ cutoff·#ch·2^W/2^M` (`l2w_yates_sum`), `#ch ≤ cutoff·(4^M)^ψ`.
The exponents are `3+b(γ-1)+φ(1+γ)` (`l2w_root_gap`) and `3-3b/2+φ/2+(b+φ)ψ`, both below
the read slot `3-b+(b+φ)·reads`; the polylog costs `n^{10⁻¹⁵·8}`. Off the regular set the
clock `g` is the same count with `shiftsL·shiftsR` replaced by `pairC·(log₂n+1)²`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- `12^{M+k}/16^k ≤ (4^M)^γ` once `k ≥ (c-1)M`. -/
theorem l2w_twelve_le {M k : ℕ} (hk : (9107/1000 : ℝ)*M ≤ k) :
    (12 : ℝ)^(M+k)/(16 : ℝ)^k ≤
      ((4 : ℝ)^M)^(Real.logb 4 12+(9107/1000 : ℝ)*Real.logb 4 (3/4)) := by
  have e1 : (12 : ℝ)^(M+k)/(16 : ℝ)^k = 12^M*(3/4 : ℝ)^(k : ℝ) := by
    rw [Real.rpow_natCast, div_eq_iff (by first | pos_lite | positivity), pow_add, mul_assoc, ← mul_pow]
    norm_num
  have e2 : ((4 : ℝ)^M)^(Real.logb 4 12+(9107/1000 : ℝ)*Real.logb 4 (3/4)) =
      12^M*(3/4 : ℝ)^((9107/1000 : ℝ)*M) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_add, Real.rpow_add (by norm_num)]
    congr 1
    · rw [mul_comm, Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]
    · rw [show (M : ℝ)*((9107/1000)*Real.logb 4 (3/4)) = Real.logb 4 (3/4)*((9107/1000)*M) by ring,
        Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk) (by first | pos_lite | positivity)

/-- The startup inventory summed over the channel sizes: `Σ_a C(2M,a)·ball·2^M ≤ cutoff·#ch·2^W`. -/
theorem l2w_yates_sum : ∃ M₀ : ℕ, ∀ M, M₀ ≤ M →
    ((∑ a ∈ Finset.range (selectorLowFullFoldCutoff M),
      (2*M).choose a*binaryBallVolume ((36*M+24)/25)
        ((M-a)/2*((36*M+24)/25)/(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)) : ℕ) : ℝ)*2^M ≤
      (selectorLowFullFoldCutoff M : ℝ)*((lowChannelCount M : ℝ)*2^((36*M+24)/25)) := by
  obtain ⟨M₀, h⟩ := frontierL2P_levelStartup_done
  refine ⟨M₀, fun M hM => ?_⟩
  have hsq : ((4 : ℝ)^M)^(1/2 : ℝ) = 2^M := by
    rw [show (4 : ℝ)^M = ((2 : ℝ)^M)^(2 : ℕ) by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by first | pos_lite | positivity)]
    norm_num
  push_cast
  rw [Finset.sum_mul]
  calc _ ≤ ∑ a ∈ Finset.range (selectorLowFullFoldCutoff M),
        (lowChannelCount M : ℝ)*2^((36*M+24)/25) := by
        apply Finset.sum_le_sum
        intro a ha
        have ha' := Finset.mem_range.mp ha
        have hc := selectorLowFullFoldCutoff_le M
        have hb := h M hM a ha' ((M-a)/2) (by omega)
        rw [hsq] at hb
        set B := (binaryBallVolume ((36*M+24)/25)
          ((M-a)/2*((36*M+24)/25)/(⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M)) : ℝ)
        have hB1 : (1 : ℝ) ≤ B := by
          simp only [B]; exact_mod_cast binaryBallVolume_pos _ _
        have hBB : B ≤ B^(11/10 : ℝ) := by
          simpa using Real.rpow_le_rpow_of_exponent_le hB1 (show (1 : ℝ) ≤ 11/10 by norm_num)
        calc ((2*M).choose a : ℝ)*B*2^M = ((2*M).choose a : ℝ)*(2^M*B) := by ring
          _ ≤ ((2*M).choose a : ℝ)*(2^M*B^(11/10 : ℝ)) := by gcongr
          _ ≤ _ := hb
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

set_option maxHeartbeats 4000000 in
/-- The regular case: `l2wBankWork ≤ K·(h2Env+1)` for `n ≥ N`. -/
theorem l2w_bank_regular (pairC : ℕ) : ∃ K N : ℕ, ∀ (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp),
    PlanGood x hp plan pairC → h2Regular N (foldedScratchOracleTask.pars x) →
    l2wBankWork x hp plan ≤ K*(h2Env (foldedScratchOracleTask.pars x)+1) := by
  obtain ⟨M₀, hY⟩ := l2w_yates_sum
  let ψ := binomialEntropy 1 (8024864471460624/10^17 : ℝ)
  let b := fullFoldWitnessBlockExponent
  let γ := Real.logb 4 12+(9107/1000 : ℝ)*Real.logb 4 (3/4)
  let ε₁ : ℝ := 1/10^15
  let A : ℝ := 2*(2/ε₁+1)
  let C1 : ℝ := 10^6*((pairC : ℝ)+1)
  let K : ℝ := 4*C1*A^8
  have hb0 : 0 < b := by simp only [b]; unfold fullFoldWitnessBlockExponent; norm_num
  have hψ0 : 0 ≤ ψ := lowEntropy_nonneg
  have hψh : ψ ≤ 1/2 := by
    have h := savedFullFoldLowEntropy_upper
    have h3 : ((8024864471460624/10^17 : ℚ) : ℝ) = (8024864471460624/10^17 : ℝ) := by norm_num
    rw [h3] at h
    simp only [ψ]; linarith
  have hγ := l2w_gamma_le
  have hε₁ : 0 < ε₁ := by norm_num [ε₁]
  have hA : 1 ≤ A := by simp only [A]; have : 0 ≤ 2/ε₁ := by positivity
                        linarith
  have hC1 : 0 ≤ C1 := by positivity
  have hK : 0 ≤ K := by positivity
  have hEv1 : ∀ᶠ n : ℕ in atTop, ((2 : ℝ)*4^1000)^12 ≤ (n : ℝ)^(88/10^14 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  have hEv2 : ∀ᶠ n : ℕ in atTop, (4 : ℝ)^M₀ ≤ (n : ℝ)^b :=
    ((tendsto_rpow_atTop hb0).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hEv1.and (hEv2.and (eventually_ge_atTop 2)))
  refine ⟨⌈K⌉₊, N₀, fun x hp plan hG hReg => ?_⟩
  obtain ⟨hN, hs, hp2, hpb⟩ := hReg
  change N₀ ≤ x.n at hN
  change x.s = fullFoldWitnessBlock x.n at hs
  change 2 ≤ x.p at hp2
  change (x.p : ℝ) ≤ (x.n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) at hpb
  obtain ⟨hReserve0, hM0n, hn2⟩ := hN₀ x.n hN
  set n := x.n with hndef
  set sv := x.s with hsdef
  set pv := x.p with hpdef
  have hn1 : 1 ≤ n := by omega
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn1R : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  obtain ⟨hsLo,hsHi,hs1,hsn⟩ := fullFoldWitnessBlock_bounds hn1
  rw [← hs] at hsLo hsHi hs1 hsn
  have hp0 : (0 : ℝ) < pv := by exact_mod_cast (show 0 < pv by omega)
  set φ := Real.logb n pv with hφdef
  have hφ0 : 0 ≤ φ := Real.logb_nonneg hn1R (by exact_mod_cast (show 1 ≤ pv by omega))
  have hpφ : (pv : ℝ) = (n : ℝ)^φ := (Real.rpow_logb hn0 hn1R.ne' hp0).symm
  have hφb : φ ≤ b+1/10^14 := (Real.logb_le_iff_le_rpow hn1R hp0).mpr hpb
  -- geometry
  set M := mid x hp with hMdef
  set k := outer x hp with hkdef
  set W := l2Win x hp with hWdef
  set ℓ := Nat.log 2 n with hℓ
  set L := ℓ+M+1 with hLdef
  have hMc : M = Nat.clog 4 (sv*pv) := rfl
  have hsp : 1 ≤ sv*pv := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hM4 : 4^M ≤ 4*(sv*pv) := hMc ▸ four_pow_clog_le _ hsp
  have hM4' : sv*pv ≤ 4^M := hMc ▸ Nat.le_pow_clog (by norm_num) _
  have hspR : (n : ℝ)^(b+φ) ≤ (4 : ℝ)^M := by
    have h1 : ((sv*pv : ℕ) : ℝ) ≤ ((4^M : ℕ) : ℝ) := by exact_mod_cast hM4'
    push_cast at h1
    calc (n : ℝ)^(b+φ) = (n : ℝ)^b*(n : ℝ)^φ := Real.rpow_add hn0 _ _
      _ ≤ (sv : ℝ)*pv := by rw [← hpφ]; gcongr
      _ ≤ _ := h1
  have hMl : M ≤ ℓ+1 := by
    have h1 : n < 2^(ℓ+1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have hpn : pv ≤ n := by
      have h1 : (pv : ℝ) ≤ n := hpb.trans (by
        calc (n : ℝ)^(fullFoldWitnessBlockExponent+1/10^14) ≤ (n : ℝ)^(1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hnR (by unfold fullFoldWitnessBlockExponent; norm_num)
          _ = n := Real.rpow_one _)
      exact_mod_cast h1
    have h2 : n*n < 4^(ℓ+1) := by
      calc n*n < 2^(ℓ+1)*2^(ℓ+1) := Nat.mul_lt_mul'' h1 h1
        _ = 4^(ℓ+1) := by rw [← mul_pow]; norm_num
    have h3 : 4^M < 4^(ℓ+2) := by
      calc 4^M ≤ 4*(sv*pv) := hM4
        _ ≤ 4*(n*n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hsn hpn)
        _ < 4*4^(ℓ+1) := by omega
        _ = 4^(ℓ+2) := by ring
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp h3
    omega
  have hMM₀ : M₀ ≤ M := by
    have h1 : (4 : ℝ)^M₀ ≤ (4 : ℝ)^M := by
      have h2 : ((sv*pv : ℕ) : ℝ) ≤ ((4^M : ℕ) : ℝ) := by exact_mod_cast hM4'
      push_cast at h2
      have h3 : (sv : ℝ) ≤ (sv : ℝ)*pv := le_mul_of_one_le_right (by first | pos_lite | positivity)
        (by exact_mod_cast (show 1 ≤ pv by omega))
      linarith
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 4)).mp h1
  have hkceil := outer_le M
  have hkc : k = ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊-M := rfl
  have hkle : k ≤ 10*M+1 := by omega
  have hk : (9107/1000 : ℝ)*M ≤ k := by
    have h1 : (10107/1000 : ℝ)*M ≤ ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ := Nat.le_ceil _
    have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have h2 : M ≤ ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ := by
      have : (M : ℝ) ≤ ⌈(10107/1000 : ℝ)*(M : ℝ)⌉₊ := by linarith
      exact_mod_cast this
    rw [hkc, Nat.cast_sub h2]
    linarith
  -- the band fit `width ≤ n·side`
  have hfit : selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k) ≤ n*oracleUnitSide pv := by
    have hA1 : (1 : ℝ) ≤ (n : ℝ)^(1/10^14 : ℝ) := Real.one_le_rpow hnR (by norm_num)
    have hUp : (pv : ℝ) ≤ (n : ℝ)^(1/10^14 : ℝ)*(n : ℝ)^fullFoldWitnessBlockExponent := by
      rw [← Real.rpow_add hn0]; simpa [add_comm] using hpb
    have hRes : (2*(4 : ℝ)^1000*(n : ℝ)^(1/10^14 : ℝ))^savedFullFoldBandRate ≤
        (n : ℝ)^(1/10^12 : ℝ) := by
      have hbase : (1 : ℝ) ≤ 2*(4 : ℝ)^1000*(n : ℝ)^(1/10^14 : ℝ) := by
        have : (1 : ℝ) ≤ 2*(4 : ℝ)^1000 :=
          one_le_two.trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))
        exact one_le_mul_of_one_le_of_one_le this hA1
      have hT : savedFullFoldBandRate ≤ 12 := savedFullFoldBandRate_upper.le.trans (by norm_num)
      calc _ ≤ (2*(4 : ℝ)^1000*(n : ℝ)^(1/10^14 : ℝ))^(12 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hbase hT
        _ = (2*(4 : ℝ)^1000*(n : ℝ)^(1/10^14 : ℝ))^(12 : ℕ) := by
            rw [← Real.rpow_natCast]; norm_num
        _ = ((2 : ℝ)*4^1000)^12*((n : ℝ)^(1/10^14 : ℝ))^(12 : ℕ) := by rw [mul_pow]
        _ = ((2 : ℝ)*4^1000)^12*(n : ℝ)^(12/10^14 : ℝ) := by
            rw [← Real.rpow_natCast ((n : ℝ)^(1/10^14 : ℝ)) 12, ← Real.rpow_mul hn0.le]; norm_num
        _ ≤ (n : ℝ)^(88/10^14 : ℝ)*(n : ℝ)^(12/10^14 : ℝ) := by gcongr
        _ = _ := by rw [← Real.rpow_add hn0]; norm_num
    exact selectorPhysicalBands_witnessFit_rounded (index := 0) hp (by omega) hn1 hs
      fullFoldWitnessBlockExponent _ hb0.le le_rfl hA1 hUp hRes _
  -- names of the count
  obtain ⟨good, hgood⟩ : ∃ v : ℕ, v = (selectorPhysicalGoodCatalog M k).card := ⟨_, rfl⟩
  obtain ⟨side, hside⟩ : ∃ v : ℕ, v = oracleUnitSide pv := ⟨_, rfl⟩
  obtain ⟨bands, hbands⟩ : ∃ v : ℕ, v = n*side/selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k)+1 := ⟨_, rfl⟩
  obtain ⟨slabs, hslabs⟩ : ∃ v : ℕ, v = (n+sv-1)/sv := ⟨_, rfl⟩
  obtain ⟨sh, hsh⟩ : ∃ v : ℕ, v = plan.shiftsL.length*plan.shiftsR.length := ⟨_, rfl⟩
  obtain ⟨cut, hcut⟩ : ∃ v : ℕ, v = selectorLowFullFoldCutoff M := ⟨_, rfl⟩
  obtain ⟨chan, hchan⟩ : ∃ v : ℕ, v = lowChannelCount M := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ v : ℕ, v = 4^(2*k)/2^W := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ v : ℕ, v = ∑ a ∈ Finset.range cut, (2*M).choose a*binaryBallVolume W ((M-a)/2*W/k) := ⟨_, rfl⟩
  have hform : l2wBankWork x hp plan = (bands*good)^2*slabs*(2*(M+k)+1)*sh*2*
      (12^(M+k)*(2*(M+k)+1)+k*2*(D+1)*S*cut*(2*k+1)) := by
    simp only [l2wBankWork, runs, hbands, hgood, hslabs, hsh, hcut, hD, hS, hside, hMdef, hkdef, hWdef,
      hndef, hsdef, hpdef]
    ring
  have hwidth : selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k) = good*4^k := by
    rw [hgood]; rfl
  have hsq := (oracleUnitSide_bounds hp).2.2.2
  rw [← hside] at hsq hfit
  have hX : bands*good*4^k ≤ 2*(n*side) := by
    have h1 : n*side/(good*4^k)*(good*4^k) ≤ n*side := Nat.div_mul_le_self _ _
    rw [hwidth] at hfit
    have e : bands*good*4^k = n*side/(good*4^k)*(good*4^k)+good*4^k := by
      rw [hbands, hwidth]; ring
    omega
  have e16 : (16 : ℝ)^k = ((4 : ℝ)^k)^2 := by rw [← pow_mul, pow_mul']; norm_num
  have hX2 : (((bands*good : ℕ) : ℝ))^2*(16 : ℝ)^k ≤ 16*((n : ℝ)^2*pv) := by
    have h1 : ((bands*good : ℕ) : ℝ)*(4 : ℝ)^k ≤ 2*((n : ℝ)*side) := by exact_mod_cast hX
    have h2 : ((side*side : ℕ) : ℝ) ≤ 4*(pv : ℝ) := by exact_mod_cast hsq.le
    push_cast at h2
    have h0 : (0 : ℝ) ≤ ((bands*good : ℕ) : ℝ)*(4 : ℝ)^k :=
      mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
    rw [e16]
    calc (((bands*good : ℕ) : ℝ))^2*((4 : ℝ)^k)^2 = (((bands*good : ℕ) : ℝ)*(4 : ℝ)^k)^2 := by ring
      _ ≤ (2*((n : ℝ)*side))^2 := pow_le_pow_left₀ h0 h1 2
      _ = 4*(n : ℝ)^2*((side : ℝ)*side) := by ring
      _ ≤ 4*(n : ℝ)^2*(4*pv) := by gcongr
      _ = _ := by ring
  -- root
  have hroot : (((bands*good : ℕ) : ℝ))^2*(12 : ℝ)^(M+k) ≤ 16*((n : ℝ)^2*pv)*((4 : ℝ)^M)^γ := by
    calc (((bands*good : ℕ) : ℝ))^2*(12 : ℝ)^(M+k) =
          ((((bands*good : ℕ) : ℝ))^2*(16 : ℝ)^k)*((12 : ℝ)^(M+k)/(16 : ℝ)^k) := by
          field_simp
      _ ≤ _ := mul_le_mul hX2 (l2w_twelve_le hk) (by first | pos_lite | positivity) (by first | pos_lite | positivity)
  -- yates
  have hWc : W = (36*M+24)/25 := rfl
  have hW4 : W ≤ 4*k := by
    have : 9*M ≤ k := by
      have h : ((9*M : ℕ) : ℝ) ≤ k := by push_cast; linarith only [hk, (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      exact_mod_cast h
    omega
  have hDle : (D : ℝ)+1 ≤ 2*(16 : ℝ)^k/2^W := by
    have h1 : (D : ℝ) ≤ ((4^(2*k) : ℕ) : ℝ)/((2^W : ℕ) : ℝ) := by rw [hD]; exact Nat.cast_div_le
    have h2 : (2 : ℝ)^W ≤ (16 : ℝ)^k := by
      calc (2 : ℝ)^W ≤ (2 : ℝ)^(4*k) := pow_le_pow_right₀ (by norm_num) hW4
        _ = (16 : ℝ)^k := by rw [pow_mul]; norm_num
    have h3 : (1 : ℝ) ≤ (16 : ℝ)^k/2^W := (one_le_div (by first | pos_lite | positivity)).mpr h2
    push_cast at h1
    rw [show (4 : ℝ)^(2*k) = 16^k by rw [pow_mul]; norm_num] at h1
    rw [mul_div_assoc]
    linarith
  have hsq2 : ((4 : ℝ)^M)^(1/2 : ℝ) = 2^M := by
    rw [show (4 : ℝ)^M = ((2 : ℝ)^M)^(2 : ℕ) by rw [← pow_mul, mul_comm, pow_mul]; norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by first | pos_lite | positivity)]
    norm_num
  have hchanR : (chan : ℝ) ≤ cut*(((4 : ℝ)^M)^(ψ-1/2)*2^M) := by
    have h := lowChannelCount_le M
    have e : ((2 : ℝ)^(2*M))^ψ = ((4 : ℝ)^M)^(ψ-1/2)*2^M := by
      rw [show (2 : ℝ)^(2*M) = 4^M by rw [pow_mul]; norm_num, ← hsq2,
        ← Real.rpow_add (by first | pos_lite | positivity)]
      congr 1; ring
    rw [e] at h; rw [hchan, hcut]; exact h
  have hSb : (S : ℝ) ≤ (cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)*2^W := by
    have h := hY M hMM₀
    have h' : (S : ℝ)*2^M ≤ cut*((chan : ℝ)*2^W) := by rw [hS, hchan, hcut]; exact h
    have h2 : (S : ℝ)*2^M ≤ ((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)*2^W)*2^M := by
      calc (S : ℝ)*2^M ≤ cut*((chan : ℝ)*2^W) := h'
        _ ≤ cut*((cut*(((4 : ℝ)^M)^(ψ-1/2)*2^M))*2^W) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h2 (by first | pos_lite | positivity)
  have hyates : (((bands*good : ℕ) : ℝ))^2*(((D : ℝ)+1)*S) ≤ 32*((n : ℝ)^2*pv)*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := by
    calc (((bands*good : ℕ) : ℝ))^2*(((D : ℝ)+1)*S) ≤
          (((bands*good : ℕ) : ℝ))^2*((2*(16 : ℝ)^k/2^W)*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)*2^W)) := by gcongr
      _ = 2*((((bands*good : ℕ) : ℝ))^2*(16 : ℝ)^k)*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := by
          have h2W : (2 : ℝ)^W ≠ 0 := by positivity
          have e : (2*(16 : ℝ)^k/2^W)*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)*2^W) =
              2*(16 : ℝ)^k*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := by
            rw [div_mul_eq_mul_div, div_eq_iff h2W]; ring
          rw [e]; ring
      _ ≤ 2*(16*((n : ℝ)^2*pv))*((cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := by gcongr
      _ = _ := by ring
  -- polylog factors
  have hcutL : cut ≤ L := by rw [hcut]; have := selectorLowFullFoldCutoff_le M; omega
  have hshL : sh ≤ pairC*L^2 := by
    have h : sh ≤ pairC*(ℓ+1)^2 := hsh ▸ hG.2.2.1
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have hrunsL : 2*(M+k)+1 ≤ 27*L := by omega
  have hk2L : 2*k+1 ≤ 27*L := by omega
  have hkL : k ≤ 10*L := by omega
  have hL1 : 1 ≤ L := by omega
  have hLr1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hrunsR : ((2*(M+k)+1 : ℕ) : ℝ) ≤ 27*(L : ℝ) := by exact_mod_cast hrunsL
  have hk2R : ((2*k+1 : ℕ) : ℝ) ≤ 27*(L : ℝ) := by exact_mod_cast hk2L
  have hkR : (k : ℝ) ≤ 10*(L : ℝ) := by exact_mod_cast hkL
  have hcutR : (cut : ℝ) ≤ (L : ℝ) := by exact_mod_cast hcutL
  have hshR : (sh : ℝ) ≤ (pairC : ℝ)*(L : ℝ)^2 := by exact_mod_cast hshL
  have hwR : (l2wBankWork x hp plan : ℝ) =
      (slabs : ℝ)*((2*(M+k)+1 : ℕ) : ℝ)*(sh : ℝ)*2*(((2*(M+k)+1 : ℕ) : ℝ)*
        ((((bands*good : ℕ) : ℝ))^2*(12 : ℝ)^(M+k))) +
      (slabs : ℝ)*((2*(M+k)+1 : ℕ) : ℝ)*(sh : ℝ)*2*((k : ℝ)*2*(cut : ℝ)*((2*k+1 : ℕ) : ℝ))*
        ((((bands*good : ℕ) : ℝ))^2*(((D : ℝ)+1)*S)) := by
    rw [hform]; push_cast; ring
  have hcut2 : (cut : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2) ≤ (L : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2) := by gcongr
  have hL48 : (L : ℝ)^4 ≤ (L : ℝ)^8 := pow_le_pow_right₀ hLr1 (by norm_num)
  have hpc : (pairC : ℝ) ≤ (pairC : ℝ)+1 := by linarith
  have hP : (l2wBankWork x hp plan : ℝ) ≤
      (slabs : ℝ)*((n : ℝ)^2*pv)*((pairC : ℝ)+1)*
        (10^6*(L : ℝ)^8*((4 : ℝ)^M)^γ+10^6*(L : ℝ)^8*((4 : ℝ)^M)^(ψ-1/2)) := by
    clear_value n sv M k W ℓ L ψ b γ
    rw [hwR]
    have hyL : (((bands*good : ℕ) : ℝ))^2*(((D : ℝ)+1)*S) ≤
        32*((n : ℝ)^2*pv)*((L : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2)) := hyates.trans (by gcongr)
    calc _ ≤ (slabs : ℝ)*(27*(L : ℝ))*((pairC : ℝ)*(L : ℝ)^2)*2*((27*(L : ℝ))*
          (16*((n : ℝ)^2*pv)*((4 : ℝ)^M)^γ)) +
        (slabs : ℝ)*(27*(L : ℝ))*((pairC : ℝ)*(L : ℝ)^2)*2*((10*(L : ℝ))*2*(L : ℝ)*(27*(L : ℝ)))*
          (32*((n : ℝ)^2*pv)*((L : ℝ)^2*((4 : ℝ)^M)^(ψ-1/2))) :=
          add_le_add (mul_le_mul (by gcongr) (mul_le_mul hrunsR hroot (by first | pos_lite | positivity) (by first | pos_lite | positivity))
            (by first | pos_lite | positivity) (by first | pos_lite | positivity))
            (mul_le_mul (by gcongr) hyL (by first | pos_lite | positivity) (by first | pos_lite | positivity))
      _ = (slabs : ℝ)*((n : ℝ)^2*pv)*(pairC : ℝ)*
          (23328*(L : ℝ)^4*((4 : ℝ)^M)^γ+933120*(L : ℝ)^8*((4 : ℝ)^M)^(ψ-1/2)) := by ring
      _ ≤ _ := by
          gcongr
          · norm_num
          · norm_num
  -- the powers of `n`
  have hslabs : (slabs : ℝ) ≤ 2*(n : ℝ)^(1-b) := by
    have h1 : (slabs : ℝ) ≤ ((n+sv-1 : ℕ) : ℝ)/(sv : ℝ) := hslabs ▸ Nat.cast_div_le
    have h2 : ((n+sv-1 : ℕ) : ℝ) ≤ 2*(n : ℝ) := by
      have : n+sv-1 ≤ 2*n := by omega
      exact_mod_cast this
    have hs0 : (0 : ℝ) < (n : ℝ)^b := by positivity
    calc (slabs : ℝ) ≤ 2*(n : ℝ)/(sv : ℝ) := h1.trans (by gcongr)
      _ ≤ 2*(n : ℝ)/(n : ℝ)^b := by gcongr
      _ = 2*(n : ℝ)^(1-b) := by rw [Real.rpow_sub hn0, Real.rpow_one]; ring
  have hLn : (L : ℝ) ≤ A*(n : ℝ)^ε₁ := by
    have h := natLog_succ_le_rpow hn1 hε₁
    have h2 : (L : ℝ) ≤ 2*(((ℓ : ℕ) : ℝ)+1) := by
      have : L ≤ 2*(ℓ+1) := by omega
      exact_mod_cast this
    calc _ ≤ 2*(((ℓ : ℕ) : ℝ)+1) := h2
      _ ≤ 2*((2/ε₁+1)*(n : ℝ)^ε₁) := by gcongr
      _ = _ := by ring
  have hbφ : 0 < (n : ℝ)^(b+φ) := by positivity
  have hG1n : ((4 : ℝ)^M)^γ ≤ (n : ℝ)^((b+φ)*γ) := by
    rw [Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow_of_nonpos hbφ hspR (by simp only [γ]; linarith)
  have hG2n : ((4 : ℝ)^M)^(ψ-1/2) ≤ (n : ℝ)^((b+φ)*(ψ-1/2)) := by
    rw [Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow_of_nonpos hbφ hspR (by linarith)
  have hsplit : ∀ e : ℝ, ((n : ℝ)^ε₁)^8*(2*(n : ℝ)^(1-b))*((n : ℝ)^2*(n : ℝ)^φ)*(n : ℝ)^e =
      2*(n : ℝ)^(8*ε₁+(1-b)+2+φ+e) := by
    intro e
    rw [← Real.rpow_natCast ((n : ℝ)^ε₁) 8, ← Real.rpow_mul hn0.le, ← Real.rpow_natCast (n : ℝ) 2]
    rw [Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_add hn0]
    push_cast
    rw [mul_comm ε₁ 8]
    ring
  set R := savedHighSparsePerTrialReadExponent φ+h2EnvSlack with hR
  have hreads : (40305471/10^8 : ℝ) ≤ savedHighSparseReadBudget := by
    norm_num [savedHighSparseReadBudget, PriceTreeReplay.replayBudgets, savedBudgetDecrease]
  have hInc := savedHighSparseIncidenceExponent_le_read φ savedHighSparseReadBudget (1/10^13) hφ0
    le_rfl le_rfl
  simp only [savedHighSparseIncidenceExponent] at hInc
  have hE1 : 8*ε₁+(1-b)+2+φ+(b+φ)*γ ≤ R := by
    have h := l2w_root_gap hγ hreads hφ0 hφb
    simp only [hR, b, γ, ε₁, h2EnvSlack] at h hInc ⊢
    linarith
  have hE2 : 8*ε₁+(1-b)+2+φ+(b+φ)*(ψ-1/2) ≤ R := by
    have hψr : ψ ≤ savedHighSparseReadBudget := lowEntropy_le_readBudget
    have hm := mul_le_mul_of_nonneg_left hψr (show 0 ≤ b+φ by linarith)
    simp only [hR, b, ψ, ε₁, h2EnvSlack] at hm hInc hφb ⊢
    linarith
  have hReal : (l2wBankWork x hp plan : ℝ) ≤ K*(n : ℝ)^R := by
    clear_value n sv M k W ℓ L ψ b γ
    have hnR' : ∀ e, e ≤ R → (n : ℝ)^e ≤ (n : ℝ)^R := fun e he =>
      Real.rpow_le_rpow_of_exponent_le hnR he
    calc (l2wBankWork x hp plan : ℝ) ≤ (slabs : ℝ)*((n : ℝ)^2*pv)*((pairC : ℝ)+1)*
          (10^6*(L : ℝ)^8*((4 : ℝ)^M)^γ+10^6*(L : ℝ)^8*((4 : ℝ)^M)^(ψ-1/2)) := hP
      _ = 10^6*((pairC : ℝ)+1)*((L : ℝ)^8*(slabs : ℝ)*((n : ℝ)^2*pv)*
          (((4 : ℝ)^M)^γ+((4 : ℝ)^M)^(ψ-1/2))) := by ring
      _ ≤ 10^6*((pairC : ℝ)+1)*((A*(n : ℝ)^ε₁)^8*(2*(n : ℝ)^(1-b))*((n : ℝ)^2*(n : ℝ)^φ)*
          ((n : ℝ)^((b+φ)*γ)+(n : ℝ)^((b+φ)*(ψ-1/2)))) := by
          rw [← hpφ]; gcongr
      _ = 10^6*((pairC : ℝ)+1)*A^8*(((n : ℝ)^ε₁)^8*(2*(n : ℝ)^(1-b))*((n : ℝ)^2*(n : ℝ)^φ)*
          (n : ℝ)^((b+φ)*γ)+((n : ℝ)^ε₁)^8*(2*(n : ℝ)^(1-b))*((n : ℝ)^2*(n : ℝ)^φ)*
          (n : ℝ)^((b+φ)*(ψ-1/2))) := by ring
      _ = 10^6*((pairC : ℝ)+1)*A^8*(2*(n : ℝ)^(8*ε₁+(1-b)+2+φ+(b+φ)*γ)+
          2*(n : ℝ)^(8*ε₁+(1-b)+2+φ+(b+φ)*(ψ-1/2))) := by rw [hsplit, hsplit]
      _ ≤ 10^6*((pairC : ℝ)+1)*A^8*(2*(n : ℝ)^R+2*(n : ℝ)^R) := by
          gcongr
      _ = K*(n : ℝ)^R := by simp only [K, C1]; ring
  have hph : h2Phase (foldedScratchOracleTask.pars x) = φ := rfl
  have hEnv : (n : ℝ)^R ≤ (h2Env (foldedScratchOracleTask.pars x) : ℝ) := by
    refine le_trans ?_ (h2Env_ceil_le _)
    refine le_trans ?_ (Nat.le_ceil _)
    rw [hph]
    have : (0 : ℝ) ≤ (n : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack) := by
      positivity
    change (n : ℝ)^R ≤ (n : ℝ)^(savedHighProductPerTrialStartupExponent φ+h2EnvSlack)+(n : ℝ)^R
    linarith
  have hfin : (l2wBankWork x hp plan : ℝ) ≤
      (⌈K⌉₊ : ℝ)*((h2Env (foldedScratchOracleTask.pars x) : ℝ)+1) := by
    have h1 := hReal.trans (mul_le_mul_of_nonneg_left hEnv hK)
    have h2 : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
    have h0 : (0 : ℝ) ≤ (h2Env (foldedScratchOracleTask.pars x) : ℝ) := by positivity
    calc _ ≤ K*(h2Env (foldedScratchOracleTask.pars x) : ℝ) := h1
      _ ≤ (⌈K⌉₊ : ℝ)*(h2Env (foldedScratchOracleTask.pars x) : ℝ) := by gcongr
      _ ≤ _ := by gcongr; linarith
  exact_mod_cast hfin

/-- The count with the shift product as a parameter. -/
def l2wBankF (n sv pv sh : ℕ) : ℕ :=
  let M := Nat.clog 4 (sv*pv)
  let k := ⌈(10107/1000 : ℝ)*((M : ℕ) : ℝ)⌉₊-M
  let W := (36*M+24)/25
  let good := (selectorPhysicalGoodCatalog M k).card
  let bands := n*oracleUnitSide pv/selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k)+1
  let cells := bands^2*((n+sv-1)/sv)*(2*(M+k)+1)*sh*2*good^2
  let root := 12^(M+k)*(2*(M+k)+1)
  let yates := k*2*(4^(2*k)/2^W+1)*
    (∑ a ∈ Finset.range (selectorLowFullFoldCutoff M),
      (2*M).choose a*binaryBallVolume W ((M-a)/2*W/k))*selectorLowFullFoldCutoff M*(2*k+1)
  cells*(root+yates)

/-- The off-regular clock: the count at the largest shift product `pairC·(log₂n+1)²`. -/
def l2wBankBound (pairC : ℕ) (pars : List ℕ) : ℕ :=
  l2wBankF (parN pars) (parS pars) (parP pars) (pairC*(Nat.log 2 (parN pars)+1)^2)

theorem l2wBankWork_eq (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) :
    l2wBankWork x hp plan = l2wBankF x.n x.s x.p (plan.shiftsL.length*plan.shiftsR.length) := rfl

theorem l2wBankF_mono {n sv pv sh sh' : ℕ} (h : sh ≤ sh') : l2wBankF n sv pv sh ≤ l2wBankF n sv pv sh' := by
  simp only [l2wBankF]
  gcongr

theorem l2wBankWork_le_bound {pairC : ℕ} (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp)
    (hG : PlanGood x hp plan pairC) :
    l2wBankWork x hp plan ≤ l2wBankBound pairC (foldedScratchOracleTask.pars x) := by
  rw [l2wBankWork_eq]
  exact l2wBankF_mono hG.2.2.1

theorem frontierL2W_bankFits_done : stub_pi% @frontierL2W_bankFits.stmt := by
  intro pairC
  obtain ⟨K, N, hK⟩ := l2w_bank_regular pairC
  refine ⟨K, N, l2wBankBound pairC, fun x _ hp plan hG => ?_⟩
  unfold h2Clock
  split_ifs with hR
  · simpa using hK x hp plan hG hR
  · exact (l2wBankWork_le_bound x hp plan hG).trans (Nat.le_add_left _ _)

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer: `frontierL2W_panelFits` (sub-split)

Per group `g` of a good plan `D`, write `R_g`, `C_g` for its rows and columns, `I = l2wInner g`,
`d = l2wDepth g`, `ι = a.inner^d < a.inner·I`, `ρ = a.rows^d ≥ ι^{11/10}` and `κ = a.cols^d`.
The grid conjunct of `L2WPlanGood` and exact cover make the jobs of `g` a product of
`rc ≤ R/ρ+1` row chunks and `cc ≤ C/κ+1` column chunks. When `C_g ≥ κ` (`l2w_cols_wide`):

  `Σ_{j ∈ g} l2wPanelWork ≤ rc·cc·(ρι+ικ)+cc·R+rc·C ≤ 8·a.inner·(R·C+C·I)`.

Summed over the groups this gives `8·a.inner·(entries+Σ_g C_g·I_g)` (`l2w_grid_le`). Then
* `entries ≤ k·l2Packed` (exact cover, `l2w_entries_le`), which fits like `l2Width_main`;
* `Σ_g C_g·I_g ≤ l2wStartupCount 1` (`l2w_inventory`: groups are classes × keys × starts ×
  axes, and `#keys·2^W ≤ 4^{2k}`). This is the Yates line of `l2wBankWork`
  (`l2w_startupCount_le_bank`), so it fits by `frontierL2W_bankFits_done`.

Off the regular set, the crude bound `l2w_panel_crude` (every job is at most
`(a.rows·a.inner·a.cols)^W` and there are at most `entries` jobs) is a function of `pars`.

| part | content | size |
|---|---|---|
| `l2w_entries_le` | `Σ_j |rows_j|·|cols_j| ≤ k·l2Packed` (slots ↔ (request, start)) | S/M |
| `l2w_panel_crude` | `Σ_j l2wPanelWork ≤ E·(2·Q^W+2E)` | S/M |
| `l2w_grid_le` | the grid bound above | M |
| `l2w_cols_wide` | `a.cols^{d_g} ≤ C_g` for `n ≥ N` (`C_g ≥ slabs ≥ n^{1-b}/2`, `κ ≤ (a.inner·2^W)^{11} ≤ n^{0.71}`) | M |
| `l2w_inventory` | `Σ_g C_g·I_g^e ≤ l2wStartupCount e` | M/L |
| `l2w_startupCount_le_bank` | `l2wStartupCount 1 ≤ l2wBankWork` | S |
| `l2w_entriesFits` | `k·l2Packed` fits (`l2Width_main` with one more log) | M |
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open Classical

noncomputable section

section Groups

variable {M k : ℕ}

/-- The groups of a plan. -/
def l2wGroupsOf (D : List (L2WJob M k)) : Finset (L2WGroup M k) := (D.map (·.grp)).toFinset

/-- The rows of group `g` in `D`. -/
def l2wGroupRows (D : List (L2WJob M k)) (g : L2WGroup M k) : Finset ℕ :=
  ((D.filter (·.grp = g)).flatMap (·.rows)).toFinset

/-- The columns of group `g` in `D`. -/
def l2wGroupCols (D : List (L2WJob M k)) (g : L2WGroup M k) : Finset (ℕ × ℕ × ℕ) :=
  ((D.filter (·.grp = g)).flatMap (·.cols)).toFinset

/-- The entries of a plan. -/
def l2wEntries (D : List (L2WJob M k)) : ℕ := (D.map fun J => J.rows.length*J.cols.length).sum

end Groups

/-- The startup count with ball exponent `e` (reals): classes × keys × starts × axes × sides ×
runs × slabs × copies × degrees × window volume. -/
def l2wStartupCount (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) (e : ℝ) : ℝ :=
  let M := mid x hp
  let k := outer x hp
  let W := l2Win x hp
  let good := (selectorPhysicalGoodCatalog M k).card
  let bands := x.n*oracleUnitSide x.p/selectorPhysicalBandWidth (selectorPhysicalGoodCatalog M k)+1
  ((bands*good : ℕ) : ℝ)^2*(((4^(2*k)/2^W : ℕ) : ℝ)+1)*((x.n+x.s-1)/x.s : ℕ)*(runs x hp : ℕ)*
    (4*k : ℕ)*((plan.shiftsL.length*plan.shiftsR.length : ℕ) : ℝ)*(selectorLowFullFoldCutoff M : ℕ)*
    ∑ a ∈ Finset.range (selectorLowFullFoldCutoff M),
      ((2*M).choose a : ℝ)*(binaryBallVolume W ((M-a)/2*W/k) : ℝ)^e

section Parts

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
  {D : List (L2WJob (mid x hp) (outer x hp))}

set_option linter.unusedVariables false in
/-- (S/M) Exact cover: the slots biject with (request, start) pairs, and requests are the
ragged cells. -/
def l2w_entries_le.stmt (h : L2WPlanGood x hp hn source plan hW D) (_ :
    l2wEntries D ≤ outer x hp*l2Packed x hp plan) :
    Prop := True

set_option linter.unusedVariables false in
/-- (S/M) The crude bound: at most `entries` jobs, each at most `2·Q^W+2·entries`. -/
def l2w_panel_crude.stmt (h : L2WPlanGood x hp hn source plan hW D) (_ :
    (D.map l2wPanelWork).sum ≤ l2wEntries D*
      (2*(l2wAction.rows*l2wAction.inner*l2wAction.cols)^(l2Win x hp+1)+2*l2wEntries D)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M) The grid bound, given wide groups. -/
def l2w_grid_le.stmt (h : L2WPlanGood x hp hn source plan hW D)
    (hWide : ∀ g ∈ l2wGroupsOf D, l2wAction.cols^(l2wDepth x hp hW g) ≤ (l2wGroupCols D g).card) (_ :
    (D.map l2wPanelWork).sum ≤ 8*l2wAction.inner*(l2wEntries D+
      ∑ g ∈ l2wGroupsOf D, (l2wGroupCols D g).card*l2wInner x hp hW g)) :
    Prop := True

set_option linter.unusedVariables false in
/-- (M/L) The group inventory: groups are determined by (class, key, start, axis, side, run,
rem), the columns of a group by (slab, copy of its rem, degree), and `#keys·2^W ≤ 4^{2k}`. The
levels satisfy `a+2·rem ≤ M` (more-used axis). -/
def l2w_inventory.stmt (h : L2WPlanGood x hp hn source plan hW D) (e : ℝ) (he : 0 ≤ e) (_ :
    ∑ g ∈ l2wGroupsOf D, ((l2wGroupCols D g).card : ℝ)*(l2wInner x hp hW g : ℝ)^e ≤
      l2wStartupCount x hp plan e) :
    Prop := True

end Parts

set_option linter.unusedVariables false in
/-- (M) Groups are wide for large `n`: every group has all `⌈n/s⌉` slabs among its columns,
and `a.cols^d ≤ (a.inner·2^W)^{11} ≤ n^{0.71}`. -/
def l2w_cols_wide.stmt (_ : ∃ N : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source : ℕ → ℤ) (plan : Plan x hp) [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (D : List (L2WJob (mid x hp) (outer x hp))), h2Regular N (foldedScratchOracleTask.pars x) →
    L2WPlanGood x hp hn source plan hW D →
    ∀ g ∈ l2wGroupsOf D, l2wAction.cols^(l2wDepth x hp hW g) ≤ (l2wGroupCols D g).card) :
    Prop := True

/-- (S) The startup count with `e = 1` is the Yates line of the bank count. -/
theorem l2w_startupCount_le_bank (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) :
    l2wStartupCount x hp plan 1 ≤ (l2wBankWork x hp plan : ℝ) := by
  have key : ∀ (B G D sl r k sh c S root : ℝ), 0 ≤ B → 0 ≤ G → 0 ≤ D → 0 ≤ sl → 0 ≤ r → 0 ≤ k →
      0 ≤ sh → 0 ≤ c → 0 ≤ S → 0 ≤ root →
      (B*G)^2*(D+1)*sl*r*(4*k)*sh*c*S ≤ B^2*sl*r*sh*2*G^2*(root+k*2*(D+1)*S*c*(2*k+1)) := by
    intro B G D sl r k sh c S root hB hG hD hsl hr hk hsh hc hS hroot
    have h1 : (B*G)^2*(D+1)*sl*r*(4*k)*sh*c*S = B^2*sl*r*sh*2*G^2*(k*2*(D+1)*S*c) := by ring
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have ha : 0 ≤ k*2*(D+1)*S*c := by positivity
    nlinarith [mul_nonneg ha hk]
  simp only [l2wStartupCount, l2wBankWork, runs, Real.rpow_one]
  push_cast
  exact key _ _ _ _ _ _ _ _ _ _ (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)

set_option linter.unusedVariables false in
/-- (M) `k·l2Packed` fits: `l2Width_main` with one more logarithm. -/
def l2w_entriesFits.stmt (pairC : ℕ) (_ : ∃ (K N : ℕ) (g : List ℕ → ℕ), ∀ (x : OracleInst) [NeZero x.p]
    (hp : 0 < x.p) (plan : Plan x hp), PlanGood x hp plan pairC →
    outer x hp*l2Packed x hp plan ≤ h2Clock K N g (foldedScratchOracleTask.pars x)) :
    Prop := True

/-- The off-regular clock: the crude bound at `entries ≤ k·l2WidthMax`. -/
def l2wPanelCrude (pairC : ℕ) (pars : List ℕ) : ℕ :=
  let Mp := h2Mid pars
  let kp := ⌈(10107/1000 : ℝ)*((Mp : ℕ) : ℝ)⌉₊-Mp
  let Ep := kp*l2WidthMax pairC pars
  Ep*(2*(l2wAction.rows*l2wAction.inner*l2wAction.cols)^((36*Mp+24)/25+1)+2*Ep)


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, B2: the cells part `L2WBCells`

`9·|D|+Σ l2wbSize ≤ polyBound` for good plans, from
* `l2w_entries_le` and `l2w_panel_crude`, with `|D| ≤ entries` and
  `l2wbSize ≤ l2wPanelWork`;
* `l2wb_sizePoly_done`: `k·l2Packed` and `Q^{W+1}` are polynomial.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem l2wb_polyBound_mul (s k : ℕ) (pars : List ℕ) :
    polyBound s k pars*polyBound s k pars = polyBound (2*s) (2*k) pars := by
  unfold polyBound; ring

theorem l2wb_len_le_entries {M k : ℕ} (D : List (L2WJob M k))
    (h : ∀ J ∈ D, 0 < J.rows.length ∧ 0 < J.cols.length) : D.length ≤ l2wEntries D := by
  induction D with
  | nil => simp
  | cons J D ih =>
    have h1 := h J (by simp)
    have h2 := ih fun J' hJ' => h J' (by simp [hJ'])
    have h3 : 1 ≤ J.rows.length*J.cols.length := Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (by omega) (by omega))
    simp only [l2wEntries,List.map_cons,List.sum_cons,List.length_cons] at h2 ⊢
    omega

theorem l2wb_size_le_work {M k : ℕ} (D : List (L2WJob M k)) :
    (D.map l2wbSize).sum ≤ (D.map l2wPanelWork).sum := by
  induction D with
  | nil => simp
  | cons J D ih =>
    simp only [List.map_cons,List.sum_cons]
    have : l2wbSize J ≤ l2wPanelWork J := by unfold l2wbSize l2wPanelWork; omega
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
# L2 writer, panel fit (1/4): shape facts, `l2w_entries_le`, `l2w_panel_crude`

* the action shape `(2^{11t}, 2^{10t}, 2^{110t})` gives `ι ≤ ρ`, `ρ ≤ κ`, `ρ·ι ≤ κ` at every depth;
* `1 ≤ inner(g) ≤ 2^W`, `a.inner^d ≤ a.inner·inner(g)` and `d ≤ W+1`;
* exact cover injects the slots into `(ragged slot, start)` pairs (`l2w_entries_le_done`);
* every job has a slot and costs at most `2·Q^{W+1}+2·entries` (`l2w_panel_crude_done`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open Classical

noncomputable section

/-! ## The action shape -/

theorem l2wp_shape : ∃ t : ℕ, 0 < t ∧ l2wAction.rows = 2^(11*t) ∧ l2wAction.inner = 2^(10*t) ∧
    l2wAction.cols = 2^(110*t) := by
  obtain ⟨t,ht,h1,h2,h3,-⟩ := l2wAction_spec
  exact ⟨t,ht,by rw [h1,← pow_mul],by rw [h2,← pow_mul],by rw [h3,← pow_mul]⟩

theorem l2wp_inner_two : 2 ≤ l2wAction.inner := by
  obtain ⟨t,ht,-,h,-⟩ := l2wp_shape
  rw [h]
  calc 2 = 2^1 := by norm_num
    _ ≤ 2^(10*t) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem l2wp_inner_le_rows (d : ℕ) : l2wAction.inner^d ≤ l2wAction.rows^d := by
  obtain ⟨t,-,h1,h2,-⟩ := l2wp_shape
  rw [h1,h2]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (by omega)) _

theorem l2wp_rows_le_cols (d : ℕ) : l2wAction.rows^d ≤ l2wAction.cols^d := by
  obtain ⟨t,-,h1,-,h3⟩ := l2wp_shape
  rw [h1,h3]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (by omega)) _


theorem l2wp_cols_pos (d : ℕ) : 1 ≤ l2wAction.cols^d := by
  obtain ⟨t,-,-,-,h3⟩ := l2wp_shape
  rw [h3]; exact Nat.one_le_pow _ _ (by positivity)

theorem l2wp_rows_pos (d : ℕ) : 1 ≤ l2wAction.rows^d := by
  obtain ⟨t,-,h1,-,-⟩ := l2wp_shape
  rw [h1]; exact Nat.one_le_pow _ _ (by positivity)

/-! ## Inner dimension and depth -/

set_option linter.unusedSectionVars false

section Depth

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} [NeZero (outer x hp)]
  {hW : l2Win x hp ≤ outer x hp}

theorem l2wp_inner_eq (g : L2WGroup (mid x hp) (outer x hp)) :
    l2wInner x hp hW g = ∑ j ∈ Finset.range (l2wCapOf x hp g.rem+1), (l2Win x hp).choose j := by
  unfold l2wInner
  exact Fin.sum_univ_eq_sum_range (fun j => (l2Win x hp).choose j) _

theorem l2wp_inner_pos (g : L2WGroup (mid x hp) (outer x hp)) : 1 ≤ l2wInner x hp hW g := by
  rw [l2wp_inner_eq]
  calc 1 = (l2Win x hp).choose 0 := by simp
    _ ≤ _ := Finset.single_le_sum (f := fun j => (l2Win x hp).choose j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.succ_pos _))

theorem l2wp_inner_le (g : L2WGroup (mid x hp) (outer x hp)) :
    l2wInner x hp hW g ≤ 2^(l2Win x hp) := by
  rw [l2wp_inner_eq,← binaryBallVolume_eq_sum_choose]
  calc binaryBallVolume (l2Win x hp) (l2wCapOf x hp g.rem)
      ≤ (Finset.univ : Finset (Fin (l2Win x hp) → ZMod 2)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = 2^(l2Win x hp) := by simp

/-- `a.inner^d ≤ a.inner·inner(g)` (both for the minimal power and for its `max 1`). -/
theorem l2wp_innerPow_le (g : L2WGroup (mid x hp) (outer x hp)) :
    l2wAction.inner^(l2wDepth x hp hW g) ≤ l2wAction.inner*l2wInner x hp hW g := by
  have hb := l2wp_inner_two
  have hI := l2wp_inner_pos (hW := hW) g
  have hc : l2wAction.inner^(Nat.clog l2wAction.inner (l2wInner x hp hW g)) ≤
      l2wAction.inner*l2wInner x hp hW g := by
    rcases Nat.lt_or_ge 1 (l2wInner x hp hW g) with h1|h1
    · have h := Nat.pow_pred_clog_lt_self (by omega : 1 < l2wAction.inner) h1
      have hpos : 0 < Nat.clog l2wAction.inner (l2wInner x hp hW g) :=
        Nat.clog_pos (by omega) h1
      obtain ⟨c,hc⟩ : ∃ c, Nat.clog l2wAction.inner (l2wInner x hp hW g) = c+1 :=
        ⟨_,(Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hc] at h ⊢
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ h.le
    · have : Nat.clog l2wAction.inner (l2wInner x hp hW g) = 0 := Nat.clog_of_right_le_one h1 _
      rw [this, pow_zero]
      nlinarith
  unfold l2wDepth
  rcases Nat.le_total 1 (Nat.clog l2wAction.inner (l2wInner x hp hW g)) with h|h
  · rw [max_eq_right h]; exact hc
  · rw [max_eq_left h, pow_one]; nlinarith

theorem l2wp_depth_le (g : L2WGroup (mid x hp) (outer x hp)) :
    l2wDepth x hp hW g ≤ l2Win x hp+1 := by
  have hc : Nat.clog l2wAction.inner (l2wInner x hp hW g) ≤ l2Win x hp := by
    apply Nat.clog_le_of_le_pow
    calc l2wInner x hp hW g ≤ 2^(l2Win x hp) := l2wp_inner_le g
      _ ≤ _ := Nat.pow_le_pow_left l2wp_inner_two _
  unfold l2wDepth
  omega

end Depth

/-! ## Plans as sums over jobs -/

theorem l2wp_sum_map {α : Type*} (D : List α) (f : α → ℕ) :
    (D.map f).sum = ∑ j : Fin D.length, f D[j] := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

section Parts

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
  {D : List (L2WJob (mid x hp) (outer x hp))}

theorem l2wp_entries_eq (D : List (L2WJob (mid x hp) (outer x hp))) :
    l2wEntries D = Fintype.card (L2WSlot x hp D) := by
  unfold l2wEntries L2WSlot
  rw [l2wp_sum_map, Fintype.card_sigma]
  simp

/-- The ragged target of a request lies below `l2Packed`. -/
theorem l2wp_target_lt (ρ : L2Req x hp plan) :
    selectorLowRaggedTarget (l2Active x hp plan) ρ.1.1 ρ.1.2.1 ρ.1.2.2 < l2Packed x hp plan :=
  (selectorLowRaggedTarget_lt_end _ _ _ ρ.2.2).trans_le
    (selectorLowRaggedPrefix_mono _ (Nat.succ_le_of_lt ρ.2.1))

theorem l2wp_entries_le (h : L2WPlanGood x hp hn source plan hW D) :
    l2wEntries D ≤ outer x hp*l2Packed x hp plan := by
  obtain ⟨hCov,hJunk,-,-⟩ := h
  rw [l2wp_entries_eq]
  choose ρ s hρ using hJunk
  let f : L2WSlot x hp D → Fin (l2Packed x hp plan) × Fin (outer x hp) := fun e =>
    (⟨_,l2wp_target_lt (ρ e)⟩,s e)
  have hf : Function.Injective f := by
    intro e e' hee
    simp only [f,Prod.mk.injEq,Fin.mk.injEq] at hee
    obtain ⟨h1,h2⟩ := hee
    obtain ⟨hi,hs,hd⟩ := selectorLowRaggedTarget_inj _ (ρ e).2.2 (ρ e').2.2 h1
    have hρρ : ρ e = ρ e' := Subtype.ext (Prod.ext hi (Prod.ext hs hd))
    obtain ⟨-,he1,he2,he3⟩ := hρ e
    obtain ⟨-,he1',he2',he3'⟩ := hρ e'
    obtain ⟨u,-,hu⟩ := hCov (ρ e) (s e)
    have a := hu e ⟨he1,he2,he3⟩
    have b := hu e' ⟨by rw [hρρ,h2]; exact he1',by rw [hρρ]; exact he2',by rw [hρρ]; exact he3'⟩
    rw [a,b]
  have := Fintype.card_le_of_injective f hf
  simpa [Fintype.card_prod,Fintype.card_fin,mul_comm] using this

theorem l2w_entries_le_done : stub_pi% @l2w_entries_le.stmt := by
  intro x _ hp hn source plan _ hW D h
  exact l2wp_entries_le h

/-- Every job has a slot. -/
theorem l2wp_job_entries (h : L2WPlanGood x hp hn source plan hW D) (j : Fin D.length) :
    1 ≤ D[j].rows.length*D[j].cols.length := by
  obtain ⟨-,-,hS,-⟩ := h
  obtain ⟨-,h1,-,h2,-⟩ := hS j
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

theorem l2wp_job_le_entries (j : Fin D.length) :
    D[j].rows.length*D[j].cols.length ≤ l2wEntries D := by
  unfold l2wEntries
  rw [l2wp_sum_map]
  exact Finset.single_le_sum (f := fun j : Fin D.length => D[j].rows.length*D[j].cols.length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

theorem l2wp_panel_crude (h : L2WPlanGood x hp hn source plan hW D) :
    (D.map l2wPanelWork).sum ≤ l2wEntries D*
      (2*(l2wAction.rows*l2wAction.inner*l2wAction.cols)^(l2Win x hp+1)+2*l2wEntries D) := by
  set Q := l2wAction.rows*l2wAction.inner*l2wAction.cols
  set E := l2wEntries D
  have hQ1 : 1 ≤ Q := by
    have := l2wp_rows_pos 1; have := l2wp_cols_pos 1; have := l2wp_inner_two
    simp only [pow_one] at *
    exact Nat.one_le_iff_ne_zero.mpr (by simp only [Q]; positivity)
  have hRI : l2wAction.rows*l2wAction.inner ≤ Q := Nat.le_mul_of_pos_right _ (by
    have := l2wp_cols_pos 1; simp only [pow_one] at this; omega)
  have hIC : l2wAction.inner*l2wAction.cols ≤ Q := by
    have := l2wp_rows_pos 1; simp only [pow_one] at this
    simp only [Q, mul_assoc]; exact Nat.le_mul_of_pos_left _ this
  have hjob : ∀ j : Fin D.length, l2wPanelWork D[j] ≤
      D[j].rows.length*D[j].cols.length*(2*Q^(l2Win x hp+1)+2*E) := by
    intro j
    have hd : D[j].depth ≤ l2Win x hp+1 := by
      rw [(h.2.2.1 j).1]; exact l2wp_depth_le _
    have h1 := l2wp_job_entries h j
    have h2 := l2wp_job_le_entries (D := D) j
    have hr : D[j].rows.length ≤ E := by
      calc D[j].rows.length ≤ D[j].rows.length*D[j].cols.length :=
            Nat.le_mul_of_pos_right _ (by rcases Nat.eq_zero_or_pos D[j].cols.length with h0|h0
                                          · rw [h0] at h1; simp at h1
                                          · exact h0)
        _ ≤ E := h2
    have hc : D[j].cols.length ≤ E := by
      calc D[j].cols.length ≤ D[j].rows.length*D[j].cols.length :=
            Nat.le_mul_of_pos_left _ (by rcases Nat.eq_zero_or_pos D[j].rows.length with h0|h0
                                         · rw [h0] at h1; simp at h1
                                         · exact h0)
        _ ≤ E := h2
    have hp1 : (l2wAction.rows*l2wAction.inner)^D[j].depth ≤ Q^(l2Win x hp+1) :=
      (Nat.pow_le_pow_left hRI _).trans (Nat.pow_le_pow_right hQ1 hd)
    have hp2 : (l2wAction.inner*l2wAction.cols)^D[j].depth ≤ Q^(l2Win x hp+1) :=
      (Nat.pow_le_pow_left hIC _).trans (Nat.pow_le_pow_right hQ1 hd)
    unfold l2wPanelWork
    calc _ ≤ 2*Q^(l2Win x hp+1)+2*E := by omega
      _ = 1*(2*Q^(l2Win x hp+1)+2*E) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ h1
  rw [l2wp_sum_map]
  calc _ ≤ ∑ j : Fin D.length, D[j].rows.length*D[j].cols.length*(2*Q^(l2Win x hp+1)+2*E) :=
        Finset.sum_le_sum fun j _ => hjob j
    _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        unfold E l2wEntries
        rw [l2wp_sum_map]

theorem l2w_panel_crude_done : stub_pi% @l2w_panel_crude.stmt := by
  intro x _ hp hn source plan _ hW D h
  exact l2wp_panel_crude h

end Parts

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, panel fit (2/4): the grid of a group and `l2w_grid_le`

* requests can be assembled from a slab, a pair, a run, a copy rank, a side and a degree
  (`l2wp_mk`); with slab invariance (`l2wGroupOf_congr`) this makes the groups rectangles:
  every row of a group meets every column of it in a slot (`l2wp_product`), and every group has
  all `⌈n/s⌉` slabs among its columns (`l2wp_slabs_le_cols`);
* a slot is determined by its group, row and column (`l2wp_slot_unique`), so row lists are
  `nodup`, and the jobs with a partial column chunk have disjoint rows;
* per group: `Σ work ≤ 4·entries + 2κ·R + 2ι·C + 2ικ ≤ 8·a.inner·(entries+C·I)`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam
open Classical

noncomputable section

set_option linter.unusedSectionVars false

/-! ## Assembling requests -/

section Req

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2wp_q_eq (ρ : L2Req x hp plan) : ρ.q = ρ.1.1/l2Copies x hp plan/runs x hp := by
  simp only [L2Req.q,L2Req.endpoint,finProdFinEquiv_symm_apply,Fin.coe_divNat]

theorem l2wp_run_eq (ρ : L2Req x hp plan) : ρ.run = ρ.1.1/l2Copies x hp plan%runs x hp := by
  simp only [L2Req.run,L2Req.endpoint,finProdFinEquiv_symm_apply,Fin.coe_modNat]

theorem l2wp_q_lt (ρ : L2Req x hp plan) : ρ.q < (x.n+x.s-1)/x.s*(x.n*x.n) :=
  ((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).1.isLt

theorem l2wp_run_lt (ρ : L2Req x hp plan) : ρ.run < runs x hp :=
  ((finProdFinEquiv (m := x.len) (n := runs x hp)).symm ρ.endpoint).2.isLt

theorem l2wp_pair_eq (ρ : L2Req x hp plan) : ρ.pair = ρ.q%(x.n*x.n) := rfl

theorem l2wp_col_eq (ρ : L2Req x hp plan) :
    ρ.col = (ρ.q/(x.n*x.n),ρ.1.1%l2Copies x hp plan,ρ.1.2.2) := rfl

theorem l2wp_active_mod (j : ℕ) : l2Active x hp plan j = l2Active x hp plan (j%l2Copies x hp plan) := by
  simp only [l2Active,Nat.mod_mod]

/-- A request from its coordinates. -/
theorem l2wp_mk (sl pr ru cr : ℕ) (sd : Bool) (dg : ℕ) (hsl : sl < (x.n+x.s-1)/x.s)
    (hpr : pr < x.n*x.n) (hru : ru < runs x hp) (hcr : cr < l2Copies x hp plan)
    (hdg : dg < l2Active x hp plan cr) :
    ∃ ρ : L2Req x hp plan, ρ.q = sl*(x.n*x.n)+pr ∧ ρ.run = ru ∧
      ρ.1.1%l2Copies x hp plan = cr ∧ ρ.1.2.1 = sd ∧ ρ.1.2.2 = dg := by
  set cp := l2Copies x hp plan
  set R := runs x hp
  set N2 := x.n*x.n
  set X := (sl*N2+pr)*R+ru
  have hcp : 0 < cp := by omega
  have hdiv : (X*cp+cr)/cp = X := by
    rw [add_comm,Nat.add_mul_div_right _ _ hcp,Nat.div_eq_of_lt hcr,zero_add]
  have hmod : (X*cp+cr)%cp = cr := by
    rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hcr]
  have hR : 0 < R := Nat.succ_pos _
  have hXd : X/R = sl*N2+pr := by
    simp only [X]; rw [add_comm,Nat.add_mul_div_right _ _ hR,Nat.div_eq_of_lt hru,zero_add]
  have hXm : X%R = ru := by
    simp only [X]; rw [add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hru]
  have hXlt : X < x.len*R := by
    have h1 : sl*N2+pr+1 ≤ x.len := by
      change sl*N2+pr+1 ≤ (x.n+x.s-1)/x.s*N2
      have : (sl+1)*N2 ≤ (x.n+x.s-1)/x.s*N2 := Nat.mul_le_mul_right _ hsl
      rw [Nat.add_mul,one_mul] at this
      linarith
    have : (sl*N2+pr+1)*R ≤ x.len*R := Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul,one_mul] at this
    simp only [X]; linarith
  have hj : X*cp+cr < l2Jobs x hp plan := by
    change X*cp+cr < x.len*R*cp
    have : (X+1)*cp ≤ x.len*R*cp := Nat.mul_le_mul_right _ hXlt
    rw [Nat.add_mul,one_mul] at this
    linarith
  have hd : dg < l2Active x hp plan (X*cp+cr) := by
    rw [l2wp_active_mod,hmod]; exact hdg
  have key : ∀ ρ : L2Req x hp plan, ρ.1 = (X*cp+cr,sd,dg) →
      ρ.q = sl*(x.n*x.n)+pr ∧ ρ.run = ru ∧ ρ.1.1%l2Copies x hp plan = cr ∧ ρ.1.2.1 = sd ∧
        ρ.1.2.2 = dg := by
    intro ρ hρ
    rw [l2wp_q_eq,l2wp_run_eq,hρ]
    exact ⟨by rw [hdiv,hXd],by rw [hdiv,hXm],hmod,rfl,rfl⟩
  exact ⟨⟨(X*cp+cr,sd,dg),hj,hd⟩,key _ rfl⟩

variable [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)

/-- The group congruence with the opposite axis and the remaining budget in place of the copy. -/
theorem l2wp_groupOf_congr {ρ ρ' : L2Req x hp plan} (h : ρ.q%(x.n*x.n) = ρ'.q%(x.n*x.n))
    (hr : ρ.run = ρ'.run) (hs : ρ.1.2.1 = ρ'.1.2.1) (ho : l2Opp x hp plan ρ = l2Opp x hp plan ρ')
    (hm : l2Rem x hp plan ρ = l2Rem x hp plan ρ') (s : Fin (outer x hp)) :
    l2wGroupOf x hp hn source plan hW ρ s = l2wGroupOf x hp hn source plan hW ρ' s := by
  have hg := l2wGeom_congr (hn := hn) (source := source) h
  have hl := l2Labels_congr (hn := hn) (source := source) h hs
  have hi : l2Inside x hp plan hW ρ s = l2Inside x hp plan hW ρ' s := by
    funext i; simp only [l2Inside,ho]
  simp only [l2wGroupOf,hg,hs,ho,hm,hl]
  have hk : ∀ (P Q : Fin (outer x hp) ⊕ Fin (outer x hp) → Prop) [DecidablePred P] [DecidablePred Q],
      P = Q → lowWindowMixedGroupAnchor P (lowWindowMixedGroupKey P (l2Labels x hp hn source plan ρ')) =
        lowWindowMixedGroupAnchor Q (lowWindowMixedGroupKey Q (l2Labels x hp hn source plan ρ')) := by
    intro P Q _ _ hPQ
    subst hPQ
    congr
  rw [hk _ _ hi]
  congr 1

theorem l2wp_N2_pos (h : 0 < x.n) : 0 < x.n*x.n := Nat.mul_pos h h

/-- Rows and columns of two requests of one group combine to a request of that group. -/
theorem l2wp_mix {ρ1 ρ2 : L2Req x hp plan} {s : Fin (outer x hp)}
    (h : l2wGroupOf x hp hn source plan hW ρ1 s = l2wGroupOf x hp hn source plan hW ρ2 s) :
    ∃ ρ3 : L2Req x hp plan, l2wGroupOf x hp hn source plan hW ρ3 s =
      l2wGroupOf x hp hn source plan hW ρ1 s ∧ ρ3.pair = ρ1.pair ∧ ρ3.col = ρ2.col := by
  have hN := l2wp_N2_pos hn
  have hsl : ρ2.q/(x.n*x.n) < (x.n+x.s-1)/x.s := (Nat.div_lt_iff_lt_mul hN).2 (l2wp_q_lt ρ2)
  obtain ⟨ρ3,hq,hr,hc,hs,hd⟩ := l2wp_mk (plan := plan) (ρ2.q/(x.n*x.n)) (ρ1.q%(x.n*x.n)) ρ1.run
    (ρ2.1.1%l2Copies x hp plan) ρ2.1.2.1 ρ2.1.2.2 hsl (Nat.mod_lt _ hN) (l2wp_run_lt ρ1)
    ρ2.mod_lt (by rw [← l2wp_active_mod]; exact ρ2.2.2)
  have hs12 : ρ1.1.2.1 = ρ2.1.2.1 := congrArg L2WGroup.side h
  have ho12 : l2Opp x hp plan ρ1 = l2Opp x hp plan ρ2 := congrArg L2WGroup.opp h
  have hm12 : l2Rem x hp plan ρ1 = l2Rem x hp plan ρ2 := congrArg L2WGroup.rem h
  have hq3 : ρ3.q%(x.n*x.n) = ρ1.q%(x.n*x.n) := by
    rw [hq,add_comm,Nat.add_mul_mod_self_right,Nat.mod_mod]
  refine ⟨ρ3,?_,?_,?_⟩
  · apply l2wp_groupOf_congr hW hq3 hr (hs.trans hs12.symm)
    · rw [l2Opp_congr hs hc,ho12]
    · rw [l2Rem_congr hs hc,hm12]
  · rw [l2wp_pair_eq,l2wp_pair_eq,hq3]
  · rw [l2wp_col_eq,l2wp_col_eq,hq,hc,hd,add_comm,Nat.add_mul_div_right _ _ hN,
      Nat.div_eq_of_lt (Nat.mod_lt _ hN),zero_add]

/-- Every slab: the request of another slab, same group. -/
theorem l2wp_slab (ρ : L2Req x hp plan) (s : Fin (outer x hp)) {sl : ℕ} (hsl : sl < (x.n+x.s-1)/x.s) :
    ∃ ρ' : L2Req x hp plan, l2wGroupOf x hp hn source plan hW ρ' s =
      l2wGroupOf x hp hn source plan hW ρ s ∧ ρ'.col = (sl,ρ.col.2) := by
  have hN := l2wp_N2_pos hn
  obtain ⟨ρ3,hq,hr,hc,hs,hd⟩ := l2wp_mk (plan := plan) sl (ρ.q%(x.n*x.n)) ρ.run
    (ρ.1.1%l2Copies x hp plan) ρ.1.2.1 ρ.1.2.2 hsl (Nat.mod_lt _ hN) (l2wp_run_lt ρ)
    ρ.mod_lt (by rw [← l2wp_active_mod]; exact ρ.2.2)
  have hq3 : ρ3.q%(x.n*x.n) = ρ.q%(x.n*x.n) := by
    rw [hq,add_comm,Nat.add_mul_mod_self_right,Nat.mod_mod]
  refine ⟨ρ3,l2wGroupOf_congr hW hq3 hr hs hc s,?_⟩
  rw [l2wp_col_eq,l2wp_col_eq,hq,hc,hd,add_comm,Nat.add_mul_div_right _ _ hN,
    Nat.div_eq_of_lt (Nat.mod_lt _ hN),zero_add]

end Req

/-! ## Slots of a good plan -/

section Slots

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp} [NeZero (outer x hp)] {hW : l2Win x hp ≤ outer x hp}
  {D : List (L2WJob (mid x hp) (outer x hp))}

/-- A slot is determined by its group, row and column. -/
theorem l2wp_slot_unique (h : L2WPlanGood x hp hn source plan hW D) (e e' : L2WSlot x hp D)
    (hg : D[e.1].grp = D[e'.1].grp) (hr : D[e.1].rows[e.2.1] = D[e'.1].rows[e'.2.1])
    (hc : D[e.1].cols[e.2.2] = D[e'.1].cols[e'.2.2]) : e = e' := by
  obtain ⟨ρ,s,-,h1,h2,h3⟩ := h.2.1 e
  obtain ⟨u,-,hu⟩ := h.1 ρ s
  rw [hu e ⟨h1,h2,h3⟩,hu e' ⟨hg.symm.trans h1,hr.symm.trans h2,hc.symm.trans h3⟩]

theorem l2wp_same_job (h : L2WPlanGood x hp hn source plan hW D) (i j : Fin D.length)
    (hg : D[i].grp = D[j].grp) (hr : D[i].rows = D[j].rows) (hc : D[i].cols = D[j].cols) : i = j := by
  have hri := (h.2.2.1 i).2.1
  have hci := (h.2.2.1 i).2.2.2.1
  have hrj := (h.2.2.1 j).2.1
  have hcj := (h.2.2.1 j).2.2.2.1
  have := l2wp_slot_unique h ⟨i,⟨0,hri⟩,⟨0,hci⟩⟩ ⟨j,⟨0,hrj⟩,⟨0,hcj⟩⟩ hg
    (List.getElem_of_eq hr _) (List.getElem_of_eq hc _)
  exact congrArg Sigma.fst this

theorem l2wp_rows_nodup (h : L2WPlanGood x hp hn source plan hW D) (j : Fin D.length) :
    D[j].rows.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro a a' haa
  have hcj := (h.2.2.1 j).2.2.2.1
  have := l2wp_slot_unique h ⟨j,a,⟨0,hcj⟩⟩ ⟨j,a',⟨0,hcj⟩⟩ rfl haa rfl
  simp only [Sigma.mk.inj_iff,heq_eq_eq,Prod.mk.injEq,true_and] at this
  exact this.1

theorem l2wp_cols_nodup (h : L2WPlanGood x hp hn source plan hW D) (j : Fin D.length) :
    D[j].cols.Nodup := by
  rw [List.nodup_iff_injective_get]
  intro b b' hbb
  have hrj := (h.2.2.1 j).2.1
  have := l2wp_slot_unique h ⟨j,⟨0,hrj⟩,b⟩ ⟨j,⟨0,hrj⟩,b'⟩ rfl rfl hbb
  simp only [Sigma.mk.inj_iff,heq_eq_eq,Prod.mk.injEq,true_and] at this
  exact this

theorem l2wp_mem_rows {g : L2WGroup (mid x hp) (outer x hp)} {r : ℕ} :
    r ∈ l2wGroupRows D g ↔ ∃ j : Fin D.length, D[j].grp = g ∧ r ∈ D[j].rows := by
  simp only [l2wGroupRows,List.mem_toFinset,List.mem_flatMap,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨J,⟨hJ,hg⟩,hr⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hJ
    exact ⟨⟨i,hi⟩,hg,hr⟩
  · rintro ⟨j,hg,hr⟩
    exact ⟨D[j],⟨List.getElem_mem _,hg⟩,hr⟩

theorem l2wp_mem_cols {g : L2WGroup (mid x hp) (outer x hp)} {c : ℕ × ℕ × ℕ} :
    c ∈ l2wGroupCols D g ↔ ∃ j : Fin D.length, D[j].grp = g ∧ c ∈ D[j].cols := by
  simp only [l2wGroupCols,List.mem_toFinset,List.mem_flatMap,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨J,⟨hJ,hg⟩,hc⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hJ
    exact ⟨⟨i,hi⟩,hg,hc⟩
  · rintro ⟨j,hg,hc⟩
    exact ⟨D[j],⟨List.getElem_mem _,hg⟩,hc⟩

theorem l2wp_mem_groups {g : L2WGroup (mid x hp) (outer x hp)} :
    g ∈ l2wGroupsOf D ↔ ∃ j : Fin D.length, D[j].grp = g := by
  simp only [l2wGroupsOf,List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨J,hJ,hg⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hJ
    exact ⟨⟨i,hi⟩,hg⟩
  · rintro ⟨j,hg⟩
    exact ⟨D[j],List.getElem_mem _,hg⟩

/-- (product) Every row of a group meets every column of it in a slot. -/
theorem l2wp_product (h : L2WPlanGood x hp hn source plan hW D) {g : L2WGroup (mid x hp) (outer x hp)}
    {r : ℕ} {c : ℕ × ℕ × ℕ} (hr : r ∈ l2wGroupRows D g) (hc : c ∈ l2wGroupCols D g) :
    ∃ e : L2WSlot x hp D, D[e.1].grp = g ∧ D[e.1].rows[e.2.1] = r ∧ D[e.1].cols[e.2.2] = c := by
  obtain ⟨i,hgi,hri⟩ := l2wp_mem_rows.mp hr
  obtain ⟨j,hgj,hcj⟩ := l2wp_mem_cols.mp hc
  obtain ⟨a,ha,rfl⟩ := List.mem_iff_getElem.mp hri
  obtain ⟨b,hb,rfl⟩ := List.mem_iff_getElem.mp hcj
  obtain ⟨ρ1,s1,-,g1,r1,-⟩ := h.2.1 ⟨i,⟨a,ha⟩,⟨0,(h.2.2.1 i).2.2.2.1⟩⟩
  obtain ⟨ρ2,s2,-,g2,-,c2⟩ := h.2.1 ⟨j,⟨0,(h.2.2.1 j).2.1⟩,⟨b,hb⟩⟩
  have h12 := g1.symm.trans (hgi.trans (hgj.symm.trans g2))
  have hs : s1 = s2 := Fin.ext (congrArg L2WGroup.start h12)
  subst hs
  obtain ⟨ρ3,g3,p3,c3⟩ := l2wp_mix hW h12
  obtain ⟨e,⟨ge,re,ce⟩,-⟩ := h.1 ρ3 s1
  exact ⟨e,ge.trans (g3.trans (g1.symm.trans hgi)),re.trans (p3.trans r1.symm),
    ce.trans (c3.trans c2.symm)⟩

/-- Every group has all slabs among its columns. -/
theorem l2wp_slabs_le_cols (h : L2WPlanGood x hp hn source plan hW D)
    {g : L2WGroup (mid x hp) (outer x hp)} (hg : g ∈ l2wGroupsOf D) :
    (x.n+x.s-1)/x.s ≤ (l2wGroupCols D g).card := by
  obtain ⟨j,hgj⟩ := l2wp_mem_groups.mp hg
  obtain ⟨ρ,s,-,g1,-,-⟩ := h.2.1 ⟨j,⟨0,(h.2.2.1 j).2.1⟩,⟨0,(h.2.2.1 j).2.2.2.1⟩⟩
  calc (x.n+x.s-1)/x.s = ((Finset.range ((x.n+x.s-1)/x.s)).image fun sl => (sl,ρ.col.2)).card := by
        rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1),Finset.card_range]
    _ ≤ _ := Finset.card_le_card (by
        intro c hc
        obtain ⟨sl,hsl,rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨ρ',g',c'⟩ := l2wp_slab hW ρ s (Finset.mem_range.mp hsl)
        obtain ⟨e',⟨ge,-,ce⟩,-⟩ := h.1 ρ' s
        refine l2wp_mem_cols.mpr ⟨e'.1,ge.trans (g'.trans (g1.symm.trans hgj)),?_⟩
        rw [← c',← ce]
        exact List.getElem_mem _)

/-! ## The grid bound -/

/-- Pairwise disjoint row lists of a group fill at most its rows. -/
theorem l2wp_rows_sum_le (h : L2WPlanGood x hp hn source plan hW D) (g : L2WGroup (mid x hp) (outer x hp))
    (P : Finset (Fin D.length)) (hP : ∀ j ∈ P, D[j].grp = g)
    (hdis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → D[i].rows.Disjoint D[j].rows) :
    ∑ j ∈ P, D[j].rows.length ≤ (l2wGroupRows D g).card := by
  calc ∑ j ∈ P, D[j].rows.length = ∑ j ∈ P, D[j].rows.toFinset.card :=
        Finset.sum_congr rfl fun j _ => (List.toFinset_card_of_nodup (l2wp_rows_nodup h j)).symm
    _ = (P.biUnion fun j => D[j].rows.toFinset).card := by
        rw [Finset.card_biUnion]
        intro i hi j hj hij
        rw [Function.onFun,Finset.disjoint_left]
        intro r hr1 hr2
        exact hdis i hi j hj hij (List.mem_toFinset.mp hr1) (List.mem_toFinset.mp hr2)
    _ ≤ _ := by
        apply Finset.card_le_card
        intro r hr
        obtain ⟨j,hj,hr⟩ := Finset.mem_biUnion.mp hr
        exact l2wp_mem_rows.mpr ⟨j,hP j hj,List.mem_toFinset.mp hr⟩

theorem l2wp_cols_sum_le (h : L2WPlanGood x hp hn source plan hW D) (g : L2WGroup (mid x hp) (outer x hp))
    (P : Finset (Fin D.length)) (hP : ∀ j ∈ P, D[j].grp = g)
    (hdis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → D[i].cols.Disjoint D[j].cols) :
    ∑ j ∈ P, D[j].cols.length ≤ (l2wGroupCols D g).card := by
  calc ∑ j ∈ P, D[j].cols.length = ∑ j ∈ P, D[j].cols.toFinset.card :=
        Finset.sum_congr rfl fun j _ => (List.toFinset_card_of_nodup (l2wp_cols_nodup h j)).symm
    _ = (P.biUnion fun j => D[j].cols.toFinset).card := by
        rw [Finset.card_biUnion]
        intro i hi j hj hij
        rw [Function.onFun,Finset.disjoint_left]
        intro r hr1 hr2
        exact hdis i hi j hj hij (List.mem_toFinset.mp hr1) (List.mem_toFinset.mp hr2)
    _ ≤ _ := by
        apply Finset.card_le_card
        intro r hr
        obtain ⟨j,hj,hr⟩ := Finset.mem_biUnion.mp hr
        exact l2wp_mem_cols.mpr ⟨j,hP j hj,List.mem_toFinset.mp hr⟩

/-- Per-job arithmetic of the grid bound. -/
theorem l2wp_job_arith {ρ ι κ a b : ℕ} (hιρ : ι ≤ ρ) (hρκ : ρ ≤ κ) (ha : a ≤ ρ) (hb : b ≤ κ)
    (ha1 : 1 ≤ a) (hb1 : 1 ≤ b) :
    ρ*ι+ι*κ+a+b ≤ 4*(a*b)+(if b < κ then 2*κ*a else 0)+(if a < ρ then 2*ι*b else 0)+
      (if a < ρ ∧ b < κ then 2*ι*κ else 0) := by
  have hab : a+b ≤ 2*(a*b) := by nlinarith
  have h1 : ρ*ι ≤ κ*ι := Nat.mul_le_mul_right _ hρκ
  have h2 : ι*κ ≤ ρ*κ := Nat.mul_le_mul_right _ hιρ
  have h3 : κ*ι ≤ κ*ρ := Nat.mul_le_mul_left _ hιρ
  by_cases ca : a < ρ <;> by_cases cb : b < κ <;> simp only [ca,cb,and_self,and_true,and_false,
    ite_true,ite_false]
  · nlinarith
  · obtain rfl : b = κ := by omega
    nlinarith
  · obtain rfl : a = ρ := by omega
    nlinarith
  · obtain rfl : a = ρ := by omega
    obtain rfl : b = κ := by omega
    nlinarith

/-- The grid bound of one group. -/
theorem l2wp_group_le (h : L2WPlanGood x hp hn source plan hW D) (g : L2WGroup (mid x hp) (outer x hp))
    (hWide : l2wAction.cols^(l2wDepth x hp hW g) ≤ (l2wGroupCols D g).card) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin D.length => D[j].grp = g), l2wPanelWork D[j] ≤
      8*l2wAction.inner*(∑ j ∈ Finset.univ.filter (fun j : Fin D.length => D[j].grp = g),
        D[j].rows.length*D[j].cols.length+(l2wGroupCols D g).card*l2wInner x hp hW g) := by
  set J := Finset.univ.filter (fun j : Fin D.length => D[j].grp = g) with hJ
  set d := l2wDepth x hp hW g
  set ρ := l2wAction.rows^d
  set ι := l2wAction.inner^d
  set κ := l2wAction.cols^d
  set A := l2wAction.inner
  set I := l2wInner x hp hW g
  set R := (l2wGroupRows D g).card
  set C := (l2wGroupCols D g).card
  set E := ∑ j ∈ J, D[j].rows.length*D[j].cols.length
  have hgJ : ∀ j ∈ J, D[j].grp = g := fun j hj => (Finset.mem_filter.mp hj).2
  have hdep : ∀ j ∈ J, D[j].depth = d := fun j hj => by
    rw [(h.2.2.1 j).1,hgJ j hj]
  have hιρ : ι ≤ ρ := l2wp_inner_le_rows d
  have hρκ : ρ ≤ κ := l2wp_rows_le_cols d
  have hjob : ∀ j ∈ J, l2wPanelWork D[j] ≤ 4*(D[j].rows.length*D[j].cols.length)+
      (if D[j].cols.length < κ then 2*κ*D[j].rows.length else 0)+
      (if D[j].rows.length < ρ then 2*ι*D[j].cols.length else 0)+
      (if D[j].rows.length < ρ ∧ D[j].cols.length < κ then 2*ι*κ else 0) := by
    intro j hj
    obtain ⟨-,ha1,ha,hb1,hb⟩ := h.2.2.1 j
    rw [hdep j hj] at ha hb
    unfold l2wPanelWork
    rw [hdep j hj,mul_pow,mul_pow]
    exact l2wp_job_arith hιρ hρκ ha hb ha1 hb1
  have hpart : ∀ i ∈ J, ∀ j ∈ J,
      (D[i].cols.length < κ → D[j].cols.length < κ → D[i].cols = D[j].cols) ∧
      (D[i].rows.length < ρ → D[j].rows.length < ρ → D[i].rows = D[j].rows) := by
    intro i hi j hj
    obtain ⟨-,-,hr,hc⟩ := h.2.2.2 i j ((hgJ i hi).trans (hgJ j hj).symm)
    rw [hdep i hi,hdep j hj] at hr hc
    exact ⟨hc,hr⟩
  have hS1 : ∑ j ∈ J, (if D[j].cols.length < κ then 2*κ*D[j].rows.length else 0) ≤ 2*κ*R := by
    rw [← Finset.sum_filter,← Finset.mul_sum]
    apply Nat.mul_le_mul_left
    apply l2wp_rows_sum_le h g _ (fun j hj => hgJ j (Finset.mem_filter.mp hj).1)
    intro i hi j hj hij
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    have hc := (hpart i hi j hj).1 hi' hj'
    rcases (h.2.2.2 i j ((hgJ i hi).trans (hgJ j hj).symm)).1 with hr|hr
    · exact absurd (l2wp_same_job h i j ((hgJ i hi).trans (hgJ j hj).symm) hr hc) hij
    · exact hr
  have hS2 : ∑ j ∈ J, (if D[j].rows.length < ρ then 2*ι*D[j].cols.length else 0) ≤ 2*ι*C := by
    rw [← Finset.sum_filter,← Finset.mul_sum]
    apply Nat.mul_le_mul_left
    apply l2wp_cols_sum_le h g _ (fun j hj => hgJ j (Finset.mem_filter.mp hj).1)
    intro i hi j hj hij
    obtain ⟨hi,hi'⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
    have hr := (hpart i hi j hj).2 hi' hj'
    rcases (h.2.2.2 i j ((hgJ i hi).trans (hgJ j hj).symm)).2.1 with hc|hc
    · exact absurd (l2wp_same_job h i j ((hgJ i hi).trans (hgJ j hj).symm) hr hc) hij
    · exact hc
  have hS3 : ∑ j ∈ J, (if D[j].rows.length < ρ ∧ D[j].cols.length < κ then 2*ι*κ else 0) ≤
      2*ι*κ := by
    rw [← Finset.sum_filter,Finset.sum_const,smul_eq_mul]
    have : (J.filter fun j => D[j].rows.length < ρ ∧ D[j].cols.length < κ).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro i hi j hj
      obtain ⟨hi,hi1,hi2⟩ := Finset.mem_filter.mp hi
      obtain ⟨hj,hj1,hj2⟩ := Finset.mem_filter.mp hj
      exact l2wp_same_job h i j ((hgJ i hi).trans (hgJ j hj).symm) ((hpart i hi j hj).2 hi1 hj1)
        ((hpart i hi j hj).1 hi2 hj2)
    calc _ ≤ 1*(2*ι*κ) := Nat.mul_le_mul_right _ this
      _ = _ := one_mul _
  have hRC : R*C ≤ E := by
    have hE : E = (J.sigma fun j => (Finset.univ :
        Finset (Fin D[j].rows.length × Fin D[j].cols.length))).card := by
      rw [Finset.card_sigma]
      simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,E]
    rw [hE,← Finset.card_product]
    apply Finset.card_le_card_of_surjOn
      (fun e : L2WSlot x hp D => (D[e.1].rows[e.2.1],D[e.1].cols[e.2.2]))
    rintro ⟨r,c⟩ hrc
    obtain ⟨hr,hc⟩ := Finset.mem_product.mp hrc
    obtain ⟨e,hg,he1,he2⟩ := l2wp_product h hr hc
    refine ⟨e,?_,?_⟩
    · simp only [Finset.coe_sigma,Set.mem_sigma_iff,Finset.mem_coe,Finset.mem_univ,and_true]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg⟩
    · simp only [he1,he2]
  have hι : ι ≤ A*I := l2wp_innerPow_le g
  have hA : 1 ≤ A := le_trans (by norm_num) l2wp_inner_two
  have hI : 1 ≤ I := l2wp_inner_pos g
  have hκC : κ ≤ C := hWide
  have hsum : ∑ j ∈ J, l2wPanelWork D[j] ≤ 4*E+2*κ*R+2*ι*C+2*ι*κ := by
    calc ∑ j ∈ J, l2wPanelWork D[j] ≤ ∑ j ∈ J, (4*(D[j].rows.length*D[j].cols.length)+
          (if D[j].cols.length < κ then 2*κ*D[j].rows.length else 0)+
          (if D[j].rows.length < ρ then 2*ι*D[j].cols.length else 0)+
          (if D[j].rows.length < ρ ∧ D[j].cols.length < κ then 2*ι*κ else 0)) :=
          Finset.sum_le_sum hjob
      _ = 4*E+∑ j ∈ J, (if D[j].cols.length < κ then 2*κ*D[j].rows.length else 0)+
          ∑ j ∈ J, (if D[j].rows.length < ρ then 2*ι*D[j].cols.length else 0)+
          ∑ j ∈ J, (if D[j].rows.length < ρ ∧ D[j].cols.length < κ then 2*ι*κ else 0) := by
          rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.mul_sum]
      _ ≤ _ := by linarith [hS1,hS2,hS3]
  have h1 : κ*R ≤ R*C := by rw [mul_comm]; exact Nat.mul_le_mul_left _ hκC
  have h2 : ι*C ≤ A*I*C := Nat.mul_le_mul_right _ hι
  have h3 : ι*κ ≤ A*I*C := Nat.mul_le_mul hι hκC
  have h4 : E ≤ A*E := Nat.le_mul_of_pos_left _ hA
  have e8 : 8*A*(E+C*I) = 8*(A*E)+8*(A*I*C) := by ring
  calc ∑ j ∈ J, l2wPanelWork D[j] ≤ 4*E+2*κ*R+2*ι*C+2*ι*κ := hsum
    _ ≤ 8*A*(E+C*I) := by
        have k1 : 2*κ*R ≤ 2*E := by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (h1.trans hRC)
        have k2 : 2*ι*C ≤ 2*(A*I*C) := by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 h2
        have k3 : 2*ι*κ ≤ 2*(A*I*C) := by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 h3
        rw [e8]; omega

theorem l2wp_grid_le (h : L2WPlanGood x hp hn source plan hW D)
    (hWide : ∀ g ∈ l2wGroupsOf D, l2wAction.cols^(l2wDepth x hp hW g) ≤ (l2wGroupCols D g).card) :
    (D.map l2wPanelWork).sum ≤ 8*l2wAction.inner*(l2wEntries D+
      ∑ g ∈ l2wGroupsOf D, (l2wGroupCols D g).card*l2wInner x hp hW g) := by
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin D.length)), D[j].grp ∈ l2wGroupsOf D :=
    fun j _ => l2wp_mem_groups.mpr ⟨j,rfl⟩
  have hE : l2wEntries D = ∑ g ∈ l2wGroupsOf D, ∑ j ∈ Finset.univ.filter
      (fun j : Fin D.length => D[j].grp = g), D[j].rows.length*D[j].cols.length := by
    unfold l2wEntries
    rw [l2wp_sum_map,Finset.sum_fiberwise_of_maps_to hmaps]
  rw [l2wp_sum_map,← Finset.sum_fiberwise_of_maps_to hmaps,hE,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun g hg => l2wp_group_le h g (hWide g hg)

theorem l2w_grid_le_done : stub_pi% @l2w_grid_le.stmt := by
  intro x _ hp hn source plan _ hW D h hWide
  exact l2wp_grid_le h hWide

end Slots

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 writer, bank keys, dir: the bounds

* every word of a column key of a good plan is below `l2bkKmax` (`l2bk_key_lt`);
* `l2bkKmax ≤ 40·l2wBankWork` as soon as there is a request (`l2bk_kmax_le_work`): the key code
  `< 16^k` is paid by `12^{M+k}·good` (`good ≥ (81/1024)·C(M+k,M) ≥ 2^M/13`);
* `l2bkKmax` is polynomial under `PlanGood` (`l2bk_kmax_poly`).
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

/-- The band count of `l2wBankWork`. -/
def l2bkBands (x : OracleInst) (hp : 0 < x.p) : ℕ :=
  x.n*oracleUnitSide x.p/selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))+1

/-- A bound on every word of a column key. -/
def l2bkKmax (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) : ℕ :=
  l2bkBands x hp+2^(mid x hp+outer x hp)+runs x hp+mid x hp+outer x hp+16^(outer x hp)+
    (x.n+x.s-1)/x.s+l2Copies x hp plan+selectorLowFullFoldCutoff (mid x hp)+2

section Key

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {hn : 0 < x.n} {source : ℕ → ℤ}
  {plan : Plan x hp}

theorem l2bk_geom_lt (ρ : L2Req x hp plan) :
    (l2wGeom x hp hn source plan ρ).1 < l2bkBands x hp ∧
      (l2wGeom x hp hn source plan ρ).2.1 < l2bkBands x hp := by
  unfold l2wGeom l2bkBands
  dsimp only
  exact ⟨Nat.lt_succ_of_le (Nat.div_le_div_right (Fin.isLt _).le),
    Nat.lt_succ_of_le (Nat.div_le_div_right (Fin.isLt _).le)⟩

theorem l2bk_col_lt (ρ : L2Req x hp plan) :
    ρ.col.1 < (x.n+x.s-1)/x.s ∧ ρ.col.2.1 < l2Copies x hp plan ∧
      ρ.col.2.2 < selectorLowFullFoldCutoff (mid x hp) := by
  refine ⟨?_,ρ.mod_lt,?_⟩
  · have h := l2wp_q_lt ρ
    change ρ.q/(x.n*x.n) < _
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)
  · have h := ρ.2.2
    change ρ.1.2.2 < _
    unfold l2Active at h
    omega

theorem l2bk_two_le_kmax : 2 ≤ l2bkKmax x hp plan := by
  unfold l2bkKmax; exact Nat.le_add_left _ _

theorem l2bk_key_lt [NeZero (outer x hp)] (hW : l2Win x hp ≤ outer x hp)
    (D : List (L2WJob (mid x hp) (outer x hp))) (hG : L2WPlanGood x hp hn source plan hW D)
    (j : Fin D.length) (v : ℕ) (hv : v < D[j].cols.length) :
    ∀ z ∈ l2wbColKey D[j] v, 0 ≤ z ∧ z < l2bkKmax x hp plan := by
  have hr0 : 0 < D[j].rows.length := (hG.2.2.1 j).2.1
  obtain ⟨ρ,s,-,e2,-,e4⟩ := hG.2.1 ⟨j,(⟨0,hr0⟩,⟨v,hv⟩)⟩
  dsimp only at e2 e4
  simp only [Fin.getElem_fin] at e2 e4
  have hK := l2bk_two_le_kmax (x := x) (hp := hp) (plan := plan)
  obtain ⟨g1,g2⟩ := l2bk_geom_lt (hn := hn) (source := source) ρ
  obtain ⟨c1,c2,c3⟩ := l2bk_col_lt ρ
  have hrun := l2wp_run_lt ρ
  have hm1 := siteMask_lt' (l2wGroupOf x hp hn source plan hW ρ s).blockL
  have hm2 := siteMask_lt' (l2wGroupOf x hp hn source plan hW ρ s).blockR
  have hkc := l2wKeyCode_lt' (l2wGroupOf x hp hn source plan hW ρ s).key
  have h16 : 4^(outer x hp+outer x hp) = 16^(outer x hp) := by
    rw [← two_mul,pow_mul]; norm_num
  rw [h16] at hkc
  have hrem : l2Rem x hp plan ρ ≤ mid x hp := by
    unfold l2Rem; have := Nat.div_le_self (mid x hp) 2; omega
  have hs := s.isLt
  unfold l2wbColKey
  have hv' : v < D[j.val].cols.length := hv
  simp only [Fin.getElem_fin]
  rw [List.getD_eq_getElem _ _ hv',e2,e4]
  have hKdef : l2bkKmax x hp plan = l2bkBands x hp+2^(mid x hp+outer x hp)+runs x hp+mid x hp+
      outer x hp+16^(outer x hp)+(x.n+x.s-1)/x.s+l2Copies x hp plan+
      selectorLowFullFoldCutoff (mid x hp)+2 := rfl
  intro z hz
  simp only [l2wGroupWords,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,
    or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals (try constructor) <;> (try positivity)
  all_goals (try (split_ifs <;> omega))
  all_goals (simp only [l2wGroupOf] at * ; push_cast; omega)

end Key

/-! ## The work bound -/

theorem l2bk_four_pow_le {M K : ℕ} (hK : K ≤ 10*M+1) : 4^K ≤ 2*3^K*24^M := by
  obtain ⟨J,hJ⟩ : ∃ J, K+J = 10*M+1 := ⟨10*M+1-K,by omega⟩
  have h1 : 4^K*3^J ≤ 4^K*4^J := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) J)
  have h2 : 4^K*4^J = 4*(4^10)^M := by rw [← pow_add,hJ,← pow_mul,pow_succ]; ring
  have h3 : (4^10)^M ≤ (3^10*24)^M := Nat.pow_le_pow_left (by norm_num) M
  have h4 : 2*3^K*24^M*3^J = 6*(3^10*24)^M := by
    rw [mul_pow,← pow_mul]
    have : 3^K*3^J = 3*3^(10*M) := by rw [← pow_add,hJ,pow_succ]; ring
    calc 2*3^K*24^M*3^J = 2*(3^K*3^J)*24^M := by ring
      _ = _ := by rw [this]; ring
  have h5 : 4^K*3^J ≤ 2*3^K*24^M*3^J := by omega
  exact Nat.le_of_mul_le_mul_right h5 (by positivity)

theorem l2bk_two_pow_le_choose (M : ℕ) : 2^M ≤ (2*M).choose M := by
  rcases Nat.eq_zero_or_pos M with rfl|hM
  · simp
  have h := Nat.four_pow_le_two_mul_self_mul_centralBinom M hM
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have h2 : 2*M ≤ 2^M := by
    have := Nat.lt_two_pow_self (n := M-1)
    have e : 2^M = 2*2^(M-1) := by rw [← pow_succ']; congr 1; omega
    omega
  have h4 : 4^M = 2^M*2^M := by rw [← mul_pow]; norm_num
  rw [h4] at h
  have := Nat.mul_le_mul_right ((2*M).choose M) h2
  exact Nat.le_of_mul_le_mul_left (h.trans this) (by positivity)

theorem l2bk_outer_bounds (x : OracleInst) (hp : 0 < x.p) :
    mid x hp ≤ outer x hp ∧ outer x hp ≤ 10*mid x hp+1 := by
  have hc := l2wb_ceil_le (mid x hp)
  have hl := Nat.le_ceil ((10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ))
  have h2 : 2*mid x hp ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
    have : ((2*mid x hp : ℕ) : ℝ) ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊ := by
      push_cast
      have : (0 : ℝ) ≤ mid x hp := Nat.cast_nonneg _
      linarith
    exact_mod_cast this
  change mid x hp ≤ ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊-mid x hp ∧
    ⌈(10107/1000 : ℝ)*((mid x hp : ℕ) : ℝ)⌉₊-mid x hp ≤ 10*mid x hp+1
  omega

theorem l2bk_copies_eq (x : OracleInst) (hp : 0 < x.p) (plan : Plan x hp) :
    l2Copies x hp plan = lowChannelCount (mid x hp)*(plan.shiftsL.length*plan.shiftsR.length) := by
  unfold l2Copies selectorLowChannelCardPrefix lowChannelCount
  congr 2
  simp [LowRunSite,two_mul]

theorem l2bk_good_pos (M k : ℕ) :
    1 ≤ (selectorPhysicalGoodCatalog M k).card ∧
      (M+k).choose M ≤ 13*(selectorPhysicalGoodCatalog M k).card := by
  have h := selectorPhysicalGoodCatalog_density M k
  have hc : 1 ≤ (M+k).choose M := Nat.choose_pos (by omega)
  have hcR : (1 : ℝ) ≤ ((M+k).choose M : ℕ) := by exact_mod_cast hc
  constructor
  · have : (0 : ℝ) < (selectorPhysicalGoodCatalog M k).card := by linarith
    exact_mod_cast this
  · have : (((M+k).choose M : ℕ) : ℝ) ≤ 13*((selectorPhysicalGoodCatalog M k).card : ℝ) := by linarith
    exact_mod_cast this

variable {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} {plan : Plan x hp} in
/-- (work) With a request, every key word bound is paid by the bank work. -/
theorem l2bk_kmax_le_work (ρ : L2Req x hp plan) : l2bkKmax x hp plan ≤ 40*l2wBankWork x hp plan := by
  have hW0 : (l2bkBands x hp)^2*((x.n+x.s-1)/x.s)*runs x hp*(plan.shiftsL.length*plan.shiftsR.length)*2*
      (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)).card^2*
      (12^(mid x hp+outer x hp)*(2*(mid x hp+outer x hp)+1)) ≤ l2wBankWork x hp plan := by
    unfold l2wBankWork l2bkBands
    dsimp only
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  set M := mid x hp with hM
  set K := outer x hp with hKd
  set good := (selectorPhysicalGoodCatalog M K).card with hgood
  set sh := plan.shiftsL.length*plan.shiftsR.length with hsh
  set bands := l2bkBands x hp with hbands
  set slabs := (x.n+x.s-1)/x.s with hslabs
  set cells := bands^2*slabs*runs x hp*sh*2*good^2 with hcells
  set root := 12^(M+K)*(2*(M+K)+1) with hroot
  have hW : cells*root ≤ l2wBankWork x hp plan := hW0
  obtain ⟨hg1,hg13⟩ := l2bk_good_pos M K
  have hsl : 1 ≤ slabs := by
    have := l2wp_q_lt ρ
    rcases Nat.eq_zero_or_pos slabs with h|h
    · rw [← hslabs,h] at this; simp at this
    · exact h
  have hcp := ρ.copies_pos
  have hsh1 : 1 ≤ sh := by
    rw [l2bk_copies_eq] at hcp
    rcases Nat.eq_zero_or_pos sh with h|h
    · rw [← hsh,h] at hcp; simp at hcp
    · exact h
  have hb1 : 1 ≤ bands := by show 1 ≤ l2bkBands x hp; unfold l2bkBands; exact Nat.le_add_left _ _
  have hruns : runs x hp = 2*(M+K)+1 := rfl
  -- cells dominate each factor
  have hb2 : bands ≤ bands^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hb1
  have hg2 : good ≤ good^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hg1
  have hcellsGe : bands*slabs*sh*good ≤ cells := by
    rw [hcells]
    have : bands*slabs*sh*good*1 ≤ bands^2*slabs*(runs x hp)*sh*2*good^2 := by
      have hr : 1 ≤ runs x hp := by omega
      calc bands*slabs*sh*good*1 ≤ bands^2*slabs*sh*good^2*(runs x hp*2) := by
            apply Nat.mul_le_mul
            · apply Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb2 le_rfl) le_rfl) hg2
            · omega
        _ = _ := by ring
    simpa using this
  have hp1 : 1 ≤ bands*slabs*sh*good := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hb1 hsl) hsh1) hg1
  have hc1 : 1 ≤ cells := hp1.trans hcellsGe
  have hbandsC : bands ≤ cells := by
    have : bands*1*1*1 ≤ bands*slabs*sh*good := by gcongr <;> omega
    omega
  have hslabsC : slabs ≤ cells := by
    have : 1*slabs*1*1 ≤ bands*slabs*sh*good := by gcongr <;> omega
    omega
  have hshC : sh ≤ cells := by
    have : 1*1*sh*1 ≤ bands*slabs*sh*good := by gcongr <;> omega
    omega
  have hgoodC : good ≤ cells := by
    have : 1*1*1*good ≤ bands*slabs*sh*good := by gcongr <;> omega
    omega
  have h12 : 12^(M+K) ≤ root := by rw [hroot]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hrunsR : runs x hp ≤ root := by
    rw [hroot,hruns]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hr1 : 1 ≤ root := le_trans (Nat.one_le_pow _ _ (by norm_num)) h12
  have hCR : cells ≤ cells*root := Nat.le_mul_of_pos_right _ hr1
  have hRC : root ≤ cells*root := Nat.le_mul_of_pos_left _ hc1
  have h2 : 2^(M+K) ≤ 12^(M+K) := Nat.pow_le_pow_left (by norm_num) _
  have hMK : M+K < 2^(M+K) := Nat.lt_two_pow_self
  -- the key code
  obtain ⟨hMK1,hMK2⟩ := l2bk_outer_bounds x hp
  have h16 : 16^K ≤ 26*root*cells := by
    have a1 := l2bk_four_pow_le hMK2
    have a2 := l2bk_two_pow_le_choose M
    have a3 : (2*M).choose M ≤ (M+K).choose M := Nat.choose_le_choose M (by omega)
    have e1 : 16^K = 4^K*4^K := by rw [← mul_pow]; norm_num
    have e2 : 12^(M+K) = 12^M*(3^K*4^K) := by rw [pow_add,← mul_pow]; norm_num
    have e3 : 24^M = 12^M*2^M := by rw [← mul_pow]; norm_num
    have b1 : 16^K ≤ 2*12^(M+K)*2^M := by
      rw [e1,e2]
      calc 4^K*4^K ≤ (2*3^K*24^M)*4^K := Nat.mul_le_mul_right _ a1
        _ = 2*(12^M*(3^K*4^K))*2^M := by rw [e3]; ring
    have b2 : 2^M ≤ 13*good := (a2.trans a3).trans hg13
    calc 16^K ≤ 2*12^(M+K)*2^M := b1
      _ ≤ 2*12^(M+K)*(13*good) := Nat.mul_le_mul_left _ b2
      _ = 26*12^(M+K)*good := by ring
      _ ≤ 26*root*cells := Nat.mul_le_mul (Nat.mul_le_mul_left _ h12) hgoodC
  have hcopies : l2Copies x hp plan ≤ root*cells := by
    rw [l2bk_copies_eq]
    have := l2wb_channelCount_le M
    have h4 : 4^M ≤ 12^(M+K) := (Nat.pow_le_pow_left (by norm_num) M).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact Nat.mul_le_mul (this.trans (h4.trans h12)) hshC
  have hcut := l2wb_cutoff_le M
  have e : l2bkKmax x hp plan = bands+2^(M+K)+runs x hp+M+K+16^K+slabs+l2Copies x hp plan+
      selectorLowFullFoldCutoff M+2 := rfl
  have hrc : root*cells = cells*root := Nat.mul_comm _ _
  have h26 : 26*root*cells = 26*(cells*root) := by ring
  rw [e]
  omega

/-! ## The polynomial bound -/

theorem l2bk_kmax_poly (pairC : ℕ) : ∃ s k : ℕ, ∀ (x : OracleInst) [NeZero x.p] (hp : 0 < x.p)
    (plan : Plan x hp), PlanGood x hp plan pairC →
    l2bkKmax x hp plan ≤ polyBound s k (foldedScratchOracleTask.pars x) := by
  refine ⟨pairC+46,20,fun x _ hp plan hG => ?_⟩
  have hpb : polyBound (pairC+46) 20 (foldedScratchOracleTask.pars x) =
      2^(pairC+46)*((x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))))^20 := by
    unfold polyBound; rw [l2wb_pars_prod]
  rw [hpb]
  generalize hP : (x.n+1)*((x.U+1)*((x.s+1)*((x.p+1)*1))) = P
  set M := mid x hp with hM
  set K := outer x hp with hKd
  have h4 := l2wb_pow_mid_le x hp
  rw [← hM] at h4
  have hP' : P = ((x.n+1)*(x.s+1))*((x.U+1)*(x.p+1)) := by rw [← hP]; ring
  have hP'' : P = ((x.n+1)*(x.p+1))*((x.U+1)*(x.s+1)) := by rw [← hP]; ring
  have hP3 : P = ((x.s+1)*(x.p+1))*((x.U+1)*(x.n+1)) := by rw [← hP]; ring
  have hns : (x.n+1)*(x.s+1) ≤ P := by
    rw [hP']; exact Nat.le_mul_of_pos_right ((x.n+1)*(x.s+1)) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have hnp : (x.n+1)*(x.p+1) ≤ P := by
    rw [hP'']; exact Nat.le_mul_of_pos_right ((x.n+1)*(x.p+1)) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have hsp : (x.s+1)*(x.p+1) ≤ P := by
    rw [hP3]; exact Nat.le_mul_of_pos_right ((x.s+1)*(x.p+1)) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have hPn : x.n+1 ≤ P := le_trans (Nat.le_mul_of_pos_right (x.n+1) (Nat.succ_pos x.s)) hns
  have hP1 : 1 ≤ P := le_trans (by omega) hPn
  have hPs : x.n+x.s ≤ P := le_trans (by rw [Nat.mul_add,Nat.add_mul,Nat.add_mul]; omega) hns
  have hPnp : x.n*x.p+1 ≤ P := le_trans (by rw [Nat.mul_add,Nat.add_mul,Nat.add_mul]; omega) hnp
  have hPsp : 4*(x.s*x.p)+1 ≤ 4*P := by
    have : x.s*x.p+1 ≤ P := le_trans (by rw [Nat.mul_add,Nat.add_mul,Nat.add_mul]; omega) hsp
    omega
  set A := 4*P with hA
  have hA1 : 1 ≤ A := by omega
  have h4A : 4^M ≤ A := h4.trans hPsp
  obtain ⟨-,hK10⟩ := l2bk_outer_bounds x hp
  have hpow (a : ℕ) (ha : a ≤ 20) : A^a ≤ A^20 := Nat.pow_le_pow_right hA1 ha
  have hMA : M < A := (Nat.lt_pow_self (by norm_num : 1 < 4)).trans_le h4A
  -- each term
  have tb : l2bkBands x hp ≤ A := by
    unfold l2bkBands
    have := (oracleUnitSide_bounds hp).2.1
    have : x.n*oracleUnitSide x.p ≤ x.n*x.p := Nat.mul_le_mul_left _ this
    have := Nat.div_le_self (x.n*oracleUnitSide x.p)
      (selectorPhysicalBandWidth (selectorPhysicalGoodCatalog (mid x hp) (outer x hp)))
    omega
  have t2 : 2^(M+K) ≤ 4*A^6 := by
    have : 2^(M+K) ≤ 2^(12*M+2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e : 2^(12*M+2) = 4*(4^M)^6 := by
      rw [show 12*M+2 = 2+2*(6*M) by ring,pow_add,pow_mul,pow_mul,← pow_mul,
        show 6*M = M*6 by ring,pow_mul]; norm_num
    rw [e] at this
    exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4A 6))
  have tr : runs x hp ≤ 3*2^(M+K) := by
    have : M+K < 2^(M+K) := Nat.lt_two_pow_self
    show 2*(M+K)+1 ≤ _; omega
  have t16 : 16^K ≤ 16*A^20 := by
    have : 16^K ≤ 16^(10*M+1) := Nat.pow_le_pow_right (by norm_num) hK10
    have e : 16^(10*M+1) = 16*(4^M)^20 := by
      rw [pow_succ,show (16 : ℕ) = 4^2 by norm_num,← pow_mul,← pow_mul]; ring
    rw [e] at this
    exact this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4A 20))
  have tsl : (x.n+x.s-1)/x.s ≤ A := by
    have := Nat.div_le_self (x.n+x.s-1) x.s; omega
  have tc : l2Copies x hp plan ≤ 2^pairC*A^3 := by
    rw [l2bk_copies_eq]
    have hch := l2wb_channelCount_le M
    have hsh := hG.2.2.1
    have hlg : (Nat.log 2 x.n+1)^2 ≤ A^2 :=
      Nat.pow_le_pow_left ((l2wb_log_le x.n).trans (by omega)) 2
    have hpc : pairC ≤ 2^pairC := Nat.lt_two_pow_self.le
    calc lowChannelCount M*(plan.shiftsL.length*plan.shiftsR.length)
        ≤ A*(pairC*(Nat.log 2 x.n+1)^2) := Nat.mul_le_mul (hch.trans h4A) hsh
      _ ≤ A*(2^pairC*A^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul hpc hlg)
      _ = 2^pairC*A^3 := by ring
  have tcut : selectorLowFullFoldCutoff M ≤ 3*A := by have := l2wb_cutoff_le M; omega
  have hpc1 : 1 ≤ 2^pairC := Nat.one_le_two_pow
  have hA6 := hpow 6 (by norm_num)
  have hA3 := hpow 3 (by norm_num)
  have hA1' := hpow 1 (by norm_num)
  rw [pow_one] at hA1'
  have hAP : A^20 = 4^20*P^20 := by rw [hA,mul_pow]
  have e : l2bkKmax x hp plan = l2bkBands x hp+2^(M+K)+runs x hp+M+K+16^K+(x.n+x.s-1)/x.s+
      l2Copies x hp plan+selectorLowFullFoldCutoff M+2 := rfl
  have hfin : l2bkKmax x hp plan ≤ 64*(2^pairC*A^20) := by
    rw [e]
    have : 2^pairC*A^3 ≤ 2^pairC*A^20 := Nat.mul_le_mul_left _ hA3
    have : A^20 ≤ 2^pairC*A^20 := Nat.le_mul_of_pos_left _ (by positivity)
    have : 1 ≤ A^20 := Nat.one_le_pow _ _ (by omega)
    omega
  calc l2bkKmax x hp plan ≤ 64*(2^pairC*A^20) := hfin
    _ = 2^(pairC+46)*P^20 := by
      rw [hAP,pow_add]; norm_num; ring

/-! ## The dedup scan: new entries and ranks -/

/-- The number of places `b < n` that start a run of `c` (`b = 0` or `c b ≠ c (b-1)`). -/
def l2bkNew (c : ℕ → ℕ) (n : ℕ) : ℕ := Nat.count (fun b => b = 0 ∨ c b ≠ c (b-1)) n

theorem l2bkNew_succ (c : ℕ → ℕ) (n : ℕ) :
    l2bkNew c (n+1) = l2bkNew c n+(if n = 0 ∨ c n ≠ c (n-1) then 1 else 0) := by
  unfold l2bkNew
  rw [Nat.count_succ]

theorem l2bkNew_mono (c : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : l2bkNew c a ≤ l2bkNew c b :=
  Nat.count_monotone _ h

theorem l2bkNew_one (c : ℕ → ℕ) : l2bkNew c 1 = 1 := by
  rw [l2bkNew_succ]; simp [l2bkNew]

theorem l2bkNew_pos (c : ℕ → ℕ) {n : ℕ} (h : 0 < n) : 1 ≤ l2bkNew c n :=
  (l2bkNew_one c).symm.le.trans (l2bkNew_mono c h)

/-- On a monotone stretch, two places have the same value iff they have the same count. -/
theorem l2bkNew_eq_iff (c : ℕ → ℕ) {a a' : ℕ} (haa : a ≤ a')
    (hmono : ∀ b b', a ≤ b → b ≤ b' → b' ≤ a' → c b ≤ c b') :
    l2bkNew c (a'+1) = l2bkNew c (a+1) ↔ c a' = c a := by
  induction a' with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ a' ih =>
    rcases Nat.eq_or_lt_of_le haa with rfl|hlt
    · simp
    have ih' := ih (by omega) (fun b b' h1 h2 h3 => hmono b b' h1 h2 (by omega))
    rw [l2bkNew_succ c (a'+1)]
    simp only [Nat.add_sub_cancel,Nat.succ_ne_zero,false_or]
    by_cases hc : c (a'+1) = c a'
    · rw [if_neg (not_not.mpr hc),Nat.add_zero,ih',hc]
    · rw [if_pos hc]
      have h1 := l2bkNew_mono c (show a+1 ≤ a'+1 by omega)
      have h2 : c a ≤ c a' := hmono a a' le_rfl (by omega) (by omega)
      have h3 : c a' ≤ c (a'+1) := hmono a' (a'+1) (by omega) (by omega) le_rfl
      constructor
      · intro h; omega
      · intro h; omega

/-! ## Mixed-radix codes are injective on digits below the base -/

theorem l2bk_sum_digits_inj {nb : ℕ} : ∀ (p : ℕ) (a b : ℕ → ℕ), (∀ t < p, a t < nb) → (∀ t < p, b t < nb) →
    ∑ t ∈ Finset.range p, a t*nb^t = ∑ t ∈ Finset.range p, b t*nb^t → ∀ t < p, a t = b t := by
  intro p
  induction p with
  | zero => intro a b _ _ _ t ht; omega
  | succ p ih =>
    intro a b ha hb h t ht
    rw [Finset.sum_range_succ',Finset.sum_range_succ'] at h
    simp only [pow_succ,pow_zero,mul_one] at h
    have e1 : ∀ c : ℕ → ℕ, ∑ i ∈ Finset.range p, c (i+1)*(nb^i*nb) = nb*∑ i ∈ Finset.range p, c (i+1)*nb^i := by
      intro c; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1,e1] at h
    have ha0 := ha 0 (by omega)
    have hb0 := hb 0 (by omega)
    have h0 : a 0 = b 0 := by
      have := congrArg (· % nb) h
      simp only [Nat.mul_add_mod,Nat.mod_eq_of_lt ha0,Nat.mod_eq_of_lt hb0] at this
      exact this
    rcases t with _|t
    · exact h0
    · have hpos : 0 < nb := by omega
      rw [h0] at h
      have h' := Nat.add_right_cancel h
      have h'' := Nat.eq_of_mul_eq_mul_left hpos h'
      exact ih (fun i => a (i+1)) (fun i => b (i+1)) (fun i hi => ha _ (by omega))
        (fun i hi => hb _ (by omega)) h'' t (by omega)

theorem l2bkCode_inj {dig : ℕ → ℕ → ℕ} {nb p i i' : ℕ} (hi : ∀ t < p, dig i t < nb)
    (hi' : ∀ t < p, dig i' t < nb)
    (h : l2bkCode (fun i t => if t < p then dig i t else 0) nb p i =
      l2bkCode (fun i t => if t < p then dig i t else 0) nb p i') :
    ∀ t < p, dig i t = dig i' t := by
  intro t ht
  have := l2bk_sum_digits_inj p (fun t => if t < p then dig i t else 0)
    (fun t => if t < p then dig i' t else 0) (fun t h => by simp only [if_pos h]; exact hi t h)
    (fun t h => by simp only [if_pos h]; exact hi' t h) h t ht
  simpa [ht] using this

theorem l2bk_pairwise_mono {π : List ℕ} {f : ℕ → ℕ} (h : (π.map f).Pairwise (· ≤ ·)) {a b : ℕ}
    (hab : a ≤ b) (hb : b < π.length) : f (π.getD a 0) ≤ f (π.getD b 0) := by
  rcases Nat.eq_or_lt_of_le hab with rfl|hlt
  · exact le_rfl
  rw [List.pairwise_iff_getElem] at h
  have := h a b (by simp; omega) (by simpa using hb) hlt
  simp only [List.getElem_map] at this
  rw [List.getD_eq_getElem _ _ (by omega),List.getD_eq_getElem _ _ hb]
  exact this

/-! ## Counting -/

theorem l2bk_cols_le_work {M k : ℕ} (J : L2WJob M k) : J.cols.length ≤ l2wPanelWork J := by
  unfold l2wPanelWork; omega

theorem l2bk_one_le_work {M k : ℕ} (J : L2WJob M k) : 1 ≤ l2wPanelWork J := by
  unfold l2wPanelWork
  obtain ⟨t,-,hr,hi,-⟩ := l2wAction_spec
  have : 1 ≤ (l2wAction.rows*l2wAction.inner)^J.depth := Nat.one_le_pow _ _ (by rw [hr,hi]; positivity)
  omega

theorem l2bk_sum_le {M k : ℕ} (D : List (L2WJob M k)) :
    D.length+(D.map fun J => J.cols.length).sum ≤ 2*(D.map l2wPanelWork).sum := by
  induction D with
  | nil => simp
  | cons J D ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons]
    have := l2bk_cols_le_work J
    have := l2bk_one_le_work J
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
# Part P-cover-5: assembly of the four cover phases

`frontierPC_assemble_done : type_of% @frontierPC_assemble`. The body calls the four phases
in order on the forwarded cover-writer frame (registers `0..12`). The first three calls write
their result to the unused register `13`, and the last call writes it to register `0`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

/-! ## Program -/

/-- Forward the 13 cover-writer registers. -/
def pcArgs : List Expr := (List.range 13).map fun i => v i

def pcBody (p1 p2 p3 p4 : ℕ) : Stmt :=
  .call p1 pcArgs 13 ;;
  .call p2 pcArgs 13 ;;
  .call p3 pcArgs 13 ;;
  .call p4 pcArgs 0

theorem pcArgs_cost : (pcArgs.map Expr.cost).sum = 13 := by
  simp [pcArgs,List.range_succ,Expr.cost]

theorem coverArgVals_length (x : OracleInst) (hp : 0 < x.p) (fr ptr : ℕ) :
    (coverArgVals x hp fr ptr).length = 13 := by
  simp [coverArgVals,foldedScratchOracleTask]

theorem pcArgs_val {x : OracleInst} {hp : 0 < x.p} {fr ptr : ℕ} {loc : ℕ → ℤ} (mem : ℕ → ℤ)
    (hloc : ∀ i < 13, loc i = frame (coverArgVals x hp fr ptr) i) :
    pcArgs.map (·.val ⟨loc,mem⟩) = coverArgVals x hp fr ptr := by
  apply List.ext_getElem
  · simp [pcArgs,coverArgVals_length]
  · intro i h1 h2
    simp only [pcArgs,List.map_map,List.getElem_map,List.getElem_range,Function.comp_apply,
      Expr.val]
    rw [hloc i (by simpa [pcArgs] using h1)]
    simp [frame,List.getElem?_eq_getElem h2]

/-! ## One phase call -/

theorem pc_phase_call {pre : ∀ (x : OracleInst) (_ : 0 < x.p), ℕ → (ℕ → ℤ) → Set ℤ → Prop}
    {post : ∀ (x : OracleInst) (_ : 0 < x.p), ℕ → (ℕ → ℤ) → Set ℤ → ℤ → Prop}
    {own : ∀ (x : OracleInst) (_ : 0 < x.p), ℕ → ℕ}
    (Φ : CoverPhase pre post own) {base : ℕ} {P : Program} (hInst : Installed P base (Φ.lib base))
    {lim : Limits} {d : ℕ} {x : OracleInst} [NeZero x.p] {hp : 0 < x.p} (hn : 0 < x.n)
    {source mem : ℕ → ℤ} {live : Set ℤ} {fr ptr : ℕ}
    (hIn : InputFacts x hp lim source mem live fr) (hPtr : freeBase x hp fr ≤ ptr)
    (hNeed : (Φ.need (foldedScratchOracleTask.pars x)).Ok lim ptr (d+1))
    (hPre : pre x hp ptr mem live) (hDepth : d < lim.depth)
    {loc : ℕ → ℤ} (hloc : ∀ i < 13, loc i = frame (coverArgVals x hp fr ptr) i) (r : ℕ) :
    ∃ (out : State) (t : ℕ) (live' : Set ℤ),
      t ≤ cheapTime Φ.C (foldedScratchOracleTask.pars x) ∧
      OracleNativeInitializedExec lim P d (.call (base+Φ.entry) pcArgs r) ⟨loc,mem⟩
        ⟨Function.update loc r (out.loc 0),out.mem⟩ (13+2+t) live live' ∧
      post x hp ptr out.mem live' (out.loc 0) ∧
      (∀ z, (z < ptr ∨ (ptr+pcRoom x ≤ z ∧ z < own x hp ptr)) → out.mem z = mem z) := by
  obtain ⟨body,hCode,out,t,live',ht,hEx,hPost,hKeep⟩ :=
    Φ.spec base P hInst lim (d+1) x hp hn source mem live fr ptr hIn hPtr hNeed hPre
  refine ⟨out,t,live',ht,?_,hPost,hKeep⟩
  have hC := OracleNativeInitializedExec.call (lim := lim) (P := P) (d := d) (σ := ⟨loc,mem⟩)
    (x := r) (r := live) (args := pcArgs)
    (by intro e he; simp only [pcArgs,List.mem_map,List.mem_range] at he
        obtain ⟨i,_,rfl⟩ := he; simp [Expr.Safe])
    (by intro e he; simp only [pcArgs,List.mem_map,List.mem_range] at he
        obtain ⟨i,_,rfl⟩ := he; simp [OracleNativeExpressionReads])
    hCode hDepth (by rw [pcArgs_val mem hloc]; exact hEx)
  rw [pcArgs_cost] at hC
  exact hC

/-! ## Monotonicity of the phase predicates -/

theorem pcB_le_cap (x : OracleInst) (hp : 0 < x.p) : pcB x hp ≤ pcCap x hp := by
  have h := Finset.card_le_univ (selectorPhysicalGoodCatalog (mid x hp) (outer x hp))
  rw [Fintype.card_finset_len,Fintype.card_fin] at h
  exact h

theorem PCLocatorsReady.mono {x : OracleInst} {hp : 0 < x.p} {ptr : ℕ} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} (h : PCLocatorsReady x hp ptr mem live)
    (hKeep : ∀ z, pcMatBase x ptr ≤ z → z < pcCatBase x hp ptr → mem' z = mem z)
    (hLive : live ⊆ live') : PCLocatorsReady x hp ptr mem' live' := by
  obtain ⟨h1,h2,h3⟩ := h
  have hW : pcW x hp = mid x hp+outer x hp := rfl
  refine ⟨fun i q => ?_,fun i q => ?_,fun i hi hj => hLive (h3 i hi hj)⟩
  · rw [hKeep _ (by omega) ?_]
    · exact h1 i q
    · have hi := i.isLt; have hq := q.isLt
      have : i.val*pcW x hp+q.val < pcW x hp*pcW x hp := by
        calc i.val*pcW x hp+q.val < i.val*pcW x hp+pcW x hp := by omega
          _ = (i.val+1)*pcW x hp := by ring
          _ ≤ pcW x hp*pcW x hp := Nat.mul_le_mul_right _ (by omega)
      simp only [pcCatBase]; omega
  · rw [hKeep _ (by omega) ?_]
    · exact h2 i q
    · have hi := i.isLt; have hq := q.isLt
      have : mid x hp*pcW x hp+i.val*pcW x hp+q.val < pcW x hp*pcW x hp := by
        calc mid x hp*pcW x hp+i.val*pcW x hp+q.val
            < mid x hp*pcW x hp+i.val*pcW x hp+pcW x hp := by omega
          _ = (mid x hp+i.val+1)*pcW x hp := by ring
          _ ≤ pcW x hp*pcW x hp := Nat.mul_le_mul_right _ (by omega)
      simp only [pcCatBase]; omega

theorem PCCatalogReady.mono {x : OracleInst} {hp : 0 < x.p} {ptr : ℕ} {mem mem' : ℕ → ℤ}
    {live live' : Set ℤ} (h : PCCatalogReady x hp ptr mem live)
    (hKeep : ∀ z, pcCatBase x hp ptr ≤ z → z < pcTabBase x hp ptr → mem' z = mem z)
    (hLive : live ⊆ live') : PCCatalogReady x hp ptr mem' live' := by
  obtain ⟨h1,⟨blockAt,hAt,hOnto⟩,h3⟩ := h
  have hB := pcB_le_cap x hp
  refine ⟨?_,⟨blockAt,fun j hj => ?_,hOnto⟩,fun i hi hj => hLive (h3 i hi hj)⟩
  · rw [hKeep _ le_rfl (by simp only [pcTabBase]; omega)]; exact h1
  · rw [hKeep _ (by omega) (by simp only [pcTabBase]; omega)]; exact hAt j hj

/-! ## Need -/

def pcNeed (L : LocatorPhase) (Cg : CatalogPhase) (T : TablesPhase) (G : GreedyPhase)
    (pars : List ℕ) : Need where
  word := max (max (L.need pars).word (Cg.need pars).word)
    (max (T.need pars).word (G.need pars).word)
  cells := max (max (L.need pars).cells (Cg.need pars).cells)
    (max (T.need pars).cells (G.need pars).cells)
  depth := max (max (L.need pars).depth (Cg.need pars).depth)
    (max (T.need pars).depth (G.need pars).depth)+1

theorem pcNeed_poly (L : LocatorPhase) (Cg : CatalogPhase) (T : TablesPhase) (G : GreedyPhase) :
    PolyNeedN (pcNeed L Cg T G) := by
  obtain ⟨s1,k1,h1⟩ := L.need_poly
  obtain ⟨s2,k2,h2⟩ := Cg.need_poly
  obtain ⟨s3,k3,h3⟩ := T.need_poly
  obtain ⟨s4,k4,h4⟩ := G.need_poly
  let S := max (max s1 s2) (max s3 s4)
  let K := max (max k1 k2) (max k3 k4)
  refine ⟨1+S,K,fun pars => ?_⟩
  let b := polyBound S K pars
  have hb : 1 ≤ b := one_le_polyBound S K pars
  have m1 : polyBound s1 k1 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have m2 : polyBound s2 k2 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have m3 : polyBound s3 k3 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have m4 : polyBound s4 k4 pars ≤ b := polyBound_mono (by omega) (by omega) pars
  have hdouble : polyBound (1+S) K pars = 2*b := by
    rw [← polyBound_mul S 1 K pars]; norm_num; rfl
  obtain ⟨a1,a2,a3⟩ := h1 pars
  obtain ⟨b1,b2,b3⟩ := h2 pars
  obtain ⟨c1,c2,c3⟩ := h3 pars
  obtain ⟨d1,d2,d3⟩ := h4 pars
  rw [hdouble]
  refine ⟨?_,?_,?_⟩
  · show max _ _ ≤ _
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> omega
  · show max _ _ ≤ _
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;> omega
  · show max _ _+1 ≤ _
    have := max_le (max_le (a3.trans m1) (b3.trans m2)) (max_le (c3.trans m3) (d3.trans m4))
    omega

/-! ## Library -/

def pcLib (L : LocatorPhase) (Cg : CatalogPhase) (T : TablesPhase) (G : GreedyPhase)
    (base : ℕ) : Program :=
  let b1 := base+1
  let b2 := b1+(L.lib b1).length
  let b3 := b2+(Cg.lib b2).length
  let b4 := b3+(T.lib b3).length
  [pcBody (b1+L.entry) (b2+Cg.entry) (b3+T.entry) (b4+G.entry)] ++
    (L.lib b1 ++ (Cg.lib b2 ++ (T.lib b3 ++ G.lib b4)))

/-! ## Spec -/

set_option maxHeartbeats 1000000 in
theorem pc_spec (L : LocatorPhase) (Cg : CatalogPhase) (T : TablesPhase) (G : GreedyPhase)
    (base : ℕ) (P : Program) (hInst : Installed P base (pcLib L Cg T G base))
    (lim : Limits) (d : ℕ) (x : OracleInst) [NeZero x.p] (hp : 0 < x.p) (hn : 0 < x.n)
    (source mem : ℕ → ℤ) (live : Set ℤ) (fr ptr : ℕ)
    (hIn : InputFacts x hp lim source mem live fr) (hPtr : freeBase x hp fr ≤ ptr)
    (hNeed : (pcNeed L Cg T G (foldedScratchOracleTask.pars x)).Ok lim ptr d) :
    ∃ body, P[base+0]? = some body ∧
      ∃ (out : State) (t : ℕ) (live' : Set ℤ) (shifts : List ℕ),
        t ≤ cheapTime (L.C+Cg.C+T.C+G.C+60) (foldedScratchOracleTask.pars x) ∧
        OracleNativeInitializedExec lim P d body ⟨frame (coverArgVals x hp fr ptr),mem⟩ out t
          live live' ∧
        out.loc 0 = (shifts.length : ℤ) ∧
        shifts.length ≤ 2^mid x hp ∧ shifts.length ≤ 18*(Nat.log 2 x.n+1) ∧
        (∀ i : Fin shifts.length, out.mem (ptr+i.val) = (shifts.get i : ℤ) ∧
          shifts.get i < 2^mid x hp) ∧
        oracleLightDenseSpan live' ptr shifts.length ∧
        DesignCovers (mid x hp) (outer x hp)
          (shifts.map (oracleLightPhysicalRegionalDecodeShift (mid x hp))) ∧
        ∀ z < ptr, out.mem z = mem z := by
  -- installed code
  obtain ⟨hB,hR1⟩ := frontierP_installed_append hInst
  obtain ⟨hL,hR2⟩ := frontierP_installed_append hR1
  obtain ⟨hCg,hR3⟩ := frontierP_installed_append hR2
  obtain ⟨hT,hG⟩ := frontierP_installed_append hR3
  have hBody := hB 0 (by simp)
  simp only [List.getElem?_cons_zero,List.length_cons,List.length_nil] at hBody hL hCg hT hG
  refine ⟨_,hBody,?_⟩
  set pars := foldedScratchOracleTask.pars x with hpars
  -- need facts
  have hDep := hNeed.depth
  have hDepth : d < lim.depth := by simp only [pcNeed] at hDep; omega
  have okL : (L.need pars).Ok lim ptr (d+1) := hNeed.mono
    (by simp only [pcNeed]; omega) (by simp only [pcNeed]; omega) (by simp only [pcNeed]; omega)
  have okCg : (Cg.need pars).Ok lim ptr (d+1) := hNeed.mono
    (by simp only [pcNeed]; omega) (by simp only [pcNeed]; omega) (by simp only [pcNeed]; omega)
  have okT : (T.need pars).Ok lim ptr (d+1) := hNeed.mono
    (by simp only [pcNeed]; omega) (by simp only [pcNeed]; omega) (by simp only [pcNeed]; omega)
  have okG : (G.need pars).Ok lim ptr (d+1) := hNeed.mono
    (by simp only [pcNeed]; omega) (by simp only [pcNeed]; omega) (by simp only [pcNeed]; omega)
  have hloc0 : ∀ i < 13, frame (coverArgVals x hp fr ptr) i =
      frame (coverArgVals x hp fr ptr) i := fun _ _ => rfl
  have hUpd {loc : ℕ → ℤ} (h : ∀ i < 13, loc i = frame (coverArgVals x hp fr ptr) i) (r : ℤ) :
      ∀ i < 13, Function.update loc 13 r i = frame (coverArgVals x hp fr ptr) i := by
    intro i hi
    rw [Function.update_of_ne (by omega)]
    exact h i hi
  -- phase 1
  obtain ⟨o1,t1,l1,ht1,hE1,hP1,hK1⟩ :=
    pc_phase_call L hL hn hIn hPtr okL trivial hDepth hloc0 13
  have hIn1 := frontierP_inputFacts_mono hIn (fun z hz => hK1 z (Or.inl (by omega))) hE1.keeps
  -- phase 2
  obtain ⟨o2,t2,l2,ht2,hE2,hP2,hK2⟩ :=
    pc_phase_call Cg hCg hn hIn1 hPtr okCg hP1 hDepth (hUpd hloc0 _) 13
  have hIn2 := frontierP_inputFacts_mono hIn1 (fun z hz => hK2 z (Or.inl (by omega))) hE2.keeps
  have hLoc2 : PCLocatorsReady x hp ptr o2.mem l2 :=
    hP1.mono (fun z h1 h2 => hK2 z (Or.inr ⟨h1,h2⟩)) hE2.keeps
  -- phase 3
  obtain ⟨o3,t3,l3,ht3,hE3,hP3,hK3⟩ :=
    pc_phase_call T hT hn hIn2 hPtr okT ⟨hLoc2,hP2⟩ hDepth (hUpd (hUpd hloc0 _) _) 13
  have hIn3 := frontierP_inputFacts_mono hIn2 (fun z hz => hK3 z (Or.inl (by omega))) hE3.keeps
  have hCat3 : PCCatalogReady x hp ptr o3.mem l3 :=
    hP2.mono (fun z h1 h2 => hK3 z (Or.inr ⟨by simp only [pcCatBase,pcMatBase] at h1; omega,h2⟩))
      hE3.keeps
  -- phase 4
  obtain ⟨o4,t4,l4,ht4,hE4,hP4,hK4⟩ :=
    pc_phase_call G hG hn hIn3 hPtr okG ⟨hCat3,hP3⟩ hDepth (hUpd (hUpd (hUpd hloc0 _) _) _) 0
  obtain ⟨shifts,hRet,hLen,hLog,hVals,hSpan,hCov⟩ := hP4
  refine ⟨_,_,l4,shifts,?_,.seq hE1 (.seq hE2 (.seq hE3 hE4)),?_,hLen,hLog,hVals,hSpan,?_,?_⟩
  · simp only [cheapTime] at ht1 ht2 ht3 ht4 ⊢
    have hY : 1 ≤ (parN pars)^2*(Nat.log 2 (parN pars)+1)^2+1 := by omega
    nlinarith
  · simp [hRet]
  · apply frontierPC_designCovers x hp ptr o3.mem l3 shifts hCat3
    intro j hj Q hQ q
    have hB := pcB_le_cap x hp
    apply hCov j hj Q _ q
    rw [hK4 _ (Or.inr ⟨by simp only [pcCatBase,pcMatBase]; omega,
      by simp only [pcScrBase,pcTabBase,pcCatBase,pcMatBase]
         omega⟩)]
    exact hQ
  · intro z hz
    rw [hK4 z (Or.inl hz),hK3 z (Or.inl hz),hK2 z (Or.inl hz),hK1 z (Or.inl hz)]

def pcCoverWriter (L : LocatorPhase) (Cg : CatalogPhase) (T : TablesPhase) (G : GreedyPhase) :
    CoverWriter where
  lib := pcLib L Cg T G
  entry := 0
  C := L.C+Cg.C+T.C+G.C+60
  need := pcNeed L Cg T G
  need_poly := pcNeed_poly L Cg T G
  spec base P hInst lim d x _ hp hn source mem live fr ptr hIn hPtr hNeed :=
    pc_spec L Cg T G base P hInst lim d x hp hn source mem live fr ptr hIn hPtr hNeed

theorem frontierPC_assemble_done : stub_pi% @APSPResearch.Frontier.frontierPC_assemble.stmt := by
  rintro ⟨L⟩ ⟨Cg⟩ ⟨T⟩ ⟨G⟩
  exact ⟨pcCoverWriter L Cg T G⟩

end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Arithmetic facts for one row of the locator pass
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

/-- The flags of row `i`, as a function on `ℕ`. -/
def lpRowFlag {W F : ℕ} (S : Fin F → Finset (Fin W)) (i : Fin F) (q : ℕ) : Bool :=
  if h : q < W then decide (⟨q, h⟩ ∈ S i) else false

/-- The number of selected positions in `[lo,hi)`. -/
def lpCount {W F : ℕ} (S : Fin F → Finset (Fin W)) (i : Fin F) (lo hi : ℕ) : ℕ :=
  ((Finset.Ico lo hi).filter fun q => lpRowFlag S i q = true).card

theorem lpRowFlag_comp {W F : ℕ} (S : Fin F → Finset (Fin W)) (comp : Bool) (i : Fin F) (q : ℕ)
    (hq : q < W) : xor (lpRowFlag S i q) comp = lpRowFlag (locPassSubsets S comp) i q := by
  unfold lpRowFlag locPassSubsets
  rw [dif_pos hq, dif_pos hq]
  cases comp <;> simp

theorem lpTab_flag {W F : ℕ} {μ : ℕ → ℤ} {tab : ℕ} {S : Fin F → Finset (Fin W)}
    (h : TabHolds μ tab S) (i : Fin F) (q : ℕ) (hq : q < W) :
    μ (tab+i.val*W+q) = if lpRowFlag S i q then 1 else 0 := by
  have := h i ⟨q, hq⟩
  simp only at this
  rw [this]
  simp [lpRowFlag, hq]

theorem lpCount_range {W F : ℕ} (S : Fin F → Finset (Fin W)) (i : Fin F) (j : ℕ) :
    lpCount S i 0 j = ((List.range j).filter fun q => lpRowFlag S i q).length := by
  unfold lpCount
  rw [← Finset.range_eq_Ico, Finset.card_filter, Finset.sum_range, ← List.countP_eq_length_filter]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.sum_univ_castSucc, List.range_succ, List.countP_append]
    simp only [Fin.coe_castSucc, Fin.val_last] at ih ⊢
    rw [ih]
    simp [List.countP_cons]

theorem lpTake_filter_length {W F : ℕ} (S : Fin F → Finset (Fin W)) (i : Fin F) (j : ℕ)
    (hj : j ≤ W) :
    (((List.finRange W).take j).filter fun q => decide (q ∈ S i)).length = lpCount S i 0 j := by
  rw [lpCount_range, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
  have hmap : ((List.finRange W).take j).map Fin.val = List.range j := by
    rw [List.map_take, List.map_coe_finRange_eq_range, List.take_range, min_eq_left hj]
  rw [← hmap, List.countP_map]
  congr 1
  funext q
  simp [lpRowFlag, q.isLt]

theorem lpDrop_filter_length {W F : ℕ} (S : Fin F → Finset (Fin W)) (i : Fin F) (j : ℕ) :
    (((List.finRange W).drop (j+1)).filter fun q => decide (q ∈ S i)).length =
      lpCount S i (j+1) W := by
  have hsplit : lpCount S i 0 W = lpCount S i 0 (min (j+1) W) + lpCount S i (min (j+1) W) W := by
    unfold lpCount
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
    · exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)
  have hall := lpTake_filter_length S i W le_rfl
  have hpre := lpTake_filter_length S i (min (j+1) W) (min_le_right _ _)
  rw [List.take_of_length_le (by simp)] at hall
  have htd := List.take_append_drop (j+1) (List.finRange W)
  have hlen : (((List.finRange W).take (j+1)).filter fun q => decide (q ∈ S i)).length +
      (((List.finRange W).drop (j+1)).filter fun q => decide (q ∈ S i)).length =
      ((List.finRange W).filter fun q => decide (q ∈ S i)).length := by
    rw [← List.length_append, ← List.filter_append, htd]
  have htake : (List.finRange W).take (j+1) = (List.finRange W).take (min (j+1) W) := by
    rw [List.take_eq_take_iff]; simp
  rw [htake] at hlen
  have hhi : lpCount S i (min (j+1) W) W = lpCount S i (j+1) W := by
    rcases le_total (j+1) W with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; unfold lpCount; rw [Finset.Ico_eq_empty (by omega),
        Finset.Ico_eq_empty (by omega)]
  omega

theorem lpCount_one {W F : ℕ} (S : Fin F → Finset (Fin W)) (i : Fin F) (j : Fin W) :
    lpCount S i j.val (j.val+1) = if j ∈ S i then 1 else 0 := by
  unfold lpCount
  rw [Nat.Ico_succ_singleton, Finset.filter_singleton]
  simp [lpRowFlag, j.isLt]
  split <;> simp

/-- The length of the assigned list. -/
theorem lpList_length (d W F : ℕ) (S' : Fin F → Finset (Fin W))
    (T : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W) (a : ℕ) (i : Fin F) :
    (lpList d W F S' T j a i).length = lpCount S' i j.val (j.val+1) + lpCount S' i 0 j.val := by
  unfold lpList locRowList
  rw [List.length_append, List.length_map, List.length_reverse,
    lpTake_filter_length S' i j.val j.isLt.le, lpCount_one]
  split <;> simp

theorem lpRemain_eq (W F : ℕ) (S' : Fin F → Finset (Fin W)) (j : Fin W) (i : Fin F) :
    locRemain W F S' j i = lpCount S' i (j.val+1) W :=
  lpDrop_filter_length S' i j.val

/-- An independent list has at most `d` vectors. -/
theorem lpIndependent_length {d : ℕ} (L : List (Fin d → ZMod 2)) (h : binaryIndependent L = true) :
    L.length ≤ d := by
  rw [binaryIndependent_correct] at h
  have := h.fintype_card_le_finrank
  simpa using this

/-- The gathered matrix tests the independence of the list. -/
theorem lpGather_independent {d : ℕ} (L : List (Fin d → ZMod 2)) (hL : L.length ≤ d) :
    SelectorLocatorPrefixIndependent (lpGatherMatrix L) L.length ↔ binaryIndependent L = true :=
  selectorLocatorPrefixIndependent_list _ L hL fun c t => by
    simp [lpGatherMatrix, c.isLt]

/-- The numerator vanishes once the list plus the remaining rounds exceed the dimension. -/
theorem lpNumerator_zero (d a r : ℕ) (ok : Bool) (h : d < a+r) (hok : ok = true → a ≤ d) :
    independentScoreNumerator 2 d a r ok = 0 := by
  unfold independentScoreNumerator
  split
  · rename_i hk
    have := hok hk
    apply Finset.prod_eq_zero (i := r-1) (Finset.mem_range.mpr (by omega))
    have : 2^d ≤ 2^(a+(r-1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · rfl

/-- The row term in the two native cases. -/
theorem lpRowTerm_eq (d W F : ℕ) (S' : Fin F → Finset (Fin W))
    (T : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W) (a : ℕ) (i : Fin F) :
    lpRowTerm d W F S' T j a i =
      if d < (lpList d W F S' T j a i).length+lpCount S' i (j.val+1) W then 0 else
      independentScoreNumerator 2 d (lpList d W F S' T j a i).length (lpCount S' i (j.val+1) W)
        (binaryIndependent (lpList d W F S' T j a i)) * 2^(d*(W-1-j.val)-d*lpCount S' i (j.val+1) W) := by
  unfold lpRowTerm locRoundTerm
  rw [lpRemain_eq, Nat.shiftLeft_eq]
  split
  · rw [lpNumerator_zero _ _ _ _ (by assumption) (lpIndependent_length _), zero_mul]
  · rfl

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `gather` of the locator pass

Loads the assigned list of a row as the first columns of a zeroed `d×d` matrix.
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

section Frame
variable {lim : Limits} {P : Program} {d : ℕ}

/-- A counted loop whose states keep their locals as a list. -/
theorem IEnds.forFrame {l0 : List ℤ} {μ0 : ℕ → ℤ} {r0 : Set ℤ} {i : ℕ} {hi : Expr}
    {body : Stmt} {T : ℕ} {Q : State → Set ℤ → Prop}
    (I : ℕ → List ℤ → (ℕ → ℤ) → Set ℤ → Prop) (n b : ℕ)
    (start : I 0 (setLocal l0 i 0) μ0 r0)
    (round : ∀ j l μ r, j < n → frame l i = j → I j l μ r →
      IEnds lim P d body ⟨frame l, μ⟩ r b fun σ' r' => ∃ l' μ', σ' = ⟨frame l', μ'⟩ ∧
        frame l' i = j ∧ I (j+1) (setLocal l' i ((j : ℤ)+1)) μ' r')
    (done : ∀ l μ r, I n l μ r → Q ⟨frame l, μ⟩ r)
    (bound : ∀ j l μ r, j ≤ n → I j l μ r → hi.Safe lim ⟨frame l, μ⟩ ∧
      hi.val ⟨frame l, μ⟩ = n ∧ OracleNativeExpressionReads ⟨frame l, μ⟩ r hi)
    (hn : (n : ℤ) ≤ lim.word) (hT : n*(hi.cost+b+7)+hi.cost+5 ≤ T) :
    IEnds lim P d (Stmt.for i hi body) ⟨frame l0, μ0⟩ r0 T Q := by
  refine IEnds.for (fun j σ r => ∃ l μ, σ = ⟨frame l, μ⟩ ∧ I j l μ r) n b
    ⟨_, _, by simp only [update_frame_setLocal], start⟩ ?_ ?_ ?_ hn hT
  · rintro j σ r hj hσ ⟨l, μ, rfl, hI⟩
    refine (round j l μ r hj hσ hI).mono le_rfl ?_
    rintro σ' r' ⟨l', μ', rfl, h1, h2⟩
    exact ⟨h1, _, _, by simp only [update_frame_setLocal], h2⟩
  · rintro σ r - ⟨l, μ, rfl, hI⟩
    exact done l μ r hI
  · rintro j σ r hj - ⟨l, μ, rfl, hI⟩
    exact bound j l μ r hj hI

/-- `if comp then flag := 1-flag` turns a stored flag into the complemented flag. -/
theorem IEnds.lpCompl {l : List ℤ} {μ : ℕ → ℤ} {r : Set ℤ} {T : ℕ} {s : Stmt}
    {Q : State → Set ℤ → Prop} (comp f0 : Bool) (hw : 1 ≤ lim.word)
    (h3 : frame l 3 = comp.toNat) (h10 : frame l 10 = if f0 then 1 else 0) (hT : 12 ≤ T)
    (h : IEnds lim P d s ⟨frame (setLocal l 10 (if xor f0 comp then 1 else 0)), μ⟩ r (T-12) Q) :
    IEnds lim P d (.ite (v 3 =' k 1) (.set 10 (k 1 -' v 10)) .skip ;; s) ⟨frame l, μ⟩ r T Q := by
  refine IEnds.seq 12 (Q₁ := fun σ' r' =>
    σ' = ⟨frame (setLocal l 10 (if xor f0 comp then 1 else 0)), μ⟩ ∧ r' = r) ?_
    (by rintro _ _ ⟨rfl, rfl⟩; exact h) hT
  refine IEnds.ite ⟨trivial, by simp [Expr.Safe]; omega⟩ ⟨trivial, trivial⟩ (fun hc => ?_) (fun hc => ?_)
    (by simp [Cond.cost, Expr.cost])
  · have hct : comp = true := by
      simp only [Cond.Holds, Expr.val, h3] at hc
      cases comp <;> simp_all
    subst hct
    refine IEnds.set ⟨by simp [Expr.Safe]; omega, trivial, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost])
      ⟨?_, rfl⟩
    · simp only [Expr.val, Op.eval, h10]
      split <;> rw [abs_le] <;> constructor <;> omega
    · simp only [Expr.val, Op.eval, h10, ← update_frame_setLocal]
      cases f0 <;> simp
  · have hct : comp = false := by
      simp only [Cond.Holds, Expr.val, h3] at hc
      cases comp <;> simp_all
    subst hct
    refine IEnds.skip ⟨?_, rfl⟩
    simp only [Bool.xor_false, ← update_frame_setLocal, ← h10, Function.update_eq_self]

end Frame

/-! ## The gathered list, column by column -/

section Lists
variable {d W F : ℕ} (S' : Fin F → Finset (Fin W)) (T : Matrix (Fin d) (Fin W) (ZMod 2))
  (j : Fin W) (a : ℕ) (i : Fin F)

/-- Column `q` of `T`, zero out of range. -/
def lpColN (q : ℕ) : Fin d → ZMod 2 := fun t => if h : q < W then T t ⟨q, h⟩ else 0

/-- The flagged positions among the last `k` before `j`, latest first. -/
def lpG (k : ℕ) : List ℕ :=
  ((List.range' (j.val-k) k).filter fun q => lpRowFlag S' i q).reverse

/-- The list loaded after `k` rounds of the scan. -/
def lpLp (k : ℕ) : List (Fin d → ZMod 2) :=
  (if lpRowFlag S' i j.val then [locCandidate d a] else []) ++ (lpG S' j i k).map (lpColN T)

theorem lpG_succ (k : ℕ) (hk : k < j.val) :
    lpG S' j i (k+1) = lpG S' j i k ++
      (if lpRowFlag S' i (j.val-1-k) then [j.val-1-k] else []) := by
  unfold lpG
  have : j.val-(k+1) = j.val-1-k := by omega
  rw [this, List.range'_succ, show j.val-1-k+1 = j.val-k by omega]
  rw [List.filter_cons]
  split <;> simp_all

theorem lpLp_succ (k : ℕ) (hk : k < j.val) :
    lpLp S' T j a i (k+1) = lpLp S' T j a i k ++
      (if lpRowFlag S' i (j.val-1-k) then [lpColN T (j.val-1-k)] else []) := by
  unfold lpLp
  rw [lpG_succ S' j i k hk, List.map_append, List.append_assoc]
  split <;> split <;> simp

theorem lpLp_mono (k k' : ℕ) (h : k ≤ k') (hk' : k' ≤ j.val) :
    (lpLp S' T j a i k).length ≤ (lpLp S' T j a i k').length := by
  induction k' with
  | zero => rw [Nat.le_zero.mp h]
  | succ k' ih =>
    rcases Nat.lt_or_ge k (k'+1) with h' | h'
    · have := ih (by omega) (by omega)
      rw [lpLp_succ S' T j a i k' (by omega), List.length_append]
      omega
    · rw [show k = k'+1 by omega]

theorem lpLp_full : lpLp S' T j a i j.val = lpList d W F S' T j a i := by
  unfold lpLp lpG lpList locRowList
  have hflag : lpRowFlag S' i j.val = decide (j ∈ S' i) := by simp [lpRowFlag, j.isLt]
  rw [hflag]
  congr 1
  · split <;> simp_all
  · rw [Nat.sub_self, ← List.range_eq_range']
    have hmap : ((List.finRange W).take j.val).map Fin.val = List.range j.val := by
      rw [List.map_take, List.map_coe_finRange_eq_range, List.take_range, min_eq_left j.isLt.le]
    rw [← hmap, List.filter_map, List.map_reverse, List.map_map, ← List.map_reverse]
    congr 1
    · funext q; funext t; simp [lpColN, Matrix.col, Matrix.transpose, q.isLt]
    · congr 1
      apply List.filter_congr
      intro q _
      simp [lpRowFlag, q.isLt]

end Lists

/-- Writing a column after the loaded ones. -/
theorem lpGather_append {d : ℕ} {μ μ' : ℕ → ℤ} {A : ℕ} (L : List (Fin d → ZMod 2))
    (w : Fin d → ZMod 2) (hL : L.length < d)
    (h : SelectorGoodBinaryMatrixLoaded μ A (lpGatherMatrix L))
    (hw : ∀ t (ht : t < d), μ' (A+t*d+L.length) = ((w ⟨t, ht⟩).val : ℤ))
    (hrest : ∀ t < d, ∀ c < d, c ≠ L.length → μ' (A+t*d+c) = μ (A+t*d+c)) :
    SelectorGoodBinaryMatrixLoaded μ' A (lpGatherMatrix (L ++ [w])) := by
  intro t c
  by_cases hc : c.val = L.length
  · rw [hc, hw t.val t.isLt]
    simp [lpGatherMatrix, hc]
  · rw [hrest t.val t.isLt c.val c.isLt hc, h t c]
    simp only [lpGatherMatrix, List.length_append, List.length_singleton]
    by_cases hlt : c.val < L.length
    · rw [dif_pos hlt, dif_pos (by omega), List.getElem_append_left hlt]
    · rw [dif_neg hlt, dif_neg (by omega)]

theorem lpCell_ne {d t t' c c' : ℕ} (hc : c < d) (hc' : c' < d) (hne : c ≠ c') :
    t*d+c ≠ t'*d+c' := by
  intro h
  have h1 : (t*d+c) % d = c := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  have h2 : (t'*d+c') % d = c' := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc']
  rw [h] at h1
  omega

theorem lpCell_lt {d t c : ℕ} (ht : t < d) (hc : c < d) : t*d+c < d*d := by
  have : t*d+d ≤ d*d := by
    have := Nat.mul_le_mul_right d (show t+1 ≤ d from ht)
    rw [Nat.add_mul, one_mul] at this; exact this
  omega

theorem lpZMod_val (x : ℕ) : (((x % 2 : ℕ) : ZMod 2).val : ℤ) = ((x % 2 : ℕ) : ℤ) := by
  rw [ZMod.val_natCast, Nat.mod_mod]


theorem frame_setLocal_get (l : List ℤ) (x y : ℕ) (z : ℤ) :
    (setLocal l x z)[y]?.getD 0 = if y = x then z else l[y]?.getD 0 := by
  have := congrFun (update_frame_setLocal l x z) y
  simp only [frame, Function.update_apply, List.getD_eq_getElem?_getD] at this
  rw [← this]

/-- Side conditions over abstract locals. -/
macro "lq_side" " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| ((try simp only [frame, List.getD_eq_getElem?_getD] at *); simp [Limits.Addr, abs_le, -abs_mul, Expr.Safe, Cond.Safe, Cond.Holds, Expr.val,
    Op.eval, OracleNativeExpressionReads, OracleNativeConditionReads, Function.update_apply,
    Expr.cost, Cond.cost, frame_setLocal_get, $ts,*] <;> omega))

section Load
variable {lim : Limits}

theorem lp_load_gives {σ : State} {e : Expr} {addr : ℕ} {z : ℤ} (he : e.Gives lim σ addr)
    (ha : addr < lim.space) (hz : σ.mem addr = z) : (M e).Gives lim σ z :=
  ⟨by simp only [M, Expr.Safe, Limits.Addr, he.1, he.2, true_and]; omega,
   by simp only [M, Expr.val, he.2, Int.toNat_natCast, hz]⟩

theorem lp_load_reads {σ : State} {r : Set ℤ} {e : Expr} {addr : ℕ}
    (hr : OracleNativeExpressionReads σ r e) (hv : e.val σ = addr) (hl : (addr : ℤ) ∈ r) :
    OracleNativeExpressionReads σ r (M e) := by
  simp only [M, OracleNativeExpressionReads]
  exact ⟨hr, hv ▸ hl⟩

end Load

/-- The column loop `for t < d: A[t*d+c] := src t`. -/
theorem lpColLoop {lim : Limits} {P : Program} {dp : ℕ} {lb : List ℤ} {μb : ℕ → ℤ}
    {r0 : Set ℤ} {ae se : Expr} {T : ℕ}
    (d A c : ℕ) (src : ℕ → ℕ) (w : ℕ → ℤ)
    (hd : frame lb 0 = d) (hdw : (d : ℤ) ≤ lim.word) (hc : c < d) (hspace : A+d*d ≤ lim.space)
    (hae : ∀ l μ (t : ℕ), t < d → frame l 11 = t → (∀ x, x ≠ 11 → frame l x = frame lb x) →
      ae.Gives lim ⟨frame l, μ⟩ (A+t*d+c) ∧ ∀ r, OracleNativeExpressionReads ⟨frame l, μ⟩ r ae)
    (hse : ∀ l μ (t : ℕ), t < d → frame l 11 = t → (∀ x, x ≠ 11 → frame l x = frame lb x) →
      se.Gives lim ⟨frame l, μ⟩ (src t) ∧ ∀ r, OracleNativeExpressionReads ⟨frame l, μ⟩ r se)
    (hsrc : ∀ t < d, src t < A ∨ A+d*d ≤ src t) (hsrcS : ∀ t < d, src t < lim.space)
    (hw : ∀ t < d, μb (src t) = w t) (hlive : ∀ t < d, ((src t : ℕ) : ℤ) ∈ r0)
    (hcost : ae.cost+(M se).cost+1 ≤ 20)
    (hT : d*(1+20+7)+1+5 ≤ T) :
    IEnds lim P dp (Stmt.for 11 (v 0) (.store ae (M se))) ⟨frame lb, μb⟩ r0 T fun σ r' =>
      ∃ l μ', σ = ⟨frame l, μ'⟩ ∧ (∀ x, x ≠ 11 → frame l x = frame lb x) ∧
        (∀ t < d, μ' (A+t*d+c) = w t) ∧ (∀ z, (∀ t < d, z ≠ A+t*d+c) → μ' z = μb z) ∧ r0 ⊆ r' := by
  have hcell : ∀ t < d, A+t*d+c < A+d*d := fun t ht => by
    have := lpCell_lt (c := c) ht hc; omega
  refine IEnds.forFrame (fun u l μ r => (∀ x, x ≠ 11 → frame l x = frame lb x) ∧
      (∀ t < u, μ (A+t*d+c) = w t) ∧ (∀ z, (∀ t < u, z ≠ A+t*d+c) → μ z = μb z) ∧ r0 ⊆ r)
    d 20 ⟨fun x hx => by rw [← update_frame_setLocal, Function.update_of_ne hx],
      fun t ht => by omega, fun z _ => rfl, le_rfl⟩ ?_ ?_ ?_ hdw (by simp [Expr.cost]; omega)
  · rintro t l μ r ht hl ⟨gl, gw, gz, gr⟩
    obtain ⟨ha1, ha2⟩ := hae l μ t ht hl gl
    obtain ⟨hs1, hs2⟩ := hse l μ t ht hl gl
    have hsv : μ (src t) = w t := by
      rw [gz _ fun t' ht' => ?_, hw t ht]
      have := hcell t' (by omega)
      rcases hsrc t ht with h1 | h1 <;> omega
    refine IEnds.storeTo (A+t*d+c) (w t) ⟨ha1, lp_load_gives hs1 (hsrcS t ht) hsv,
      by have := hcell t ht; omega⟩ (ha2 r) (lp_load_reads (hs2 r) hs1.2 (gr (hlive t ht)))
      hcost ⟨l, _, rfl, hl, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [← update_frame_setLocal, Function.update_apply, if_neg hx]
      exact gl x hx
    · intro t' ht'
      by_cases he : t' = t
      · subst he; simp
      · rw [Function.update_of_ne]
        · exact gw t' (by omega)
        · intro hh
          have : t'*d+c = t*d+c := by omega
          have : t' * d = t * d := by omega
          rcases Nat.eq_zero_or_pos d with hd0 | hd0
          · omega
          · exact he (Nat.eq_of_mul_eq_mul_right hd0 this)
    · intro z hz
      rw [Function.update_of_ne (hz t (by omega))]
      exact gz z fun t' ht' => hz t' (by omega)
    · exact gr.trans (Set.subset_insert _ _)
  · rintro l μ r ⟨gl, gw, gz, gr⟩
    exact ⟨l, μ, rfl, gl, gw, gz, gr⟩
  · rintro u l μ r hu ⟨gl, -⟩
    refine ⟨trivial, ?_, trivial⟩
    simp only [Expr.val]
    rw [gl 0 (by decide), hd]

theorem lp_cond_flag {l : List ℤ} {μ : ℕ → ℤ} {f : Bool} (h10 : frame l 10 = if f then 1 else 0) :
    Cond.Holds ⟨frame l, μ⟩ (v 10 =' k 1) ↔ f = true := by
  simp only [Cond.Holds, Expr.val]
  rw [h10]
  cases f <;> simp

theorem lp_reads_regs {σ : State} {r : Set ℤ} (args : List Expr)
    (h : args.all oracleNativeRegisterExpr = true) : ∀ e ∈ args, OracleNativeExpressionReads σ r e :=
  fun e he => reads_reg (List.all_eq_true.mp h e he)

/-- The column loop finishes a column write. -/
theorem lpColDone {d A : ℕ} {μb μ' : ℕ → ℤ} (L : List (Fin d → ZMod 2)) (w : Fin d → ZMod 2)
    (hL : L.length < d) (h : SelectorGoodBinaryMatrixLoaded μb A (lpGatherMatrix L))
    (hw : ∀ t (ht : t < d), μ' (A+t*d+L.length) = ((w ⟨t, ht⟩).val : ℤ))
    (hz : ∀ z, (∀ t < d, z ≠ A+t*d+L.length) → μ' z = μb z) :
    SelectorGoodBinaryMatrixLoaded μ' A (lpGatherMatrix (L ++ [w])) :=
  lpGather_append L w hL h hw fun t _ c hc hne => hz _ fun t' _ he => by
    have := lpCell_ne (t := t) (t' := t') hc hL hne
    omega

theorem lpCol_outside {d A z c : ℕ} (hc : c < d) (hz : z < A ∨ A+d*d ≤ z) :
    ∀ t < d, z ≠ A+t*d+c := fun t ht => by
  have := lpCell_lt ht hc; omega

/-- The gather loop invariant. -/
def lpGInv {d W F : ℕ} (S' : Fin F → Finset (Fin W)) (T : Matrix (Fin d) (Fin W) (ZMod 2))
    (j : Fin W) (a : ℕ) (i : Fin F) (rb cp dst V A : ℕ) (μ : ℕ → ℤ) (r : Set ℤ)
    (Lk : List (Fin d → ZMod 2)) (l : List ℤ) (μ' : ℕ → ℤ) (r' : Set ℤ) : Prop :=
  frame l 0 = d ∧ frame l 1 = W ∧ frame l 2 = rb ∧ frame l 3 = cp ∧ frame l 4 = dst ∧
    frame l 5 = j.val ∧ frame l 6 = V ∧ frame l 7 = A ∧
    frame l 9 = (Lk.length : ℤ) ∧
    SelectorGoodBinaryMatrixLoaded μ' A (lpGatherMatrix Lk) ∧
    (∀ z, (z < A ∨ A+d*d ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧ oracleLightDenseSpan r' A (d*d)

theorem lpGInv_setLocal {d W F : ℕ} {S' : Fin F → Finset (Fin W)}
    {T : Matrix (Fin d) (Fin W) (ZMod 2)} {j : Fin W} {a : ℕ} {i : Fin F} {rb cp dst V A : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} {k : List (Fin d → ZMod 2)} {l : List ℤ} {μ' : ℕ → ℤ} {r' : Set ℤ}
    {x : ℕ} (z : ℤ)
    (h : lpGInv S' T j a i rb cp dst V A μ r k l μ' r') (hx : x = 8 ∨ 9 < x) :
    lpGInv S' T j a i rb cp dst V A μ r k (setLocal l x z) μ' r' := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g9, rest⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rest⟩ <;>
    rw [← update_frame_setLocal, Function.update_of_ne (by omega)] <;> assumption

theorem lpGather_spec : LpGatherSpec := by
  refine ⟨200, ?_⟩
  intro lim P b hInst dep d W F tab dst V A comp S T j a i μ r hDep hSpace hOne hdW ha hDst hTab
    hVA hA hTabH hTabL hMat hMatL hCand hCandL hLd
  have hb : P[b+5]? = some (lpGatherBody b) := by rw [locPassLib_at hInst 5 (by norm_num)]; rfl
  have hFill : P[b+12]? = some fillBody := by rw [locPassLib_at hInst 12 (by norm_num)]; rfl
  set S' := locPassSubsets S comp with hS'
  have hjW := j.isLt
  have hiF := i.isLt
  have hiW : i.val*W+W ≤ W*F := by
    have := Nat.mul_le_mul_right W (show i.val+1 ≤ F from i.isLt)
    rw [Nat.add_mul, one_mul] at this; rw [Nat.mul_comm W F]; omega
  have hWF : W ≤ W*F := Nat.le_mul_of_pos_right _ (by omega)
  have hflag : ∀ q < W, μ (tab+i.val*W+q) = if lpRowFlag S i q then 1 else 0 :=
    fun q hq => lpTab_flag hTabH i q hq
  have hflagL : ∀ q < W, ((tab+i.val*W+q : ℕ) : ℤ) ∈ r := fun q hq => by
    have := hTabL (i.val*W+q) (by omega) (by push_cast; omega)
    push_cast at this ⊢; convert this using 1; ring
  have hlen : ∀ k ≤ j.val, (lpLp S' T j a i k).length ≤ d := fun k hk =>
    (lpLp_mono S' T j a i k j.val hk le_rfl).trans (by rw [lpLp_full]; exact hLd)
  have hdd : d*d ≤ W*W := Nat.mul_le_mul hdW hdW
  have hjd : j.val*d ≤ W*W := Nat.mul_le_mul hjW.le hdW
  have hWsq : (W+1)^2 = W*W+2*W+1 := by ring
  have hJ : j.val*(1+(30*d+80)+7)+1+5 = 30*(j.val*d)+88*j.val+6 := by ring
  have hdw : (d : ℤ) ≤ lim.word := by omega
  have hddA : (((d*d : ℕ)) : ℤ) = (d : ℤ)*(d : ℤ) := by push_cast; ring
  have hiWz : (((i.val*W : ℕ)) : ℤ) = (i.val : ℤ)*(W : ℤ) := by push_cast; ring
  refine IMeets.of_body hb ?_
  unfold lpGatherBody
  refine IEnds.callToThen (fill_imeets (d := dep+1) (dst := A) (n := d*d) (x := 0) (r := r) hFill
    hSpace (by omega)) (by lq_side []) (lp_reads_regs _ rfl) (by omega)
    (by simp [Expr.cost, fillTime]; omega) ?_
  rintro ret μ1 r1 ⟨hz1, hS1, hr1, hd1⟩
  have hμ1 : ∀ z, (z < A ∨ A+d*d ≤ z) → μ1 z = μ z := fun z hz => hS1 z hz
  refine IEnds.setToThen 0 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost, fillTime]; omega) ?_
  refine IEnds.setToThen (if lpRowFlag S i j.val then 1 else 0)
    (lp_load_gives (addr := tab+i.val*W+j.val) (by lq_side []) (by omega)
      (by show μ1 _ = _; rw [hμ1 _ (by omega), hflag _ hjW]))
    (lp_load_reads (addr := tab+i.val*W+j.val) (reads_reg rfl) (by lq_side []) (hr1 (hflagL _ hjW)))
    (by simp [Expr.cost, fillTime]; omega) ?_
  refine IEnds.lpCompl comp (lpRowFlag S i j.val) hOne (by lq_side []) (by lq_side [])
    (by simp [Expr.cost, fillTime]; omega) ?_
  rw [lpRowFlag_comp S comp i j.val hjW, ← hS']
  -- column 0: the candidate
  refine IEnds.seq (4+(d*(1+20+7)+1+5)+3) (Q₁ := fun σ r' => ∃ l μ', σ = ⟨frame l, μ'⟩ ∧
      lpGInv S' T j a i (tab+i.val*W) comp.toNat dst V A μ r (lpLp S' T j a i 0) l μ' r') ?_ ?_
    (by simp [Expr.cost, fillTime]; omega)
  · have hLp0 : lpLp S' T j a i 0 = if lpRowFlag S' i j.val then [locCandidate d a] else [] := by
      simp [lpLp, lpG]
    have hLoad0 : SelectorGoodBinaryMatrixLoaded μ1 A
        (lpGatherMatrix ([] : List (Fin d → ZMod 2))) := fun t c => by
      have := lpCell_lt t.isLt c.isLt
      simp only [lpGatherMatrix, List.length_nil, Nat.not_lt_zero, dite_false, ZMod.val_zero,
        Nat.cast_zero]
      rw [add_assoc]; exact hz1 _ this
    refine IEnds.ite (by lq_side []) (condReads_reg rfl rfl).2 (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost] <;> omega)
    · have hf : lpRowFlag S' i j.val = true :=
        (lp_cond_flag (f := lpRowFlag S' i j.val) (by
          simp only [frame, List.getD_eq_getElem?_getD]; simp [frame_setLocal_get])).mp hc
      have h0d : 0 < d := by
        have := hlen 0 (by omega); rw [hLp0, if_pos hf] at this; simp at this; omega
      refine IEnds.seq (d*(1+20+7)+1+5) (lpColLoop
        d A 0 (fun t => V+t) (fun t => ((a / 2^(d-1-t) % 2 : ℕ) : ℤ)) (by lq_side []) hdw h0d
        (by omega) (fun l μ t ht h11 hl => ⟨?_, fun _ => reads_reg rfl⟩)
        (fun l μ t ht h11 hl => ⟨?_, fun _ => reads_reg rfl⟩) (fun t ht => by omega)
        (fun t ht => by omega) (fun t ht => by rw [hμ1 _ (by omega)]; exact hCand t ht)
        (fun t ht => hr1 (by have := hCandL t (by omega) (by exact_mod_cast ht); push_cast; exact this))
        (by simp [Expr.cost]) le_rfl) ?_
        (by simp [Cond.cost, Expr.cost]; omega)
      · have := lpCell_lt ht h0d
        have h7 := hl 7 (by decide); have h0 := hl 0 (by decide)
        have hm : ((t*d : ℕ) : ℤ) = (t : ℤ)*(d : ℤ) := by push_cast; ring
        lq_side [h11, h7, h0]
      · have h6 := hl 6 (by decide)
        lq_side [h11, h6]
      · rintro σ r' ⟨l, μ', rfl, gl, gw, gz, gr⟩
        refine IEnds.setTo 1 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
        refine ⟨_, μ', rfl, ?_⟩
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hr1.trans gr,
          fun z hz hl => gr (hd1 z hz hl)⟩
        · have := gl 0 (by decide); lq_side [this]
        · have := gl 1 (by decide); lq_side [this]
        · have := gl 2 (by decide); lq_side [this]
        · have := gl 3 (by decide); lq_side [this]
        · have := gl 4 (by decide); lq_side [this]
        · have := gl 5 (by decide); lq_side [this]
        · have := gl 6 (by decide); lq_side [this]
        · have := gl 7 (by decide); lq_side [this]
        · rw [hLp0, if_pos hf]; lq_side []
        · rw [hLp0, if_pos hf]
          have := lpColDone (μb := μ1) (μ' := μ') [] (locCandidate d a) (by simpa using h0d) hLoad0
            (fun t ht => by
              simp only [List.length_nil]; rw [gw t ht]
              simp only [locCandidate]; rw [lpZMod_val])
            (fun z hz => gz z (by simpa using hz))
          simpa using this
        · intro z hz
          rw [gz z (lpCol_outside h0d hz), hμ1 z hz]
    · have hf : lpRowFlag S' i j.val = false := by
        have := (lp_cond_flag (f := lpRowFlag S' i j.val) (by
          simp only [frame, List.getD_eq_getElem?_getD]; simp [frame_setLocal_get])).not.mp hc
        simpa using this
      have hL0 : lpLp S' T j a i 0 = [] := by
        rw [hLp0, if_neg (show ¬ (lpRowFlag S' i j.val = true) by simp [hf])]
      refine IEnds.skip ⟨_, μ1, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hμ1, hr1, hd1⟩
      all_goals try rw [hL0]
      all_goals try lq_side []
      exact hLoad0
  · rintro σ r' ⟨l, μ', rfl, hI⟩
    have hT1 := hI.2.2.2.2.2.2.2.2.2.2.2.1
    refine IEnds.seq (j.val*(1+(30*d+80)+7)+1+5) (Q₁ := fun σ r'' => ∃ l μ'', σ = ⟨frame l, μ''⟩ ∧
        lpGInv S' T j a i (tab+i.val*W) comp.toNat dst V A μ r (lpLp S' T j a i j.val) l μ'' r'')
      (IEnds.forFrame (fun k => lpGInv S' T j a i (tab+i.val*W) comp.toNat dst V A μ r
          (lpLp S' T j a i k)) j.val (30*d+80)
        (lpGInv_setLocal 0 hI (by omega)) ?_ (fun l μ r h => ⟨l, μ, rfl, h⟩) ?_ (by omega)
        (by simp [Expr.cost])) ?_ (by simp [Expr.cost, fillTime]; omega)
    · rintro k l μk rk hk h12 ⟨g0, g1, g2, g3, g4, g5, g6, g7, g9, gL, gout, gr, gd⟩
      set q := j.val-1-k with hq
      have hqj : q < j.val := by omega
      have hqW : q < W := by omega
      refine IEnds.setToThen (q : ℤ) (by lq_side [g5, h12]) (reads_reg rfl)
        (by simp [Expr.cost]) ?_
      refine IEnds.setToThen (if lpRowFlag S i q then 1 else 0)
        (lp_load_gives (addr := tab+i.val*W+q) (by lq_side [g2]) (by omega)
          (by show μk _ = _; rw [gout _ (by omega), hflag _ hqW]))
        (lp_load_reads (addr := tab+i.val*W+q) (reads_reg rfl) (by lq_side [g2])
          (gr (hflagL _ hqW)))
        (by simp [Expr.cost]) ?_
      refine IEnds.lpCompl comp (lpRowFlag S i q) hOne (by lq_side [g3]) (by lq_side [])
        (by simp [Expr.cost] <;> omega) ?_
      rw [lpRowFlag_comp S comp i q hqW, ← hS']
      have hsucc := lpLp_succ S' T j a i k hk
      rw [← hq] at hsucc
      refine IEnds.ite (by lq_side []) (condReads_reg rfl rfl).2 (fun hc => ?_) (fun hc => ?_)
        (by simp [Cond.cost, Expr.cost] <;> omega)
      · have hf : lpRowFlag S' i q = true :=
          (lp_cond_flag (f := lpRowFlag S' i q) (by
            simp only [frame, List.getD_eq_getElem?_getD]; simp [frame_setLocal_get])).mp hc
        rw [if_pos hf] at hsucc
        have hlt : (lpLp S' T j a i k).length < d := by
          have := hlen (k+1) (by omega); rw [hsucc, List.length_append] at this; simp at this
          omega
        set c := (lpLp S' T j a i k).length with hcdef
        refine IEnds.seq (d*(1+20+7)+1+5) (lpColLoop d A c (fun t => dst+t*W+q)
          (fun t => if h : t < d then ((lpColN T q ⟨t, h⟩).val : ℤ) else 0) (by lq_side [g0])
          hdw hlt (by omega) (fun l μ t ht h11 hl => ⟨?_, fun _ => reads_reg rfl⟩)
          (fun l μ t ht h11 hl => ⟨?_, fun _ => reads_reg rfl⟩) (fun t ht => ?_)
          (fun t ht => ?_) (fun t ht => ?_) (fun t ht => gr (hMatL t ht q hqj))
          (by simp [Expr.cost]) le_rfl) ?_ (by simp [Cond.cost, Expr.cost]; omega)
        · have := lpCell_lt ht hlt
          have h7 := hl 7 (by decide); have h0 := hl 0 (by decide); have h9 := hl 9 (by decide)
          have hm : ((t*d : ℕ) : ℤ) = (t : ℤ)*(d : ℤ) := by push_cast; ring
          lq_side [h11, h7, h0, h9, g7, g0, g9]
        · have h4 := hl 4 (by decide); have h1 := hl 1 (by decide); have h13 := hl 13 (by decide)
          have := lpCell_lt (d := W) (show t < W by omega) hqW
          have : t*W+q < d*W := by
            have := Nat.mul_le_mul_right W (show t+1 ≤ d from ht)
            rw [Nat.add_mul, one_mul] at this; omega
          have hm : ((t*W : ℕ) : ℤ) = (t : ℤ)*(W : ℤ) := by push_cast; ring
          lq_side [h11, h4, h1, h13, g4, g1]
        · have : t*W+q < d*W := by
            have := Nat.mul_le_mul_right W (show t+1 ≤ d from ht)
            rw [Nat.add_mul, one_mul] at this; omega
          omega
        · have : t*W+q < d*W := by
            have := Nat.mul_le_mul_right W (show t+1 ≤ d from ht)
            rw [Nat.add_mul, one_mul] at this; omega
          omega
        · have : t*W+q < d*W := by
            have := Nat.mul_le_mul_right W (show t+1 ≤ d from ht)
            rw [Nat.add_mul, one_mul] at this; omega
          rw [gout _ (by omega), dif_pos ht, hMat ⟨t, ht⟩ ⟨q, hqW⟩ hqj]
          simp [lpColN, hqW]
        · rintro σ r'' ⟨l', μ', rfl, gl, gw, gz, gr'⟩
          refine IEnds.setTo ((c : ℤ)+1) (by have := gl 9 (by decide); lq_side [this, g9])
            (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
          refine ⟨_, μ', rfl, by have := gl 12 (by decide); lq_side [this, h12], ?_⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, gr.trans gr',
            fun z hz hl => gr' (gd z hz hl)⟩
          · have := gl 0 (by decide); lq_side [this, g0]
          · have := gl 1 (by decide); lq_side [this, g1]
          · have := gl 2 (by decide); lq_side [this, g2]
          · have := gl 3 (by decide); lq_side [this, g3]
          · have := gl 4 (by decide); lq_side [this, g4]
          · have := gl 5 (by decide); lq_side [this, g5]
          · have := gl 6 (by decide); lq_side [this, g6]
          · have := gl 7 (by decide); lq_side [this, g7]
          · rw [hsucc]; lq_side [hcdef]
          · rw [hsucc]
            exact lpColDone (μb := μk) _ (lpColN T q) hlt gL
              (fun t ht => by rw [← hcdef, gw t ht, dif_pos ht])
              (fun z hz => gz z (by rw [hcdef]; exact hz))
          · intro z hz
            rw [gz z (lpCol_outside hlt hz), gout z hz]
      · have hf : lpRowFlag S' i q = false := by
          have := (lp_cond_flag (f := lpRowFlag S' i q) (by
            simp only [frame, List.getD_eq_getElem?_getD]; simp [frame_setLocal_get])).not.mp hc
          simpa using this
        rw [if_neg (show ¬ (lpRowFlag S' i q = true) by simp [hf]), List.append_nil] at hsucc
        refine IEnds.skip ⟨_, μk, rfl, by lq_side [h12], ?_⟩
        rw [hsucc]
        refine lpGInv_setLocal _ ?_ (by omega)
        refine lpGInv_setLocal _ ?_ (by omega)
        refine lpGInv_setLocal _ ?_ (by omega)
        refine lpGInv_setLocal _ ?_ (by omega)
        exact ⟨g0, g1, g2, g3, g4, g5, g6, g7, g9, gL, gout, gr, gd⟩
    · rintro k l μk rk hk ⟨g0, g1, g2, g3, g4, g5, -⟩
      exact ⟨by lq_side [g5], by simp only [Expr.val]; exact g5, reads_reg rfl⟩
    · rintro σ r'' ⟨l, μ'', rfl, g0, g1, g2, g3, g4, g5, g6, g7, g9, gL, gout, gr, gd⟩
      refine IEnds.setTo 0 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
      refine ⟨by rw [← lpLp_full]; exact gL, fun z hz => gout z hz, gr, gd⟩

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Bignum procedures of the locator pass: `add`, `shiftedAdd`, `compare`

The bodies are the existing `selectorLocatorScoreAddBody`, `selectorLocatorShiftedScoreAddBody`
and `selectorLocatorScoreCompareBody`. Their `Meets` proofs are bridged to `IMeets` with
initialized lemmas proved here, and restated on canonical binary representations (`BnHolds`).
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

/-! ## Binary digits -/

theorem lpPrefix_digits (x len : ℕ) :
    selectorLocatorScorePrefix 2 (fun t => x / 2^t % 2) len = x % 2^len := by
  induction len with
  | zero => simp [selectorLocatorScorePrefix, Nat.mod_one]
  | succ n ih =>
    unfold selectorLocatorScorePrefix at ih ⊢
    rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]
    ring

theorem lpPrefix_lt (f : ℕ → ℕ) (len : ℕ) (hf : ∀ t < len, f t < 2) :
    selectorLocatorScorePrefix 2 f len < 2^len :=
  selectorLocatorScorePrefix_lt 2 f len hf

theorem lpPrefix_digit (f : ℕ → ℕ) (len : ℕ) (hf : ∀ t < len, f t < 2) :
    ∀ t < len, selectorLocatorScorePrefix 2 f len / 2^t % 2 = f t := by
  induction len with
  | zero => intro t ht; omega
  | succ n ih =>
    intro t ht
    have hP := lpPrefix_lt f n (fun i hi => hf i (by omega))
    have hsplit : selectorLocatorScorePrefix 2 f (n+1) =
        selectorLocatorScorePrefix 2 f n + f n * 2^n := by
      unfold selectorLocatorScorePrefix; rw [Finset.sum_range_succ]
    rw [hsplit]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | rfl
    · obtain ⟨c, hc⟩ : ∃ c, n = t+(c+1) := ⟨n-t-1, by omega⟩
      have hpow : f n * 2^n = (f n * 2^c * 2) * 2^t := by
        rw [hc, pow_add, pow_succ]; ring
      rw [hpow, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right,
        ih (fun i hi => hf i (by omega)) t ht]
    · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hP, zero_add]
      exact Nat.mod_eq_of_lt (hf t ht)

/-- From the digit form of the existing specifications to `BnHolds`. -/
theorem lpBn_of_digits (μ : ℕ → ℤ) (base len : ℕ) (f : ℕ → ℕ) (hf : ∀ t < len, f t < 2)
    (hμ : ∀ t < len, μ (base+t) = (f t : ℤ)) :
    BnHolds μ base len (selectorLocatorScorePrefix 2 f len) :=
  ⟨lpPrefix_lt f len hf, fun t ht => by rw [hμ t ht, lpPrefix_digit f len hf t ht]⟩

theorem lpBn_value {μ : ℕ → ℤ} {base len x : ℕ} (h : BnHolds μ base len x) :
    selectorLocatorScorePrefix 2 (fun t => x / 2^t % 2) len = x := by
  rw [lpPrefix_digits, Nat.mod_eq_of_lt h.1]

theorem lpBn_digits {μ : ℕ → ℤ} {base len x : ℕ} (h : BnHolds μ base len x) :
    ∀ t < len, x / 2^t % 2 < 2 ∧ μ (base+t) = ((x / 2^t % 2 : ℕ) : ℤ) :=
  fun t ht => ⟨Nat.mod_lt _ (by norm_num), h.2 t ht⟩

theorem lpBn_live {r : Set ℤ} {base len : ℕ} (h : oracleLightDenseSpan r base len) :
    ∀ i < len, ((base+i : ℕ) : ℤ) ∈ r := fun i hi => by
  have := h i (by omega) (by omega); push_cast; exact this

/-! ## `add` -/

theorem lpAdd_initialized {lim : Limits} {P : Program} {d t dst src len : ℕ} {μ : ℕ → ℤ}
    {out : State} {r : Set ℤ}
    (h : Exec lim P d selectorLocatorScoreAddBody ⟨frame [dst, src, len], μ⟩ out t)
    (hD : ∀ i < len, ((dst+i : ℕ) : ℤ) ∈ r) (hS : ∀ i < len, ((src+i : ℕ) : ℤ) ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d selectorLocatorScoreAddBody
      ⟨frame [dst, src, len], μ⟩ out t r r' ∧ r ⊆ r' := by
  unfold selectorLocatorScoreAddBody at h ⊢
  cases h with | seq hFor hRet =>
  obtain ⟨ready, hT, hInv⟩ := oracleNativeFor_initialized (m := len) (r := r) (v 2) _
    (fun j σ live => σ.loc 4 = j ∧ σ.loc 0 = dst ∧ σ.loc 1 = src ∧ σ.loc 2 = len ∧ r ⊆ live)
    hFor (by simp [frame]) (by
      rintro i σ live ⟨h4, h0, h1, h2, -⟩
      exact ⟨h4, by simp [Expr.val, h2], trivial⟩) (by
      rintro j hj a b work live ⟨h4, h0, h1, h2, hr⟩ hBody
      have hDj : (v 0 +' v 4).val a ∈ live := by
        simp only [Expr.val, Op.eval, h0, h4]; exact_mod_cast hr (hD j hj)
      have hSj : (v 1 +' v 4).val a ∈ live := by
        simp only [Expr.val, Op.eval, h1, h4]; exact_mod_cast hr (hS j hj)
      have R1 : OracleNativeExpressionReads a live (M (v 0 +' v 4) +' M (v 1 +' v 4) +' v 3) :=
        ⟨⟨⟨⟨trivial, trivial⟩, hDj⟩, ⟨⟨trivial, trivial⟩, hSj⟩⟩, trivial⟩
      cases hBody with | seq h1' h2' =>
      cases h1' with | set hs1 =>
      cases h2' with
      | iteTrue hs hc h3 =>
        cases h3 with | seq h4' h5' =>
        cases h4' with | store ha he hA =>
        cases h5' with | set hs5 =>
        refine ⟨_, .seq (.set hs1 R1) (.iteTrue hs hc ⟨trivial, trivial⟩
          (.seq (.store ha he hA ⟨trivial, trivial⟩ trivial) (.set hs5 trivial))), ?_⟩
        refine ⟨by simp [Function.update_apply, Expr.val, Op.eval, h4], by
          simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
          by simp [Function.update_apply, h2], hr.trans (Set.subset_insert _ _)⟩
      | iteFalse hs hc h3 =>
        cases h3 with | seq h4' h5' =>
        cases h4' with | store ha he hA =>
        cases h5' with | set hs5 =>
        refine ⟨_, .seq (.set hs1 R1) (.iteFalse hs hc ⟨trivial, trivial⟩
          (.seq (.store ha he hA ⟨trivial, trivial⟩ ⟨trivial, trivial⟩) (.set hs5 trivial))), ?_⟩
        refine ⟨by simp [Function.update_apply, Expr.val, Op.eval, h4], by
          simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
          by simp [Function.update_apply, h2], hr.trans (Set.subset_insert _ _)⟩)
  cases hRet with | set hs =>
  exact ⟨ready, .seq hT (.set hs trivial), hInv.2.2.2.2⟩

theorem lpAdd_imeets {lim : Limits} {P : Program} {p d dst src len x y : ℕ} {μ : ℕ → ℤ}
    {r : Set ℤ} (hp : P[p]? = some selectorLocatorScoreAddBody)
    (hDst : dst+len ≤ lim.space) (hSrc : src+len ≤ lim.space) (hApart : Apart dst len src len)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hx : BnHolds μ dst len x) (hy : BnHolds μ src len y)
    (hD : ∀ i < len, ((dst+i : ℕ) : ℤ) ∈ r) (hS : ∀ i < len, ((src+i : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(dst : ℤ), src, len] μ r (selectorLocatorScoreAddTime len)
      fun ret μ' r' => ∃ c z : ℕ, ret = c ∧ c ≤ 1 ∧ BnHolds μ' dst len z ∧ z+2^len*c = x+y ∧
        SameOutside μ μ' dst len ∧ r ⊆ r' := by
  have hM := selectorLocatorScoreAdd_meets (d := d) (fun t => x / 2^t % 2) (fun t => y / 2^t % 2)
    hp hDst hSrc hApart hSpace hSmall (lpBn_digits hx) (lpBn_digits hy)
  refine (IMeets.of_meets (r := r) (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl ?_
  · intro body out t hb he
    rw [hp, Option.some.injEq] at hb
    subst hb
    exact lpAdd_initialized he hD hS
  · rintro ret μ' r' ⟨⟨hRet, hOut, hSame⟩, hr⟩
    set a : ℕ → ℕ := fun t => x / 2^t % 2
    set b' : ℕ → ℕ := fun t => y / 2^t % 2
    have hc := selectorLocatorCarry_le a b' len (fun t _ => Nat.mod_lt _ (by norm_num))
      (fun t _ => Nat.mod_lt _ (by norm_num))
    have hdig : ∀ t < len, selectorLocatorAddDigit a b' t < 2 :=
      fun t _ => Nat.mod_lt _ (by norm_num)
    refine ⟨_, _, hRet, hc, lpBn_of_digits μ' dst len _ hdig hOut, ?_, hSame, hr⟩
    have hv := selectorLocatorAdd_value a b' len
    rw [lpBn_value hx, lpBn_value hy] at hv
    exact hv

/-! ## `compare` -/

theorem lpCompare_initialized {lim : Limits} {P : Program} {d t left right len : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ}
    (h : Exec lim P d selectorLocatorScoreCompareBody ⟨frame [left, right, len], μ⟩ out t)
    (hL : ∀ i < len, ((left+i : ℕ) : ℤ) ∈ r) (hR : ∀ i < len, ((right+i : ℕ) : ℤ) ∈ r) :
    ∃ r', OracleNativeInitializedExec lim P d selectorLocatorScoreCompareBody
      ⟨frame [left, right, len], μ⟩ out t r r' ∧ r ⊆ r' := by
  unfold selectorLocatorScoreCompareBody at h ⊢
  cases h with | seq hFor hRet =>
  obtain ⟨ready, hT, hInv⟩ := oracleNativeFor_initialized (m := len) (r := r) (v 2) _
    (fun j σ live => σ.loc 4 = j ∧ σ.loc 0 = left ∧ σ.loc 1 = right ∧ σ.loc 2 = len ∧ r ⊆ live)
    hFor (by simp [frame]) (by
      rintro i σ live ⟨h4, h0, h1, h2, -⟩
      exact ⟨h4, by simp [Expr.val, h2], trivial⟩) (by
      rintro j hj a b work live ⟨h4, h0, h1, h2, hr⟩ hBody
      have hLj : (v 0 +' v 4).val a ∈ live := by
        simp only [Expr.val, Op.eval, h0, h4]; exact_mod_cast hr (hL j hj)
      have hRj : (v 1 +' v 4).val a ∈ live := by
        simp only [Expr.val, Op.eval, h1, h4]; exact_mod_cast hr (hR j hj)
      have C1 : OracleNativeConditionReads a live (M (v 0 +' v 4) <' M (v 1 +' v 4)) :=
        ⟨⟨⟨trivial, trivial⟩, hLj⟩, ⟨⟨trivial, trivial⟩, hRj⟩⟩
      have C2 : OracleNativeConditionReads a live (M (v 1 +' v 4) <' M (v 0 +' v 4)) :=
        ⟨⟨⟨trivial, trivial⟩, hRj⟩, ⟨⟨trivial, trivial⟩, hLj⟩⟩
      have hK : ∀ (b : State), (b.loc = a.loc ∨ b.loc = Function.update a.loc 3 (b.loc 3)) →
          (b.loc 4 = j ∧ b.loc 0 = left ∧ b.loc 1 = right ∧ b.loc 2 = len) := by
        rintro b (hb | hb) <;> rw [hb] <;> simp [Function.update_apply, h4, h0, h1, h2]
      cases hBody with
      | iteTrue hs hc h3 =>
        cases h3 with | set hs3 =>
        refine ⟨_, .iteTrue hs hc C1 (.set hs3 ⟨trivial, trivial⟩), ?_⟩
        refine ⟨by simp [Function.update_apply, Expr.val, Op.eval, h4], by
          simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
          by simp [Function.update_apply, h2], hr⟩
      | iteFalse hs hc h3 =>
        cases h3 with
        | iteTrue hs' hc' h4' =>
          cases h4' with | set hs4 =>
          refine ⟨_, .iteFalse hs hc C1 (.iteTrue hs' hc' C2 (.set hs4 trivial)), ?_⟩
          refine ⟨by simp [Function.update_apply, Expr.val, Op.eval, h4], by
            simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
            by simp [Function.update_apply, h2], hr⟩
        | iteFalse hs' hc' h4' =>
          cases h4'
          refine ⟨_, .iteFalse hs hc C1 (.iteFalse hs' hc' C2 .skip), ?_⟩
          refine ⟨by simp [Function.update_apply, Expr.val, Op.eval, h4], by
            simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
            by simp [Function.update_apply, h2], hr⟩)
  cases hRet with | set hs =>
  exact ⟨ready, .seq hT (.set hs trivial), hInv.2.2.2.2⟩

theorem lpCompare_imeets {lim : Limits} {P : Program} {p d left right len x y : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ} (hp : P[p]? = some selectorLocatorScoreCompareBody)
    (hLeft : left+len ≤ lim.space) (hRight : right+len ≤ lim.space)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hx : BnHolds μ left len x) (hy : BnHolds μ right len y)
    (hL : ∀ i < len, ((left+i : ℕ) : ℤ) ∈ r) (hR : ∀ i < len, ((right+i : ℕ) : ℤ) ∈ r) :
    IMeets lim P p d [(left : ℤ), right, len] μ r (selectorLocatorScoreCompareTime len)
      fun ret μ' r' => ret = selectorLocatorScoreComparison x y ∧ μ' = μ ∧ r ⊆ r' := by
  have hM := selectorLocatorScoreCompare_meets (d := d) (radix := 2) (fun t => x / 2^t % 2)
    (fun t => y / 2^t % 2) hp hLeft hRight hSpace (by omega) (by omega)
    (lpBn_digits hx) (lpBn_digits hy)
  refine (IMeets.of_meets (r := r) (Rl := fun _ r' => r ⊆ r') hM ?_).mono le_rfl ?_
  · intro body out t hb he
    rw [hp, Option.some.injEq] at hb
    subst hb
    exact lpCompare_initialized he hL hR
  · rintro ret μ' r' ⟨⟨hRet, hOut⟩, hr⟩
    rw [lpBn_value hx, lpBn_value hy] at hRet
    exact ⟨hRet, hOut, hr⟩

/-! ## `shiftedAdd` -/

theorem lpBit_low (A z s t : ℕ) (ht : t < s) : (A+2^s*z)/2^t%2 = A/2^t%2 := by
  obtain ⟨c, hc⟩ : ∃ c, s = t+(c+1) := ⟨s-t-1, by omega⟩
  have : 2^s*z = (2^c*z*2)*2^t := by rw [hc, pow_add, pow_succ]; ring
  rw [this, Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_right]

theorem lpBit_high (A z s t : ℕ) (hA : A < 2^s) (ht : s ≤ t) :
    (A+2^s*z)/2^t%2 = z/2^(t-s)%2 := by
  have : 2^t = 2^s*2^(t-s) := by rw [← pow_add, Nat.add_sub_cancel' ht]
  rw [this, ← Nat.div_div_eq_div_mul, mul_comm (2^s) z, Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt hA, zero_add]

/-- `Y[s..n) += X[0..n-s)`, as a value: `Y + 2^s·(X mod 2^(n-s))`. -/
theorem lpShiftedAdd_imeets {lim : Limits} {P : Program} {p pAdd d dst src len shift x y : ℕ}
    {μ : ℕ → ℤ} {r : Set ℤ}
    (hp : P[p]? = some (selectorLocatorShiftedScoreAddBody pAdd))
    (ha : P[pAdd]? = some selectorLocatorScoreAddBody) (hDepth : d < lim.depth)
    (hShift : shift ≤ len) (hDst : dst+len ≤ lim.space) (hSrc : src+len ≤ lim.space)
    (hApart : Apart dst len src len)
    (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hy : BnHolds μ dst len y) (hx : BnHolds μ src len x)
    (hD : ∀ i < len, ((dst+i : ℕ) : ℤ) ∈ r) (hS : ∀ i < len, ((src+i : ℕ) : ℤ) ∈ r)
    (hFit : y+2^shift*x < 2^len) :
    IMeets lim P p d [(dst : ℤ), src, len, shift] μ r (62*len+60)
      fun _ μ' r' => BnHolds μ' dst len (y+2^shift*x) ∧ SameOutside μ μ' dst len ∧ r ⊆ r' := by
  have hxs : x < 2^(len-shift) := by
    by_contra hc
    have : 2^shift*2^(len-shift) ≤ 2^shift*x := Nat.mul_le_mul_left _ (by omega)
    rw [← pow_add, Nat.add_sub_cancel' hShift] at this
    omega
  -- the suffix of `dst` from `shift`
  have hySuf : BnHolds μ (dst+shift) (len-shift) (y / 2^shift) := by
    refine ⟨?_, fun t ht => ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hShift]
      exact hy.1
    · rw [show dst+shift+t = dst+(shift+t) by omega, hy.2 (shift+t) (by omega),
        Nat.div_div_eq_div_mul, ← pow_add]
  have hxPre : BnHolds μ src (len-shift) x := ⟨hxs, fun t ht => hx.2 t (by omega)⟩
  have hAdd := lpAdd_imeets (d := d+1) (r := r) ha (by omega) (by omega)
    (by unfold Apart at *; omega) hSpace hSmall hySuf hxPre
    (fun i hi => by have := hD (shift+i) (by omega); rwa [show dst+(shift+i) = dst+shift+i by omega] at this)
    (fun i hi => hS i (by omega))
  refine IMeets.of_body hp ?_
  unfold selectorLocatorShiftedScoreAddBody
  refine IEnds.call (x := 0) (vals := [((dst+shift : ℕ) : ℤ), src, ((len-shift : ℕ) : ℤ)]) hAdd
    (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> lp_side []) ?_
    (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> exact reads_reg rfl) hDepth
    (by simp [selectorLocatorScoreAddTime, Expr.cost]; omega) ?_
  · simp [Expr.val, Op.eval, frame]; omega
  · rintro ret μ' r' ⟨c, z, -, hc, hz, hval, hSame, hr⟩
    -- no carry: the total fits
    have hylo : y = y % 2^shift + 2^shift*(y / 2^shift) := (Nat.mod_add_div y _).symm
    have hc0 : c = 0 := by
      by_contra hne
      have h1 : 2^(len-shift) ≤ y / 2^shift + x := by
        have : 2^(len-shift)*1 ≤ 2^(len-shift)*c := Nat.mul_le_mul_left _ (by omega)
        omega
      have h2 : 2^shift*2^(len-shift) ≤ 2^shift*(y/2^shift+x) := Nat.mul_le_mul_left _ h1
      rw [← pow_add, Nat.add_sub_cancel' hShift, mul_add] at h2
      have := Nat.mul_div_le y (2^shift)
      omega
    subst hc0
    simp only [mul_zero, add_zero] at hval
    have key : y+2^shift*x = y%2^shift+2^shift*z := by
      rw [hval, mul_add]; omega
    have hmod : y%2^shift < 2^shift := Nat.mod_lt _ (by positivity)
    refine ⟨⟨hFit, fun t ht => ?_⟩, fun w hw => ?_, hr⟩
    · show μ' (dst+t) = _
      rw [key]
      by_cases hts : t < shift
      · rw [hSame (dst+t) (by unfold Outside; omega), hy.2 t ht, lpBit_low _ _ _ _ hts]
        have h := lpBit_low (y%2^shift) (y/2^shift) shift t hts
        rw [← hylo] at h
        rw [h]
      · have := hz.2 (t-shift) (by omega)
        rw [show dst+shift+(t-shift) = dst+t by omega] at this
        rw [this, lpBit_high _ _ _ _ hmod (by omega)]
    · exact hSame w (by unfold Outside at *; omega)

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `mul` and `term` of the locator pass
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

theorem lpBn_zero {μ : ℕ → ℤ} {base len : ℕ} (h : ∀ i < len, μ (base+i) = 0) :
    BnHolds μ base len 0 :=
  ⟨by positivity, fun t ht => by rw [h t ht]; simp⟩

theorem lpBn_congr {μ μ' : ℕ → ℤ} {base len x : ℕ} (h : BnHolds μ base len x)
    (he : ∀ i < len, μ' (base+i) = μ (base+i)) : BnHolds μ' base len x :=
  ⟨h.1, fun t ht => by rw [he t ht, h.2 t ht]⟩

theorem lpPow_bit (s t : ℕ) : 2^s / 2^t % 2 = if t = s then 1 else 0 := by
  rcases lt_trichotomy t s with h | rfl | h
  · obtain ⟨c, rfl⟩ : ∃ c, s = t+(c+1) := ⟨s-t-1, by omega⟩
    rw [pow_add, Nat.mul_div_cancel_left _ (by positivity), pow_succ]
    simp <;> omega
  · simp
  · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) h)]; simp <;> omega

theorem lpMul_imeets {lim : Limits} {P : Program} {b : ℕ} (hInst : Installed P b (locPassLib b))
    {dep X Y n d c x : ℕ} {μ : ℕ → ℤ} {r : Set ℤ}
    (hDep : dep+3 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 3 ≤ lim.word)
    (hcd : c < d) (hdn : d ≤ n) (hXY : X+n ≤ Y) (hY : Y+n ≤ lim.space)
    (hx : BnHolds μ X n x) (hXl : oracleLightDenseSpan r X n) (hfit : x*(2^d-2^c) < 2^n) :
    IMeets lim P (b+7) dep [(X : ℤ), Y, n, d, c] μ r (100*((d+1)*(n+1)))
      fun _ μ' r' => BnHolds μ' X n (x*(2^d-2^c)) ∧
        (∀ z, (z < X ∨ Y+n ≤ z) → μ' z = μ z) ∧ r ⊆ r' ∧ oracleLightDenseSpan r' X n := by
  have hb : P[b+7]? = some (lpMulBody b) := by rw [locPassLib_at hInst 7 (by norm_num)]; rfl
  have hFill : P[b+12]? = some fillBody := by rw [locPassLib_at hInst 12 (by norm_num)]; rfl
  have hCopy : P[b+13]? = some copyBody := by rw [locPassLib_at hInst 13 (by norm_num)]; rfl
  have hSh : P[b+9]? = some (selectorLocatorShiftedScoreAddBody (b+10)) := by
    rw [locPassLib_at hInst 9 (by norm_num)]; rfl
  have hAdd : P[b+10]? = some selectorLocatorScoreAddBody := by
    rw [locPassLib_at hInst 10 (by norm_num)]; rfl
  have hpc : 2^c ≤ 2^d := Nat.pow_le_pow_right (by norm_num) hcd.le
  have hnW : (n : ℤ) ≤ lim.word := by omega
  have hTot : 100*((d+1)*(n+1)) = 100*(d*n)+100*d+100*n+100 := by ring
  have hLoopT : (d-c)*((v 3 -' v 4).cost+(62*n+68)+7)+(v 3 -' v 4).cost+5 ≤ 62*(d*n)+78*d+8 := by
    simp only [Expr.cost]
    have : (d-c)*(1+1+1+(62*n+68)+7) ≤ d*(62*n+78) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  refine IMeets.of_body hb ?_
  unfold lpMulBody
  refine IEnds.callToThen (fill_imeets (d := dep+1) (dst := Y) (n := n) (x := 0) (r := r) hFill hSpace (by omega))
    (by lp_side []) (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> exact reads_reg rfl)
    (by omega) (by simp [Expr.cost, fillTime]; omega) ?_
  rintro ret μ1 r1 ⟨hY0, hS1, hr1, hYl⟩
  have hx1 : BnHolds μ1 X n x := lpBn_congr hx fun i hi => hS1 _ (by unfold Outside; omega)
  let val : ℕ → ℕ := fun s => x*2^c*(2^s-1)
  have hval (s : ℕ) : val (s+1) = val s + 2^(c+s)*x := by
    have h1 : 2^(s+1)-1 = (2^s-1)+2^s := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := s); omega
    simp only [val]; rw [h1, mul_add, pow_add]; ring
  have hvalle (s : ℕ) (hs : s ≤ d-c) : val s ≤ x*(2^d-2^c) := by
    have : 2^c*(2^s-1) ≤ 2^d-2^c := by
      rw [Nat.mul_sub, ← pow_add, mul_one]
      have : 2^(c+s) ≤ 2^d := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    simp only [val]; rw [mul_assoc]; exact Nat.mul_le_mul_left _ this
  have hvalend : val (d-c) = x*(2^d-2^c) := by
    simp only [val]; rw [mul_assoc, Nat.mul_sub, ← pow_add, Nat.add_sub_cancel' hcd.le, mul_one]
  let Inv : ℕ → State → Set ℤ → Prop := fun s σ r' =>
    σ.loc 0 = X ∧ σ.loc 1 = Y ∧ σ.loc 2 = n ∧ σ.loc 3 = d ∧ σ.loc 4 = c ∧
      BnHolds σ.mem Y n (val s) ∧ (∀ z, (z < Y ∨ Y+n ≤ z) → σ.mem z = μ1 z) ∧ r1 ⊆ r'
  refine IEnds.seq ((d-c)*((v 3 -' v 4).cost+(62*n+68)+7)+(v 3 -' v 4).cost+5)
    (IEnds.for (i := 6) (hi := v 3 -' v 4) (Q := fun σ r' => Inv (d-c) σ r') Inv (d-c)
      (62*n+68) ?_ ?_ (fun σ r' _ h => h) ?_ (by omega) le_rfl) ?_ ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      ?_, fun z _ => rfl, le_rfl⟩
    simpa [val] using lpBn_zero hY0
  · rintro s σ r' hs hc ⟨g0, g1, g2, g3, g4, gY, gk, gr⟩
    have gX : BnHolds σ.mem X n x := lpBn_congr hx1 fun i hi => gk _ (by omega)
    have hSA := lpShiftedAdd_imeets (d := dep+1) (r := r') (shift := c+s) hSh hAdd (by omega)
      (by omega) hY (by omega) (by unfold Apart; omega) hSpace hSmall gY gX
      (fun i hi => by have := gr (hYl i (by omega) (by omega)); push_cast at this ⊢; exact this)
      (fun i hi => gr (hr1 (by have := hXl i (by omega) (by omega); push_cast; exact this)))
      (by rw [← hval]; exact lt_of_le_of_lt (hvalle (s+1) (by omega)) hfit)
    refine IEnds.call (x := 5) (vals := [(Y : ℤ), X, n, ((c+s : ℕ) : ℤ)]) hSA
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> lp_side [g0, g1, g2, g4, hc])
      (by simp [Expr.val, Op.eval, g0, g1, g2, g4, hc])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> exact reads_reg rfl)
      (by omega) (by simp [Expr.cost]; omega) ?_
    rintro ret' μ' r'' ⟨hY', hS', hr''⟩
    refine ⟨by simp [Function.update_apply, hc], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [Function.update_apply, g0]
    · simp [Function.update_apply, g1]
    · simp [Function.update_apply, g2]
    · simp [Function.update_apply, g3]
    · simp [Function.update_apply, g4]
    · rw [hval]; exact hY'
    · intro z hz; rw [← gk z hz]; exact hS' z (by unfold Outside; omega)
    · exact gr.trans hr''
  · rintro s σ r' hs hc ⟨g0, g1, g2, g3, g4, -⟩
    refine ⟨by lp_side [g3, g4], by simp [Expr.val, Op.eval, g3, g4]; omega, reads_reg rfl⟩
  · rintro σ2 r2 ⟨g0, g1, g2, g3, g4, gY, gk, gr⟩
    have hYl2 : oracleLightDenseSpan r2 Y n := fun i hi hl => gr (hYl i hi hl)
    have hCp := copy_imeets (d := dep+1) (src := Y) (dst := X) (μ := σ2.mem) (r := r2) hCopy hSpace hY (by omega)
      (by unfold Apart; omega) hYl2
    refine IEnds.seq (3+2+copyTime n) (IEnds.call (x := 5) (vals := [(Y : ℤ), X, n]) hCp
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> lp_side [g0, g1, g2])
      (by simp [Expr.val, g0, g1, g2])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> exact reads_reg rfl)
      (by omega) (by simp [Expr.cost]) (Q := fun σ' r' =>
        BnHolds σ'.mem X n (x*(2^d-2^c)) ∧ (∀ z, (z < X ∨ Y+n ≤ z) → σ'.mem z = μ z) ∧
          r ⊆ r' ∧ oracleLightDenseSpan r' X n) ?_) ?_ (by simp [copyTime, Expr.cost, fillTime] at hLoopT ⊢; omega)
    · rintro ret' μ' r' ⟨hc', hS', hr', hXl'⟩
      refine ⟨⟨hfit, fun t ht => ?_⟩, fun z hz => ?_, hr1.trans (gr.trans hr'), hXl'⟩
      · show μ' (X+t) = _
        rw [hc' t ht, gY.2 t ht, hvalend]
      · show μ' z = μ z
        rw [hS' z (by unfold Outside; omega), gk z (by omega)]
        exact hS1 z (by unfold Outside; omega)
    · rintro σ3 r3 ⟨h1, h2, h3, h4⟩
      exact IEnds.set (by simp [Expr.Safe]; omega) trivial
        (by simp [Expr.cost, copyTime, fillTime] at hLoopT ⊢; omega) ⟨h1, h2, h3, h4⟩
  · simp only [Expr.cost, fillTime, List.map, List.sum_cons, List.sum_nil] at hLoopT ⊢; omega

theorem lpNum_le (d a t : ℕ) :
    ∏ u ∈ Finset.range t, (2^d-2^(a+u)) ≤ 2^(d*t) := by
  have := independentScoreNumerator_le 2 d a t true
  simpa [independentScoreNumerator] using this

theorem lpTerm_spec : LpTermSpec := by
  refine ⟨300, ?_⟩
  intro lim P b hInst dep d X Y n a r shift μ live hDep hSpace hSmall har hfit hXY hY
  have hb : P[b+6]? = some (lpTermBody b) := by rw [locPassLib_at hInst 6 (by norm_num)]; rfl
  have hFill : P[b+12]? = some fillBody := by rw [locPassLib_at hInst 12 (by norm_num)]; rfl
  have hnW : (n : ℤ) ≤ lim.word := by omega
  have hTot : 300*((d+1)*(r+1)*(n+1)) = 300*(r*((d+1)*(n+1)))+300*(d*n)+300*d+300*n+300 := by
    ring
  have hLoopT : r*((v 5).cost+(100*((d+1)*(n+1))+8+2)+7)+(v 5).cost+5 =
      100*(r*((d+1)*(n+1)))+18*r+6 := by simp only [Expr.cost]; ring
  have hrn : r ≤ r*((d+1)*(n+1)) := Nat.le_mul_of_pos_right _ (by positivity)
  refine IMeets.of_body hb ?_
  unfold lpTermBody
  refine IEnds.callToThen (fill_imeets (d := dep+1) (dst := X) (n := n) (x := 0) (r := live) hFill hSpace (by omega))
    (by lp_side []) (by intro e he; simp at he; rcases he with rfl | rfl | rfl <;> exact reads_reg rfl)
    (by omega) (by simp [Expr.cost, fillTime]; omega) ?_
  rintro ret μ1 r1 ⟨hX0, hS1, hr1, hXl⟩
  have hsn : shift < n := by nlinarith [Nat.zero_le (d*r)]
  refine IEnds.storeToThen (X+shift) 1 (by lp_side []) (reads_reg rfl) (reads_reg rfl)
    (by simp [Expr.cost, fillTime]; omega) ?_
  let val : ℕ → ℕ := fun t => 2^shift*∏ u ∈ Finset.range t, (2^d-2^(a+u))
  have hvalfit (t : ℕ) (ht : t ≤ r) : val t < 2^n := by
    have h1 : val t ≤ 2^shift*2^(d*t) := Nat.mul_le_mul_left _ (lpNum_le d a t)
    have h2 : 2^shift*2^(d*t) < 2^n := by
      rw [← pow_add]; exact Nat.pow_lt_pow_right (by norm_num) (by nlinarith)
    omega
  let Inv : ℕ → State → Set ℤ → Prop := fun t σ r' =>
    σ.loc 0 = d ∧ σ.loc 1 = X ∧ σ.loc 2 = Y ∧ σ.loc 3 = n ∧ σ.loc 4 = a ∧ σ.loc 5 = r ∧
      BnHolds σ.mem X n (val t) ∧ (∀ z, (z < X ∨ Y+n ≤ z) → σ.mem z = μ z) ∧ live ⊆ r' ∧
      oracleLightDenseSpan r' X n
  refine IEnds.seq (r*((v 5).cost+(100*((d+1)*(n+1))+8+2)+7)+(v 5).cost+5)
    (IEnds.for (i := 8) (hi := v 5) (Q := fun σ r' => Inv r σ r') Inv r
      (100*((d+1)*(n+1))+8+2) ?_ ?_ (fun σ r' _ h => h) ?_ (by
        have : r ≤ n := by
          rcases Nat.eq_zero_or_pos r with h | h
          · omega
          · have : r ≤ d*r := Nat.le_mul_of_pos_left r (by omega)
            omega
        omega) le_rfl) ?_ ?_
  · refine ⟨by simp [frame], by simp [frame], by simp [frame], by simp [frame], by simp [frame],
      by simp [frame], ⟨?_, fun t ht => ?_⟩, fun z hz => ?_, hr1.trans (Set.subset_insert _ _),
      fun i hi hl => Set.mem_insert_of_mem _ (hXl i hi hl)⟩
    · simpa [val] using Nat.pow_lt_pow_right (by norm_num : 1 < 2) hsn
    · show Function.update μ1 (X+shift) 1 (X+t) = (((2^shift*∏ u ∈ Finset.range 0,
        (2^d-2^(a+u))) / 2^t % 2 : ℕ) : ℤ)
      simp only [Finset.range_zero, Finset.prod_empty, mul_one, lpPow_bit]
      by_cases hts : t = shift
      · subst hts; simp
      · rw [Function.update_of_ne (by intro h; apply hts; omega), hX0 t ht, if_neg hts]; simp
    · show Function.update μ1 (X+shift) 1 z = μ z
      rw [Function.update_of_ne (by omega)]
      exact hS1 z (by unfold Outside; omega)
  · rintro t σ r' ht hc ⟨g0, g1, g2, g3, g4, g5, gX, gk, gr, gl⟩
    have hdn : d ≤ n := by
      have : d ≤ d*r := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hMul := lpMul_imeets (dep := dep+1) (x := val t) (c := a+t) (r := r') hInst
      (by omega) hSpace hSmall (by omega) hdn hXY hY gX gl (by
        have : val t*(2^d-2^(a+t)) = val (t+1) := by
          simp only [val]; rw [Finset.prod_range_succ]; ring
        rw [this]; exact hvalfit (t+1) (by omega))
    refine IEnds.call (x := 7) (T' := 100*((d+1)*(n+1))) (vals := [(X : ℤ), Y, n, d, ((a+t : ℕ) : ℤ)]) hMul
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;>
        lp_side [g0, g1, g2, g3, g4, hc])
      (by simp [Expr.val, Op.eval, g0, g1, g2, g3, g4, hc])
      (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl | rfl <;> exact reads_reg rfl)
      (by omega) (by simp [Expr.cost]; omega) ?_
    rintro ret' μ' r'' ⟨hX', hS', hr'', hXl'⟩
    refine ⟨by simp [Function.update_apply, hc], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hXl'⟩
    · simp [Function.update_apply, g0]
    · simp [Function.update_apply, g1]
    · simp [Function.update_apply, g2]
    · simp [Function.update_apply, g3]
    · simp [Function.update_apply, g4]
    · simp [Function.update_apply, g5]
    · have : val t*(2^d-2^(a+t)) = val (t+1) := by
        simp only [val]; rw [Finset.prod_range_succ]; ring
      rw [← this]; exact hX'
    · intro z hz; show μ' z = μ z; rw [hS' z hz, gk z hz]
    · exact gr.trans hr''
  · rintro t σ r' ht hc ⟨g0, g1, g2, g3, g4, g5, -⟩
    exact ⟨trivial, by simp [Expr.val, g5], trivial⟩
  · rintro σ r' ⟨g0, g1, g2, g3, g4, g5, gX, gk, gr, gl⟩
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial
      (by simp only [Expr.cost, fillTime, List.map, List.sum_cons, List.sum_nil] at hLoopT ⊢; omega)
      ⟨?_, gk, gr, gl⟩
    simpa [val, independentScoreNumerator, mul_comm] using gX
  · simp only [Expr.cost, fillTime, List.map, List.sum_cons, List.sum_nil] at hLoopT ⊢
    omega

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `score` of the locator pass, from the specifications of `cand` and `row`
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

theorem lpTab_congr {W F : ℕ} {μ μ' : ℕ → ℤ} {tab : ℕ} {S : Fin F → Finset (Fin W)}
    (h : TabHolds μ tab S) (he : ∀ x, x < tab+W*F → μ' x = μ x) : TabHolds μ' tab S := by
  intro i q
  have : i.val*W+W ≤ W*F := by
    have := Nat.mul_le_mul_right W (show i.val+1 ≤ F from i.isLt)
    rw [Nat.add_mul, one_mul] at this; rw [Nat.mul_comm W F]; omega
  rw [he _ (by have := q.isLt; omega), h i q]

theorem lpMat_congr {d W : ℕ} {μ μ' : ℕ → ℤ} {dst : ℕ} {T : Matrix (Fin d) (Fin W) (ZMod 2)}
    {j : ℕ} (h : MatPrefix μ dst T j) (he : ∀ x, x < dst+d*W → μ' x = μ x) :
    MatPrefix μ' dst T j := by
  intro t q hq
  have : t.val*W+W ≤ d*W := by
    have := Nat.mul_le_mul_right W (show t.val+1 ≤ d from t.isLt)
    rw [Nat.add_mul, one_mul] at this; exact this
  rw [he _ (by have := q.isLt; omega), h t q hq]

theorem lpCand_congr {μ μ' : ℕ → ℤ} {V d a : ℕ} (h : CandHolds μ V d a)
    (he : ∀ t < d, μ' (V+t) = μ (V+t)) : CandHolds μ' V d a := fun t ht => by
  rw [he t ht, h t ht]

/-- The row summand, extended by zero. -/
def lpScoreF (d W F : ℕ) (S' : Fin F → Finset (Fin W)) (Aflag : Fin F → Bool)
    (T : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W) (a : ℕ) (k : ℕ) : ℕ :=
  if h : k < F then (if Aflag ⟨k, h⟩ then lpRowTerm d W F S' T j a ⟨k, h⟩ else 0) else 0

theorem lpScoreF_sum (d W F : ℕ) (S' : Fin F → Finset (Fin W)) (Aflag : Fin F → Bool)
    (T : Matrix (Fin d) (Fin W) (ZMod 2)) (j : Fin W) (a : ℕ) :
    ∑ k ∈ Finset.range F, lpScoreF d W F S' Aflag T j a k =
      locRoundScore d W F S' Aflag T j (locCandidate d a) := by
  unfold locRoundScore
  rw [Finset.sum_filter, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp [lpScoreF, i.isLt, lpRowTerm]

theorem lp_cond_reg {l : List ℤ} {μ : ℕ → ℤ} {f : Bool} {x : ℕ}
    (hx : frame l x = if f then 1 else 0) :
    Cond.Holds ⟨frame l, μ⟩ (v x =' k 1) ↔ f = true := by
  simp only [Cond.Holds, Expr.val]
  rw [hx]
  cases f <;> simp

/-- The score loop invariant. -/
def lpSInv (d W F tab act dst scr j n a : ℕ) (useAct comp : Bool) (μ : ℕ → ℤ) (r : Set ℤ)
    (f : ℕ → ℕ) (k : ℕ) (l : List ℤ) (μk : ℕ → ℤ) (rk : Set ℤ) : Prop :=
  frame l 0 = d ∧ frame l 1 = W ∧ frame l 2 = F ∧ frame l 3 = tab ∧ frame l 4 = act ∧
    frame l 5 = useAct.toNat ∧ frame l 6 = comp.toNat ∧ frame l 7 = dst ∧ frame l 8 = scr ∧
    frame l 9 = j ∧ frame l 10 = n ∧
    (∃ h z : ℕ, frame l 13 = h ∧ h ≤ k ∧ BnHolds μk (scr+n+d) n z ∧
      h*2^n+z = ∑ k' ∈ Finset.range k, f k') ∧
    CandHolds μk (scr+n) d a ∧ (∀ x, (x < scr+n ∨ scr+4*n+2*d+d*d ≤ x) → μk x = μ x) ∧
    r ⊆ rk ∧ oracleLightDenseSpan rk (scr+n) d ∧ oracleLightDenseSpan rk (scr+n+d) n


theorem lpScore_spec_of (hCd : LpCandSpec) (hRw : LpRowSpec) : LpScoreSpec := by
  obtain ⟨Kc, hCd⟩ := hCd
  obtain ⟨Kr, hRw⟩ := hRw
  refine ⟨Kr+Kc+200, ?_⟩
  intro lim P b hInst dep d W F tab act dst scr useAct comp S Aflag j a μ r hDep hSpace hWord
    hdW ha hDst hTab hAct hScr hTabH hTabL hUse hNoUse hMat hMatL
  have hb : P[b+2]? = some (lpScoreBody b) := by rw [locPassLib_at hInst 2 (by norm_num)]; rfl
  have hCandP : P[b+8]? = some lpCandBody := by rw [locPassLib_at hInst 8 (by norm_num)]; rfl
  have hFill : P[b+12]? = some fillBody := by rw [locPassLib_at hInst 12 (by norm_num)]; rfl
  set n := lpLimbs d W with hn
  set S' := locPassSubsets S comp with hS'
  set T := lpTarget d W F S comp Aflag with hTdef
  set Q := (W+1)^2*(n+1) with hQ
  have hjW := j.isLt
  have hLen : lpScratchLen d W = 4*n+2*d+d*d := rfl
  have hdn : d ≤ n := by
    rw [hn]; unfold lpLimbs
    rcases Nat.eq_zero_or_pos d with h | h
    · omega
    · have : d ≤ d*W := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (by rw [hQ]; positivity)
  have hnQ : n+1 ≤ Q := Nat.le_mul_of_pos_left _ (by positivity)
  have hdQ : (d+1)^2 ≤ Q := by
    calc (d+1)^2 ≤ (W+1)^2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  have hFQ : F ≤ F*Q := Nat.le_mul_of_pos_right _ hQ1
  have hKt : (Kr+Kc+200)*((F+1)*Q) = F*(Kr*Q)+Kr*Q+Kc*(F*Q)+Kc*Q+200*(F*Q)+200*Q := by ring
  have hKcQ : Kc*(d+1)^2 ≤ Kc*Q := Nat.mul_le_mul_left _ hdQ
  have hKcFQ : 0 ≤ Kc*(F*Q) := Nat.zero_le _
  have hLoopT : F*(1+(Kr*Q+40)+7)+1+5 = F*(Kr*Q)+48*F+6 := by ring
  -- word facts
  have hX1 : 1 ≤ (W+1)^3*(F+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpW : 2^d ≤ 2^(W+1)*((W+1)^3*(F+1)) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hpWz : ((2^d : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hpW) hWord
  have hFw : (F : ℤ)+1 ≤ lim.word := by
    have : F+1 ≤ 2^(W+1)*((W+1)^3*(F+1)) := by
      have : F+1 ≤ (W+1)^3*(F+1) := Nat.le_mul_of_pos_left _ (by positivity)
      exact this.trans (Nat.le_mul_of_pos_left _ (by positivity))
    have : (((F+1 : ℕ)) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast this) hWord
    push_cast at this; exact this
  have hOne : 1 ≤ lim.word := by omega
  set V := scr+n with hV
  set acc := scr+n+d with hacc
  refine IMeets.of_body hb ?_
  unfold lpScoreBody
  refine IEnds.callToThen ((hCd lim P b hInst (dep+1) d a V μ r hSpace hpWz ha (by omega)).mono
      (T' := Kc*Q) hKcQ (fun _ _ _ h => h))
    (by lq_side [hV]) (lp_reads_regs _ rfl) (by omega) (by simp [Expr.cost]; omega) ?_
  rintro ret1 μ1 r1 ⟨hC1, hS1, hr1, hV1⟩
  refine IEnds.callToThen (fill_imeets (d := dep+1) (dst := acc) (n := n) (x := 0) (r := r1) hFill
      hSpace (by omega))
    (by lq_side [hacc, hV]) (lp_reads_regs _ rfl) (by omega) (by simp [Expr.cost, fillTime]; omega) ?_
  rintro ret2 μ2 r2 ⟨hz2, hS2, hr2, hA2⟩
  refine IEnds.setToThen 0 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost, fillTime]; omega) ?_
  set f := lpScoreF d W F S' Aflag T j a with hf
  have hrow (k : ℕ) (hk : k < F) : f k = if Aflag ⟨k, hk⟩ then lpRowTerm d W F S' T j a ⟨k, hk⟩ else 0 := by
    rw [hf]; unfold lpScoreF; rw [dif_pos hk]
  refine IEnds.seq (F*(1+(Kr*Q+40)+7)+1+5) (Q₁ := fun σ r' => ∃ l μ', σ = ⟨frame l, μ'⟩ ∧
      lpSInv d W F tab act dst scr j.val n a useAct comp μ r f F l μ' r')
    (IEnds.forFrame (lpSInv d W F tab act dst scr j.val n a useAct comp μ r f) F (Kr*Q+40)
      ?_ ?_ (fun l μ r h => ⟨l, μ, rfl, h⟩) ?_ (by omega) (by simp [Expr.cost])) ?_
    (by simp [Expr.cost, fillTime]; omega)
  · refine ⟨by lq_side [], by lq_side [], by lq_side [], by lq_side [], by lq_side [], by lq_side [],
      by lq_side [], by lq_side [], by lq_side [], by lq_side [], by lq_side [],
      ⟨0, 0, by lq_side [], le_rfl, ⟨by positivity, fun t ht => ?_⟩, by simp⟩, ?_, ?_, hr1.trans hr2,
      fun z hz hl => hr2 (hV1 z hz hl), hA2⟩
    · show μ2 (acc+t) = _
      rw [hz2 t ht]; simp
    · exact lpCand_congr hC1 fun t ht => by
        rw [hS2 _ (by unfold Outside; omega)]
    · intro x hx
      rw [hS2 x (by unfold Outside; omega), hS1 x (by unfold Outside; omega)]
  · rintro k l μk rk hk h14 ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, ⟨hh, z, g13, ghk, gz, gsum⟩,
      gC, gout, gr, gV, gA⟩
    set i : Fin F := ⟨k, hk⟩ with hi
    have hfl : (if Aflag i then (1 : ℤ) else 0) = if Aflag i then 1 else 0 := rfl
    have hkF : k < F := hk
    refine IEnds.setToThen 1 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
    refine IEnds.seq 10 (Q₁ := fun σ r' => σ = ⟨frame (setLocal (setLocal l 15 1) 15
        (if Aflag i then 1 else 0)), μk⟩ ∧ rk = r') ?_ ?_ (by simp [Expr.cost] <;> omega)
    · refine IEnds.ite (by lq_side [g5]) (condReads_reg rfl rfl).2 (fun hc => ?_) (fun hc => ?_)
        (by simp [Cond.cost, Expr.cost])
      · have hu : useAct = true := by
          have : frame (setLocal l 15 1) 5 = useAct.toNat := by lq_side [g5]
          simp only [Cond.Holds, Expr.val, this] at hc
          cases useAct <;> simp at hc ⊢
        obtain ⟨hU1, hU2⟩ := hUse hu
        refine IEnds.setTo (if Aflag i then 1 else 0)
          (lp_load_gives (addr := act+k) (by lq_side [g4, h14]) (by omega)
            (by show μk _ = _; rw [gout _ (by omega)]; exact hU1 i))
          (lp_load_reads (addr := act+k) (reads_reg rfl) (by lq_side [g4, h14])
            (gr (by have := hU2 k (by omega) (by exact_mod_cast hk); push_cast; exact this)))
          (by simp [Expr.cost]) ⟨rfl, rfl⟩
      · have hu : useAct = false := by
          have : frame (setLocal l 15 1) 5 = useAct.toNat := by lq_side [g5]
          simp only [Cond.Holds, Expr.val, this] at hc
          cases useAct <;> simp at hc ⊢
        refine IEnds.skip ⟨?_, rfl⟩
        rw [hNoUse hu i]
        simp only [if_true, ← update_frame_setLocal, Function.update_idem, Function.update_eq_self]
    rintro σ r' ⟨rfl, rfl⟩
    have hfs : f k = if Aflag i then lpRowTerm d W F S' T j a i else 0 := hrow k hk
    have hsum : ∑ k' ∈ Finset.range (k+1), f k' = (∑ k' ∈ Finset.range k, f k') + f k :=
      Finset.sum_range_succ _ _
    refine IEnds.ite (by lq_side []) (condReads_reg rfl rfl).2 (fun hc => ?_) (fun hc => ?_)
      (by simp [Cond.cost, Expr.cost] <;> omega)
    · have hA : Aflag i = true := (lp_cond_reg (x := 15) (f := Aflag i) (by
        simp only [frame, List.getD_eq_getElem?_getD]; simp [frame_setLocal_get])).mp hc
      have hRm := hRw lim P b hInst (dep+1) d W F tab dst scr comp S j a z Aflag i μk rk
        (by omega) hSpace hWord hdW ha hDst (by omega) hScr
        (lpTab_congr hTabH fun x hx => gout x (by omega)) (fun t h1 h2 => gr (hTabL t h1 h2))
        (lpMat_congr hMat fun x hx => gout x (by omega)) (fun t ht q hq => gr (hMatL t ht q hq))
        gC gV gz gA
      refine IEnds.callToThen (hRm.mono (T' := Kr*Q) le_rfl (fun _ _ _ h => h)) (by lq_side [g0, g1, g3, g6, g7, g8, g9, g10, h14, hi, hn])
        (lp_reads_regs _ rfl) (by omega) (by simp [Expr.cost] <;> omega) ?_
      rintro ret μ' r' ⟨c, z', hret, hc1, hz', hval, hout', hr'⟩
      refine IEnds.setTo ((hh+c : ℕ) : ℤ) (by lq_side [g13, hret]) (reads_reg rfl)
        (by simp [Expr.cost] <;> omega) ⟨_, μ', rfl, by lq_side [h14], ?_⟩
      refine ⟨by lq_side [g0], by lq_side [g1], by lq_side [g2], by lq_side [g3], by lq_side [g4],
        by lq_side [g5], by lq_side [g6], by lq_side [g7], by lq_side [g8], by lq_side [g9],
        by lq_side [g10], ⟨hh+c, z', by lq_side [], by omega, hz', ?_⟩, ?_, ?_, gr.trans hr',
        fun t h1 h2 => hr' (gV t h1 h2), fun t h1 h2 => hr' (gA t h1 h2)⟩
      · rw [hsum, hfs, if_pos hA, ← gsum]
        have : (hh+c)*2^n+z' = hh*2^n+(z'+2^n*c) := by ring
        rw [this, hval]; ring
      · exact lpCand_congr gC fun t ht => hout' _ (by omega)
      · intro x hx
        rw [hout' x (by have := hLen; omega), gout x hx]
    · have hA : Aflag i = false := by
        have := (lp_cond_reg (x := 15) (f := Aflag i) (μ := μk) (by
          simp only [frame, List.getD_eq_getElem?_getD]; simp [frame_setLocal_get])).not.mp hc
        simpa using this
      refine IEnds.skip ⟨_, μk, rfl, by lq_side [h14], ?_⟩
      refine ⟨by lq_side [g0], by lq_side [g1], by lq_side [g2], by lq_side [g3], by lq_side [g4],
        by lq_side [g5], by lq_side [g6], by lq_side [g7], by lq_side [g8], by lq_side [g9],
        by lq_side [g10], ⟨hh, z, by lq_side [g13], by omega, gz, ?_⟩, gC, gout, gr, gV, gA⟩
      rw [hsum, hfs, if_neg (by simp [hA]), ← gsum]; ring
  · rintro k l μk rk hk ⟨g0, g1, g2, -⟩
    exact ⟨by lq_side [g2], by simp only [Expr.val]; exact g2, reads_reg rfl⟩
  · rintro σ r' ⟨l, μ', rfl, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, ⟨hh, z, g13, ghk, gz, gsum⟩,
      gC, gout, gr, gV, gA⟩
    refine IEnds.set (by lq_side [g13]) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
    refine ⟨hh, z, by simp only [Expr.val, Function.update_self]; exact g13, gz, ?_, ?_, gr, ?_⟩
    · rw [gsum, lpScoreF_sum]
    · intro x hx; exact gout x (by have := hLen; omega)
    · intro t h0 ht
      by_cases hd : t < d
      · exact gV t h0 hd
      · have := gA (t-d) (by omega) (by push_cast at ht ⊢; omega)
        push_cast at this ⊢; convert this using 1; ring

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `round` of the locator pass: first maximizer over all candidates, then write column `j`
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

/-- Two-part numbers compare lexicographically. -/
theorem lpTake_iff (bh bz hi z n : ℕ) (hbz : bz < 2^n) (hz : z < 2^n) :
    (bh < hi ∨ (hi = bh ∧ bz < z)) ↔ bh*2^n+bz < hi*2^n+z := by
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · have : (bh+1)*2^n ≤ hi*2^n := Nat.mul_le_mul_right _ h
      rw [Nat.add_mul, one_mul] at this; omega
    · omega
  · intro h
    rcases Nat.lt_trichotomy bh hi with h1 | rfl | h1
    · left; exact h1
    · right; exact ⟨rfl, by omega⟩
    · have : (hi+1)*2^n ≤ bh*2^n := Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, one_mul] at this; omega

/-- A store loop `for t < d: mem[A+t*s+c] := mem[src t]` over register `ix`. -/
theorem lpColLoopG {lim : Limits} {P : Program} {dp : ℕ} {lb : List ℤ} {μb : ℕ → ℤ}
    {r0 : Set ℤ} {ae se : Expr} {T : ℕ}
    (ix d A s c : ℕ) (src : ℕ → ℕ) (w : ℕ → ℤ)
    (hd : frame lb 0 = d) (hix : ix ≠ 0) (hdw : (d : ℤ) ≤ lim.word) (hc : c < s)
    (hspace : A+d*s ≤ lim.space)
    (hae : ∀ l μ (t : ℕ), t < d → frame l ix = t → (∀ x, x ≠ ix → frame l x = frame lb x) →
      ae.Gives lim ⟨frame l, μ⟩ (A+t*s+c) ∧ ∀ r, OracleNativeExpressionReads ⟨frame l, μ⟩ r ae)
    (hse : ∀ l μ (t : ℕ), t < d → frame l ix = t → (∀ x, x ≠ ix → frame l x = frame lb x) →
      se.Gives lim ⟨frame l, μ⟩ (src t) ∧ ∀ r, OracleNativeExpressionReads ⟨frame l, μ⟩ r se)
    (hsrc : ∀ t < d, src t < A ∨ A+d*s ≤ src t) (hsrcS : ∀ t < d, src t < lim.space)
    (hw : ∀ t < d, μb (src t) = w t) (hlive : ∀ t < d, ((src t : ℕ) : ℤ) ∈ r0)
    (hcost : ae.cost+(M se).cost+1 ≤ 20)
    (hT : d*(1+20+7)+1+5 ≤ T) :
    IEnds lim P dp (Stmt.for ix (v 0) (.store ae (M se))) ⟨frame lb, μb⟩ r0 T fun σ r' =>
      ∃ l μ', σ = ⟨frame l, μ'⟩ ∧ (∀ x, x ≠ ix → frame l x = frame lb x) ∧
        (∀ t < d, μ' (A+t*s+c) = w t) ∧ (∀ z, (∀ t < d, z ≠ A+t*s+c) → μ' z = μb z) ∧
        r0 ⊆ r' ∧ (∀ t < d, ((A+t*s+c : ℕ) : ℤ) ∈ r') := by
  have hcell : ∀ t < d, A+t*s+c < A+d*s := fun t ht => by
    have := Nat.mul_le_mul_right s (show t+1 ≤ d from ht)
    rw [Nat.add_mul, one_mul] at this; omega
  have hinj : ∀ t t', t*s+c = t'*s+c → t = t' := fun t t' h => by
    have : t*s = t'*s := by omega
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · omega
    · exact Nat.eq_of_mul_eq_mul_right h0 this
  refine IEnds.forFrame (fun u l μ r => (∀ x, x ≠ ix → frame l x = frame lb x) ∧
      (∀ t < u, μ (A+t*s+c) = w t) ∧ (∀ z, (∀ t < u, z ≠ A+t*s+c) → μ z = μb z) ∧ r0 ⊆ r ∧
      (∀ t < u, ((A+t*s+c : ℕ) : ℤ) ∈ r))
    d 20 ⟨fun x hx => by rw [← update_frame_setLocal, Function.update_of_ne hx],
      fun t ht => by omega, fun z _ => rfl, le_rfl, fun t ht => by omega⟩ ?_ ?_ ?_ hdw
      (by simp [Expr.cost]; omega)
  · rintro t l μ r ht hl ⟨gl, gw, gz, gr, gli⟩
    obtain ⟨ha1, ha2⟩ := hae l μ t ht hl gl
    obtain ⟨hs1, hs2⟩ := hse l μ t ht hl gl
    have hsv : μ (src t) = w t := by
      rw [gz _ fun t' ht' => ?_, hw t ht]
      have := hcell t' (by omega)
      rcases hsrc t ht with h1 | h1 <;> omega
    refine IEnds.storeTo (A+t*s+c) (w t) ⟨ha1, lp_load_gives hs1 (hsrcS t ht) hsv,
      by have := hcell t ht; omega⟩ (ha2 r) (lp_load_reads (hs2 r) hs1.2 (gr (hlive t ht)))
      hcost ⟨l, _, rfl, hl, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      simp only [← update_frame_setLocal, Function.update_apply, if_neg hx]
      exact gl x hx
    · intro t' ht'
      by_cases he : t' = t
      · subst he; simp
      · rw [Function.update_of_ne]
        · exact gw t' (by omega)
        · intro hh
          exact he (hinj t' t (by omega))
    · intro z hz
      rw [Function.update_of_ne (hz t (by omega))]
      exact gz z fun t' ht' => hz t' (by omega)
    · exact gr.trans (Set.subset_insert _ _)
    · intro t' ht'
      by_cases he : t' = t
      · subst he; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (gli t' (by omega))
  · rintro l μ r ⟨gl, gw, gz, gr, gli⟩
    exact ⟨l, μ, rfl, gl, gw, gz, gr, gli⟩
  · rintro u l μ r hu ⟨gl, -⟩
    refine ⟨trivial, ?_, trivial⟩
    simp only [Expr.val]
    rw [gl 0 (Ne.symm hix), hd]

/-- The argmax loop invariant. -/
def lpRInv (d W F tab act dst scr j n : ℕ) (useAct comp : Bool) (μ : ℕ → ℤ) (r : Set ℤ)
    (sc : ℕ → ℕ) (k : ℕ) (l : List ℤ) (μk : ℕ → ℤ) (rk : Set ℤ) : Prop :=
  frame l 0 = d ∧ frame l 1 = W ∧ frame l 2 = F ∧ frame l 3 = tab ∧ frame l 4 = act ∧
    frame l 5 = useAct.toNat ∧ frame l 6 = comp.toNat ∧ frame l 7 = dst ∧ frame l 8 = scr ∧
    frame l 9 = j ∧ frame l 10 = n ∧ frame l 11 = ((2^d : ℕ) : ℤ) ∧
    (∃ bh ba bz : ℕ, frame l 12 = bh ∧ frame l 13 = ba ∧ ba ≤ k ∧
      (0 < k → ba < k ∧ BnHolds μk scr n bz ∧ bh*2^n+bz = sc ba ∧
        ∀ i < k, sc i ≤ sc ba ∧ (sc i = sc ba → ba ≤ i))) ∧
    (∀ x, (x < scr ∨ scr+4*n+2*d+d*d ≤ x) → μk x = μ x) ∧ r ⊆ rk


set_option maxHeartbeats 1600000 in
theorem lpRound_spec_of (hCd : LpCandSpec) (hSc : LpScoreSpec) : LpRoundSpec := by
  obtain ⟨Kc, hCd⟩ := hCd
  obtain ⟨Ks, hSc⟩ := hSc
  refine ⟨Ks+Kc+1000, ?_⟩
  intro lim P b hInst dep d W F tab act dst scr useAct comp S Aflag j μ r hDep hSpace hWord
    hdW hDst hTab hAct hScr hTabH hTabL hUse hNoUse hMat hMatL hBest
  have hb : P[b+1]? = some (lpRoundBody b) := by rw [locPassLib_at hInst 1 (by norm_num)]; rfl
  have hCandP : P[b+8]? = some lpCandBody := by rw [locPassLib_at hInst 8 (by norm_num)]; rfl
  have hCmpP : P[b+11]? = some selectorLocatorScoreCompareBody := by
    rw [locPassLib_at hInst 11 (by norm_num)]; rfl
  have hCopy : P[b+13]? = some copyBody := by rw [locPassLib_at hInst 13 (by norm_num)]; rfl
  set n := lpLimbs d W with hn
  set S' := locPassSubsets S comp with hS'
  set T := lpTarget d W F S comp Aflag with hTdef
  set Q := (W+1)^2*(n+1) with hQ
  set SQ := (F+1)*Q with hSQ
  set sc : ℕ → ℕ := fun i => locRoundScore d W F S' Aflag T j (locCandidate d i) with hsc
  have hjW := j.isLt
  have hLen : lpScratchLen d W = 4*n+2*d+d*d := rfl
  have hdn : d ≤ n := by
    rw [hn]; unfold lpLimbs
    rcases Nat.eq_zero_or_pos d with h | h
    · omega
    · have : d ≤ d*W := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (by rw [hQ]; positivity)
  have hnQ : n+1 ≤ Q := Nat.le_mul_of_pos_left _ (by positivity)
  have hdQ : (d+1)^2 ≤ Q := by
    calc (d+1)^2 ≤ (W+1)^2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  have hQSQ : Q ≤ SQ := Nat.le_mul_of_pos_left _ (by omega)
  have hP1 : 1 ≤ 2^d := Nat.one_le_two_pow
  have hPSQ : 2^d*Q ≤ 2^d*SQ := Nat.mul_le_mul_left _ hQSQ
  have hPn : 2^d*n ≤ 2^d*Q := Nat.mul_le_mul_left _ (by omega)
  have hPP : 2^d ≤ 2^d*SQ := Nat.le_mul_of_pos_right _ (by omega)
  have hKcQ : Kc*(d+1)^2 ≤ Kc*(2^d*SQ) :=
    Nat.mul_le_mul_left _ (hdQ.trans (hQSQ.trans (Nat.le_mul_of_pos_left _ (by omega))))
  have hdd : d ≤ 2^d*SQ := by
    have : d+1 ≤ (d+1)^2 := by nlinarith
    have := hQSQ.trans (Nat.le_mul_of_pos_left SQ (show 0 < 2^d by omega))
    omega
  have hKt : (Ks+Kc+1000)*(2^d*SQ) = 2^d*(Ks*SQ)+Kc*(2^d*SQ)+1000*(2^d*SQ) := by ring
  have hLoopT : 2^d*(1+(Ks*SQ+200*n+400)+7)+1+5 = 2^d*(Ks*SQ)+200*(2^d*n)+408*2^d+6 := by ring
  -- word facts
  have hX1 : 1 ≤ (W+1)^3*(F+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpW : 2^d ≤ 2^(W+1)*((W+1)^3*(F+1)) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hpWz : ((2^d : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hpW) hWord
  have hFour : 4 ≤ lim.word := by
    have hW1 : 1 ≤ W := by omega
    have h4 : 2^2 ≤ 2^(W+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2^2 ≤ 2^(W+1)*((W+1)^3*(F+1)) := h4.trans (Nat.le_mul_of_pos_right _ (by omega))
    have : ((2^2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast this) hWord
    norm_num at this; omega
  set V := scr+n with hV
  set acc := scr+n+d with hacc
  refine IMeets.of_body hb ?_
  unfold lpRoundBody
  refine IEnds.setToThen 0 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen 0 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.seq (2^d*(1+(Ks*SQ+200*n+400)+7)+1+5) (Q₁ := fun σ r' => ∃ l μ', σ = ⟨frame l, μ'⟩ ∧
      lpRInv d W F tab act dst scr j.val n useAct comp μ r sc (2^d) l μ' r')
    (IEnds.forFrame (lpRInv d W F tab act dst scr j.val n useAct comp μ r sc) (2^d)
      (Ks*SQ+200*n+400) ?_ ?_ (fun l μ r h => ⟨l, μ, rfl, h⟩) ?_ hpWz (by simp [Expr.cost])) ?_
    (by simp [Expr.cost]; omega)
  · refine ⟨by lq_side [], by lq_side [], by lq_side [], by lq_side [], by lq_side [], by lq_side [],
      by lq_side [], by lq_side [], by lq_side [], by lq_side [], by lq_side [], by lq_side [],
      ⟨0, 0, 0, by lq_side [], by lq_side [], le_rfl, fun h => by omega⟩, fun x _ => rfl, le_rfl⟩
  · rintro k l μk rk hk h14 ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
      ⟨bh, ba, bz, g12, g13, gba, gmax⟩, gout, gr⟩
    have hS := (hSc lim P b hInst (dep+1) d W F tab act dst scr useAct comp S Aflag j k μk rk
      (by omega) hSpace hWord hdW hk hDst hTab hAct hScr
      (lpTab_congr hTabH fun x hx => gout x (by omega)) (fun t h1 h2 => gr (hTabL t h1 h2))
      (fun hu => ⟨fun i => by rw [gout _ (by omega)]; exact (hUse hu).1 i,
        fun t h1 h2 => gr ((hUse hu).2 t h1 h2)⟩) hNoUse
      (lpMat_congr hMat fun x hx => gout x (by omega))
      (fun t ht q hq => gr (hMatL t ht q hq))).mono (T' := Ks*SQ) le_rfl (fun _ _ _ h => h)
    refine IEnds.callToThen hS (by lq_side [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, h14, hn])
      (lp_reads_regs _ rfl) (by omega) (by simp [Expr.cost]; omega) ?_
    rintro ret μ1 r1 ⟨hi, z, hret, hz, hval, hout1, hr1, hd1⟩
    subst hret
    have hval' : hi*2^n+z = sc k := hval
    have hbest1 : 0 < k → BnHolds μ1 scr n bz := fun hk0 =>
      lpBn_congr (gmax hk0).2.1 fun t ht => hout1 _ (by omega)
    refine IEnds.setToThen 0 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
    set tk : Prop := k = 0 ∨ sc ba < sc k with htk
    refine IEnds.seq (60+(52*n+20)) (Q₁ := fun σ r' => ∃ l', σ = ⟨frame l', μ1⟩ ∧
        (∀ x, x ≠ 16 → x ≠ 17 → frame l' x = frame (setLocal l 15 hi) x) ∧
        frame l' 16 = (if tk then 1 else 0) ∧ r1 ⊆ r') ?_ ?_ (by simp [Expr.cost]; omega)
    · refine IEnds.ite (by lq_side []) (condReads_reg rfl rfl).2 (fun hc => ?_) (fun hc => ?_)
        (by simp [Cond.cost, Expr.cost] <;> omega)
      · have hk0 : k = 0 := by
          have : frame (setLocal (setLocal l 15 hi) 16 0) 14 = k := by lq_side [h14]
          simp only [Cond.Holds, Expr.val, this] at hc; exact_mod_cast hc
        refine IEnds.setTo 1 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ⟨_, rfl,
          fun x h1 h2 => by lq_side [h1], by rw [if_pos (Or.inl hk0)]; lq_side [], le_rfl⟩
      · have hk0 : k ≠ 0 := by
          have : frame (setLocal (setLocal l 15 hi) 16 0) 14 = k := by lq_side [h14]
          simp only [Cond.Holds, Expr.val, this] at hc; exact_mod_cast hc
        obtain ⟨hbak, hbz, hbsc, hall⟩ := gmax (by omega)
        have hlt := lpTake_iff bh bz hi z n hbz.1 hz.1
        rw [hbsc, hval'] at hlt
        refine IEnds.ite (by lq_side []) (condReads_reg rfl rfl).1 (fun hc2 => ?_) (fun hc2 => ?_)
          (by simp [Cond.cost, Expr.cost]; omega)
        · have hbh : bh < hi := by
            have e12 : frame (setLocal (setLocal l 15 hi) 16 0) 12 = bh := by lq_side [g12]
            have e15 : frame (setLocal (setLocal l 15 hi) 16 0) 15 = hi := by lq_side []
            simp only [Cond.Holds, Expr.val, e12, e15] at hc2; exact_mod_cast hc2
          refine IEnds.setTo 1 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ⟨_, rfl,
            fun x h1 h2 => by lq_side [h1], ?_, le_rfl⟩
          rw [if_pos (Or.inr (hlt.mp (Or.inl hbh)))]; lq_side []
        · have hbh : ¬ bh < hi := by
            have e12 : frame (setLocal (setLocal l 15 hi) 16 0) 12 = bh := by lq_side [g12]
            have e15 : frame (setLocal (setLocal l 15 hi) 16 0) 15 = hi := by lq_side []
            simp only [Cond.Holds, Expr.val, e12, e15] at hc2; exact_mod_cast hc2
          refine IEnds.ite (by lq_side []) (condReads_reg rfl rfl).2 (fun hc3 => ?_) (fun hc3 => ?_)
            (by simp [Cond.cost, Expr.cost]; omega)
          · have hbh' : hi = bh := by
              have e12 : frame (setLocal (setLocal l 15 hi) 16 0) 12 = bh := by lq_side [g12]
              have e15 : frame (setLocal (setLocal l 15 hi) 16 0) 15 = hi := by lq_side []
              simp only [Cond.Holds, Expr.val, e12, e15] at hc3; exact_mod_cast hc3
            have hL1 : ∀ t < n, ((scr+t : ℕ) : ℤ) ∈ r1 := fun t ht => by
              have := hBest t (by omega) (by exact_mod_cast ht)
              push_cast; exact hr1 (gr this)
            have hR1 : ∀ t < n, ((acc+t : ℕ) : ℤ) ∈ r1 := fun t ht => by
              have := hd1 (d+t) (by omega) (by push_cast; omega)
              push_cast at this; convert this using 1; push_cast [hacc, hV]; ring
            have hCm := lpCompare_imeets (d := dep+1) (left := scr) (right := acc) (len := n)
              (r := r1) hCmpP (by omega) (by omega) hSpace (by omega) (hbest1 (by omega)) hz
              hL1 hR1
            refine IEnds.callToThen hCm (by lq_side [g8, g10]) (lp_reads_regs _ rfl) (by omega)
              (by simp [Expr.cost, selectorLocatorScoreCompareTime]; omega) ?_
            rintro c μ2 r2 ⟨hcmp, hμ2, hr2⟩
            subst hμ2
            refine IEnds.ite (by lq_side []) (condReads_reg rfl rfl).1 (fun hc4 => ?_)
              (fun hc4 => ?_) (by simp [Cond.cost, Expr.cost, selectorLocatorScoreCompareTime]; omega)
            · have hlt' : bz < z := by
                have e17 : frame (setLocal (setLocal (setLocal l 15 hi) 16 0) 17 c) 17 = c := by
                  simp only [frame, List.getD_eq_getElem?_getD]; simp [frame_setLocal_get]
                simp only [Cond.Holds, Expr.val, e17] at hc4
                rw [hcmp] at hc4
                unfold selectorLocatorScoreComparison at hc4
                split_ifs at hc4 with h1 h2 <;> first | exact h1 | norm_num at hc4
              refine IEnds.setTo 1 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost, selectorLocatorScoreCompareTime] <;> omega) ⟨_, rfl,
                fun x h1 h2 => by lq_side [h1, h2], ?_, hr2⟩
              rw [if_pos (Or.inr (hlt.mp (Or.inr ⟨hbh', hlt'⟩)))]; lq_side []
            · have hlt' : ¬ bz < z := by
                have e17 : frame (setLocal (setLocal (setLocal l 15 hi) 16 0) 17 c) 17 = c := by
                  simp only [frame, List.getD_eq_getElem?_getD]; simp [frame_setLocal_get]
                simp only [Cond.Holds, Expr.val, e17] at hc4
                rw [hcmp] at hc4
                unfold selectorLocatorScoreComparison at hc4
                intro h; apply hc4; simp [h]
              refine IEnds.skip ⟨_, rfl, fun x h1 h2 => by lq_side [h1, h2], ?_, hr2⟩
              rw [if_neg (by
                intro h; rcases h with h | h
                · exact hk0 h
                · rcases hlt.mpr h with h' | h'
                  · exact hbh h'
                  · exact hlt' h'.2)]
              lq_side []
          · have hbh' : hi ≠ bh := by
              have e12 : frame (setLocal (setLocal l 15 hi) 16 0) 12 = bh := by lq_side [g12]
              have e15 : frame (setLocal (setLocal l 15 hi) 16 0) 15 = hi := by lq_side []
              simp only [Cond.Holds, Expr.val, e12, e15] at hc3; exact_mod_cast hc3
            refine IEnds.skip ⟨_, rfl, fun x h1 h2 => by lq_side [h1], ?_, le_rfl⟩
            rw [if_neg (by
              intro h; rcases h with h | h
              · exact hk0 h
              · rcases hlt.mpr h with h' | h'
                · exact hbh h'
                · exact hbh' h'.1)]
            lq_side []
    · rintro σ r2 ⟨l', rfl, gl', g16, hr2⟩
      have e : ∀ x, x < 16 → frame l' x = frame (setLocal l 15 hi) x :=
        fun x hx => gl' x (by omega) (by omega)
      have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega)
      have e3 := e 3 (by omega); have e4 := e 4 (by omega); have e5 := e 5 (by omega)
      have e6 := e 6 (by omega); have e7 := e 7 (by omega); have e8 := e 8 (by omega)
      have e9 := e 9 (by omega); have e10 := e 10 (by omega); have e11 := e 11 (by omega)
      have e12 := e 12 (by omega); have e13 := e 13 (by omega); have e14 := e 14 (by omega)
      have e15 := e 15 (by omega)
      have hframe1 : ∀ x, (x < scr ∨ scr+4*n+2*d+d*d ≤ x) → μ1 x = μ x := fun x hx => by
        rw [hout1 x (by have := hLen; omega), gout x hx]
      refine IEnds.ite (by lq_side []) (condReads_reg rfl rfl).2 (fun hc => ?_) (fun hc => ?_)
        (by simp [Cond.cost, Expr.cost] <;> omega)
      · have htk : tk := by
          simp only [Cond.Holds, Expr.val] at hc
          rw [g16] at hc
          by_contra h; rw [if_neg h] at hc; norm_num at hc
        have hCp := copy_imeets (d := dep+1) (src := acc) (dst := scr) (n := n) (r := r2) (μ := μ1) hCopy
          hSpace (by omega) (by omega) (by unfold Apart; omega) (fun t h1 h2 => hr2 (by
            have := hd1 (d+t) (by omega) (by push_cast; omega)
            push_cast at this ⊢; convert this using 1; push_cast [hacc, hV]; ring))
        refine IEnds.callToThen hCp (by lq_side [e0, e8, e10, g0, g8, g10]) (lp_reads_regs _ rfl)
          (by omega) (by simp [Expr.cost, copyTime] <;> omega) ?_
        rintro _ μ3 r3 ⟨hcp, hS3, hr3, hd3⟩
        refine IEnds.setToThen (hi : ℤ) (by lq_side [e15]) (reads_reg rfl)
          (by simp [Expr.cost, copyTime] <;> omega) ?_
        refine IEnds.setTo (k : ℤ) (by lq_side [e14, h14]) (reads_reg rfl)
          (by simp [Expr.cost, copyTime] <;> omega) ⟨_, μ3, rfl, by lq_side [e14, h14], ?_⟩
        refine ⟨by lq_side [e0, g0], by lq_side [e1, g1], by lq_side [e2, g2], by lq_side [e3, g3],
          by lq_side [e4, g4], by lq_side [e5, g5], by lq_side [e6, g6], by lq_side [e7, g7],
          by lq_side [e8, g8], by lq_side [e9, g9], by lq_side [e10, g10], by lq_side [e11, g11],
          ⟨hi, k, z, by lq_side [], by lq_side [], by omega, fun _ => ⟨by omega,
            ⟨hz.1, fun t ht => by rw [hcp t ht, hz.2 t ht]⟩, hval', fun i hi' => ?_⟩⟩,
          fun x hx => ?_, gr.trans (hr1.trans (hr2.trans hr3))⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | rfl
          · have hk0 : 0 < k := by omega
            have h1 := ((gmax hk0).2.2.2 i hi').1
            have h2 : sc ba < sc k := htk.resolve_left (by omega)
            exact ⟨by omega, fun h => by omega⟩
          · exact ⟨le_rfl, fun _ => le_rfl⟩
        · rw [hS3 x (by unfold Outside; omega), hframe1 x hx]
      · have htk : ¬ tk := by
          simp only [Cond.Holds, Expr.val] at hc
          rw [g16] at hc
          intro h; rw [if_pos h] at hc; exact hc rfl
        have hk0 : 0 < k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · exact absurd (Or.inl h) htk
          · exact h
        obtain ⟨hbak, -, hbsc, hall⟩ := gmax hk0
        have hle : sc k ≤ sc ba := by
          by_contra h; exact htk (Or.inr (by omega))
        refine IEnds.skip ⟨_, μ1, rfl, by lq_side [e14, h14], ?_⟩
        refine ⟨by lq_side [e0, g0], by lq_side [e1, g1], by lq_side [e2, g2], by lq_side [e3, g3],
          by lq_side [e4, g4], by lq_side [e5, g5], by lq_side [e6, g6], by lq_side [e7, g7],
          by lq_side [e8, g8], by lq_side [e9, g9], by lq_side [e10, g10], by lq_side [e11, g11],
          ⟨bh, ba, bz, by lq_side [e12, g12], by lq_side [e13, g13], by omega,
            fun _ => ⟨by omega, hbest1 hk0, hbsc, fun i hi' => ?_⟩⟩,
          hframe1, gr.trans (hr1.trans hr2)⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hi' | rfl
        · exact hall i hi'
        · exact ⟨hle, fun _ => by omega⟩
  · rintro k l μk rk hk ⟨-, -, -, -, -, -, -, -, -, -, -, g11, -⟩
    exact ⟨trivial, by simp only [Expr.val]; exact g11, reads_reg rfl⟩
  · rintro σ r' ⟨l, μ', rfl, g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11,
      ⟨bh, ba, bz, g12, g13, gba, gmax⟩, gout, gr⟩
    obtain ⟨hba, -, -, hall⟩ := gmax (by omega)
    have hcol : T.col j = locCandidate d ba :=
      locPassMatrix_col_eq d W F S' Aflag T j (fun q _ => rfl) ba hba (fun i hi => hall i hi)
    refine IEnds.callToThen ((hCd lim P b hInst (dep+1) d ba V μ' r' hSpace hpWz hba
        (by omega)).mono (T' := Kc*(d+1)^2) le_rfl (fun _ _ _ h => h))
      (by lq_side [g0, g13, g8, g10]) (lp_reads_regs _ rfl) (by omega)
      (by simp [Expr.cost]; omega) ?_
    rintro ret1 μc rc ⟨hC, hSc', hrc, hVl⟩
    refine IEnds.seq (d*(1+20+7)+1+5) (lpColLoopG 18 d dst W j.val (fun t => V+t)
      (fun t => ((ba / 2^(d-1-t) % 2 : ℕ) : ℤ)) (by lq_side [g0]) (by decide) (by omega) hjW
      (by omega) (fun l' μ t ht h18 hl => ⟨?_, fun _ => reads_reg rfl⟩)
      (fun l' μ t ht h18 hl => ⟨?_, fun _ => reads_reg rfl⟩) (fun t ht => Or.inr (by omega))
      (fun t ht => by omega) (fun t ht => hC t ht)
      (fun t ht => hVl t (by omega) (by exact_mod_cast ht) |> fun h => by push_cast; exact h)
      (by simp [Expr.cost]) le_rfl) ?_ (by simp [Expr.cost]; omega)
    · have h7 := hl 7 (by decide); have h1 := hl 1 (by decide); have h9 := hl 9 (by decide)
      have := Nat.mul_le_mul_right W (show t+1 ≤ d from ht)
      rw [Nat.add_mul, one_mul] at this
      have hm : ((t*W : ℕ) : ℤ) = (t : ℤ)*(W : ℤ) := by push_cast; ring
      lq_side [h18, h7, h1, h9, g7, g1, g9]
    · have h8 := hl 8 (by decide); have h10 := hl 10 (by decide)
      lq_side [h18, h8, h10, g8, g10]
    · rintro σ rf ⟨lf, μf, rfl, -, gw, gz, grf, gl⟩
      refine IEnds.setTo 0 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
      have hrest : ∀ x, (∀ t < d, x ≠ dst+t*W+j.val) → (x < scr ∨ scr+lpScratchLen d W ≤ x) →
          μf x = μ x := fun x h1 h2 => by
        rw [gz x h1, hSc' x (by unfold Outside; omega), gout x (by omega)]
      refine ⟨fun t q hq => ?_, fun t ht q hq => ?_, fun x hx => ?_, gr.trans (hrc.trans grf)⟩
      · show μf _ = _
        rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | hq
        · have := Nat.mul_le_mul_right W (show t.val+1 ≤ d from t.isLt)
          rw [Nat.add_mul, one_mul] at this
          rw [hrest _ (fun t' ht' he => by
              have := lpCell_ne (t := t.val) (t' := t') q.isLt hjW (by omega)
              omega) (by omega)]
          exact hMat t q hq
        · have hqj : q = j := Fin.ext hq
          subst hqj
          rw [gw t.val t.isLt]
          have hT : T t q = locCandidate d ba t := by
            have h := congrFun hcol t
            simpa [Matrix.col] using h
          rw [hT]
          simp only [locCandidate]; rw [lpZMod_val]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | hq
        · exact grf (hrc (gr (hMatL t ht q hq)))
        · subst hq; exact gl t ht
      · have hne : ∀ t < d, x ≠ dst+t*W+j.val := fun t ht => by
          have := Nat.mul_le_mul_right W (show t+1 ≤ d from ht)
          rw [Nat.add_mul, one_mul] at this; omega
        exact hrest x hne (by omega)

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `main` of the locator pass: the column loop over `round`
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

/-- The column loop invariant. -/
def lpMInv (d W F tab act dst scr n : ℕ) (useAct comp : Bool) (mem : ℕ → ℤ) (live : Set ℤ)
    (T : Matrix (Fin d) (Fin W) (ZMod 2)) (q : ℕ) (l : List ℤ) (μ : ℕ → ℤ) (r : Set ℤ) : Prop :=
  frame l 0 = d ∧ frame l 1 = W ∧ frame l 2 = F ∧ frame l 3 = tab ∧ frame l 4 = act ∧
    frame l 5 = useAct.toNat ∧ frame l 6 = comp.toNat ∧ frame l 7 = dst ∧ frame l 8 = scr ∧
    frame l 9 = n ∧ frame l 10 = ((2^d : ℕ) : ℤ) ∧
    MatPrefix μ dst T q ∧ MatLive r dst d W q ∧
    (∀ x, (x < dst ∨ (dst+d*W ≤ x ∧ x < scr) ∨ scr+4*n+2*d+d*d ≤ x) → μ x = mem x) ∧
    live ⊆ r ∧ oracleLightDenseSpan r scr n

theorem lpTab_congr2 {W F : ℕ} {μ μ' : ℕ → ℤ} {tab : ℕ} {S : Fin F → Finset (Fin W)}
    (h : TabHolds μ tab S) (he : ∀ x, tab ≤ x → x < tab+W*F → μ' x = μ x) : TabHolds μ' tab S := by
  intro i q
  have : i.val*W+W ≤ W*F := by
    have := Nat.mul_le_mul_right W (show i.val+1 ≤ F from i.isLt)
    rw [Nat.add_mul, one_mul] at this; rw [Nat.mul_comm W F]; omega
  rw [he _ (by omega) (by have := q.isLt; omega), h i q]

theorem lpMain_spec_of (hRd : LpRoundSpec) : LpMainSpec := by
  obtain ⟨Kr, hRd⟩ := hRd
  refine ⟨2*Kr+200, ?_⟩
  intro lim P b hInst dep d W F tab act dst scr useAct comp S A mem live hDep hSpace hWord hScr
    hdW hDst hTab hAct hTabH hTabL hUse hNoUse
  have hb : P[b+0]? = some (lpMainBody b) := by rw [locPassLib_at hInst 0 (by norm_num)]; rfl
  have hFill : P[b+12]? = some fillBody := by rw [locPassLib_at hInst 12 (by norm_num)]; rfl
  set n := lpLimbs d W with hn
  set T := lpTarget d W F S comp A with hTdef
  set Q := (W+1)^2*(n+1) with hQ
  set Y := (W+1)^6*(2^d*(F+1)) with hY
  set X := 2^d*((F+1)*Q) with hX
  have hLen : lpScratchLen d W = 4*n+2*d+d*d := rfl
  have hdW' : d*W ≤ W*W := Nat.mul_le_mul_right W hdW
  have hn1 : n+1 ≤ 2*(W+1)^2 := by
    rw [show n = d*W+1 from rfl]
    have : (W+1)^2 = W*W+2*W+1 := by ring
    omega
  have hQ2 : Q ≤ 2*(W+1)^4 := by
    rw [hQ]; calc (W+1)^2*(n+1) ≤ (W+1)^2*(2*(W+1)^2) := Nat.mul_le_mul_left _ hn1
      _ = 2*(W+1)^4 := by ring
  have hWX : W*X ≤ 2*Y := by
    rw [hX, hY]
    calc W*(2^d*((F+1)*Q)) ≤ (W+1)*(2^d*((F+1)*(2*(W+1)^4))) := by gcongr; omega
      _ = 2*((W+1)^5*(2^d*(F+1))) := by ring
      _ ≤ 2*((W+1)^6*(2^d*(F+1))) := by
        gcongr
        · omega
        · omega
  have hY1 : (W+1)^2 ≤ Y := by
    rw [hY]
    calc (W+1)^2 ≤ (W+1)^6 := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ (W+1)^6*(2^d*(F+1)) := Nat.le_mul_of_pos_right _ (by positivity)
  have hWY : W ≤ Y := by nlinarith
  have hY0 : 1 ≤ Y := le_trans (Nat.one_le_iff_ne_zero.mpr (by positivity)) hY1
  have hnY : n ≤ 2*Y := by omega
  have hdY : d ≤ Y := by omega
  have hKt : (2*Kr+200)*Y = 2*(Kr*Y)+200*Y := by ring
  have hKX : W*(Kr*X) ≤ 2*(Kr*Y) := by
    calc W*(Kr*X) = Kr*(W*X) := by ring
      _ ≤ Kr*(2*Y) := Nat.mul_le_mul_left _ hWX
      _ = 2*(Kr*Y) := by ring
  have hLoopT : W*(1+(Kr*X+20)+7)+1+5 = W*(Kr*X)+28*W+6 := by ring
  -- word facts
  have hX1 : 1 ≤ (W+1)^3*(F+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hpW : 2^d ≤ 2^(W+1)*((W+1)^3*(F+1)) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hpWz : ((2^d : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast hpW) hWord
  have hWw : (W : ℤ) ≤ lim.word := by
    have : W < 2^(W+1) := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have : W ≤ 2^(W+1)*((W+1)^3*(F+1)) := this.le.trans (Nat.le_mul_of_pos_right _ (by omega))
    have : ((W : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast this) hWord
    exact this
  have hdwz : (d : ℤ) ≤ lim.word := by omega
  have hdWz : ((d*W : ℕ) : ℤ) = (d : ℤ)*(W : ℤ) := by push_cast; ring
  have hnz : (d : ℤ)*(W : ℤ)+1 ≤ lim.word := by
    have h1 : ((n : ℕ) : ℤ) = (d : ℤ)*(W : ℤ)+1 := by
      rw [show n = d*W+1 from rfl]; push_cast; ring
    have := hLen
    omega
  have hdW0 : 0 ≤ (d : ℤ)*(W : ℤ) := by positivity
  refine IMeets.of_body hb ?_
  unfold lpMainBody
  refine IEnds.setToThen (n : ℤ) (by lq_side [hn, lpLimbs]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.setToThen 1 (by lq_side []) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  -- pw := 2^d
  refine IEnds.seq (d*(1+4+7)+1+5) (Q₁ := fun σ r' => ∃ l, σ = ⟨frame l, mem⟩ ∧
      (∀ x, x ≠ 10 → x ≠ 11 → frame l x = frame (setLocal [(d : ℤ), W, F, tab, act,
        (useAct.toNat : ℤ), (comp.toNat : ℤ), dst, scr] 9 n) x) ∧
      frame l 10 = ((2^d : ℕ) : ℤ) ∧ live = r')
    (IEnds.forFrame (fun u l μ r' => (∀ x, x ≠ 10 → x ≠ 11 → frame l x = frame (setLocal
        [(d : ℤ), W, F, tab, act, (useAct.toNat : ℤ), (comp.toNat : ℤ), dst, scr] 9 n) x) ∧
        frame l 10 = ((2^u : ℕ) : ℤ) ∧ mem = μ ∧ live = r') d 4 ?_ ?_ ?_ ?_ hdwz
      (by simp [Expr.cost])) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨fun x h1 h2 => by
      rw [← update_frame_setLocal, Function.update_of_ne h2, ← update_frame_setLocal,
        Function.update_of_ne h1], by lq_side [], rfl, rfl⟩
  · rintro u l μ r' hu h11 ⟨gl, g10, rfl, rfl⟩
    have hpu : 2^(u+1) ≤ 2^d := Nat.pow_le_pow_right (by norm_num) (by omega)
    refine IEnds.setTo ((2^(u+1) : ℕ) : ℤ) ⟨?_, ?_⟩ (reads_reg rfl) (by simp [Expr.cost])
      ⟨_, mem, rfl, by lq_side [h11], fun x h1 h2 => ?_, by lq_side [], rfl, rfl⟩
    · simp only [Expr.Safe, Expr.val, Op.eval, g10, true_and]
      have h2 : 2^u+2^u ≤ 2^d := by rw [pow_succ] at hpu; omega
      have h3 : (((2^u+2^u : ℕ)) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast h2) hpWz
      have h4 : (0 : ℤ) ≤ 2^u := by positivity
      push_cast at h3 ⊢
      first | (rw [abs_le]; constructor <;> linarith) | (constructor <;> linarith)
    · simp only [Expr.val, Op.eval, g10]; push_cast; ring
    · rw [← update_frame_setLocal, ← update_frame_setLocal, Function.update_of_ne h2,
        Function.update_of_ne h1]
      exact gl x h1 h2
  · rintro l μ r' ⟨gl, g10, rfl, rfl⟩
    exact ⟨l, rfl, gl, g10, rfl⟩
  · rintro u l μ r' hu ⟨gl, -⟩
    refine ⟨trivial, ?_, trivial⟩
    simp only [Expr.val]
    rw [gl 0 (by decide) (by decide)]; lq_side []
  rintro σ r' ⟨l, rfl, gl, g10, rfl⟩
  have e : ∀ x, x < 10 → frame l x = frame (setLocal [(d : ℤ), W, F, tab, act,
      (useAct.toNat : ℤ), (comp.toNat : ℤ), dst, scr] 9 n) x := fun x hx => gl x (by omega) (by omega)
  have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega)
  have e3 := e 3 (by omega); have e4 := e 4 (by omega); have e5 := e 5 (by omega)
  have e6 := e 6 (by omega); have e7 := e 7 (by omega); have e8 := e 8 (by omega)
  have e9 := e 9 (by omega)
  refine IEnds.callToThen (fill_imeets (d := dep+1) (dst := scr) (n := n) (x := 0) (r := live)
      (μ := mem) hFill hSpace (by omega))
    (by lq_side [e8, e9]) (lp_reads_regs _ rfl) (by omega) (by simp [Expr.cost, fillTime]; omega) ?_
  rintro ret μ1 r1 ⟨-, hS1, hr1, hd1⟩
  refine IEnds.seq (W*(1+(Kr*X+20)+7)+1+5) (Q₁ := fun σ r' => ∃ l μ', σ = ⟨frame l, μ'⟩ ∧
      lpMInv d W F tab act dst scr n useAct comp mem live T W l μ' r')
    (IEnds.forFrame (lpMInv d W F tab act dst scr n useAct comp mem live T) W (Kr*X+20)
      ?_ ?_ (fun l μ r h => ⟨l, μ, rfl, h⟩) ?_ hWw (by simp [Expr.cost])) ?_
    (by simp [Expr.cost, fillTime]; omega)
  · refine ⟨by lq_side [e0], by lq_side [e1], by lq_side [e2], by lq_side [e3], by lq_side [e4],
      by lq_side [e5], by lq_side [e6], by lq_side [e7], by lq_side [e8], by lq_side [e9],
      by lq_side [g10], fun t q hq => by omega, fun t ht q hq => by omega, fun x hx => ?_, hr1,
      fun z h1 h2 => hd1 z h1 h2⟩
    exact hS1 x (by unfold Outside; omega)
  · rintro q l μq rq hq h12 ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10', gM, gML, gout, gr, gd⟩
    have hR := (hRd lim P b hInst (dep+1) d W F tab act dst scr useAct comp S A ⟨q, hq⟩ μq rq
      (by omega) hSpace hWord hdW hDst hTab hAct hScr
      (lpTab_congr2 hTabH fun x h1 h2 => gout x (by omega)) (fun t h1 h2 => gr (hTabL t h1 h2))
      (fun hu => ⟨fun i => by rw [gout _ (by have := i.isLt; omega)]; exact (hUse hu).1 i,
        fun t h1 h2 => gr ((hUse hu).2 t h1 h2)⟩) hNoUse gM gML gd).mono (T' := Kr*X) le_rfl
      (fun _ _ _ h => h)
    refine IEnds.callTo hR (by lq_side [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10', h12, hn])
      (lp_reads_regs _ rfl) (by omega) (by simp [Expr.cost] <;> omega) ?_
    rintro ret μ' r' ⟨hM', hML', hout', hr'⟩
    refine ⟨_, μ', rfl, by lq_side [h12], ?_⟩
    refine ⟨by lq_side [g0], by lq_side [g1], by lq_side [g2], by lq_side [g3], by lq_side [g4],
      by lq_side [g5], by lq_side [g6], by lq_side [g7], by lq_side [g8], by lq_side [g9],
      by lq_side [g10'], hM', hML', fun x hx => ?_, gr.trans hr', fun z h1 h2 => hr' (gd z h1 h2)⟩
    rw [hout' x (by have := hLen; omega), gout x hx]
  · rintro q l μq rq hq ⟨-, g1, -⟩
    exact ⟨trivial, by simp only [Expr.val]; exact g1, reads_reg rfl⟩
  · rintro σ r' ⟨l', μ', rfl, -, -, -, -, -, -, -, -, -, -, -, gM, gML, gout, gr, gd⟩
    refine IEnds.set (by lq_side []) (reads_reg rfl) (by simp [Expr.cost] <;> omega) ?_
    refine ⟨fun i q => gM i q q.isLt, fun z h1 h2 => ?_, fun z hz => gout z (by omega)⟩
    have hW0 : 0 < W := by
      rcases Nat.eq_zero_or_pos W with h | h
      · subst h; simp at h2; omega
      · exact h
    have hz : z = ((z.toNat / W * W + z.toNat % W : ℕ) : ℤ) := by
      rw [Nat.div_add_mod']; omega
    have hzl : z.toNat < d*W := by
      have : z < (d : ℤ)*(W : ℤ) := by exact_mod_cast h2
      omega
    have ht : z.toNat / W < d := by
      rw [Nat.div_lt_iff_lt_mul hW0]; exact hzl
    have := gML (z.toNat / W) ht (z.toNat % W) (Nat.mod_lt _ hW0)
    rw [hz]; push_cast at this ⊢
    convert this using 1
    ring

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `cnt` and `cand` of the locator pass
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

theorem lpCnt_spec : LpCntSpec := by
  refine ⟨40, ?_⟩
  intro lim P b hInst dep rb lo hi comp f μ r hSpace hOne hlh hRoom hF hLive
  have hb : P[b+4]? = some lpCntBody := by rw [locPassLib_at hInst 4 (by norm_num)]; rfl
  refine IMeets.of_body hb ?_
  unfold lpCntBody
  let cnt : ℕ → ℕ := fun j => ((Finset.Ico lo (lo+j)).filter fun q => xor (f q) comp = true).card
  have hcnt (j : ℕ) : cnt (j+1) = cnt j + (if xor (f (lo+j)) comp = true then 1 else 0) := by
    simp only [cnt]
    rw [show lo+(j+1) = (lo+j).succ by omega, Nat.Ico_succ_right_eq_insert_Ico (by omega),
      Finset.filter_insert]
    split
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  have hcntle (j : ℕ) : cnt j ≤ j := by
    simp only [cnt]
    calc _ ≤ (Finset.Ico lo (lo+j)).card := Finset.card_filter_le _ _
      _ = j := by simp
  have hcW : ((comp.toNat : ℕ) : ℤ) ≤ 1 := by cases comp <;> simp
  have hhW : (hi : ℤ) ≤ lim.word := by omega
  let Inv : ℕ → State → Set ℤ → Prop := fun j σ r' =>
    σ.loc 0 = rb ∧ σ.loc 1 = comp.toNat ∧ σ.loc 2 = lo ∧ σ.loc 3 = hi ∧ σ.loc 4 = cnt j ∧
      σ.mem = μ ∧ r = r'
  refine IEnds.seq 2 (IEnds.set (x := 4) (e := k 0) (by simp [Expr.Safe]; omega) trivial
    (by simp [Expr.cost]) (Q := fun σ r' => σ.loc 0 = rb ∧ σ.loc 1 = comp.toNat ∧ σ.loc 2 = lo ∧
      σ.loc 3 = hi ∧ σ.loc 4 = 0 ∧ σ.mem = μ ∧ r = r') ?_) ?_ (by omega)
  · simp [frame, Expr.val]
  rintro σ r' ⟨h0, h1, h2, h3, h4, hm, rfl⟩
  refine IEnds.seq ((hi-lo)*((v 3 -' v 2).cost+30+7)+(v 3 -' v 2).cost+5)
    (IEnds.for (i := 5) (hi := v 3 -' v 2) (Q := fun σ r' => Inv (hi-lo) σ r') Inv (hi-lo) 30
      ?_ ?_ (fun σ r' _ h => h) ?_ (by omega) le_rfl) ?_ (by simp [Expr.cost]; omega)
  · simp only [Inv, Function.update_of_ne (show (0 : ℕ) ≠ 5 by decide),
      Function.update_of_ne (show (1 : ℕ) ≠ 5 by decide), Function.update_of_ne (show (2 : ℕ) ≠ 5 by decide),
      Function.update_of_ne (show (3 : ℕ) ≠ 5 by decide), Function.update_of_ne (show (4 : ℕ) ≠ 5 by decide)]
    refine ⟨h0, h1, h2, h3, by simp [h4, cnt], hm, ?_⟩
    trivial
  · rintro j σ r' hj hc ⟨g0, g1, g2, g3, g4, gm, rfl⟩
    have hq := hF (lo+j) (by omega) (by omega)
    have hl := hLive (lo+j) (by omega) (by omega)
    have hcell : σ.mem (rb+lo+j) = if f (lo+j) then 1 else 0 := by
      rw [gm, show rb+lo+j = rb+(lo+j) by omega, hq]
    have hcj := hcntle j
    -- load the flag
    refine IEnds.seq 8 (IEnds.set (x := 6) (e := M (v 0 +' v 2 +' v 5))
      (Q := fun σ' r'' => σ'.loc = Function.update σ.loc 6 (if f (lo+j) then 1 else 0) ∧
        σ'.mem = σ.mem ∧ r = r'') ?_ ?_ (by simp [Expr.cost]) ?_) ?_ (by omega)
    · simp only [Expr.Safe, Expr.val, Op.eval, g0, g2, hc, Limits.Addr]
      refine ⟨⟨⟨trivial, trivial, by rw [abs_le]; constructor <;> omega⟩, trivial,
        by rw [abs_le]; constructor <;> omega⟩, by omega, by omega⟩
    · simp only [OracleNativeExpressionReads, Expr.val, Op.eval, g0, g2, hc]
      refine ⟨⟨⟨trivial, trivial⟩, trivial⟩, ?_⟩
      convert hl using 1
      push_cast; ring
    · refine ⟨?_, rfl, rfl⟩
      congr 1
      simp only [Expr.val, Op.eval, g0, g2, hc]
      rw [show ((rb : ℤ)+lo+j).toNat = rb+lo+j by omega, hcell]
    rintro σ1 r1 ⟨l1, m1, rfl⟩
    have e1 : σ1.loc 1 = comp.toNat := by rw [l1, Function.update_of_ne (by decide), g1]
    have e6 : σ1.loc 6 = if f (lo+j) then 1 else 0 := by rw [l1, Function.update_self]
    -- complement
    refine IEnds.seq 10 (IEnds.ite (c := v 1 =' k 1) (s₁ := .set 6 (k 1 -' v 6)) (s₂ := .skip)
      (Q := fun σ' r'' => σ'.loc = Function.update σ1.loc 6
        (if xor (f (lo+j)) comp = true then 1 else 0) ∧ σ'.mem = σ1.mem ∧ r = r'')
      ⟨trivial, by simp [Expr.Safe]; omega⟩ ⟨trivial, trivial⟩ ?_ ?_ (by simp [Cond.cost, Expr.cost]))
      ?_ (by omega)
    · intro hc1
      have hct : comp = true := by
        simp only [Cond.Holds, Expr.val, e1] at hc1
        cases comp <;> simp_all
      refine IEnds.set ⟨by simp [Expr.Safe]; omega, trivial, ?_⟩ ⟨trivial, trivial⟩
        (by simp [Expr.cost]) ⟨?_, rfl, rfl⟩
      · simp only [Expr.val, Op.eval, e6]
        split <;> simp <;> omega
      · simp only [Expr.val, Op.eval, e6, hct]
        congr 1
        cases f (lo+j) <;> simp
    · intro hc1
      have hct : comp = false := by
        simp only [Cond.Holds, Expr.val, e1] at hc1
        cases comp <;> simp_all
      refine IEnds.skip ⟨?_, rfl, rfl⟩
      subst hct
      simp only [Bool.xor_false]
      rw [← e6, Function.update_eq_self]
    rintro σ2 r2 ⟨l2, m2, rfl⟩
    have e4 : σ2.loc 4 = cnt j := by
      rw [l2, Function.update_of_ne (by decide), l1, Function.update_of_ne (by decide), g4]
    have e6' : σ2.loc 6 = if xor (f (lo+j)) comp = true then 1 else 0 := by
      rw [l2, Function.update_self]
    refine IEnds.set ⟨trivial, trivial, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ?_
    · simp only [Expr.val, Op.eval, e4, e6']
      split <;> rw [abs_le] <;> constructor <;> omega
    · refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩⟩
      · simp only [Function.update_of_ne (show (5 : ℕ) ≠ 4 by decide), l2,
          Function.update_of_ne (show (5 : ℕ) ≠ 6 by decide), l1, hc]
      · simp only [Function.update_of_ne (show (0 : ℕ) ≠ 5 by decide),
          Function.update_of_ne (show (0 : ℕ) ≠ 4 by decide), l2,
          Function.update_of_ne (show (0 : ℕ) ≠ 6 by decide), l1, g0]
      · simp only [Function.update_of_ne (show (1 : ℕ) ≠ 5 by decide),
          Function.update_of_ne (show (1 : ℕ) ≠ 4 by decide), l2,
          Function.update_of_ne (show (1 : ℕ) ≠ 6 by decide), l1, g1]
      · simp only [Function.update_of_ne (show (2 : ℕ) ≠ 5 by decide),
          Function.update_of_ne (show (2 : ℕ) ≠ 4 by decide), l2,
          Function.update_of_ne (show (2 : ℕ) ≠ 6 by decide), l1, g2]
      · simp only [Function.update_of_ne (show (3 : ℕ) ≠ 5 by decide),
          Function.update_of_ne (show (3 : ℕ) ≠ 4 by decide), l2,
          Function.update_of_ne (show (3 : ℕ) ≠ 6 by decide), l1, g3]
      · simp only [Function.update_of_ne (show (4 : ℕ) ≠ 5 by decide), Function.update_self,
          Expr.val, Op.eval, e4, e6', hcnt]
        split <;> push_cast <;> ring
      · simp only [m2, m1, gm]
  · rintro j σ r' hj hc ⟨g0, g1, g2, g3, -⟩
    refine ⟨⟨trivial, trivial, ?_⟩, ?_, ⟨trivial, trivial⟩⟩
    · simp only [Expr.val, Op.eval, g3, g2]; rw [abs_le]; constructor <;> omega
    · simp only [Expr.val, Op.eval, g3, g2]; omega
  · rintro σ r' ⟨g0, g1, g2, g3, g4, gm, rfl⟩
    refine IEnds.set trivial trivial (by simp only [Expr.cost]; omega) ⟨?_, ?_, le_rfl⟩
    · simp only [Function.update_self, Expr.val, g4, cnt]
      congr 2
      rw [Nat.add_sub_cancel' hlh]
    · simp [gm]

end Frontier
end APSPResearch

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate


theorem lp_bit_step (a e : ℕ) :
    a % 2^(e+1) = a % 2^e + 2^e*(a / 2^e % 2) ∧ a % 2^e < 2^e ∧ a / 2^e % 2 < 2 :=
  ⟨Nat.mod_pow_succ, Nat.mod_lt _ (by positivity), Nat.mod_lt _ (by norm_num)⟩

theorem lpCand_spec : LpCandSpec := by
  refine ⟨100, ?_⟩
  intro lim P b hInst dep d a V μ r hSpace hPow ha hRoom
  have hb : P[b+8]? = some lpCandBody := by rw [locPassLib_at hInst 8 (by norm_num)]; rfl
  refine IMeets.of_body hb ?_
  unfold lpCandBody
  have hdW : (d : ℤ) ≤ lim.word := by
    have : d < 2^d := Nat.lt_two_pow_self
    omega
  have haW : (a : ℤ) ≤ lim.word := by
    have : (a : ℤ) < ((2^d : ℕ) : ℤ) := by exact_mod_cast ha
    omega
  have hTime : d*(1+(30*d+40)+7)+1+5+4 ≤ 100*(d+1)^2 := by nlinarith
  -- outer invariant
  let Inv : ℕ → State → Set ℤ → Prop := fun t σ r' =>
    σ.loc 0 = d ∧ σ.loc 1 = a ∧ σ.loc 2 = V ∧ σ.loc 3 = ((a % 2^(d-t) : ℕ) : ℤ) ∧
      (∀ u < t, σ.mem (V+u) = ((a / 2^(d-1-u) % 2 : ℕ) : ℤ)) ∧
      (∀ z, (z < V ∨ V+t ≤ z) → σ.mem z = μ z) ∧ r ⊆ r' ∧
      (∀ u < t, ((V+u : ℕ) : ℤ) ∈ r')
  refine IEnds.seq 2 (IEnds.set (x := 3) (e := v 1) trivial trivial (by simp [Expr.cost])
    (Q := fun σ r' => σ.loc 0 = d ∧ σ.loc 1 = a ∧ σ.loc 2 = V ∧ σ.loc 3 = a ∧ σ.mem = μ ∧
      r = r') (by simp [frame, Expr.val, Function.update_apply])) ?_ (by omega)
  rintro σ r' ⟨h0, h1, h2, h3, hm, rfl⟩
  refine IEnds.seq (d*((v 0).cost+(30*d+40)+7)+(v 0).cost+5)
    (IEnds.for (i := 4) (hi := v 0) (Q := fun σ r' => Inv d σ r') Inv d (30*d+40)
      ?_ ?_ (fun σ r' _ h => h) ?_ hdW le_rfl) ?_ (by simp only [Expr.cost]; omega)
  · refine ⟨by simp [h0], by simp [h1], by simp [h2], ?_, fun u hu => by omega,
      fun z _ => by simp [hm], le_rfl, fun u hu => by omega⟩
    simp [h3, Nat.mod_eq_of_lt ha]
  · rintro t σ r' ht hc ⟨g0, g1, g2, g3, gb, gk, gr, gl⟩
    set e := d-1-t with he
    have hpe : 2^e ≤ 2^d := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hde : d-t = e+1 := by omega
    obtain ⟨hsplit, hlow, hbit⟩ := lp_bit_step a e
    -- p := 1
    refine IEnds.seq 2 (IEnds.set (x := 5) (e := k 1) (by simp [Expr.Safe]; omega) trivial
      (by simp [Expr.cost]) (Q := fun σ' r'' => σ' = { σ with loc := Function.update σ.loc 5 1 } ∧
        r' = r'') ⟨by simp [Expr.val], rfl⟩) ?_ (by omega)
    rintro σ1 r1 ⟨rfl, rfl⟩
    -- inner doubling loop
    let J : ℕ → State → Set ℤ → Prop := fun u σ' r'' =>
      (∀ x, x ≠ 5 → x ≠ 6 → σ'.loc x = σ.loc x) ∧ σ'.loc 5 = ((2^u : ℕ) : ℤ) ∧ σ'.mem = σ.mem ∧
        r' = r''
    refine IEnds.seq (e*((v 0 -' k 1 -' v 4).cost+8+7)+(v 0 -' k 1 -' v 4).cost+5)
      (IEnds.for (i := 6) (hi := v 0 -' k 1 -' v 4) (Q := fun σ' r'' => J e σ' r'') J e 8
        ?_ ?_ (fun σ r' _ h => h) ?_ (by omega) le_rfl) ?_ (by simp only [Expr.cost]; omega)
    · refine ⟨fun x h5 h6 => ?_, by simp, rfl, rfl⟩
      simp [Function.update_apply, h5, h6]
    · rintro u σ' r'' hu hc' ⟨k0, k5, km, rfl⟩
      have hpu : 2^(u+1) ≤ 2^d := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpu' : ((2^u : ℕ) : ℤ)+((2^u : ℕ) : ℤ) ≤ lim.word := by
        have : 2^u+2^u ≤ 2^d := by rw [← two_mul, ← pow_succ']; exact hpu
        have : (((2^u+2^u : ℕ)) : ℤ) ≤ ((2^d : ℕ) : ℤ) := by exact_mod_cast this
        push_cast at this ⊢; push_cast at hPow; omega
      refine IEnds.set ⟨trivial, trivial, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]) ⟨?_, ?_⟩
      · simp only [Expr.val, Op.eval, k5]
        have hp0 : (0 : ℤ) ≤ (2 : ℤ)^u := by positivity
        rw [abs_le]; constructor <;> push_cast at hpu' ⊢ <;> omega
      · simp [Function.update_apply, hc']
      · refine ⟨fun x h5 h6 => ?_, ?_, km, rfl⟩
        · simp [Function.update_apply, h5, h6, k0 x h5 h6]
        · simp only [Function.update_apply]; simp [Expr.val, Op.eval, k5, pow_succ]; ring
    · rintro u σ' r'' hu hc' ⟨k0, -, -, -⟩
      have e0 := k0 0 (by decide) (by decide)
      have e4 := k0 4 (by decide) (by decide)
      refine ⟨⟨⟨trivial, by simp [Expr.Safe]; omega, ?_⟩, trivial, ?_⟩, ?_, ⟨⟨trivial, trivial⟩, trivial⟩⟩
      · simp only [Expr.val, Op.eval, e0, g0]; rw [abs_le]; constructor <;> omega
      · simp only [Expr.val, Op.eval, e0, e4, g0, hc]; rw [abs_le]; constructor <;> omega
      · simp only [Expr.val, Op.eval, e0, e4, g0, hc]; omega
    rintro σ2 r2 ⟨k0, k5, km, rfl⟩
    have e0 : σ2.loc 0 = d := by rw [k0 0 (by decide) (by decide)]; simp [g0]
    have e2 : σ2.loc 2 = V := by rw [k0 2 (by decide) (by decide)]; simp [g2]
    have e3 : σ2.loc 3 = ((a % 2^(e+1) : ℕ) : ℤ) := by
      rw [k0 3 (by decide) (by decide)]; simp [g3, hde]
    have e4 : σ2.loc 4 = t := by rw [k0 4 (by decide) (by decide)]; simp [hc]
    have hVt : V+t < lim.space := by omega
    have hcell : ∀ (bit : ℕ), bit < 2 → bit = a / 2^e % 2 →
        (∀ u < t+1, Function.update σ.mem (V+t) (bit : ℤ) (V+u) =
          ((a / 2^(d-1-u) % 2 : ℕ) : ℤ)) ∧
        (∀ z, (z < V ∨ V+(t+1) ≤ z) → Function.update σ.mem (V+t) (bit : ℤ) z = μ z) := by
      intro bit _ hbe
      refine ⟨fun u hu => ?_, fun z hz => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
        · rw [Function.update_of_ne (by omega)]; exact gb u hu
        · rw [Function.update_self, hbe]
      · rw [Function.update_of_ne (by omega)]; exact gk z (by omega)
    by_cases hlt : a % 2^e + 2^e*(a / 2^e % 2) < 2^e
    · -- bit 0
      have hb0 : a / 2^e % 2 = 0 := by
        rcases (show a / 2^e % 2 = 0 ∨ a / 2^e % 2 = 1 by omega) with h | h
        · exact h
        · rw [h] at hlt; omega
      refine IEnds.ite ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (fun _ => ?_) (fun hn => ?_)
        (by simp [Cond.cost, Expr.cost]; omega)
      · refine IEnds.store ⟨trivial, trivial, ?_⟩ (by simp [Expr.Safe]; omega) ?_
          ⟨trivial, trivial⟩ trivial (by simp [Expr.cost]; omega) ?_
        · simp only [Expr.val, Op.eval, e2, e4]; rw [abs_le]; constructor <;> omega
        · simp only [Limits.Addr, Expr.val, Op.eval, e2, e4]; constructor <;> omega
        · have hv : ((v 2 +' v 4).val σ2).toNat = V+t := by
            simp only [Expr.val, Op.eval, e2, e4]; omega
          obtain ⟨hc1, hc2⟩ := hcell 0 (by norm_num) hb0.symm
          refine ⟨?_, ?_⟩
          · exact e4
          · refine ⟨by simp [Function.update_apply, e0, g0], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [show (4 : ℕ) = 4 from rfl]; simp [Function.update_apply, k0 1 (by decide) (by decide), g1]
            · simp [Function.update_apply, e2]
            · simp only [Function.update_apply, show (3 : ℕ) ≠ 4 from by decide, if_false, e3]
              rw [hsplit, hb0, show d-(t+1) = e by omega]; simp
            · intro u hu; simp only [hv, km, Nat.cast_zero] at hc1 ⊢; exact hc1 u hu
            · intro z hz; simp only [hv, km, Nat.cast_zero] at hc2 ⊢; exact hc2 z hz
            · exact gr.trans (Set.subset_insert _ _)
            · intro u hu
              rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
              · exact Set.mem_insert_of_mem _ (gl u hu)
              · simp only [Expr.val, Op.eval, e2, e4]; push_cast; exact Set.mem_insert _ _
      · exfalso; apply hn
        simp only [Cond.Holds, Expr.val, e3, k5]
        rw [hsplit]; exact_mod_cast hlt
    · -- bit 1
      have hb1 : a / 2^e % 2 = 1 := by
        rcases (show a / 2^e % 2 = 0 ∨ a / 2^e % 2 = 1 by omega) with h | h
        · rw [h] at hlt; omega
        · exact h
      refine IEnds.ite ⟨trivial, trivial⟩ ⟨trivial, trivial⟩ (fun hy => ?_) (fun _ => ?_)
        (by simp [Cond.cost, Expr.cost]; omega)
      · exfalso
        simp only [Cond.Holds, Expr.val, e3, k5] at hy
        rw [hsplit] at hy; exact hlt (by exact_mod_cast hy)
      · refine IEnds.seq 5 (IEnds.store ⟨trivial, trivial, ?_⟩ (by simp [Expr.Safe]; omega) ?_
          ⟨trivial, trivial⟩ trivial (by simp [Expr.cost])
          (Q := fun σ' r'' => σ' = { σ2 with mem := Function.update σ2.mem (V+t) 1 } ∧
            r'' = insert ((V+t : ℕ) : ℤ) r') ⟨?_, ?_⟩) ?_ (by simp [Cond.cost, Expr.cost]; omega)
        · simp only [Expr.val, Op.eval, e2, e4]; rw [abs_le]; constructor <;> omega
        · simp only [Limits.Addr, Expr.val, Op.eval, e2, e4]; constructor <;> omega
        · congr 2; simp only [Expr.val, Op.eval, e2, e4]; omega
        · simp only [Expr.val, Op.eval, e2, e4]; push_cast; rfl
        rintro σ3 r3 ⟨rfl, rfl⟩
        obtain ⟨hc1, hc2⟩ := hcell 1 (by norm_num) hb1.symm
        refine IEnds.set ⟨trivial, trivial, ?_⟩ ⟨trivial, trivial⟩ (by simp [Expr.cost]; omega)
          ⟨?_, ?_⟩
        · simp only [Expr.val, Op.eval, e3, k5]; rw [abs_le]
          have : a % 2^(e+1) < 2^d := lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
            (Nat.pow_le_pow_right (by norm_num) (by omega))
          have h1 : ((a % 2^(e+1) : ℕ) : ℤ) < ((2^d : ℕ) : ℤ) := by exact_mod_cast this
          have h2 : ((2^e : ℕ) : ℤ) ≤ ((2^d : ℕ) : ℤ) := by exact_mod_cast hpe
          have h3 : (0 : ℤ) ≤ ((2^e : ℕ) : ℤ) := by positivity
          have h4 : (0 : ℤ) ≤ ((a % 2^(e+1) : ℕ) : ℤ) := by positivity
          constructor <;> omega
        · simp [Function.update_apply, e4]
        · refine ⟨by simp [Function.update_apply, e0], ?_, by simp [Function.update_apply, e2], ?_,
            ?_, ?_, ?_, ?_⟩
          · simp [Function.update_apply, k0 1 (by decide) (by decide), g1]
          · simp only [Function.update_apply, show (3 : ℕ) ≠ 4 from by decide, if_false,
              if_true, Expr.val, Op.eval, e3, k5]
            rw [show d-(t+1) = e by omega, hsplit, hb1]; push_cast; ring
          · intro u hu; simpa [km] using hc1 u hu
          · intro z hz; simpa [km] using hc2 z hz
          · exact gr.trans (Set.subset_insert _ _)
          · intro u hu
            rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu | rfl
            · exact Set.mem_insert_of_mem _ (gl u hu)
            · exact Set.mem_insert _ _
  · rintro t σ r' ht hc ⟨g0, -⟩
    exact ⟨trivial, by simp [Expr.val, g0], trivial⟩
  · rintro σ r' ⟨g0, g1, g2, g3, gb, gk, gr, gl⟩
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp only [Expr.cost]; omega) ?_
    refine ⟨fun u hu => gb u hu, fun z hz => gk z ?_, gr, fun i hi hl => ?_⟩
    · unfold Outside at hz; omega
    · have := gl i.toNat (by omega)
      simpa [show ((i.toNat : ℕ) : ℤ) = i by omega] using this

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `rank` of the locator pass: the existing prefix-rank test with initialized runs
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

theorem lpPrefixRank_initialized {lim : Limits} {P : Program} {d t b A n SW count : ℕ}
    {μ : ℕ → ℤ} {out : State} {r : Set ℤ} (hInst : Installed P b (locPassLib b))
    (hCount : count ≤ n)
    (h : Exec lim P d (selectorLocatorPrefixRankBody (b+15)) ⟨frame [A, n, SW, count], μ⟩ out t)
    (hA : oracleLightDenseSpan r A (n*n)) :
    ∃ r', OracleNativeInitializedExec lim P d (selectorLocatorPrefixRankBody (b+15))
      ⟨frame [A, n, SW, count], μ⟩ out t r r' ∧ r ⊆ r' := by
  have hStage : P[b+15]? = some (selectorGoodBinaryStageBody (b+16) (b+17) (b+19)) := by
    rw [locPassLib_at hInst 15 (by norm_num)]; rfl
  have hFind : P[b+16]? = some selectorGoodBinaryPivotBody := by
    rw [locPassLib_at hInst 16 (by norm_num)]; rfl
  have hMS : P[b+17]? = some (selectorGoodBinaryMaybeSwapBody (b+18)) := by
    rw [locPassLib_at hInst 17 (by norm_num)]; rfl
  have hSwap : P[b+18]? = some (selectorGoodBinarySwapBody (b+13)) := by
    rw [locPassLib_at hInst 18 (by norm_num)]; rfl
  have hCopy : P[b+13]? = some copyBody := by rw [locPassLib_at hInst 13 (by norm_num)]; rfl
  have hElim : P[b+19]? = some (selectorGoodBinaryEliminateBody (b+20)) := by
    rw [locPassLib_at hInst 19 (by norm_num)]; rfl
  have hRowAdd : P[b+20]? = some selectorGoodBinaryRowAddBody := by
    rw [locPassLib_at hInst 20 (by norm_num)]; rfl
  unfold selectorLocatorPrefixRankBody at h ⊢
  cases h with | seq hSet h =>
  cases h with | seq hFor hRet =>
  cases hSet with | set hs0 =>
  obtain ⟨ready, hT, hInv⟩ := oracleNativeFor_initialized (m := count) (r := r) (v 3) _
    (fun j σ live => σ.loc 5 = j ∧ σ.loc 0 = A ∧ σ.loc 1 = n ∧ σ.loc 2 = SW ∧ σ.loc 3 = count ∧
      r ⊆ live)
    hFor (by simp [frame, Function.update_apply]) (by
      rintro i σ live ⟨h5, -, -, -, h3, -⟩
      exact ⟨h5, by simp [Expr.val, h3], trivial⟩) (by
      rintro j hj a b' work live ⟨h5, h0, h1, h2, h3, hr⟩ hBody
      cases hBody with
      | iteTrue hs hc hCall =>
        cases hCall with | call hArgs hCode hDepth hRun =>
        rw [hStage, Option.some.injEq] at hCode
        subst hCode
        have hv : ([v 0, v 1, v 2, v 5] : List Expr).map (·.val a) = [(A : ℤ), n, SW, j] := by
          simp [Expr.val, h0, h1, h2, h5]
        rw [hv] at hRun
        obtain ⟨fin, hTr⟩ := oracleLightGoodBinaryStage_initialized (ready := live) hFind hMS
          hSwap hCopy hElim hRowAdd hRun
          (by intro i hi hl; simp [frame] at hl ⊢; exact hr (hA i hi (by push_cast; exact hl)))
          (by simp [frame])
          (by simp [frame]; omega)
        refine ⟨fin, .iteTrue hs hc ⟨trivial, trivial⟩
          (.call hArgs (by intro e he; simp at he; rcases he with rfl | rfl | rfl | rfl <;> trivial)
            hStage hDepth (by rw [hv]; exact hTr)), ?_⟩
        refine ⟨by simp [Function.update_apply, Expr.val, Op.eval, h5], by
          simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
          by simp [Function.update_apply, h2], by simp [Function.update_apply, h3],
          hr.trans hTr.keeps⟩
      | iteFalse hs hc hSkip =>
        cases hSkip
        refine ⟨live, .iteFalse hs hc ⟨trivial, trivial⟩ .skip, ?_⟩
        refine ⟨by simp [Function.update_apply, Expr.val, Op.eval, h5], by
          simp [Function.update_apply, h0], by simp [Function.update_apply, h1],
          by simp [Function.update_apply, h2], by simp [Function.update_apply, h3], hr⟩)
  cases hRet with | set hs =>
  exact ⟨ready, .seq (.set hs0 trivial) (.seq hT (.set hs trivial)), hInv.2.2.2.2.2⟩

theorem lpRankTime_le (n count : ℕ) (h : count ≤ n) :
    selectorLocatorPrefixRankTime n count ≤ 1000*(n+1)^3 := by
  have hs : selectorGoodBinaryStageTime n+50 ≤ 1000*(n+1)^2 := by
    unfold selectorGoodBinaryStageTime selectorGoodBinaryPivotTime selectorGoodBinarySwapTime
      selectorGoodBinaryEliminateTime selectorGoodBinaryRowAddTime
    simp only [copyTime]
    nlinarith
  unfold selectorLocatorPrefixRankTime
  have := Nat.mul_le_mul h hs
  nlinarith

theorem lpRank_spec : LpRankSpec := by
  refine ⟨1000, ?_⟩
  intro lim P b hInst dep A n SW count Am μ r hDep hSpace hOne hCount hASW hSW hLoad hAl
  have hb : P[b+14]? = some (selectorLocatorPrefixRankBody (b+15)) := by
    rw [locPassLib_at hInst 14 (by norm_num)]; rfl
  have hStage : P[b+15]? = some (selectorGoodBinaryStageBody (b+16) (b+17) (b+19)) := by
    rw [locPassLib_at hInst 15 (by norm_num)]; rfl
  have hFind : P[b+16]? = some selectorGoodBinaryPivotBody := by
    rw [locPassLib_at hInst 16 (by norm_num)]; rfl
  have hMS : P[b+17]? = some (selectorGoodBinaryMaybeSwapBody (b+18)) := by
    rw [locPassLib_at hInst 17 (by norm_num)]; rfl
  have hSwap : P[b+18]? = some (selectorGoodBinarySwapBody (b+13)) := by
    rw [locPassLib_at hInst 18 (by norm_num)]; rfl
  have hCopy : P[b+13]? = some copyBody := by rw [locPassLib_at hInst 13 (by norm_num)]; rfl
  have hElim : P[b+19]? = some (selectorGoodBinaryEliminateBody (b+20)) := by
    rw [locPassLib_at hInst 19 (by norm_num)]; rfl
  have hRowAdd : P[b+20]? = some selectorGoodBinaryRowAddBody := by
    rw [locPassLib_at hInst 20 (by norm_num)]; rfl
  have hM := selectorLocatorPrefixRank_meets (d := dep) (base := A) (scratch := SW) (count := count)
    Am hb hStage hFind hMS hSwap hCopy hElim hRowAdd hCount (by omega) (by omega) hSW
    (by unfold Apart; omega) hSpace hOne hLoad
  refine (IMeets.of_meets (r := r) (Rl := fun _ r' => r ⊆ r') hM ?_).mono ?_ ?_
  · intro body out t hb' he
    rw [hb, Option.some.injEq] at hb'
    subst hb'
    exact lpPrefixRank_initialized hInst hCount he hAl
  · exact lpRankTime_le n count hCount
  · rintro ret μ' r' ⟨⟨hRet, hOut⟩, hr⟩
    refine ⟨by rcases Classical.em (SelectorLocatorPrefixIndependent Am count) with h | h <;>
      simp [hRet, h], fun z hz => hOut z (by unfold Outside; omega) (by unfold Outside; omega),
      hr⟩

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `row` of the locator pass, from the specifications of its callees
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate

theorem lpCnt_count {W F : ℕ} (S : Fin F → Finset (Fin W)) (comp : Bool) (i : Fin F)
    (lo hi : ℕ) (hhi : hi ≤ W) :
    ((Finset.Ico lo hi).filter fun q => xor (lpRowFlag S i q) comp = true).card =
      lpCount (locPassSubsets S comp) i lo hi := by
  unfold lpCount
  congr 1
  apply Finset.filter_congr
  intro q hq
  rw [lpRowFlag_comp _ _ _ _ (by simp at hq; omega)]

theorem lpCount_le {W F : ℕ} (S : Fin F → Finset (Fin W)) (i : Fin F) (lo hi : ℕ) :
    lpCount S i lo hi ≤ hi-lo := by
  unfold lpCount
  calc _ ≤ (Finset.Ico lo hi).card := Finset.card_filter_le _ _
    _ = hi-lo := Nat.card_Ico _ _

theorem lpLimbs_ge (d W : ℕ) (hd : d ≤ W) : d ≤ lpLimbs d W := by
  unfold lpLimbs
  rcases Nat.eq_zero_or_pos d with h | h
  · omega
  · have : d ≤ d*W := Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem reads_regs {σ : State} {r : Set ℤ} (args : List Expr)
    (h : args.all oracleNativeRegisterExpr = true) : ∀ e ∈ args, OracleNativeExpressionReads σ r e :=
  fun e he => reads_reg (List.all_eq_true.mp h e he)

theorem lpRow_spec_of (hC : LpCntSpec) (hG : LpGatherSpec) (hR : LpRankSpec) (hT : LpTermSpec) :
    LpRowSpec := by
  obtain ⟨Kc, hC⟩ := hC
  obtain ⟨Kg, hG⟩ := hG
  obtain ⟨Kr, hR⟩ := hR
  obtain ⟨Kt, hT⟩ := hT
  refine ⟨3*Kc+Kg+Kr+Kt+400, ?_⟩
  intro lim P b hInst dep d W F tab dst scr comp S j a z Aflag i μ r hDep hSpace hWord hdW ha
    hDst hTab hScr hTabH hTabL hMat hMatL hCand hCandL hAcc hAccL
  have hb : P[b+3]? = some (lpRowBody b) := by rw [locPassLib_at hInst 3 (by norm_num)]; rfl
  have hAddP : P[b+10]? = some selectorLocatorScoreAddBody := by
    rw [locPassLib_at hInst 10 (by norm_num)]; rfl
  set n := lpLimbs d W with hn
  set S' := locPassSubsets S comp with hS'
  set T := lpTarget d W F S comp Aflag with hTdef
  set Q := (W+1)^2*(n+1) with hQ
  have hdn : d ≤ n := lpLimbs_ge d W hdW
  have hQ1 : 1 ≤ Q := Nat.one_le_iff_ne_zero.mpr (by rw [hQ]; positivity)
  have hWQ : W+1 ≤ Q := by
    calc W+1 ≤ (W+1)^2 := by nlinarith
      _ ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  have hW2Q : (W+1)^2 ≤ Q := Nat.le_mul_of_pos_right _ (by omega)
  have hd3Q : (d+1)^3 ≤ Q := by
    calc (d+1)^3 = (d+1)^2*(d+1) := by ring
      _ ≤ (W+1)^2*(n+1) := Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 2) (by omega)
  have hnQ : n+1 ≤ Q := Nat.le_mul_of_pos_left _ (by positivity)
  have hKQ : (3*Kc+Kg+Kr+Kt+400)*Q = 3*(Kc*Q)+Kg*Q+Kr*Q+Kt*Q+400*Q := by ring
  have hLen : lpScratchLen d W = 4*n+2*d+d*d := rfl
  have hWF : W ≤ W*F ∨ F = 0 := by
    rcases Nat.eq_zero_or_pos F with h | h
    · right; exact h
    · left; exact Nat.le_mul_of_pos_right _ h
  have hwW : (W : ℤ) ≤ lim.word := by
    have : W < 2^(W+1) := Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have : W ≤ 2^(W+1)*((W+1)^3*(F+1)) := this.le.trans (Nat.le_mul_of_pos_right _ (by positivity))
    omega
  have hFour : 4 ≤ lim.word := by
    have hW1 : 1 ≤ W := by have := j.isLt; omega
    have h4 : 2^2 ≤ 2^(W+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hX : 1 ≤ (W+1)^3*(F+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have : 2^2 ≤ 2^(W+1)*((W+1)^3*(F+1)) := h4.trans (Nat.le_mul_of_pos_right _ (by omega))
    have : ((2^2 : ℕ) : ℤ) ≤ lim.word := le_trans (by exact_mod_cast this) hWord
    norm_num at this; omega
  have hSmall : 3 ≤ lim.word := by omega
  have hOne : 1 ≤ lim.word := by omega
  -- the row is in the table
  have hiW : i.val*W+W ≤ W*F := by
    have := Nat.mul_le_mul_right W (show i.val+1 ≤ F from i.isLt)
    rw [Nat.succ_mul] at this; rw [Nat.mul_comm W F]; omega
  set rb := tab+i.val*W with hrb
  have hflag : ∀ q, 0 ≤ q → q < W → μ (rb+q) = if lpRowFlag S i q then 1 else 0 := by
    intro q _ hq; rw [hrb, lpTab_flag hTabH i q hq]
  have hflagL : ∀ q, 0 ≤ q → q < W → ((rb+q : ℕ) : ℤ) ∈ r := by
    intro q _ hq
    have := hTabL (i.val*W+q) (by omega) (by push_cast; omega)
    rw [hrb]; push_cast at this ⊢; convert this using 1; ring
  -- cnt calls, restated at a common bound
  have cntSpec (lo hi : ℕ) (hlh : lo ≤ hi) (hhi : hi ≤ W) (μ0 : ℕ → ℤ) (r0 : Set ℤ)
      (hμ0 : ∀ q, lo ≤ q → q < hi → μ0 (rb+q) = μ (rb+q)) (hr0 : r ⊆ r0) :
      IMeets lim P (b+4) (dep+1) [(rb : ℤ), (comp.toNat : ℤ), lo, hi] μ0 r0 (Kc*Q)
        fun ret μ' r' => ret = (lpCount S' i lo hi : ℤ) ∧ μ' = μ0 ∧ r0 ⊆ r' :=
    (hC lim P b hInst (dep+1) rb lo hi comp (lpRowFlag S i) μ0 r0 hSpace hOne hlh (by omega)
      (fun q h1 h2 => by rw [hμ0 q h1 h2]; exact hflag q (by omega) (by omega))
      (fun q h1 h2 => hr0 (hflagL q (by omega) (by omega)))).mono
      (Nat.mul_le_mul_left _ (by omega)) (fun ret μ' r' ⟨h1, h2, h3⟩ =>
        ⟨by rw [h1, lpCnt_count S comp i lo hi hhi], h2, h3⟩)
  -- positions
  set V := scr+n with hV
  set acc := scr+n+d with hacc
  set X := scr+2*n+d with hX
  set Y := scr+3*n+d with hY
  set A := scr+4*n+d with hA
  set SW := scr+4*n+d+d*d with hSW
  have hEnd : scr+lpScratchLen d W = SW+d := by rw [hLen]; omega
  set L := lpList d W F S' T j a i with hL
  set c1 := lpCount S' i j.val (j.val+1) with hc1
  set c2 := lpCount S' i 0 j.val with hc2
  set rr := lpCount S' i (j.val+1) W with hrr
  have hLlen : L.length = c1+c2 := lpList_length d W F S' T j a i
  have hrrle : rr ≤ W-(j.val+1) := lpCount_le S' i _ _
  have hjW := j.isLt
  have hTerm := lpRowTerm_eq d W F S' T j a i
  rw [← hL, hLlen] at hTerm
  refine IMeets.of_body hb ?_
  unfold lpRowBody
  refine IEnds.setToThen (rb : ℤ) (by lp_side [hrb]) (reads_reg rfl) (by simp [Expr.cost]; omega) ?_
  refine IEnds.callToThen (cntSpec j.val (j.val+1) (by omega) (by omega) μ r (fun _ _ _ => rfl) le_rfl)
    (by lp_side []) (reads_regs _ rfl) (by omega) (by simp [Expr.cost]; omega) ?_
  rintro ret1 μ1 r1 ⟨hret1, hμ1, hr1⟩
  subst μ1
  refine IEnds.callToThen (cntSpec 0 j.val (by omega) (by omega) μ r1 (fun _ _ _ => rfl) hr1)
    (by lp_side []) (reads_regs _ rfl) (by omega) (by simp [Expr.cost]; omega) ?_
  rintro ret2 μ2 r2 ⟨hret2, hμ2, hr2⟩
  subst μ2
  refine IEnds.callToThen (cntSpec (j.val+1) W (by omega) le_rfl μ r2 (fun _ _ _ => rfl)
      (hr1.trans hr2))
    (by lp_side []) (reads_regs _ rfl) (by omega) (by simp [Expr.cost]; omega) ?_
  rintro ret3 μ3 r3 ⟨hret3, hμ3, hr3⟩
  subst μ3
  have hr03 : r ⊆ r3 := hr1.trans (hr2.trans hr3)
  have hc1le := lpCount_le S' i j.val (j.val+1)
  have hc2le := lpCount_le S' i 0 j.val
  have hrrle' := lpCount_le S' i (j.val+1) W
  refine IEnds.setToThen ((c1+c2 : ℕ) : ℤ) (by lp_side [hret1, hret2, hc1, hc2]) (reads_reg rfl)
    (by simp [Expr.cost]; omega) ?_
  refine IEnds.ite (by lp_side [hret3, hrr]) (condReads_reg rfl rfl).1 (fun hlt => ?_) (fun hge => ?_)
    (by simp [Cond.cost, Expr.cost]; omega)
  · -- the term vanishes
    have hlt' : d < c1+c2+rr := by
      simp [Cond.Holds, Expr.val, Op.eval, frame, hret3] at hlt; exact_mod_cast hlt
    refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]; omega) ?_
    refine ⟨0, z, by simp, by omega, hAcc, ?_, fun x _ => rfl, hr03⟩
    rw [hTerm, if_pos hlt']; simp
  · have hge' : c1+c2+rr ≤ d := by
      simp [Cond.Holds, Expr.val, Op.eval, frame, hret3, hrr] at hge
      rw [hc1, hc2]; omega
    have hLd : L.length ≤ d := by omega
    have hGm := (hG lim P b hInst (dep+1) d W F tab dst V A comp S T j a i μ r3 (by omega) hSpace
      hOne hdW ha hDst (by omega) (by omega) (by omega) hTabH (fun k h1 h2 => hr03 (hTabL k h1 h2))
      hMat (fun t ht q hq => hr03 (hMatL t ht q hq)) hCand (fun k h1 h2 => hr03 (hCandL k h1 h2))
      hLd).mono (T' := Kg*Q) (Nat.mul_le_mul_left _ hW2Q) (fun _ _ _ h => h)
    refine IEnds.callToThen hGm (by lp_side [hrb, hV, hA]) (reads_regs _ rfl) (by omega)
      (by simp [Expr.cost]; omega) ?_
    rintro ret4 μ4 r4 ⟨hLoad, hS4, hr4, hAl⟩
    have hRm := (hR lim P b hInst (dep+1) A d SW (c1+c2) (lpGatherMatrix L) μ4 r4 (by omega) hSpace
      hOne (by omega) (by omega) (by omega) hLoad hAl).mono (T' := Kr*Q)
      (Nat.mul_le_mul_left _ hd3Q) (fun _ _ _ h => h)
    refine IEnds.callToThen hRm (by lp_side [hA, hSW, hc1, hc2]) (reads_regs _ rfl) (by omega)
      (by simp [Expr.cost]; omega) ?_
    rintro ret5 μ5 r5 ⟨hret5, hS5, hr5⟩
    have hindiff : SelectorLocatorPrefixIndependent (lpGatherMatrix L) (c1+c2) ↔
        binaryIndependent L = true := by
      rw [← hLlen]; exact lpGather_independent L hLd
    -- acc is untouched so far
    have hAcc5 : BnHolds μ5 acc n z := lpBn_congr hAcc fun t ht => by
      rw [hS5 _ (by omega), hS4 _ (by unfold Outside; omega)]
    have hframe5 : ∀ x, (x < acc ∨ SW+d ≤ x) → μ5 x = μ x := fun x hx => by
      rw [hS5 _ (by omega), hS4 _ (by unfold Outside; omega)]
    have hr05 : r ⊆ r5 := hr03.trans (hr4.trans hr5)
    refine IEnds.ite (by lp_side []) (condReads_reg rfl rfl).2 (fun hok => ?_) (fun hnok => ?_)
      (by simp [Cond.cost, Expr.cost]; omega)
    · have hind : binaryIndependent L = true := by
        have : ret5 = 1 := by simpa [Cond.Holds, Expr.val, frame] using hok
        rw [hret5] at this
        by_contra hc
        rw [if_neg (fun h => hc (hindiff.mp h))] at this
        norm_num at this
      set shift := d*(W-1-j.val)-d*rr with hshift
      have hdm : d*rr ≤ d*(W-1-j.val) := Nat.mul_le_mul_left _ (by omega)
      have hdW' : d*(W-1-j.val) ≤ d*W := Nat.mul_le_mul_left _ (by omega)
      have hfit : shift+d*rr < n := by rw [hn]; unfold lpLimbs; omega
      have hsh : (d : ℤ)*((W : ℤ)-1-(j.val : ℤ))-(d : ℤ)*(rr : ℤ) = (shift : ℤ) := by
        rw [hshift, Nat.cast_sub hdm, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
          Nat.cast_sub (by omega)]
        push_cast; ring
      have hp1 : (0 : ℤ) ≤ (d : ℤ)*((W : ℤ)-1-(j.val : ℤ)) ∧
          (d : ℤ)*((W : ℤ)-1-(j.val : ℤ)) ≤ (n : ℤ) := by
        have : ((d*(W-1-j.val) : ℕ) : ℤ) = (d : ℤ)*((W : ℤ)-1-(j.val : ℤ)) := by
          rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [← this]; constructor <;> [positivity; (rw [hn]; unfold lpLimbs; exact_mod_cast (by omega))]
      have hp2 : (0 : ℤ) ≤ (d : ℤ)*(rr : ℤ) ∧ (d : ℤ)*(rr : ℤ) ≤ (n : ℤ) := by
        constructor
        · positivity
        · exact_mod_cast (show d*rr ≤ n by rw [hn]; unfold lpLimbs; omega)
      have hdrQ : (d+1)*(rr+1)*(n+1) ≤ Q := by
        rw [hQ, sq]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      have hTm := (hT lim P b hInst (dep+1) d X Y n (c1+c2) rr shift μ5 r5 (by omega) hSpace hSmall
        (by omega) hfit (by omega) (by omega)).mono (T' := Kt*Q)
        (Nat.mul_le_mul_left _ hdrQ) (fun _ _ _ h => h)
      rw [hrr] at hsh hp2
      refine IEnds.callToThen hTm (by lp_side [hX, hY, hc1, hc2, hret3, hsh]) (reads_regs _ rfl)
        (by omega) (by simp [Expr.cost]; omega) ?_
      rintro ret6 μ6 r6 ⟨hXv, hS6, hr6, hXl⟩
      have hAcc6 : BnHolds μ6 acc n z := lpBn_congr hAcc5 fun t ht => hS6 _ (by omega)
      have hAm := lpAdd_imeets (d := dep+1) (dst := acc) (src := X) (len := n) (r := r6) hAddP
        (by omega) (by omega) (by unfold Apart; omega) hSpace hSmall hAcc6 hXv
        (fun k hk => hr6 (hr05 (lpBn_live hAccL k hk))) (lpBn_live hXl)
      refine IEnds.callTo hAm (by lp_side [hacc, hX]) (reads_regs _ rfl) (by omega)
        (by simp [Expr.cost, selectorLocatorScoreAddTime]; omega) ?_
      rintro ret7 μ7 r7 ⟨c, z', hret7, hc, hz', hval, hS7, hr7⟩
      refine ⟨c, z', by simp [frame, hret7], hc, hz', ?_, fun x hx => ?_, hr05.trans (hr6.trans hr7)⟩
      · rw [hval, hTerm, if_neg (by omega), hind]
      · show μ7 x = μ x; rw [hS7 x (by unfold Outside; omega), hS6 x (by omega), hframe5 x (by omega)]
    · have hnind : binaryIndependent L = false := by
        have : ret5 ≠ 1 := by simpa [Cond.Holds, Expr.val, frame] using hnok
        rw [hret5] at this
        by_contra hc
        simp only [Bool.not_eq_false] at hc
        rw [if_pos (hindiff.mpr hc)] at this
        exact this rfl
      refine IEnds.set (by simp [Expr.Safe]; omega) trivial (by simp [Expr.cost]; omega) ?_
      refine ⟨0, z, by simp, by omega, hAcc5, ?_, fun x hx => hframe5 x (by omega), hr05⟩
      rw [hTerm, if_neg (by omega), hnind]
      simp [independentScoreNumerator]


end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# `frontierPC_locPass`: the native locator pass exists
-/

namespace APSPResearch
namespace Frontier

theorem lpMain_spec : LpMainSpec :=
  lpMain_spec_of (lpRound_spec_of lpCand_spec (lpScore_spec_of lpCand_spec
    (lpRow_spec_of lpCnt_spec lpGather_spec lpRank_spec lpTerm_spec)))

theorem frontierPC_locPass_done : stub_pi% @APSPResearch.Frontier.frontierPC_locPass.stmt :=
  frontierPC_locPass_of_main lpMain_spec

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Small procedures of the tables phase
-/

namespace APSPResearch
namespace Frontier

open Light

/-- `n/2` by counting. ABI `[n]`. -/
def pcHalfBody : Stmt :=
  .set 1 (k 0) ;;
  .while (v 1 +' v 1 +' k 2 <' v 0 +' k 1) (.set 1 (v 1 +' k 1)) ;;
  .set 0 (v 1)

theorem pcHalf_meets {lim : Limits} {P : Program} {d entry n : ℕ} {μ : ℕ → ℤ}
    (hEntry : P[entry]? = some pcHalfBody) (hWord : ((n+3 : ℕ) : ℤ) ≤ lim.word) :
    Meets lim P entry d [(n : ℤ)] μ (20*n+30) (fun ret out => ret = ((n/2 : ℕ) : ℤ) ∧ out = μ) := by
  obtain ⟨h,hh⟩ : ∃ h, h = n/2 := ⟨_,rfl⟩
  rw [← hh]
  have h2 : 2*h ≤ n ∧ n < 2*h+2 := by omega
  apply Meets.of_body hEntry
  unfold pcHalfBody
  push_cast at hWord
  light_set (0 : ℤ)
  let Inv (j : ℕ) (σ : State) := σ = ⟨frame (setLocal [(n : ℤ)] 1 (j : ℤ)),μ⟩
  refine Ends.next (15*h+10) ?_ (by simp [Expr.cost]; omega)
  refine (Ends.while (lim := lim) (P := P) (d := d) Inv h (fun _ => 5) (by simp [Inv]) ?_ ?_).mono
    ?_ (fun _ h => h)
  · intro j σ hj hσ
    change σ = _ at hσ
    subst σ
    have hj2 : 2*j+2 ≤ n := by omega
    refine ⟨by light_side,by simp [Cond.Holds,Expr.val,Op.eval,frame,setLocal]; omega,?_⟩
    light_set ((j+1 : ℕ) : ℤ)
    simp only [Inv,setLocal]
  · intro σ hσ
    change σ = _ at hσ
    subst σ
    refine ⟨by light_side,by simp [Cond.Holds,Expr.val,Op.eval,frame,setLocal]; omega,?_⟩
    exact Ends.setTo (h : ℤ) ⟨by simp [frame,setLocal],rfl⟩ (by light_side) (by light_time)
  · simp [Cond.cost,Expr.cost]
    omega

theorem pcHalf_initialized {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State}
    (h : Exec lim P d pcHalfBody σ σ' t) (r : Set ℤ) :
    ∃ r', OracleNativeInitializedExec lim P d pcHalfBody σ σ' t r r' :=
  oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) h
    (by intro p body hp; simp at hp) (by decide) r

/-- The six context fields of block `b`. -/
def pcTabCtxVal (tScr powers M dst rows b c : ℕ) : ℤ :=
  if c = 0 then tScr else if c = 1 then powers else if c = 2 then M else
    if c = 3 then ((dst+M*M*b : ℕ) : ℤ) else if c = 4 then 1 else rows

/-- Write the table contexts `[tScr,powers,M,dst+M·M·b,1,rows]` for `b < blocks`.
ABI `[ctx,blocks,tScr,powers,M,dst,rows]`. -/
def pcTabCtxBody : Stmt :=
  .set 7 (v 4 *' v 4) ;;
  .for 8 (v 1)
    (.store (v 0 +' k 6 *' v 8) (v 2) ;;
     .store (v 0 +' k 6 *' v 8 +' k 1) (v 3) ;;
     .store (v 0 +' k 6 *' v 8 +' k 2) (v 4) ;;
     .store (v 0 +' k 6 *' v 8 +' k 3) (v 5 +' v 7 *' v 8) ;;
     .store (v 0 +' k 6 *' v 8 +' k 4) (k 1) ;;
     .store (v 0 +' k 6 *' v 8 +' k 5) (v 6)) ;;
  .set 0 (k 0)

theorem pcTabCtx_meets {lim : Limits} {P : Program} {d entry ctx blocks tScr powers M dst rows : ℕ}
    {μ : ℕ → ℤ} (hEntry : P[entry]? = some pcTabCtxBody)
    (hCtx : ctx+6*blocks ≤ lim.space) (hDst : dst+M*M*blocks ≤ lim.space)
    (hMM : M*M ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hSix : 6 ≤ lim.word) :
    Meets lim P entry d [ctx,blocks,tScr,powers,M,dst,rows] μ (100*blocks+30)
      (fun _ out => (∀ b < blocks, ∀ c < 6, out (ctx+6*b+c) = pcTabCtxVal tScr powers M dst rows b c) ∧
        ∀ z, (z < ctx ∨ ctx+6*blocks ≤ z) → out z = μ z) := by
  apply Meets.of_body hEntry
  unfold pcTabCtxBody
  have hMMw : ((M*M : ℕ) : ℤ) ≤ lim.word := by
    have := (Nat.cast_le (α := ℤ)).mpr hMM
    omega
  push_cast at hMMw
  have hMM0 : (0 : ℤ) ≤ (M : ℤ)*M := by positivity
  have hDst' := (Nat.cast_le (α := ℤ)).mpr hDst
  push_cast at hDst'
  light_set (((M*M : ℕ) : ℤ)) using Nat.cast_mul
  let I (j : ℕ) (mem : ℕ → ℤ) := (∀ b < j, ∀ c < 6, mem (ctx+6*b+c) =
      pcTabCtxVal tScr powers M dst rows b c) ∧ ∀ z, (z < ctx ∨ ctx+6*j ≤ z) → mem z = μ z
  refine Ends.next (100*blocks+20)
    (Ends.forScratch [] I blocks 80 ⟨fun _ h => absurd h (Nat.not_lt_zero _),fun _ _ => rfl⟩ ?_ ?_
      (by intros; light_side) (by simp) (by simp) (by omega) ?_) ?_
  · intro j loc mem hj hI
    obtain ⟨hOld,hFrame⟩ := hI
    have hjb : j+1 ≤ blocks := hj
    have hMj : M*M*j+M*M ≤ M*M*blocks := by
      have := Nat.mul_le_mul_left (M*M) hjb
      rw [Nat.mul_succ] at this
      exact this
    have hz := Nat.cast_le (α := ℤ) |>.mpr hMj
    push_cast at hz
    have hz0 : (0 : ℤ) ≤ (M : ℤ)*M*j := by positivity
    light_store (ctx+6*j) (tScr : ℤ) using Nat.cast_add,Nat.cast_mul
    light_store (ctx+6*j+1) (powers : ℤ) using Nat.cast_add,Nat.cast_mul
    light_store (ctx+6*j+2) (M : ℤ) using Nat.cast_add,Nat.cast_mul
    light_store (ctx+6*j+3) ((dst+M*M*j : ℕ) : ℤ) using Nat.cast_add,Nat.cast_mul
    light_store (ctx+6*j+4) (1 : ℤ) using Nat.cast_add,Nat.cast_mul
    light_store (ctx+6*j+5) (rows : ℤ) using Nat.cast_add,Nat.cast_mul
    refine ⟨fun b hb c hc => ?_,fun z hz => ?_⟩
    · by_cases hbj : b = j
      · subst hbj
        interval_cases c <;> simp [pcTabCtxVal]
      · have hb' : b < j := by omega
        simp only [Function.update_apply]
        split_ifs <;> first | omega | exact hOld b hb' c hc
    · simp only [Function.update_apply]
      split_ifs <;> first | omega | exact hFrame z (by omega)
  · intro loc mem h
    exact Ends.setTo 0 h (by light_side) (by light_time)
  · simp [Expr.cost]
    omega
  · light_time

theorem pcTabCtx_initialized {lim : Limits} {P : Program} {d t : ℕ} {σ σ' : State}
    (h : Exec lim P d pcTabCtxBody σ σ' t) (r : Set ℤ) :
    ∃ r', OracleNativeInitializedExec lim P d pcTabCtxBody σ σ' t r r' :=
  oracleNativeInitializedExec_of_noHeapReads (allowed := fun _ => false) h
    (by intro p body hp; simp at hp) (by decide) r

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# The tables phase's main procedure
-/

namespace APSPResearch
namespace Frontier

open Light APSP.PriceCertificate
open scoped Matrix

/-- The packed inversion library, entry at `b`. -/
def pcInvLib (b : ℕ) : Program :=
  [oracleLightPhysicalRegionalPackedInversesBody (b+1) (b+5),
   oracleLightPhysicalRegionalOrderedSitesBody (b+2),
   walshPackedMaskLocatorBody (b+3) (b+4),
   walshPackedSelectorBitsBody,
   walshMaskLocatorListsBody,
   oracleLightPhysicalRegionalRestrictInvertBody (b+6) (b+9),
   oracleLightPhysicalRegionalRestrictionsBody (b+7),
   selectorGoodRestrictionBody (b+8),
   selectorGoodRestrictionRowBody,
   oracleLightPhysicalRegionalCatalogInversesBody (b+10),
   oracleLightPhysicalRegionalInverseMatrixBody (b+11),
   oracleLightPhysicalRegionalInverseRowBody (b+12),
   oracleLightPhysicalRegionalComputeInverseEntryBody (b+13) (b+15),
   oracleLightPhysicalRegionalCramerPrepareBody (b+20) (b+14),
   oracleLightPhysicalRegionalBasisColumnBody,
   selectorGoodBinaryDeterminantBody (b+16),
   selectorGoodBinaryStageBody (b+17) (b+18) (b+21),
   selectorGoodBinaryPivotBody,
   selectorGoodBinaryMaybeSwapBody (b+19),
   selectorGoodBinarySwapBody (b+20),
   copyBody,
   selectorGoodBinaryEliminateBody (b+22),
   selectorGoodBinaryRowAddBody]

/-- The table library, entry at `b`. -/
def pcTabLib (b : ℕ) : Program :=
  [oracleLightPhysicalRegionalCatalogTablesBody (b+1),
   walshTranslationTableBody (b+2),
   oracleLightPhysicalRegionalAddressBody (b+3) (b+4),
   walshInverseDecodeBody (b+6) (b+8) (b+9),
   oracleLightPhysicalRegionalRetainedCapsBody (b+5),
   walshRegionalCountBody,
   walshFrequencyFactorsBody (b+7),
   walshFrequencyFactorBody,
   walshSignsToBitsBody,
   walshLocatorRankBody (b+10),
   walshLocatorParityRowBody]

theorem pcInvLib_codes {P : Program} {b : ℕ} (h : Installed P b (pcInvLib b)) :
    P[b]? = some (oracleLightPhysicalRegionalPackedInversesBody (b+1) (b+5)) ∧
    P[b+1]? = some (oracleLightPhysicalRegionalOrderedSitesBody (b+2)) ∧
    P[b+2]? = some (walshPackedMaskLocatorBody (b+3) (b+4)) ∧
    P[b+3]? = some walshPackedSelectorBitsBody ∧
    P[b+4]? = some walshMaskLocatorListsBody ∧
    P[b+5]? = some (oracleLightPhysicalRegionalRestrictInvertBody (b+6) (b+9)) ∧
    P[b+6]? = some (oracleLightPhysicalRegionalRestrictionsBody (b+7)) ∧
    P[b+7]? = some (selectorGoodRestrictionBody (b+8)) ∧
    P[b+8]? = some selectorGoodRestrictionRowBody ∧
    P[b+9]? = some (oracleLightPhysicalRegionalCatalogInversesBody (b+10)) ∧
    P[b+10]? = some (oracleLightPhysicalRegionalInverseMatrixBody (b+11)) ∧
    P[b+11]? = some (oracleLightPhysicalRegionalInverseRowBody (b+12)) ∧
    P[b+12]? = some (oracleLightPhysicalRegionalComputeInverseEntryBody (b+13) (b+15)) ∧
    P[b+13]? = some (oracleLightPhysicalRegionalCramerPrepareBody (b+20) (b+14)) ∧
    P[b+14]? = some oracleLightPhysicalRegionalBasisColumnBody ∧
    P[b+15]? = some (selectorGoodBinaryDeterminantBody (b+16)) ∧
    P[b+16]? = some (selectorGoodBinaryStageBody (b+17) (b+18) (b+21)) ∧
    P[b+17]? = some selectorGoodBinaryPivotBody ∧
    P[b+18]? = some (selectorGoodBinaryMaybeSwapBody (b+19)) ∧
    P[b+19]? = some (selectorGoodBinarySwapBody (b+20)) ∧
    P[b+20]? = some copyBody ∧
    P[b+21]? = some (selectorGoodBinaryEliminateBody (b+22)) ∧
    P[b+22]? = some selectorGoodBinaryRowAddBody := by
  have c (i : ℕ) (hi : i < 23) : P[b+i]? = (pcInvLib b)[i]? := h i (by simpa [pcInvLib] using hi)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [pcInvLib] using c 0 (by omega)
  all_goals first
    | simpa [pcInvLib] using c 1 (by omega) | simpa [pcInvLib] using c 2 (by omega)
    | simpa [pcInvLib] using c 3 (by omega) | simpa [pcInvLib] using c 4 (by omega)
    | simpa [pcInvLib] using c 5 (by omega) | simpa [pcInvLib] using c 6 (by omega)
    | simpa [pcInvLib] using c 7 (by omega) | simpa [pcInvLib] using c 8 (by omega)
    | simpa [pcInvLib] using c 9 (by omega) | simpa [pcInvLib] using c 10 (by omega)
    | simpa [pcInvLib] using c 11 (by omega) | simpa [pcInvLib] using c 12 (by omega)
    | simpa [pcInvLib] using c 13 (by omega) | simpa [pcInvLib] using c 14 (by omega)
    | simpa [pcInvLib] using c 15 (by omega) | simpa [pcInvLib] using c 16 (by omega)
    | simpa [pcInvLib] using c 17 (by omega) | simpa [pcInvLib] using c 18 (by omega)
    | simpa [pcInvLib] using c 19 (by omega) | simpa [pcInvLib] using c 20 (by omega)
    | simpa [pcInvLib] using c 21 (by omega) | simpa [pcInvLib] using c 22 (by omega)

theorem pcTabLib_codes {P : Program} {b : ℕ} (h : Installed P b (pcTabLib b)) :
    P[b]? = some (oracleLightPhysicalRegionalCatalogTablesBody (b+1)) ∧
    P[b+1]? = some (walshTranslationTableBody (b+2)) ∧
    P[b+2]? = some (oracleLightPhysicalRegionalAddressBody (b+3) (b+4)) ∧
    P[b+3]? = some (walshInverseDecodeBody (b+6) (b+8) (b+9)) ∧
    P[b+4]? = some (oracleLightPhysicalRegionalRetainedCapsBody (b+5)) ∧
    P[b+5]? = some walshRegionalCountBody ∧
    P[b+6]? = some (walshFrequencyFactorsBody (b+7)) ∧
    P[b+7]? = some walshFrequencyFactorBody ∧
    P[b+8]? = some walshSignsToBitsBody ∧
    P[b+9]? = some (walshLocatorRankBody (b+10)) ∧
    P[b+10]? = some walshLocatorParityRowBody := by
  have c (i : ℕ) (hi : i < 11) : P[b+i]? = (pcTabLib b)[i]? := h i (by simpa [pcTabLib] using hi)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [pcTabLib] using c 0 (by omega)
  all_goals first
    | simpa [pcTabLib] using c 1 (by omega) | simpa [pcTabLib] using c 2 (by omega)
    | simpa [pcTabLib] using c 3 (by omega) | simpa [pcTabLib] using c 4 (by omega)
    | simpa [pcTabLib] using c 5 (by omega) | simpa [pcTabLib] using c 6 (by omega)
    | simpa [pcTabLib] using c 7 (by omega) | simpa [pcTabLib] using c 8 (by omega)
    | simpa [pcTabLib] using c 9 (by omega) | simpa [pcTabLib] using c 10 (by omega)

/-- ABI `[mat,M,k,cat,tab,S,W,A,cap]`. Scratch layout from `S`: powers (`W`), site scratch (`W`),
work (`M·M+M`), inversion scratch (`M`), table scratch (`M`), mask record (`M`), rows record (2),
ordered sites (`W·cap`), restrictions and inverses (`M·M·cap` each), contexts (`6·cap`). -/
def pcTablesMainBody (pFill pPow pHalf pCtx pInv pTab : ℕ) : Stmt :=
  .set 9 (v 5 +' v 6) ;;
  .set 10 (v 9 +' v 6) ;;
  .set 11 (v 10 +' v 1 *' v 1 +' v 1) ;;
  .set 12 (v 11 +' v 1) ;;
  .set 13 (v 12 +' v 1) ;;
  .set 14 (v 13 +' v 1) ;;
  .set 15 (v 14 +' k 2) ;;
  .set 16 (v 15 +' v 6 *' v 8) ;;
  .set 17 (v 16 +' v 1 *' v 1 *' v 8) ;;
  .set 18 (v 17 +' v 1 *' v 1 *' v 8) ;;
  .set 19 (v 18 +' k 6 *' v 8) ;;
  .set 20 (M (v 3)) ;;
  .call pFill [v 4,v 19 -' v 4,k 0] 21 ;;
  .call pPow [v 5,v 6] 21 ;;
  .call pFill [v 13,v 1,k 1] 21 ;;
  .call pHalf [v 1] 22 ;;
  .store (v 14) (v 13) ;;
  .store (v 14 +' k 1) (v 22) ;;
  .call pCtx [v 18,v 20,v 12,v 5,v 1,v 17,v 14] 21 ;;
  .call pInv [v 3 +' k 1,v 5,v 9,v 15,v 1,v 2,v 20,v 0,v 16,v 17,v 10,v 11] 21 ;;
  .call pTab [v 4,v 7,v 20,v 18] 21 ;;
  .set 0 (k 0)

/-- Length of the scratch region. -/
def pcTabLen (m k cap : ℕ) : ℕ :=
  2*(m+k)+(m*m+m)+3*m+2+(m+k)*cap+2*(m*m*cap)+6*cap

/-- The inversion and table times. -/
def pcTabInvTime (m k B : ℕ) : ℕ :=
  B*(walshPackedMaskLocatorTime m k+65)+25+
    ((B*(selectorGoodRestrictionTime m+65)+40)+
      (B*(m*(m*(copyTime (m*m)+65*m+selectorGoodBinaryDeterminantTime m+120+60)+80)+90)+40)+45)+60

def pcTabTablesTime (m B : ℕ) : ℕ :=
  B*(2^m*(walshInverseDecodeTime m+1*(walshRegionalCountTime m+110)+185)+25+60)+25

def pcTablesMainTime (m k cap B : ℕ) : ℕ :=
  fillTime (2^m*cap+pcTabLen m k cap)+30*(m+k)+fillTime m+20*m+100*B+pcTabInvTime m k B+
    pcTabTablesTime m B+1000

set_option maxHeartbeats 8000000 in
theorem pcTablesMain_meets {lim : Limits} {P : Program}
    {d entry pFill pPow pHalf pCtx pInv pTab mat m k cat tab S cap B : ℕ} {μ : ℕ → ℤ}
    (G : Matrix (Fin m) (Fin (m+k)) (ZMod 2)) (Q : ℕ → WalshBandBlock m k)
    (hEntry : P[entry]? = some (pcTablesMainBody pFill pPow pHalf pCtx pInv pTab))
    (hFill : P[pFill]? = some fillBody) (hPow : P[pPow]? = some walshFrequencyPowersBody)
    (hHalf : P[pHalf]? = some pcHalfBody) (hCtxC : P[pCtx]? = some pcTabCtxBody)
    (hInvLib : Installed P pInv (pcInvLib pInv)) (hTabLib : Installed P pTab (pcTabLib pTab))
    (hDepth : d+16 < lim.depth) (hSpace : (lim.space : ℤ) ≤ lim.word) (hSmall : 18 ≤ lim.word)
    (hWord : ((2^(m+k) : ℕ) : ℤ) ≤ lim.word)
    (hMatCat : mat+m*(m+k) ≤ cat) (hCatTab : cat+1+cap ≤ tab) (hTabS : tab+2^m*cap = S)
    (hRoom : S+pcTabLen m k cap ≤ lim.space) (hB : B ≤ cap)
    (hΓ : ∀ i j, μ (mat+i.val*(m+k)+j.val) = ((G i j).val : ℤ))
    (hCount : μ cat = B)
    (hMask : ∀ b < B, μ (cat+1+b) =
      ((walshWordIndex (m+k) (fun j => decide (j ∈ (Q b).val))).val : ℤ))
    (hGood : ∀ b < B, goodRestriction (binaryLocatorIndex m k (Q b)) G = true) :
    Meets lim P entry d [mat,m,k,cat,tab,S,((m+k : ℕ) : ℤ),((2^m : ℕ) : ℤ),cap] μ
      (pcTablesMainTime m k cap B)
      (fun _ out => (∀ b < B, ∀ w : Fin m → Bool, out (tab+2^m*b+(walshWordIndex m w).val) =
          walshLocatorBitWord (walshRegionalTranslationGood G (Q b) (Finset.range 1)
            (fun _ => Finset.univ) (fun _ => m/2) (walshVectorEquiv m w) 0)) ∧
        ∀ z < tab, out z = μ z) := by
  obtain ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22⟩ :=
    pcInvLib_codes hInvLib
  obtain ⟨t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10⟩ := pcTabLib_codes hTabLib
  have hLen : pcTabLen m k cap = 2*(m+k)+(m*m+m)+3*m+2+(m+k)*cap+2*(m*m*cap)+6*cap := rfl
  -- monotone products
  have hWB : (m+k)*B ≤ (m+k)*cap := Nat.mul_le_mul_left _ hB
  have hMB : m*m*B ≤ m*m*cap := Nat.mul_le_mul_left _ hB
  have hAB : 2^m*B ≤ 2^m*cap := Nat.mul_le_mul_left _ hB
  have hmW : m*(m+k) ≤ (m+k)*(m+k) := by rw [Nat.mul_comm m (m+k)]; exact Nat.mul_le_mul_left _ (by omega)
  have hRoomZ := (Nat.cast_le (α := ℤ)).mpr hRoom
  rw [hLen] at hRoomZ
  push_cast at hRoomZ
  have p1 : (0 : ℤ) ≤ (m : ℤ)*m := by positivity
  have p2 : (0 : ℤ) ≤ ((m+k) : ℤ)*cap := by positivity
  have p3 : (0 : ℤ) ≤ (m : ℤ)*m*cap := by positivity
  have e1 : ((m : ℤ)+k)*cap = ((m+k : ℕ) : ℤ)*cap := by push_cast; ring
  have e2 : ((m*m : ℕ) : ℤ)*cap = (m : ℤ)*m*cap := by push_cast; ring
  have q1 : ((2^m : ℕ) : ℤ)*(cap : ℤ) = (2 : ℤ)^m*cap := by push_cast; ring
  have q2 : (cap : ℤ)*((2^m : ℕ) : ℤ) = (2 : ℤ)^m*cap := by push_cast; ring
  have hTabSZ : (tab : ℤ)+(2 : ℤ)^m*cap = S := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hTabS
    push_cast at this
    exact this
  obtain ⟨site,hsite⟩ : ∃ x, x = S+(m+k) := ⟨_,rfl⟩
  obtain ⟨work,hwork⟩ : ∃ x, x = site+(m+k) := ⟨_,rfl⟩
  obtain ⟨scr,hscr⟩ : ∃ x, x = work+(m*m+m) := ⟨_,rfl⟩
  obtain ⟨tScr,htScr⟩ : ∃ x, x = scr+m := ⟨_,rfl⟩
  obtain ⟨maskAt,hmaskAt⟩ : ∃ x, x = tScr+m := ⟨_,rfl⟩
  obtain ⟨rowsAt,hrowsAt⟩ : ∃ x, x = maskAt+m := ⟨_,rfl⟩
  obtain ⟨ord,hord⟩ : ∃ x, x = rowsAt+2 := ⟨_,rfl⟩
  obtain ⟨src,hsrc⟩ : ∃ x, x = ord+(m+k)*cap := ⟨_,rfl⟩
  obtain ⟨dst,hdst⟩ : ∃ x, x = src+m*m*cap := ⟨_,rfl⟩
  obtain ⟨ctxA,hctxA⟩ : ∃ x, x = dst+m*m*cap := ⟨_,rfl⟩
  have hfin : ctxA+6*cap = S+pcTabLen m k cap := by rw [hLen]; omega
  apply Meets.of_body hEntry
  unfold pcTablesMainBody pcTablesMainTime
  light_set (site : ℤ)
  light_set (work : ℤ)
  light_set (scr : ℤ) using Nat.cast_mul
  light_set (tScr : ℤ)
  light_set (maskAt : ℤ)
  light_set (rowsAt : ℤ)
  light_set (ord : ℤ)
  light_set (src : ℤ) using Nat.cast_mul
  light_set (dst : ℤ) using Nat.cast_mul
  light_set (ctxA : ℤ) using Nat.cast_mul
  light_set ((S+pcTabLen m k cap : ℕ) : ℤ) using hfin
  light_set (B : ℤ) using hCount
  light_call (fill_meets (d := d+1) (μ := μ) (dst := tab) (n := 2^m*cap+pcTabLen m k cap) (x := 0)
    hFill hSpace (by omega)) using fillTime with _ μ1 ⟨hZero1,hF1⟩
  light_call (walshFrequencyPowers_meets (d := d+1) (μ := μ1) (dst := S) (bits := (m+k)) hPow
    (by omega) hSpace hWord) with _ μ2 ⟨_,hPow2,hF2⟩
  light_call (fill_meets (d := d+1) (μ := μ2) (dst := maskAt) (n := m) (x := 1) hFill hSpace
    (by omega)) using fillTime with _ μ3 ⟨hOne3,hF3⟩
  light_call (pcHalf_meets (d := d+1) (μ := μ3) (n := m) hHalf (by push_cast; omega)) with h2v μ4
    ⟨hHalfRet,rfl⟩
  light_store rowsAt (maskAt : ℤ)
  light_store (rowsAt+1) ((m/2 : ℕ) : ℤ) using hHalfRet
  have hm2 : m/2 ≤ m := Nat.div_le_self _ _
  light_call (pcTabCtx_meets (d := d+1) (ctx := ctxA) (blocks := B) (tScr := tScr) (powers := S)
    (M := m) (dst := dst) (rows := rowsAt) hCtxC (by omega) (by omega) (by
      have h : ((m*m : ℕ) : ℤ) ≤ (lim.space : ℤ) := by
        push_cast
        linarith only [hRoomZ, p1, p2, p3, (Nat.cast_nonneg S : (0:ℤ) ≤ S), (Nat.cast_nonneg m : (0:ℤ) ≤ m),
          (Nat.cast_nonneg k : (0:ℤ) ≤ k), (Nat.cast_nonneg cap : (0:ℤ) ≤ cap)]
      exact_mod_cast h)
    hSpace (by omega)) with _ μ6 ⟨hCtx6,hF6⟩
  -- the memory before the inversion
  have hKeep6 (z : ℕ) (hz : z < tab) : μ6 z = μ z := by
    rw [hF6 z (Or.inl (by omega)),Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      hF3 z (Or.inl (by omega)),hF2 z (Or.inl (by omega)),hF1 z (Or.inl hz)]
  have hΓ6 (i : Fin m) (j : Fin (m+k)) : μ6 (mat+i.val*(m+k)+j.val) = ((G i j).val : ℤ) := by
    have hi := Nat.mul_le_mul_right (m+k) (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hi
    have hj := j.isLt
    rw [hKeep6 _ (by omega)]
    exact hΓ i j
  have hPow6 (i : ℕ) (hi : i < (m+k)) : μ6 (S+i) = ((2^i : ℕ) : ℤ) := by
    rw [hF6 (S+i) (Or.inl (by omega)),Function.update_of_ne (by omega),Function.update_of_ne (by omega),
      hF3 (S+i) (Or.inl (by omega))]
    exact hPow2 i hi
  have hMask6 (b : ℕ) (hb : b < B) : μ6 (cat+1+b) =
      ((walshWordIndex (m+k) (fun j => decide (j ∈ (Q b).val))).val : ℤ) := by
    rw [hKeep6 _ (by omega)]
    exact hMask b hb
  have hInvM := oracleLightPhysicalRegionalPackedInversesConcrete_meets (d := d+1) (μ := μ6)
    (dst := dst) (src := src) (work := work) (scratch := scr) (M := m) (k := k) (blocks := B)
    (source := mat) (ordered := ord) (packed := cat+1) (powers := S) (siteScratch := site)
    G Q c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hSpace (by omega) (by omega)
    (by simp only [Apart]; omega) (by simp only [Apart]; omega) (by simp only [Apart]; omega)
    (by simp only [Apart]; omega) (by simp only [Apart]; omega) (by simp only [Apart]; omega)
    (by omega) (by omega) (by simp only [Apart]; omega) (by simp only [Apart]; omega)
    (by push_cast; omega) (by push_cast; omega) hΓ6 (by omega) (by omega) (by omega)
    (by simp only [Apart]; omega) (by simp only [Apart]; omega) (by simp only [Apart]; omega)
    (by simp only [Apart]; omega) (by simp only [Apart]; omega) (by simp only [Apart]; omega)
    (by simp only [Apart]; omega) hWord hPow6 hMask6
  light_call hInvM using pcTabInvTime with _ μ7 ⟨_,hInv7,hF7⟩
  have hKeep7 (z : ℕ) (hz : z < site ∨ (ctxA ≤ z) ∨ (scr+m ≤ z ∧ z < ord)) : μ7 z = μ6 z :=
    hF7 z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  let Bm : ℕ → Matrix (Fin m) (Fin m) (ZMod 2) := fun b =>
    oracleLightPhysicalRegionalInverse (walshInnerRestriction G (Q b))
  have hRight (b : ℕ) (hb : b < B) (z : Fin m → ZMod 2) :
      (walshInnerRestriction G (Q b)) *ᵥ (Bm b *ᵥ z) = z := by
    apply oracleLightPhysicalRegionalInverse_right
    change IsUnit (binaryColumnSplit (binaryLocatorIndex m k (Q b)) G).1
    simpa only [goodRestriction,decide_eq_true_eq] using hGood b hb
  have hPowData (j : ℕ) (hj : j < m) : μ7 (S+j) = ((2^j : ℕ) : ℤ) := by
    rw [hKeep7 _ (Or.inl (by omega))]
    exact hPow6 j (by omega)
  have hMatrixData (b : ℕ) (hb : b < B) (i j : Fin m) :
      μ7 (dst+m*m*b+i.val*m+j.val) = ((Bm b i j).val : ℤ) := hInv7 b hb i j
  have hCtxData (b : ℕ) (hb : b < B) :
      Seg μ7 (ctxA+6*b) [tScr,S,m,dst+m*m*b,1,rowsAt] := by
    intro c hc
    have hc' : c < 6 := by simpa using hc
    have hb6 : 6*b+6 ≤ 6*B := by omega
    rw [hKeep7 _ (Or.inr (Or.inl (by omega))),hCtx6 b hb c hc']
    interval_cases c <;> simp [pcTabCtxVal]
  have hMaskData (b : ℕ) (hb : b < B) (r : ℕ) (hr : r < 1) (j : Fin m) :
      μ7 (maskAt+j.val) = walshLocatorBitWord
        (decide ((binaryLocatorIndex m k (Q b)) (.inl j) ∈ (fun _ => (Finset.univ : Finset (Fin (m+k)))) r)) := by
    have hj := j.isLt
    rw [hKeep7 _ (Or.inr (Or.inr ⟨by omega,by omega⟩)),hF6 _ (Or.inl (by omega)),
      Function.update_of_ne (by omega),Function.update_of_ne (by omega)]
    have h3 := hOne3 j.val (by simpa using hj)
    simp only [List.getElem_replicate] at h3
    simp [h3,walshLocatorBitWord]
  have hRecords (b : ℕ) (hb : b < B) (r : ℕ) (hr : r < 1) :
      Seg μ7 (rowsAt+2*r) [maskAt,((m/2 : ℕ) : ℤ)] := by
    have hr0 : r = 0 := by omega
    subst hr0
    intro c hc
    have hc' : c < 2 := by simpa using hc
    rw [hKeep7 _ (Or.inr (Or.inr ⟨by omega,by omega⟩)),hF6 _ (Or.inl (by omega))]
    interval_cases c <;> simp
  have hA2 : ((2^m : ℕ) : ℤ) ≤ lim.word :=
    le_trans (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)) hWord
  have hMatRoom (b : ℕ) (hb : b < B) : dst+m*m*b+m*m ≤ lim.space := by
    have := Nat.mul_le_mul_left (m*m) (Nat.succ_le_of_lt (lt_of_lt_of_le hb hB))
    rw [Nat.mul_succ] at this
    omega
  have hKeepT : ∀ base len, (base = S ∧ len = m) ∨ (base = ctxA ∧ len = 6*B) ∨
      (∃ b < B, (base = dst+m*m*b ∧ len = m*m) ∨ (base = rowsAt ∧ len = 2*1) ∨
        ∃ r < 1, base = maskAt ∧ len = m) →
      Apart tab (2^m*B) base len ∧ Apart tScr m base len := by
    intro base len h
    simp only [Apart]
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨b,hb,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨r,hr,rfl,rfl⟩⟩
    · omega
    · omega
    · have := hMatRoom b hb
      omega
    · omega
    · omega
  have hTabM := oracleLightPhysicalRegionalCatalogTablesConcrete_meets (d := d+1) (μ := μ7)
    (tables := tab) (blocks := B) (contexts := ctxA) (scratch := tScr) (powers := S) (count := 1)
    G Q Bm (fun _ => Finset.univ) (fun _ => m/2) (fun b => dst+m*m*b) (fun _ => rowsAt)
    (fun _ _ => maskAt) t0 t1 t2 t4 t5 t3 t6 t7 t8 t9 t10 (by omega) hGood hRight
    (by omega) (by omega) (by simp only [Apart]; omega) (by omega) (by omega) hMatRoom
    (by intros; omega) (by intros; omega) hKeepT hPowData hMatrixData hCtxData hMaskData hRecords
    (fun _ _ => le_trans (by exact_mod_cast (show m/2 ≤ lim.space by omega)) hSpace) hSpace
    hA2 (by omega) (by omega)
  light_call hTabM using pcTabTablesTime,pcTabInvTime,copyTime with _ μ8 ⟨_,hTab8,hF8⟩
  refine Ends.setTo 0 ⟨fun b hb w => hTab8 b hb w,fun z hz => ?_⟩ (by light_side)
    (by light_time [pcTabInvTime,pcTabTablesTime,copyTime])
  exact (hF8 z (Or.inl hz) (Or.inl (by omega))).trans
    ((hKeep7 z (Or.inl (by omega))).trans (hKeep6 z (by omega)))

/-- A good block has an invertible left restriction. -/
theorem pcGoodRestriction_of_good {m k : ℕ} (Mx : BinaryLocatorMatrixPair m k)
    (Q : WalshBandBlock m k) (h : binaryLocatorGood Mx Q = true) :
    goodRestriction (binaryLocatorIndex m k Q) Mx.1 = true := by
  have hg := (binaryLocatorGood_iff_index Mx Q _ (binaryLocatorIndex_left m k Q)
    (binaryLocatorIndex_right m k Q)).mp h
  simp only [Bool.and_eq_true] at hg
  exact hg.1

end Frontier
end APSPResearch

end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Part P-cover-4 (greedy): sub-skeleton

`frontierPC_greedy : Nonempty GreedyPhase` reduces to two parts.

* **G-init** `pcCoverLoaded_initialized : PCCoverLoadedInitialized` (L). This is the initialized
  form of `oracleLightPhysicalRegionalCoverLoaded_meets`: same hypotheses, the same
  postcondition, and an `OracleNativeInitializedExec`. Two extra premises are needed: the
  read-only cells (records, powers, contexts, tables) are live, and the active bitmap is live.
  The output ranks are live afterwards. The procedure chain is Cover → Round → (Select → Scores
  (`walshTranslationTableBody`, see `oracleLightWalshTranslationTable_initialized`) → Score →
  RequestTest → TableTest (`oracleLightPhysicalRegionalTableTest_initialized` exists) → Xor;
  Best) and Residual. The score array `dst` is written in full by Scores before Best reads it.
* **G-glue** `frontierPC_greedy_of_init` (M–L). The program: `pcLayoutPre`; powers
  `[1,2,…,2^{M-1}]` at `scrBase`; contexts `[M, powers, tabBase+A·b]`
  (`oracleLightPhysicalRegionalLookupContexts_meets`); records
  (`oracleLightPhysicalRegionalFlatRequests_meets`); the active bitmap filled with 1
  (`fill_meets`); `rounds = 3(2M+k+1)` (`M ≥ 1` because `p > 1`, so
  `translationCoverRounds A ⌈A/2⌉ bits = 3·bits`); the cover with `output = ptr`; and
  `ret = min A rounds`. These writers are register-only (`oracleNativeInitializedExec_of_noHeapReads`).
  Volume comes from `oracleLightPhysicalRegionalPacked_half` with `regions = {0}`.
  The relation of the cover to `PCGreedyDone` uses `oracleLightPhysicalRegionalRequestIndex` and the
  injectivity of `selectorPhysicalGoodMask`. `rounds ≤ 36M+3 ≤ room` follows from
  `pcLayout_size`, and the clock follows from `oracleLightPhysicalRegionalPlannerClock_le`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate

noncomputable section

set_option linter.unusedVariables false in
/-- The initialized form of `oracleLightPhysicalRegionalCoverLoaded_meets` (regions in `ℕ`). -/
def PCCoverLoadedInitialized : Prop :=
  ∀
    {d entry pRound pSelect pResidual pScores pScore pBest pTest pTable pXor M k
      dst active count records output rounds powers volume bits : ℕ}
    {lim : Limits} {P : Program} {μ : ℕ → ℤ}
    (Γ : Matrix (Fin M) (Fin (M+k)) (ZMod 2))
    (block : ℕ → WalshBandBlock M k) (word : ℕ → Fin M → Bool)
    (regions : Finset ℕ) (sites : ℕ → Finset (Fin (M+k))) (cap : ℕ → ℕ)
    (initial : ℕ → Bool) (ctx table : ℕ → ℕ)
    (he : P[entry]? = some (oracleLightPhysicalRegionalCoverBody pRound))
    (hRoundCode : P[pRound]? = some (oracleLightPhysicalRegionalRoundBody pSelect pResidual))
    (hSelectCode : P[pSelect]? = some (oracleLightPhysicalRegionalSelectBody pScores pBest))
    (hResidualCode : P[pResidual]? = some (oracleLightPhysicalRegionalResidualBody pTest))
    (hScoresCode : P[pScores]? = some (walshTranslationTableBody pScore))
    (hScoreCode : P[pScore]? = some (oracleLightPhysicalRegionalScoreBody pTest))
    (hBestCode : P[pBest]? = some oracleLightPhysicalRegionalBestBody)
    (hTestCode : P[pTest]? = some (oracleLightPhysicalRegionalRequestTestBody pTable))
    (hTableCode : P[pTable]? = some (oracleLightPhysicalRegionalTableTestBody pXor))
    (hXor : P[pXor]? = some walshMiddleXorBody)
    (hDepth : d+6 < lim.depth)
    (hDst : dst+2^M ≤ lim.space) (hActive : active+count ≤ lim.space)
    (hOutput : output+rounds ≤ lim.space) (hSpace : (lim.space : ℤ) ≤ lim.word)
    (hThree : 3 ≤ lim.word) (hRecords : records+2*count ≤ lim.space)
    (hOutputDst : Apart output rounds dst (2^M)) (hOutputActive : Apart output rounds active count)
    (hDstActive : Apart dst (2^M) active count)
    (hInit : ∀ i < count, μ (active+i) = walshLocatorBitWord (initial i))
    (hPowersRegion : powers+M ≤ lim.space)
    (hCtxRegion : ∀ i < count, ctx i+3 ≤ lim.space)
    (hTableRegion : ∀ i < count, table i+2^M ≤ lim.space)
    (hReadOnly : ∀ j ∈ (Finset.range (2*count)).image (records+·) ∪
      (Finset.range M).image (powers+·) ∪
      (Finset.range count).biUnion (fun i => (Finset.range 3).image (ctx i+·) ∪
        (Finset.range (2^M)).image (table i+·)),
      Outside dst (2^M) j ∧ Outside active count j ∧ Outside output rounds j)
    (hPowerData : ∀ j < M, μ (powers+j) = ((2^j : ℕ) : ℤ))
    (hCtxData : ∀ i < count, Seg μ (ctx i) [M,powers,table i])
    (hReqData : ∀ i < count, Seg μ (records+2*i) [(walshWordIndex M (word i)).val,ctx i])
    (hTableData : ∀ i < count, ∀ w : Fin M → Bool, μ (table i+(walshWordIndex M w).val) =
      walshLocatorBitWord (walshRegionalTranslationGood Γ (block i) regions sites cap (walshVectorEquiv M w) 0)),
    let decodeShift := fun rank : ℕ =>
      if h : rank < 2^M then walshVectorEquiv M ((walshWordIndex M).symm ⟨rank,h⟩) else 0
    let accept := fun rank i =>
      walshRegionalTranslationGood Γ (block i) regions sites cap (walshVectorEquiv M (word i)) (decodeShift rank)
    0 < volume → volume ≤ 2^M → count < 2^bits →
    rounds = translationCoverRounds (2^M) volume bits →
    (∀ i < count, initial i = true →
      volume ≤ (Finset.univ.filter (fun rank : Fin (2^M) => accept rank.val i = true)).card) →
    let testTime := 80*M+115
    let roundTime := 2^M*(count*(testTime+85)+105)+100+(count*(testTime+90)+25)+40
    ∀ live : Set ℤ,
    (∀ j ∈ (Finset.range (2*count)).image (records+·) ∪
      (Finset.range M).image (powers+·) ∪
      (Finset.range count).biUnion (fun i => (Finset.range 3).image (ctx i+·) ∪
        (Finset.range (2^M)).image (table i+·)), ((j : ℕ) : ℤ) ∈ live) →
    oracleLightDenseSpan live active count →
    ∃ (out : State) (t : ℕ) (live' : Set ℤ), t ≤ rounds*(roundTime+40)+25 ∧
      OracleNativeInitializedExec lim P d (oracleLightPhysicalRegionalCoverBody pRound)
        ⟨frame [dst,((2^M : ℕ) : ℤ),active,count,records,output,rounds],μ⟩ out t live live' ∧
      oracleLightDenseSpan live' output (min (2^M) rounds) ∧
      (fun ret out => ret = (rounds : ℤ) ∧ ∃ shifts : List ℕ, shifts.length = min (2^M) rounds ∧
        (∀ i : Fin shifts.length, out (output+i.val) = (shifts.get i : ℤ) ∧ shifts.get i < 2^M) ∧
        (∀ i < count, initial i = true → ∃ rank ∈ shifts,
          walshRegionalTranslationGood Γ (block i) regions sites cap
            (walshVectorEquiv M (word i)) (decodeShift rank) = true) ∧
        (∀ i < count, out (active+i) = 0) ∧
        ∀ j, Outside dst (2^M) j → Outside active count j → Outside output rounds j → out j = μ j) (out.loc 0) out.mem

set_option linter.unusedVariables false in
/-- (G-init, L) Initialization of the loaded greedy cover driver. -/
def pcCoverLoaded_initialized.stmt (_ : PCCoverLoadedInitialized) :
    Prop := True

set_option linter.unusedVariables false in
/-- (G-glue, M–L) The greedy phase from the initialized driver. -/
def frontierPC_greedy_of_init.stmt (_ : PCCoverLoadedInitialized → Nonempty GreedyPhase) :
    Prop := True


end

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# L2 builder, B1: the arithmetic of the clock

The step count of the layout body, written in the sizes `M, cut, sites, tr, cop, E, jobs, R`, is
at most `4000·(pairC+1)·(u+1)·L⁴·chan + 4000` once `M+1 ≤ L`, `cut ≤ M+1`, `tr ≤ pairC·L²`,
`cop = chan·tr` and `E ≤ 25·u·L`.
-/

namespace APSPResearch
namespace Frontier

theorem l2_time_arith {L M cut sites tr cop E jobs R u chan pc pre post : ℕ}
    (hL : M+1 ≤ L) (hcut : cut ≤ M+1) (hsites : sites = 2*M) (htr : tr ≤ pc*L^2)
    (hcop : cop = chan*tr) (hE : E ≤ 25*u*L) (hjobs : jobs = E*cop) (hR : R = (cut+cut)*jobs)
    (hchan : 1 ≤ chan)
    (hpre : pre = (12*M+80)+((16*cut+20)+((cut*(30*(sites+1)^2+20)+20)+40)))
    (hpost : post = (7+(cut*(30*(sites+1)^2+13*cop+130)+25))+((cop*20+10)+
      (((jobs-cop)*22+10)+((5+(13*R+6))+(47+(57+2)))))) :
    pre+post ≤ 4000*((pc+1)*((u+1)*(L^4*chan)))+4000 := by
  set X := (pc+1)*((u+1)*(L^4*chan)) with hX
  have hL1 : 1 ≤ L := by omega
  have hcL : cut ≤ L := by omega
  have hsL : sites+1 ≤ 2*L := by omega
  have hL3 : L^3 ≤ X := by
    calc L^3 ≤ L^4 := Nat.pow_le_pow_right hL1 (by norm_num)
      _ ≤ L^4*chan := Nat.le_mul_of_pos_right _ hchan
      _ ≤ (u+1)*(L^4*chan) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ X := Nat.le_mul_of_pos_left _ (by omega)
  have hLL3 : L ≤ L^3 := by
    calc L = L^1 := (pow_one L).symm
      _ ≤ L^3 := Nat.pow_le_pow_right hL1 (by norm_num)
  have hsq : (sites+1)^2 ≤ 4*L^2 := by
    calc (sites+1)^2 ≤ (2*L)^2 := Nat.pow_le_pow_left hsL 2
      _ = 4*L^2 := by ring
  have hA : cut*(30*(sites+1)^2) ≤ 120*L^3 := by
    calc cut*(30*(sites+1)^2) ≤ L*(30*(4*L^2)) :=
          Nat.mul_le_mul hcL (Nat.mul_le_mul_left _ hsq)
      _ = 120*L^3 := by ring
  have hcopX : cop*L ≤ X := by
    calc cop*L = chan*tr*L := by rw [hcop]
      _ ≤ chan*(pc*L^2)*L := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ htr)
      _ = pc*(L^3*chan) := by ring
      _ ≤ (pc+1)*((u+1)*(L^4*chan)) := by
          apply Nat.mul_le_mul (by omega)
          calc L^3*chan ≤ L^4*chan := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hL1 (by norm_num))
            _ ≤ (u+1)*(L^4*chan) := Nat.le_mul_of_pos_left _ (by omega)
  have hcop1 : cop ≤ X := (Nat.le_mul_of_pos_right _ hL1).trans hcopX
  have hcutcop : cut*cop ≤ X := (Nat.mul_le_mul_right _ hcL).trans (by rw [mul_comm]; exact hcopX)
  have hjobsL : jobs*L ≤ 25*X := by
    calc jobs*L = E*(chan*tr)*L := by rw [hjobs,hcop]
      _ ≤ (25*u*L)*(chan*(pc*L^2))*L :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hE (Nat.mul_le_mul_left _ htr))
      _ = 25*(pc*(u*(L^4*chan))) := by ring
      _ ≤ 25*X := by
          apply Nat.mul_le_mul_left
          exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  have hjobs1 : jobs ≤ 25*X := (Nat.le_mul_of_pos_right _ hL1).trans hjobsL
  have hR1 : R ≤ 50*X := by
    calc R = 2*(cut*jobs) := by rw [hR]; ring
      _ ≤ 2*(L*jobs) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hcL)
      _ = 2*(jobs*L) := by ring
      _ ≤ 50*X := by omega
  have hB : cut*(30*(sites+1)^2+20) ≤ 140*X := by
    have : cut*(30*(sites+1)^2+20) = cut*(30*(sites+1)^2)+20*cut := by ring
    omega
  have hC : cut*(30*(sites+1)^2+13*cop+130) ≤ 263*X := by
    have : cut*(30*(sites+1)^2+13*cop+130) = cut*(30*(sites+1)^2)+13*(cut*cop)+130*cut := by ring
    omega
  have hJ : (jobs-cop)*22 ≤ 22*jobs := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  subst hpre hpost
  omega

end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# Proof of the slack core-fuel bound (`selectorHighProductHostCoreFuel_le_slack`)

The slack variant does **not** follow from `selectorHighProductHostCoreFuel_le` used as a black
box: rescaling `Ur ↦ Ur·D^{-σ}` forces `R ↦ R+σ`, and then the hypothesis
`U+R+Z(W-b-a) ≤ savedHighSparseReadBudget` is too weak. It does follow from the same chain one
level down. The grouped bound is taken with `δ`, and the trial pricing
(`selectorHighProductGroupedCost_of_modulusBound_le`) is applied with `δ+σ` to the rescaled
inventories `Us·D^{-σ}`, `Ur·D^{-σ}`. This uses `δ+σ+ε ≤ 1e-10`.
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

/-- Trial pricing with the row inventory relaxed by `D^σ`. -/
theorem mixSlack_groupedCost_le
    {x : OracleInst} {cost : ℝ} (hp : 0 < x.p) (index : ℕ)
    (phase A startup reads δ ε σ Cs Us Ur C : ℝ)
    (hn : 1 ≤ x.n) (hBlock : x.s = fullFoldWitnessBlock x.n)
    (hPhase : 0 ≤ phase) (hA : 1 ≤ A) (hP : (x.p : ℝ) ≤ A*(x.n : ℝ)^phase)
    (hCs : 0 ≤ Cs) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hσ : 0 ≤ σ) (hδcap : δ+ε+σ ≤ 1/10^10)
    (hUsPos : 0 < Us)
    (hStartPos : 0 ≤ startup+δ) (hReadPos : 0 ≤ reads+δ)
    (hStart : startup ≤ savedHighProductStartupBudget) (hRead : reads ≤ savedHighSparseReadBudget) :
    let D := (2 : ℝ)^(2*(oracleUnitPackedLayout x index hp).middleBits : ℕ)
    Us ≤ Cs*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
      D^(ε-savedHighProductPrimeGain) →
    Ur ≤ ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*D^σ →
    cost ≤ C*(Us*D^(startup+δ)+Ur*D^(reads+δ)) →
    cost ≤ C*((2*Cs)*A*(x.n : ℝ)^(savedHighProductPerTrialStartupExponent phase)+
      2*(8*A)^2*(x.n : ℝ)^(savedHighSparsePerTrialReadExponent phase)) := by
  intro D hUs hUr hBound
  have hD1 : (1 : ℝ) ≤ D := by
    dsimp [D]; exact one_le_pow₀ (by norm_num)
  have hDpos : 0 < D := zero_lt_one.trans_le hD1
  have hDσ : 0 < D^σ := Real.rpow_pos_of_pos hDpos σ
  have hDm : D^(-σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD1 (by linarith)
  have hUs' : Us*D^(-σ) ≤ Cs*((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ)*x.p*
      D^(ε-savedHighProductPrimeGain) :=
    (mul_le_of_le_one_right hUsPos.le hDm).trans hUs
  have hUr' : Ur*D^(-σ) ≤ ((walshNativeBlockCount x.n x.s*x.n*x.n : ℕ) : ℝ) := by
    rw [Real.rpow_neg hDpos.le, ← div_eq_mul_inv, div_le_iff₀ hDσ]
    exact hUr
  have eS : Us*D^(-σ)*D^(startup+(δ+σ)) = Us*D^(startup+δ) := by
    rw [mul_assoc, ← Real.rpow_add hDpos, show -σ+(startup+(δ+σ)) = startup+δ by ring]
  have eR : Ur*D^(-σ)*D^(reads+(δ+σ)) = Ur*D^(reads+δ) := by
    rw [mul_assoc, ← Real.rpow_add hDpos, show -σ+(reads+(δ+σ)) = reads+δ by ring]
  exact selectorHighProductGroupedCost_of_modulusBound_le (cost := cost) hp index phase A
    startup reads (δ+σ) ε Cs (Us*D^(-σ)) (Ur*D^(-σ)) C hn hBlock hPhase hA hP hCs hC hε
    (by linarith only [hδcap]) (by linarith only [hStartPos,hσ]) (by linarith only [hReadPos,hσ])
    hStart hRead hUs' hUr' (by rw [eS,eR]; exact hBound)



end Frontier
end APSPResearch


end

section

-- proof-shrink (lincert + CSE)
set_option lincert true
set_option cse true

/-!
# H2 / Q3, a2' `bank` fill: proof of `h2Q3K_iexec_restrict`
-/

namespace APSPResearch
namespace Frontier

open Light Light.Filter2 Filter APSP.PriceCertificate ThreeSumApsp.WordRam

noncomputable section

theorem h2Q3K_iexec_restrict_done : type_of% @h2Q3K_iexec_restrict :=
  @h2Q3K_iexec_restrict

end

end Frontier
end APSPResearch

end
